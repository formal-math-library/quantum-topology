import Canon.Lemmas.ClassicalLanglands.Mukai.PointBundle
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# The Poincaré bundle is a biextension

Let `(B, P)` be the dual of an abelian variety `A`. In the second variable `P` is multiplicative
as soon as the addition of `B` is the tensor product of bundles. In the first variable,
translation of the fibres of `P` by the points of `A`, rigidified again along the origin, is a family over `A × B` with fibres in
`Pic⁰`; its classifying morphism agrees with the projection at every field-valued point, hence
everywhere, so `P` is multiplicative in the first variable too. No seesaw is needed and the field
is arbitrary.

## Main results

* `AlgebraicGeometry.IsDualAbelianVariety.eq_of_iso`: a morphism to the dual is determined by the
  bundle it induces.
* `AlgebraicGeometry.IsDualAbelianVariety.isPicZero_bundle`: `P` is multiplicative in `A`.
* `AlgebraicGeometry.RigidifiedLineBundle.IsTensorLaw.nonempty_pullback_whiskerLeft_mul_iso`:
  `P` is multiplicative in `B`.
* `AlgebraicGeometry.RigidifiedLineBundle.IsTensorLaw.nonempty_pullback_axis_iso_unit`: `P` is
  trivial on `A × 0`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj GrpObj

noncomputable section

namespace AlgebraicGeometry

open Scheme Modules Scheme.LineClass

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A : Over (Spec (CommRingCat.of k))} [GrpObj A]
  [IsAbelianVariety A] {B : Over (Spec (CommRingCat.of k))} [GrpObj B]
  {P : RigidifiedLineBundle η[A] B}

/-- The class of the inverse image of a family along a pair of points. -/
def classAt (P : RigidifiedLineBundle η[A] B) {S : Over (Spec (CommRingCat.of k))}
    (a : S ⟶ A) (b : S ⟶ B) : S.left.LineClass :=
  along (lift a b) (LineClass.mk P.bundle.1 P.bundle.2)

omit [IsAbelianVariety A] [GrpObj B] in
theorem along_classAt {R S : Over (Spec (CommRingCat.of k))} (g : R ⟶ S) (a : S ⟶ A)
    (b : S ⟶ B) : along g (classAt P a b) = classAt P (g ≫ a) (g ≫ b) := by
  rw [classAt, classAt, along_along, comp_lift]

omit [IsAbelianVariety A] [GrpObj B] in
theorem mk_pullback_bundle {T : Over (Spec (CommRingCat.of k))} (f : T ⟶ B) :
    LineClass.mk (P.pullback f).bundle.1 (P.pullback f).bundle.2 =
      classAt P (fst A T) (snd A T ≫ f) := by
  change along (A ◁ f) (LineClass.mk P.bundle.1 P.bundle.2) = _
  rw [classAt]
  congr 1

omit [IsAbelianVariety A] [GrpObj B] in
/-- The rigidification: the class is trivial at the origin of `A`. -/
theorem classAt_one_left {S : Over (Spec (CommRingCat.of k))} (b : S ⟶ B) :
    classAt P (1 : S ⟶ A) b = 1 := by
  have h : along (sectionAlong η[A] B) (LineClass.mk P.bundle.1 P.bundle.2) = 1 :=
    mk_eq_one_iff.2 ⟨P.rigidification⟩
  have h' := congrArg (along b) h
  rw [along_along, along_one] at h'
  rw [classAt, ← h']
  congr 1
  ext <;> simp [sectionAlong, Hom.one_def]

omit [IsAbelianVariety A] [GrpObj B] in
/-- The class is trivial on a scheme with one point. -/
theorem classAt_eq_one_of_subsingleton {S : Over (Spec (CommRingCat.of k))} [Subsingleton S.left]
    (a : S ⟶ A) (b : S ⟶ B) : classAt P a b = 1 :=
  eq_one_of_subsingleton _

namespace RigidifiedLineBundle.IsTensorLaw

variable (hT : P.IsTensorLaw)

omit [IsAbelianVariety A]

include hT in
/-- The class is multiplicative in the point of the dual. -/
theorem classAt_mul_right {S : Over (Spec (CommRingCat.of k))} (a : S ⟶ A) (b b' : S ⟶ B) :
    classAt P a (b * b') = classAt P a b * classAt P a b' := by
  obtain ⟨e⟩ := hT S b b'
  have h : LineClass.mk (P.pullback (b * b')).bundle.1 (P.pullback (b * b')).bundle.2 =
      LineClass.mk _ (P.pullback b).bundle.2 * LineClass.mk _ (P.pullback b').bundle.2 :=
    mk_eq_mk_iff.2 ⟨e⟩
  simp only [mk_pullback_bundle] at h
  have := congrArg (along (lift a (𝟙 S))) h
  simpa only [along_mul, along_classAt, lift_fst, lift_snd_assoc, Category.id_comp] using this

include hT in
/-- The class is trivial at the origin of the parameter scheme. -/
theorem classAt_one_right {S : Over (Spec (CommRingCat.of k))} (a : S ⟶ A) :
    classAt P a (1 : S ⟶ B) = 1 :=
  mul_eq_left.1 ((hT.classAt_mul_right a 1 1).symm.trans (by rw [_root_.one_mul]))

include hT in
/-- The bundle is multiplicative in the parameter. -/
theorem nonempty_pullback_whiskerLeft_mul_iso :
    Nonempty ((Scheme.Modules.pullback (A ◁ μ[B]).left).obj P.bundle.1 ≅
      tensorObj ((Scheme.Modules.pullback (A ◁ fst B B).left).obj P.bundle.1)
        ((Scheme.Modules.pullback (A ◁ snd B B).left).obj P.bundle.1)) := by
  have h := hT (B ⊗ B) (fst B B) (snd B B)
  rwa [← MonObj.mul_eq_mul] at h

include hT in
/-- The bundle is trivial on `A × 0`. -/
theorem nonempty_pullback_axis_iso_unit :
    Nonempty ((Scheme.Modules.pullback (lift (𝟙 A) (toUnit A ≫ η[B])).left).obj P.bundle.1 ≅
      SheafOfModules.unit A.left.ringCatSheaf) := by
  have h := hT.classAt_one_right (𝟙 A)
  rw [classAt, Hom.one_def] at h
  exact mk_eq_one_iff.1 h

end RigidifiedLineBundle.IsTensorLaw

namespace IsDualAbelianVariety

variable (hP : IsDualAbelianVariety A B P) (hT : P.IsTensorLaw)

include hP hT in
/-- A morphism to the dual is determined by the class of the bundle it induces. -/
theorem eq_of_classAt_eq {T : Over (Spec (CommRingCat.of k))} {f g : T ⟶ B}
    (h : classAt P (fst A T) (snd A T ≫ f) = classAt P (fst A T) (snd A T ≫ g)) : f = g := by
  have key : classAt P (fst A T) (snd A T ≫ (f * g⁻¹)) = 1 := by
    rw [comp_mul, hT.classAt_mul_right, h, ← hT.classAt_mul_right, ← comp_mul, mul_inv_cancel,
      comp_one, hT.classAt_one_right]
  rw [← mk_pullback_bundle] at key
  exact mul_inv_eq_one.1 (hP.eq_one_of_pullback_iso_unit hT (mk_eq_one_iff.1 key))

include hP hT in
/-- A morphism to the dual is determined by the bundle it induces. -/
theorem eq_of_iso {T : Over (Spec (CommRingCat.of k))} {f g : T ⟶ B}
    (e : (P.pullback f).bundle.1 ≅ (P.pullback g).bundle.1) : f = g :=
  hP.eq_of_classAt_eq hT (by
    rw [← mk_pullback_bundle, ← mk_pullback_bundle]
    exact mk_eq_mk_iff.2 ⟨e⟩)

omit [GrpObj B] in
include hP in
/-- Over a point with values in a field the class is multiplicative in the point of `A`. -/
theorem classAt_mul_left_of_field {K : Type u} [Field K]
    {c : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)} (b : Over.mk c ⟶ B)
    {R : Over (Spec (CommRingCat.of k))} (x y : R ⟶ A) (t : R ⟶ Over.mk c) :
    classAt P (x * y) (t ≫ b) = classAt P x (t ≫ b) * classAt P y (t ≫ b) := by
  obtain ⟨-, ⟨φ⟩⟩ := hP.hasPicZeroFibres K c b
  have hL : ((Scheme.Modules.pullback (A ◁ b).left).obj P.bundle.1).IsInvertible :=
    P.bundle.2.pullback _
  have h : along (μ[A] ▷ Over.mk c) (LineClass.mk _ hL) =
      along (fst A A ▷ Over.mk c) (LineClass.mk _ hL) * along (snd A A ▷ Over.mk c) (LineClass.mk _ hL) :=
    mk_eq_mk_iff.2 ⟨φ⟩
  have hb : LineClass.mk _ hL = classAt P (fst A (Over.mk c)) (snd A (Over.mk c) ≫ b) :=
    mk_pullback_bundle b
  rw [hb] at h
  have := congrArg (along (lift (lift x y) t)) h
  simpa only [along_mul, along_classAt, whiskerRight_fst, whiskerRight_snd_assoc,
    whiskerRight_snd, lift_fst_assoc, lift_snd_assoc, lift_fst, lift_snd, Hom.mul_def] using this

variable [IsAbelianVariety B]

include hP hT in
/-- **The class is multiplicative in the point of `A`.** -/
theorem classAt_mul_left {S : Over (Spec (CommRingCat.of k))} (x y : S ⟶ A) (b : S ⟶ B) :
    classAt P (x * y) b = classAt P x b * classAt P y b := by
  let X := A ⊗ (A ⊗ B)
  let x₀ : X ⟶ A := fst A (A ⊗ B)
  let y₀ : X ⟶ A := snd A (A ⊗ B) ≫ fst A B
  let b₀ : X ⟶ B := snd A (A ⊗ B) ≫ snd A B
  suffices h : classAt P (x₀ * y₀) b₀ = classAt P x₀ b₀ * classAt P y₀ b₀ by
    have := congrArg (along (lift x (lift y b))) h
    simpa only [X, x₀, y₀, b₀, along_mul, along_classAt, comp_mul, lift_fst, lift_snd,
      lift_snd_assoc] using this
  -- the translates of the fibres, rigidified again
  obtain ⟨N, hN, hNc⟩ := mk_surjective (classAt P (x₀ * y₀) b₀ / classAt P y₀ b₀)
  obtain ⟨ρ⟩ : Nonempty ((Scheme.Modules.pullback (sectionAlong η[A] (A ⊗ B)).left).obj N ≅
      SheafOfModules.unit (A ⊗ B).left.ringCatSheaf) := by
    have h : along (sectionAlong η[A] (A ⊗ B)) (LineClass.mk N hN) = 1 := by
      rw [hNc, along_div, along_classAt, along_classAt, comp_mul, div_eq_one]
      congr 1
      simp [sectionAlong, x₀, ← Hom.one_def]
    exact mk_eq_one_iff.1 h
  let L : RigidifiedLineBundle η[A] (A ⊗ B) := ⟨⟨N, hN⟩, ρ⟩
  -- their fibres
  have hfib : ∀ (K : Type u) [Field K]
      (c : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of k)) (s : Over.mk c ⟶ A ⊗ B),
      along (A ◁ s) (LineClass.mk N hN) =
        classAt P (fst A (Over.mk c)) (snd A (Over.mk c) ≫ s ≫ snd A B) := by
    intro K _ c s
    have : Subsingleton (Over.mk c).left := inferInstanceAs (Subsingleton (PrimeSpectrum K))
    have h₁ : classAt P (snd A (Over.mk c) ≫ s ≫ fst A B)
        (snd A (Over.mk c) ≫ s ≫ snd A B) = 1 := by
      rw [← along_classAt, classAt_eq_one_of_subsingleton, along_one]
    rw [hNc, along_div, along_classAt, along_classAt, comp_mul]
    simp only [x₀, y₀, b₀, whiskerLeft_fst, whiskerLeft_snd_assoc]
    rw [hP.classAt_mul_left_of_field (s ≫ snd A B) _ _ (snd A (Over.mk c)), h₁, _root_.mul_one,
      div_one]
  have hpic : HasPicZeroFibres L.bundle.1 := fun K _ c s ↦ by
    have h := hfib K c s
    rw [← mk_pullback_bundle] at h
    obtain ⟨e⟩ := (mk_eq_mk_iff (hL := hN.pullback (A ◁ s).left)).1 h
    exact (hP.hasPicZeroFibres K c (s ≫ snd A B)).of_iso e.symm
  obtain ⟨f, ⟨e, -⟩, -⟩ := hP.universal (A ⊗ B) L hpic
  have hf : classAt P (fst A (A ⊗ B)) (snd A (A ⊗ B) ≫ f) = LineClass.mk N hN := by
    rw [← mk_pullback_bundle]
    exact mk_eq_mk_iff.2 ⟨e⟩
  -- the classifying morphism is the projection
  obtain rfl : f = snd A B := by
    have : IsProper A.hom := IsAbelianVariety.toIsProper
    have : IsProper B.hom := IsAbelianVariety.toIsProper
    have : IsReduced B.left :=
      GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian B.hom
    have : IsLocallyNoetherian B.left := LocallyOfFiniteType.isLocallyNoetherian B.hom
    have : IsReduced (A ⊗ B).left := inferInstanceAs (IsReduced (Limits.pullback A.hom B.hom))
    ext1
    refine ext_of_fromSpecResidueField_eq _ _ B.hom Set.univ dense_univ (fun p _ ↦ ?_)
      (by rw [Over.w, Over.w])
    let c : Spec ((A ⊗ B).left.residueField p) ⟶ Spec (CommRingCat.of k) :=
      (A ⊗ B).left.fromSpecResidueField p ≫ (A ⊗ B).hom
    let s : Over.mk c ⟶ A ⊗ B := Over.homMk ((A ⊗ B).left.fromSpecResidueField p) rfl
    suffices s ≫ f = s ≫ snd A B from congrArg CommaMorphism.left this
    refine hP.eq_of_classAt_eq hT ?_
    have h := congrArg (along (A ◁ s)) hf
    rw [hfib ((A ⊗ B).left.residueField p) c s, along_classAt, whiskerLeft_fst,
      whiskerLeft_snd_assoc] at h
    exact h
  rw [hNc] at hf
  exact div_eq_iff_eq_mul.1 hf.symm

include hP hT in
/-- **The Poincaré bundle is multiplicative in `A`**: over `A × A × B` its inverse image under
addition is the tensor product of its inverse images under the projections. -/
theorem isPicZero_bundle : IsPicZero A P.bundle.1 := by
  have h : along (μ[A] ▷ B) (LineClass.mk P.bundle.1 P.bundle.2) =
      along (fst A A ▷ B) (LineClass.mk P.bundle.1 P.bundle.2) *
        along (snd A A ▷ B) (LineClass.mk P.bundle.1 P.bundle.2) := by
    have h := hP.classAt_mul_left hT (fst (A ⊗ A) B ≫ fst A A) (fst (A ⊗ A) B ≫ snd A A)
      (snd (A ⊗ A) B)
    rw [← comp_mul, ← MonObj.mul_eq_mul] at h
    convert h using 2 <;> unfold classAt <;> congr 2
  exact ⟨P.bundle.2, mk_eq_mk_iff.1 h⟩

end IsDualAbelianVariety

end AlgebraicGeometry
