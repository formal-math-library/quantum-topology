/-
Monoidal autoequivalences that fix every object and differ from the identity.
-/
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Monoidal autoequivalences that fix every object

A monoidal functor that fixes every object can differ from the identity in two ways.

* The functor is isomorphic to the identity, but not as a monoidal functor: the tensorator is a
  2-cocycle of the Klein four-group that is not symmetric.
* There are isomorphisms with the identity, compatible with tensor products, but no natural ones:
  the entries of complex matrices are conjugated.

## Main results

* `Checks.ObjectwiseIdentity.exists_iso_not_isMonoidal`: the first way.
* `Checks.ObjectwiseIdentity.exists_tensor_isos_not_natural`: the second way.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorCat groupCohomology

namespace Checks.ObjectwiseIdentity

section Twist

/-- A bicharacter of the Klein four-group that is not symmetric. -/
def sign (a b : ℤˣ × ℤˣ) : ℤˣ :=
  if a.1 = -1 then b.2 else 1

theorem sign_mul_sign : ∀ a b c : ℤˣ × ℤˣ,
    sign b c * sign a (b * c) = sign a b * sign (a * b) c := by
  decide

/-- The bicharacter with rational values. -/
def twist (a b : ℤˣ × ℤˣ) : ℚˣ :=
  Units.map (Int.castRingHom ℚ : ℤ →* ℚ) (sign a b)

theorem twist_mul_twist (a b c : ℤˣ × ℤˣ) :
    (1 : mulCocycles₃ (ℤˣ × ℤˣ) ℚˣ).1 a b c * twist b c * twist a (b * c) =
      (1 : mulCocycles₃ (ℤˣ × ℤˣ) ℚˣ).1 a b c * twist a b * twist (a * b) c := by
  have h : twist b c * twist a (b * c) = twist a b * twist (a * b) c := by
    rw [twist, twist, ← map_mul, sign_mul_sign, map_mul]
    rfl
  rw [mul_assoc, h, mul_assoc]

/-- Rational vector spaces graded by the Klein four-group. -/
abbrev KleinSpaces : Type 1 :=
  VecG ℚ (1 : mulCocycles₃ (ℤˣ × ℤˣ) ℚˣ)

/-- The identity functor of the graded vector spaces. -/
def retensor : KleinSpaces ⥤ KleinSpaces :=
  VecG.relabel 1

/-- The bicharacter as tensorator of the identity functor. -/
instance retensorMonoidal : retensor.Monoidal :=
  VecG.relabelMonoidal twist twist_mul_twist

instance retensor_isEquivalence : retensor.IsEquivalence :=
  VecG.relabel_isEquivalence

theorem isRightExactLinear_retensor : IsRightExactLinear ℚ retensor :=
  ⟨VecG.relabel_additive, VecG.relabel_linear, inferInstance⟩

/-- The functor fixes objects and morphisms. -/
def retensorIso : retensor ≅ 𝟭 KleinSpaces :=
  NatIso.ofComponents (fun X => Iso.refl X) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- The exchange of the factors of a product of two lines. -/
def exchange (g h : ℤˣ × ℤˣ) :
    VecG.single ℚ (1 : mulCocycles₃ (ℤˣ × ℤˣ) ℚˣ) g ⊗ VecG.single ℚ 1 h ⟶
      VecG.single ℚ (1 : mulCocycles₃ (ℤˣ × ℤˣ) ℚˣ) h ⊗ VecG.single ℚ 1 g :=
  VecG.mono (Equiv.prodComm PUnit PUnit) (fun _ => mul_comm _ _) fun _ => 1

theorem not_isMonoidal (e : retensor ≅ 𝟭 KleinSpaces) :
    ¬ ∀ X Y, μ retensor X Y ≫ e.hom.app (X ⊗ Y) = e.hom.app X ⊗ₘ e.hom.app Y := by
  intro he
  let o : PUnit × PUnit := (PUnit.unit, PUnit.unit)
  let L (g : ℤˣ × ℤˣ) : KleinSpaces := VecG.single ℚ 1 g
  have key (g h : ℤˣ × ℤˣ) : (twist g h : ℚ) * VecG.mat (e.hom.app (L g ⊗ L h)) o o =
      VecG.mat (e.hom.app (L g)) PUnit.unit PUnit.unit *
        VecG.mat (e.hom.app (L h)) PUnit.unit PUnit.unit := by
    have h₁ := congrArg (fun f => VecG.mat f o o) (he (L g) (L h))
    have h₂ := VecG.mat_mono_comp (X := L g ⊗ L h) (Y := L g ⊗ L h) (Equiv.refl _)
      (VecG.degPreserving_tensorator (ω' := 1) (L g) (L h)) (fun p => (twist g h : ℚ))
      (e.hom.app (L g ⊗ L h)) o o
    exact h₂.symm.trans h₁
  have swap (g h : ℤˣ × ℤˣ) : VecG.mat (e.hom.app (L h ⊗ L g)) o o =
      VecG.mat (e.hom.app (L g ⊗ L h)) o o := by
    have h₁ := congrArg (fun f => VecG.mat f o o) (e.hom.naturality (exchange g h))
    have h₂ := VecG.mat_mono_comp (X := L g ⊗ L h) (Y := L h ⊗ L g) (Equiv.prodComm PUnit PUnit)
      (fun _ => mul_comm _ _) (fun _ => (1 : ℚ)) (e.hom.app (L h ⊗ L g)) o o
    have h₃ := VecG.mat_comp_mono (e.hom.app (L g ⊗ L h)) (Z := L h ⊗ L g)
      (Equiv.prodComm PUnit PUnit) (fun _ => mul_comm _ _) (fun _ => (1 : ℚ)) o o
    exact (one_mul _).symm.trans (h₂.symm.trans (h₁.trans (h₃.trans (mul_one _))))
  have hne : VecG.mat (e.hom.app (L (-1, 1) ⊗ L (1, -1))) o o ≠ 0 := by
    intro h₀
    have h₁ := congrArg (fun f => VecG.mat f o o) (e.hom_inv_id_app (L (-1, 1) ⊗ L (1, -1)))
    have h₂ := VecG.mat_comp_apply (e.hom.app (L (-1, 1) ⊗ L (1, -1)))
      (e.inv.app (L (-1, 1) ⊗ L (1, -1))) o o
    have h₃ : (0 : ℚ) = 1 := by
      refine Eq.trans ?_ ((h₂.symm.trans h₁).trans
        (VecG.mat_id_apply_self (L (-1, 1) ⊗ L (1, -1)) o))
      refine (Finset.sum_eq_zero fun j _ => ?_).symm
      obtain rfl : j = o := rfl
      exact (congrArg (· * _) h₀).trans (zero_mul _)
    exact absurd h₃ zero_ne_one
  have h := (congrArg (_ * ·) (swap (-1, 1) (1, -1))).symm.trans
    ((key (1, -1) (-1, 1)).trans ((mul_comm _ _).trans (key (-1, 1) (1, -1)).symm))
  exact absurd (mul_right_cancel₀ hne h) (by norm_num [twist, sign])

/-- A monoidal autoequivalence of a semisimple category can be isomorphic to the identity without
any isomorphism being compatible with tensor products. -/
theorem exists_iso_not_isMonoidal :
    ∃ (C : FinTensorCat.{0, 0, 1} ℚ) (_ : IsSemisimple C.carrier) (F : C.carrier ⥤ C.carrier)
      (_ : F.Monoidal) (_ : F.IsEquivalence), IsRightExactLinear ℚ F ∧
        Nonempty (F ≅ 𝟭 C.carrier) ∧ ∀ e : F ≅ 𝟭 C.carrier,
          ¬ ∀ X Y, μ F X Y ≫ e.hom.app (X ⊗ Y) = e.hom.app X ⊗ₘ e.hom.app Y :=
  ⟨FinTensorCat.vecG ℚ 1, VecG.isFusion.toIsMultifusion.toIsSemisimple, retensor,
    retensorMonoidal, retensor_isEquivalence, isRightExactLinear_retensor, ⟨retensorIso⟩,
    not_isMonoidal⟩

end Twist

section Conjugation

/-- Complex matrices. -/
abbrev Matrices : Type 1 :=
  VecG ℂ (1 : mulCocycles₃ Unit ℂˣ)

/-- Complex matrices are linear over the real numbers. -/
instance : Linear ℝ Matrices where
  homModule _ _ := inferInstance
  smul_comp X Y Z r f g := Linear.smul_comp X Y Z (r : ℂ) f g
  comp_smul X Y Z f r g := Linear.comp_smul X Y Z f (r : ℂ) g

instance : MonoidalLinear ℝ Matrices where
  whiskerLeft_smul X _ _ r f := MonoidalLinear.whiskerLeft_smul X (r : ℂ) f
  smul_whiskerRight r _ _ f X := MonoidalLinear.smul_whiskerRight (r : ℂ) f X

/-- Complex matrices as a finite tensor category over the real numbers. -/
def matrices : FinTensorCat.{0, 0, 1} ℝ where
  carrier := Matrices
  isFiniteAbelian :=
    { (IsMultifusion.toIsFiniteAbelian (h := VecG.isFusion.toIsMultifusion) :
        IsFiniteAbelian ℂ Matrices) with
      finite_hom := fun X Y => by
        have := VecG.isFusion (k := ℂ) (ω := (1 : mulCocycles₃ Unit ℂˣ)).finite_hom X Y
        exact Module.Finite.trans ℂ (X ⟶ Y) }
  tensor_bilinear := isRightExactBilinear_curriedTensor_of_rigid ℝ _
    (VecG.isFusion (k := ℂ) (ω := (1 : mulCocycles₃ Unit ℂˣ))).rigid
  rigid := (VecG.isFusion (k := ℂ) (ω := (1 : mulCocycles₃ Unit ℂˣ))).rigid

/-- The conjugate of a matrix. -/
def conjMap {X Y : Matrices} (f : X ⟶ Y) : X ⟶ Y :=
  VecG.ofMat ((VecG.mat f).map (starRingEnd ℂ)) fun _ _ h =>
    (congrArg (starRingEnd ℂ) (VecG.mat_eq_zero f h)).trans (map_zero _)

theorem mat_conjMap {X Y : Matrices} (f : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    VecG.mat (conjMap f) i j = starRingEnd ℂ (VecG.mat f i j) :=
  rfl

theorem conjMap_id (X : Matrices) : conjMap (𝟙 X) = 𝟙 X :=
  VecG.hom_ext fun i j => by
    rw [mat_conjMap, VecG.mat_id_apply]
    split_ifs <;> simp

theorem conjMap_comp {X Y Z : Matrices} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjMap (f ≫ g) = conjMap f ≫ conjMap g :=
  VecG.hom_ext fun i j => by
    rw [mat_conjMap, VecG.mat_comp_apply, VecG.mat_comp_apply, map_sum]
    simp_rw [map_mul]
    rfl

theorem conjMap_tensorHom {X₁ Y₁ X₂ Y₂ : Matrices} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    conjMap (f ⊗ₘ g) = conjMap f ⊗ₘ conjMap g :=
  VecG.hom_ext fun p q => map_mul (starRingEnd ℂ) (VecG.mat f p.1 q.1) (VecG.mat g p.2 q.2)

/-- Permutation matrices are real. -/
theorem conjMap_mono {X Y : Matrices} (e : X.ι ≃ Y.ι) (he : VecG.Obj.DegPreserving X Y e)
    (s : X.ι → ℂ) (hs : ∀ i, starRingEnd ℂ (s i) = s i) :
    conjMap (VecG.mono e he s) = VecG.mono e he s :=
  VecG.hom_ext fun i j => by
    change starRingEnd ℂ (if e i = j then s i else 0) = if e i = j then s i else 0
    split_ifs
    · exact hs i
    · exact map_zero _

/-- The conjugation of the entries of complex matrices, which fixes every object. -/
def conj : Matrices ⥤ Matrices where
  obj X := X
  map := conjMap
  map_id := conjMap_id
  map_comp := conjMap_comp

/-- Conjugation commutes with tensor products. -/
instance conjMonoidal : conj.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun {X Y} f Z => by
        change conjMap f ▷ Z ≫ 𝟙 (Y ⊗ Z) = 𝟙 (X ⊗ Z) ≫ conjMap (f ▷ Z)
        rw [← tensorHom_id f Z, conjMap_tensorHom, conjMap_id, tensorHom_id, Category.comp_id,
          Category.id_comp]
      μIso_hom_natural_right := fun {X Y} Z f => by
        change Z ◁ conjMap f ≫ 𝟙 (Z ⊗ Y) = 𝟙 (Z ⊗ X) ≫ conjMap (Z ◁ f)
        rw [← id_tensorHom Z f, conjMap_tensorHom, conjMap_id, id_tensorHom, Category.comp_id,
          Category.id_comp]
      associativity := fun X Y Z => by
        change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 ((X ⊗ Y) ⊗ Z) ≫ conjMap (α_ X Y Z).hom =
          (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 (X ⊗ Y ⊗ Z)
        rw [show conjMap (α_ X Y Z).hom = (α_ X Y Z).hom from
          conjMap_mono _ (VecG.degPreserving_prodAssoc X Y Z) _ fun _ => map_one _]
        simp
      left_unitality := fun X => by
        change (λ_ X).hom = 𝟙 (𝟙_ Matrices) ▷ X ≫ 𝟙 (𝟙_ Matrices ⊗ X) ≫ conjMap (λ_ X).hom
        rw [show conjMap (λ_ X).hom = (λ_ X).hom from
          conjMap_mono _ (VecG.degPreserving_punitProd X) _ fun _ => by simp]
        simp
      right_unitality := fun X => by
        change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ Matrices) ≫ 𝟙 (X ⊗ 𝟙_ Matrices) ≫ conjMap (ρ_ X).hom
        rw [show conjMap (ρ_ X).hom = (ρ_ X).hom from
          conjMap_mono _ (VecG.degPreserving_prodPUnit X) _ fun _ => map_one _]
        simp }

instance conj_isEquivalence : conj.IsEquivalence where
  faithful := ⟨fun {_ _} _ _ h => VecG.hom_ext fun i j => (starRingEnd ℂ).injective
    (congrFun (congrFun (congrArg VecG.mat h) i) j)⟩
  full := ⟨fun {_ _} g => ⟨conjMap g, VecG.hom_ext fun _ _ => Complex.conj_conj _⟩⟩
  essSurj := ⟨fun X => ⟨X, ⟨Iso.refl X⟩⟩⟩

theorem isRightExactLinear_conj : IsRightExactLinear ℝ conj :=
  ⟨⟨fun {_ _ f _} => VecG.hom_ext fun i j => map_add (starRingEnd ℂ) (VecG.mat f i j) _⟩,
    ⟨fun {_ _} f r => VecG.hom_ext fun i j =>
      (map_mul (starRingEnd ℂ) (r : ℂ) (VecG.mat f i j)).trans
        (congrArg (· * _) (Complex.conj_ofReal r))⟩, inferInstance⟩

theorem isEmpty_iso_conj : IsEmpty (conj ≅ 𝟭 Matrices) := by
  refine ⟨fun e => ?_⟩
  let o : PUnit := PUnit.unit
  let U : Matrices := 𝟙_ Matrices
  have comp (f g : U ⟶ U) : VecG.mat (f ≫ g) o o = VecG.mat f o o * VecG.mat g o o :=
    (VecG.mat_comp_apply f g o o).trans
      (Fintype.sum_unique fun j : PUnit => VecG.mat f o j * VecG.mat g j o)
  let a : U ⟶ U := e.hom.app U
  let b : U ⟶ U := e.inv.app U
  have hI : VecG.mat (Complex.I • 𝟙 U) o o = Complex.I := by
    rw [VecG.mat_smul_apply, VecG.mat_id_apply_self, mul_one]
  have nat : conjMap (Complex.I • 𝟙 U) ≫ a = a ≫ (Complex.I • 𝟙 U) :=
    e.hom.naturality (Complex.I • 𝟙 U)
  have inv : a ≫ b = 𝟙 U := e.hom_inv_id_app U
  have h₁ := congrArg (fun f => VecG.mat f o o) nat
  have h₂ := congrArg (fun f => VecG.mat f o o) inv
  simp only [comp, mat_conjMap, hI, Complex.conj_I, VecG.mat_id_apply_self] at h₁ h₂
  have h₃ : 2 * Complex.I * VecG.mat a o o = 0 := by linear_combination -h₁
  have h₄ : VecG.mat a o o = 0 := (mul_eq_zero.1 h₃).resolve_left (by simp)
  rw [h₄, zero_mul] at h₂
  exact zero_ne_one h₂

/-- There can be isomorphisms between a monoidal autoequivalence of a semisimple category and the
identity that are compatible with tensor products, but no natural ones. -/
theorem exists_tensor_isos_not_natural :
    ∃ (C : FinTensorCat.{0, 0, 1} ℝ) (_ : IsSemisimple C.carrier) (F : C.carrier ⥤ C.carrier)
      (_ : F.Monoidal) (_ : F.IsEquivalence), IsRightExactLinear ℝ F ∧
        (∃ e : ∀ X, F.obj X ≅ X, (∀ X Y, μ F X Y ≫ (e (X ⊗ Y)).hom = (e X).hom ⊗ₘ (e Y).hom) ∧
          ε F ≫ (e (𝟙_ C.carrier)).hom = 𝟙 (𝟙_ C.carrier)) ∧ IsEmpty (F ≅ 𝟭 C.carrier) :=
  ⟨matrices, (VecG.isFusion (k := ℂ)).toIsMultifusion.toIsSemisimple, conj, conjMonoidal,
    conj_isEquivalence, isRightExactLinear_conj,
    ⟨fun X => Iso.refl X, fun X Y => (Category.comp_id (𝟙 (X ⊗ Y))).trans
      (id_tensorHom_id X Y).symm, Category.comp_id (𝟙 (𝟙_ Matrices))⟩, isEmpty_iso_conj⟩

end Conjugation

end Checks.ObjectwiseIdentity

end
