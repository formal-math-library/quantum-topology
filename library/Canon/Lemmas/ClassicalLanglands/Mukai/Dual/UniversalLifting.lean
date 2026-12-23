import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.UniversalLocal
import Canon.Lemmas.ClassicalLanglands.Mukai.Dual.UniversalSpread

/-!
# Classifying families over algebras of finite type

Let `(B, P)` be an additive family of bundles in `Pic⁰` of an abelian variety `A`, `B` an abelian
variety of the dimension of `A`, trivial only at the origin and attaining every bundle in `Pic⁰`
over the rational points. A rigidified family over an algebra of finite type is induced from `P`
near every rational point at which it lies in `Pic⁰`; so a family over any affine scheme which has
such a model is induced from `P`.

## Main results

* `AlgebraicGeometry.exists_nbhd_lift_of_isPicZero`.
* `AlgebraicGeometry.exists_along_eq_of_model`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace Opposite
  Limits

noncomputable section

namespace AlgebraicGeometry

open Scheme (LineClass)
open Scheme.LineClass Scheme.Modules ClassicalLanglands DerivedGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {A B : Over (Spec (CommRingCat.of k))} [GrpObj A] [IsAbelianVariety A] [GrpObj B]
  [IsAbelianVariety B] {P : RigidifiedLineBundle η[A] B} (hpic : HasPicZeroFibres P.bundle.1)
  (hT : P.IsTensorLaw) (hzero : ∀ y : 𝟙_ _ ⟶ B, along (A ◁ y) P.lineClass = 1 → y = 1)
  {g : ℕ} (hg : topologicalKrullDim A.left = g) (hB : topologicalKrullDim B.left = g)
  (hpts : ∀ L : RigidifiedLineBundle η[A] (𝟙_ (Over (Spec (CommRingCat.of k)))),
    IsPicZero A L.bundle.1 → ∃ b : 𝟙_ _ ⟶ B, along (A ◁ b) P.lineClass = L.lineClass)

include hpic hT hzero hg hB hpts

set_option maxHeartbeats 1000000 in
-- morphisms into products are slow to unify
/-- A family over an algebra of finite type is induced from `P` near a rational point at which it
lies in `Pic⁰`. -/
theorem exists_nbhd_lift_of_isPicZero {C : CommRingCat.{u}} {φ : CommRingCat.of k ⟶ C}
    (hφ : φ.hom.FiniteType) (L : RigidifiedLineBundle η[A] (Over.mk (Spec.map φ)))
    {ψ : C ⟶ CommRingCat.of k} (hψ : φ ≫ ψ = 𝟙 _)
    (hL : IsPicZero A (L.pullback (retractionPoint ψ hψ)).bundle.1) :
    ∃ U : (Over.mk (Spec.map φ)).left.Opens,
      (∀ x : (Over.mk (Spec.map φ)).left, x.asIdeal ≤ RingHom.ker ψ.hom → x ∈ U) ∧
      ∃ f : Over.mk (U.ι ≫ Spec.map φ) ⟶ B,
        along (A ◁ f) P.lineClass =
          along (A ◁ openInclusion (Y := Over.mk (Spec.map φ)) U) L.lineClass := by
  have : IsProper B.hom := IsAbelianVariety.toIsProper
  have : (RingHom.ker ψ.hom).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun a ↦ ⟨φ a, congr($(hψ) a)⟩
  let := φ.hom.toAlgebra
  have : Algebra.FiniteType k C := hφ
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing k C
  -- twist by a point
  obtain ⟨b, hb⟩ := hpts _ hL
  let T := Over.mk (Spec.map φ)
  let pt : 𝟙_ _ ⟶ T := retractionPoint ψ hψ
  have hpt : pt ≫ toUnit T ≫ b = b := by
    rw [← Category.assoc, toUnit_unique (pt ≫ toUnit T) (𝟙 _), Category.id_comp]
  obtain ⟨L', hL'⟩ := exists_rigidifiedLineBundle_lineClass_eq
    (L.lineClass / along (A ◁ (toUnit T ≫ b)) P.lineClass) (by
      rw [along_div, L.along_sectionAlong_lineClass, P.along_sectionAlong_along, div_one])
  have hL'0 : along (A ◁ pt) L'.lineClass = 1 := by
    rw [hL', along_div, along_along (A ◁ pt) (A ◁ (toUnit T ≫ b)),
      ← MonoidalCategory.whiskerLeft_comp, hpt, hb, div_eq_one]
    rfl
  obtain ⟨f₁, hf₁⟩ := exists_lift_along_eq_of_trivial_point hpic hT hzero hg hB hφ L' hψ hL'0
  let Cp := CommRingCat.of (Localization.AtPrime (RingHom.ker ψ.hom))
  let Z := Over.mk (Spec.map (φ ≫ CommRingCat.ofHom
    (algebraMap C (Localization.AtPrime (RingHom.ker ψ.hom)))))
  let j : Z ⟶ T := Over.homMk (Spec.map (CommRingCat.ofHom
    (algebraMap C (Localization.AtPrime (RingHom.ker ψ.hom))))) (by simp [Z, T])
  have hf : along (A ◁ (f₁ * (j ≫ toUnit T ≫ b))) P.lineClass = along (A ◁ j) L.lineClass := by
    rw [hT.along_whiskerLeft_mul, hf₁, hL', along_div,
      MonoidalCategory.whiskerLeft_comp A j (toUnit T ≫ b), ← along_along, div_mul_cancel]
  -- the local ring is the stalk
  let z : T.left := (⟨RingHom.ker ψ.hom, inferInstance⟩ : PrimeSpectrum C)
  let z' : PrimeSpectrum C := ⟨RingHom.ker ψ.hom, inferInstance⟩
  let : Algebra C ((Spec.structureSheaf C).presheaf.stalk z') := StructureSheaf.stalkAlgebra C z'
  have : IsLocalization.AtPrime ((Spec.structureSheaf C).presheaf.stalk z')
      (RingHom.ker ψ.hom) := StructureSheaf.IsLocalization.to_stalk C z'
  let σ : Cp ⟶ T.left.presheaf.stalk z := CommRingCat.ofHom
    (S := (Spec.structureSheaf C).presheaf.stalk z')
    (IsLocalization.lift (M := (RingHom.ker ψ.hom).primeCompl)
      (g := algebraMap C ((Spec.structureSheaf C).presheaf.stalk z'))
      fun s ↦ IsLocalization.map_units _ s)
  have hσ : Spec.map σ ≫ j.left = T.left.fromSpecStalk z := by
    change Spec.map σ ≫ Spec.map (CommRingCat.ofHom (algebraMap C _)) = (Spec C).fromSpecStalk z'
    rw [← Spec.map_comp, Spec.fromSpecStalk_eq']
    congr 1
    ext c
    exact IsLocalization.lift_eq _ c
  let u : (algSpec (CommRingCat.of k)).obj (op (stalkRing T z)) ⟶ Z :=
    Over.homMk (Spec.map σ) (by
      rw [← Over.w (stalkPoint T z), ← Over.w j, ← Category.assoc, hσ]
      rfl)
  have : IsLocallyNoetherian T.left := inferInstanceAs (IsLocallyNoetherian (Spec C))
  obtain ⟨U, hzU, f, hf'⟩ := exists_nbhd_along_eq L.lineClass z j _ u
    (Over.OverMorphism.ext hσ) hf
  exact ⟨U, fun x hx ↦ ((PrimeSpectrum.le_iff_specializes x z').1 hx).mem_open U.2 hzU, f, hf'⟩

set_option maxHeartbeats 1000000 in
-- morphisms into products are slow to unify
/-- A family over an affine scheme coming from an algebra of finite type, with a rational point in
`Pic⁰` below every point, is induced from `P`. -/
theorem exists_along_eq_of_model {S C : CommRingCat.{u}} {φS : CommRingCat.of k ⟶ S}
    {φ : CommRingCat.of k ⟶ C} {ρ : C ⟶ S} (hρ : φ ≫ ρ = φS) (hφ : φ.hom.FiniteType)
    (L : RigidifiedLineBundle η[A] (Over.mk (Spec.map φ)))
    (hL : ∀ x : Spec S, ∃ (ψ : C ⟶ CommRingCat.of k) (hψ : φ ≫ ψ = 𝟙 _),
      (Spec.map ρ x).asIdeal ≤ RingHom.ker ψ.hom ∧
      IsPicZero A (L.pullback (retractionPoint ψ hψ)).bundle.1) :
    ∃ f : Over.mk (Spec.map φS) ⟶ B, along (A ◁ f) P.lineClass =
      along (A ◁ (Over.homMk (Spec.map ρ) (by simp [← Spec.map_comp, hρ]) :
        Over.mk (Spec.map φS) ⟶ Over.mk (Spec.map φ))) L.lineClass := by
  have : IsProper B.hom := IsAbelianVariety.toIsProper
  let t : Over.mk (Spec.map φS) ⟶ Over.mk (Spec.map φ) :=
    Over.homMk (Spec.map ρ) (by simp [← Spec.map_comp, hρ])
  refine exists_along_eq_of_locally hT hzero _ (L.along_sectionAlong_along t) fun x ↦ ?_
  obtain ⟨ψ, hψ, hx, hψL⟩ := hL x
  obtain ⟨U, hU, f, hf⟩ :=
    exists_nbhd_lift_of_isPicZero hpic hT hzero hg hB hpts hφ L hψ hψL
  refine ⟨t.left ⁻¹ᵁ U, hU _ hx, openRestriction t le_rfl ≫ f, ?_⟩
  rw [MonoidalCategory.whiskerLeft_comp, ← along_along]
  refine (congrArg (along (A ◁ openRestriction t le_rfl)) hf).trans ?_
  rw [along_along, along_along, ← MonoidalCategory.whiskerLeft_comp,
    ← MonoidalCategory.whiskerLeft_comp, openRestriction_comp_inclusion]

end AlgebraicGeometry
