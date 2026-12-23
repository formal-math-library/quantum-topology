/-
Tests for the algebra underlying an algebra of bimodules over the pair.
-/
import Canon.DefectTQFT.Walls.LabelAlgebra
import Canon.Lemmas.DefectTQFT.Walls.Labels.RoundTrip
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.DoubleBraiding
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.ToricModels
import Canon.Lemmas.DefectTQFT.Walls.Labels.Symmetry
import Canon.Lemmas.DefectTQFT.Walls.OppositeLabel
import Canon.Lemmas.TensorCat.AlgebraOverModels
import Canon.Lemmas.TensorCat.DomainWallModels
import Canon.Lemmas.TensorCat.UnitBimoduleWalls
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Tests of the algebra underlying an algebra of bimodules over the pair

* Reading the algebra of bimodules of an algebra over the pair gives that algebra back, so every
  algebra over the pair is one read from the category of bimodules.
* The opposite of an algebra read back is one read over the pair in the other order, and over
  two copies of the pairs the pairs are read from an algebra of bimodules other than the unit.
* Product and unit come by the lax monoidal functor to underlying objects; product and coproduct
  see only the image of the projector and carry no factor.
* The object and the actions are those of the bimodule, so reading loses no bimodule; a zero
  bimodule gives a zero algebra, and Δ-separability and symmetry are kept.
* The unit of the category of bimodules has `η_A ≫ ε_A` times `η_B ≫ ε_B` as unit followed by
  counit.
* The product under the unit algebra of bimodules is `A ⊗ B` with `B` crossing under, and `A`
  crosses over.  In the toric code, whose braiding is not symmetric, the product under the unit
  over `𝟙 ⊕ e` and `𝟙 ⊕ m` does not allow the opposite crossing.
* Over the pairs and the field the lines of the two coordinates stay different, and over two
  copies of the field the algebra `ℚ` with counit two keeps that counit: it is not the
  algebra of the counit one.
-/

noncomputable section

namespace DefectTQFT.LabelAlgebraSanity

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat AlgebraOverModels

universe v u

section General

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [BraidedCategory E]
  [IsIdempotentComplete E] {A B : E} [FrobeniusObj A] [FrobeniusObj B] [IsCommMonObj A]
  [IsCommMonObj B] (hA : Δ[A] ≫ μ[A] = 𝟙 A) (hB : Δ[B] ≫ μ[B] = 𝟙 B)

open BimodulesOverPair Walls

/-- An algebra over the pair is read back from its algebra of bimodules. -/
theorem underlyingAlgebra_labelObj (F : FrobeniusAlgebraOver A B) :
    letI := labelFrobeniusObj hA hB F
    underlyingAlgebra hA hB (labelObj hA hB F) = F :=
  Walls.underlyingAlgebra_labelObj hA hB F

/-- Reading keeps the bimodule: that of the algebra underneath is the one given. -/
theorem labelObj_underlyingAlgebra (Ψ : BimodulesOverPair hA hB) [FrobeniusObj Ψ] :
    labelObj hA hB (underlyingAlgebra hA hB Ψ) = Ψ :=
  rfl

/-- The algebra underneath is zero exactly when the bimodule is. -/
theorem isZero_underlyingAlgebra_iff [Preadditive E] [MonoidalPreadditive E]
    (Ψ : BimodulesOverPair hA hB) [FrobeniusObj Ψ] :
    Limits.IsZero (underlyingAlgebra hA hB Ψ).obj ↔ Limits.IsZero Ψ :=
  (isZero_bimodulesOverPair_iff hA hB Ψ).symm

/-- Reading keeps Δ-separability. -/
theorem comul_mul_underlyingAlgebra (Ψ : BimodulesOverPair hA hB) [FrobeniusObj Ψ]
    (h : Δ[Ψ] ≫ μ[Ψ] = 𝟙 Ψ) :
    Δ[(underlyingAlgebra hA hB Ψ).obj] ≫ μ[(underlyingAlgebra hA hB Ψ).obj] = 𝟙 _ :=
  underlyingAlgebra_comul_mul hA hB Ψ h

/-- Reading keeps Δ-separable symmetric algebras Δ-separable symmetric. -/
theorem isDeltaSeparableSymmetric_underlyingAlgebra [RightRigidCategory E] [PivotalCategoryB E]
    (sA : IsDeltaSeparableSymmetric A) (sB : IsDeltaSeparableSymmetric B)
    (Ψ : BimodulesOverPair hA hB) [FrobeniusObj Ψ]
    (h : letI := pivotalCategory hA hB sA sB; IsDeltaSeparableSymmetric Ψ) :
    IsDeltaSeparableSymmetric (underlyingAlgebra hA hB Ψ).obj :=
  Walls.isDeltaSeparableSymmetric_underlyingAlgebra hA hB sA sB Ψ h

/-- The product of the algebra read in `E` does not see the part of `Ψ ⊗ Ψ` that the projector
removes, so it does not depend on the chosen image of the projector. -/
theorem pairProjector_mul_underlyingAlgebra (Ψ : BimodulesOverPair hA hB) [FrobeniusObj Ψ] :
    pairProjector (underlyingBimod hA hB Ψ) (underlyingBimod hA hB Ψ) ≫
        μ[(underlyingAlgebra hA hB Ψ).obj] = μ[(underlyingAlgebra hA hB Ψ).obj] :=
  pairProjector_comp _ _ hA hB _ (label_mul_balanced (underlyingAlgebra hA hB Ψ))

/-- The coproduct read in `E` takes its values in the image of the projector. -/
theorem comul_underlyingAlgebra_pairProjector (Ψ : BimodulesOverPair hA hB) [FrobeniusObj Ψ] :
    Δ[(underlyingAlgebra hA hB Ψ).obj] ≫
        pairProjector (underlyingBimod hA hB Ψ) (underlyingBimod hA hB Ψ) =
      Δ[(underlyingAlgebra hA hB Ψ).obj] := by
  let P := underlyingBimod hA hB Ψ
  let d : P ⟶ tensor hA hB P P := Δ[Ψ]
  change (d.hom ≫ incl hA hB P P) ≫ pairProjector P P = d.hom ≫ incl hA hB P P
  rw [Category.assoc, ← proj_incl hA hB P P, incl_proj_assoc]

/-- Projected to the product over the pair, the coproduct read in `E` is that of `Ψ`. -/
theorem comul_underlyingAlgebra_proj (Ψ : BimodulesOverPair hA hB) [FrobeniusObj Ψ] :
    Δ[(underlyingAlgebra hA hB Ψ).obj] ≫ proj hA hB Ψ Ψ = (Δ[Ψ] : Ψ ⟶ Ψ ⊗ Ψ).hom := by
  let P := underlyingBimod hA hB Ψ
  let d : P ⟶ tensor hA hB P P := Δ[Ψ]
  change (d.hom ≫ incl hA hB P P) ≫ proj hA hB P P = d.hom
  rw [Category.assoc, incl_proj, Category.comp_id]

/-- Product and unit read in `E` are those that the lax monoidal functor to underlying objects
carries over. -/
theorem mul_one_underlyingAlgebra_lax (Ψ : BimodulesOverPair hA hB) [FrobeniusObj Ψ] :
    μ[(underlyingAlgebra hA hB Ψ).obj] =
        Functor.LaxMonoidal.μ (underlying hA hB) Ψ Ψ ≫ (underlying hA hB).map μ[Ψ] ∧
      η[(underlyingAlgebra hA hB Ψ).obj] =
        Functor.LaxMonoidal.ε (underlying hA hB) ≫ (underlying hA hB).map η[Ψ] :=
  ⟨rfl, rfl⟩

/-- The opposite of an algebra read in `E` is one read over the pair in the other order, with the
product crossed before it is projected. -/
theorem exists_opposite_underlyingAlgebra (Ψ : BimodulesOverPair hA hB) [FrobeniusObj Ψ] :
    ∃ (Ω : BimodulesOverPair hB hA) (_ : FrobeniusObj Ω),
      underlyingAlgebra hB hA Ω = oppositeOver (underlyingAlgebra hA hB Ψ) ∧
      HEq μ[(underlyingAlgebra hB hA Ω).obj]
        ((β_ (underlyingBimod hA hB Ψ).X (underlyingBimod hA hB Ψ).X).hom ≫
          proj hA hB Ψ Ψ ≫ (μ[Ψ] : Ψ ⊗ Ψ ⟶ Ψ).hom) := by
  have h := Walls.underlyingAlgebra_labelObj hB hA (oppositeOver (underlyingAlgebra hA hB Ψ))
  refine ⟨labelObj hB hA _, labelFrobeniusObj hB hA _, h, ?_⟩
  rw [h]
  rfl

/-- Read in `E`, the unit algebra of bimodules has the product of the two values of unit followed
by counit. -/
theorem unit_underlyingAlgebra :
    letI : FrobeniusObj (𝟙_ (BimodulesOverPair hA hB)) := FrobeniusObj.instTensorUnit
    η[(underlyingAlgebra hA hB (𝟙_ (BimodulesOverPair hA hB))).obj] ≫
        ε[(underlyingAlgebra hA hB (𝟙_ (BimodulesOverPair hA hB))).obj] =
      (λ_ (𝟙_ E)).inv ≫ ((η[A] ≫ ε[A]) ⊗ₘ (η[B] ≫ ε[B])) ≫ (λ_ (𝟙_ E)).hom := by
  change (pairUnitElement A B ≫ 𝟙 (A ⊗ B)) ≫ 𝟙 (A ⊗ B) ≫ pairUnitCounit A B = _
  simp [pairUnitElement, pairUnitCounit, tensorHom_comp_tensorHom_assoc]

/-- Read in `E`, the unit algebra of bimodules is `A ⊗ B` multiplied factor by factor, the second
copy of `B` brought back under the second factor by the inverse braiding. -/
theorem mul_underlyingAlgebra_unit :
    letI : FrobeniusObj (𝟙_ (BimodulesOverPair hA hB)) := FrobeniusObj.instTensorUnit
    μ[(underlyingAlgebra hA hB (𝟙_ (BimodulesOverPair hA hB))).obj] =
      (α_ A B (A ⊗ B)).hom ≫
        A ◁ ((β_ (A ⊗ B) B).inv ≫ (α_ A B B).hom ≫ A ◁ μ[B]) ≫
          (α_ A A B).inv ≫ μ[A] ▷ B :=
  proj_leftUnitIso hA hB (pairUnit A B)

/-- If the product under the unit algebra also let `A` cross under, `A` and `B` would centralize
each other: the direction of the crossing is part of the value. -/
theorem double_braiding_of_unit_opposite_crossing
    (h : letI : FrobeniusObj (𝟙_ (BimodulesOverPair hA hB)) := FrobeniusObj.instTensorUnit
      (pairUnit A B).actLeft ▷ (A ⊗ B) ≫
          μ[(underlyingAlgebra hA hB (𝟙_ (BimodulesOverPair hA hB))).obj] =
        (β_ (A ⊗ B) A).inv ▷ (A ⊗ B) ≫ (α_ (A ⊗ B) A (A ⊗ B)).hom ≫
          (A ⊗ B) ◁ (pairUnit A B).actLeft ≫
            μ[(underlyingAlgebra hA hB (𝟙_ (BimodulesOverPair hA hB))).obj]) :
    (β_ A B).hom ≫ (β_ B A).hom = 𝟙 (A ⊗ B) := by
  let : FrobeniusObj (𝟙_ (BimodulesOverPair hA hB)) := FrobeniusObj.instTensorUnit
  let F := underlyingAlgebra hA hB (𝟙_ (BimodulesOverPair hA hB))
  refine double_braiding_of_both_crossings μ[F.obj] (𝟙 (A ⊗ B)) ?_ F.actLeft_mul_braiding h
  have h₁ : η[F.obj] = pairUnitElement A B := Category.comp_id _
  have h₂ : (ρ_ F.obj).inv ≫ F.obj ◁ η[F.obj] ≫ μ[F.obj] ≫ 𝟙 F.obj = 𝟙 F.obj := by simp
  exact (congrArg (fun t : 𝟙_ E ⟶ F.obj => (ρ_ F.obj).inv ≫ F.obj ◁ t ≫ μ[F.obj] ≫ 𝟙 F.obj)
    h₁).symm.trans h₂

end General

section Character

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The unit over an algebra and the unit through a character. -/
abbrev characterLine {A : C} [MonObj A] (f : A ⟶ 𝟙_ C) [IsMonHom f] :
    FrobeniusAlgebraOver A (𝟙_ C) where
  obj := 𝟙_ C
  frobenius := FrobeniusObj.instTensorUnit
  bimodule := lineBimodule f
  actLeft_mul := by simp [lineBimodule, MonObj.mul_def, unitors_equal]
  actLeft_mul_braiding := by
    simp [lineBimodule, MonObj.mul_def, unitors_equal, unitors_inv_equal]
  actRight_mul := by simp [lineBimodule, MonObj.mul_def, unitors_equal]
  actRight_mul_braiding := by simp [lineBimodule, MonObj.mul_def, unitors_equal]

omit [BraidedCategory C] in
/-- A character is determined by the action that it gives on the unit. -/
theorem character_ext {A : C} (f g : A ⟶ 𝟙_ C)
    (h : (f ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ = A ◁ 𝟙 _ ≫ g ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) :
    f = g := by
  simpa [unitors_equal] using h

end Character

section Lines

open DomainWallModels Walls UnitBimoduleWalls

attribute [local instance] FrobeniusObj.instTensorUnit

/-- The pairs with counit one on each coordinate. -/
local instance pairsFrobenius : FrobeniusObj pairsObj :=
  SymmetricFrobeniusModels.pairs

/-- The pairs are commutative. -/
local instance pairsComm : IsCommMonObj pairsObj where
  mul_comm := by
    refine FGModuleCat.hom_ext (TensorProduct.ext' fun a b => ?_)
    exact mul_comm (G := Fin 2 → ℚ) b a

/-- The pairs are Δ-separable. -/
theorem comul_mul_pairs : Δ[pairsObj] ≫ μ[pairsObj] = 𝟙 pairsObj :=
  SymmetricFrobeniusModels.pairs_comul_mul_symmetric.1

/-- The field is Δ-separable. -/
theorem comul_mul_field :
    Δ[𝟙_ (FGModuleCat.{0} ℚ)] ≫ μ[𝟙_ (FGModuleCat.{0} ℚ)] = 𝟙 _ :=
  (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv_hom_id

/-- The coordinate `i`, as multiplicative for the Frobenius structure. -/
instance coordinate_isMonHom (i : Fin 2) : IsMonHom (coordinate i) :=
  AlgebraOverModels.coordinate_isMonHom i

/-- The field over the pairs and itself through a coordinate. -/
abbrev line (i : Fin 2) : FrobeniusAlgebraOver pairsObj (𝟙_ (FGModuleCat.{0} ℚ)) :=
  characterLine (coordinate i)

/-- Read back, the lines of two different coordinates stay different. -/
theorem underlyingAlgebra_coordinates_ne :
    (letI := labelFrobeniusObj comul_mul_pairs comul_mul_field (line 1)
    BimodulesOverPair.underlyingAlgebra comul_mul_pairs comul_mul_field
      (labelObj comul_mul_pairs comul_mul_field (line 1))) ≠ line 0 := by
  rw [underlyingAlgebra_labelObj comul_mul_pairs comul_mul_field (line 1)]
  intro h
  have hb : HEq (line 1).bimodule (line 0).bimodule := by rw [h]
  refine coordinate_ne (character_ext (coordinate 0) (coordinate 1) ?_)
  rw [Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  exact (congrArg BimoduleStructure.actLeft (eq_of_heq hb)).symm

/-- The unit algebra over the pairs and the field has two as unit followed by counit: the sum
over the two points, with no normalisation. -/
theorem unit_pairs_counit :
    letI : FrobeniusObj (𝟙_ (BimodulesOverPair comul_mul_pairs comul_mul_field)) :=
      FrobeniusObj.instTensorUnit
    ((η[(BimodulesOverPair.underlyingAlgebra comul_mul_pairs comul_mul_field
        (𝟙_ (BimodulesOverPair comul_mul_pairs comul_mul_field))).obj] ≫
      ε[(BimodulesOverPair.underlyingAlgebra comul_mul_pairs comul_mul_field
        (𝟙_ (BimodulesOverPair comul_mul_pairs comul_mul_field))).obj]).hom.hom (1 : ℚ) : ℚ) =
      (2 : ℚ) := by
  rw [unit_underlyingAlgebra comul_mul_pairs comul_mul_field]
  change Frobenius.weightedForm ℚ (fun _ : Fin 2 => (1 : ℚˣ)) 1 * (1 : ℚ) = 2
  simp [Frobenius.weightedForm]
  norm_num

/-- Read back, the line of a coordinate multiplies one and one to one: projecting to the product
over the pair adds no factor. -/
theorem line_mul :
    (letI := labelFrobeniusObj comul_mul_pairs comul_mul_field (line 0)
    μ[(BimodulesOverPair.underlyingAlgebra comul_mul_pairs comul_mul_field
      (labelObj comul_mul_pairs comul_mul_field (line 0))).obj]) =
      (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).hom :=
  proj_labelMul (hA := comul_mul_pairs) (hB := comul_mul_field) (line 0)

/-- Read back, the line of a coordinate sends one to one tensor one: including the product over the
pair adds no factor. -/
theorem line_comul :
    (letI := labelFrobeniusObj comul_mul_pairs comul_mul_field (line 0)
    Δ[(BimodulesOverPair.underlyingAlgebra comul_mul_pairs comul_mul_field
      (labelObj comul_mul_pairs comul_mul_field (line 0))).obj]) =
      (λ_ (𝟙_ (FGModuleCat.{0} ℚ))).inv :=
  labelComul_incl comul_mul_pairs comul_mul_field (line 0)

/-- The pairs over two copies of themselves. -/
abbrev pairsOverPairs : FrobeniusAlgebraOver pairsObj pairsObj :=
  letI : IsMonHom (𝟙 pairsObj) := IsMonHom.mk
  overOfElements pairsObj (𝟙 pairsObj) (𝟙 pairsObj)
    (by simp [IsCommMonObj.mul_comm]) (by simp [IsCommMonObj.mul_comm])

/-- Over two copies of the pairs, the pairs with their own product are read from an algebra of
bimodules, and this is not the unit one: its value of unit followed by counit is `2`, not `4`.  So
the product over the pair is not the product over the algebra. -/
theorem pairs_over_pairs :
    ∃ (Ψ : BimodulesOverPair comul_mul_pairs comul_mul_pairs) (_ : FrobeniusObj Ψ),
      BimodulesOverPair.underlyingAlgebra comul_mul_pairs comul_mul_pairs Ψ = pairsOverPairs ∧
      HEq μ[(BimodulesOverPair.underlyingAlgebra comul_mul_pairs comul_mul_pairs Ψ).obj]
        μ[pairsObj] ∧
      BimodulesOverPair.underlyingAlgebra comul_mul_pairs comul_mul_pairs Ψ ≠
        @BimodulesOverPair.underlyingAlgebra _ _ _ _ _ _ _ _ _ _ _ comul_mul_pairs comul_mul_pairs
          (𝟙_ (BimodulesOverPair comul_mul_pairs comul_mul_pairs)) FrobeniusObj.instTensorUnit := by
  have h := Walls.underlyingAlgebra_labelObj comul_mul_pairs comul_mul_pairs pairsOverPairs
  refine ⟨labelObj comul_mul_pairs comul_mul_pairs pairsOverPairs,
    labelFrobeniusObj comul_mul_pairs comul_mul_pairs pairsOverPairs, h, ?_, ?_⟩
  · rw [h]
    rfl
  · rw [h]
    intro he
    have h₁ := congrArg (fun F : FrobeniusAlgebraOver pairsObj pairsObj =>
      ((η[F.obj] ≫ ε[F.obj]).hom.hom (1 : ℚ) : ℚ)) he
    rw [unit_underlyingAlgebra comul_mul_pairs comul_mul_pairs] at h₁
    change Frobenius.weightedForm ℚ (fun _ : Fin 2 => (1 : ℚˣ)) 1 =
      Frobenius.weightedForm ℚ (fun _ : Fin 2 => (1 : ℚˣ)) 1 *
        Frobenius.weightedForm ℚ (fun _ : Fin 2 => (1 : ℚˣ)) 1 at h₁
    simp [Frobenius.weightedForm] at h₁

/-- `ℚ` as functions on one point. -/
abbrev point : FGModuleCat.{0} ℚ := FGModuleCat.of ℚ (Fin 1 → ℚ)

/-- `ℚ` with the counit `c` over two copies of the field. -/
abbrev overUnits (c : ℚˣ) :
    FrobeniusAlgebraOver (𝟙_ (FGModuleCat.{0} ℚ)) (𝟙_ (FGModuleCat.{0} ℚ)) :=
  @over _ _ _ _ point (DomainWallModels.line c)

/-- A counit that is not one is kept: the algebra read back has another value of unit followed by
counit than that of the counit one. -/
theorem underlyingAlgebra_counit_ne :
    (letI := labelFrobeniusObj comul_mul_field comul_mul_field
      (overUnits (Units.mk0 2 two_ne_zero))
    η[(BimodulesOverPair.underlyingAlgebra comul_mul_field comul_mul_field
        (labelObj comul_mul_field comul_mul_field (overUnits (Units.mk0 2 two_ne_zero)))).obj] ≫
      ε[(BimodulesOverPair.underlyingAlgebra comul_mul_field comul_mul_field
        (labelObj comul_mul_field comul_mul_field (overUnits (Units.mk0 2 two_ne_zero)))).obj]) ≠
      η[(overUnits 1).obj] ≫ ε[(overUnits 1).obj] := by
  rw [underlyingAlgebra_labelObj comul_mul_field comul_mul_field
    (overUnits (Units.mk0 2 two_ne_zero))]
  intro h
  have h2 := congrArg (fun t => (t.hom.hom (1 : ℚ) : ℚ)) h
  change Frobenius.weightedForm ℚ (fun _ : Fin 1 => Units.mk0 (2 : ℚ) two_ne_zero) 1 =
    Frobenius.weightedForm ℚ (fun _ : Fin 1 => (1 : ℚˣ)) 1 at h2
  simp [Frobenius.weightedForm] at h2

end Lines

section Toric

open ToricRep BimodulesOverPair

/-- `𝟙 ⊕ e` as a Frobenius algebra. -/
local instance chargeFrobenius : FrobeniusObj chargeAlg := permFrobenius _

/-- `𝟙 ⊕ m` as a Frobenius algebra. -/
local instance fluxFrobenius : FrobeniusObj fluxAlg := permFrobenius _

/-- `𝟙 ⊕ e` is Δ-separable. -/
theorem comul_mul_charge : Δ[chargeAlg] ≫ μ[chargeAlg] = 𝟙 chargeAlg :=
  comul_mul_chargeAlg

/-- `𝟙 ⊕ m` is Δ-separable. -/
theorem comul_mul_flux : Δ[fluxAlg] ≫ μ[fluxAlg] = 𝟙 fluxAlg :=
  comul_mul_fluxAlg

/-- In the toric code the product under the unit algebra over the two bosons does not let
`𝟙 ⊕ e` cross under. -/
theorem toric_mul_not_opposite_crossing :
    letI : FrobeniusObj (𝟙_ (BimodulesOverPair comul_mul_charge comul_mul_flux)) :=
      FrobeniusObj.instTensorUnit
    ¬ (pairUnit chargeAlg fluxAlg).actLeft ▷ (chargeAlg ⊗ fluxAlg) ≫
        μ[(underlyingAlgebra comul_mul_charge comul_mul_flux
          (𝟙_ (BimodulesOverPair comul_mul_charge comul_mul_flux))).obj] =
      (β_ (chargeAlg ⊗ fluxAlg) chargeAlg).inv ▷ (chargeAlg ⊗ fluxAlg) ≫
        (α_ (chargeAlg ⊗ fluxAlg) chargeAlg (chargeAlg ⊗ fluxAlg)).hom ≫
          (chargeAlg ⊗ fluxAlg) ◁ (pairUnit chargeAlg fluxAlg).actLeft ≫
            μ[(underlyingAlgebra comul_mul_charge comul_mul_flux
              (𝟙_ (BimodulesOverPair comul_mul_charge comul_mul_flux))).obj] :=
  fun h => double_braiding_charge_flux_ne
    (double_braiding_of_unit_opposite_crossing comul_mul_charge comul_mul_flux h)

end Toric

end DefectTQFT.LabelAlgebraSanity

end
