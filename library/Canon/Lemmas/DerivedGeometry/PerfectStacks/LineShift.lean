import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalSections
import Canon.Lemmas.CategoryTheory.Monoidal.IdempotentObject
import Canon.Lemmas.DerivedGeometry.PerfectStacks.PowerAlgebra

/-!
# Multiplying by a generator of a line bundle raises the degree by one

Let `g : 𝟙 ⟶ L ⊗ U` generate `L` over a commutative monoid `U`: the induced map `U ⟶ L ⊗ U` is
invertible.  Seen as a section of degree one of the powers of `L` over `U`, its powers multiply
the sections of degree zero split injectively.  This is how a section is injective where it is
invertible, although the powers only have degrees `n ≥ 0`.  Over the idempotent monoids of an
open and of one inside it a generator restricts to a generator, so all sections of `L` are unique
multiples of it.

## Main results

* `DerivedGeometry.PerfectStacks.mulBy_tensor_eq`: multiplication by a section of degree one.
* `DerivedGeometry.PerfectStacks.isSplitMono_degreeZero_mulBy_pow`: injectivity of its powers.
* `DerivedGeometry.PerfectStacks.exists_transition`: sections as multiples of a generator.
* `DerivedGeometry.PerfectStacks.braiding_whiskerRight_eq_id`: a line braids trivially with itself.
-/

open CategoryTheory Limits MonoidalCategory
open scoped MonObj

universe t v u

namespace DerivedGeometry.PerfectStacks

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] {L P U : C}
  [MonObj P] [MonObj U]

/-- The map `U ⟶ L ⊗ U` of a section `g` of `L` over `U`. -/
def generatorMap (g : 𝟙_ C ⟶ L ⊗ U) : U ⟶ L ⊗ U :=
  (λ_ U).inv ≫ g ▷ U ≫ (α_ L U U).hom ≫ L ◁ μ

/-- The generator as a section of degree one. -/
noncomputable def degreeOne [HasColimitsOfShape (Discrete (ULift.{t} ℕ)) C]
    (g : 𝟙_ C ⟶ L ⊗ U) : 𝟙_ C ⟶ powerAlgebra.{t} L ⊗ U :=
  g ≫ ((ρ_ L).inv ≫ powerι.{t} L 1) ▷ U

/-- Multiplication by a section `g ≫ d ▷ U` applies the map of `g` and then multiplies by `d`. -/
lemma mulBy_tensor_eq (d : L ⟶ P) (g : 𝟙_ C ⟶ L ⊗ U) :
    mulBy (g ≫ d ▷ U) =
      P ◁ generatorMap g ≫ (α_ P L U).inv ≫ (β_ P L).hom ▷ U ≫ (d ▷ P ≫ μ) ▷ U := by
  have key : (λ_ (P ⊗ U)).inv ≫ g ▷ (P ⊗ U) ≫ tensorμ L U P U =
      P ◁ ((λ_ U).inv ≫ g ▷ U ≫ (α_ L U U).hom) ≫ (α_ P L (U ⊗ U)).inv ≫
        (β_ P L).hom ▷ (U ⊗ U) := by
    have h : g ▷ (P ⊗ U) ≫ tensorμ L U P U =
        (α_ (𝟙_ C) P U).inv ≫ (β_ (𝟙_ C) P).hom ▷ U ≫ (α_ P (𝟙_ C) U).hom ≫ P ◁ (g ▷ U) ≫
          P ◁ (α_ L U U).hom ≫ (α_ P L (U ⊗ U)).inv ≫ (β_ P L).hom ▷ (U ⊗ U) := by
      rw [← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        ← BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
        ← associator_inv_naturality_left_assoc]
      congr 1
      simp only [tensorμ]
      rw [BraidedCategory.braiding_tensor_left_hom]
      have e {Z : C} (f : ((L ⊗ P) ⊗ U) ⊗ U ⟶ Z) :
          (β_ L P).hom ▷ U ▷ U ≫ (β_ P L).hom ▷ U ▷ U ≫ f = f := by
        rw [← comp_whiskerRight_assoc, ← comp_whiskerRight, SymmetricCategory.symmetry,
          id_whiskerRight, id_whiskerRight, Category.id_comp]
      rw [← cancel_mono (𝟙 _)]
      simp [e]
    rw [h]
    simp [braiding_tensorUnit_left]
  have hμ : mulBy (g ≫ d ▷ U) = ((λ_ (P ⊗ U)).inv ≫ g ▷ (P ⊗ U) ≫ tensorμ L U P U) ≫
      ((d ▷ P ≫ μ) ⊗ₘ μ) := by
    simp only [mulBy, comp_whiskerRight, Category.assoc, MonObj.tensorObj.mul_def]
    rw [show (d ▷ U) ▷ (P ⊗ U) = (d ⊗ₘ 𝟙 U) ▷ (P ⊗ U) by rw [tensorHom_id],
      tensorμ_natural_left_assoc, id_whiskerRight, tensorHom_comp_tensorHom, Category.id_comp]
  rw [hμ, key, generatorMap]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [tensorHom_def', ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc,
    comp_whiskerRight]

section Transition

variable {A W : C} [MonObj A] [MonObj W]

omit [SymmetricCategory C] [MonObj W] in
/-- Maps out of an idempotent monoid into a local object agree if they agree at the unit. -/
lemma restriction_ext (hA : IsIdempotentObject η[A]) (h : IsIso (η[A] ▷ W)) {r r' : A ⟶ W}
    (hr : η[A] ≫ r = η[A] ≫ r') : r = r' := by
  rw [← cancel_epi (ρ_ A).hom]
  refine (hA.bijective_comp_whiskerRight (𝟙_ C) W).1 ?_
  simp only [rightUnitor_naturality_assoc, hr]

omit [SymmetricCategory C] in
/-- Restricting a generator commutes with its map. -/
lemma generatorMap_comp (g : 𝟙_ C ⟶ L ⊗ A) (r : A ⟶ W) [IsMonHom r] :
    generatorMap g ≫ L ◁ r = r ≫ generatorMap (g ≫ L ◁ r) := by
  simp only [generatorMap, Category.assoc, comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp,
    IsMonHom.mul_hom]
  rw [leftUnitor_inv_naturality_assoc r, whisker_exchange_assoc]
  congr 2
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp,
    associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp, tensorHom_def']
  simp only [Category.assoc]

/-- The map of a generator sends a section to its multiple of the generator. -/
lemma comp_generatorMap [IsCommMonObj W] (g : 𝟙_ C ⟶ L ⊗ W) (s : 𝟙_ C ⟶ W) :
    s ≫ generatorMap g = g ≫ L ◁ mulBy s := by
  have h : mulBy s = (ρ_ W).inv ≫ W ◁ s ≫ μ := by
    rw [mulBy, ← leftUnitor_inv_braiding, Category.assoc,
      ← BraidedCategory.braiding_naturality_left_assoc, IsCommMonObj.mul_comm]
  rw [h, generatorMap, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp,
    whiskerLeft_rightUnitor_inv,
    Category.assoc, ← associator_naturality_right_assoc]
  rw [unitors_inv_equal, ← rightUnitor_inv_naturality_assoc]

variable (hA : IsIdempotentObject η[A]) (hW : IsIdempotentObject η[W]) (g : 𝟙_ C ⟶ L ⊗ A)
  [hg : IsIso (generatorMap g)] (r : A ⟶ W) (hr : η[A] ≫ r = η[W]) (h : IsIso (η[A] ▷ W))

omit [SymmetricCategory C] in
include hA hW hr h in
/-- A generator restricts to a generator. -/
lemma isIso_generatorMap_comp : IsIso (generatorMap (g ≫ L ◁ r)) := by
  have := hA.isMonHom r hr
  have := hW.1
  have := hW.2
  have hrW : IsIso (r ▷ W) := isIso_whiskerRight_of_comp_eq r hr
  have := isIso_whiskerLeft_whiskerRight' L r (N := W)
  have hφ : IsIso (generatorMap (g ≫ L ◁ r) ▷ W) := by
    have : IsIso (r ▷ W ≫ generatorMap (g ≫ L ◁ r) ▷ W) := by
      rw [← comp_whiskerRight, ← generatorMap_comp, comp_whiskerRight]
      infer_instance
    exact IsIso.of_isIso_comp_left (r ▷ W) _
  have hu : ∀ B : C, IsIso ((B ⊗ W) ◁ η[W]) := fun B => by
    have h' : (B ⊗ W) ◁ η[W] = (α_ B W (𝟙_ C)).hom ≫ B ◁ (W ◁ η[W]) ≫ (α_ B W W).inv := by simp
    rw [h']
    infer_instance
  have := hu L
  let φ := generatorMap (g ≫ L ◁ r)
  have key : φ = (ρ_ W).inv ≫ W ◁ η[W] ≫ φ ▷ W ≫ inv ((L ⊗ W) ◁ η[W]) ≫ (ρ_ (L ⊗ W)).hom := by
    rw [whisker_exchange_assoc, IsIso.hom_inv_id_assoc, ← rightUnitor_inv_naturality_assoc,
      Iso.inv_hom_id, Category.comp_id]
  change IsIso φ
  rw [key]
  infer_instance

variable [IsCommMonObj W]

include hA hW hr h in
/-- Over an open inside, every section of `L` is a multiple of the restricted generator. -/
theorem exists_transition (x : 𝟙_ C ⟶ L ⊗ W) :
    ∃ s : 𝟙_ C ⟶ W, x = g ≫ L ◁ (r ≫ mulBy s) := by
  have := isIso_generatorMap_comp hA hW g r hr h
  refine ⟨x ≫ inv (generatorMap (g ≫ L ◁ r)), ?_⟩
  rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, ← comp_generatorMap, Category.assoc,
    IsIso.inv_hom_id, Category.comp_id]

include hA hW hr h in
/-- The multiple is unique. -/
theorem transition_unique {s s' : 𝟙_ C ⟶ W}
    (e : g ≫ L ◁ (r ≫ mulBy s) = g ≫ L ◁ (r ≫ mulBy s')) : s = s' := by
  have := isIso_generatorMap_comp hA hW g r hr h
  rwa [MonoidalCategory.whiskerLeft_comp, MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
    ← Category.assoc, ← comp_generatorMap, ← comp_generatorMap, cancel_mono] at e

omit [MonObj A] [MonObj W] [IsCommMonObj W] in
/-- The braiding of two products interchanges with the braidings of the factors. -/
lemma braiding_tensorμ (X Y Z V : C) :
    (β_ (X ⊗ Y) (Z ⊗ V)).hom ≫ tensorμ Z V X Y =
      tensorμ X Y Z V ≫ ((β_ X Z).hom ⊗ₘ (β_ Y V).hom) := by
  have e {T : C} (f : Z ⊗ (X ⊗ V) ⊗ Y ⟶ T) :
      Z ◁ (β_ X V).hom ▷ Y ≫ Z ◁ (β_ V X).hom ▷ Y ≫ f = f := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← comp_whiskerRight, SymmetricCategory.symmetry,
      id_whiskerRight, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  simp [tensorμ, tensorHom_def, BraidedCategory.braiding_tensor_left_hom,
    BraidedCategory.braiding_tensor_right_hom, e]

include hW in
omit [MonObj A] in
/-- Where a line has a generator it braids trivially with itself. -/
theorem braiding_whiskerRight_eq_id (g : 𝟙_ C ⟶ L ⊗ W) [IsIso (generatorMap g)] :
    (β_ L L).hom ▷ W = 𝟙 _ := by
  have := hW.1
  have : IsIso μ[W] := by
    rw [← IsIso.inv_hom_id_assoc (η[W] ▷ W) μ[W], MonObj.one_mul]
    infer_instance
  have hβ : (β_ W W).hom = 𝟙 _ := by
    rw [← cancel_mono μ[W], IsCommMonObj.mul_comm, Category.id_comp]
  have hLW : (β_ (L ⊗ W) (L ⊗ W)).hom = 𝟙 _ := by
    rw [← cancel_epi (generatorMap g ⊗ₘ generatorMap g), BraidedCategory.braiding_naturality, hβ,
      Category.id_comp, Category.comp_id]
  have h : (β_ L L).hom ▷ (W ⊗ W) = 𝟙 _ := by
    have h' := congrArg (tensorδ L W L W ≫ ·) (braiding_tensorμ L W L W)
    simp only [hLW, hβ, Category.id_comp, tensorHom_id] at h'
    rw [← Category.assoc, tensorδ_tensorμ, Category.id_comp] at h'
    exact h'.symm
  rw [← cancel_epi ((L ⊗ L) ◁ μ[W]), whisker_exchange, h, Category.id_comp, Category.comp_id]

end Transition

variable [HasColimitsOfShape (Discrete (ULift.{t} ℕ)) C]
  [∀ X : C, PreservesColimitsOfShape (Discrete (ULift.{t} ℕ)) (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfShape (Discrete (ULift.{t} ℕ)) (tensorRight X)]
  [Preadditive C] [MonoidalPreadditive C] [IsCommMonObj U]
  [IsCommMonObj (powerAlgebra.{t} L)]

omit [MonObj P] [Preadditive C] [MonoidalPreadditive C] [IsCommMonObj U]
  [IsCommMonObj (powerAlgebra.{t} L)] in
/-- The generator raises the degree by one. -/
lemma exists_iso_mulBy_degreeOne (g : 𝟙_ C ⟶ L ⊗ U) [IsIso (generatorMap g)] (n : ℕ) :
    ∃ e : linePower L n ⊗ U ⟶ linePower L (n + 1) ⊗ U, IsIso e ∧
      powerι.{t} L n ▷ U ≫ mulBy (degreeOne.{t} g) = e ≫ powerι.{t} L (n + 1) ▷ U := by
  have hd : ((ρ_ L).inv ≫ powerι.{t} L 1) ▷ powerAlgebra.{t} L ≫ μ = powerShift.{t} L := by
    change _ ≫ powerMul L = _
    rw [comp_whiskerRight, Category.assoc, powerι_powerMul, powerRow, powerRow]
    simp [linePower]
  refine ⟨linePower L n ◁ generatorMap g ≫ (α_ _ L U).inv ≫ (β_ (linePower L n) L).hom ▷ U,
    inferInstance, ?_⟩
  rw [degreeOne, mulBy_tensor_eq, hd, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc]
  simp only [Category.assoc, ← comp_whiskerRight, powerι_powerShift]

/-- The powers of the generator multiply the sections of degree zero split injectively. -/
theorem isSplitMono_degreeZero_mulBy_pow (g : 𝟙_ C ⟶ L ⊗ U) [IsIso (generatorMap g)] (k : ℕ) :
    IsSplitMono (degreeZero (powerAlgebra.{t} L) U ≫
      mulBy (show 𝟙_ C ⟶ powerAlgebra.{t} L ⊗ U from
        (show Sections (powerAlgebra.{t} L ⊗ U) from degreeOne.{t} g) ^ k)) := by
  classical
  let z : Sections (powerAlgebra.{t} L ⊗ U) := degreeOne.{t} g
  have h : ∃ e : U ⟶ linePower L k ⊗ U, IsIso e ∧
      degreeZero (powerAlgebra.{t} L) U ≫ mulBy (show 𝟙_ C ⟶ _ from z ^ k) =
        e ≫ powerι.{t} L k ▷ U := by
    induction k with
    | zero =>
      refine ⟨(λ_ U).inv, inferInstance, ?_⟩
      rw [pow_zero, show (show 𝟙_ C ⟶ _ from (1 : Sections (powerAlgebra.{t} L ⊗ U))) = η from rfl,
        mulBy_one, Category.comp_id]
      rfl
    | succ k ih =>
      obtain ⟨e, he, hek⟩ := ih
      obtain ⟨e', he', hek'⟩ := exists_iso_mulBy_degreeOne g k
      refine ⟨e ≫ e', inferInstance, ?_⟩
      rw [pow_succ', mulBy_mul, ← Category.assoc, hek, Category.assoc]
      exact (congrArg (e ≫ ·) hek').trans (Category.assoc _ _ _).symm
  obtain ⟨e, he, hek⟩ := h
  let ret : powerAlgebra.{t} L ⟶ linePower L k :=
    Sigma.desc fun n => if h : n.down = k then eqToHom (congrArg (linePower L) h) else 0
  have hret : powerι.{t} L k ≫ ret = 𝟙 _ := (Sigma.ι_desc _ _).trans (by simp)
  exact IsSplitMono.mk' ⟨ret ▷ U ≫ inv e, by
    rw [hek, Category.assoc, ← comp_whiskerRight_assoc, hret, id_whiskerRight, Category.id_comp,
      IsIso.hom_inv_id]⟩

end DerivedGeometry.PerfectStacks
