import Canon.Lemmas.Dichromatic.ModularValues
import Canon.Lemmas.TensorCat.GlobalDimPositive
import Canon.Lemmas.TensorCat.MugerCenterDim
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Expansion
import Canon.TensorCat.SphericalFusion

/-!
# Colours of the dichromatic invariant

The page of Bärenz and Barrett takes the colours of a link from the fusion algebra, the free
vector space on the objects in which `X ⊕ Y` is `X + Y`.

## Main results

* `Checks.DichromaticColours.colourEvaluation_eq`: the evaluation of a link with two colours sees
  only their classes in the fusion algebra.
* `Checks.DichromaticColours.exists_kirbyDim_eq`: the dimension of the Kirby colour of a spherical
  fusion category over the complex numbers is the global dimension, a positive real number.
* `Checks.DichromaticColours.transparentDim_id_eq_globalDim`: the transparent part of the Kirby
  colour of a ribbon fusion category has the dimension of the symmetric centre.
-/

universe w v v' u u'

open CategoryTheory MonoidalCategory Limits Semisimple TensorCat ReshetikhinTuraev
  ReshetikhinTuraev.braidClosureValue Dichromatic

namespace Checks.DichromaticColours

section Colours

variable {k : Type w} [Field k] [IsAlgClosed k] {D : Type u} [Category.{v} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] [IsFusion k D]
  [Fintype (SimpleClass D)] [HasBiproduct fun a : SimpleClass D => a.out] (θ : 𝟭 D ≅ 𝟭 D)
  {I J : Type*} [Fintype I] [Fintype J] (V : I ⊕ J → D) [HasBiproduct V] (c : I ⊕ J → k)

open Classical in
/-- The evaluation written in simple objects: a component that carries `∑ c i • V i` counts with
the coefficients of this colour in the fusion algebra. -/
theorem colourEvaluation_eq_sum {n : ℕ} (w : List (Fin (n - 1) × Bool)) (d : Set (Component w)) :
    colourEvaluation k θ V c w d = ∑ f : Component w → SimpleClass D,
      (∏ x, if x ∈ d then ∑ i, c (.inl i) * (Module.finrank k ((f x).out ⟶ V (.inl i)) : k)
        else ∑ j, c (.inr j) * (Module.finrank k ((f x).out ⟶ V (.inr j)) : k)) *
        endScalar k (colouredTrace θ (fun a : SimpleClass D => a.out) w f) := by
  let := IsLocallyFinite.hasKernels k D
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ D))) := IsTensor.unit_end
  have hs : ∀ (a : SimpleClass D) (f : a.out ⟶ a.out), ∃ c : k, f = c • 𝟙 a.out := fun a =>
    exists_eq_smul_id_of_surjective_algebraMap
      (IsLocallyFinite.bijective_algebraMap_end k a.out).2
  have dec : ∀ i, Decomposition (fun a : SimpleClass D => a.out) (V i) := fun i =>
    (nonempty_decomposition_out k (V i)).some
  have hμ : ∀ i (a : SimpleClass D), (Fintype.card {j : Fin (dec i).n // (dec i).idx j = a} : k) =
      (Module.finrank k (a.out ⟶ V i) : k) := fun i a => congrArg (Nat.cast (R := k))
    ((dec i).finrank_hom SimpleClass.homOrthogonal_out hs SimpleClass.id_out_ne_zero a).symm
  let g : Component w → I ⊕ J → k := fun x i => if (i.isLeft = true ↔ x ∈ d) then c i else 0
  have hg : ∀ x (a : SimpleClass D), ∑ i, g x i * (Module.finrank k (a.out ⟶ V i) : k) =
      if x ∈ d then ∑ i, c (.inl i) * (Module.finrank k (a.out ⟶ V (.inl i)) : k)
        else ∑ j, c (.inr j) * (Module.finrank k (a.out ⟶ V (.inr j)) : k) := by
    intro x a
    by_cases hx : x ∈ d <;> simp [g, hx]
  have h1 : colourEvaluation k θ V c w d =
      ∑ col : Component w → I ⊕ J, (∏ x, g x (col x)) * endScalar k (colouredTrace θ V w col) := by
    refine Finset.sum_congr rfl fun col _ => ?_
    by_cases h : ∀ x, ((col x).isLeft = true ↔ x ∈ d)
    · rw [if_pos h]
      exact congrArg (· * _) (Finset.prod_congr rfl fun x _ => (if_pos (h x)).symm)
    · rw [if_neg h]
      obtain ⟨x, hx⟩ := not_forall.1 h
      rw [Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx), zero_mul]
  have h2 : ∀ col : Component w → I ⊕ J, endScalar k (colouredTrace θ V w col) =
      ∑ f : Component w → SimpleClass D, (∏ x, (Module.finrank k ((f x).out ⟶ V (col x)) : k)) *
        endScalar k (colouredTrace θ (fun a : SimpleClass D => a.out) w f) := by
    intro col
    rw [HandleCalculus.colouredTrace_eq_sum_of_decomposition θ V _ dec w col, endScalar_sum hu]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← Nat.cast_smul_eq_nsmul k, endScalar_smul hu, Nat.cast_prod]
    simp only [hμ]
  simp only [h1, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [← mul_assoc, ← Finset.prod_mul_distrib]
  rw [← Finset.sum_mul, ← Fintype.prod_sum fun x i => g x i *
    (Module.finrank k ((f x).out ⟶ V i) : k)]
  simp only [hg]

/-- **Colours are elements of the fusion algebra.** If two pairs of formal combinations of objects
contain every simple object equally often, the evaluations of a link in them agree. So a direct
sum of objects may be replaced by the formal sum of its summands. -/
theorem colourEvaluation_eq {I' J' : Type*} [Fintype I'] [Fintype J'] (V' : I' ⊕ J' → D)
    [HasBiproduct V'] (c' : I' ⊕ J' → k)
    (hX : ∀ a : SimpleClass D, ∑ i, c (.inl i) * (Module.finrank k (a.out ⟶ V (.inl i)) : k) =
      ∑ i, c' (.inl i) * (Module.finrank k (a.out ⟶ V' (.inl i)) : k))
    (hY : ∀ a : SimpleClass D, ∑ j, c (.inr j) * (Module.finrank k (a.out ⟶ V (.inr j)) : k) =
      ∑ j, c' (.inr j) * (Module.finrank k (a.out ⟶ V' (.inr j)) : k))
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (d : Set (Component w)) :
    colourEvaluation k θ V c w d = colourEvaluation k θ V' c' w d := by
  simp only [colourEvaluation_eq_sum, hX, hY]

end Colours

/-- The dimension `∑ (dim X)²` of the Kirby colour of a spherical fusion category over the complex
numbers is a positive real number, the global dimension, which no pivotal structure enters. -/
theorem exists_kirbyDim_eq (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [h : IsSphericalFusion ℂ C] :
    kirbyDim ℂ C = globalDim ℂ C ∧ ∃ r : ℝ, 0 < r ∧ kirbyDim ℂ C = r := by
  have hd : kirbyDim ℂ C = globalDim ℂ C := (globalDim_eq_categoryDim ℂ).symm
  refine ⟨hd, ?_⟩
  rw [hd]
  exact isTotallyPositive_globalDim ℂ C _ (minpoly.aeval ℚ _)

/-- For the identity functor of a ribbon fusion category the transparent part of the Kirby colour
has the dimension of the symmetric centre, the category of the transparent objects. -/
theorem transparentDim_id_eq_globalDim {k : Type w} [Field k] [IsAlgClosed k] {D : Type u}
    [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
    [RightRigidCategory D] {θ : 𝟭 D ≅ 𝟭 D} (hD : IsPremodular k θ) :
    letI : PivotalCategoryB D := twistPivotal θ hD.2.1
    transparentDim k θ (𝟭 D) = globalDim k (mugerCenter D).FullSubcategory := by
  let _ : PivotalCategoryB D := twistPivotal θ hD.2.1
  have := hD.1
  classical
  rw [hD.2.globalDim_mugerCenter_eq_finsum k,
    finsum_subtype_eq_finsum_cond (f := fun a : SimpleClass D => ribbonScalarDim k θ a.out ^ 2)
      fun a => mugerCenter D a.out]
  refine finsum_congr fun a => ?_
  rw [finsum_eq_if, transparentPart, imageKirbyColour_id hD, ite_mul, zero_mul, sq]

end Checks.DichromaticColours
