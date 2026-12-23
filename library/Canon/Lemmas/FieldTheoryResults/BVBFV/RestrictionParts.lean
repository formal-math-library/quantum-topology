/-
The restriction of composite fields by its components.
-/
import Canon.FieldTheoryResults.BVBFV.StateProduct
import Canon.Lemmas.FieldTheory.BVBFV.GradedLinearMap

/-!
# The restriction of composite fields by its components

On each kind of field the restriction along a smooth map of boundary manifolds has one component or
none, so a formal function of the restricted fields is its value on the list of restrictions.

## Main definitions

* `FieldTheoryResults.BVBFV.restrictionParts`: the components of the restriction.

## Main results

* `FieldTheoryResults.BVBFV.comap_restrictionMap`: a formal function of the restricted fields.
* `FieldTheoryResults.BVBFV.tensorState_restrictionMap`: the product of two formal functions.
* `FieldTheoryResults.BVBFV.IsDenseTensorProduct.congr`: only products of elements matter.
-/

open scoped Manifold ContDiff
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {N₁ : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁]
  [IsManifold (𝓡 n) ∞ N₁]
  {ι ρ ρ₁ : Type} {aPart : Set N} {a₁ : Set N₁} {deg : ρ → ℕ} {deg₁ : ρ₁ → ℕ}

/-- The components of the restriction of fields. -/
def restrictionParts (j : N₁ → N) (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j) (ha : a₁ = j ⁻¹' aPart)
    (res : ρ → Option ρ₁) (hres : ∀ r r', res r = some r' → deg₁ r' = deg r) :
    GradedMap (compositeSpace n N ι ρ aPart deg) (compositeSpace n N₁ ι ρ₁ a₁ deg₁) 0 where
  components
    | Sum.inl (inA, i, r) => (res r).toList.map fun r' =>
        ⟨Sum.inl (inA, i, r'), (LinearMap.id (R := ℝ) (M := ℝ))⟩
    | Sum.inr (inA, I, q) =>
        [⟨Sum.inr (inA, I, q), sidePullback j hj (preimage_side ha inA) q⟩]
  degree_eq
    | Sum.inl (inA, i, r), c, hc => by
      obtain ⟨r', hr', rfl⟩ := List.mem_map.1 hc
      simp only [compositeSpace, add_zero, hres r r' (Option.mem_toList.1 hr')]
    | Sum.inr (inA, I, q), c, hc => by
      obtain rfl := List.mem_singleton.1 hc
      exact (add_zero _).symm

variable (j : N₁ → N) (hj : ContMDiff (𝓡 n) (𝓡 n) ∞ j) (ha : a₁ = j ⁻¹' aPart)
  (res : ρ → Option ρ₁) (hres : ∀ r r', res r = some r' → deg₁ r' = deg r)

/-- The value of the linear map with given components. -/
theorem toFun_linear {W W' : GradedSpace} {s : ℤ} (L : GradedMap W' W s) {i : W'.Index}
    {cs : List (Σ i', W'.space i →ₗ[ℝ] W.space i')} (h : L.components i = cs)
    (hd : ∀ c ∈ cs, W.degree c.1 = W'.degree i + s) :
    L.linear.toFun i = (cs.pmap (fun c hc => toDegreePart c.1 hc c.2) hd).sum := by
  subst h
  exact congrArg List.sum (List.pmap_eq_map_attach (α := Σ i', W'.space i →ₗ[ℝ] W.space i')
    (p := fun c => W.degree c.1 = W'.degree i + s)
    (f := fun c hc => toDegreePart c.1 hc c.2) hd).symm

/-- The restriction has these components. -/
theorem linear_restrictionParts :
    (restrictionParts (ι := ι) j hj ha res hres).linear = restrictionMap j hj ha res hres := by
  refine congrArg GradedLinearMap.mk (funext fun i => ?_)
  rcases i with ⟨inA, i, r⟩ | ⟨inA, I, q⟩
  · dsimp only
    split
    · rename_i h
      exact toFun_linear _ (cs := []) (by simp only [restrictionParts, h]; rfl) (by simp)
    · rename_i r' h
      refine (toFun_linear _ (cs := [⟨Sum.inl (inA, i, r'), (LinearMap.id (R := ℝ) (M := ℝ))⟩])
        (by simp only [restrictionParts, h]; rfl) fun c hc => ?_).trans (add_zero _)
      obtain rfl := List.mem_singleton.1 hc
      simp only [compositeSpace, add_zero, hres r r' h]
  · exact add_zero _

variable {R : Type*} [CommRing R] [Algebra ℝ R]

/-- **A formal function of the restricted fields.** -/
theorem comap_restrictionMap {F : List (compositeSpace n N₁ ι ρ₁ a₁ deg₁).Point → R}
    (hF : F ∈ formalFunctions _ R) :
    (restrictionMap j hj ha res hres).comap F = comap (restrictionParts j hj ha res hres) F := by
  rw [← linear_restrictionParts, GradedMap.comap_linear _ hF]

variable {N₂ : Type} [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂]
  [IsManifold (𝓡 n) ∞ N₂] {ρ₂ : Type} {a₂ : Set N₂} {deg₂ : ρ₂ → ℕ}
  (j₂ : N₂ → N) (hj₂ : ContMDiff (𝓡 n) (𝓡 n) ∞ j₂) (ha₂ : a₂ = j₂ ⁻¹' aPart)
  (res₂ : ρ → Option ρ₂) (hres₂ : ∀ r r', res₂ r = some r' → deg₂ r' = deg r)

/-- **The product of two formal functions.** -/
theorem tensorState_restrictionMap
    {F₁ : List (compositeSpace n N₁ ι ρ₁ a₁ deg₁).Point → LaurentSeries ℂ}
    {F₂ : List (compositeSpace n N₂ ι ρ₂ a₂ deg₂).Point → LaurentSeries ℂ}
    (h₁ : F₁ ∈ formalFunctions _ (LaurentSeries ℂ)) (h₂ : F₂ ∈ formalFunctions _ (LaurentSeries ℂ)) :
    tensorState (restrictionMap j hj ha res hres) (restrictionMap j₂ hj₂ ha₂ res₂ hres₂) F₁ F₂ =
      mul (comap (restrictionParts j hj ha res hres) F₁)
        (comap (restrictionParts j₂ hj₂ ha₂ res₂ hres₂) F₂) := by
  rw [tensorState, comap_restrictionMap _ _ _ _ _ h₁, comap_restrictionMap _ _ _ _ _ h₂]

/-- Only the products of elements of the two spaces matter. -/
theorem IsDenseTensorProduct.congr {X₁ X₂ X : Type}
    {H₁ : Submodule (LaurentSeries ℂ) (X₁ → LaurentSeries ℂ)}
    {H₂ : Submodule (LaurentSeries ℂ) (X₂ → LaurentSeries ℂ)}
    {H : Submodule (LaurentSeries ℂ) (X → LaurentSeries ℂ)}
    {μ μ' : (X₁ → LaurentSeries ℂ) → (X₂ → LaurentSeries ℂ) → X → LaurentSeries ℂ}
    (h : IsDenseTensorProduct H₁ H₂ H μ) (hμ : ∀ f ∈ H₁, ∀ g ∈ H₂, μ f g = μ' f g) :
    IsDenseTensorProduct H₁ H₂ H μ' := by
  refine ⟨fun f hf g hg => ⟨hμ f hf g hg ▸ (h.1 f hf g hg).1, fun f' hf' a => ?_,
    fun g' hg' a => ?_⟩, fun k f g hf hg hi hs => h.2.1 k f g hf hg hi ?_, fun F hF S ε hε => ?_⟩
  · rw [← hμ _ (H₁.add_mem (H₁.smul_mem a hf) hf') _ hg, ← hμ _ hf _ hg, ← hμ _ hf' _ hg]
    exact (h.1 f hf g hg).2.1 f' hf' a
  · rw [← hμ _ hf _ (H₂.add_mem (H₂.smul_mem a hg) hg'), ← hμ _ hf _ hg, ← hμ _ hf _ hg']
    exact (h.1 f hf g hg).2.2 g' hg' a
  · exact (Finset.sum_congr rfl fun i _ => hμ _ (hf i) _ (hg i)).trans hs
  · obtain ⟨k, f, g, hf, hg, hd⟩ := h.2.2 F hF S ε hε
    refine ⟨k, f, g, hf, hg, ?_⟩
    rwa [Finset.sum_congr rfl fun i _ => hμ _ (hf i) _ (hg i)] at hd

end FieldTheoryResults.BVBFV

end
