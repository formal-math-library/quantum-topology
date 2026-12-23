import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL
import Canon.Lemmas.FoundationalLemmas.ThomSectionSpectrum

/-!
# Sums of levels

For finite-dimensional subspaces `V₁, …, Vₙ` of `U` the sum `V₁ ⊕ ⋯ ⊕ Vₙ ⊆ Uⁿ` grows with each
`Vᵢ`, and its complement in a larger sum is the sum of the complements.

## Main results

* `ComplementaryLemmas.FunctionSpectrum.mem_piLevel`, `mem_piLevel_orthogonal`
* `ComplementaryLemmas.FunctionSpectrum.inclusion`: `V - V'` as the complement in the first summand.
-/

universe u

open Topology CoordinateFree
open CoordinateFree.IndexingSet (imageLevel piLevel)
open WithLp (toLp)

noncomputable section

namespace ComplementaryLemmas.FunctionSpectrum

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {n : ℕ}

/-- A vector lies in a sum of levels when its coordinates lie in the levels. -/
theorem mem_piLevel {V : Fin n → (IndexingSet.univ : IndexingSet U)}
    {y : PiLp 2 fun _ : Fin n => U} : y ∈ (piLevel V).1 ↔ ∀ i, y i ∈ (V i).1 := by
  constructor
  · rintro ⟨z, rfl⟩ i
    exact (z i).2
  · intro h
    exact ⟨fun i => ⟨y i, h i⟩, rfl⟩

/-- A vector is orthogonal to a sum of levels when its coordinates are orthogonal to the levels. -/
theorem mem_piLevel_orthogonal {V : Fin n → (IndexingSet.univ : IndexingSet U)}
    {y : PiLp 2 fun _ : Fin n => U} : y ∈ (piLevel V).1ᗮ ↔ ∀ i, y i ∈ (V i).1ᗮ := by
  constructor
  · intro h i v hv
    have := h (toLp 2 (Pi.single i v)) (mem_piLevel.2 fun j => by
      rcases eq_or_ne j i with rfl | hj
      · simpa using hv
      · simp [hj])
    rw [PiLp.inner_apply, Finset.sum_eq_single i (fun j _ hj => by simp [hj])
      fun h => absurd (Finset.mem_univ i) h] at this
    simpa using this
  · intro h z hz
    rw [PiLp.inner_apply]
    exact Finset.sum_eq_zero fun i _ => h i _ (mem_piLevel.1 hz i)

/-- Sums of levels are monotone. -/
theorem piLevel_mono {V V' : Fin n → (IndexingSet.univ : IndexingSet U)}
    (h : ∀ i, (V i).1 ≤ (V' i).1) : (piLevel V).1 ≤ (piLevel V').1 :=
  fun _ hy => mem_piLevel.2 fun i => h i (mem_piLevel.1 hy i)

/-- Images of sums of levels are monotone. -/
theorem imageLevel_mono (f : LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U)
    {V V' : Fin n → (IndexingSet.univ : IndexingSet U)} (h : ∀ i, (V i).1 ≤ (V' i).1) :
    (imageLevel f V).1 ≤ (imageLevel f V').1 :=
  Submodule.map_mono (piLevel_mono h)

/-- The image of a vector of the complement of a sum of levels. -/
theorem apply_mem_imageLevel (f : LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U)
    {V V' : Fin n → (IndexingSet.univ : IndexingSet U)} {y : PiLp 2 fun _ : Fin n => U}
    (h : ∀ i, y i ∈ (V' i).1 ⊓ (V i).1ᗮ) :
    f y ∈ (imageLevel f V').1 ⊓ (imageLevel f V).1ᗮ := by
  refine ⟨Submodule.mem_map_of_mem (mem_piLevel.2 fun i => (h i).1), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (f.toLinearIsometry.inner_map_map z y).trans
    (mem_piLevel_orthogonal.2 (fun i => (h i).2) z hz)

variable {V V₁ : (IndexingSet.univ : IndexingSet U)}
  {V' V'' : Fin n → (IndexingSet.univ : IndexingSet U)}

/-- The levels `(V, V'₁, …, V'ₙ)` grow with `V`. -/
theorem cons_mono (h : V.1 ≤ V₁.1) (h' : ∀ i, (V' i).1 ≤ (V'' i).1) :
    ∀ i, ((Fin.cons V V' : Fin (n + 1) → (IndexingSet.univ : IndexingSet U)) i).1 ≤
      ((Fin.cons V₁ V'' : Fin (n + 1) → (IndexingSet.univ : IndexingSet U)) i).1 :=
  Fin.cases h h'

/-- The vector `(a, 0, …, 0)` for `a ∈ V₁ - V`. -/
def inclusion (V V₁ : (IndexingSet.univ : IndexingSet U))
    (V' : Fin n → (IndexingSet.univ : IndexingSet U)) :
    ↥(V₁.1 ⊓ V.1ᗮ) ≃ₜ ↥((piLevel (Fin.cons V₁ V' : Fin (n + 1) → _)).1 ⊓
      (piLevel (Fin.cons V V' : Fin (n + 1) → _)).1ᗮ) where
  toFun a := ⟨toLp 2 (Fin.cons (a : U) 0),
    mem_piLevel.2 (Fin.cases a.2.1 fun i => (V' i).1.zero_mem),
    mem_piLevel_orthogonal.2 (Fin.cases a.2.2 fun i => (V' i).1ᗮ.zero_mem)⟩
  invFun y := ⟨y.1 0, mem_piLevel.1 y.2.1 0, mem_piLevel_orthogonal.1 y.2.2 0⟩
  left_inv a := rfl
  right_inv y := Subtype.ext (PiLp.ext (Fin.cases rfl fun i => by
    have h1 := mem_piLevel.1 y.2.1 i.succ
    have h2 := mem_piLevel_orthogonal.1 y.2.2 i.succ
    exact (inner_self_eq_zero (𝕜 := ℝ).1 (h2 _ h1)).symm))
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)) _
    exact Fin.cases continuous_subtype_val fun i => continuous_const
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

end ComplementaryLemmas.FunctionSpectrum
