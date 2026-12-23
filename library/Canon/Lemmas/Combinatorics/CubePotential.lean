import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-!
# A closed edge labelling of a cube is exact

If every edge of the cube of subsets of `α` carries an element of a commutative group and the two
products around every square agree, then the labels are the quotients of values at the vertices.
For `λ` valued in the non-zero scalars this is the rescaling that turns identifications of the
vertices of two commutative cubes agreeing up to scalars into an isomorphism of cubes.
-/

namespace Finset

variable {α : Type*} [LinearOrder α] {G : Type*} [CommGroup G]

/-- A labelling of the edges of the cube of finite subsets whose products around every square
agree is the boundary of a labelling of the vertices, normalised at the empty set. -/
theorem exists_cube_potential (l : Finset α → α → G)
    (hsq : ∀ δ : Finset α, ∀ s t, s ≠ t → s ∉ δ → t ∉ δ →
      l δ s * l (insert s δ) t = l δ t * l (insert t δ) s) :
    ∃ μ : Finset α → G, μ ∅ = 1 ∧ ∀ δ s, s ∉ δ → μ (insert s δ) = μ δ * l δ s := by
  classical
  refine ⟨fun δ => ∏ c ∈ δ, l (δ.filter (· < c)) c, by simp, fun δ s hs => ?_⟩
  -- adding an element above the whole set multiplies by its label
  have above : ∀ (δ : Finset α) (s : α), (∀ x ∈ δ, x < s) →
      ∏ c ∈ insert s δ, l ((insert s δ).filter (· < c)) c =
        (∏ c ∈ δ, l (δ.filter (· < c)) c) * l δ s := by
    intro δ s h
    rw [prod_insert fun h' => lt_irrefl s (h s h'), mul_comm]
    congr 1
    · refine prod_congr rfl fun c hc => ?_
      rw [filter_insert, if_neg (h c hc).not_gt]
    · rw [filter_insert, if_neg (lt_irrefl s), filter_true_of_mem h]
  induction δ using Finset.induction_on_max generalizing s with
  | empty => exact above ∅ s (by simp)
  | insert m δ hm ih =>
    rcases lt_trichotomy s m with h | h | h
    · have hsδ : s ∉ δ := fun h' => hs (mem_insert_of_mem h')
      have hmδ : m ∉ δ := fun h' => lt_irrefl m (hm m h')
      have hm' : ∀ x ∈ insert s δ, x < m := by
        intro x hx
        rcases mem_insert.1 hx with rfl | hx
        exacts [h, hm x hx]
      beta_reduce at ih ⊢
      rw [insert_comm, above _ m hm', ih s hsδ, above δ m hm, mul_assoc, mul_assoc,
        hsq δ s m h.ne hsδ hmδ]
    · exact absurd (h ▸ mem_insert_self m δ) hs
    · refine above (insert m δ) s fun x hx => ?_
      rcases mem_insert.1 hx with rfl | hx
      exacts [h, (hm x hx).trans h]

end Finset
