/-
The half twist and the exchange of two pairs of pants in a torus with two holes.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.BoundaryBraiding
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Gluing
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Transfer

/-!
# The half twist and the exchange

A torus with two holes is the union of two pairs of pants, which a homeomorphism exchanges.  A third
pair of pants has both boundary circles as holes, and its half twist exchanges them, too.  If the
parameters of the circles fit, then the two homeomorphisms agree on the boundary.

## Main results

* `AdditionalLemmas.Lego.IsGluing.exists_halfTwist_exchange`
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set Surface Surface.Planar
open BordismPresentation BordismPresentation.Markings BordismPresentation.GenusZero

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {X : ESurface I S} {M N : Marking X} {f : Bool → ℂ → S} {ψ : ℂ → S} {g n : ℕ}

/-- **The half twist and the exchange.**  The half twist `σ` of a pair of pants over the boundary
circles agrees on them with the exchange `τ` of the two pairs of pants. -/
theorem IsGluing.exists_halfTwist_exchange (hS : IsOfType S g n 0)
    (hf : IsGluing X N.curves (N.points ∪ X.markedPoints) (!·) f)
    (hs : ∀ i, N.IsStandardChart (f i)) (hψ : M.IsStandardChart ψ)
    (hl : ∀ z : ℂ, ‖z + 1‖ = 1 / 2 → ψ z = f true (-4 * conj (z + 1)))
    (hr : ∀ z : ℂ, ‖z - 1‖ = 1 / 2 → ψ z = f false (-4 * conj (z - 1))) :
    ∃ (σ τ : S ≃ₜ S) (κ : homeoGroup X.orientation (∅ : Set S)),
      (∀ z ∈ holedDisc 2 pantsHoles, σ (ψ z) = ψ (halfTwist z)) ∧
      (∀ x ∉ ψ '' holedDisc 2 pantsHoles, σ x = x) ∧
      PreservesInside X.orientation X.orientation σ ∧ σ '' X.markedPoints = X.markedPoints ∧
      (∀ P : Marking X, Marking.IsImage σ M P → P.IsBraidingMove M) ∧
      (∀ i, ∀ z ∈ holedDisc 2 pantsHoles, τ (f i z) = f (!i) z) ∧
      PreservesInside X.orientation X.orientation τ ∧ τ '' X.markedPoints = X.markedPoints ∧
      Marking.IsImage τ N N ∧ ∀ x, τ ((κ : S ≃ₜ S) x) = σ x := by
  have h4 : ∀ {w : ℂ}, ‖w‖ = 1 / 2 → ‖-4 * conj w‖ = 2 := fun h => by
    rw [norm_mul, RCLike.norm_conj, h]
    norm_num
  obtain ⟨σ, h1, h2, h3, hσm, h5⟩ := exists_halfTwist hS hψ fun z hz => by
    rcases hz with hz | hz
    · rw [hr z hz]
      exact hf.outer_mem _ _ (h4 hz)
    · rw [hl z hz]
      exact hf.outer_mem _ _ (h4 hz)
  obtain ⟨τ, k1, k2, k3, k4⟩ := hf.exists_exchange hs
  -- they agree on the boundary
  have hb : ∀ x ∈ I.boundary S, σ x = τ x := by
    intro x hx
    obtain ⟨i, z, hz, rfl⟩ := hf.exists_eq x
    have hz2 : ‖z‖ = 2 := by
      rcases open_or_outer_or_hole hz with h | h | h
      · exact absurd hx (mem_region.1 (subset_region (hf.isPieceChart i).2.2.1
          (mem_image_of_mem _ h))).1
      · exact h
      · exact absurd hx (hf.hole_notMem i z h)
    have hw : ‖-conj z / 4‖ = 1 / 2 := by
      rw [norm_div, norm_neg, RCLike.norm_conj, hz2]
      norm_num
    have hz' : -4 * conj (-conj z / 4) = z := by
      rw [map_div₀, map_neg, Complex.conj_conj, show conj (4 : ℂ) = 4 from Complex.conj_ofNat 4]
      ring
    have hwl : ‖-conj z / 4 - 1 + 1‖ = 1 / 2 := by rwa [sub_add_cancel]
    have hwr : ‖-conj z / 4 + 1 - 1‖ = 1 / 2 := by rwa [add_sub_cancel_right]
    have el := hl _ hwl
    have er := hr _ hwr
    rw [sub_add_cancel, hz'] at el
    rw [add_sub_cancel_right, hz'] at er
    rw [k1 i z hz]
    cases i
    · rw [← er, h1 _ (circle_subset right_mem_circles (mem_sphere_iff_norm.2 hwr)),
        halfTwist_right hwr.le, show -conj z / 4 + 1 - 2 = -conj z / 4 - 1 by ring, el]
      rfl
    · rw [← el, h1 _ (circle_subset left_mem_circles
          (by rwa [mem_sphere_iff_norm, sub_neg_eq_add])), halfTwist_left hwl.le,
        show -conj z / 4 - 1 + 2 = -conj z / 4 + 1 by ring, er]
      rfl
  refine ⟨σ, τ, ⟨σ.trans τ.symm, ?_, fun x hx => ?_, image_empty _⟩, h1, h2, h3, hσm, h5, k1, k2,
    k3, k4, fun x => τ.apply_symm_apply (σ x)⟩
  · exact (PreservesInside.comp X h3 (preservesInside_symm k2)).homeomorphPreserves
  · exact (τ.symm_apply_eq).2 (hb x hx)

end AdditionalLemmas.Lego
