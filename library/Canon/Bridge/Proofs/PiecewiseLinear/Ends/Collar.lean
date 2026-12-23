/-
Pushing a low raised boundary back into a polyhedron.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.CollarStep

/-!
# Collars of a compact part of the boundary

A polyhedron with a low set raised over a compact part of its boundary is carried piecewise
affinely onto the polyhedron, chart after chart, the top going to the boundary below it.

## Main results

* `Canon.Ends.exists_collar_push`: the push.
-/

open Set Topology Geometry

namespace Canon.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ}
  {A : Set E} {K : SimplicialComplex ℝ E}

/-- A polyhedron raised by a low enough height over a compact part of its boundary is carried onto
the polyhedron, the top going to the boundary below it and the base outside a given open set
being fixed. -/
theorem exists_collar_push (hK : K.faces.Finite) (hA : IsCompact A)
    (hAX : A ⊆ plBoundary (n + 1) K.space) {N : Set E} (hN : IsOpen N) (hAN : A ⊆ N) :
    ∃ ε > 0, ∀ δ, IsHeight n K.space A δ → (∀ x, δ x ≤ ε) →
      ∃ g : E × ℝ → E, IsPiecewiseAffineBijOn g (raised K.space δ) K.space ∧
        (∀ x ∈ plBoundary (n + 1) K.space, g (x, δ x) = x) ∧
        ∀ x ∈ K.space \ N, g (x, 0) = x := by
  classical
  set X := K.space
  have hstep := fun z : A ↦ exists_lower hK hA hAX (hAX z.2) hN (hAN z.2)
  choose r hr V hV hlower using hstep
  obtain ⟨t, ht⟩ := hA.elim_nhdsWithin_subcover' (fun z hz ↦ V ⟨z, hz⟩)
    fun z hz ↦ nhdsWithin_mono z (fun x hx ↦ (hAX hx).1) (hV ⟨z, hz⟩)
  suffices key : ∀ s : Finset A, ∃ ε > 0, ∀ δ, IsHeight n X A δ → (∀ x, δ x ≤ ε) →
      ∃ δ', IsHeight n X A δ' ∧ (∀ x, δ' x ≤ δ x) ∧ (∀ z ∈ s, ∀ x ∈ V z, δ' x = 0) ∧
        ∃ k : E × ℝ → E × ℝ, IsPiecewiseAffineBijOn k (raised X δ) (raised X δ') ∧
          (∀ x ∈ plBoundary (n + 1) X, k (x, δ x) = (x, δ' x)) ∧
          ∀ x ∈ X \ N, k (x, 0) = (x, 0) by
    obtain ⟨ε, hε, h⟩ := key t
    refine ⟨ε, hε, fun δ hδ hle ↦ ?_⟩
    obtain ⟨δ', hδ', -, hzero, k, hk, htop, hfix⟩ := h δ hδ hle
    have h0 : ∀ x, δ' x = 0 := fun x ↦ by
      by_cases hx : x ∈ A
      · obtain ⟨z, hz, hxV⟩ := mem_iUnion₂.1 (ht hx)
        exact hzero z hz x hxV
      · exact hδ'.eq_zero x hx
    have hfst : IsPiecewiseAffineBijOn Prod.fst (raised X δ') X := by
      refine ⟨isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _, fun p hp ↦ hp.1,
        fun p hp q hq he ↦ Prod.ext he ?_, fun x hx ↦ ⟨(x, 0), ⟨hx, le_rfl, (h0 x).ge⟩, rfl⟩⟩
      linarith [hp.2.1, hp.2.2, hq.2.1, hq.2.2, h0 p.1, h0 q.1]
    exact ⟨Prod.fst ∘ k, hfst.comp hk, fun x hx ↦ congrArg Prod.fst (htop x hx),
      fun x hx ↦ congrArg Prod.fst (hfix x hx)⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨1, one_pos, fun δ hδ _ ↦ ⟨δ, hδ, fun _ ↦ le_rfl, fun z hz ↦ by simp at hz, id,
      ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ (E × ℝ)) _, bijOn_id _⟩,
      fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩⟩
  | insert z s _ ih =>
    obtain ⟨ε, hε, h⟩ := ih
    refine ⟨min ε (r z), lt_min hε (hr z), fun δ hδ hle ↦ ?_⟩
    obtain ⟨δ₁, hδ₁, hle₁, hzero, k₁, hk₁, htop₁, hfix₁⟩ :=
      h δ hδ fun x ↦ (hle x).trans (min_le_left _ _)
    obtain ⟨δ₂, hδ₂, hle₂, hzero₂, k₂, hk₂, htop₂, hfix₂⟩ := hlower z δ₁ hδ₁
    refine ⟨δ₂, hδ₂, fun x ↦ (hle₂ x).trans (hle₁ x), fun w hw x hx ↦ ?_, k₂ ∘ k₁,
      hk₂.comp hk₁, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hzero₂ x hx ((hle₁ x).trans ((hle x).trans (min_le_right _ _)))
      · exact le_antisymm ((hle₂ x).trans (hzero w hw x hx).le) (hδ₂.nonneg x)
    · rw [Function.comp_apply, htop₁ x hx, htop₂ x hx]
    · rw [Function.comp_apply, hfix₁ x hx, hfix₂ x hx]

end Canon.Ends
