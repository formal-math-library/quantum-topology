/-
A relation of framed systems that multiplies the coordinates by the ratios along a level cycle.
-/
import Canon.FockGoncharov.DonaldsonThomas.Proofs.SystemRun
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.CycleGeneric

/-!
# Reflections along a cycle are runs

Suppose that the images of a system under a relation are governed by a twisted periodic solution
`r` of the recurrence of the gaps along a cycle of inner vertices: where `r` has no zero, the new
coordinates are the old ones times the powers of the quotients `r i / r (i + 1)` given by the
potentials.  Then the relation is the run along the cycle followed by the exchange of the first
two vertices.  The cycle is balanced at the boundary vertices as well, so the run returns the
matrix of the whole seed.

## Main statements

* `GarsideBaxter.DonaldsonThomas.isSeedRun_cycleRun`: the return of the whole seed.
* `GarsideBaxter.DonaldsonThomas.isTrackedRun_of_cycle`.
-/

open Cluster FockGoncharov Surface Finset

namespace GarsideBaxter.DonaldsonThomas

universe u

variable {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M} {F E : Type*} [Fintype F]
  {T : IdealTriangulation ↥((P : Set M)ᶜ) F E}

open Classical in
/-- **The run along a cycle returns the whole seed**, with the first two vertices exchanged. -/
theorem isSeedRun_cycleRun {side : F → Fin 3 → E} {v : ℕ → InnerVertex side m} {n : ℕ}
    (h : IsMutationCycle (vertexExchange side m) (fun u => (v u).1) (n + 2))
    {C : Quot (VertexGlued side m) ≃ Quot (VertexGlued side m) → Prop}
    (hC : C (Equiv.swap (v 0).1 (v 1).1)) :
    IsSeedRunWith side side m C (cycleRun v n) (Equiv.swap (v 0) (v 1)) := by
  refine ⟨Equiv.swap (v 0).1 (v 1).1, hC, fun u => ?_, fun a b _ => ?_⟩
  · rcases eq_or_ne u (v 0) with rfl | h₀
    · simp only [Equiv.swap_apply_left]
    rcases eq_or_ne u (v 1) with rfl | h₁
    · simp only [Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne (mt Subtype.ext h₀) (mt Subtype.ext h₁),
        Equiv.swap_apply_of_ne_of_ne h₀ h₁]
  · rw [map_cycleRun, foldl_cycleRun n _ h]
    simp

/-- **A reflection along a cycle is the run along it.** -/
theorem isTrackedRun_of_cycle [Finite (InnerVertex T.side m)] {v : ℕ → InnerVertex T.side m}
    {n : ℕ} {d : InnerVertex T.side m → ℕ → ℤ} {Φ : SystemRel m P}
    (h : IsMutationCycle (vertexExchange T.side m) (fun u => (v u).1) (n + 2))
    (hd : ∀ j, IsCycleWeight (mTriangulationExchange T m) v (n + 2) j (d j))
    (hex : HoldsGenerically fun K _ _ x => ∀ L : FramedLocalSystem K m P,
      HasInnerCoordinates T L x → ∃ L', Φ K L L')
    (himage : ∀ (K : Type) [Field K] [CharZero K] (x : InnerVertex T.side m → K)
      (L L' : FramedLocalSystem K m P), HasInnerCoordinates T L x → Φ K L L' →
      ∃ (a : K) (r : ℕ → K), r 0 ≠ r 1 ∧
        (∀ i, i + 1 < n + 2 → r i - r (i + 1) = x (v (i + 1)) * (r (i + 1) - r (i + 2))) ∧
        r (n + 1) - r (n + 2) = a * (x (v 0) * (r 0 - r 1)) ∧ r (n + 2) = a * r 0 ∧
        (a ≠ 1 → (∀ i ≤ n + 2, r i ≠ 0) → HasInnerCoordinates T L' fun j =>
          x j * ∏ i ∈ range (n + 2), (r i / r (i + 1)) ^ d j (cycleNext (n + 2) i))) :
    IsTrackedRun T T id Φ := by
  have h' : IsMutationCycle (mTriangulationExchange T m) v (n + 2) := by
    rw [mTriangulationExchange_eq_submatrix]
    exact h.submatrix Subtype.val_injective
  refine ⟨cycleRun v n, Equiv.swap (v 0) (v 1), by
    convert isSeedRun_cycleRun h (C := IsBoundaryTracked T T id) (isBoundaryTracked_of_forall
      fun u hu => Equiv.swap_apply_of_ne_of_ne (fun e => hu (e ▸ val_mem_innerVertices _))
        fun e => hu (e ▸ val_mem_innerVertices _)),
    (hex.and (holdsGenerically_cycleRun h' hd)).mono fun K _ _ x _ hx L hL =>
      ⟨hx.1 L hL, fun L' hL' => ?_⟩⟩
  obtain ⟨a, r, h01, hrec, hfirst, hper, hnew⟩ := himage K x L L' hL hL'
  obtain ⟨ha, hr, hrun⟩ := hx.2 a r h01 hrec hfirst hper
  simpa only [hrun] using hnew ha hr

end GarsideBaxter.DonaldsonThomas
