/-
The points of lifted segments outside the disc of a family of links.
-/
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.ChainLift
import Canon.FoamCategories.SweepAround.Proofs.MoveWrithe.DiscFamily

/-!
# Points outside the disc

A lifted extended arc passes over a short piece outside the disc only on its own two pieces there,
once.  The lifted points outside stay on a family of links that rests over the outside, alone over
their points of the plane; the two ends of a lifted extended arc are such points.

## Main results

* `FloerLinks.OnePigment.MoveWrithe.IsExtendedArc.time_eq_of_proj`: when the lifted arc is over
  such a
  point.
* `FloerLinks.OnePigment.MoveWrithe.IsDiscFamily.stays`: such a point stays, alone.
* `FloerLinks.OnePigment.MoveWrithe.IsExtendedArc.end_facts`: the ends.
-/

noncomputable section

open Set GlFoam FoamCat
open scoped Manifold
open FloerLinks.MovePlacement (EdgeChain)
open FloerLinks.SameLink (point overParam underParam point_eq_cases point_injective point_one
  point_zero)

namespace FloerLinks.OnePigment.MoveWrithe

variable {D : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ} {ε : ℝ} {n : ℕ}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {γ : Fin D.numEdges → ℝ → EuclideanSpace ℝ (Fin 3)} {C : EdgeChain D}

/-- **A lifted extended arc is over a short piece outside the disc only on its own pieces.** -/
theorem IsExtendedArc.time_eq_of_proj (hC : IsExtendedArc D U ε C) (hg : IsSegmentLift D L h γ)
    (hcut : IsCut D ε) (hU : StrictConvex ℝ U) {e : Fin D.numEdges} {s : ℝ}
    (hs : s ∈ Ioc 0 ε ∨ s ∈ Ico (1 - ε) 1) (hout : point D e s ∉ U) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hp : planeProj (chainLift γ C u) = h (point D e s)) :
    (e = C.edge 0 ∧ s ∈ Ico (1 - ε) 1 ∧ u = C.time 0 s) ∨
      (e = C.edge (C.length - 1) ∧ s ∈ Ioc 0 ε ∧ u = C.time (C.length - 1) s) := by
  obtain ⟨hε₀, hε₁, hfar⟩ := id hcut
  have hs₀ : 0 < s ∧ s < 1 := by
    rcases hs with hs | hs
    exacts [⟨hs.1, by linarith [hs.2]⟩, ⟨by linarith [hs.1], hs.2⟩]
  obtain ⟨j, hj, τ, hτ, hτ', rfl, he⟩ := hg.exists_chainLift_eq C hu
  have hpt : point D (C.edge j) τ = point D e s :=
    h.injective (by rw [← hg.proj _ _ hτ', ← he, hp])
  rcases eq_or_ne (C.edge j) e with rfl | hne
  · obtain rfl := point_injective _ hpt
    rcases hC.outer_of_notMem hU hj hτ hout with ⟨rfl, h⟩ | ⟨rfl, h⟩
    exacts [.inl ⟨rfl, h, rfl⟩, .inr ⟨rfl, h, rfl⟩]
  rcases point_eq_cases hne hτ' ⟨hs₀.1.le, hs₀.2.le⟩ hpt with ⟨-, hend⟩ | ⟨c, hc⟩
  · rcases hend with rfl | rfl
    exacts [absurd hs₀.1 (lt_irrefl _), absurd hs₀.2 (lt_irrefl _)]
  · rcases hc with ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;>
      rcases hs with hs | hs <;>
      linarith [(hfar c).1.1, (hfar c).1.2, (hfar c).2.1, (hfar c).2.2, hs.1, hs.2]

/-- **The ends of a lifted extended arc**: the lifts of the two outer points, which are outside
the disc. -/
theorem IsExtendedArc.end_facts (hC : IsExtendedArc D U ε C) (hg : IsSegmentLift D L h γ)
    (hcut : IsCut D ε) (hU : StrictConvex ℝ U) (hfit : FitsDisc D U m) :
    chainLift γ C 0 = γ (C.edge 0) (1 - ε) ∧
      chainLift γ C 1 = γ (C.edge (C.length - 1)) ε ∧
      point D (C.edge 0) (1 - ε) ∉ U ∧ point D (C.edge (C.length - 1)) ε ∉ U := by
  obtain ⟨hε₀, hε₁, -⟩ := id hcut
  have h3 := hC.three_le
  have hlast : C.length - 1 < C.length := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : C.time 0 (1 - ε) = 0 := by simp [EdgeChain.time, hC.lo_zero]
    have hd := (C.lo_lt_hi C.length_pos).2.1.le
    rw [← hC.lo_zero] at e ⊢
    exact (congrArg (chainLift γ C) e.symm).trans (hg.chainLift_time C C.length_pos ⟨le_rfl, hd⟩)
  · have hd := (C.lo_lt_hi hlast).2.1
    have e : C.time (C.length - 1) ε = 1 := by
      rw [EdgeChain.time, hC.lo_last, hC.hi_last, sub_zero, div_self hε₀.ne',
        Nat.cast_sub C.length_pos, Nat.cast_one, sub_add_cancel,
        div_self (Nat.cast_ne_zero.2 C.length_pos.ne')]
    conv_lhs => rw [← e]
    refine hg.chainLift_time C hlast ?_
    rw [hC.lo_last, hC.hi_last]
    exact ⟨hε₀.le, le_rfl⟩
  · refine point_notMem hU hfit hC.start_out ⟨zero_le_one, le_rfl⟩ ⟨by linarith, by linarith⟩
      (by linarith) ?_
    rw [point_one]
    exact hC.head_start_mem
  · refine point_notMem hU hfit hC.stop_out ⟨le_rfl, zero_le_one⟩ ⟨hε₀.le, by linarith⟩
      hε₀.ne' ?_
    rw [point_zero]
    exact hC.tail_stop_mem

/-- **A lifted point outside stays on the family, alone over its point.** -/
theorem IsDiscFamily.stays {X Y : DrawnLink}
    {Φ : ℝ → Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    {γ : Fin X.diagram.numEdges → ℝ → EuclideanSpace ℝ (Fin 3)} (hfam : IsDiscFamily X Y U Φ)
    (hg : IsSegmentLift X.diagram X.link X.chart γ) (hcut : IsCut X.diagram ε)
    {e : Fin X.diagram.numEdges} {s : ℝ} (hs : s ∈ Ioc 0 ε ∨ s ∈ Ico (1 - ε) 1)
    (hout : point X.diagram e s ∉ U) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ e s ∈ (Φ t).carrier ∧
      ∀ x ∈ (Φ t).carrier, planeProj x = planeProj (γ e s) → x = γ e s := by
  have hs₀ : s ∈ Icc (0 : ℝ) 1 := by
    rcases hs with hs | hs
    exacts [⟨hs.1.le, by linarith [hs.2, hcut.2.1]⟩, ⟨by linarith [hs.1, hcut.2.1], hs.2.le⟩]
  have hp := hg.proj e s hs₀
  have hnot : planeProj (γ e s) ∉ X.chart '' U := by
    rw [hp, X.chart.injective.mem_set_image]
    exact hout
  refine fun t ht => ⟨(hfam.rest t ht _ hnot).2 (hg.mem e s hs₀), fun x hx hxp => ?_⟩
  exact hg.eq_of_proj_eq_outer hcut hs ((hfam.rest t ht x (hxp.symm ▸ hnot)).1 hx) (hxp.trans hp)

end FloerLinks.OnePigment.MoveWrithe

end
