import Canon.GaussDiagram.Formula.LongGaussDiagram
import Canon.GaussDiagram.Formula.LongKnot.Sanity
import Canon.GaussDiagram.Based.Sanity
import Canon.GaussDiagram.BasedRealizable.Sanity
import Canon.GaussDiagram.Formula.Witnesses.Trefoil

/-!
# Tests for the Gauss diagram of a long knot diagram

The Gauss diagrams of the straight line and of the lines with one kink of each kind: the arrow
runs from the overpass to the underpass and carries the local writhe. The diagrams of these
long knots and of the long trefoil are realizable based Gauss diagrams.
-/

namespace Knot.LongKnot.GaussSanity

open Kink Sanity

/-- The straight line has the Gauss diagram without arrows. -/
theorem hasGaussDiagram_straight :
    straight.HasGaussDiagram BasedGaussDiagram.Tests.empty := by
  refine ⟨isRegular_straight, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun s t hst h => absurd ?_ hst⟩
  simpa [proj, Diagram.vertProj, straight_apply] using congrArg (fun p => p 0) h

/-- The two crossing parameters of a kink with loop size `1`. -/
theorem eq_half_of_proj_eq {e c : ℝ} (he : e ≠ 0) (hc : c ≠ 0) {s t : ℝ} (hst : s ≠ t)
    (h : (knot 1 e c he (Or.inr hc)).proj s = (knot 1 e c he (Or.inr hc)).proj t) :
    (s = 1 / 2 ∧ t = -(1 / 2)) ∨ (s = -(1 / 2) ∧ t = 1 / 2) := by
  have h' : s = t ∨ (s = -t ∧ |s| < 1 ∧ (1 : ℝ) * bump s = 1) := by
    refine eq_or_crossing (c := c) he ?_ ?_
    · simpa [proj, Diagram.vertProj, knot] using congrArg (fun p => p 0) h
    · simpa [proj, Diagram.vertProj, knot] using congrArg (fun p => p 1) h
  obtain ⟨h1, h2, h3⟩ := h'.resolve_left hst
  rw [one_mul] at h3
  rcases eq_or_eq_neg_of_bump_eq (h3.trans bump_half.symm) h2 with h4 | h4
  · exact Or.inl ⟨h4, by linarith⟩
  · exact Or.inr ⟨h4, by linarith⟩

/-- The projected points at the two crossing parameters coincide. -/
theorem proj_half (e c : ℝ) (he : e ≠ 0) (hc : c ≠ 0) :
    (knot 1 e c he (Or.inr hc)).proj (-(1 / 2)) = (knot 1 e c he (Or.inr hc)).proj (1 / 2) := by
  rw [proj_knot, proj_knot, bump_neg, bump_half]
  norm_num

/-- The crossing of a kink with loop size `1`: heights and the sign of the velocities. -/
theorem kink_values (e c : ℝ) (he : e ≠ 0) (hc : c ≠ 0) :
    knot 1 e c he (Or.inr hc) (1 / 2) 2 = c / 2 ∧
    knot 1 e c he (Or.inr hc) (-(1 / 2)) 2 = -(c / 2) ∧
    Diagram.planeDet (deriv (knot 1 e c he (Or.inr hc)).proj (1 / 2))
      (deriv (knot 1 e c he (Or.inr hc)).proj (-(1 / 2))) = 256 / 81 * e := by
  have h1 : bump (-(1 / 2)) = 1 := by rw [bump_neg, bump_half]
  refine ⟨?_, ?_, ?_⟩
  · change c * (1 / 2 * bump (1 / 2)) = c / 2
    rw [bump_half]; ring
  · change c * (-(1 / 2) * bump (-(1 / 2))) = -(c / 2)
    rw [h1]; ring
  · rw [deriv_proj_knot, deriv_proj_knot, deriv_bump_half, deriv_bump_neg_half, h1, bump_half]
    simp [Diagram.planeDet]
    ring

/-- The crossing of a kink is placed at `-1/2` and `1/2`, whichever way it is written. -/
theorem placement_kink {e c : ℝ} (he : e ≠ 0) (hc : c ≠ 0) {h : Bool} {s : ℤˣ}
    (hG : (knot 1 e c he (Or.inr hc)).HasGaussDiagram (BasedGaussDiagram.Tests.oneArrow h s)) :
    (h = true ↔ 0 < c) := by
  obtain ⟨-, θ, hmono, hi, -, -⟩ := hG
  have h01 : θ (0 : Fin 2) < θ (1 : Fin 2) := hmono (show (0 : Fin 2) < 1 by decide)
  obtain ⟨hp, hh⟩ := hi (0 : Fin 2)
  rcases eq_half_of_proj_eq he hc h01.ne hp with ⟨a, b⟩ | ⟨a, b⟩
  · rw [a, b] at h01; norm_num at h01
  · change h = true ↔ knot 1 e c he (Or.inr hc) (θ (0 : Fin 2)) 2 <
      knot 1 e c he (Or.inr hc) (θ (1 : Fin 2)) 2 at hh
    rw [a, b, (kink_values e c he hc).1, (kink_values e c he hc).2.1] at hh
    rw [hh]
    constructor <;> intro <;> linarith

/-- The Gauss diagram of a kink: the head is first when the second passage is the higher one, and
the sign is that of `e` then. -/
theorem hasGaussDiagram_knot (e c : ℝ) (he : e ≠ 0) (hc : c ≠ 0) (h : Bool) (s : ℤˣ)
    (hh : h = true ↔ 0 < c) (hs : s = 1 ↔ 0 < e * c) :
    (knot 1 e c he (Or.inr hc)).HasGaussDiagram (BasedGaussDiagram.Tests.oneArrow h s) := by
  obtain ⟨hR, hL, hdet⟩ := kink_values e c he hc
  have hswap : Diagram.planeDet (deriv (knot 1 e c he (Or.inr hc)).proj (-(1 / 2)))
      (deriv (knot 1 e c he (Or.inr hc)).proj (1 / 2)) = -(256 / 81 * e) := by
    rw [← hdet]; simp [Diagram.planeDet]; ring
  refine ⟨isRegular_knot _ _ _ _ _ (by simpa using one_lt_bump_zero.ne'),
    (![-(1 / 2), 1 / 2] : Fin 2 → ℝ), ?_, fun i => ?_, fun i hi => ?_, fun s' t' hst hp => ?_⟩
  · refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    change -(1 / 2 : ℝ) < 1 / 2
    norm_num
  · change Fin 2 at i
    fin_cases i
    · refine ⟨proj_half e c he hc, ?_⟩
      change h = true ↔ knot 1 e c he (Or.inr hc) (-(1 / 2)) 2 <
        knot 1 e c he (Or.inr hc) (1 / 2) 2
      rw [hR, hL, hh]
      constructor <;> intro <;> linarith
    · refine ⟨(proj_half e c he hc).symm, ?_⟩
      change (!h) = true ↔ knot 1 e c he (Or.inr hc) (1 / 2) 2 <
        knot 1 e c he (Or.inr hc) (-(1 / 2)) 2
      rw [hR, hL, Bool.not_eq_true', ← Bool.not_eq_true, hh]
      constructor <;> intro h'
      · have := lt_of_le_of_ne (not_lt.1 h') hc; linarith
      · linarith
  · change Fin 2 at i
    fin_cases i
    · change s = 1 ↔ 0 < Diagram.planeDet (deriv (knot 1 e c he (Or.inr hc)).proj (1 / 2))
        (deriv (knot 1 e c he (Or.inr hc)).proj (-(1 / 2)))
      have hcp : 0 < c := hh.1 hi
      rw [hs, hdet]
      constructor <;> intro h' <;> nlinarith
    · change s = 1 ↔ 0 < Diagram.planeDet (deriv (knot 1 e c he (Or.inr hc)).proj (-(1 / 2)))
        (deriv (knot 1 e c he (Or.inr hc)).proj (1 / 2))
      have hh' : (!h) = true := hi
      have hcn : c < 0 := by
        refine lt_of_le_of_ne (not_lt.1 fun h' => ?_) hc
        rw [hh.2 h'] at hh'
        exact absurd hh' (by simp)
      rw [hs, hswap]
      constructor <;> intro h' <;> nlinarith
  · rcases eq_half_of_proj_eq he hc hst hp with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨(1 : Fin 2), h1.symm⟩
    · exact ⟨(0 : Fin 2), h1.symm⟩

/-- The kink whose second passage is higher, with the lower branch turning left: head first,
sign `+1`. -/
theorem hasGaussDiagram_kink :
    kink.HasGaussDiagram (BasedGaussDiagram.Tests.oneArrow true 1) :=
  hasGaussDiagram_knot 1 1 one_ne_zero one_ne_zero true 1 (by norm_num) (by norm_num)

/-- Lifting the whole kink does not change its diagram: only the two heights over a crossing
are compared with each other. -/
theorem hasGaussDiagram_lifted :
    lifted.HasGaussDiagram (BasedGaussDiagram.Tests.oneArrow true 1) := by
  obtain ⟨hreg, θ, hmono, hi, hsign, hall⟩ := hasGaussDiagram_kink
  have hp : lifted.proj = kink.proj := proj_lifted
  refine ⟨by rw [IsRegular, hp]; exact hreg, θ, hmono, fun i => ⟨by rw [hp]; exact (hi i).1, ?_⟩,
    fun i h => by rw [hp]; exact hsign i h, fun s t hst h => hall s t hst (by rwa [hp] at h)⟩
  have hz : ∀ t, lifted t 2 = kink t 2 + 2 * bump t := fun t => by
    simp [lifted, kink, knot, curve]
    ring
  have hy := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) (hi i).1
  simp only [kink, proj_knot] at hy
  simp at hy
  rw [(hi i).2, hz, hz, hy]
  constructor <;> intro <;> linarith

/-- The mirror kink, with the crossing switched: tail first, sign `-1`. -/
theorem hasGaussDiagram_kink_mirror :
    (knot 1 1 (-1) one_ne_zero (Or.inr (by norm_num))).HasGaussDiagram
      (BasedGaussDiagram.Tests.oneArrow false (-1)) :=
  hasGaussDiagram_knot 1 (-1) one_ne_zero (by norm_num) false (-1) (by norm_num) (by norm_num)

/-- The kink drawn on the other side: head first, sign `-1`. -/
theorem hasGaussDiagram_kink_reflected :
    (knot 1 (-1) 1 (by norm_num) (Or.inr one_ne_zero)).HasGaussDiagram
      (BasedGaussDiagram.Tests.oneArrow true (-1)) :=
  hasGaussDiagram_knot (-1) 1 (by norm_num) one_ne_zero true (-1) (by norm_num) (by norm_num)

/-- The diagram without arrows is not the Gauss diagram of the kink: every crossing has its
arrow. -/
theorem not_hasGaussDiagram_kink_empty :
    ¬ kink.HasGaussDiagram BasedGaussDiagram.Tests.empty := by
  rintro ⟨-, θ, -, -, -, hall⟩
  obtain ⟨i, -⟩ := hall (-(1 / 2)) (1 / 2) (by norm_num) (proj_half 1 1 one_ne_zero one_ne_zero)
  exact i.elim0

/-- The kink's arrow does not point the other way. -/
theorem not_hasGaussDiagram_kink_false (s : ℤˣ) :
    ¬ kink.HasGaussDiagram (BasedGaussDiagram.Tests.oneArrow false s) := fun h =>
  absurd ((placement_kink one_ne_zero one_ne_zero h).2 one_pos) (by simp)

/-- A diagram with a cusp has no Gauss diagram. -/
theorem exists_forall_not_hasGaussDiagram : ∃ K : LongKnot, ∀ G, ¬ K.HasGaussDiagram G :=
  exists_not_isRegular.imp fun _ h _ hG => h hG.1

/-- The kink has one Gauss diagram only. -/
theorem eq_oneArrow_of_hasGaussDiagram_kink {G : BasedGaussDiagram}
    (h : kink.HasGaussDiagram G) : G = BasedGaussDiagram.Tests.oneArrow true 1 := by
  obtain ⟨hreg, θ, hmono, hi, hsign, hall⟩ := h
  have hpm : ∀ i, θ i = 1 / 2 ∨ θ i = -(1 / 2) := fun i => by
    have hne : θ i ≠ θ (G.partner i) :=
      fun he => BasedGaussDiagram.Tests.partner_ne G i (hmono.injective he).symm
    rcases eq_half_of_proj_eq one_ne_zero one_ne_zero hne (hi i).1 with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Or.inl h1
    · exact Or.inr h1
  have hcard : G.arrows = 1 := by
    have hle : Fintype.card (Fin (2 * G.arrows)) ≤ Fintype.card Bool := by
      refine Fintype.card_le_of_injective (fun i => decide (θ i = 1 / 2)) fun i j hij => ?_
      apply hmono.injective
      rcases hpm i with h1 | h1 <;> rcases hpm j with h2 | h2 <;> rw [h1, h2] <;>
        norm_num [h1, h2] at hij
    simp at hle
    obtain ⟨i, -⟩ := hall (-(1 / 2)) (1 / 2) (by norm_num) (proj_half 1 1 one_ne_zero one_ne_zero)
    have := i.isLt
    omega
  obtain ⟨b, s, rfl⟩ := BasedGaussDiagram.Tests.exists_eq_oneArrow G hcard
  have hb : b = true := (placement_kink one_ne_zero one_ne_zero
    ⟨hreg, θ, hmono, hi, hsign, hall⟩).2 one_pos
  subst hb
  have h01 : θ (0 : Fin 2) < θ (1 : Fin 2) := hmono (show (0 : Fin 2) < 1 by decide)
  have h0 : θ (0 : Fin 2) = -(1 / 2) ∧ θ (1 : Fin 2) = 1 / 2 := by
    rcases hpm (0 : Fin 2) with a | a <;> rcases hpm (1 : Fin 2) with b | b <;>
      rw [a, b] at h01 <;> norm_num at h01
    exact ⟨a, b⟩
  have hs : s = 1 := by
    refine (hsign (0 : Fin 2) rfl).2 ?_
    change 0 < Diagram.planeDet (deriv kink.proj (θ (1 : Fin 2))) (deriv kink.proj (θ (0 : Fin 2)))
    rw [h0.1, h0.2, kink, (kink_values 1 1 one_ne_zero one_ne_zero).2.2]
    norm_num
  rw [hs]

/-- The Gauss diagram of the long trefoil is realizable: it is the based diagram of the closed
trefoil seen from the next point. -/
theorem isRealizable_trefoil :
    Trefoil.knot.HasGaussDiagram Trefoil.diagram ∧ Trefoil.diagram.IsRealizable := by
  refine ⟨Trefoil.hasGaussDiagram_knot, ?_⟩
  have e : BasedGaussDiagram.Tests.rotate BasedGaussDiagram.Tests.trefoil = Trefoil.diagram := by
    refine BasedGaussDiagram.ext_of_val rfl ?_ ?_ ?_ <;> decide
  exact e ▸ (BasedGaussDiagram.isRealizable_rotate_iff _).2
    BasedGaussDiagram.isRealizable_trefoil

/-- Among the diagrams with one arrow, those of long knots are the realizable ones: all four. -/
theorem exists_hasGaussDiagram_oneArrow (h : Bool) (s : ℤˣ) :
    (∃ K : LongKnot, K.HasGaussDiagram (BasedGaussDiagram.Tests.oneArrow h s)) ∧
      (BasedGaussDiagram.Tests.oneArrow h s).IsRealizable := by
  refine ⟨?_, BasedGaussDiagram.isRealizable_oneArrow h s⟩
  rcases Int.units_eq_one_or s with rfl | rfl <;> cases h
  · exact ⟨_, hasGaussDiagram_knot (-1) (-1) (by norm_num) (by norm_num) false 1 (by norm_num)
      (by norm_num)⟩
  · exact ⟨_, hasGaussDiagram_knot 1 1 one_ne_zero one_ne_zero true 1 (by norm_num) (by norm_num)⟩
  · exact ⟨_, hasGaussDiagram_knot 1 (-1) one_ne_zero (by norm_num) false (-1) (by norm_num)
      (by norm_num)⟩
  · exact ⟨_, hasGaussDiagram_knot (-1) 1 (by norm_num) one_ne_zero true (-1) (by norm_num)
      (by norm_num)⟩

end Knot.LongKnot.GaussSanity
