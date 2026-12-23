/-
Links with a connected alternating diagram are quasi-alternating.
-/
import Canon.Knot.Alternating
import Canon.Knot.QuasiAlternating
import Canon.Lemmas.Diagram.CodeLink
import Canon.Lemmas.Diagram.CurlDiagramOf
import Canon.Lemmas.Diagram.LinkOfCode
import Canon.Lemmas.Diagram.NugatoryResolve
import Canon.Lemmas.FloerAnalysis.BDC.CoverHomology
import Canon.Lemmas.Khovanov.Thin.Links
import Canon.Lemmas.Knot.SplitDiagram

/-!
# Alternating links are quasi-alternating

Every link with a connected alternating diagram is quasi-alternating, by induction on the number of
crossings.  At a crossing with two connected smoothings the determinant is additive.  If there is
no such crossing, every crossing is nugatory; an innermost one is then a curl, and removing it does
not change the link.

## Main results

* `Checks.AlternatingQuasi.exists_curl`: a diagram with nugatory crossings only has a curl.
* `Checks.AlternatingQuasi.isQuasiAlternating_of_isAlternating`: connected alternating diagrams.
* `Checks.AlternatingQuasi.isQuasiAlternating_of_not_isSplitLink`: alternating links that are not
  split.
-/

open Diagram Equiv Equiv.Perm
open scoped Manifold

namespace Checks.AlternatingQuasi

variable {P : PD}

/-- **An innermost nugatory crossing is a curl.** -/
theorem exists_curl (hpos : 0 < P.numCrossings)
    (h : ∀ c : P.Crossing, ∃ i, (P.rotPerm * P.edgePerm).SameCycle (c, i) (c, i + 2)) :
    ∃ d : P.Dart, P.edge d = P.rot d := by
  classical
  have hadd : ∀ a : ZMod 4, a + 2 + 2 = a := by decide
  obtain ⟨⟨v, i⟩, hvi, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter fun d : P.Dart => (P.rotPerm * P.edgePerm).SameCycle d (d.1, d.2 + 2))
    (fun d => (P.sideCrossings d.1 d.2).card) (by
      obtain ⟨i, hi⟩ := h ⟨0, hpos⟩
      exact ⟨(⟨0, hpos⟩, i), Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩)
  have hF := (Finset.mem_filter.1 hvi).2
  refine ⟨(v, i), by_contra fun hk => ?_⟩
  set w := (P.edge (v, i)).1
  have hw : w ∈ P.sideCrossings v i := (PD.edge_mem_sideCrossings_of_ne hF hk).1
  -- the side of `w` that does not contain `v`
  obtain ⟨k, hG, hv⟩ : ∃ k, (P.rotPerm * P.edgePerm).SameCycle (w, k) (w, k + 2) ∧
      v ∉ P.sideCrossings w k := by
    obtain ⟨j, hj⟩ := h w
    by_contra! hcon
    have h1 := hcon j hj
    have h2 := hcon (j + 2) (by rw [hadd]; exact hj.symm)
    have hrel : P.splitRel w (j + 2) = P.splitRel w j := by
      unfold PD.splitRel PD.splitRot
      rw [hadd, swap_comm]
    simp only [PD.sideCrossings, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [hrel] at h2
    exact PD.not_sup_sameCycle_of_sameCycle ((by decide : ∀ a : ZMod 4, a ≠ a + 2) j) hj
      (Setoid.trans' _ h1.2 (Setoid.symm' _ h2.2))
  have hsub : P.sideCrossings w k ⊆ P.sideCrossings v i := by
    intro x hx
    have hxv : x ≠ v := fun e => hv (e ▸ hx)
    have hvw : v ≠ w := fun e => PD.notMem_sideCrossings (e ▸ hw)
    have hside : ∀ d : P.Dart, P.splitRel w k (w, k) d → d.1 ≠ v := fun d hd e =>
      ((PD.splitRel_iff hG).1 hd).elim (fun h => hv (e ▸ h)) fun h =>
        hvw (e.symm.trans (h.elim (congrArg Prod.fst) (congrArg Prod.fst)))
    have hat : ∀ d d' : P.Dart, d.1 = d'.1 → d.1 ≠ v → P.splitRel v i d d' := by
      rintro ⟨y, a⟩ ⟨_, b⟩ rfl hy
      exact Setoid.trans' _ (Setoid.symm' _ (PD.splitRel_of_fst_eq hy a))
        (PD.splitRel_of_fst_eq hy b)
    have hcongr : ∀ (r : Setoid P.Dart) (a d d' : P.Dart), r d d' → (r a d' ↔ r a d) :=
      fun r a d d' hd => ⟨fun h => Setoid.trans' _ h (Setoid.symm' _ hd),
        fun h => Setoid.trans' _ h hd⟩
    have hx' := (PD.splitRel_iff (d := (x, 0)) hG).2 (Or.inl hx)
    have key := (PD.iff_of_splitRel (v := w) (i := k)
      (p := fun d => P.splitRel w k (w, k) d ∧ P.splitRel v i (v, i) d)
      (fun d => by
        rw [hcongr _ _ d _ (PD.splitRel_splitRot d)]
        exact and_congr_right fun hd =>
          hcongr _ _ _ _ (hat d _ (PD.splitRot_fst d).symm (hside d hd)))
      (fun d => by
        rw [hcongr _ _ d _ (PD.splitRel_edge d), hcongr _ _ d _ (PD.splitRel_edge d)]) hx').1
      ⟨Setoid.refl' _ _, (PD.splitRel_iff hF).2 (Or.inl hw)⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hxv, key.2⟩
  have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2
    ⟨hsub, fun e => PD.notMem_sideCrossings (e ▸ hw)⟩)
  exact absurd (hmin (w, k) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hG⟩)) (not_le.2 hlt)

/-- A crossing of an alternating diagram is nugatory if its two arcs in a constant state lie on one
circle. -/
theorem exists_sameCycle (halt : P.IsAlternating) {b : Bool} {c : P.Crossing}
    (hc : P.dartCircle (fun _ => b) (c, 0) = P.dartCircle (fun _ => b) (c, 2)) :
    ∃ i, (P.rotPerm * P.edgePerm).SameCycle (c, i) (c, i + 2) := by
  obtain ⟨i, hi⟩ : ∃ i, P.isOver (c, i) = !b := by
    by_cases h0 : P.isOver (c, 0) = !b
    · exact ⟨0, h0⟩
    · exact ⟨0 + 1, by rw [P.isOver_rot, Bool.eq_not_iff.2 h0, Bool.not_not]⟩
  have hp := P.sym2_dartCircle_opp (fun _ => b) c i
  rw [hc] at hp
  refine ⟨i, halt.sameCycle_of_dartCircle_eq (k := !b) hi ?_ ?_⟩
  · rw [show i + 2 = i + 1 + 1 by rw [add_assoc]; rfl, P.isOver_rot, P.isOver_rot, hi,
      Bool.not_not]
  · rw [Bool.not_not]
    rcases Sym2.eq_iff.1 hp with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb]

/-- Removing a curl from a connected alternating diagram keeps it connected. -/
theorem isConnected_resolve_curl (halt : P.IsAlternating) (hc : P.IsConnected) {d : P.Dart}
    (hd : P.edge d = P.rot d) : (P.resolve d.1 (!P.isOver d)).IsConnected := by
  have hne : P.dartCircle (fun _ => P.isOver d) (d.1, 0) ≠
      P.dartCircle (fun _ => P.isOver d) (d.1, 2) := by
    intro h
    have hs : P.smooth (fun _ => P.isOver d) d = P.rot d := P.smooth_isOver d rfl
    have hinv : ∀ f : P.Dart → P.Dart, Function.Involutive f → f d = P.rot d → ∀ x,
        (x = d ∨ x = P.rot d) ↔ f x = d ∨ f x = P.rot d := by
      intro f hf hfd x
      constructor
      · rintro (rfl | rfl)
        exacts [Or.inr hfd, Or.inl (by rw [← hfd, hf])]
      · rintro (e | e)
        exacts [Or.inr (by rw [← hfd, ← e, hf]), Or.inl (hf.injective (e.trans hfd.symm))]
    have hle : StateCircles.circleSetoid P.edge (P.smooth fun _ => P.isOver d) ≤
        Setoid.ker fun x => x = d ∨ x = P.rot d := by
      refine Setoid.eqvGen_le ?_
      rintro x _ (rfl | rfl)
      exacts [propext (hinv _ P.edge_edge hd x), propext (hinv _ (P.smooth_involutive _) hs x)]
    have h' := iff_of_eq (hle (PD.circleSetoid_of_dartCircle_eq h))
    obtain ⟨c, i⟩ := d
    simp only [PD.rot, Prod.mk.injEq, true_and] at h'
    exact (by decide : ∀ i : ZMod 4, ¬ ((0 = i ∨ 0 = i + 1) ↔ (2 = i ∨ 2 = i + 1))) i h'
  cases hb : P.isOver d
  · rw [hb] at hne
    exact (halt.isConnected_resolve_true hc d.1 hne).1
  · rw [hb] at hne
    exact (halt.isConnected_resolve_false hc d.1 hne).1

/-- **Additivity of the determinant** at a crossing of a connected alternating diagram whose two
smoothings are connected. -/
theorem norm_oneCircleSum_eq_add (halt : P.IsAlternating) (hc : P.IsConnected) {c : P.Crossing}
    (hA : P.dartCircle (fun _ => false) (c, 0) ≠ P.dartCircle (fun _ => false) (c, 2))
    (hB : P.dartCircle (fun _ => true) (c, 0) ≠ P.dartCircle (fun _ => true) (c, 2)) :
    ‖Goeritz.oneCircleSum P‖ = ‖Goeritz.oneCircleSum (P.resolve c false)‖ +
      ‖Goeritz.oneCircleSum (P.resolve c true)‖ := by
  obtain ⟨hc0, hs0⟩ := halt.isConnected_resolve_false hc c hB
  obtain ⟨hc1, hs1⟩ := halt.isConnected_resolve_true hc c hA
  obtain ⟨r, hr, h⟩ :=
    Goeritz.exists_pos_oneCircleSum_eq_of_isAlternating (halt.resolve c false) hc0
  obtain ⟨r', hr', h'⟩ :=
    Goeritz.exists_pos_oneCircleSum_eq_of_isAlternating (halt.resolve c true) hc1
  have hI : Complex.I * Complex.I ^ (((P.resolve c true).numCircles (fun _ => false) : ℤ) - 1) =
      Complex.I ^ ((P.numCircles (fun _ => false) : ℤ) - 1) := by
    rw [← zpow_one_add₀ Complex.I_ne_zero, ← hs1]
    congr 1
    push_cast
    ring
  have hsum : Goeritz.oneCircleSum P =
      Complex.I ^ ((P.numCircles (fun _ => false) : ℤ) - 1) * ((r + r' : ℝ) : ℂ) := by
    rw [Goeritz.oneCircleSum_eq_add c, h, h', ← mul_assoc, hI, hs0]
    push_cast
    ring
  rw [hsum, h, h']
  simp only [norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hr'.le, Real.norm_of_nonneg (add_pos hr hr').le]

variable {k : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}

/-- **Every link with a connected alternating diagram is quasi-alternating.** -/
theorem isQuasiAlternating_of_isAlternating {o : P.Orientation} (hP : P.IsDiagramOf o L)
    (halt : P.IsAlternating) (hc : P.IsConnected) : L.IsQuasiAlternating := by
  induction hn : P.numCrossings using Nat.strong_induction_on generalizing P k with
  | _ n ih =>
  subst hn
  have hlt : ∀ (c : P.Crossing) b, (P.resolve c b).numCrossings < P.numCrossings := fun c b => by
    have := PD.numCrossings_resolve_add_one P c b
    omega
  rcases Nat.eq_zero_or_pos P.numCrossings with h0 | hpos
  · obtain rfl : k = 1 := by
      rw [← hP.numComponents_eq, P.numComponents_of_numCrossings_eq_zero h0]
      simpa [P.numPieces_eq_zero_iff.2 h0] using P.isConnected_iff_numPieces_add_loops.1 hc
    obtain ⟨D, hD, hDc⟩ := hP.exists_crossingNumber_eq
    exact .unknot (hD.isotopic_unknot_of_crossingNumber_le_two (by omega))
  have hk : ∀ {m : ℕ} {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {Q : PD}
      {q : Q.Orientation}, Q.IsConnected → Q.IsDiagramOf q K → 0 < m := by
    intro m K Q q hQ hK
    rw [← hK.numComponents_eq, Nat.pos_iff_ne_zero, Ne, Q.numComponents_eq_zero_iff]
    rintro ⟨h1, h2⟩
    have := Q.isConnected_iff_numPieces_add_loops.1 hQ
    rw [Q.numPieces_eq_zero_iff.2 h1, h2] at this
    exact absurd this (by decide)
  by_cases hex : ∃ c : P.Crossing,
      P.dartCircle (fun _ => false) (c, 0) ≠ P.dartCircle (fun _ => false) (c, 2) ∧
      P.dartCircle (fun _ => true) (c, 0) ≠ P.dartCircle (fun _ => true) (c, 2)
  · obtain ⟨c, hA, hB⟩ := hex
    have hc0 := (halt.isConnected_resolve_false hc c hB).1
    have hc1 := (halt.isConnected_resolve_true hc c hA).1
    obtain ⟨o₀⟩ := (P.resolve c false).nonempty_orientation
    obtain ⟨o₁⟩ := (P.resolve c true).nonempty_orientation
    obtain ⟨k₀, L₀, h₀⟩ := PD.exists_isDiagramOf _ o₀
    obtain ⟨k₁, L₁, h₁⟩ := PD.exists_isDiagramOf _ o₁
    obtain ⟨d, hd⟩ := FloerAnalysis.BDC.exists_isDeterminant (hk hc hP) hP
    obtain ⟨d₀, hd₀⟩ := FloerAnalysis.BDC.exists_isDeterminant (hk hc0 h₀) h₀
    obtain ⟨d₁, hd₁⟩ := FloerAnalysis.BDC.exists_isDeterminant (hk hc1 h₁) h₁
    have e := KhovanovB.norm_oneCircleSum_eq_of_isDeterminant (hk hc hP) hP hd
    have e₀ := KhovanovB.norm_oneCircleSum_eq_of_isDeterminant (hk hc0 h₀) h₀ hd₀
    have e₁ := KhovanovB.norm_oneCircleSum_eq_of_isDeterminant (hk hc1 h₁) h₁ hd₁
    have hne : ∀ {Q : PD}, Q.IsAlternating → Q.IsConnected → ∀ m : ℕ,
        ‖Goeritz.oneCircleSum Q‖ = m → m ≠ 0 := by
      rintro Q hQ hQ' _ hm rfl
      rw [Nat.cast_zero, norm_eq_zero] at hm
      exact Goeritz.oneCircleSum_ne_zero_of_isAlternating hQ hQ' hm
    have hadd : d = d₀ + d₁ := by
      have := norm_oneCircleSum_eq_add halt hc hA hB
      rw [e, e₀, e₁] at this
      exact_mod_cast this
    exact .smoothing c hP h₀ h₁ (ih _ (hlt c false) h₀ (halt.resolve c false) hc0 rfl)
      (ih _ (hlt c true) h₁ (halt.resolve c true) hc1 rfl) hd₀ hd₁
      (hne (halt.resolve c false) hc0 _ e₀) (hne (halt.resolve c true) hc1 _ e₁) (hadd ▸ hd)
  · obtain ⟨d, hd⟩ := exists_curl hpos fun c => by
      by_cases hA : P.dartCircle (fun _ => false) (c, 0) = P.dartCircle (fun _ => false) (c, 2)
      · exact exists_sameCycle halt hA
      · exact exists_sameCycle halt (not_not.1 fun hB => hex ⟨c, hA, hB⟩)
    have hE : P.Erases [d.1] (P.resolve d.1 (!P.isOver d)) := ⟨_, _, P.erasesVia_resolve_curl hd⟩
    obtain ⟨o', ho'⟩ := hE.exists_erasesCarrying o
    obtain ⟨k', L', hL'⟩ := PD.exists_isDiagramOf _ o'
    have hPL' := hL'.of_erasesCarrying_curl hd ho'
    obtain rfl : k' = k := hPL'.numComponents_eq.symm.trans hP.numComponents_eq
    obtain ⟨σ, hσ⟩ := hPL'.equivalent hP
    exact ih _ (hlt d.1 _) ((hL'.reindex σ).of_isotopic hσ) (halt.resolve d.1 _)
      (isConnected_resolve_curl halt hc hd) rfl

/-- **Alternating links that are not split are quasi-alternating.** -/
theorem isQuasiAlternating_of_not_isSplitLink (hk : 0 < k) (hL : L.IsAlternating)
    (hs : ¬ L.IsSplitLink) : L.IsQuasiAlternating := by
  obtain ⟨P, o, hP, halt⟩ := hL
  exact isQuasiAlternating_of_isAlternating hP halt (hP.isConnected_of_not_isSplitLink hk hs)

end Checks.AlternatingQuasi
