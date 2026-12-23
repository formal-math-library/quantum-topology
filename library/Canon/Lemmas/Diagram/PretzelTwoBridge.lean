/-
Pretzel diagrams with a band of one crossing are two-bridge diagrams.
-/
import Canon.Lemmas.Diagram.PretzelEdges
import Canon.Lemmas.Diagram.RationalReflect
import Canon.Lemmas.Diagram.TangleSumTwist

/-!
# Pretzel diagrams with a band of one crossing

A vertical band added to the right of a tangle closes up, by the numerator closure, like the same
band stacked on the tangle closed up by the denominator closure: the band is turned by half a
turn in the plane.  Hence the pretzel diagram `P(y, e, x)` with `e = ±1` is the denominator
closure of the rational tangle `[0, x, e, y]`, and, seen from the other side of the plane, the
numerator closure of the rational tangle `[-x, -e, -y]`.

## Main results

* `Diagram.exists_stack_equiv`: the arcs of a band stacked on a tangle.
* `Diagram.numerator_tangleSum_band_iso`: a band beside a tangle and on top of it.
* `Diagram.pretzel_iso_turnOver_numerator_rationalTangle`: the pretzel diagram as a rational
  closure.
-/

namespace Diagram

open Sum (inl inr)

section Stack

variable {T : TangleB.PD 2 2} {xS xS' xN xN' : Fin T.numCrossings × ZMod 4}
  (hT₀ : T.edge (inr endSW) = inl xS) (hT₁ : T.edge (inr endSE) = inl xS')
  (hT₂ : T.edge (inr endNW) = inl xN) (hT₃ : T.edge (inr endNE) = inl xN')
include hT₀ hT₁ hT₂ hT₃

/-- The arcs of a tangle with a crossing added on top, all whose ends go to crossings. -/
theorem edges_vTwist (pos : Bool) :
    (∀ x y, T.edge (inl x) = inl y →
      (vTwist pos T).edge (inl ((x.1.castSucc, x.2) : Fin (T.numCrossings + 1) × ZMod 4)) =
        inl ((y.1.castSucc, y.2) : Fin (T.numCrossings + 1) × ZMod 4)) ∧
    (vTwist pos T).edge (inr endSW) =
      inl ((xS.1.castSucc, xS.2) : Fin (T.numCrossings + 1) × ZMod 4) ∧
    (vTwist pos T).edge (inr endSE) =
      inl ((xS'.1.castSucc, xS'.2) : Fin (T.numCrossings + 1) × ZMod 4) ∧
    (vTwist pos T).edge (inl ((Fin.last _, 1) : Fin (T.numCrossings + 1) × ZMod 4)) =
      inl ((xN.1.castSucc, xN.2) : Fin (T.numCrossings + 1) × ZMod 4) ∧
    (vTwist pos T).edge (inl ((Fin.last _, 2) : Fin (T.numCrossings + 1) × ZMod 4)) =
      inl ((xN'.1.castSucc, xN'.2) : Fin (T.numCrossings + 1) × ZMod 4) ∧
    (vTwist pos T).edge (inr endNW) =
      inl ((Fin.last _, 0) : Fin (T.numCrossings + 1) × ZMod 4) ∧
    (vTwist pos T).edge (inr endNE) =
      inl ((Fin.last _, 3) : Fin (T.numCrossings + 1) × ZMod 4) := by
  obtain ⟨K, hK, hKslot, hKend, hKb₁, hKb₂, hD₁, hD₂⟩ :=
    exists_thread_detach_detach_extendEdge (B := Fin 2 ⊕ Fin 2) T.edge_edge T.edge_ne
      (κ := fun i => 1 - i) (by decide) (by decide) (b₁ := endNW) (b₂ := endNE) (i₁ := 0)
      (i₂ := 3) (by decide) (by decide) (by decide)
  have hend : ∀ b x k, T.edge (inr b) = inl x → K (inr b) = k →
      (vTwist pos T).edge k =
        inl ((x.1.castSucc, x.2) : Fin (T.numCrossings + 1) × ZMod 4) := fun b x k hb hk => by
    have := hK (inr b)
    rw [hb, hKslot, hk] at this
    exact this
  refine ⟨fun x y hxy => ?_, hend _ _ _ hT₀ (hKend endSW (by decide) (by decide)),
    hend _ _ _ hT₁ (hKend endSE (by decide) (by decide)), hend _ _ _ hT₂ hKb₁,
    hend _ _ _ hT₃ hKb₂, ?_, ?_⟩
  · have := hK (inl x)
    rw [hxy, hKslot, hKslot] at this
    exact this
  · exact ((vTwist pos T).edge_edge _).symm.trans (congrArg _ hD₁) |>.symm
  · exact ((vTwist pos T).edge_edge _).symm.trans (congrArg _ hD₂) |>.symm

/-- The arcs of a band of `n + 1` crossings stacked on a tangle, numbered upwards. -/
theorem exists_stack_equiv (pos : Bool) (n : ℕ) :
    ∃ e : Fin T.numCrossings ⊕ Fin (n + 1) ≃ Fin ((vTwist pos)^[n + 1] T).numCrossings,
      let U := (vTwist pos)^[n + 1] T
      (∀ c, U.oddOver (e (inl c)) = T.oddOver c) ∧ (∀ j, U.oddOver (e (inr j)) = pos) ∧
      U.loops = T.loops ∧
      (∀ x y, T.edge (inl x) = inl y →
        U.edge (inl (e (inl x.1), x.2)) = inl (e (inl y.1), y.2)) ∧
      (∀ j : Fin n, U.edge (inl (e (inr j.castSucc), 0)) = inl (e (inr j.succ), 1) ∧
        U.edge (inl (e (inr j.castSucc), 3)) = inl (e (inr j.succ), 2)) ∧
      U.edge (inr endSW) = inl (e (inl xS.1), xS.2) ∧
      U.edge (inr endSE) = inl (e (inl xS'.1), xS'.2) ∧
      U.edge (inl (e (inr 0), 1)) = inl (e (inl xN.1), xN.2) ∧
      U.edge (inl (e (inr 0), 2)) = inl (e (inl xN'.1), xN'.2) ∧
      U.edge (inr endNW) = inl (e (inr (Fin.last n)), 0) ∧
      U.edge (inr endNE) = inl (e (inr (Fin.last n)), 3) := by
  induction n with
  | zero =>
    obtain ⟨hc, h₀, h₁, h₂, h₃, h₄, h₅⟩ := edges_vTwist hT₀ hT₁ hT₂ hT₃ pos
    refine ⟨finSumFinEquiv, fun c => ?_, fun j => ?_, rfl, hc, fun j => j.elim0, h₀, h₁, h₂, h₃,
      h₄, h₅⟩
    · show (if h : (c.castSucc : ℕ) < T.numCrossings then _ else _) = _
      rw [dif_pos (show (c.castSucc : ℕ) < T.numCrossings from c.isLt)]
      rfl
    · show (if h : (Fin.natAdd T.numCrossings j : ℕ) < T.numCrossings then _ else pos) = _
      rw [dif_neg (by simp)]
  | succ n ih =>
    rw [Function.iterate_succ_apply' (vTwist pos) (n + 1)]
    revert ih
    generalize (vTwist pos)^[n + 1] T = U
    rintro ⟨e, hov, hovj, hl, hc, hin, hSW, hSE, hb₁, hb₂, hNW, hNE⟩
    obtain ⟨hc', h₀, h₁, h₂, h₃, h₄, h₅⟩ := edges_vTwist hSW hSE hNW hNE pos
    let f : Fin T.numCrossings ⊕ Fin (n + 2) ≃ Fin (vTwist pos U).numCrossings :=
      (Equiv.sumCongr (Equiv.refl _)
        (finSumFinEquiv : Fin (n + 1) ⊕ Fin 1 ≃ Fin (n + 2)).symm).trans
        ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr e (Equiv.refl _)).trans finSumFinEquiv))
    have hu : ∀ c, f (inl c) = (e (inl c)).castSucc := fun c => rfl
    have hj : ∀ j : Fin (n + 1), f (inr j.castSucc) = (e (inr j)).castSucc := fun j => by
      have h : (finSumFinEquiv.symm j.castSucc : Fin (n + 1) ⊕ Fin 1) = inl j :=
        finSumFinEquiv_symm_apply_castAdd j
      simp only [f, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, h]
      rfl
    have ht : f (inr (Fin.last (n + 1))) = Fin.last U.numCrossings := by
      have h : (finSumFinEquiv.symm (Fin.last (n + 1)) : Fin (n + 1) ⊕ Fin 1) = inr 0 :=
        finSumFinEquiv_symm_apply_natAdd 0
      simp only [f, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, h]
      rfl
    refine ⟨f, fun c => ?_, fun j => ?_, hl, fun x y hxy => ?_, fun j => ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩
    · rw [hu]
      show (if h : ((e (inl c)).castSucc : ℕ) < U.numCrossings then _ else _) = _
      rw [dif_pos (show ((e (inl c)).castSucc : ℕ) < U.numCrossings from (e (inl c)).isLt)]
      exact hov c
    · induction j using Fin.lastCases with
      | last =>
        rw [ht]
        show (if h : (Fin.last U.numCrossings : ℕ) < U.numCrossings then _ else pos) = _
        rw [dif_neg (by simp)]
      | cast j =>
        rw [hj]
        show (if h : ((e (inr j)).castSucc : ℕ) < U.numCrossings then _ else _) = _
        rw [dif_pos (show ((e (inr j)).castSucc : ℕ) < U.numCrossings from (e (inr j)).isLt)]
        exact hovj j
    · rw [hu, hu]
      exact hc' (e (inl x.1), x.2) (e (inl y.1), y.2) (hc x y hxy)
    · induction j using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, hj, ht]
        exact ⟨((vTwist pos U).edge_edge _).symm.trans (congrArg _ h₂) |>.symm,
          ((vTwist pos U).edge_edge _).symm.trans (congrArg _ h₃) |>.symm⟩
      | cast j =>
        rw [← Fin.castSucc_succ, hj, hj]
        exact ⟨hc' (e (inr j.castSucc), 0) (e (inr j.succ), 1) (hin j).1,
          hc' (e (inr j.castSucc), 3) (e (inr j.succ), 2) (hin j).2⟩
    · rw [hu]
      exact h₀
    · rw [hu]
      exact h₁
    · rw [← Fin.castSucc_zero, hj, hu]
      exact hc' (e (inr 0), 1) (e (inl xN.1), xN.2) hb₁
    · rw [← Fin.castSucc_zero, hj, hu]
      exact hc' (e (inr 0), 2) (e (inl xN'.1), xN'.2) hb₂
    · rw [ht]
      exact h₄
    · rw [ht]
      exact h₅

/-- The arcs of the denominator closure of a diagram all whose ends go to crossings. -/
theorem edges_denominator :
    (denominator T).edge xN = xS ∧ (denominator T).edge xN' = xS' ∧
    (∀ x y, T.edge (inl x) = inl y → (denominator T).edge x = y) ∧
    (denominator T).loops = T.loops := by
  have e₁ := T.edge_edge (inr endNW)
  have e₂ := T.edge_edge (inr endNE)
  have e₃ := T.edge_edge (inr endSW)
  have e₄ := T.edge_edge (inr endSE)
  rw [hT₂] at e₁
  rw [hT₃] at e₂
  rw [hT₀] at e₃
  rw [hT₁] at e₄
  have hd := detach_detach_inl T (e₁ := endNW) (e₁' := endSW) (e₂ := endNE) (e₂' := endSE)
    (by decide)
  refine ⟨?_, ?_, fun x y hxy => ?_, ?_⟩
  any_goals
    refine Sum.inl_injective ((hd _).symm.trans ?_)
    rw [detach_eq_ite (detach_detach T.edge_edge _ _) (detach_ne T.edge_ne _ _) (by simp)]
    simp [detach_eq_ite T.edge_edge T.edge_ne (show (inr endNW : _ ⊕ Fin 2 ⊕ Fin 2) ≠ inr endSW by
      simp), *]
  · rw [if_neg (fun hh => by rw [hh, e₂] at e₁; simp at e₁),
      if_neg (fun hh => by rw [hh, e₄] at e₁; simp at e₁)]
    rfl
  · rfl
  · rw [if_neg (fun hh => by rw [hh, e₂] at hxy; simp at hxy),
      if_neg (fun hh => by rw [hh, e₄] at hxy; simp at hxy),
      if_neg (fun hh => by rw [hh, e₁] at hxy; simp at hxy),
      if_neg (fun hh => by rw [hh, e₃] at hxy; simp at hxy)]
    rfl
  · simp [denominator, closeUp, hT₂, detach_eq_ite T.edge_edge T.edge_ne
      (show (inr endNW : _ ⊕ Fin 2 ⊕ Fin 2) ≠ inr endSW by simp), hT₀, hT₃]

/-- **A band beside a tangle and on top of it.**  The numerator closure of a tangle with a
vertical band on its right is the denominator closure of the tangle with that band on top. -/
theorem numerator_tangleSum_band_iso (pos : Bool) (n : ℕ) :
    (numerator (tangleSum T ((vTwist pos)^[n + 1] inftyTangle))).Iso
      (denominator ((vTwist pos)^[n + 1] T)) := by
  have hstack := exists_stack_equiv hT₀ hT₁ hT₂ hT₃ pos n
  have hband := exists_band_equiv pos n
  revert hstack hband
  generalize (vTwist pos)^[n + 1] T = U
  generalize (vTwist pos)^[n + 1] inftyTangle = B
  rintro ⟨eU, hovU, hovU', hlU, hcU, hinU, hU₀, hU₁, hU₂, hU₃, hU₄, hU₅⟩
    ⟨eB, hovB, hlB, hinB, hB₀, hB₁, hB₂, hB₃⟩
  obtain ⟨s₀, s₁, s₂, s₃, sN, sS, sT, sB, sl⟩ :=
    edges_tangleSum hT₀ hT₁ hT₂ hT₃ hB₀ hB₁ hB₂ hB₃
  obtain ⟨cN, cS, cI, cl⟩ := edges_numerator s₀ s₁ s₂ s₃
  obtain ⟨dW, dE, dI, dl⟩ := edges_denominator hU₀ hU₁ hU₄ hU₅
  set P := numerator (tangleSum T B) with hP
  set Q := denominator U with hQ
  let e : Fin (T.numCrossings + B.numCrossings) ≃ Fin U.numCrossings :=
    (finSumFinEquiv.symm.trans
      (Equiv.sumCongr (Equiv.refl _) (eB.symm.trans Fin.revPerm))).trans eU
  let r : Fin (T.numCrossings + B.numCrossings) → ZMod 4 :=
    Sum.elim (fun _ => 0) (fun _ => 2) ∘ finSumFinEquiv.symm
  have eT : ∀ c, e (Fin.castAdd _ c) = eU (inl c) := fun c => by
    simp [e, finSumFinEquiv_symm_apply_castAdd]
  have eb : ∀ j, e (Fin.natAdd _ (eB j)) = eU (inr j.rev) := fun j => by
    simp [e, finSumFinEquiv_symm_apply_natAdd]
  have rT : ∀ c, r (Fin.castAdd _ c) = 0 := fun c => by
    simp [r, finSumFinEquiv_symm_apply_castAdd]
  have rb : ∀ c, r (Fin.natAdd _ c) = 2 := fun c => by
    simp [r, finSumFinEquiv_symm_apply_natAdd]
  let φ : P.Dart → Q.Dart := fun d => (e d.1, d.2 + r d.1)
  -- an arc and its image settle both of its darts
  have good : ∀ d d', P.edge d = d' → Q.edge (φ d) = φ d' →
      Q.edge (φ d) = φ (P.edge d) ∧ Q.edge (φ d') = φ (P.edge d') := fun d d' h h' =>
    ⟨h ▸ h', by rw [← h, P.edge_edge, h, ← h', Q.edge_edge]⟩
  have gT : ∀ x y, T.edge (inl x) = inl y →
      Q.edge (φ (Fin.castAdd _ x.1, x.2)) = φ (P.edge (Fin.castAdd _ x.1, x.2)) := fun x y h => by
    refine (good (Fin.castAdd _ x.1, x.2) (Fin.castAdd _ y.1, y.2) (cI _ _ (sT x y h)) ?_).1
    simp only [φ, eT, rT, add_zero]
    exact dI _ _ (hcU x y h)
  have gin : ∀ j : Fin n,
      (Q.edge (φ (Fin.natAdd _ (eB j.castSucc), 0)) =
          φ (P.edge (Fin.natAdd _ (eB j.castSucc), 0)) ∧
        Q.edge (φ (Fin.natAdd _ (eB j.succ), 1)) = φ (P.edge (Fin.natAdd _ (eB j.succ), 1))) ∧
      (Q.edge (φ (Fin.natAdd _ (eB j.castSucc), 3)) =
          φ (P.edge (Fin.natAdd _ (eB j.castSucc), 3)) ∧
        Q.edge (φ (Fin.natAdd _ (eB j.succ), 2)) = φ (P.edge (Fin.natAdd _ (eB j.succ), 2))) := by
    intro j
    obtain ⟨h₁, h₂⟩ := hinU j.rev
    refine ⟨good (Fin.natAdd _ (eB j.castSucc), 0) (Fin.natAdd _ (eB j.succ), 1)
        (cI _ _ (sB (eB j.castSucc, 0) (eB j.succ, 1) (hinB j).1)) ?_,
      good (Fin.natAdd _ (eB j.castSucc), 3) (Fin.natAdd _ (eB j.succ), 2)
        (cI _ _ (sB (eB j.castSucc, 3) (eB j.succ, 2) (hinB j).2)) ?_⟩
    · simp only [φ, eb, rb, Fin.rev_castSucc, Fin.rev_succ]
      exact (congrArg Q.edge (dI _ _ h₂ :)).symm.trans (Q.edge_edge _)
    · simp only [φ, eb, rb, Fin.rev_castSucc, Fin.rev_succ]
      exact (congrArg Q.edge (dI _ _ h₁ :)).symm.trans (Q.edge_edge _)
  have g₁ := good (Fin.castAdd _ xN'.1, xN'.2) (Fin.natAdd _ (eB (Fin.last n)), 0)
    (cI _ _ sN) (by
      simp only [φ, eT, eb, rT, rb, add_zero, zero_add, Fin.rev_last]
      exact (congrArg Q.edge (dI _ _ hU₃ :)).symm.trans (Q.edge_edge _))
  have g₂ := good (Fin.castAdd _ xS'.1, xS'.2) (Fin.natAdd _ (eB 0), 1) (cI _ _ sS) (by
    simp only [φ, eT, eb, rT, rb, add_zero, Fin.rev_zero]
    exact (congrArg Q.edge dE).symm.trans (Q.edge_edge _))
  have g₃ := good (Fin.castAdd _ xN.1, xN.2) (Fin.natAdd _ (eB (Fin.last n)), 3) cN (by
    simp only [φ, eT, eb, rT, rb, add_zero, Fin.rev_last]
    exact (congrArg Q.edge (dI _ _ hU₂ :)).symm.trans (Q.edge_edge _))
  have g₄ := good (Fin.castAdd _ xS.1, xS.2) (Fin.natAdd _ (eB 0), 2) cS (by
    simp only [φ, eT, eb, rT, rb, add_zero, Fin.rev_zero]
    exact (congrArg Q.edge dW).symm.trans (Q.edge_edge _))
  refine (PD.iso_iff P Q).2 ⟨e, r, ?_, fun c i => ?_, fun c i => ?_⟩
  · rw [cl, dl, sl, hlB, hlU, add_zero]
  · revert c
    show ∀ c, Q.edge (φ (c, i)) = φ (P.edge (c, i))
    refine Fin.addCases (fun c => ?_) fun c => ?_
    · rcases h : T.edge (inl (c, i)) with y | b
      · exact gT (c, i) y h
      · have hb : T.edge (inr b) = inl (c, i) := h ▸ T.edge_edge (inl (c, i))
        rcases b with b | b <;> fin_cases b
        · obtain rfl := Sum.inl_injective (hT₀.symm.trans hb)
          exact g₄.1
        · obtain rfl := Sum.inl_injective (hT₁.symm.trans hb)
          exact g₂.1
        · obtain rfl := Sum.inl_injective (hT₂.symm.trans hb)
          exact g₃.1
        · obtain rfl := Sum.inl_injective (hT₃.symm.trans hb)
          exact g₁.1
    · obtain ⟨j, rfl⟩ := eB.surjective c
      fin_cases i
      · induction j using Fin.lastCases with
        | last => exact g₁.2
        | cast j => exact (gin j).1.1
      · induction j using Fin.cases with
        | zero => exact g₂.2
        | succ j => exact (gin j).1.2
      · induction j using Fin.cases with
        | zero => exact g₄.2
        | succ j => exact (gin j).2.2
      · induction j using Fin.lastCases with
        | last => exact g₃.2
        | cast j => exact (gin j).2.1
  · revert c
    have par : ∀ (i : ZMod 4), decide (i + 2 = 1 ∨ i + 2 = 3) = decide (i = 1 ∨ i = 3) := by
      decide
    refine Fin.addCases (fun c => ?_) fun c => ?_
    · show PD.overOfOdd U.oddOver (e (Fin.castAdd _ c), i + r (Fin.castAdd _ c)) =
        PD.overOfOdd (tangleSum T B).oddOver (Fin.castAdd _ c, i)
      rw [eT, rT, add_zero]
      simp [PD.overOfOdd, hovU, tangleSum]
    · obtain ⟨j, rfl⟩ := eB.surjective c
      show PD.overOfOdd U.oddOver (e (Fin.natAdd _ (eB j)), i + r (Fin.natAdd _ (eB j))) =
        PD.overOfOdd (tangleSum T B).oddOver (Fin.natAdd _ (eB j), i)
      rw [eb, rb]
      simp only [PD.overOfOdd, hovU', par]
      simp [tangleSum, hovB]

end Stack

/-- A vertical band of one crossing is a horizontal band of one crossing. -/
theorem vTwist_inftyTangle (pos : Bool) : vTwist pos inftyTangle = hTwist pos zeroTangle := by
  unfold vTwist hTwist addCrossing inftyTangle zeroTangle
  congr 1
  funext x
  revert x
  decide

/-- **The pretzel diagram with a band of one crossing is a two-bridge diagram.**  For `e = ±1`
and non-zero `x`, `y` the pretzel diagram `P(y, e, x)` is the numerator closure of the rational
tangle `[-x, -e, -y]`, turned over. -/
theorem pretzel_iso_turnOver_numerator_rationalTangle {x e y : ℤ} (hx : x ≠ 0)
    (he : e.natAbs = 1) (hy : y ≠ 0) :
    (pretzel [y, e, x]).Iso (numerator (rationalTangle [-x, -e, -y])).turnOver := by
  obtain ⟨m, hm⟩ : ∃ m, x.natAbs = m + 1 := ⟨x.natAbs - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, y.natAbs = k + 1 := ⟨y.natAbs - 1, by omega⟩
  have hxr : rationalTangle [0, x] = (vTwist (decide (0 < x)))^[m + 1] inftyTangle := by
    show (vTwist (decide (0 < x)))^[x.natAbs] inftyTangle = _
    rw [hm]
  have hyr : rationalTangle [0, y] = (vTwist (decide (0 < y)))^[k + 1] inftyTangle := by
    show (vTwist (decide (0 < y)))^[y.natAbs] inftyTangle = _
    rw [hk]
  have her : rationalTangle [0, e] = (vTwist (decide (0 < e)))^[1] inftyTangle := by
    show (vTwist (decide (0 < e)))^[e.natAbs] inftyTangle = _
    rw [he]
  set pe := decide (0 < e)
  have hsum : tangleSum (rationalTangle [0, y]) (rationalTangle [0, e]) =
      hTwist pe (rationalTangle [0, y]) := by
    rw [her, Function.iterate_one, vTwist_inftyTangle, ← hTwist_tangleSum, tangleSum_rightUnit]
  have hP : pretzel [y, e, x] = numerator (tangleSum
      (tangleSum (rationalTangle [0, y]) (rationalTangle [0, e])) (rationalTangle [0, x])) := by
    show numerator (tangleSum _ (tangleSum _ (tangleSum _ zeroTangle))) = _
    rw [tangleSum_rightUnit, ← tangleSum_assoc]
  have hU : rationalTangle [0, x, e, y] =
      (vTwist (decide (0 < x)))^[m + 1] (hTwist pe (rationalTangle [0, y])) := by
    show (vTwist (decide (0 < x)))^[x.natAbs] ((hTwist pe)^[e.natAbs]
      ((vTwist (decide (0 < y)))^[y.natAbs] inftyTangle)) = _
    rw [hm, he, Function.iterate_one]
    rfl
  have hB₀ := exists_band_equiv (decide (0 < y)) k
  have hE₀ := exists_band_equiv pe 0
  rw [← hyr] at hB₀
  rw [← her] at hE₀
  obtain ⟨eB, -, -, -, hB₀, hB₁, hB₂, hB₃⟩ := hB₀
  obtain ⟨eE, -, -, -, hE₀, hE₁, hE₂, hE₃⟩ := hE₀
  obtain ⟨t₀, t₁, t₂, t₃, -⟩ := edges_tangleSum hB₀ hB₁ hB₂ hB₃ hE₀ hE₁ hE₂ hE₃
  have key := numerator_tangleSum_band_iso t₀ t₁ t₂ t₃ (decide (0 < x)) m
  rw [← hxr, ← hP, hsum, ← hU] at key
  refine key.trans (PD.Iso.symm ?_)
  simpa using numerator_rationalTangle_turnOver_iso [-x, -e, -y]

end Diagram
