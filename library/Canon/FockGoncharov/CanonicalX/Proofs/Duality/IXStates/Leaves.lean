import Canon.FockGoncharov.CanonicalX.Proofs.Duality.IXStates.Frames
import Canon.Lemmas.FockGoncharov.RunningSum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The factor of one leaf

For a point of the `X`-space without negative hole sum, the factor of a closed leaf in the
function of the curves and that of a leaf that joins two holes are a monomial times the trace,
respectively the first entry, of the product of the matrices of the two states.

## Main results

* `initial_mainLR`: the ends of the leaves that join two holes are in the main state.
* `trace_transport_pow`, `arc_transport`: the two factors.
-/

namespace ConjectureProofs.FGDuality.IXStates

open FockGoncharov FockGoncharov.TrivalentRibbonGraph FockGoncharov.XTropicalPoint IXFlip

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} (l : XTropicalPoint Γ)

/-- The exponent of the monomial of the main state along a piece. -/
def mainExp (v : (E × Bool) × ℤ) : E → ℤ :=
  Pi.single v.1.1 (if l.IsSwitch v then (if 0 ≤ v.2 then 1 else -1) else 0)

/-- The exponent of a piece is that of the same piece run backwards. -/
theorem mainExp_rev (v : (E × Bool) × ℤ) : mainExp l (l.rev v) = mainExp l v := by
  unfold mainExp
  rw [show (l.rev v).1.1 = v.1.1 from rfl]
  congr 1
  by_cases h : l.IsSwitch v
  · rw [if_pos h, if_pos ((isSwitch_rev l v).2 h)]
    have h' : 0 ≤ (l.rev v).2 ↔ 0 ≤ v.2 := by
      obtain ⟨d, j⟩ := v
      simp only [IsSwitch, XTropicalPoint.rev] at h ⊢
      omega
    simp [h']
  · rw [if_neg h, if_neg fun h' => h ((isSwitch_rev l v).1 h')]

variable [Fintype E] {K : Type*} [Field K] (a : E → K)

/-- The value of a monomial of one variable. -/
theorem prod_zpow_single (e : E) (c : ℤ) :
    ∏ f, a f ^ (Pi.single e c : E → ℤ) f = a e ^ c := by
  rw [Finset.prod_eq_single e (fun f _ hf => by rw [Pi.single_eq_of_ne hf, zpow_zero])
    (fun h => absurd (Finset.mem_univ e) h), Pi.single_eq_same]

omit [DecidableEq E] in
/-- The value of the monomial of a sum of exponents. -/
theorem prod_zpow_sum (ha : ∀ e, a e ≠ 0) {ι : Type*} (s : Finset ι) (m : ι → E → ℤ) :
    ∏ e, a e ^ (∑ i ∈ s, m i) e = ∏ i ∈ s, ∏ e, a e ^ m i e := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ← ih, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun e _ => by rw [Pi.add_apply, zpow_add₀ (ha e)]

/-- The monomial of the main state along a piece has its exponent. -/
theorem mainCoef_eq (v : (E × Bool) × ℤ) :
    mainCoef l a v = ∏ e, a e ^ mainExp l v e := by
  unfold mainCoef mainExp
  rw [prod_zpow_single]
  split_ifs <;> simp

omit [Fintype E] in
/-- The weight of the second state is not zero. -/
theorem devTerm_ne_zero (ha : ∀ e, a e ≠ 0) (v : (E × Bool) × ℤ) : devTerm l a v ≠ 0 := by
  unfold devTerm
  split_ifs <;> simp [ha]

omit [Fintype E] in
/-- The frames are invertible. -/
theorem isUnit_frame (ha : ∀ e, a e ≠ 0) (v : (E × Bool) × ℤ) : IsUnit (frame l a v) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  unfold frame
  split_ifs <;> simp [Matrix.det_fin_two, devTerm_ne_zero l a ha]

omit [Fintype E] in
/-- The step matrices of a closed leaf: the powers of the monodromy have the traces of those of
the product of the state matrices, times powers of the monomial. -/
theorem trace_transport_pow (ha : ∀ e, a e ≠ 0) {s : (E × Bool) × ℤ} {n : ℕ}
    (h : l.next^[n] s = s) (k : ℕ) :
    Matrix.trace (l.transport a s n ^ k) =
      (∏ i ∈ Finset.range n, mainCoef l a (l.next^[i] s)) ^ k *
        Matrix.trace (stateTransport l (shearTerm Γ a) s n ^ k) := by
  obtain ⟨u, hu⟩ := isUnit_frame l a ha s
  have h1 := transport_mul_frame l a ha s n
  rw [h, ← hu] at h1
  have h2 : l.transport a s n = (∏ i ∈ Finset.range n, mainCoef l a (l.next^[i] s)) •
      ((u : Matrix (Fin 2) (Fin 2) K) * stateTransport l (shearTerm Γ a) s n *
        (u⁻¹ : (Matrix (Fin 2) (Fin 2) K)ˣ)) := by
    rw [← Matrix.smul_mul, ← h1, mul_assoc, Units.mul_inv, mul_one]
  rw [h2, smul_pow, Matrix.trace_smul, Units.conj_pow, Matrix.trace_units_conj, smul_eq_mul]

/-- **The ends of the leaves that join two holes are in the main state** when no hole sum is
negative: a first diagonal piece is entered by a left turn and leaves by a right turn. -/
theorem initial_mainLR (hl : ∀ p, 0 ≤ l.holeSum p) {s : (E × Bool) × ℤ} (hs : s ∈ l.initial) :
    0 ≤ s.2 ∧ s.2 < l.coord s.1.1 := by
  classical
  obtain ⟨hsw, hnone⟩ := (mem_initial_iff l s).1 hs
  by_contra hcon
  obtain ⟨d, j, hd⟩ : ∃ d j, l.rev s = (d, j) := ⟨_, _, rfl⟩
  have hrl : l.coord d.1 ≤ j ∧ j < 0 := by
    have h1 : l.IsSwitch (d, j) := hd ▸ (isSwitch_rev l s).2 hsw
    obtain ⟨e, i⟩ := s
    simp only [XTropicalPoint.rev, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    simp only [IsSwitch] at hsw h1 hcon ⊢
    have ho : (otherEnd e).1 = e.1 := rfl
    rw [ho] at h1 ⊢
    omega
  have hwalk : ∀ t, l.next^[t] (d, j) =
      (Γ.left^[t] d, j + runningSum Γ.left (fun b => l.coord b.1) d t) ∧
        j + runningSum Γ.left (fun b => l.coord b.1) d t < 0 := by
    intro t
    induction t with
    | zero => simp [runningSum_zero, hrl.2]
    | succ t ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 := hnone t
      rw [hd, Function.iterate_succ_apply', h1] at h3
      rw [Function.iterate_succ_apply', h1, runningSum_succ, Function.iterate_succ_apply']
      simp only [XTropicalPoint.next, if_pos h2, IsSwitch] at h3 ⊢
      refine ⟨by rw [add_assoc], ?_⟩
      omega
  let F : Finset (E × Bool) := Finset.univ.filter fun b => Γ.hole b = Γ.hole d
  let W : Finset ((E × Bool) × ℤ) := (F.biUnion fun b =>
    (Finset.Ico (l.coord b.1) 0).image (Prod.mk b)).filter fun x =>
      ∀ t, x.2 + runningSum Γ.left (fun b => l.coord b.1) x.1 t < 0
  have hcard := card_escape Γ.left (fun b => l.coord b.1) F
    (fun b => by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [show Γ.hole (Γ.left b) = Γ.hole b from
        Quotient.sound ⟨-1, by simp⟩])
    (fun b hb b' hb' => by
      simp only [F, Finset.mem_filter] at hb hb'
      exact Quotient.exact (hb.2.trans hb'.2.symm)) W (fun x => by
      obtain ⟨b, i⟩ := x
      simp only [W, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ico,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨b', hb', i', ⟨h1, h2⟩, rfl, rfl⟩, h3⟩
        exact ⟨hb', h1, h2, h3⟩
      · rintro ⟨hb, h1, h2, h3⟩
        exact ⟨⟨b, hb, i, ⟨h1, h2⟩, rfl, rfl⟩, h3⟩)
  have hsum : ∑ b ∈ F, l.coord b.1 = l.holeSum (Γ.hole d) := Finset.sum_filter _ _
  rw [hsum, max_eq_left (by linarith [hl (Γ.hole d)])] at hcard
  have hW : W = ∅ := Finset.card_eq_zero.1 (by exact_mod_cast hcard)
  have hmem : (d, j) ∈ W := by
    simp only [W, F, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ico,
      Prod.mk.injEq]
    exact ⟨⟨d, ⟨Finset.mem_univ _, rfl⟩, j, hrl, rfl, rfl⟩, fun t => (hwalk t).2⟩
  rw [hW] at hmem
  exact Finset.notMem_empty _ hmem

/-- **The factor of a leaf that joins two holes**, when no hole sum is negative. -/
theorem arc_transport (ha : ∀ e, a e ≠ 0) (hl : ∀ p, 0 ≤ l.holeSum p) {s : (E × Bool) × ℤ}
    (hs : s ∈ l.initial) :
    (l.transport a s (l.lastTime s) * aCross a (l.lastSwitch s).1.1) 0 1 =
      (∏ i ∈ Finset.range (l.lastTime s + 1), mainCoef l a (l.next^[i] s)) *
        stateTransport l (shearTerm Γ a) s (l.lastTime s) 0 0 := by
  obtain ⟨h0, h1⟩ := initial_mainLR l hl hs
  obtain ⟨h2, h3⟩ := initial_mainLR l hl (rev_lastSwitch_mem_initial l hs).1
  have h4 : 0 ≤ (l.lastSwitch s).2 ∧ (l.lastSwitch s).2 < l.coord (l.lastSwitch s).1.1 := by
    simp only [XTropicalPoint.rev] at h2 h3
    have ho : (otherEnd (l.lastSwitch s).1).1 = (l.lastSwitch s).1.1 := rfl
    rw [ho] at h3
    omega
  have hlast : l.next^[l.lastTime s] s = l.lastSwitch s := rfl
  have hc : mainCoef l a (l.lastSwitch s) = a (l.lastSwitch s).1.1 := by
    simp [mainCoef, IsSwitch, h4]
  have h5 := congrFun (congrFun (transport_mul_frame l a ha s (l.lastTime s)) 0) 0
  rw [hlast, frame, frame, if_pos h1, if_pos h4.2] at h5
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.vecMul, dotProduct] at h5
  rw [Finset.prod_range_succ, hlast, hc]
  simp [Matrix.mul_apply, Fin.sum_univ_two, aCross, h5]
  ring

end ConjectureProofs.FGDuality.IXStates
