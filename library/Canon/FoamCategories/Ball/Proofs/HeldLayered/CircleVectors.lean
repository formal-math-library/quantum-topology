/-
Rows and columns of the lowest degree on webs of circles.
-/
import Canon.Lemmas.FloerLinks.Locality.CircleWeb
import Canon.Lemmas.LinkPoly.FoamEvaluation.CircleEntries
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebReweight

/-!
# Cups and caps on webs of circles

A web of circles is swept with a positive tilt, so it has an integral splitting, and a matrix that
pairs in a degree carries rows and columns of it to rows and columns.  The segments of one circle
form a cycle, and the flow of the web less that cycle is a web of one circle fewer.  Between the
colourings of the two webs the membrane over the circle joins each colouring with the circle to
exactly one without it, with an entry that is not zero.  So by induction on the circles there are
rows and columns of degree `k (1 - N)` on `k` circles that vanish at no colouring.

## Main results

* `FloerLinks.LocalMaps.hasIntegralSplitting_of_isCircleWeb`: **webs of circles split.**
* `FloerLinks.LocalMaps.exists_circleVectors`: **the row of the cups and the column of the
  caps.**
-/

noncomputable section

open GlFoam GlFoam.PlaneWeb
open FloerLinks.Locality

namespace FloerLinks.LocalMaps

set_option maxSynthPendingDepth 3

variable {N k : ℕ} {Γ Γ' : PlaneWeb} {d : ℤ}

/-- A multiple of a row by a polynomial of one degree. -/
theorem smul_mem_rowPart {q : SymPoly N ℤ} {e : ℤ} (hq : IsSymDegree q e)
    {x : {γ // γ ∈ Γ.colourings N} → RatFunInt N} (hx : x ∈ rowPart N Γ d) :
    (algebraMap (SymPoly N ℤ) (RatFunInt N)) q • x ∈ rowPart N Γ (d + e) := by
  rcases hq.eq_zero_or_isHomogeneous with rfl | ⟨m, rfl, hqm⟩
  · rw [map_zero, zero_smul]
    exact zero_mem _
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨p, n, F, hp, hF, rfl, rfl⟩ := hx
    refine Submodule.subset_span ⟨q * p, m + n, F, hqm.mul hp, hF, by push_cast; ring,
      funext fun γ => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

variable {M : Matrix {γ // γ ∈ Γ.colourings N} {γ // γ ∈ Γ'.colourings N} (RatFunInt N)}

/-- A matrix that pairs in a degree carries rows to rows of a web with a splitting. -/
theorem vecMul_mem_rowPart_of_pairs (hS : HasIntegralSplitting N Γ') (hM : PairsInDegree M d)
    {a : ℤ} {x : {γ // γ ∈ Γ.colourings N} → RatFunInt N} (hx : x ∈ rowPart N Γ a) :
    Matrix.vecMul x M ∈ rowPart N Γ' (a + d) := by
  obtain ⟨n, e, C, X, hC, hX, hCX⟩ := hS
  have hv : Matrix.vecMul x M = ∑ i, (Matrix.vecMul x M ⬝ᵥ fun γ => C γ i) • X i := by
    conv_lhs => rw [← Matrix.vecMul_one (Matrix.vecMul x M), ← hCX, ← Matrix.vecMul_vecMul]
    rw [Matrix.vecMul_eq_sum]
    rfl
  rw [hv]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨r, hr, hre⟩ := hM a (-e i) x hx _ (hC i)
  rw [← hre]
  convert smul_mem_rowPart hr (hX i) using 1
  ring_nf

/-- A matrix that pairs in a degree carries columns to columns of a web with a splitting. -/
theorem mulVec_mem_columnPart_of_pairs (hS : HasIntegralSplitting N Γ) (hM : PairsInDegree M d)
    {b : ℤ} {y : {γ // γ ∈ Γ'.colourings N} → RatFunInt N} (hy : y ∈ columnPart N Γ' b) :
    Matrix.mulVec M y ∈ columnPart N Γ (d + b) := by
  obtain ⟨n, e, C, X, hC, hX, hCX⟩ := hS
  have hv : Matrix.mulVec M y = ∑ i, (X i ⬝ᵥ Matrix.mulVec M y) • fun γ => C γ i := by
    conv_lhs => rw [← Matrix.one_mulVec (Matrix.mulVec M y), ← hCX, ← Matrix.mulVec_mulVec]
    funext γ
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [hv]
  refine Submodule.sum_mem _ fun i _ => ?_
  obtain ⟨r, hr, hre⟩ := hM (e i) b (X i) (hX i) y hy
  rw [Matrix.dotProduct_mulVec, ← hre]
  convert smul_mem_columnPart hr (hC i) using 1
  ring_nf

/-- **A web of circles has an integral splitting.** -/
theorem hasIntegralSplitting_of_isCircleWeb {circle : Fin Γ.numEdges → Fin k}
    (h : IsCircleWeb Γ circle) : HasIntegralSplitting N Γ := by
  classical
  by_cases hgl : Γ.IsGl N
  · obtain ⟨ε, hε, hinj⟩ := exists_injOn_level Γ
    have hcard : ∀ (p : ℝ × ℝ) (S : Finset (Fin Γ.numEdges)),
        S ⊆ Γ.segmentsThrough p → S.card ≤ 2 := fun p S hS => by
      rcases S.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · simp
      · exact (Finset.card_le_card hS).trans (h.card_segmentsThrough (hS he)).le
    have hs : Γ.IsSweep ε := ⟨hinj, fun p => hcard p _ fun e he => mem_segmentsThrough.2
        ((mem_upperEnds.1 he).imp And.left And.left),
      fun p => hcard p _ fun e he => mem_segmentsThrough.2
        ((mem_lowerEnds.1 he).imp And.left And.left)⟩
    obtain ⟨es, hes⟩ := hs.exists_hasSweep
    exact (Brick.brickMoves_hasIntegralSplitting N).of_hasSweep
      (isTraceInvariant_hasIntegralSplitting N) hε hes hgl
  · refine HasIntegralSplitting.of_isEmpty fun c hc => hgl fun e => ?_
    rw [← hc.1 e]
    simpa using Finset.card_le_univ (c e)

section Cycle

variable {circle : Fin Γ.numEdges → Fin (k + 1)} (h : IsCircleWeb Γ circle)
include h

/-- The segments of the last circle form a cycle of at least three. -/
theorem exists_segmentCycle :
    ∃ (n : ℕ) (_ : NeZero n) (e : Fin n → Fin Γ.numEdges), 3 ≤ n ∧ Γ.IsSegmentCycle e ∧
      ∀ x, circle x = Fin.last k ↔ ∃ j, e j = x := by
  classical
  obtain ⟨e₀, he₀⟩ := h.surjective (Fin.last k)
  choose next hnext using fun i : Fin Γ.numEdges => exists_tail_eq_head i
  obtain ⟨hhd, htl⟩ := h.injective_ends
  have hinj : Function.Injective next := fun a b hab =>
    hhd (by rw [← hnext a, ← hnext b, hab])
  let π : Equiv.Perm (Fin Γ.numEdges) :=
      Equiv.ofBijective next (Finite.injective_iff_bijective.1 hinj)
  have hper : Function.IsPeriodicPt next (orderOf π) e₀ := by
    have := congrArg (fun σ : Equiv.Perm _ => σ e₀) (pow_orderOf_eq_one π)
    rwa [Equiv.Perm.coe_pow] at this
  have hn0 : 0 < Function.minimalPeriod next e₀ :=
    hper.minimalPeriod_pos (orderOf_pos π)
  have : NeZero (Function.minimalPeriod next e₀) := ⟨hn0.ne'⟩
  let e : Fin (Function.minimalPeriod next e₀) → Fin Γ.numEdges := fun j => next^[j.val] e₀
  have he_mod : ∀ m, next^[m] e₀ = e ⟨m % _, Nat.mod_lt m hn0⟩ := fun m =>
    Function.iterate_mod_minimalPeriod_eq.symm
  have hchain : ∀ j, Γ.head (e j) = Γ.tail (e (j + 1)) := fun j => by
    rw [← hnext (e j)]
    refine congrArg Γ.tail ?_
    show next (next^[j.val] e₀) = next^[(j + 1).val] e₀
    rw [← Function.iterate_succ_apply' next, Fin.val_add, Fin.val_one',
      Nat.add_mod_mod, Function.iterate_mod_minimalPeriod_eq]
  have heinj : Function.Injective e := fun i j hij =>
    Fin.ext (Function.iterate_injOn_Iio_minimalPeriod i.isLt j.isLt hij)
  refine ⟨_, inferInstance, e, ?_, ⟨hchain, htl.comp heinj⟩, fun x => ⟨fun hx => ?_, ?_⟩⟩
  · have h1 : ∀ j : Fin (Function.minimalPeriod next e₀), j + 1 ≠ j := fun j hj =>
      Γ.tail_ne_head (e j) (by rw [hchain j, hj])
    by_contra hlt
    have h2 : Γ.head (e (0 + 1)) = Γ.tail (e 0) := by
      rw [hchain]
      congr 2
      ext
      simp [Fin.val_add]
      interval_cases Function.minimalPeriod next e₀ <;> rfl
    refine h1 0 (heinj (Γ.eq_of_ends ?_))
    rw [h2, ← hchain 0]
    exact Sym2.eq_swap
  · suffices ∃ m, next^[m] e₀ = x from this.elim fun m hm => ⟨_, (he_mod m).symm.trans hm⟩
    have hr := h.reaches e₀ x (he₀.trans hx.symm)
    induction hr with
    | refl => exact ⟨0, rfl⟩
    | @tail b c hbefore hbc ih =>
      obtain ⟨m, hm⟩ := ih ((h.circle_next _ _ hbc).trans hx)
      exact ⟨m + 1, htl (by rw [Function.iterate_succ_apply', hm, hnext, hbc])⟩
  · rintro ⟨j, rfl⟩
    show circle (next^[j.val] e₀) = _
    induction j.val with
    | zero => exact he₀
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← h.circle_next _ _ (hnext _).symm, ih]

variable {n : ℕ} [NeZero n] {e : Fin n → Fin Γ.numEdges}

/-- The flow less the last circle: none on it and one elsewhere. -/
theorem lowerFlow_one (hc : Γ.IsSegmentCycle e)
    (hrange : ∀ x, circle x = Fin.last k ↔ ∃ j, e j = x) (x : Fin Γ.numEdges) :
    lowerFlow e 1 x = if circle x = Fin.last k then 0 else 1 := by
  classical
  have heinj : Function.Injective e := fun i j hij => hc.injective (congrArg Γ.tail hij)
  rw [lowerFlow, h.thin]
  split_ifs with hx
  · obtain ⟨j, rfl⟩ := (hrange x).1 hx
    rw [show (Finset.univ.filter fun i => e i = e j) = {j} by ext i; simp [heinj.eq_iff]]
    simp
  · rw [Finset.filter_false_of_mem fun i _ hi => hx ((hrange x).2 ⟨i, hi⟩)]
    simp

/-- The segments of the web less the last circle keep their ends and thickness and are on the
other circles. -/
theorem lowerCycle_segment (hc : Γ.IsSegmentCycle e)
    (hrange : ∀ x, circle x = Fin.last k ↔ ∃ j, e j = x)
    (i : Fin (Γ.lowerCycle hc 1).numEdges) :
    circle (Γ.flowAt (lowerFlow e 1) i) ≠ Fin.last k ∧
      lowerFlow e 1 (Γ.flowAt (lowerFlow e 1) i) = 1 ∧
      (Γ.lowerCycle hc 1).tail i = Γ.tail (Γ.flowAt (lowerFlow e 1) i) ∧
      (Γ.lowerCycle hc 1).head i = Γ.head (Γ.flowAt (lowerFlow e 1) i) ∧
      (Γ.lowerCycle hc 1).thickness i = 1 := by
  have h0 := flowAt_ne_zero (f := lowerFlow e 1) i
  have hne : circle (Γ.flowAt (lowerFlow e 1) i) ≠ Fin.last k := fun hl =>
    h0 (by rw [lowerFlow_one h hc hrange, if_pos hl])
  have h1 : lowerFlow e 1 (Γ.flowAt (lowerFlow e 1) i) = 1 := by
    rw [lowerFlow_one h hc hrange, if_neg hne]
  exact ⟨hne, h1, by simp [lowerCycle, reweight, h1], by simp [lowerCycle, reweight, h1],
    by simp [lowerCycle, reweight, h1]⟩

/-- The web less the last circle is a web of the other circles. -/
theorem isCircleWeb_lowerCycle (hc : Γ.IsSegmentCycle e)
    (hrange : ∀ x, circle x = Fin.last k ↔ ∃ j, e j = x) :
    IsCircleWeb (Γ.lowerCycle hc 1) fun i =>
      (circle (Γ.flowAt (lowerFlow e 1) i)).castPred (lowerCycle_segment h hc hrange i).1 := by
  classical
  have seg := lowerCycle_segment h hc hrange
  have hat : ∀ x, circle x ≠ Fin.last k → ∃ i, Γ.flowAt (lowerFlow e 1) i = x := fun x hx =>
    exists_flowAt (by simp [lowerFlow_one h hc hrange, hx])
  refine ⟨fun i => (seg i).2.2.2.2, fun p hp => ?_, fun j => ?_, fun i i' hii => ?_,
    fun i i' hii => ?_⟩
  · rw [IsVertex] at hp
    have hinj : Function.Injective
        fun i : Fin (Γ.lowerCycle hc 1).numEdges => Γ.flowAt (lowerFlow e 1) i :=
      flowAt_injective
    have hle : _ ≤ (Γ.segmentsThrough p).card := Finset.card_le_card_of_injOn
      (s := Finset.univ.filter fun i =>
        (Γ.lowerCycle hc 1).tail i = p ∨ (Γ.lowerCycle hc 1).head i = p)
      (fun i : Fin (Γ.lowerCycle hc 1).numEdges => Γ.flowAt (lowerFlow e 1) i)
      (fun i hi => mem_segmentsThrough.2 (by simpa [(seg i).2.2.1, (seg i).2.2.2.1] using hi))
      hinj.injOn
    obtain ⟨x, hx⟩ : (Γ.segmentsThrough p).Nonempty := Finset.card_pos.1 (by omega)
    have := h.card_segmentsThrough hx
    omega
  · obtain ⟨x, hx⟩ := h.surjective j.castSucc
    obtain ⟨i, rfl⟩ := hat x (hx ▸ Fin.castSucc_ne_last j)
    exact ⟨i, Fin.castSucc_injective _ (by rw [Fin.castSucc_castPred, hx])⟩
  · simp only [(seg i).2.2.2.1, (seg i').2.2.1] at hii
    simp only [h.circle_next _ _ hii]
  · have hr := h.reaches _ _ (Fin.castPred_inj.1 hii)
    suffices ∀ y, Relation.ReflTransGen (fun a b => Γ.head a = Γ.tail b)
        (Γ.flowAt (lowerFlow e 1) i) y → ∃ m, Γ.flowAt (lowerFlow e 1) m = y ∧
          Relation.ReflTransGen (fun a b => (Γ.lowerCycle hc 1).head a =
            (Γ.lowerCycle hc 1).tail b) i m by
      obtain ⟨m, hm, hrm⟩ := this _ hr
      rwa [flowAt_injective hm] at hrm
    intro y hy
    induction hy with
    | refl => exact ⟨i, rfl, .refl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨m, rfl, hm⟩ := ih
      obtain ⟨m', rfl⟩ := hat c (h.circle_next _ _ hbc ▸ (seg m).1)
      exact ⟨m', rfl, hm.tail (by rwa [(seg m).2.2.2.1, (seg m').2.2.1])⟩

/-- No flow of the web less the last circle runs along it. -/
theorem lowerCycle_ends (hc : Γ.IsSegmentCycle e)
    (hrange : ∀ x, circle x = Fin.last k ↔ ∃ j, e j = x) (j : Fin n)
    (i : Fin (Γ.lowerCycle hc 1).numEdges) :
    s((Γ.lowerCycle hc 1).tail i, (Γ.lowerCycle hc 1).head i) ≠
      s(Γ.tail (e j), Γ.tail (e (j + 1))) := fun hs => by
  obtain ⟨hne, -, ht, hh, -⟩ := lowerCycle_segment h hc hrange i
  rw [ht, hh, ← hc.chain j] at hs
  exact hne ((hrange _).2 ⟨j, (Γ.eq_of_ends hs).symm⟩)

/-- The step that puts the last circle in. -/
theorem isCycleStep_lastCircle (hc : Γ.IsSegmentCycle e) (h3 : 3 ≤ n) :
    IsCycleStep (Γ.lowerCycle hc 1) Γ 1 (fun j => Γ.tail (e j)) true := by
  obtain ⟨hhd, htl⟩ := h.injective_ends
  refine isCycleStep_lowerCycle hc one_pos h3 fun j x hx h₁ h₂ => (?_ : False).elim
  rcases hx with hx | hx
  · exact h₁ (htl hx)
  · exact h₂ (hhd (by rw [hx, hc.chain, sub_add_cancel]))

open Classical in
/-- **Each colouring comes from one colouring without the circle.** -/
theorem exists_unique_pigmentStep (hc : Γ.IsSegmentCycle e) (h3 : 3 ≤ n)
    (hrange : ∀ x, circle x = Fin.last k ↔ ∃ j, e j = x)
    (γ' : {γ // γ ∈ Γ.colourings N}) :
    ∃ (γ : {γ // γ ∈ (Γ.lowerCycle hc 1).colourings N}) (a : Fin N),
      IsPigmentStep γ.1 γ'.1 {a} (fun j => Γ.tail (e j)) ∧
      ∀ (δ : {γ // γ ∈ (Γ.lowerCycle hc 1).colourings N}) (b : Fin N),
        IsPigmentStep δ.1 γ'.1 {b} (fun j => Γ.tail (e j)) → δ = γ := by
  obtain ⟨c, hcol⟩ := h.isColouring_iff.1 (Finset.mem_filter.1 γ'.2).2
  set f := lowerFlow e 1
  have hf : ∀ i, f (Γ.flowAt f i) = 1 := fun i => (lowerCycle_segment h hc hrange i).2.1
  have hej : ∀ j, γ'.1 (e j) = {c (Fin.last k)} := fun j => by
    rw [hcol, circleColouring, (hrange (e j)).2 ⟨j, rfl⟩]
  have hγ : (Γ.lowerCycle hc 1).IsColouring fun i => γ'.1 (Γ.flowAt f i) :=
    (isCircleWeb_lowerCycle h hc hrange).isColouring_iff.2
      ⟨c ∘ Fin.castSucc, funext fun i => by simp [hcol, circleColouring, f]⟩
  let γ : {γ // γ ∈ (Γ.lowerCycle hc 1).colourings N} :=
    ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
  have hstep : IsPigmentStep γ.1 γ'.1 {c (Fin.last k)} fun j => Γ.tail (e j) := by
    intro i p q
    let δ : Fin Γ.numEdges → ℤ := fun x => (if i ∈ γ'.1 x then 1 else 0) *
      ((if Γ.tail x = p ∧ Γ.head x = q then 1 else 0) -
        if Γ.tail x = q ∧ Γ.head x = p then 1 else 0)
    have hΓ : Γ.pigmentFlow γ'.1 i p q = ∑ x, δ x := by
      simp only [pigmentFlow, Finset.sum_filter, ← Finset.sum_sub_distrib, δ]
      exact Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
    have hΔ : (Γ.lowerCycle hc 1).pigmentFlow γ.1 i p q = ∑ x, f x * δ x := by
      rw [← sum_flowAt (f := f) (fun x => f x * δ x) fun x hx => by simp [hx]]
      simp only [pigmentFlow, Finset.sum_filter, ← Finset.sum_sub_distrib, δ]
      refine Finset.sum_congr rfl fun m _ => ?_
      obtain ⟨-, -, ht, hh, -⟩ := lowerCycle_segment h hc hrange m
      rw [ht, hh]
      erw [hf m, one_mul]
      simp only [γ, f]
      split_ifs <;> simp
    rw [hΓ, hΔ]
    simp only [f, lowerFlow, h.thin, Nat.cast_one, one_mul, sub_mul, Finset.sum_sub_distrib]
    rw [sum_card_mul, polygonTurns]
    simp only [δ, hej, Finset.mem_singleton, ← hc.chain]
    split_ifs <;> simp
  refine ⟨γ, _, hstep, fun δ b hb => ?_⟩
  have hbc : b = c (Fin.last k) := by
    have := hb b (Γ.tail (e 0)) (Γ.tail (e (0 + 1)))
    rw [pigmentFlow_eq_zero _ _ _ (lowerCycle_ends h hc hrange 0),
      polygonTurns_side (P := fun j => Γ.tail (e j)) hc.injective h3 0, ← hc.chain 0,
      pigmentFlow_eq, hej] at this
    by_contra hne
    simp [hne] at this
  subst hbc
  exact Subtype.ext (exchanged_colouring_unique hb.rev hstep.rev)

end Cycle

/-- **Rows and columns of the lowest degree on a web of circles.** -/
theorem exists_circleVectors_web {circle : Fin Γ.numEdges → Fin k} (h : IsCircleWeb Γ circle) :
    (∃ ω ∈ rowPart N Γ ((k : ℤ) * (1 - N)), ∀ γ, ω γ ≠ 0) ∧
      ∃ ω' ∈ columnPart N Γ ((k : ℤ) * (1 - N)), ∀ γ, ω' γ ≠ 0 := by
  classical
  induction k generalizing Γ with
  | zero =>
    obtain rfl : Γ = PlaneWeb.empty := PlaneWeb.eq_empty (Nat.eq_zero_of_not_pos fun hp =>
      (circle ⟨0, hp⟩).elim0)
    have hh : Witness.emptyBetween.toDecoratedFoam.IsHomogeneous := by rintro ⟨t⟩; exact t.elim0
    have : IsEmpty (Fin PlaneWeb.empty.numEdges) := Fin.isEmpty
    have h1 : ∀ γ : {γ // γ ∈ PlaneWeb.empty.colourings N},
        FoamBetween.colourVector N Witness.emptyBetween γ.1 *
          FoamBetween.colourCovector N Witness.emptyBetween γ.1 = 1 := fun γ => by
      have h := algebraMap_polynomialValue_int (N := N) Witness.emptyBetween Witness.emptyBetween
      rw [polynomialValue_emptyBetween_stack, map_one, ← sum_colourings_colourVector_mul,
        Fintype.sum_subsingleton _ γ] at h
      exact h.symm
    refine ⟨⟨fun γ => FoamBetween.colourVector N Witness.emptyBetween γ.1, ?_, fun γ h0 => ?_⟩,
      fun γ => FoamBetween.colourCovector N Witness.emptyBetween γ.1, ?_, fun γ h0 => ?_⟩
    · simpa [degree_emptyBetween] using colourVector_mem_rowPart (N := N) hh
    · exact one_ne_zero ((h1 γ).symm.trans (mul_eq_zero_of_left h0 _))
    · simpa [degree_emptyBetween] using colourCovector_mem_columnPart (N := N) hh
    · exact one_ne_zero ((h1 γ).symm.trans (mul_eq_zero_of_right _ h0))
  | succ k ih =>
    obtain ⟨n, _, e, h3, hc, hrange⟩ := exists_segmentCycle h
    have hΔ := isCircleWeb_lowerCycle h hc hrange
    have h0 := isCycleStep_lastCircle h hc h3
    obtain ⟨⟨ω, hω, hω₀⟩, ω', hω', hω'₀⟩ := ih hΔ
    have sΔ : HasIntegralSplitting N (Γ.lowerCycle hc 1) := hasIntegralSplitting_of_isCircleWeb hΔ
    have sΓ : HasIntegralSplitting N Γ := hasIntegralSplitting_of_isCircleWeb h
    have isc : ∀ {W : PlaneWeb} (γ : {γ // γ ∈ W.colourings N}), W.IsColouring γ.1 :=
      fun γ => (Finset.mem_filter.1 γ.2).2
    have hflow : ∀ j, Γ.netFlow (Γ.tail (e j)) (Γ.tail (e (j + 1))) = 1 := fun j => by
      rw [h0.netFlow_side j, netFlow, Finset.sum_eq_zero, Finset.sum_eq_zero]
      · simp
      all_goals intro i hi; obtain ⟨ht, hh⟩ := (Finset.mem_filter.1 hi).2
      · exact absurd (by rw [ht, hh]; exact Sym2.eq_swap) (lowerCycle_ends h hc hrange j i)
      · exact absurd (by rw [ht, hh]) (lowerCycle_ends h hc hrange j i)
    obtain ⟨hin, hout⟩ := h0.hasWeightDegree_plain (N := N) hflow (e := 0) (Q := 1)
      (MvPolynomial.isHomogeneous_one _ _)
    have pin := SlabFoam.pairsInDegree_colourBlock hin (fun _ hγ => sΔ.isFillable hγ)
      (fun _ hγ => sΓ.isFillable hγ)
    have pout := SlabFoam.pairsInDegree_colourBlock hout (fun _ hγ => sΓ.isFillable hγ)
      (fun _ hγ => sΔ.isFillable hγ)
    refine ⟨⟨Matrix.vecMul ω (colourBlock (SlabFoam.colourMatrix N (h0.slab 1))), ?_, fun γ' => ?_⟩,
      Matrix.mulVec (colourBlock (SlabFoam.colourMatrix N (h0.symm.slab 1))) ω', ?_, fun γ' => ?_⟩
    · convert vecMul_mem_rowPart_of_pairs sΓ pin hω using 1
      push_cast
      ring_nf
    · obtain ⟨γ, a, hs, huniq⟩ := exists_unique_pigmentStep h hc h3 hrange γ'
      obtain ⟨y, hb, ht, -, hy⟩ := h0.exists_colourMatrix_eq (isc γ) (isc γ')
        (sΔ.isFillable (isc γ)) (sΓ.isFillable (isc γ')) hs
      rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single γ ?_ (by simp)]
      · refine mul_ne_zero (hω₀ γ) ?_
        rw [colourBlock, Matrix.submatrix_apply, hy 1]
        simpa using SlabFoam.transferWeight_ne_zero (h0.slab 1) y
          (hb.symm ▸ sΔ.isFillable (isc γ)) (ht.symm ▸ sΓ.isFillable (isc γ'))
      · intro δ _ hδ
        refine mul_eq_zero_of_right _ (by_contra fun hne => hδ ?_)
        obtain ⟨b, hb'⟩ := h0.exists_pigment_of_ne_zero _ hne
        exact huniq δ b hb'
    · convert mulVec_mem_columnPart_of_pairs sΓ pout hω' using 1
      push_cast
      ring_nf
    · obtain ⟨γ, a, hs, huniq⟩ := exists_unique_pigmentStep h hc h3 hrange γ'
      obtain ⟨y, hb, ht, -, hy⟩ := h0.symm.exists_colourMatrix_eq (isc γ') (isc γ)
        (sΓ.isFillable (isc γ')) (sΔ.isFillable (isc γ)) hs.rev
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single γ ?_ (by simp)]
      · refine mul_ne_zero ?_ (hω'₀ γ)
        rw [colourBlock, Matrix.submatrix_apply, hy 1]
        simpa using SlabFoam.transferWeight_ne_zero (h0.symm.slab 1) y
          (hb.symm ▸ sΓ.isFillable (isc γ')) (ht.symm ▸ sΔ.isFillable (isc γ))
      · intro δ _ hδ
        refine mul_eq_zero_of_left (by_contra fun hne => hδ ?_) _
        obtain ⟨b, hb'⟩ := h0.symm.exists_pigment_of_ne_zero _ hne
        exact huniq δ b (isPigmentStep_rev_iff.1 hb')

/-- **Rows and columns of the lowest degree on the circles of a resolution.** -/
theorem exists_circleVectors {F : GlFoam.DrawnDiagram} (s : F.State)
    {circle : Fin (F.resolution s).numEdges → Fin k}
    (h : IsCircleWeb (F.resolution s) circle) :
    (∃ ω ∈ rowPart N (F.resolution s) ((k : ℤ) * (1 - N)), ∀ γ, ω γ ≠ 0) ∧
      ∃ ω' ∈ columnPart N (F.resolution s) ((k : ℤ) * (1 - N)), ∀ γ, ω' γ ≠ 0 :=
  exists_circleVectors_web h

end FloerLinks.LocalMaps

end
