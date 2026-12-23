/-
The winding numbers of the loops of ordered configurations that represent the pure braids A s t.
-/
import Canon.Lemmas.Braid.Pure
import Canon.Lemmas.ConfigurationSpace.BraidGroupLoops
import Mathlib.Analysis.Complex.CoveringMap

/-!
# The winding numbers of the standard pure braids

A loop of ordered configurations of points of the plane whose loop of unordered configurations
is the element of the pure braid `A s t` winds the points `s` and `t` once about each other and
no other pair of points: the difference of the points `k` and `l` has a continuous logarithm
that grows by `2πi` if `{k, l} = {s, t}` and by `0` otherwise.

## Main results

* `ConfigurationSpace.exists_log_sub_A`: the winding numbers, for the product of loops that runs
  the right factor first.
* `ConfigurationSpace.exists_log_sub_A_op`: the same for the product that runs the left factor
  first.
-/

open Set Complex
open scoped unitInterval

namespace ConfigurationSpace

variable {n : ℕ}

/-- Continuous logarithms along homotopic paths in the punctured plane grow by the same
amount. -/
theorem log_increment_eq_of_homotopicRel {F G : C(I, {z : ℂ // z ≠ 0})}
    (h : F.HomotopicRel G {0, 1}) {L M : C(I, ℂ)} (hL : ∀ s, exp (L s) = F s)
    (hM : ∀ s, exp (M s) = G s) : L 1 - L 0 = M 1 - M 0 := by
  have cov := isAddQuotientCoveringMap_exp.isCoveringMap
  have h00 : F 0 = G 0 := h.some.fst_eq_snd (Or.inl rfl)
  have hs : exp (L 0 - M 0) = 1 := by
    rw [exp_sub, hL, hM, h00, div_self (G 0).2]
  let M' : C(I, ℂ) := ⟨fun s => M s + (L 0 - M 0), by fun_prop⟩
  have eL : F 0 = (⟨exp (L 0), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := Subtype.ext (hL 0).symm
  have eM : G 0 = (⟨exp (L 0), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) := h00.symm.trans eL
  have key := cov.liftPath_apply_one_eq_of_homotopicRel h (L 0) eL eM
  rw [← (cov.eq_liftPath_iff' eL (Γ := L)).2 ⟨funext fun s => Subtype.ext (hL s), rfl⟩,
    ← (cov.eq_liftPath_iff' eM (Γ := M')).2 ⟨funext fun s => Subtype.ext (by
      show exp (M s + (L 0 - M 0)) = _
      rw [exp_add, hs, mul_one, hM]), by simp [M']⟩] at key
  rw [key]
  show M 1 + (L 0 - M 0) - L 0 = _
  ring

/-- Logarithms along two paths give one along their product, and the increments add up. -/
theorem exists_log_trans {X : Type*} [TopologicalSpace X] (f : X → ℂ) {a b c : X}
    {β : Path a b} {δ : Path b c} {u v : ℂ}
    (hβ : ∃ L : C(I, ℂ), (∀ s, exp (L s) = f (β s)) ∧ L 1 - L 0 = u)
    (hδ : ∃ L : C(I, ℂ), (∀ s, exp (L s) = f (δ s)) ∧ L 1 - L 0 = v) :
    ∃ L : C(I, ℂ), (∀ s, exp (L s) = f ((β.trans δ) s)) ∧ L 1 - L 0 = u + v := by
  obtain ⟨L, hL, rfl⟩ := hβ
  obtain ⟨M, hM, rfl⟩ := hδ
  have hjoin : exp (L 1 - M 0) = 1 := by
    rw [exp_sub, hL, hM, β.target, δ.source, div_self]
    rw [← δ.source, ← hM]
    exact exp_ne_zero _
  let A : Path (L 0) (L 1) := ⟨L, rfl, rfl⟩
  let B : Path (L 1) (M 1 + (L 1 - M 0)) :=
    ⟨⟨fun s => M s + (L 1 - M 0), by fun_prop⟩, by simp, by simp⟩
  refine ⟨(A.trans B).toContinuousMap, fun s => ?_, ?_⟩
  · show exp ((A.trans B) s) = _
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with h
    · exact hL _
    · show exp (M _ + (L 1 - M 0)) = _
      rw [exp_add, hjoin, mul_one, hM]
  · show (A.trans B) 1 - (A.trans B) 0 = _
    rw [Path.target, Path.source]
    ring

/-- The logarithm along the reversed path grows by the opposite amount. -/
theorem exists_log_symm {X : Type*} [TopologicalSpace X] (f : X → ℂ) {a b : X}
    {β : Path a b} {u : ℂ}
    (hβ : ∃ L : C(I, ℂ), (∀ s, exp (L s) = f (β s)) ∧ L 1 - L 0 = u) :
    ∃ L : C(I, ℂ), (∀ s, exp (L s) = f (β.symm s)) ∧ L 1 - L 0 = -u := by
  obtain ⟨L, hL, rfl⟩ := hβ
  refine ⟨⟨fun s => L (unitInterval.symm s), by fun_prop⟩, fun s => hL _, ?_⟩
  simp

/-- A non-vanishing function has a continuous logarithm along every path. -/
theorem exists_log_path {X : Type*} [TopologicalSpace X] (f : X → ℂ) (hf : Continuous f)
    (h0 : ∀ x, f x ≠ 0) {a b : X} (β : Path a b) :
    ∃ L : C(I, ℂ), ∀ s, exp (L s) = f (β s) := by
  let F : C(I, {z : ℂ // z ≠ 0}) :=
    ⟨fun s => ⟨f (β s), h0 _⟩, (hf.comp β.continuous).subtype_mk _⟩
  have cov := isAddQuotientCoveringMap_exp.isCoveringMap
  have e : F 0 = (⟨exp (log (f (β 0))), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) :=
    Subtype.ext (exp_log (h0 _)).symm
  exact ⟨cov.liftPath F (log (f (β 0))) e,
    fun s => congrArg Subtype.val (congrFun (cov.liftPath_lifts F _ e) s)⟩

/-- The difference of two points of an ordered configuration is not zero. -/
theorem sub_ne_zero_of_ne {k l : Fin n} (hkl : k ≠ l)
    (w : TopCat.configurationSpace (Fin n) ℂ) : w.1 k - w.1 l ≠ 0 :=
  sub_ne_zero.2 fun h => hkl (w.2 h)

/-- Half a turn after half a turn: the rotation of the point at an exchanged puncture continues
the rotation of the point. -/
theorem rotPoint_adjSwap (i : Fin (n - 1)) (j : Fin n) (s : ℝ) :
    Braid.rotPoint n i true (Braid.BraidGroup.adjSwap n i j) s =
      Braid.rotPoint n i true j (s + 1) := by
  have h := Braid.rotPoint_one n i true j
  rw [Braid.rotPoint] at h
  rw [Braid.rotPoint, Braid.rotPoint, ← h, DiscTwist.rotate_rotate]
  congr 1
  ring

/-- Exchanging two neighbouring punctures twice gives back the labelling. -/
theorem adjSwap_mul_self_mul (i : Fin (n - 1)) (π : Equiv.Perm (Fin n)) :
    Braid.BraidGroup.adjSwap n i * (Braid.BraidGroup.adjSwap n i * π) = π := by
  rw [← mul_assoc, Braid.BraidGroup.adjSwap, Equiv.swap_mul_self, one_mul]

/-- A full turn of two neighbouring punctures. -/
noncomputable def fullTurn (i : Fin (n - 1)) (π : Equiv.Perm (Fin n)) :
    Path (Braid.stdConf n π) (Braid.stdConf n π) :=
  (Braid.rotPath n i true π).trans
    ((Braid.rotPath n i true (Braid.BraidGroup.adjSwap n i * π)).cast rfl
      (congrArg (Braid.stdConf n) (adjSwap_mul_self_mul i π)).symm)

/-- The points of a full turn. -/
theorem fullTurn_apply (i : Fin (n - 1)) (π : Equiv.Perm (Fin n)) (t : I) (k : Fin n) :
    (fullTurn i π t).1 k = Braid.rotPoint n i true (π k) (2 * (t : ℝ)) := by
  rw [fullTurn, Path.trans_apply]
  split_ifs with h
  · rfl
  · show Braid.rotPoint n i true (Braid.BraidGroup.adjSwap n i (π k)) (2 * (t : ℝ) - 1) = _
    rw [rotPoint_adjSwap, sub_add_cancel]

/-- In a full turn the two points at the turning punctures wind once about each other and no
other pair does. -/
theorem exists_log_fullTurn (i : Fin (n - 1)) (π : Equiv.Perm (Fin n)) {k l : Fin n}
    (hkl : k ≠ l) :
    ∃ L : C(I, ℂ), (∀ s, exp (L s) = (fullTurn i π s).1 k - (fullTurn i π s).1 l) ∧
      L 1 - L 0 = if ((π k : ℕ) = i ∧ (π l : ℕ) = i + 1) ∨
        ((π l : ℕ) = i ∧ (π k : ℕ) = i + 1)
        then 2 * Real.pi * Complex.I else 0 := by
  split_ifs with hp
  · obtain ⟨w, hw, hdiff⟩ : ∃ w : ℂ, w ≠ 0 ∧ ∀ t : ℝ,
        Braid.rotPoint n i true (π k) t - Braid.rotPoint n i true (π l) t =
          w * exp ((Real.pi * t : ℝ) * Complex.I) := by
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨((-2 / ((n : ℝ) + 1) : ℝ) : ℂ),
          ofReal_ne_zero.2 (div_ne_zero (by norm_num) hn), fun t => ?_⟩
        rw [Braid.rotPoint_of_near (Braid.standardCoord_sub_standardMid_left h1) (by norm_num),
          Braid.rotPoint_of_near (Braid.standardCoord_sub_standardMid_right h2) (by norm_num)]
        simp only [cond_true]
        push_cast
        ring
      · refine ⟨((2 / ((n : ℝ) + 1) : ℝ) : ℂ),
          ofReal_ne_zero.2 (div_ne_zero two_ne_zero hn), fun t => ?_⟩
        rw [Braid.rotPoint_of_near (Braid.standardCoord_sub_standardMid_left h1) (by norm_num),
          Braid.rotPoint_of_near (Braid.standardCoord_sub_standardMid_right h2) (by norm_num)]
        simp only [cond_true]
        push_cast
        ring
    refine ⟨⟨fun s => log w + 2 * Real.pi * Complex.I * (s : ℝ), by fun_prop⟩,
      fun s => ?_, ?_⟩
    · rw [fullTurn_apply, fullTurn_apply, hdiff, ContinuousMap.coe_mk, exp_add, exp_log hw]
      congr 2
      push_cast
      ring
    · simp
  · have hne : π k ≠ π l := π.injective.ne hkl
    have hends : (fullTurn i π 1).1 k - (fullTurn i π 1).1 l =
        (fullTurn i π 0).1 k - (fullTurn i π 0).1 l := by
      rw [Path.source, Path.target]
    have hc : Continuous fun s : I => (fullTurn i π s).1 k - (fullTurn i π s).1 l :=
      ((continuous_apply k).comp (continuous_subtype_val.comp (fullTurn i π).continuous)).sub
        ((continuous_apply l).comp (continuous_subtype_val.comp (fullTurn i π).continuous))
    rcases lt_or_gt_of_ne hne with h | h
    · have hre : ∀ s : I, ((fullTurn i π s).1 k - (fullTurn i π s).1 l).re < 0 := fun s => by
        rw [fullTurn_apply, fullTurn_apply, sub_re, sub_neg]
        exact Braid.rotPoint_re_lt h (fun h' => hp (Or.inl h')) true _
      refine ⟨⟨fun s =>
        log (-((fullTurn i π s).1 k - (fullTurn i π s).1 l)) + Real.pi * Complex.I,
        (hc.neg.clog fun s => mem_slitPlane_iff.2 (Or.inl (by
          rw [Pi.neg_apply, neg_re]; linarith [hre s]))).add continuous_const⟩, fun s => ?_, ?_⟩
      · rw [ContinuousMap.coe_mk, exp_add, exp_log (neg_ne_zero.2 fun h0 => by
          simpa [h0] using hre s), exp_pi_mul_I, mul_neg_one, neg_neg]
      · simp only [ContinuousMap.coe_mk, hends, sub_self]
    · have hre : ∀ s : I, 0 < ((fullTurn i π s).1 k - (fullTurn i π s).1 l).re := fun s => by
        rw [fullTurn_apply, fullTurn_apply, sub_re, sub_pos]
        exact Braid.rotPoint_re_lt h (fun h' => hp (Or.inr h')) true _
      refine ⟨⟨fun s => log ((fullTurn i π s).1 k - (fullTurn i π s).1 l),
        hc.clog fun s => mem_slitPlane_iff.2 (Or.inl (hre s))⟩, fun s => ?_, ?_⟩
      · rw [ContinuousMap.coe_mk, exp_log fun h0 => by simpa [h0] using hre s]
      · simp only [ContinuousMap.coe_mk, hends, sub_self]

/-- The element of a full turn is the square of the rotation. -/
theorem motionToLoop_fullTurn (i : Fin (n - 1)) (π : Equiv.Perm (Fin n)) :
    motionToLoop (Path.Homotopic.Quotient.mk (fullTurn i π)) = rotation n i * rotation n i := by
  rw [fullTurn, Path.Homotopic.Quotient.mk_trans, motionToLoop_trans, motionToLoop_cast,
    motionToLoop_rotPath, motionToLoop_rotPath]

/-- Every braid is the element of a motion that permutes the labels as the braid does. -/
theorem exists_motion_toPerm (b : Braid.BraidGroup n) (α : Equiv.Perm (Fin n)) :
    ∃ p : Path (Braid.stdConf n α) (Braid.stdConf n (Braid.BraidGroup.toPerm n b * α)),
      motionToLoop (Path.Homotopic.Quotient.mk p) = toLoops n b := by
  obtain ⟨w, rfl⟩ : ∃ w, Braid.BraidGroup.mk n w = b := PresentedGroup.mk_surjective _ b
  induction w using FreeGroup.induction_on generalizing α with
  | C1 =>
    refine ⟨(Path.refl _).cast rfl
      (congrArg (Braid.stdConf n) (by rw [map_one, map_one, one_mul])), ?_⟩
    rw [motionToLoop_cast, Path.Homotopic.Quotient.mk_refl, motionToLoop_refl, map_one, map_one]
  | of i =>
    refine ⟨(Braid.rotPath n i true α).cast rfl (congrArg (Braid.stdConf n)
      (congrArg (· * α) (Braid.BraidGroup.toPerm_σ i))), ?_⟩
    rw [motionToLoop_cast, motionToLoop_rotPath]
    exact (toLoops_σ i).symm
  | inv_of i _ =>
    refine ⟨(Braid.rotPath n i false α).cast rfl (congrArg (Braid.stdConf n)
      (congrArg (· * α) (by rw [map_inv]; exact Braid.BraidGroup.toPerm_σ_inv i))), ?_⟩
    rw [motionToLoop_cast, motionToLoop_rotPath_false, map_inv, map_inv]
    exact congrArg Inv.inv (toLoops_σ i).symm
  | mul v w hv hw =>
    obtain ⟨q, hq⟩ := hw α
    obtain ⟨q', hq'⟩ := hv (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n w) * α)
    refine ⟨(q.trans q').cast rfl
      (congrArg (Braid.stdConf n) (by rw [map_mul, map_mul, mul_assoc])), ?_⟩
    rw [motionToLoop_cast, Path.Homotopic.Quotient.mk_trans, motionToLoop_trans, hq, hq',
      map_mul, map_mul]

/-- A reversed motion gives the inverse element. -/
theorem motionToLoop_symm {α β : Equiv.Perm (Fin n)}
    (p : Path (Braid.stdConf n α) (Braid.stdConf n β)) :
    motionToLoop (Path.Homotopic.Quotient.mk p.symm) =
      (motionToLoop (Path.Homotopic.Quotient.mk p))⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← motionToLoop_trans, ← Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq.2 ⟨(Path.Homotopy.reflTransSymm p).symm⟩,
    Path.Homotopic.Quotient.mk_refl, motionToLoop_refl]

/-- **The winding numbers of a conjugate of a squared generator.** A loop of ordered
configurations that gives `b⁻¹ σ i ^ 2 b` winds once the two points that the permutation of `b`
takes to the punctures `i` and `i + 1`, and no other pair. -/
theorem exists_log_sub_of_loop_eq_conj (b : Braid.BraidGroup n) (i : Fin (n - 1))
    (γ : Path (ofDisc n (Braid.stdConf n 1)) (ofDisc n (Braid.stdConf n 1)))
    (hγ : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (γ.map UnorderedConfigurationSpace.continuous_mk)) :
        FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (basePoint n)) =
      (toLoops n b)⁻¹ * (rotation n i * rotation n i) * toLoops n b)
    {k l : Fin n} (hkl : k ≠ l) :
    ∃ L : C(I, ℂ), (∀ s, exp (L s) = (γ s).1 k - (γ s).1 l) ∧
      L 1 - L 0 = if ((Braid.BraidGroup.toPerm n b k : ℕ) = i ∧
          (Braid.BraidGroup.toPerm n b l : ℕ) = i + 1) ∨
          ((Braid.BraidGroup.toPerm n b l : ℕ) = i ∧
            (Braid.BraidGroup.toPerm n b k : ℕ) = i + 1) then 2 * Real.pi * Complex.I else 0 := by
  obtain ⟨p₀, hp₀⟩ := exists_motion_toPerm b 1
  let π := Braid.BraidGroup.toPerm n b
  have e : Braid.stdConf n π = Braid.stdConf n (Braid.BraidGroup.toPerm n b * 1) :=
    congrArg (Braid.stdConf n) (mul_one _).symm
  let p : Path (Braid.stdConf n 1) (Braid.stdConf n π) := p₀.cast rfl e
  have hp : motionToLoop (Path.Homotopic.Quotient.mk p) = toLoops n b :=
    (motionToLoop_cast p₀ e).trans hp₀
  let q := p.trans ((fullTurn i π).trans p.symm)
  have hq : motionToLoop (Path.Homotopic.Quotient.mk q) =
      (toLoops n b)⁻¹ * (rotation n i * rotation n i) * toLoops n b := by
    rw [Path.Homotopic.Quotient.mk_trans, motionToLoop_trans, Path.Homotopic.Quotient.mk_trans,
      motionToLoop_trans, motionToLoop_fullTurn, motionToLoop_symm, hp]
  let δ := q.map (ofDisc n).continuous
  have hhom : γ.toContinuousMap.HomotopicRel δ.toContinuousMap {0, 1} := by
    have cov := UnorderedConfigurationSpace.isCoveringMap_mk (ι := Fin n) (M := ℂ)
    refine (cov.homotopicRel_iff_comp
      ⟨(0 : I), Or.inl rfl, γ.source.trans δ.source.symm⟩).2 ?_
    obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.1 (hγ.trans hq.symm)
    exact ⟨H⟩
  let f : TopCat.configurationSpace (Fin n) ℂ → ℂ := fun w => w.1 k - w.1 l
  have hf : Continuous f := ((continuous_apply k).comp continuous_subtype_val).sub
    ((continuous_apply l).comp continuous_subtype_val)
  obtain ⟨L, hL⟩ := exists_log_path f hf (sub_ne_zero_of_ne hkl) γ
  obtain ⟨A, hA⟩ := exists_log_path f hf (sub_ne_zero_of_ne hkl) (p.map (ofDisc n).continuous)
  obtain ⟨T, hT, hT1⟩ := exists_log_fullTurn i π hkl
  let g : Braid.DiscConf n → ℂ := fun w => f (ofDisc n w)
  have hpA : ∃ M : C(I, ℂ), (∀ s, exp (M s) = g (p s)) ∧ M 1 - M 0 = A 1 - A 0 :=
    ⟨A, hA, rfl⟩
  obtain ⟨M, hM, hM1⟩ :=
    exists_log_trans g hpA (exists_log_trans g ⟨T, hT, hT1⟩ (exists_log_symm g hpA))
  refine ⟨L, hL, ?_⟩
  have key : L 1 - L 0 = M 1 - M 0 := by
    let Φ : C(TopCat.configurationSpace (Fin n) ℂ, {z : ℂ // z ≠ 0}) :=
      ⟨fun w => ⟨f w, sub_ne_zero_of_ne hkl w⟩, hf.subtype_mk _⟩
    refine log_increment_eq_of_homotopicRel (F := Φ.comp γ.toContinuousMap)
      (G := Φ.comp δ.toContinuousMap) ?_ hL hM
    obtain ⟨H⟩ := hhom
    exact ⟨H.compContinuousMap Φ⟩
  rw [key, hM1]
  ring

/-- For `s < t` the braid `A s t` is a conjugate of `σ s ^ 2` by a braid whose permutation
fixes `s` and takes `s + 1` to `t`. -/
theorem exists_conj_eq_A {s t : Fin n} (h : s < t) :
    ∃ u : Braid.BraidGroup n, Braid.PureBraidGroup.A s t =
        u * Braid.BraidGroup.σ ⟨s.val, by omega⟩ ^ 2 * u⁻¹ ∧
      Braid.BraidGroup.toPerm n u s = s ∧
      Braid.BraidGroup.toPerm n u ⟨s.val + 1, by omega⟩ = t := by
  obtain ⟨s, hs⟩ := s
  obtain ⟨t, ht⟩ := t
  induction t, Fin.mk_lt_mk.1 h using Nat.le_induction with
  | base =>
    refine ⟨1, ?_, by simp, by simp⟩
    rw [one_mul, inv_one, mul_one]
    exact Braid.PureBraidGroup.A_adjacent ⟨s, by omega⟩
  | succ t hst ih =>
    obtain ⟨u, hu, h1, h2⟩ := ih (by omega) (Fin.mk_lt_mk.2 hst)
    refine ⟨Braid.BraidGroup.σ ⟨t, by omega⟩ * u, ?_, ?_, ?_⟩
    · rw [Braid.PureBraidGroup.A_succ_right (t := ⟨t, by omega⟩) (Fin.mk_lt_mk.2 hst) ht, hu,
        mul_inv_rev]
      simp only [mul_assoc]
    · rw [map_mul, Equiv.Perm.mul_apply, h1, Braid.BraidGroup.toPerm_σ,
        Braid.BraidGroup.adjSwap, Equiv.swap_apply_of_ne_of_ne]
      · exact fun h' => by simp [Fin.ext_iff] at h'; omega
      · exact fun h' => by simp [Fin.ext_iff] at h'; omega
    · rw [map_mul, Equiv.Perm.mul_apply, h2, Braid.BraidGroup.toPerm_σ,
        Braid.BraidGroup.adjSwap, Equiv.swap_apply_left]

/-- A loop that gives a conjugate of `σ s ^ 2` winds once the pair taken to `s` and `t` by the
inverse of a permutation that fixes `s` and takes `s + 1` to `t`. -/
theorem exists_log_sub_of_conj_perm {s t : Fin n} (_h : s < t) (b : Braid.BraidGroup n)
    (hs : (Braid.BraidGroup.toPerm n b s : ℕ) = s)
    (ht : (Braid.BraidGroup.toPerm n b t : ℕ) = s + 1)
    (γ : Path (ofDisc n (Braid.stdConf n 1)) (ofDisc n (Braid.stdConf n 1)))
    (hγ : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (γ.map UnorderedConfigurationSpace.continuous_mk)) :
        FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (basePoint n)) =
      (toLoops n b)⁻¹ * (rotation n ⟨s.val, by omega⟩ * rotation n ⟨s.val, by omega⟩) *
        toLoops n b)
    {k l : Fin n} (hkl : k ≠ l) :
    ∃ L : C(I, ℂ), (∀ u, exp (L u) = (γ u).1 k - (γ u).1 l) ∧
      L 1 - L 0 =
        if (k = s ∧ l = t) ∨ (k = t ∧ l = s) then 2 * Real.pi * Complex.I else 0 := by
  obtain ⟨L, hL, hL1⟩ := exists_log_sub_of_loop_eq_conj b _ γ hγ hkl
  refine ⟨L, hL, hL1.trans (if_congr ?_ rfl rfl)⟩
  have key : ∀ x : Fin n, ((Braid.BraidGroup.toPerm n b x : ℕ) = s ↔ x = s) ∧
      ((Braid.BraidGroup.toPerm n b x : ℕ) = s + 1 ↔ x = t) := fun x =>
    ⟨⟨fun e => (Braid.BraidGroup.toPerm n b).injective (Fin.ext (e.trans hs.symm)),
      fun e => by rw [e, hs]⟩,
    ⟨fun e => (Braid.BraidGroup.toPerm n b).injective (Fin.ext (e.trans ht.symm)),
      fun e => by rw [e, ht]⟩⟩
  simp only [(key k).1, (key k).2, (key l).1, (key l).2]
  tauto

/-- **The winding numbers of `A s t`**, for a homomorphism that takes the generators to the
rotations and runs the right factor of a product first. -/
theorem exists_log_sub_A
    (φ : Braid.BraidGroup n →*
      FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (basePoint n))
    (hφ : ∀ i, φ (Braid.BraidGroup.σ i) = rotation n i) {s t : Fin n} (hst : s ≠ t)
    (γ : Path (ofDisc n (Braid.stdConf n 1)) (ofDisc n (Braid.stdConf n 1)))
    (hγ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (γ.map UnorderedConfigurationSpace.continuous_mk)) = φ (Braid.PureBraidGroup.A s t))
    {k l : Fin n} (hkl : k ≠ l) :
    ∃ L : C(I, ℂ), (∀ u, exp (L u) = (γ u).1 k - (γ u).1 l) ∧
      L 1 - L 0 =
        if (k = s ∧ l = t) ∨ (k = t ∧ l = s) then 2 * Real.pi * Complex.I else 0 := by
  wlog h : s < t generalizing s t
  · have := this (Ne.symm hst) (by rwa [Braid.PureBraidGroup.A_symm])
      (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hst))
    simpa only [or_comm] using this
  have e : φ = toLoops n := PresentedGroup.ext fun i => (hφ i).trans (toLoops_σ i).symm
  obtain ⟨u, hu, h1, h2⟩ := exists_conj_eq_A h
  refine exists_log_sub_of_conj_perm h u⁻¹ ?_ ?_ γ (hγ.trans ?_) hkl
  · rw [map_inv]
    exact congrArg Fin.val (Equiv.Perm.inv_eq_iff_eq.2 h1.symm)
  · rw [map_inv]
    exact congrArg Fin.val (Equiv.Perm.inv_eq_iff_eq.2 h2.symm)
  · simp only [e, hu, map_mul, pow_two, map_inv, inv_inv, toLoops_σ]
    rfl

/-- Under a homomorphism into the opposite group that takes the generators to the rotations,
every braid gives the element of a braid with the inverse permutation. -/
theorem exists_toLoops_eq_unop
    (φ : Braid.BraidGroup n →*
      (FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (basePoint n))ᵐᵒᵖ)
    (hφ : ∀ i, φ (Braid.BraidGroup.σ i) = MulOpposite.op (rotation n i))
    (x : Braid.BraidGroup n) :
    ∃ b, toLoops n b = (φ x).unop ∧
      Braid.BraidGroup.toPerm n b = (Braid.BraidGroup.toPerm n x)⁻¹ := by
  obtain ⟨w, rfl⟩ : ∃ w, Braid.BraidGroup.mk n w = x := PresentedGroup.mk_surjective _ x
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨1, by simp, by simp⟩
  | of i =>
    refine ⟨Braid.BraidGroup.σ i, ?_, ?_⟩
    · rw [toLoops_σ]
      exact (congrArg MulOpposite.unop (hφ i)).symm
    · change _ = (Braid.BraidGroup.toPerm n (Braid.BraidGroup.σ i))⁻¹
      rw [Braid.BraidGroup.toPerm_σ, Braid.BraidGroup.adjSwap, Equiv.swap_inv]
  | inv_of i h =>
    obtain ⟨b, h1, h2⟩ := h
    refine ⟨b⁻¹, ?_, ?_⟩
    · rw [map_inv, h1, map_inv, map_inv, MulOpposite.unop_inv]
    · rw [map_inv, h2, map_inv, map_inv]
  | mul v w hv hw =>
    obtain ⟨b, h1, h2⟩ := hv
    obtain ⟨c, h3, h4⟩ := hw
    refine ⟨c * b, ?_, ?_⟩
    · rw [map_mul, h1, h3, map_mul, map_mul, MulOpposite.unop_mul]
    · rw [map_mul, h2, h4, map_mul, map_mul, mul_inv_rev]

/-- **The winding numbers of `A s t`**, for a homomorphism that takes the generators to the
rotations and runs the left factor of a product first. -/
theorem exists_log_sub_A_op
    (φ : Braid.BraidGroup n →*
      (FundamentalGroup (UnorderedConfigurationSpace (Fin n) ℂ) (basePoint n))ᵐᵒᵖ)
    (hφ : ∀ i, φ (Braid.BraidGroup.σ i) = MulOpposite.op (rotation n i)) {s t : Fin n}
    (hst : s ≠ t)
    (γ : Path (ofDisc n (Braid.stdConf n 1)) (ofDisc n (Braid.stdConf n 1)))
    (hγ : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (γ.map UnorderedConfigurationSpace.continuous_mk)) =
      (φ (Braid.PureBraidGroup.A s t)).unop)
    {k l : Fin n} (hkl : k ≠ l) :
    ∃ L : C(I, ℂ), (∀ u, exp (L u) = (γ u).1 k - (γ u).1 l) ∧
      L 1 - L 0 =
        if (k = s ∧ l = t) ∨ (k = t ∧ l = s) then 2 * Real.pi * Complex.I else 0 := by
  wlog h : s < t generalizing s t
  · have := this (Ne.symm hst) (by rwa [Braid.PureBraidGroup.A_symm])
      (lt_of_le_of_ne (not_lt.1 h) (Ne.symm hst))
    simpa only [or_comm] using this
  obtain ⟨u, hu, h1, h2⟩ := exists_conj_eq_A h
  obtain ⟨b, hb, hπ⟩ := exists_toLoops_eq_unop φ hφ u
  refine exists_log_sub_of_conj_perm h b ?_ ?_ γ (hγ.trans ?_) hkl
  · rw [hπ]
    exact congrArg Fin.val (Equiv.Perm.inv_eq_iff_eq.2 h1.symm)
  · rw [hπ]
    exact congrArg Fin.val (Equiv.Perm.inv_eq_iff_eq.2 h2.symm)
  · rw [hu, pow_two, map_mul, map_mul, map_mul, map_inv, hφ, hb]
    simp only [MulOpposite.unop_mul, MulOpposite.unop_inv, MulOpposite.unop_op, mul_assoc]
    rfl

end ConfigurationSpace
