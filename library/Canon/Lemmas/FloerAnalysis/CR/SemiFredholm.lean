/-
Semi-Fredholm operators between Banach spaces and the stability of the Fredholm index.
-/
import Mathlib.Algebra.Module.LinearMap.Index
import Mathlib.Analysis.LocallyConvex.HahnBanach
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic

/-!
# Semi-Fredholm operators and stability of the index

For Banach spaces over `ℝ` or `ℂ` we use semi-Fredholm for a bounded operator with finite
dimensional kernel and closed range.

## Main results

* `FloerAnalysis.semiFredholm_of_norm_le`: an estimate by the operator and a compact one gives a
  finite dimensional kernel and a closed range.
* `FloerAnalysis.eventually_isFredholm_index_eq`: operators near a Fredholm one are Fredholm of
  the same index.
* `FloerAnalysis.isFredholm_index_eq_of_preconnected`: in a continuous family of semi-Fredholm
  operators over a preconnected space, one Fredholm member makes all of them Fredholm, of the
  same index.
* `FloerAnalysis.isFredholm_add_compact`: compact perturbations keep Fredholm operators and
  their index.
-/

open Filter Topology Metric Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FloerAnalysis

variable {𝕜 X Y Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  [NormedAddCommGroup Z] [NormedSpace 𝕜 Z]

/-- A bounded sequence with convergent image under `D` has a convergent subsequence, when the norm
is bounded by `D` and a compact operator. -/
theorem exists_tendsto_subseq_of_norm_le {D : X →L[𝕜] Y} {K : X →L[𝕜] Z}
    (hK : IsCompactOperator K) {C : ℝ} (h : ∀ x, ‖x‖ ≤ C * (‖D x‖ + ‖K x‖))
    {x : ℕ → X} {R : ℝ} (hx : ∀ n, ‖x n‖ ≤ R) {y : Y}
    (hy : Tendsto (fun n => D (x n)) atTop (𝓝 y)) :
    ∃ (φ : ℕ → ℕ) (a : X), StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 a) := by
  obtain ⟨S, hS, hKS⟩ := hK.image_closedBall_subset_compact R
  obtain ⟨z, -, φ, hφ, hz⟩ := hS.tendsto_subseq (x := fun n => K (x n))
    fun n => hKS ⟨x n, mem_closedBall_zero_iff.2 (hx n), rfl⟩
  set b : X → Y × Z := fun u => (D u, K u) with hb
  have hc : CauchySeq fun n => b (x (φ n)) :=
    ((hy.comp hφ.tendsto_atTop).prodMk_nhds hz).cauchySeq
  have hlow : ∀ u v, dist u v ≤ 2 * |C| * dist (b u) (b v) := by
    intro u v
    have h1 : ‖D (u - v)‖ ≤ dist (b u) (b v) := by
      rw [map_sub, ← dist_eq_norm, hb, Prod.dist_eq]; exact le_max_left _ _
    have h2 : ‖K (u - v)‖ ≤ dist (b u) (b v) := by
      rw [map_sub, ← dist_eq_norm, hb, Prod.dist_eq]; exact le_max_right _ _
    rw [dist_eq_norm]
    refine (h _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_)
    nlinarith [abs_nonneg C]
  have hcx : CauchySeq fun n => x (φ n) := by
    rw [Metric.cauchySeq_iff] at hc ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε / (2 * |C| + 1)) (by positivity)
    refine ⟨N, fun m hm n hn => (hlow _ _).trans_lt ?_⟩
    have := hN m hm n hn
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [abs_nonneg C, dist_nonneg (x := b (x (φ m))) (y := b (x (φ n)))]
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcx
  exact ⟨φ, a, hφ, ha⟩

omit [CompleteSpace X] in
/-- A finite dimensional subspace of a Banach space has a closed complement. -/
theorem exists_isClosed_isCompl (p : Submodule 𝕜 X) [FiniteDimensional 𝕜 p] :
    ∃ q : Submodule 𝕜 X, IsClosed (q : Set X) ∧ IsCompl p q :=
  (Submodule.ClosedComplemented.of_finiteDimensional p).exists_isClosed_isCompl

/-- An estimate of the norm by `D` and a compact operator gives a finite dimensional kernel and a
closed range. -/
theorem semiFredholm_of_norm_le [CompleteSpace Y] (D : X →L[𝕜] Y) (K : X →L[𝕜] Z)
    (hK : IsCompactOperator K) {C : ℝ} (h : ∀ x, ‖x‖ ≤ C * (‖D x‖ + ‖K x‖)) :
    FiniteDimensional 𝕜 D.ker ∧ IsClosed (D.range : Set Y) := by
  have hfin : FiniteDimensional 𝕜 D.ker := by
    refine .of_isCompact_closedBall₀ 𝕜 zero_lt_one (IsSeqCompact.isCompact fun x hx => ?_)
    obtain ⟨φ, a, hφ, ha⟩ := exists_tendsto_subseq_of_norm_le hK h
      (x := fun n => (x n : X)) (fun n => mem_closedBall_zero_iff.1 (hx n))
      (y := 0) (by
        have : (fun n => D (x n : X)) = fun _ => (0 : Y) := funext fun n => (x n).2
        rw [this]; exact tendsto_const_nhds)
    have hmem : a ∈ D.ker := D.isClosed_ker.mem_of_tendsto ha
      (Eventually.of_forall fun n => (x (φ n)).2)
    refine ⟨⟨a, hmem⟩, ?_, φ, hφ, tendsto_subtype_rng.2 ha⟩
    exact mem_closedBall_zero_iff.2 (le_of_tendsto ha.norm
      (Eventually.of_forall fun n => mem_closedBall_zero_iff.1 (hx (φ n))))
  refine ⟨hfin, ?_⟩
  obtain ⟨X₁, hX₁, hc⟩ := exists_isClosed_isCompl D.ker
  have : CompleteSpace X₁ := hX₁.completeSpace_coe
  obtain ⟨c, hbd⟩ : ∃ c : ℕ, ∀ x ∈ X₁, ‖x‖ ≤ c * ‖D x‖ := by
    by_contra hne
    push Not at hne
    choose x hxm hx using hne
    have hpos : ∀ n, 0 < ‖x n‖ := fun n => lt_of_le_of_lt (by positivity) (hx n)
    set w : ℕ → X := fun n => ((‖x n‖⁻¹ : ℝ) : 𝕜) • x n with hw
    have hw1 : ∀ n, ‖w n‖ = 1 := fun n => by
      simp [hw, norm_smul, (hpos n).ne']
    have hDw : Tendsto (fun n => D (w n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun n hn => ?_)
        tendsto_one_div_atTop_nhds_zero_nat
      have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have := hx n
      rw [hw, map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 (hpos n)),
        le_div_iff₀ hn', mul_assoc, mul_comm ‖D (x n)‖, inv_mul_le_iff₀ (hpos n)]
      linarith
    obtain ⟨φ, a, hφ, ha⟩ :=
      exists_tendsto_subseq_of_norm_le hK h (R := 1) (fun n => (hw1 n).le) hDw
    have haX : a ∈ X₁ := hX₁.mem_of_tendsto ha
      (Eventually.of_forall fun n => X₁.smul_mem _ (hxm _))
    have haK : a ∈ D.ker :=
      tendsto_nhds_unique ((D.continuous.tendsto a).comp ha) (hDw.comp hφ.tendsto_atTop)
    have ha0 : a = 0 := (Submodule.disjoint_def.1 hc.disjoint) a haK haX
    have hn1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 ‖a‖) := by
      simpa [Function.comp_def, hw1] using ha.norm
    rw [ha0, norm_zero] at hn1
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hn1)
  have hal : AntilipschitzWith c (D.comp X₁.subtypeL) :=
    AddMonoidHomClass.antilipschitz_of_bound _ fun x => by simpa using hbd x x.2
  have hcl := hal.isClosed_range (D.comp X₁.subtypeL).uniformContinuous
  convert hcl using 1
  ext y
  refine ⟨?_, fun ⟨x, hx⟩ => ⟨x, hx⟩⟩
  rintro ⟨x, rfl⟩
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := x))
  have ha0 : D a = 0 := ha
  exact ⟨⟨b, hb⟩, by simp [← hab, ha0]⟩

/-- A semi-Fredholm operator with finite dimensional cokernel is Fredholm. -/
theorem isFredholm_of_semiFredholm {D : X →L[𝕜] Y} [CompleteSpace Y]
    (hker : FiniteDimensional 𝕜 D.ker) (hclosed : IsClosed (D.range : Set Y))
    (hcoker : FiniteDimensional 𝕜 (Y ⧸ D.range)) : IsFredholm D := by
  obtain ⟨X₁, hX₁, hc⟩ := exists_isClosed_isCompl D.ker
  have : CompleteSpace X₁ := hX₁.completeSpace_coe
  have : CompleteSpace D.range := hclosed.completeSpace_coe
  have : D.range.CoFG := hcoker
  have : X₁.CoFG := ((Submodule.quotientEquivOfIsCompl _ _ hc.symm).symm.finiteDimensional)
  refine IsFredholm.of_isInvertible_restrict hX₁ hclosed
    (fun x _ => ⟨x, rfl⟩) ?_
  set r : X₁ →L[𝕜] D.range := D.restrict fun x _ => (⟨x, rfl⟩ : D x ∈ D.range) with hr
  have hinj : r.ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun x hx => Subtype.ext ?_
    exact (Submodule.disjoint_def.1 hc.disjoint) x (congrArg Subtype.val hx) x.2
  have hsurj : r.range = ⊤ := by
    refine LinearMap.range_eq_top.2 ?_
    rintro ⟨_, x, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := x))
    have ha0 : D a = 0 := ha
    refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
    show D b = D x
    rw [← hab, map_add, ha0, zero_add]
  exact ⟨.ofBijective r hinj hsurj, ContinuousLinearEquiv.coe_ofBijective r hinj hsurj⟩

omit [CompleteSpace X] in
/-- The index of an operator injective on a subspace of finite codimension. -/
theorem finrank_quotient_range_comp_subtype (X₁ : Submodule 𝕜 X) [FiniteDimensional 𝕜 (X ⧸ X₁)]
    (v : X →L[𝕜] Y) (hinj : Function.Injective (v.comp X₁.subtypeL))
    [FiniteDimensional 𝕜 v.ker] [FiniteDimensional 𝕜 (Y ⧸ v.range)] :
    (finrank 𝕜 (Y ⧸ (v.comp X₁.subtypeL).range) : ℤ) =
      finrank 𝕜 (X ⧸ X₁) - v.toLinearMap.index := by
  have : FiniteDimensional 𝕜 X₁.subtype.ker := by rw [Submodule.ker_subtype]; infer_instance
  have : FiniteDimensional 𝕜 (X ⧸ X₁.subtype.range) :=
    (Submodule.quotEquivOfEq _ _ X₁.range_subtype).symm.finiteDimensional
  have e := LinearMap.index_comp (f := X₁.subtype) v.toLinearMap
  have h1 : X₁.subtype.index = - (finrank 𝕜 (X ⧸ X₁) : ℤ) := by
    rw [LinearMap.index_of_injective X₁.injective_subtype,
      (Submodule.quotEquivOfEq _ _ X₁.range_subtype).finrank_eq]
  have h2 : (v.toLinearMap ∘ₗ X₁.subtype).index
      = - (finrank 𝕜 (Y ⧸ (v.comp X₁.subtypeL).range) : ℤ) :=
    LinearMap.index_of_injective hinj
  omega

variable [CompleteSpace Y]

/-- An injective operator with closed range that is the limit of operators whose ranges have
codimension at most `m` has range of codimension at most `m`. -/
theorem finrank_quotient_range_le_of_frequently {u : X →L[𝕜] Y} (hu : Function.Injective u)
    (hclosed : IsClosed (u.range : Set Y)) {m : ℕ}
    (h : ∃ᶠ v in 𝓝 u, FiniteDimensional 𝕜 (Y ⧸ v.range) ∧ finrank 𝕜 (Y ⧸ v.range) ≤ m) :
    FiniteDimensional 𝕜 (Y ⧸ u.range) ∧ finrank 𝕜 (Y ⧸ u.range) ≤ m := by
  by_contra hne
  have hlin : ∃ g : (Fin (m + 1) → 𝕜) →ₗ[𝕜] Y ⧸ u.range, Function.Injective g := by
    have : (↑(m + 1) : Cardinal) ≤ Module.rank 𝕜 (Y ⧸ u.range) := by
      by_cases hf : FiniteDimensional 𝕜 (Y ⧸ u.range)
      · rw [← finrank_eq_rank]
        exact_mod_cast Nat.succ_le_of_lt (not_le.1 fun hle => hne ⟨hf, hle⟩)
      · exact (Cardinal.natCast_lt_aleph0.le).trans
          (not_lt.1 fun hlt => hf (Module.rank_lt_aleph0_iff.1 hlt))
    obtain ⟨f, hf⟩ := exists_linearIndependent_of_le_rank this
    exact ⟨Fintype.linearCombination 𝕜 f, hf.fintypeLinearCombination_injective⟩
  obtain ⟨g, hg⟩ := hlin
  -- lift the independent classes to `Y`
  choose f hf using fun i : Fin (m + 1) => u.range.mkQ_surjective (g (Pi.single i 1))
  set L : (Fin (m + 1) → 𝕜) →L[𝕜] Y := (Fintype.linearCombination 𝕜 f).toContinuousLinearMap
    with hL
  have hLg : ∀ a, u.range.mkQ (L a) = g a := by
    have : u.range.mkQ ∘ₗ (L : (Fin (m + 1) → 𝕜) →ₗ[𝕜] Y) = g := by
      refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
      simp [hL, hf]
    exact fun a => congr($this a)
  set Φ : (X →L[𝕜] Y) → (X × (Fin (m + 1) → 𝕜) →L[𝕜] Y) := fun v => v.coprod L with hΦ
  have hinjΦ : Function.Injective (Φ u) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have hp' : u p.1 + L p.2 = 0 := hp
    have hga : g p.2 = 0 := by
      have hmem : L p.2 ∈ u.range := ⟨-p.1, by simp [eq_neg_of_add_eq_zero_right hp']⟩
      rw [← hLg, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 hmem]
    have h2 : p.2 = 0 := (injective_iff_map_eq_zero g).1 hg _ hga
    rw [h2, map_zero, add_zero] at hp'
    exact Prod.ext ((injective_iff_map_eq_zero u).1 hu _ hp') h2
  have hclΦ : IsClosed (Set.range (Φ u)) := by
    have e : Set.range (Φ u) = ((u.range ⊔ L.range : Submodule 𝕜 Y) : Set Y) := by
      exact (LinearMap.coe_range (Φ u).toLinearMap).symm.trans
        (congrArg _ (LinearMap.range_coprod _ _))
    rw [e]
    exact u.range.isClosed_sup_finiteDimensional _ hclosed
  obtain ⟨K, hK⟩ := (Φ u).antilipschitz_of_injective_of_isClosed_range hinjΦ hclΦ
  obtain ⟨v, ⟨hvfin, hvm⟩, hv⟩ := (h.and_eventually
    (Metric.ball_mem_nhds u (show (0 : ℝ) < 1 / (K + 1) by positivity))).exists
  have hinjv : Function.Injective (Φ v) := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have h1 : ‖p‖ ≤ K * ‖Φ u p‖ := by simpa using hK.le_mul_dist p 0
    have h2 : Φ u p = (u - v) p.1 := by
      have hp' : v p.1 + L p.2 = 0 := hp
      simp only [hΦ, ContinuousLinearMap.coprod_apply, sub_apply]
      rw [eq_neg_of_add_eq_zero_right hp']; abel
    have h3 : ‖Φ u p‖ ≤ 1 / (K + 1) * ‖p‖ := by
      rw [h2]
      refine ((u - v).le_opNorm _).trans (mul_le_mul ?_ (norm_fst_le p) (norm_nonneg _) (by positivity))
      rw [← dist_eq_norm, dist_comm]; exact hv.le
    have h4 : ‖p‖ * (K + 1) ≤ K * ‖p‖ := by
      have := h1.trans (mul_le_mul_of_nonneg_left h3 K.2)
      rw [← mul_assoc, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
      exact this
    exact norm_eq_zero.1 (le_antisymm (by nlinarith) (norm_nonneg p))
  have hrk : m + 1 ≤ finrank 𝕜 (Y ⧸ v.range) := by
    have hi : Function.Injective (v.range.mkQ ∘ₗ (L : (Fin (m + 1) → 𝕜) →ₗ[𝕜] Y)) := by
      refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
      obtain ⟨x, hx⟩ := (Submodule.Quotient.mk_eq_zero _).1 ha
      have hxa : Φ v (-x, a) = Φ v 0 := by
        have hx' : v x = L a := hx
        simp [hΦ, hx']
      simpa using congrArg Prod.snd (hinjv hxa)
    simpa using LinearMap.finrank_le_finrank_of_injective hi
  exact hvm.not_gt (Nat.lt_of_succ_le hrk)

/-- Operators near an injective operator whose range has finite codimension are injective, with
closed range of the same codimension. -/
theorem eventually_injective_finrank_quotient_eq {u : X →L[𝕜] Y} (hu : Function.Injective u)
    [FiniteDimensional 𝕜 (Y ⧸ u.range)] :
    ∀ᶠ v : X →L[𝕜] Y in 𝓝 u, Function.Injective v ∧ IsClosed (v.range : Set Y) ∧
      FiniteDimensional 𝕜 (Y ⧸ v.range) ∧
      finrank 𝕜 (Y ⧸ v.range) = finrank 𝕜 (Y ⧸ u.range) := by
  obtain ⟨Y₀, hY₀⟩ := u.range.exists_isCompl
  have : FiniteDimensional 𝕜 Y₀ :=
    (Submodule.quotientEquivOfIsCompl _ _ hY₀).finiteDimensional
  have : CompleteSpace Y₀ := FiniteDimensional.complete 𝕜 Y₀
  set Φ : (X →L[𝕜] Y) → (X × Y₀ →L[𝕜] Y) := fun v => v.coprod Y₀.subtypeL with hΦ
  have hker : (Φ u).ker = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun p hp => ?_
    have hp' : u p.1 + p.2 = 0 := hp
    have h2 : (p.2 : Y) = 0 :=
      (Submodule.disjoint_def.1 hY₀.disjoint) _
        ⟨-p.1, by simp [eq_neg_of_add_eq_zero_right hp']⟩ p.2.2
    rw [h2, add_zero] at hp'
    exact Prod.ext ((injective_iff_map_eq_zero u).1 hu _ hp') (Subtype.ext h2)
  have hrange : (Φ u).range = ⊤ :=
    (LinearMap.range_coprod _ _).trans (by simpa using hY₀.sup_eq_top)
  have hcont : Tendsto Φ (𝓝 u) (𝓝 (Φ u)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun v => norm_nonneg _) (fun v => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_id (x := 𝓝 u))))
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p => ?_
    have : (Φ v - Φ u) p = (v - u) p.1 := by simp [hΦ]
    rw [this]
    exact ((v - u).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le p) (norm_nonneg _))
  have hiso := (ContinuousLinearEquiv.ofBijective (Φ u) hker hrange).nhds
  rw [ContinuousLinearEquiv.coe_ofBijective] at hiso
  filter_upwards [hcont hiso] with v ⟨e, he⟩
  have hev : ∀ p, e p = v p.1 + p.2 := fun p => congr($he p)
  have hvinj : Function.Injective v := fun a b hab =>
    congrArg Prod.fst (e.injective (show e (a, 0) = e (b, 0) by simp [hev, hab]))
  have hc : IsCompl v.range Y₀ := by
    refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun y => ?_)⟩
    · rintro _ ⟨x, rfl⟩ hx
      have h0 : e (x, -⟨v x, hx⟩) = e 0 := by simp [hev]
      have hx0 : x = 0 := congrArg Prod.fst (e.injective h0)
      simp [hx0]
    · obtain ⟨p, rfl⟩ := e.surjective y
      rw [hev]
      exact add_mem (Submodule.mem_sup_left ⟨p.1, rfl⟩) (Submodule.mem_sup_right p.2.2)
  have hfin : FiniteDimensional 𝕜 (Y ⧸ v.range) :=
    (Submodule.quotientEquivOfIsCompl _ _ hc).symm.finiteDimensional
  refine ⟨hvinj, ?_, hfin, ?_⟩
  · have hp : AntilipschitzWith ‖(e.symm : Y →L[𝕜] X × Y₀)‖₊ v :=
      AntilipschitzWith.of_le_mul_dist fun a b => by
        have h1 := e.antilipschitz.le_mul_dist (a, 0) (b, 0)
        simpa [hev, Prod.dist_eq] using h1
    exact hp.isClosed_range v.uniformContinuous
  · rw [(Submodule.quotientEquivOfIsCompl _ _ hc).finrank_eq,
      (Submodule.quotientEquivOfIsCompl _ _ hY₀).finrank_eq]

omit [CompleteSpace X] [CompleteSpace Y] in
/-- A closed subspace on which `u` is injective, with everything needed to compare the index. -/
theorem exists_restriction (u : X →L[𝕜] Y) [FiniteDimensional 𝕜 u.ker]
    (hclosed : IsClosed (u.range : Set Y)) :
    ∃ X₁ : Submodule 𝕜 X, IsClosed (X₁ : Set X) ∧ FiniteDimensional 𝕜 (X ⧸ X₁) ∧
      Function.Injective (u.comp X₁.subtypeL) ∧ (u.comp X₁.subtypeL).range = u.range ∧
      IsClosed ((u.comp X₁.subtypeL).range : Set Y) := by
  obtain ⟨X₁, hX₁, hc⟩ := exists_isClosed_isCompl u.ker
  have hr : (u.comp X₁.subtypeL).range = u.range := by
    refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := x))
    have ha0 : u a = 0 := ha
    exact ⟨⟨b, hb⟩, by simp [← hab, ha0]⟩
  refine ⟨X₁, hX₁, (Submodule.quotientEquivOfIsCompl _ _ hc.symm).symm.finiteDimensional, ?_,
    hr, hr ▸ hclosed⟩
  exact (injective_iff_map_eq_zero _).2 fun x hx =>
    Subtype.ext ((Submodule.disjoint_def.1 hc.disjoint) x hx x.2)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Restricting operators to a subspace is continuous. -/
theorem tendsto_comp_subtypeL (X₁ : Submodule 𝕜 X) (u : X →L[𝕜] Y) :
    Tendsto (fun v : X →L[𝕜] Y => v.comp X₁.subtypeL) (𝓝 u) (𝓝 (u.comp X₁.subtypeL)) :=
  ((ContinuousLinearMap.compL 𝕜 X₁ X Y).flip X₁.subtypeL).continuous.tendsto u

omit [CompleteSpace X] [CompleteSpace Y] in
/-- An operator injective on a subspace of finite codimension has finite dimensional kernel. -/
theorem finiteDimensional_ker_of_injective_restriction (X₁ : Submodule 𝕜 X)
    [FiniteDimensional 𝕜 (X ⧸ X₁)] {v : X →L[𝕜] Y}
    (hinj : Function.Injective (v.comp X₁.subtypeL)) : FiniteDimensional 𝕜 v.ker := by
  refine Module.Finite.of_injective (X₁.mkQ ∘ₗ v.ker.subtype)
    ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
  have hxX : (x : X) ∈ X₁ := (Submodule.Quotient.mk_eq_zero _).1 hx
  have h0 : v.comp X₁.subtypeL ⟨x, hxX⟩ = 0 := x.2
  exact Subtype.ext ((congrArg Subtype.val ((injective_iff_map_eq_zero _).1 hinj _ h0) :))

/-- Operators near a Fredholm operator are Fredholm of the same index. -/
theorem eventually_isFredholm_index_eq {u : X →L[𝕜] Y} (hu : IsFredholm u) :
    ∀ᶠ v in 𝓝 u, IsFredholm v ∧ v.toLinearMap.index = u.toLinearMap.index := by
  have := hu.finite_ker
  have hucoker : FiniteDimensional 𝕜 (Y ⧸ u.range) := hu.finite_coker
  obtain ⟨X₁, hX₁, hfin, hinj, hr, hclosed⟩ := exists_restriction u hu.isClosed_range
  have : CompleteSpace X₁ := hX₁.completeSpace_coe
  have : FiniteDimensional 𝕜 (Y ⧸ (u.comp X₁.subtypeL).range) :=
    (Submodule.quotEquivOfEq _ _ hr.symm).finiteDimensional
  filter_upwards [(tendsto_comp_subtypeL X₁ u).eventually
    (eventually_injective_finrank_quotient_eq hinj)] with v ⟨hvinj, hvcl, hvfin, hveq⟩
  have : FiniteDimensional 𝕜 v.ker := finiteDimensional_ker_of_injective_restriction X₁ hvinj
  have : Module.Finite 𝕜 (Y ⧸ (v.toLinearMap ∘ₗ X₁.subtype).range) := hvfin
  have hvc : FiniteDimensional 𝕜 (Y ⧸ v.range) :=
    Module.Finite.of_surjective _
      (Submodule.factor_surjective (LinearMap.range_comp_le_range X₁.subtype v.toLinearMap))
  have e1 := finrank_quotient_range_comp_subtype X₁ u hinj
  have e2 := finrank_quotient_range_comp_subtype X₁ v hvinj
  refine ⟨isFredholm_of_semiFredholm inferInstance ?_ hvc, by omega⟩
  exact Submodule.isClosed_mono_of_finiteDimensional_quotient hvcl
    (LinearMap.range_comp_le_range X₁.subtype v.toLinearMap)

/-- A semi-Fredholm limit of Fredholm operators of index `n` is Fredholm of index `n`. -/
theorem isFredholm_of_frequently {u : X →L[𝕜] Y} (hker : FiniteDimensional 𝕜 u.ker)
    (hcl : IsClosed (u.range : Set Y)) {n : ℤ}
    (h : ∃ᶠ v in 𝓝 u, IsFredholm v ∧ v.toLinearMap.index = n) :
    IsFredholm u ∧ u.toLinearMap.index = n := by
  suffices hu : IsFredholm u by
    refine ⟨hu, ?_⟩
    obtain ⟨v, ⟨-, hv⟩, -, hv'⟩ := (h.and_eventually (eventually_isFredholm_index_eq hu)).exists
    exact le_antisymm (hv'.ge.trans_eq hv) (hv.symm.trans_le hv'.le)
  obtain ⟨X₁, hX₁, hfin, hinj, hr, hclosed⟩ := exists_restriction u hcl
  have : CompleteSpace X₁ := hX₁.completeSpace_coe
  have hev : ∀ᶠ v in 𝓝 u, Function.Injective (v.comp X₁.subtypeL) := by
    obtain ⟨K, hK⟩ := (u.comp X₁.subtypeL).antilipschitz_of_injective_of_isClosed_range hinj
      hclosed
    filter_upwards [Metric.ball_mem_nhds u (show (0 : ℝ) < 1 / (K + 1) by positivity)] with v hv
    refine (injective_iff_map_eq_zero _).2 fun x hx => norm_eq_zero.1 ?_
    have h1 : ‖x‖ ≤ K * ‖(u - v) x‖ := by
      have h0 := hK.le_mul_dist x 0
      have hx' : v x = 0 := hx
      simpa [hx'] using h0
    have h2 : ‖(u - v) x‖ ≤ 1 / (K + 1) * ‖x‖ := ((u - v).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (by rw [← dist_eq_norm, dist_comm]; exact hv.le) (norm_nonneg _))
    have h4 : ‖x‖ * (K + 1) ≤ K * ‖x‖ := by
      have := h1.trans (mul_le_mul_of_nonneg_left h2 K.2)
      rw [← mul_assoc, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
      exact this
    exact le_antisymm (by nlinarith) (norm_nonneg x)
  have hfreq : ∃ᶠ v in 𝓝 u, FiniteDimensional 𝕜 (Y ⧸ (v.comp X₁.subtypeL).range) ∧
      finrank 𝕜 (Y ⧸ (v.comp X₁.subtypeL).range) ≤ ((finrank 𝕜 (X ⧸ X₁) : ℤ) - n).toNat := by
    refine (h.and_eventually hev).mono fun v ⟨⟨hv, hvn⟩, hvinj⟩ => ?_
    have := hv.finite_ker
    have : FiniteDimensional 𝕜 (Y ⧸ v.range) := hv.finite_coker
    have : FiniteDimensional 𝕜 X₁.subtype.ker := by rw [Submodule.ker_subtype]; infer_instance
    have : FiniteDimensional 𝕜 (X ⧸ X₁.subtype.range) :=
      (Submodule.quotEquivOfEq _ _ X₁.range_subtype).symm.finiteDimensional
    refine ⟨?_, ?_⟩
    · show FiniteDimensional 𝕜 (Y ⧸ (v.toLinearMap ∘ₗ X₁.subtype).range)
      rw [LinearMap.range_comp]
      infer_instance
    · have e := finrank_quotient_range_comp_subtype X₁ v hvinj
      omega
  obtain ⟨hf, -⟩ := finrank_quotient_range_le_of_frequently hinj hclosed
    ((tendsto_comp_subtypeL X₁ u).frequently hfreq)
  exact isFredholm_of_semiFredholm hker hcl (Submodule.quotEquivOfEq _ _ hr).finiteDimensional

/-- In a continuous family of semi-Fredholm operators over a preconnected space, one Fredholm
member makes all of them Fredholm, of the same index. -/
theorem isFredholm_index_eq_of_preconnected {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    {u : T → X →L[𝕜] Y} (hu : Continuous u)
    (hs : ∀ t, FiniteDimensional 𝕜 (u t).ker ∧ IsClosed ((u t).range : Set Y))
    {t₀ : T} (h₀ : IsFredholm (u t₀)) (t : T) :
    IsFredholm (u t) ∧ (u t).toLinearMap.index = (u t₀).toLinearMap.index := by
  set S : Set T := {t | IsFredholm (u t) ∧ (u t).toLinearMap.index = (u t₀).toLinearMap.index}
  have hopen : IsOpen S := isOpen_iff_mem_nhds.2 fun a ⟨ha, hai⟩ =>
    ((hu.tendsto a).eventually (eventually_isFredholm_index_eq ha)).mono
      fun b ⟨hb, hbi⟩ => ⟨hb, hbi.trans hai⟩
  have hclosed : IsClosed S := isClosed_iff_frequently.2 fun a ha =>
    isFredholm_of_frequently (hs a).1 (hs a).2 ((hu.tendsto a).frequently ha)
  exact (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨t₀, h₀, rfl⟩).ge (Set.mem_univ t)

/-- A compact perturbation of a Fredholm operator is Fredholm, of the same index. -/
theorem isFredholm_add_compact {u K : X →L[𝕜] Y} (hu : IsFredholm u) (hK : IsCompactOperator K) :
    IsFredholm (u + K) ∧ (u + K).toLinearMap.index = u.toLinearMap.index := by
  have := hu.finite_ker
  obtain ⟨X₁, hT⟩ := (Submodule.ClosedComplemented.of_finiteDimensional u.ker).exists_isTopCompl
  have hc : IsCompl u.ker X₁ := hT.isCompl
  have hX₁ : IsClosed (X₁ : Set X) := hT.isClosed'
  set P : X →L[𝕜] u.ker := u.ker.projectionOntoL X₁ hT with hP
  have : CompleteSpace X₁ := hX₁.completeSpace_coe
  obtain ⟨c, hc'⟩ : ∃ c : NNReal, AntilipschitzWith c (u.comp X₁.subtypeL) := by
    refine (u.comp X₁.subtypeL).antilipschitz_of_injective_of_isClosed_range
      ((injective_iff_map_eq_zero _).2 fun x hx =>
        Subtype.ext ((Submodule.disjoint_def.1 hc.disjoint) x hx x.2)) ?_
    have e : Set.range (u.comp X₁.subtypeL) = (u.range : Set Y) := by
      refine Set.Subset.antisymm (by rintro _ ⟨x, rfl⟩; exact ⟨x, rfl⟩) ?_
      rintro _ ⟨x, rfl⟩
      obtain ⟨a, ha, b, hb, hab⟩ :=
        Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top (x := x))
      have ha0 : u a = 0 := ha
      exact ⟨⟨b, hb⟩, by simp [← hab, ha0]⟩
    rw [e]; exact hu.isClosed_range
  have hest : ∀ x, ‖x‖ ≤ (c + 1) * (‖u x‖ + ‖P x‖) := by
    intro x
    have hmem : x - P x ∈ X₁ := by
      rw [← Submodule.projectionOntoL_apply_eq_zero_iff hT]
      rw [map_sub, hP, Submodule.projectionOntoL_apply_left, sub_self]
    have h1 : ‖x - P x‖ ≤ c * ‖u (x - P x)‖ := by
      simpa using hc'.le_mul_dist ⟨_, hmem⟩ 0
    have h2 : u (x - P x) = u x := by
      have : u (P x : X) = 0 := (P x).2
      simp [this]
    rw [h2] at h1
    have h3 := norm_add_le (x - (P x : X)) (P x : X)
    rw [sub_add_cancel] at h3
    rw [Submodule.coe_norm (P x)]
    nlinarith [norm_nonneg (u x), mul_nonneg c.coe_nonneg (norm_nonneg ((P x : u.ker) : X))]
  have hPK : IsCompactOperator (P.prod K : X →L[𝕜] u.ker × Y) := by
    have : ProperSpace u.ker := FiniteDimensional.proper_rclike 𝕜 u.ker
    have h1 : IsCompactOperator (P : X → u.ker) :=
      isCompactOperator_of_locallyCompactSpace_dom P
    have h2 := (h1.clm_comp (ContinuousLinearMap.inl 𝕜 u.ker Y)).add
      (hK.clm_comp (ContinuousLinearMap.inr 𝕜 u.ker Y))
    have e : (⇑(P.prod K) : X → u.ker × Y) = (ContinuousLinearMap.inl 𝕜 u.ker Y) ∘ P +
        (ContinuousLinearMap.inr 𝕜 u.ker Y) ∘ K := funext fun x => by simp
    rw [e]; exact h2
  have hs : ∀ t : unitInterval, FiniteDimensional 𝕜 (u + ((t : ℝ) : 𝕜) • K).ker ∧
      IsClosed ((u + ((t : ℝ) : 𝕜) • K).range : Set Y) := by
    intro t
    refine semiFredholm_of_norm_le _ (P.prod K) hPK (C := 2 * ((c : ℝ) + 1)) fun x => ?_
    have h1 : ‖u x‖ ≤ ‖(u + ((t : ℝ) : 𝕜) • K) x‖ + ‖K x‖ := by
      have h0 : ‖((t : ℝ) : 𝕜) • K x‖ ≤ ‖K x‖ := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg t.2.1]
        exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
      have := norm_sub_le ((u + ((t : ℝ) : 𝕜) • K) x) (((t : ℝ) : 𝕜) • K x)
      simp only [add_apply, smul_apply, add_sub_cancel_right] at this
      simp only [add_apply, smul_apply]
      linarith
    have hA : ‖P x‖ ≤ ‖P.prod K x‖ := norm_fst_le (P x, K x)
    have hB : ‖K x‖ ≤ ‖P.prod K x‖ := norm_snd_le (P x, K x)
    have h5 := mul_le_mul_of_nonneg_left
      (show ‖u x‖ + ‖P x‖ ≤ 2 * (‖(u + ((t : ℝ) : 𝕜) • K) x‖ + ‖P.prod K x‖) by
        linarith [norm_nonneg ((u + ((t : ℝ) : 𝕜) • K) x)])
      (show (0 : ℝ) ≤ c + 1 by positivity)
    linarith [hest x]
  have hcont : Continuous fun t : unitInterval => u + ((t : ℝ) : 𝕜) • K := by fun_prop
  obtain ⟨h1, h2⟩ := isFredholm_index_eq_of_preconnected hcont hs (t₀ := 0)
    (by simpa using hu) 1
  exact ⟨by simpa using h1, by simpa using h2⟩

end FloerAnalysis
