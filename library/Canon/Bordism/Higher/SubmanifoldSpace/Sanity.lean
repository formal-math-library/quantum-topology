/-
Tests for the space of closed submanifolds.
-/
import Canon.Bordism.Higher.SubmanifoldSpace
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Separation.Basic

/-!
# Tests for the space of closed submanifolds

The open sets of the topology see the part of a submanifold in a compact set: meeting an open set
and missing a compact set are open conditions, and different submanifolds are separated, so that
the space is `T1`. Submanifolds may escape to the end of the open set and disappear: the points
`1/(m + 1)` of `(0, ∞)` tend to the empty submanifold, while the points `1 + 1/(m + 1)` do not.
The lines `{c} × (0, 1)` of the strip `ℝ × (0, 1)` depend continuously on `c`, although no
translation is uniformly small against a function that decays at the ends. Derivatives count:
the graphs of `t ↦ b sin (t / b ^ 2)` over `(0, 1)`, with `b = 1/(m + 2)`, approach the middle
line uniformly and do not tend to it.
-/

noncomputable section

namespace HigherBord

namespace SubmanifoldSpaceSanity

open Set Filter
open scoped ContDiff Topology

universe u

section General

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {d : ℕ}

/-- The inclusion is an embedding within every positive bound of itself, so that every basic
neighbourhood of `M` contains `M`. -/
theorem mem_basicNhd_self (M : ClosedSubmanifold U d) (K : Set E) (k : ℕ) {ε : M.1 → ℝ}
    (hε : ∀ x, 0 < ε x) : M ∈ M.basicNhd K k ε := by
  refine ⟨Subtype.val, ⟨Topology.IsEmbedding.subtypeVal, ?_, fun x => ?_⟩, fun x => ?_, by simp⟩
  · simpa using M.2.1
  · exact ⟨id, contDiff_id, Eventually.of_forall fun _ => rfl, fun v _ hv => by simpa using hv⟩
  · refine ⟨0, contDiff_const, Eventually.of_forall fun y => by simp, fun i _ => ?_⟩
    simpa [iteratedFDeriv_fun_zero] using hε x

/-- A set of submanifolds is open when it contains a basic neighbourhood around each member. -/
theorem isOpen_iff {s : Set (SubmanifoldSpace U d)} :
    IsOpen s ↔ ∀ M : ClosedSubmanifold U d, M ∈ s → ∃ (K : Set E) (k : ℕ) (ε : M.1 → ℝ),
      IsCompact K ∧ K ⊆ U ∧ Continuous ε ∧ (∀ x, 0 < ε x) ∧ M.basicNhd K k ε ⊆ s :=
  Iff.rfl

/-- Meeting an open set is an open condition. -/
theorem isOpen_setOf_meets [ProperSpace E] (hU : IsOpen U) {G : Set E} (hG : IsOpen G) :
    IsOpen {N : SubmanifoldSpace U d | (Subtype.val N ∩ G).Nonempty} := by
  rw [isOpen_iff]
  rintro M ⟨p, hpM, hpG⟩
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((hU.inter hG).mem_nhds ⟨M.2.1 hpM, hpG⟩)
  refine ⟨Metric.closedBall p ρ, 0, fun _ => ρ, isCompact_closedBall p ρ,
    hρsub.trans inter_subset_left, continuous_const, fun _ => hρ, ?_⟩
  rintro N ⟨j, -, hnear, hN⟩
  obtain ⟨g, -, hgj, hb⟩ := hnear ⟨p, hpM⟩
  have hjp : j ⟨p, hpM⟩ ∈ Metric.closedBall p ρ := by
    have h := hb 0 le_rfl
    rw [norm_iteratedFDeriv_zero, hgj.self_of_nhds] at h
    simpa [dist_eq_norm] using h.le
  have hmem : j ⟨p, hpM⟩ ∈ N.1 ∩ Metric.closedBall p ρ := hN ▸ ⟨mem_range_self _, hjp⟩
  exact ⟨_, hmem.1, (hρsub hjp).2⟩

/-- Missing a compact subset of `U` is an open condition. -/
theorem isOpen_setOf_misses {K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) :
    IsOpen {N : SubmanifoldSpace U d | Subtype.val N ∩ K = ∅} := by
  rw [isOpen_iff]
  intro M hM
  have hdisj : Disjoint K (closure M.1) := by
    rw [Set.disjoint_left]
    intro q hqK hq
    exact (Set.eq_empty_iff_forall_notMem.1 hM q) ⟨M.2.2.1 ⟨hq, hKU hqK⟩, hqK⟩
  obtain ⟨δ, hδ, hsep⟩ := hdisj.exists_thickenings hK isClosed_closure
  refine ⟨K, 0, fun _ => δ, hK, hKU, continuous_const, fun _ => hδ, ?_⟩
  rintro N ⟨j, -, hnear, hN⟩
  refine Set.eq_empty_iff_forall_notMem.2 fun q hq => ?_
  rw [hN] at hq
  obtain ⟨⟨x, rfl⟩, hxK⟩ := hq
  obtain ⟨g, -, hgj, hb⟩ := hnear x
  have h := hb 0 le_rfl
  rw [norm_iteratedFDeriv_zero, hgj.self_of_nhds, ← dist_eq_norm] at h
  exact Set.disjoint_left.1 hsep (Metric.self_subset_thickening hδ K hxK)
    (Metric.mem_thickening_iff.2 ⟨x, subset_closure x.2, h⟩)

/-- Two different submanifolds closed in an open set are separated by open sets: the space is
`T1`. -/
theorem t1Space [ProperSpace E] (hU : IsOpen U) : T1Space (SubmanifoldSpace U d) := by
  refine t1Space_iff_exists_open.2 fun M N hne => ?_
  by_cases hsub : Subtype.val M ⊆ Subtype.val N
  · obtain ⟨q, hqN, hqM⟩ := Set.not_subset.1 fun h => hne (Subtype.ext (hsub.antisymm h))
    refine ⟨_, isOpen_setOf_misses (d := d) isCompact_singleton
      (singleton_subset_iff.2 (N.2.1 hqN)), ?_, fun h => ?_⟩
    · exact Set.inter_singleton_eq_empty.2 hqM
    · exact Set.inter_singleton_eq_empty.1 h hqN
  · obtain ⟨p, hpM, hpN⟩ := Set.not_subset.1 hsub
    refine ⟨_, isOpen_setOf_meets hU (d := d) isClosed_closure.isOpen_compl,
      ⟨p, hpM, fun h => hpN (N.2.2.1 ⟨h, M.2.1 hpM⟩)⟩, ?_⟩
    rintro ⟨q, hqN, hq⟩
    exact hq (subset_closure hqN)

/-- A submanifold as a point of the space. -/
abbrev toSpace (M : ClosedSubmanifold U d) : SubmanifoldSpace U d := M

/-- The empty submanifold. -/
def emptySub (U : Set E) (d : ℕ) : ClosedSubmanifold U d :=
  ⟨∅, empty_subset _, by simp, fun _ h => h.elim⟩

end General

/-! ### Submanifolds escape to the end of the open set -/

theorem isSubmanifold_point (a : ℝ) : IsSubmanifold 0 ({a} : Set ℝ) := by
  rintro x rfl
  refine ⟨1, fun y _ => y - x, by simp, contDiff_pi.2 fun _ => contDiff_id.sub contDiff_const,
    fun z => ⟨z 0, ?_⟩, univ, isOpen_univ, trivial, ?_⟩
  · have h : HasFDerivAt (fun (y : ℝ) (_ : Fin 1) => y - x)
        (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℝ ℝ) x :=
      hasFDerivAt_pi.2 fun _ => (hasFDerivAt_id x).sub_const x
    rw [h.fderiv]
    funext i
    simp [Fin.fin_one_eq_zero i]
  · ext y
    simp [funext_iff, sub_eq_zero]

/-- The point `a` of `(0, ∞)`, as a submanifold of dimension `0`. -/
def point (a : ℝ) (ha : 0 < a) : ClosedSubmanifold (Ioi (0 : ℝ)) 0 :=
  ⟨{a}, singleton_subset_iff.2 ha, by simp, isSubmanifold_point a⟩

/-- The points `1/(m + 1)` of `(0, ∞)` tend to the empty submanifold. -/
theorem tendsto_escape : Tendsto
    (fun m : ℕ => toSpace (point (1 / (m + 1)) Nat.one_div_pos_of_nat))
    atTop (𝓝 (toSpace (emptySub (Ioi (0 : ℝ)) 0))) := by
  refine tendsto_nhds.2 fun s hs hmem => ?_
  obtain ⟨K, k, ε, hK, hKU, -, hε, hsub⟩ := isOpen_iff.1 hs _ hmem
  have hev : ∀ᶠ m : ℕ in atTop, (1 / (m + 1) : ℝ) ∉ K :=
    (tendsto_one_div_add_atTop_nhds_zero_nat).eventually
      (hK.isClosed.isOpen_compl.mem_nhds fun h0 => lt_irrefl (0 : ℝ) (hKU h0))
  filter_upwards [hev] with m hm
  refine hsub ⟨fun x => (x : ℝ), ?_, ?_, ?_⟩
  · have : IsEmpty ((emptySub (Ioi (0 : ℝ)) 0).1 : Set ℝ) := ⟨fun x => x.2.elim⟩
    exact ⟨Topology.IsEmbedding.subtypeVal, fun _ ⟨x, _⟩ => isEmptyElim x, isEmptyElim⟩
  · exact fun x => x.2.elim
  · simpa [toSpace, point, emptySub, Set.singleton_inter_eq_empty, one_div] using hm

/-- The points `1 + 1/(m + 1)` of `(0, ∞)` do not tend to the empty submanifold. -/
theorem not_tendsto_empty_inside : ¬ Tendsto
    (fun m : ℕ => toSpace (point (1 + 1 / (m + 1)) (by positivity)))
    atTop (𝓝 (toSpace (emptySub (Ioi (0 : ℝ)) 0))) := by
  intro h
  have hopen : IsOpen {N : SubmanifoldSpace (Ioi (0 : ℝ)) 0 | Subtype.val N ∩ Icc (1 : ℝ) 2 = ∅} :=
    isOpen_setOf_misses isCompact_Icc fun x hx => lt_of_lt_of_le one_pos hx.1
  obtain ⟨m, hm⟩ :=
    (h.eventually_mem (hopen.mem_nhds (Set.empty_inter _))).exists
  refine Set.eq_empty_iff_forall_notMem.1 hm (1 + 1 / (m + 1)) ⟨rfl, ?_, ?_⟩
  · have : (0 : ℝ) ≤ 1 / (m + 1) := by positivity
    linarith
  · have : (1 : ℝ) / (m + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [m.cast_nonneg (α := ℝ)]
    linarith

/-! ### Graphs over the unit interval -/

/-- The strip `ℝ × (0, 1)`. -/
def strip : Set (ℝ × ℝ) := Prod.snd ⁻¹' Ioo 0 1

theorem isSubmanifold_graph {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    IsSubmanifold 1 {p : ℝ × ℝ | p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 = f p.2} := by
  intro p hp
  refine ⟨1, fun q _ => q.1 - f q.2, by simp, ?_, fun z => ⟨(z 0, 0), ?_⟩,
    Prod.snd ⁻¹' Ioo 0 1, isOpen_Ioo.preimage continuous_snd, hp.1, ?_⟩
  · exact contDiff_pi.2 fun _ => contDiff_fst.sub (hf.comp contDiff_snd)
  · have h : HasFDerivAt (fun (q : ℝ × ℝ) (_ : Fin 1) => q.1 - f q.2)
        (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ -
          (fderiv ℝ f p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      hasFDerivAt_pi.2 fun _ => hasFDerivAt_fst.sub
        (((hf.differentiable (by simp)) p.2).hasFDerivAt.comp p hasFDerivAt_snd)
    rw [h.fderiv]
    funext i
    simp [Fin.fin_one_eq_zero i]
  · ext q
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, funext_iff, Pi.zero_apply,
      forall_const, sub_eq_zero, mem_ofPred_eq]
    tauto

/-- The graph of a smooth function over `(0, 1)`, as a submanifold closed in the strip. -/
def graph (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : ClosedSubmanifold strip 1 :=
  ⟨{p | p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 = f p.2}, fun _ hp => hp.1, fun _ ⟨hq, hqU⟩ => ⟨hqU,
    closure_minimal (fun _ hp => hp.2)
      (isClosed_eq continuous_fst (hf.continuous.comp continuous_snd)) hq⟩,
    isSubmanifold_graph hf⟩

/-- The middle line `{0} × (0, 1)`. -/
def line : ClosedSubmanifold strip 1 := graph (fun _ => 0) contDiff_const

theorem mem_line_iff {p : ℝ × ℝ} : p ∈ line.1 ↔ p.2 ∈ Ioo (0 : ℝ) 1 ∧ p.1 = 0 := Iff.rfl

theorem fst_eq_zero_of_mem_tangentSpace_line (x : line.1) {v : ℝ × ℝ}
    (hv : v ∈ tangentSpace line.1 (x : ℝ × ℝ)) : v.1 = 0 := by
  have hF : IsLocalEquation line.1 (x : ℝ × ℝ) fun q (_ : Fin 1) => q.1 := by
    refine ⟨contDiff_pi.2 fun _ => contDiff_fst, fun z => ⟨(z 0, 0), ?_⟩, strip,
      isOpen_Ioo.preimage continuous_snd, x.2.1, ?_⟩
    · have h : HasFDerivAt (fun (q : ℝ × ℝ) (_ : Fin 1) => q.1)
          (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ) (x : ℝ × ℝ) :=
        hasFDerivAt_pi.2 fun _ => hasFDerivAt_fst
      rw [h.fderiv]
      funext i
      simp [Fin.fin_one_eq_zero i]
    · ext q
      simp only [strip, mem_line_iff, mem_inter_iff, mem_preimage, mem_singleton_iff, funext_iff,
        Pi.zero_apply, forall_const]
      tauto
  have h := tangentSpace_le_ker hF hv
  have hd : HasFDerivAt (fun (q : ℝ × ℝ) (_ : Fin 1) => q.1)
      (ContinuousLinearMap.pi fun _ => ContinuousLinearMap.fst ℝ ℝ ℝ) (x : ℝ × ℝ) :=
    hasFDerivAt_pi.2 fun _ => hasFDerivAt_fst
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hd.fderiv] at h
  simpa using congrFun h 0

/-- The lines `{c} × (0, 1)` tend to the middle line as `c` tends to `0`. -/
theorem tendsto_translate : Tendsto
    (fun c : ℝ => toSpace (graph (fun _ => c) contDiff_const))
    (𝓝 0) (𝓝 (toSpace line)) := by
  refine tendsto_nhds.2 fun s hs hmem => ?_
  obtain ⟨K, k, ε, hK, hKU, hεc, hε, hsub⟩ := isOpen_iff.1 hs _ hmem
  obtain ⟨η, hη, hη2, hKη⟩ : ∃ η : ℝ, 0 < η ∧ η < 1 / 2 ∧ ∀ p ∈ K, η ≤ p.2 ∧ p.2 ≤ 1 - η := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1 / 4, by norm_num, by norm_num, fun p hp => hp.elim⟩
    obtain ⟨p, hp, hlo⟩ := hK.exists_isMinOn hne continuous_snd.continuousOn
    obtain ⟨q, hq, hhi⟩ := hK.exists_isMaxOn hne continuous_snd.continuousOn
    have hp1 : (0 : ℝ) < p.2 := (hKU hp).1
    have hq1 : q.2 < (1 : ℝ) := (hKU hq).2
    refine ⟨min (min p.2 (1 - q.2)) (1 / 4),
      lt_min (lt_min hp1 (sub_pos.2 hq1)) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun z hz => ⟨?_, ?_⟩⟩
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (hlo hz))
    · have h1 : z.2 ≤ q.2 := hhi hz
      have h2 : min (min p.2 (1 - q.2)) (1 / 4) ≤ 1 - q.2 :=
        (min_le_left _ _).trans (min_le_right _ _)
      linarith
  let φ : ContDiffBump (1 / 2 : ℝ) :=
    ⟨1 / 2 - η, 1 / 2 - η / 2, by linarith, by linarith⟩
  have hφ1 : ∀ t, η ≤ t → t ≤ 1 - η → φ t = 1 := fun t h1 h2 => φ.one_of_mem_closedBall <| by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> simp only [φ] <;> linarith
  let G : ℝ × ℝ → ℝ × ℝ := fun p => (φ p.2, 0)
  have hG : ContDiff ℝ ∞ G := (φ.contDiff.comp contDiff_snd).prodMk contDiff_const
  let S : Set line.1 := {x | η / 2 ≤ (x : ℝ × ℝ).2 ∧ (x : ℝ × ℝ).2 ≤ 1 - η / 2}
  have hzero : ∀ x : line.1, x ∉ S → ∀ i, iteratedFDeriv ℝ i G (x : ℝ × ℝ) = 0 := by
    intro x hx i
    have hout : (x : ℝ × ℝ).2 ∈ (tsupport φ)ᶜ := by
      rw [φ.tsupport_eq, mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, abs_le]
      simp only [φ]
      intro h
      exact hx ⟨by linarith [h.1], by linarith [h.2]⟩
    have hev : G =ᶠ[𝓝 (x : ℝ × ℝ)] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport φ).isOpen_compl.preimage continuous_snd |>.mem_nhds hout]
        with p hp
      simp [G, image_eq_zero_of_notMem_tsupport hp]
    rw [(hev.iteratedFDeriv ℝ i).self_of_nhds]
    simp
  have hSc : IsCompact S := by
    let e : Icc (η / 2) (1 - η / 2) → line.1 := fun t =>
      ⟨(0, t), ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, rfl⟩
    have he : Continuous e := (continuous_const.prodMk continuous_subtype_val).subtype_mk _
    convert isCompact_range he
    ext x
    constructor
    · intro hx
      exact ⟨⟨(x : ℝ × ℝ).2, hx⟩, Subtype.ext (Prod.ext x.2.2.symm rfl)⟩
    · rintro ⟨t, rfl⟩
      exact t.2
  let B : line.1 → ℝ := fun x => ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i G (x : ℝ × ℝ)‖
  have hBc : Continuous fun x => B x / ε x := (continuous_finsetSum _ fun i _ =>
    ((hG.continuous_iteratedFDeriv (m := i) (mod_cast le_top)).comp
      continuous_subtype_val).norm).div hεc fun x => (hε x).ne'
  obtain ⟨C, hC⟩ := (hSc.image hBc).bddAbove
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / (|C| + 1) by positivity)]
    with c hc
  let g : ℝ × ℝ → ℝ × ℝ := fun p => c • G p
  let j : line.1 → ℝ × ℝ := fun x => (x : ℝ × ℝ) + g x
  have hj : ∀ x : line.1, j x = (c * φ (x : ℝ × ℝ).2, (x : ℝ × ℝ).2) := fun x => by
    refine Prod.ext ?_ ?_ <;> simp [j, g, G, (mem_line_iff.1 x.2).2]
  refine hsub ⟨j, ⟨?_, ?_, fun x => ?_⟩, fun x => ?_, ?_⟩
  · refine Topology.IsEmbedding.of_comp (g := fun p : ℝ × ℝ => ((0 : ℝ), p.2))
      (continuous_subtype_val.add ((hG.continuous.const_smul c).comp continuous_subtype_val))
      (continuous_const.prodMk continuous_snd) ?_
    have : (fun p : ℝ × ℝ => ((0 : ℝ), p.2)) ∘ j = Subtype.val := by
      funext x
      simp [hj, Prod.ext_iff, (mem_line_iff.1 x.2).2]
    rw [this]
    exact Topology.IsEmbedding.subtypeVal
  · rintro _ ⟨x, rfl⟩
    rw [hj]
    exact x.2.1
  · refine ⟨fun p => p + g p, contDiff_id.add (hG.const_smul c), Eventually.of_forall fun _ => rfl,
      fun v hv hdv => ?_⟩
    have hd : HasFDerivAt (fun p : ℝ × ℝ => p + g p)
        (ContinuousLinearMap.id ℝ (ℝ × ℝ) + c • fderiv ℝ G (x : ℝ × ℝ)) (x : ℝ × ℝ) :=
      (hasFDerivAt_id _).add (((hG.differentiable (by simp)) _).hasFDerivAt.const_smul c)
    have hG2 : (fderiv ℝ G (x : ℝ × ℝ) v).2 = 0 := by
      have h2 : HasFDerivAt (fun p => (G p).2) ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (fderiv ℝ G (x : ℝ × ℝ))) (x : ℝ × ℝ) :=
        hasFDerivAt_snd.comp (x : ℝ × ℝ) ((hG.differentiable (by simp)) _).hasFDerivAt
      have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v)
        (h2.unique (hasFDerivAt_const (0 : ℝ) (x : ℝ × ℝ)))
      simpa using this
    rw [hd.fderiv] at hdv
    have h2 := congrArg Prod.snd hdv
    refine Prod.ext (fst_eq_zero_of_mem_tangentSpace_line x hv) ?_
    simpa [hG2] using h2
  · refine ⟨g, hG.const_smul c, Eventually.of_forall fun y => (add_sub_cancel_left _ _).symm,
      fun i hi => ?_⟩
    rw [show g = c • G from rfl, iteratedFDeriv_const_smul_apply
      ((hG.of_le (mod_cast le_top)).contDiffAt), norm_smul]
    by_cases hx : x ∈ S
    · have h1 : ‖iteratedFDeriv ℝ i G (x : ℝ × ℝ)‖ ≤ B x :=
        Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i G (x : ℝ × ℝ)‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      have h2 : B x / ε x < |C| + 1 := by linarith [hC ⟨x, hx, rfl⟩, le_abs_self C]
      have h3 : |c| < 1 / (|C| + 1) := by simpa [dist_eq_norm] using hc
      rw [div_lt_iff₀ (hε x)] at h2
      rw [lt_div_iff₀ (by positivity)] at h3
      calc ‖c‖ * ‖iteratedFDeriv ℝ i G (x : ℝ × ℝ)‖ ≤ |c| * ((|C| + 1) * ε x) := by
            rw [Real.norm_eq_abs]
            gcongr
            linarith
        _ < ε x := by
            rw [← mul_assoc]
            exact (mul_lt_iff_lt_one_left (hε x)).2 h3
    · simpa [hzero x hx i] using hε x
  · ext p
    constructor
    · rintro ⟨⟨ht, hv⟩, hpK⟩
      refine ⟨⟨⟨(0, p.2), ht, rfl⟩, ?_⟩, hpK⟩
      rw [hj]
      simp [hφ1 _ (hKη p hpK).1 (hKη p hpK).2, Prod.ext_iff, hv]
    · rintro ⟨⟨x, rfl⟩, hxK⟩
      have h := hKη _ hxK
      rw [hj] at h hxK ⊢
      exact ⟨⟨x.2.1, by simp [hφ1 _ h.1 h.2]⟩, hxK⟩

/-! ### Derivatives count -/

/-- The amplitude `b = 1/(m + 2)` of a wiggle. -/
def amp (m : ℕ) : ℝ := 1 / (m + 2)

theorem amp_pos (m : ℕ) : 0 < amp m := by unfold amp; positivity

/-- The graph of `t ↦ b sin (t / b ^ 2)` over `(0, 1)`. -/
def wiggle (m : ℕ) : ClosedSubmanifold strip 1 :=
  graph (fun t => amp m * Real.sin (t / amp m ^ 2))
    (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const _)))

theorem abs_fst_le_of_mem_wiggle {m : ℕ} {p : ℝ × ℝ} (hp : p ∈ (wiggle m).1) : |p.1| ≤ amp m := by
  rw [hp.2, abs_mul, abs_of_pos (amp_pos m)]
  exact mul_le_of_le_one_right (amp_pos m).le (Real.abs_sin_le_one _)

/-- For `b ≤ 1/4` the wiggle has a zero and an extremum at distance at most `2 b ^ 2` from one
another in `[1/4, 3/4]`. -/
theorem exists_zero_and_peak {m : ℕ} (hm : amp m ≤ 1 / 4) :
    ∃ t t' : ℝ, t ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ t' ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
      t' - t ∈ Icc 0 (2 * amp m ^ 2) ∧ (0, t) ∈ (wiggle m).1 ∧
      ∃ v, |v| = amp m ∧ (v, t') ∈ (wiggle m).1 := by
  have hb := amp_pos m
  have hb2 : 0 < amp m ^ 2 := by positivity
  have hw : amp m ^ 2 ≤ 1 / 16 := by nlinarith
  have hπ : 0 < Real.pi * amp m ^ 2 := mul_pos Real.pi_pos hb2
  have hπ4 : Real.pi * amp m ^ 2 ≤ 1 / 4 := by nlinarith [Real.pi_le_four, Real.pi_pos]
  obtain ⟨N, hN1, hN2⟩ : ∃ N : ℕ, 1 / 4 ≤ N * (Real.pi * amp m ^ 2) ∧
      (N : ℝ) * (Real.pi * amp m ^ 2) ≤ 1 / 2 := by
    refine ⟨⌈1 / 4 / (Real.pi * amp m ^ 2)⌉₊, (div_le_iff₀ hπ).1 (Nat.le_ceil _), ?_⟩
    have h1 := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one
      (show 0 ≤ 1 / 4 / (Real.pi * amp m ^ 2) by positivity)) hπ
    rw [add_mul, div_mul_cancel₀ _ hπ.ne', one_mul] at h1
    linarith
  have h0 : Real.sin ((N * (Real.pi * amp m ^ 2)) / amp m ^ 2) = 0 := by
    rw [show (N : ℝ) * (Real.pi * amp m ^ 2) / amp m ^ 2 = N * Real.pi by field_simp]
    exact Real.sin_nat_mul_pi N
  have h1 : |Real.sin ((N * (Real.pi * amp m ^ 2) + Real.pi * amp m ^ 2 / 2) / amp m ^ 2)| = 1 := by
    rw [show ((N : ℝ) * (Real.pi * amp m ^ 2) + Real.pi * amp m ^ 2 / 2) / amp m ^ 2 =
      Real.pi / 2 + N * Real.pi by field_simp; ring, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two]
    simp
  refine ⟨N * (Real.pi * amp m ^ 2), N * (Real.pi * amp m ^ 2) + Real.pi * amp m ^ 2 / 2,
    ⟨hN1, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by nlinarith [Real.pi_le_four]⟩, ⟨⟨by linarith, by linarith⟩, ?_⟩,
    amp m * Real.sin ((N * (Real.pi * amp m ^ 2) + Real.pi * amp m ^ 2 / 2) / amp m ^ 2), ?_,
    ⟨⟨by linarith, by linarith⟩, rfl⟩⟩
  · change (0 : ℝ) = amp m * _
    rw [h0, mul_zero]
  · rw [abs_mul, h1, abs_of_pos hb, mul_one]

/-- A submanifold within `1/2` of the middle line to order `1` has slope at most `1` over it. -/
theorem abs_fst_sub_le {j : line.1 → ℝ × ℝ} (hj : IsNearInclusion line.1 1 (fun _ => 1 / 2) j)
    (x y : line.1) : |(j x).1 - (j y).1| ≤ |(j x).2 - (j y).2| := by
  classical
  let f : ℝ → ℝ × ℝ := fun t =>
    if h : t ∈ Ioo (0 : ℝ) 1 then j ⟨(0, t), h, rfl⟩ - (0, t) else 0
  have hf : ∀ z : line.1, f (z : ℝ × ℝ).2 = j z - (z : ℝ × ℝ) := fun z => by
    have hz : ((0 : ℝ), (z : ℝ × ℝ).2) = (z : ℝ × ℝ) := Prod.ext z.2.2.symm rfl
    simp only [f, dif_pos z.2.1]
    congr 1
    exact congrArg j (Subtype.ext hz)
  have hd : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ f', HasDerivAt f f' t ∧ ‖f'‖ ≤ 1 / 2 := by
    intro t ht
    obtain ⟨g, hg, hgj, hb⟩ := hj ⟨(0, t), ht, rfl⟩
    have h1 := hb 1 le_rfl
    rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h1
    refine ⟨fderiv ℝ g (0, t) (0, 1), ?_, ?_⟩
    · have hg' : HasDerivAt (fun s : ℝ => g (0, s)) (fderiv ℝ g (0, t) (0, 1)) t :=
        ((hg.differentiable (by simp)) (0, t)).hasFDerivAt.comp_hasDerivAt t
          ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
      refine hg'.congr_of_eventuallyEq ?_
      have hmap : Tendsto (fun s : Ioo (0 : ℝ) 1 => (⟨((0 : ℝ), (s : ℝ)), s.2, rfl⟩ : line.1))
          (𝓝 ⟨t, ht⟩) (𝓝 ⟨(0, t), ht, rfl⟩) :=
        ((continuous_const.prodMk continuous_subtype_val).subtype_mk _).tendsto _
      have hnear := hmap.eventually hgj
      rw [nhds_subtype, eventually_comap] at hnear
      filter_upwards [hnear, isOpen_Ioo.mem_nhds ht] with s hs hs'
      rw [hs ⟨s, hs'⟩ rfl]
      simp only [f]
      exact dif_pos hs'
    · refine ((fderiv ℝ g (0, t)).le_opNorm _).trans ?_
      have : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      rw [this, mul_one]
      exact h1.le
  choose f' hf' hb' using hd
  have hmvt := (convex_Ioo (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := fun t => if h : t ∈ Ioo (0 : ℝ) 1 then f' t h else 0)
    (C := 1 / 2)
    (fun t ht => by rw [dif_pos ht]; exact (hf' t ht).hasDerivWithinAt)
    (fun t ht => by rw [dif_pos ht]; exact hb' t ht) y.2.1 x.2.1
  rw [hf, hf, Prod.norm_def, max_le_iff] at hmvt
  obtain ⟨hv, ht⟩ := hmvt
  simp only [Prod.fst_sub, Prod.snd_sub, x.2.2, y.2.2, sub_zero, Real.norm_eq_abs] at hv ht
  have hts := abs_sub_abs_le_abs_sub ((x : ℝ × ℝ).2 - (y : ℝ × ℝ).2)
    ((j x).2 - (j y).2)
  rw [show (x : ℝ × ℝ).2 - (y : ℝ × ℝ).2 - ((j x).2 - (j y).2) =
    -((j x).2 - (x : ℝ × ℝ).2 - ((j y).2 - (y : ℝ × ℝ).2)) by ring, abs_neg] at hts
  nlinarith [abs_nonneg ((j x).2 - (j y).2)]

/-- The middle line has a neighbourhood that contains no wiggle with `b ≤ 1/4`. -/
theorem wiggle_notMem_basicNhd {m : ℕ} (hm : amp m ≤ 1 / 4) :
    (wiggle m : ClosedSubmanifold strip 1) ∉
      line.basicNhd (Icc (-1) 1 ×ˢ Icc (1 / 4) (3 / 4)) 1 (fun _ => 1 / 2) := by
  rintro ⟨j, -, hj, hN⟩
  obtain ⟨t, t', ht, ht', hd, hmem, v, hv, hmem'⟩ := exists_zero_and_peak hm
  have hv1 : v ∈ Icc (-1 : ℝ) 1 := abs_le.1 (hv ▸ hm.trans (by norm_num))
  obtain ⟨x, hx⟩ : ((0 : ℝ), t) ∈ range j :=
    ((Set.ext_iff.1 hN (0, t)).1 ⟨hmem, ⟨by norm_num, by norm_num⟩, ht⟩).1
  obtain ⟨y, hy⟩ : (v, t') ∈ range j := ((Set.ext_iff.1 hN (v, t')).1 ⟨hmem', hv1, ht'⟩).1
  have h := abs_fst_sub_le hj y x
  rw [hx, hy] at h
  simp only [sub_zero, hv, abs_of_nonneg hd.1] at h
  nlinarith [hd.2, amp_pos m]

/-- The wiggles approach the middle line uniformly and do not tend to it. -/
theorem not_tendsto_wiggle : ¬ Tendsto (fun m => toSpace (wiggle m)) atTop
    (𝓝 (toSpace line)) := by
  have hUo : IsOpen strip := isOpen_Ioo.preimage continuous_snd
  have hamp : Tendsto amp atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine h.congr fun m => ?_
    simp [amp, add_assoc, one_add_one_eq_two]
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 (hamp.eventually (eventually_le_nhds
    (show (0 : ℝ) < 1 / 4 by norm_num)))
  have hopen : IsOpen {N : SubmanifoldSpace strip 1 | ∀ m ≥ m₀, N ≠ toSpace (wiggle m)} := by
    rw [isOpen_iff]
    intro M hM
    by_cases hML : M = line
    · subst hML
      refine ⟨Icc (-1) 1 ×ˢ Icc (1 / 4) (3 / 4), 1, fun _ => 1 / 2, isCompact_Icc.prod isCompact_Icc,
        fun p hp => ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩, continuous_const,
        fun _ => by norm_num, fun N hN m hm hNm => ?_⟩
      subst hNm
      exact wiggle_notMem_basicNhd (hm₀ m hm) hN
    by_cases hsub : M.1 ⊆ line.1
    · obtain ⟨q, hq, hqM⟩ := Set.not_subset.1 fun h => hML (Subtype.ext (hsub.antisymm h))
      have hKU : Icc (-1 : ℝ) 1 ×ˢ {q.2} ⊆ strip := fun p hp => by
        have : p.2 = q.2 := hp.2
        change p.2 ∈ Ioo (0 : ℝ) 1
        rw [this]
        exact hq.1
      have hop : IsOpen {N : SubmanifoldSpace strip 1 |
          Subtype.val N ∩ Icc (-1 : ℝ) 1 ×ˢ {q.2} = ∅} :=
        isOpen_setOf_misses (isCompact_Icc.prod isCompact_singleton) hKU
      obtain ⟨K, k, ε, hK, hK', hε, hεp, h⟩ := isOpen_iff.1 hop M
        (Set.eq_empty_iff_forall_notMem.2 fun p hp => hqM (by
          have : p = q := Prod.ext ((hsub hp.1).2.trans hq.2.symm) hp.2.2
          exact this ▸ hp.1))
      refine ⟨K, k, ε, hK, hK', hε, hεp, fun N hN m _ hNm => ?_⟩
      subst hNm
      refine Set.eq_empty_iff_forall_notMem.1 (h hN) (amp m * Real.sin (q.2 / amp m ^ 2), q.2) ?_
      refine ⟨⟨hq.1, rfl⟩, abs_le.1 ?_, rfl⟩
      exact (abs_fst_le_of_mem_wiggle (m := m)
        (p := (amp m * Real.sin (q.2 / amp m ^ 2), q.2)) ⟨hq.1, rfl⟩).trans (by
        unfold amp; rw [div_le_one (by positivity)]; linarith [m.cast_nonneg (α := ℝ)])
    · obtain ⟨p, hpM, hp⟩ := Set.not_subset.1 hsub
      have hp1 : 0 < |p.1| := abs_pos.2 fun h => hp ⟨M.2.1 hpM, h⟩
      obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (hamp.eventually (eventually_le_nhds (half_pos hp1)))
      have := t1Space (d := 1) hUo
      have hop : IsOpen ({N : SubmanifoldSpace strip 1 |
          (Subtype.val N ∩ {z : ℝ × ℝ | |p.1| / 2 < |z.1|}).Nonempty} ∩
          ((fun m => toSpace (wiggle m)) '' {m | m₀ ≤ m ∧ m < m₁})ᶜ) :=
        (isOpen_setOf_meets hUo (isOpen_lt continuous_const continuous_fst.abs)).inter
          (((Set.finite_lt_nat m₁).subset fun _ h => h.2).image _).isClosed.isOpen_compl
      obtain ⟨K, k, ε, hK, hK', hε, hεp, h⟩ := isOpen_iff.1 hop M
        ⟨⟨p, hpM, half_lt_self hp1⟩, by rintro ⟨m, hm, rfl⟩; exact hM m hm.1 rfl⟩
      refine ⟨K, k, ε, hK, hK', hε, hεp, fun N hN m hm hNm => ?_⟩
      obtain ⟨⟨z, hzN, hz⟩, hfin⟩ := h hN
      by_cases hmm : m < m₁
      · exact hfin ⟨m, ⟨hm, hmm⟩, hNm.symm⟩
      · subst hNm
        have : |z.1| ≤ amp m := abs_fst_le_of_mem_wiggle hzN
        exact absurd hz (not_lt.2 (this.trans (hm₁ m (not_lt.1 hmm))))
  intro h
  have hline : toSpace line ∈
      {N : SubmanifoldSpace strip 1 | ∀ m ≥ m₀, N ≠ toSpace (wiggle m)} := by
    intro m hm hlm
    have h' : wiggle m = line := hlm.symm
    refine wiggle_notMem_basicNhd (hm₀ m hm) ?_
    rw [h']
    exact mem_basicNhd_self line _ 1 fun _ => by norm_num
  obtain ⟨m, hm, hge⟩ :=
    ((h.eventually_mem (hopen.mem_nhds hline)).and (eventually_ge_atTop m₀)).exists
  exact hm m hge rfl

end SubmanifoldSpaceSanity

end HigherBord

end
