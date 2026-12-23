import Canon.Geometry.Manifold.MorseTheory.GradientTree
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.Riemannian.Basic

open Set Filter Manifold
open scoped Manifold Topology ContDiff
noncomputable section

namespace Manifold.GradientTreeSanity

/-- The standard metric on `ℝ` (Mathlib's, smoothness lowered from `ω` to `∞`). -/
def stdMetric :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℝ) ∞ ℝ (fun x : ℝ => TangentSpace 𝓘(ℝ, ℝ) x) :=
  { riemannianMetricVectorSpace ℝ with
    contMDiff := (riemannianMetricVectorSpace ℝ).contMDiff.of_le le_top }

/-- The standard metric on `ℝ` is multiplication. -/
theorem stdMetric_inner (x a b : ℝ) : stdMetric.inner x a b = a * b := by
  show inner ℝ a b = a * b
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- A curve with `γ' = F' ∘ γ` on a set of unique differentiability is a gradient flow line. -/
theorem isGradientTrajectoryOn_of_hasDerivAt {F γ : ℝ → ℝ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (h : ∀ t ∈ s, ∃ a, HasDerivAt γ a t ∧ HasDerivAt F a (γ t)) :
    IsGradientTrajectoryOn 𝓘(ℝ, ℝ) stdMetric F γ s := by
  intro t ht
  obtain ⟨a, hγ, hF⟩ := h t ht
  have hγm := hasMFDerivAt_iff_hasFDerivAt.2 hγ.hasFDerivAt
  refine ⟨hγm.mdifferentiableAt.mdifferentiableWithinAt,
    (hasMFDerivAt_iff_hasFDerivAt.2 hF.hasFDerivAt).mdifferentiableAt, fun w => ?_⟩
  rw [hγm.hasMFDerivWithinAt.mfderivWithin
      (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 (hs t ht)),
    (hasMFDerivAt_iff_hasFDerivAt.2 hF.hasFDerivAt).mfderiv]
  refine (stdMetric_inner _ _ _).trans ?_
  have key : ∀ v : ℝ, (ContinuousLinearMap.toSpanSingleton ℝ a : ℝ →L[ℝ] ℝ) 1 * v =
      (ContinuousLinearMap.toSpanSingleton ℝ a : ℝ →L[ℝ] ℝ) v := fun v => by
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul]
    ring
  exact key w

/-- Test (direction of the flow): for `f = x²/2` on `ℝ`, `1` lies on the unstable manifold of
the minimum `0`: its flow line `eᵗ` leaves `0` (so `W₀⁺ ≠ {0}`, `dim W₀⁺ = 1 - i(0)`).
Catalogue: rt-def-stable-unstable-manifold-morse-critical-point. -/
theorem one_mem_unstableManifold_sq :
    (1 : ℝ) ∈ unstableManifold 𝓘(ℝ, ℝ) stdMetric univ (fun x => x ^ 2 / 2) 0 := by
  refine ⟨mem_univ _, Real.exp, Real.exp_zero, fun _ _ => mem_univ _,
    isGradientTrajectoryOn_of_hasDerivAt (uniqueDiffOn_Iic 0)
      fun t _ => ⟨Real.exp t, Real.hasDerivAt_exp t, ?_⟩, Real.tendsto_exp_atBot⟩
  exact ((hasDerivAt_pow 2 (Real.exp t)).div_const 2).congr_deriv (by norm_num)

/-- Test (direction of the flow): for `f = -x²/2` on `ℝ`, `1` lies on the stable manifold of the
maximum `0`: its flow line `e⁻ᵗ` tends to `0` (`dim W₀⁻ = i(0) = 1`).
Catalogue: rt-def-stable-unstable-manifold-morse-critical-point. -/
theorem one_mem_stableManifold_neg_sq :
    (1 : ℝ) ∈ stableManifold 𝓘(ℝ, ℝ) stdMetric univ (fun x => -(x ^ 2 / 2)) 0 := by
  refine ⟨mem_univ _, fun t => Real.exp (-t), by simp, fun _ _ => mem_univ _,
    isGradientTrajectoryOn_of_hasDerivAt (uniqueDiffOn_Ici 0)
      fun t _ => ⟨-Real.exp (-t), ?_, ?_⟩, Real.tendsto_exp_neg_atTop_nhds_zero⟩
  · exact ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg (x := t))).congr_deriv (by ring)
  · exact ((hasDerivAt_pow 2 (Real.exp (-t))).div_const 2).neg.congr_deriv (by norm_num)

/-- Non-instance (exclusion, `dim W₀⁻ = i(0) = 0`): for `f = x²/2` on `ℝ`, `1` is not on the
stable manifold of the minimum `0`: on `[0, ∞)` its flow line is `eᵗ`, which leaves `0`.
Catalogue: rt-def-stable-unstable-manifold-morse-critical-point. -/
theorem one_not_mem_stableManifold_sq :
    (1 : ℝ) ∉ stableManifold 𝓘(ℝ, ℝ) stdMetric univ (fun x => x ^ 2 / 2) 0 := by
  rintro ⟨-, γ, hγ0, -, htraj, hlim⟩
  have hder : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt γ (γ t) (Ici 0) t := by
    intro t ht
    obtain ⟨hd, -, hw⟩ := htraj t ht
    have hd' := mdifferentiableWithinAt_iff_differentiableWithinAt.1 hd
    have hF : HasDerivAt (fun x : ℝ => x ^ 2 / 2) (γ t) (γ t) :=
      ((hasDerivAt_pow 2 (γ t)).div_const 2).congr_deriv (by ring)
    have h1 := (stdMetric_inner _ _ _).symm.trans (hw 1)
    rw [mfderivWithin_eq_fderivWithin,
      (hasMFDerivAt_iff_hasFDerivAt.2 hF.hasFDerivAt).mfderiv] at h1
    change fderivWithin ℝ γ (Ici 0) t 1 * 1 =
      (ContinuousLinearMap.toSpanSingleton ℝ (γ t) : ℝ →L[ℝ] ℝ) 1 at h1
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_one] at h1
    have := hd'.hasDerivWithinAt
    rw [derivWithin, h1, one_mul] at this
    exact this
  have hconst : ∀ t, 0 ≤ t → γ t = Real.exp t := by
    intro t ht
    have hcont : ContinuousOn (fun t => γ t * Real.exp (-t)) (Icc 0 t) := fun s hs =>
      ((hder s hs.1).continuousWithinAt.mono Icc_subset_Ici_self).mul
        (Real.continuous_exp.comp continuous_neg).continuousWithinAt
    have hd0 : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun t => γ t * Real.exp (-t)) 0 (Ici s) s := by
      intro s hs
      have he : HasDerivWithinAt (fun t => Real.exp (-t)) (-Real.exp (-s)) (Ici s) s :=
        (((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg (x := s))).congr_deriv
          (by ring)).hasDerivWithinAt
      have := ((hder s hs.1).mono (Ici_subset_Ici.2 hs.1)).mul he
      exact this.congr_deriv (by ring)
    have := constant_of_has_deriv_right_zero hcont hd0 t ⟨ht, le_rfl⟩
    simp only [hγ0, neg_zero, Real.exp_zero, mul_one] at this
    have hpos := Real.exp_pos (-t)
    rw [Real.exp_neg] at this hpos
    field_simp at this
    linarith
  have hge : ∀ᶠ t in atTop, (1 : ℝ) ≤ γ t :=
    (eventually_ge_atTop 0).mono fun t ht => (hconst t ht).symm ▸ Real.one_le_exp ht
  have := ge_of_tendsto hlim hge
  norm_num at this

/-- The dimension-zero instance of the conventions: `IsEmpty (Fin (0 + 0))`. -/
instance : IsEmpty (Fin (0 + 0)) := ⟨fun k => k.elim0⟩

/-- Degenerate case `dim X = 0` (`W_x^± = {x}`): the positive orientations are compatible.
Catalogue: rt-def-stable-unstable-manifold-morse-critical-point. -/
theorem areCompatible_dim_zero :
    Orientation.AreCompatible (V := Fin 0 → ℝ) (A := ⊥) (B := ⊥) (i := 0) (j := 0)
      positiveOrientation positiveOrientation positiveOrientation :=
  ⟨Module.Basis.empty _, Module.Basis.empty _, Module.Basis.empty _, by simp, by simp, by simp,
    funext fun k => k.elim0⟩

/-- Non-instance: in dimension zero, the positive orientations of `W_x^±` are not compatible with
the negative orientation of `X` (compatibility sees the ambient orientation).
Catalogue: rt-def-stable-unstable-manifold-morse-critical-point. -/
theorem not_areCompatible_dim_zero_neg :
    ¬ Orientation.AreCompatible (V := Fin 0 → ℝ) (A := ⊥) (B := ⊥) (i := 0) (j := 0)
      positiveOrientation positiveOrientation (-positiveOrientation) := by
  rintro ⟨-, -, c, -, -, hc, -⟩
  rw [c.orientation_isEmpty] at hc
  exact Module.Ray.ne_neg_self _ hc

/-- The graph `0 — 1` on `Fin 2`. -/
abbrev G2 : SimpleGraph (Fin 2) := SimpleGraph.starGraph 0

theorem G2_adj : ∀ u v : Fin 2, G2.Adj u v ↔ u ≠ v := by decide

theorem G2_neighborSet (v : Fin 2) : G2.neighborSet v = {1 - v} := by
  ext w
  rw [SimpleGraph.mem_neighborSet, G2_adj, mem_singleton_iff]
  revert v w
  decide

theorem G2_ncard (v : Fin 2) : (G2.neighborSet v).ncard = 1 := by
  rw [G2_neighborSet, ncard_singleton]

theorem G2_edge {e : Sym2 (Fin 2)} (he : e ∈ G2.edgeSet) : e = s(0, 1) := by
  revert he
  refine Sym2.ind (fun a b => ?_) e
  rw [SimpleGraph.mem_edgeSet, G2_adj]
  revert a b
  decide

/-- The vertex positions `0 ↦ -1`, `1 ↦ 1`. -/
def pos2 : Fin 2 → ℂ := ![-1, 1]

theorem pos2_injective : Function.Injective pos2 := by
  have key : (-1 : ℂ) ≠ 1 := by norm_num
  intro a b h
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd h key
  · exact absurd h.symm key
  · rfl

theorem segment_inter_sphere : segment ℝ (-1 : ℂ) 1 ∩ Metric.sphere 0 1 = {-1, 1} := by
  ext z
  constructor
  · rintro ⟨hz, hs⟩
    rw [← insert_endpoints_openSegment] at hz
    rcases hz with rfl | rfl | hz
    · exact Or.inl rfl
    · exact Or.inr rfl
    · have hb := openSegment_subset_ball_of_ne (z := (0 : ℂ)) (r := 1) (by simp) (by simp)
        (by norm_num) hz
      rw [Metric.mem_ball] at hb
      rw [Metric.mem_sphere] at hs
      linarith
  · rintro (rfl | rfl)
    · exact ⟨left_mem_segment ℝ _ _, by simp⟩
    · exact ⟨right_mem_segment ℝ _ _, by simp⟩

theorem isArc2 (u v : Fin 2) (h : G2.Adj u v) :
    ∃ γ : Path (pos2 u) (pos2 v), Function.Injective γ ∧ range γ = segment ℝ (-1 : ℂ) 1 := by
  refine ⟨Path.segment _ _, Path.segment_injective_of_ne
    (fun e => (G2_adj u v).1 h (pos2_injective e)), ?_⟩
  rw [Path.range_segment]
  have hne := (G2_adj u v).1 h
  revert hne
  fin_cases u <;> fin_cases v <;> intro hne
  · exact absurd rfl hne
  · rfl
  · exact segment_symm ℝ _ _
  · exact absurd rfl hne

theorem arc_inter_sphere2 (e : Sym2 (Fin 2)) (he : e ∈ G2.edgeSet) :
    segment ℝ (-1 : ℂ) 1 ∩ Metric.sphere 0 1 =
      pos2 '' {v | v ∈ e ∧ (G2.neighborSet v).ncard = 1} := by
  have hS : {v | v ∈ e ∧ (G2.neighborSet v).ncard = 1} = univ := by
    rw [G2_edge he]
    refine eq_univ_of_forall (Fin.forall_fin_two.2 ⟨⟨?_, G2_ncard 0⟩, ⟨?_, G2_ncard 1⟩⟩) <;> simp
  rw [segment_inter_sphere, hS, image_univ]
  ext z
  rw [mem_range, Fin.exists_fin_two]
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor <;> rintro (rfl | rfl) <;> simp [pos2]

/-- The based metric ribbon tree with one edge (`d = 1`): root `0 ↦ -1`, end `1 ↦ 1`. -/
abbrev oneEdge : MetricRibbonTree 1 where
  V := Fin 2
  graph := G2
  isTree := SimpleGraph.isTree_starGraph 0
  valence_ne_two v := by rw [G2_ncard]; decide
  card_ends := by
    have : {v : Fin 2 | (G2.neighborSet v).ncard = 1} = {0, 1} := by
      ext v; revert v; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [G2_ncard]
    rw [this, ncard_pair (by decide)]
  pos := pos2
  pos_injective := pos2_injective
  arc _ := segment ℝ (-1 : ℂ) 1
  isArc := isArc2
  arc_subset _ :=
    (convex_closedBall (0 : ℂ) 1).segment_subset (x := -1) (y := 1) (by simp) (by simp)
  arc_inter e e' hne := absurd (Subtype.ext ((G2_edge e.2).trans (G2_edge e'.2).symm)) hne
  mem_of_pos_mem_arc e v _ := by
    rw [G2_edge e.2]
    exact (Fin.forall_fin_two.2 ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩ :
      ∀ w : Fin 2, w ∈ s(0, 1)) v
  arc_inter_sphere e := arc_inter_sphere2 e.1 e.2
  root := 0
  root_end := G2_ncard 0
  len _ := 1
  len_pos _ := one_pos

/-- Test (the `d = 1` case of the dimension formula): the single edge is a based metric ribbon
tree with two end vertices.
Catalogue: rt-def-metric-ribbon-tree. -/
theorem nonempty_metricRibbonTree_one : Nonempty (MetricRibbonTree 1) := ⟨oneEdge⟩

/-- Degenerate case `d = 0`: there is no based metric ribbon tree with a single end vertex (a finite
tree has none or at least two).
Catalogue: rt-def-metric-ribbon-tree. -/
theorem isEmpty_metricRibbonTree_zero : IsEmpty (MetricRibbonTree 0) := by
  refine ⟨fun T => ?_⟩
  have h := T.card_ends
  classical
  have : Fintype T.V := Fintype.ofFinite _
  rcases subsingleton_or_nontrivial T.V with hV | hV
  · have : {v | (T.graph.neighborSet v).ncard = 1} = ∅ := by
      ext v
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      have hN : T.graph.neighborSet v = ∅ := by
        ext w
        simp only [SimpleGraph.mem_neighborSet, mem_empty_iff_false, iff_false]
        exact fun hw => hw.ne (Subsingleton.elim _ _)
      rw [hN, ncard_empty]
      decide
    rw [this, ncard_empty] at h
    omega
  · obtain ⟨u, v, huv, hu, hv⟩ := T.isTree.exists_ne_and_degree_eq_one
    have hdeg : ∀ w, T.graph.degree w = (T.graph.neighborSet w).ncard := fun w => by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq]
    have hsub : ({u, v} : Set T.V) ⊆ {w | (T.graph.neighborSet w).ncard = 1} := by
      intro w hw
      rcases hw with rfl | rfl
      · show _ = 1
        rw [← hdeg]
        exact hu
      · show _ = 1
        rw [← hdeg]
        exact hv
    have hle := ncard_le_ncard hsub
    rw [ncard_pair huv, h] at hle
    omega

/-- Test (reflexivity): every based metric ribbon tree is equivalent to itself (`φ = id`, the
constant isotopy `Hₜ = id`).
Catalogue: rt-def-metric-ribbon-tree. -/
theorem isEquivalent_refl {d : ℕ} (T : MetricRibbonTree d) : T.IsEquivalent T := by
  have hsub : ∀ e e' : T.graph.edgeSet, (e' : Sym2 T.V) =
      (e : Sym2 T.V).map (SimpleGraph.Iso.refl : T.graph ≃g T.graph) → e' = e :=
    fun e e' h => Subtype.ext (h.trans (by simp))
  refine ⟨SimpleGraph.Iso.refl, ⟨Prod.snd, continuous_snd⟩, fun _ => rfl, fun _ => bijOn_id _,
    rfl, fun _ => rfl, fun e e' h => ?_, fun e e' h => ?_⟩
  · simp only [ContinuousMap.coe_mk, image_id']
    rw [hsub e e' h]
  · rw [Subtype.ext (hsub e.1 e'.1 h)]

/-- The one-edge tree rooted at its other end `1 ↦ 1`. -/
abbrev oneEdgeSwap : MetricRibbonTree 1 := { oneEdge with root := 1, root_end := G2_ncard 1 }

/-- The swap of `Fin 2` as an automorphism of `G2`. -/
def swapIso : G2 ≃g G2 := ⟨Equiv.swap 0 1, by decide⟩

/-- The rotation `Hₜ(z) = e^{iπt} z`. -/
def rot : C(unitInterval × ℂ, ℂ) :=
  ⟨fun p => Complex.exp (((Real.pi * (p.1 : ℝ) : ℝ) : ℂ) * Complex.I) * p.2, by fun_prop⟩

theorem rot_one (z : ℂ) : rot (1, z) = -z := by
  simp [rot, Complex.exp_pi_mul_I]

theorem norm_rot (t : unitInterval) (z : ℂ) : ‖rot (t, z)‖ = ‖z‖ := by
  show ‖Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) * z‖ = ‖z‖
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Test (`d = 1`, equivalence is by isotopies of the disk): the one-edge tree is equivalent to
its copy rooted at the other end, through the rotation `Hₜ(z) = e^{iπt} z` and the swap of the
vertices.
Catalogue: rt-def-metric-ribbon-tree. -/
theorem isEquivalent_oneEdge_swap : oneEdge.IsEquivalent oneEdgeSwap := by
  refine ⟨swapIso, rot, fun z => by simp [rot], fun t => ?_, rfl, fun v => ?_,
    fun _ _ _ => ?_, fun _ _ _ => rfl⟩
  · have hc : Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    refine ⟨fun z hz => ?_, fun z _ w _ h => mul_left_cancel₀ hc h, fun z hz => ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, norm_rot] at *
      exact hz
    · refine ⟨(Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I))⁻¹ * z, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right] at *
        rw [norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one, one_mul]
        exact hz
      · show Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) *
          ((Complex.exp (((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I))⁻¹ * z) = z
        rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · rw [rot_one]
    fin_cases v <;> simp [pos2, swapIso]
  · show (fun z => rot (1, z)) '' segment ℝ (-1 : ℂ) 1 = segment ℝ (-1 : ℂ) 1
    simp only [rot_one]
    have := image_segment ℝ ((-LinearMap.id : ℂ →ₗ[ℝ] ℂ).toAffineMap) (-1 : ℂ) 1
    simp only [LinearMap.coe_toAffineMap, LinearMap.neg_apply, LinearMap.id_apply, neg_neg]
      at this
    exact this.trans (segment_symm ℝ _ _)

theorem isEnd_oneEdge (w : Fin 2) : oneEdge.IsEnd w := G2_ncard w

theorem not_reachable : ¬ (G2.deleteEdges {s(1, 0)}).Reachable 1 0 := by
  have key : ∀ x : Fin 2, G2.Adj 1 x → s(1, x) = s(1, 0) := by decide
  refine SimpleGraph.not_reachable_of_neighborSet_left_eq_empty (by decide) ?_
  ext x
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, mem_empty_iff_false,
    iff_false]
  exact fun h => h.2 (key x h.1)

/-- The edge of the one-edge tree points from the end `1` to the root `0`, not backwards.
Catalogue: rt-con-orientation-labeling-ribbon-tree. -/
theorem isTowardRoot_oneEdge :
    oneEdge.IsTowardRoot 1 0 ∧ ¬ oneEdge.IsTowardRoot 0 1 :=
  ⟨⟨(G2_adj 1 0).2 (by decide), not_reachable⟩, fun h => h.2 (SimpleGraph.Reachable.refl _)⟩

theorem ccwAngle_zero : oneEdge.ccwAngle 0 = 0 := by
  show toIcoMod Real.two_pi_pos 0 (Complex.arg (pos2 0 / pos2 0)) = 0
  rw [div_self (by simp [pos2]), Complex.arg_one]
  rw [toIcoMod_eq_self]
  exact ⟨le_rfl, by linarith [Real.two_pi_pos]⟩

theorem ccwAngle_one : oneEdge.ccwAngle 1 = Real.pi := by
  show toIcoMod Real.two_pi_pos 0 (Complex.arg (pos2 1 / pos2 0)) = Real.pi
  rw [show pos2 1 / pos2 0 = -1 by simp [pos2], Complex.arg_neg_one]
  rw [toIcoMod_eq_self]
  exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩

theorem eq_empty2 {S : Set (Fin 2)} (h0 : 0 ∉ S) (h1 : 1 ∉ S) : S = ∅ := by
  ext w; revert w; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [h0, h1]

theorem eq_zero2 {S : Set (Fin 2)} (h0 : 0 ∈ S) (h1 : 1 ∉ S) : S = {0} := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  ext w; revert w; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [h0, h1, h10]

theorem eq_pair2 {S : Set (Fin 2)} (h0 : 0 ∈ S) (h1 : 1 ∈ S) : S = {0, 1} := by
  ext w; revert w; refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;> simp [h0, h1]

theorem endIndex_zero : oneEdge.endIndex 0 = 0 := by
  rw [MetricRibbonTree.endIndex, eq_empty2
    (S := {w | oneEdge.IsEnd w ∧ oneEdge.ccwAngle w < oneEdge.ccwAngle 0})
    (fun h => lt_irrefl _ h.2) (fun h => by
    have h2 := h.2
    rw [ccwAngle_one, ccwAngle_zero] at h2
    linarith [Real.pi_pos]), ncard_empty]

theorem endIndex_one : oneEdge.endIndex 1 = 1 := by
  rw [MetricRibbonTree.endIndex, eq_zero2
    (S := {w | oneEdge.IsEnd w ∧ oneEdge.ccwAngle w < oneEdge.ccwAngle 1}) ⟨isEnd_oneEdge 0, by
    rw [ccwAngle_zero, ccwAngle_one]; exact Real.pi_pos⟩ (fun h => lt_irrefl _ h.2),
    ncard_singleton]

theorem endsAbove_oneEdge (u v : Fin 2) (h : G2.Adj u v) : oneEdge.endsAbove u v = {1} := by
  have he : s(u, v) = s(1, 0) := (G2_edge (e := s(u, v)) h).trans Sym2.eq_swap
  rw [MetricRibbonTree.endsAbove, he]
  refine eq_singleton_iff_unique_mem.2 ⟨⟨isEnd_oneEdge 1, not_reachable⟩, ?_⟩
  exact Fin.forall_fin_two.2 ⟨fun hw => absurd (SimpleGraph.Reachable.refl _) hw.2, fun _ => rfl⟩

/-- Test (labels): on the one-edge tree, the edge has left label `ℓ = 0` and right label `r = 1`
(so a gradient tree on it is a flow line of `∇(f₁ - f₀)`).
Catalogue: rt-con-orientation-labeling-ribbon-tree. -/
theorem labels_oneEdge (u v : Fin 2) (h : G2.Adj u v) :
    oneEdge.leftLabel u v = 0 ∧ oneEdge.rightLabel u v = 1 := by
  have hA := endsAbove_oneEdge u v h
  constructor
  · rw [MetricRibbonTree.leftLabel, eq_zero2 (S := {w | oneEdge.IsEnd w ∧
        ∀ w' ∈ oneEdge.endsAbove u v, oneEdge.endIndex w < oneEdge.endIndex w'})
      ⟨isEnd_oneEdge 0, fun w' hw' => by
        rw [hA, mem_singleton_iff] at hw'
        rw [hw', endIndex_zero, endIndex_one]
        exact one_pos⟩
      (fun h1 => lt_irrefl _ (h1.2 1 (by rw [hA]; exact mem_singleton 1))), ncard_singleton]
    rfl
  · rw [MetricRibbonTree.rightLabel, eq_pair2 (S := {w | oneEdge.IsEnd w ∧
        ∃ w' ∈ oneEdge.endsAbove u v, oneEdge.endIndex w ≤ oneEdge.endIndex w'})
      ⟨isEnd_oneEdge 0, 1, by rw [hA]; exact mem_singleton 1, by rw [endIndex_zero]; omega⟩
      ⟨isEnd_oneEdge 1, 1, by rw [hA]; exact mem_singleton 1, le_rfl⟩, ncard_pair (by decide)]
    rfl

/-- The star `0 — 1, 0 — 2, 0 — 3` on `Fin 4`. -/
abbrev G4 : SimpleGraph (Fin 4) := SimpleGraph.starGraph 0

theorem G4_ncard (v : Fin 4) : (G4.neighborSet v).ncard = if v = 0 then 3 else 1 := by
  rw [Set.ncard_eq_toFinset_card']
  revert v
  decide

theorem G4_edge {e : Sym2 (Fin 4)} (he : e ∈ G4.edgeSet) : ∃ a ≠ 0, e = s(0, a) := by
  revert he
  refine Sym2.ind (fun x y => ?_) e
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.starGraph_adj]
  rintro ⟨hxy, rfl | rfl⟩
  · exact ⟨y, hxy.symm, rfl⟩
  · exact ⟨x, hxy, Sym2.eq_swap⟩

/-- The angle `2π/3`. -/
def θ₃ : ℝ := 2 * Real.pi / 3

theorem θ₃_pos : 0 < θ₃ := by unfold θ₃; positivity

theorem θ₃_lt_pi : θ₃ < Real.pi := by unfold θ₃; linarith [Real.pi_pos]

/-- The vertex positions `0 ↦ 0`, `1 ↦ 1`, `2 ↦ e^{2πi/3}`, `3 ↦ e^{-2πi/3} = e^{4πi/3}`. -/
def pos4 : Fin 4 → ℂ :=
  ![0, 1, Complex.exp (θ₃ * Complex.I), Complex.exp ((-θ₃ : ℝ) * Complex.I)]

theorem arg_pos4_two : Complex.arg (pos4 2) = θ₃ := by
  rw [show pos4 2 = Complex.exp (θ₃ * Complex.I) from rfl, Complex.arg_exp_mul_I,
    toIocMod_eq_self]
  constructor <;> linarith [θ₃_pos, θ₃_lt_pi, Real.pi_pos]

theorem arg_pos4_three : Complex.arg (pos4 3) = -θ₃ := by
  rw [show pos4 3 = Complex.exp ((-θ₃ : ℝ) * Complex.I) from rfl, Complex.arg_exp_mul_I,
    toIocMod_eq_self]
  constructor <;> linarith [θ₃_pos, θ₃_lt_pi, Real.pi_pos]

theorem norm_pos4 {v : Fin 4} (hv : v ≠ 0) : ‖pos4 v‖ = 1 := by
  fin_cases v
  · exact absurd rfl hv
  · simp [pos4]
  · exact Complex.norm_exp_ofReal_mul_I _
  · exact Complex.norm_exp_ofReal_mul_I _

theorem pos4_zero : pos4 0 = 0 := rfl

theorem arg_pos4_one : Complex.arg (pos4 1) = 0 := Complex.arg_one

theorem pos4_injective : Function.Injective pos4 := by
  have hn : ∀ v : Fin 4, v ≠ 0 → pos4 v ≠ pos4 0 := fun v hv h => by
    have := norm_pos4 hv
    rw [h, pos4_zero, norm_zero] at this
    exact zero_ne_one this
  have ha : ∀ v w : Fin 4, Complex.arg (pos4 v) ≠ Complex.arg (pos4 w) → pos4 v ≠ pos4 w :=
    fun v w h e => h (congrArg _ e)
  intro a b h
  fin_cases a <;> fin_cases b
  all_goals first
    | rfl
    | exact absurd h (hn _ (by decide))
    | exact absurd h.symm (hn _ (by decide))
    | exact absurd h (ha _ _ (by
        simp only [Fin.reduceFinMk, Fin.isValue, arg_pos4_one, arg_pos4_two, arg_pos4_three]
        linarith [θ₃_pos]))

/-- A point of `[0, a]` with `‖a‖ = 1` is `t • a`, `t = ‖z‖`. -/
theorem eq_norm_smul_of_mem_segment {a z : ℂ} (ha : ‖a‖ = 1) (hz : z ∈ segment ℝ 0 a) :
    z = (‖z‖ : ℝ) • a := by
  obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := (segment_eq_image' ℝ (0 : ℂ) a).subset hz
  simp [ha, abs_of_nonneg ht0]

theorem segment_inter_segment {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    segment ℝ 0 a ∩ segment ℝ 0 b ⊆ {0} := by
  rintro z ⟨hza, hzb⟩
  rw [mem_singleton_iff]
  by_contra hz
  have hn : (‖z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hz
  have h := (eq_norm_smul_of_mem_segment ha hza).symm.trans (eq_norm_smul_of_mem_segment hb hzb)
  exact hab (smul_right_injective ℂ hn h)

theorem eq_of_mem_segment_of_norm {a z : ℂ} (ha : ‖a‖ = 1) (hz : z ∈ segment ℝ 0 a)
    (hz1 : ‖z‖ = 1) : z = a := by
  rw [eq_norm_smul_of_mem_segment ha hz, hz1, one_smul]

theorem segment_inter_sphere' {a : ℂ} (ha : ‖a‖ = 1) :
    segment ℝ 0 a ∩ Metric.sphere 0 1 = {a} := by
  ext z
  simp only [mem_inter_iff, mem_sphere_zero_iff_norm, mem_singleton_iff]
  refine ⟨fun h => eq_of_mem_segment_of_norm ha h.1 h.2, ?_⟩
  rintro rfl
  exact ⟨right_mem_segment ℝ _ _, ha⟩

/-- The straight arc of an edge. -/
def arc4 (e : Sym2 (Fin 4)) : Set ℂ :=
  Sym2.lift ⟨fun u v => segment ℝ (pos4 u) (pos4 v), fun _ _ => segment_symm ℝ _ _⟩ e

theorem arc4_mk (u v : Fin 4) : arc4 s(u, v) = segment ℝ (pos4 u) (pos4 v) := rfl

theorem pos4_mem_closedBall (v : Fin 4) : pos4 v ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff]
  by_cases hv : v = 0
  · rw [hv, pos4_zero, norm_zero]; exact zero_le_one
  · exact (norm_pos4 hv).le

theorem isEnd4_iff (v : Fin 4) : (G4.neighborSet v).ncard = 1 ↔ v ≠ 0 := by
  rw [G4_ncard]; split_ifs with h <;> simp [h]

/-- The based metric ribbon tree with three spokes (`d = 2`): center `0 ↦ 0`, root `1 ↦ 1`, ends
`2 ↦ e^{2πi/3}`, `3 ↦ e^{4πi/3}`, straight arcs. -/
abbrev threeSpoke : MetricRibbonTree 2 where
  V := Fin 4
  graph := G4
  isTree := SimpleGraph.isTree_starGraph 0
  valence_ne_two v := by rw [G4_ncard]; split_ifs <;> decide
  card_ends := by
    have : {v : Fin 4 | (G4.neighborSet v).ncard = 1} = {1, 2, 3} := by
      ext v; rw [mem_ofPred_eq, isEnd4_iff]; revert v; decide
    rw [this, ncard_insert_of_notMem (by decide), ncard_pair (by decide)]
  pos := pos4
  pos_injective := pos4_injective
  arc e := arc4 e
  isArc u v h := ⟨Path.segment _ _, Path.segment_injective_of_ne
    (fun e => h.ne (pos4_injective e)), by rw [Path.range_segment]; rfl⟩
  arc_subset e := by
    obtain ⟨a, -, he⟩ := G4_edge e.2
    rw [he, arc4_mk]
    exact (convex_closedBall (0 : ℂ) 1).segment_subset (pos4_mem_closedBall _)
      (pos4_mem_closedBall _)
  arc_inter e e' hne := by
    obtain ⟨a, ha, he⟩ := G4_edge e.2
    obtain ⟨b, hb, he'⟩ := G4_edge e'.2
    have hab : a ≠ b := fun h => hne (Subtype.ext (he.trans (h ▸ he'.symm)))
    rw [he, he', arc4_mk, arc4_mk, pos4_zero]
    refine (segment_inter_segment (norm_pos4 ha) (norm_pos4 hb)
      (fun h => hab (pos4_injective h))).trans ?_
    rintro _ rfl
    exact ⟨0, ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩, pos4_zero⟩
  mem_of_pos_mem_arc e v hv := by
    obtain ⟨a, ha, he⟩ := G4_edge e.2
    change pos4 v ∈ arc4 e.1 at hv
    rw [he] at hv ⊢
    rw [arc4_mk, pos4_zero] at hv
    by_cases hv0 : v = 0
    · rw [hv0]; exact Sym2.mem_mk_left _ _
    · rw [pos4_injective (eq_of_mem_segment_of_norm (norm_pos4 ha) hv (norm_pos4 hv0))]
      exact Sym2.mem_mk_right _ _
  arc_inter_sphere e := by
    obtain ⟨a, ha, he⟩ := G4_edge e.2
    rw [he, arc4_mk, pos4_zero, segment_inter_sphere' (norm_pos4 ha)]
    have : {v | v ∈ s(0, a) ∧ (G4.neighborSet v).ncard = 1} = {a} := by
      ext v
      simp only [mem_ofPred_eq, Sym2.mem_iff, isEnd4_iff, mem_singleton_iff]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · exact absurd rfl h
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, ha⟩
    rw [this, image_singleton]
  root := 1
  root_end := (isEnd4_iff 1).2 (by decide)
  len _ := 1
  len_pos _ := one_pos

theorem isEnd_threeSpoke (v : Fin 4) : threeSpoke.IsEnd v ↔ v ≠ 0 := isEnd4_iff v

theorem ccwAngle_threeSpoke (v : Fin 4) :
    threeSpoke.ccwAngle v = toIcoMod Real.two_pi_pos 0 (Complex.arg (pos4 v)) := by
  show toIcoMod _ 0 (Complex.arg (pos4 v / pos4 1)) = _
  rw [show pos4 1 = 1 from rfl, div_one]

theorem ccwAngle_three_one : threeSpoke.ccwAngle 1 = 0 := by
  rw [ccwAngle_threeSpoke, arg_pos4_one, toIcoMod_eq_self]
  exact ⟨le_rfl, by linarith [Real.two_pi_pos]⟩

theorem ccwAngle_three_two : threeSpoke.ccwAngle 2 = θ₃ := by
  rw [ccwAngle_threeSpoke, arg_pos4_two, toIcoMod_eq_self]
  exact ⟨θ₃_pos.le, by linarith [θ₃_lt_pi, Real.pi_pos]⟩

theorem ccwAngle_three_three : threeSpoke.ccwAngle 3 = 2 * θ₃ := by
  rw [ccwAngle_threeSpoke, arg_pos4_three, toIcoMod_eq_iff]
  refine ⟨⟨by linarith [θ₃_pos], by unfold θ₃; linarith [Real.pi_pos]⟩, -1, ?_⟩
  unfold θ₃
  simp only [Int.reduceNeg, neg_smul, one_smul]
  ring

theorem ccwAngle_three_zero : threeSpoke.ccwAngle 0 = 0 := by
  rw [ccwAngle_threeSpoke, pos4_zero, Complex.arg_zero, toIcoMod_eq_self]
  exact ⟨le_rfl, by linarith [Real.two_pi_pos]⟩

theorem ccwAngle_three (w : Fin 4) : threeSpoke.ccwAngle w = ![0, 0, θ₃, 2 * θ₃] w := by
  fin_cases w <;> simp only [Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one]
  · exact ccwAngle_three_zero
  · exact ccwAngle_three_one
  · exact ccwAngle_three_two
  · exact ccwAngle_three_three

theorem endIndex_three_one : threeSpoke.endIndex 1 = 0 := by
  rw [MetricRibbonTree.endIndex, ncard_eq_zero]
  ext w
  simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt, isEnd_threeSpoke,
    ccwAngle_three]
  have := θ₃_pos
  fin_cases w <;> simp [this.le]

/-- Test (counterclockwise numbering, `d = 2`): the end `e^{2πi/3}` has index `1`.
Catalogue: rt-con-orientation-labeling-ribbon-tree. -/
theorem endIndex_three_two : threeSpoke.endIndex 2 = 1 := by
  rw [MetricRibbonTree.endIndex, ncard_eq_one]
  refine ⟨1, ?_⟩
  ext w
  simp only [mem_ofPred_eq, mem_singleton_iff, isEnd_threeSpoke, ccwAngle_three]
  have := θ₃_pos
  fin_cases w <;> simp [this]

theorem endIndex_three_three : threeSpoke.endIndex 3 = 2 := by
  rw [MetricRibbonTree.endIndex, ncard_eq_two]
  refine ⟨1, 2, by decide, ?_⟩
  ext w
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, isEnd_threeSpoke, ccwAngle_three]
  have := θ₃_pos
  fin_cases w <;> simp [this]

/-- In the tree minus the spoke `{0, a}`, the end `a` is isolated. -/
theorem not_reachable_spoke {a x : Fin 4} (ha : a ≠ 0) (hx : a ≠ x) :
    ¬ (G4.deleteEdges {s(0, a)}).Reachable a x := by
  refine SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hx ?_
  ext y
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, mem_singleton_iff,
    mem_empty_iff_false, iff_false, not_and, not_not]
  revert a x y
  decide

/-- In the tree minus the spoke `{0, a}`, the other vertices stay connected. -/
theorem reachable_spoke {a x y : Fin 4} (hx : x ≠ a) (hy : y ≠ a) :
    (G4.deleteEdges {s(0, a)}).Reachable x y := by
  have h0 : ∀ z, z ≠ a → (G4.deleteEdges {s(0, a)}).Reachable z 0 := by
    clear hx hy
    intro z hz
    by_cases hz0 : z = 0
    · rw [hz0]
    · refine SimpleGraph.Adj.reachable ?_
      rw [SimpleGraph.deleteEdges_adj, mem_singleton_iff]
      revert z a
      decide
  exact (h0 x hx).trans (h0 y hy).symm

theorem endsAbove_three_spoke {a : Fin 4} (ha : a ≠ 0) (ha1 : a ≠ 1) :
    threeSpoke.endsAbove a 0 = {a} := by
  ext w
  simp only [MetricRibbonTree.endsAbove, mem_ofPred_eq, mem_singleton_iff, isEnd_threeSpoke]
  rw [show s(a, 0) = s(0, a) from Sym2.eq_swap]
  by_cases hw : w = a
  · subst hw
    exact ⟨fun _ => rfl, fun _ => ⟨ha, not_reachable_spoke ha ha1⟩⟩
  · exact ⟨fun h => absurd (reachable_spoke hw (Ne.symm ha1)) h.2, fun h => absurd h hw⟩

theorem endsAbove_three_root : threeSpoke.endsAbove 0 1 = {2, 3} := by
  ext w
  simp only [MetricRibbonTree.endsAbove, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff,
    isEnd_threeSpoke]
  have hr : ∀ w : Fin 4, w ≠ 1 → ¬ (G4.deleteEdges {s(0, 1)}).Reachable w 1 :=
    fun w hw h => not_reachable_spoke (by decide) (Ne.symm hw) h.symm
  fin_cases w <;> simp only [Fin.reduceFinMk, Fin.isValue, Fin.zero_eta, Fin.mk_one]
  · simp
  · simp
  · exact ⟨fun _ => by simp, fun _ => ⟨by decide, hr 2 (by decide)⟩⟩
  · exact ⟨fun _ => by simp, fun _ => ⟨by decide, hr 3 (by decide)⟩⟩

/-- Test (labels, `d = 2`, counterclockwise handedness): the edge `2 → 0` at the end
`e^{2πi/3}` (index `1`) has `(ℓ, r) = (0, 1)`.
Catalogue: rt-con-orientation-labeling-ribbon-tree. -/
theorem labels_three_two :
    threeSpoke.leftLabel 2 0 = 0 ∧ threeSpoke.rightLabel 2 0 = 1 := by
  rw [MetricRibbonTree.leftLabel, MetricRibbonTree.rightLabel,
    endsAbove_three_spoke (by decide) (by decide)]
  constructor
  · rw [ncard_eq_one.2 ⟨1, by
      ext w
      simp only [mem_ofPred_eq, mem_singleton_iff, forall_eq, isEnd_threeSpoke]
      fin_cases w <;> simp [endIndex_three_one, endIndex_three_two, endIndex_three_three]⟩]
    decide
  · rw [ncard_eq_two.2 ⟨1, 2, by decide, by
      ext w
      simp only [mem_ofPred_eq, mem_singleton_iff, exists_eq_left, isEnd_threeSpoke,
        mem_insert_iff]
      fin_cases w <;> simp [endIndex_three_one, endIndex_three_two, endIndex_three_three]⟩]
    decide

/-- Test (labels, `d = 2`, counterclockwise handedness): the edge `3 → 0` at the end
`e^{4πi/3}` (index `2`) has `(ℓ, r) = (1, 2)`.
Catalogue: rt-con-orientation-labeling-ribbon-tree. -/
theorem labels_three_three :
    threeSpoke.leftLabel 3 0 = 1 ∧ threeSpoke.rightLabel 3 0 = 2 := by
  rw [MetricRibbonTree.leftLabel, MetricRibbonTree.rightLabel,
    endsAbove_three_spoke (by decide) (by decide)]
  constructor
  · rw [ncard_eq_two.2 ⟨1, 2, by decide, by
      ext w
      simp only [mem_ofPred_eq, mem_singleton_iff, forall_eq, isEnd_threeSpoke,
        mem_insert_iff]
      fin_cases w <;> simp [endIndex_three_one, endIndex_three_two, endIndex_three_three]⟩]
    decide
  · rw [ncard_eq_three.2 ⟨1, 2, 3, by decide, by decide, by decide, by
      ext w
      simp only [mem_ofPred_eq, mem_singleton_iff, exists_eq_left, isEnd_threeSpoke,
        mem_insert_iff]
      fin_cases w <;> simp [endIndex_three_one, endIndex_three_two, endIndex_three_three]⟩]
    decide

/-- Test (labels, `d = 2`): the root edge `0 → 1` has `(ℓ, r) = (0, d) = (0, 2)`.
Catalogue: rt-con-orientation-labeling-ribbon-tree. -/
theorem labels_three_root :
    threeSpoke.leftLabel 0 1 = 0 ∧ threeSpoke.rightLabel 0 1 = 2 := by
  rw [MetricRibbonTree.leftLabel, MetricRibbonTree.rightLabel, endsAbove_three_root]
  constructor
  · rw [ncard_eq_one.2 ⟨1, by
      ext w
      simp only [mem_ofPred_eq, mem_singleton_iff, mem_insert_iff, forall_eq_or_imp, forall_eq,
        isEnd_threeSpoke]
      fin_cases w <;> simp [endIndex_three_one, endIndex_three_two, endIndex_three_three]⟩]
    decide
  · rw [ncard_eq_three.2 ⟨1, 2, 3, by decide, by decide, by decide, by
      ext w
      simp only [mem_ofPred_eq, mem_singleton_iff, mem_insert_iff, exists_eq_or_imp,
        exists_eq_left, isEnd_threeSpoke]
      fin_cases w <;> simp [endIndex_three_one, endIndex_three_two, endIndex_three_three]⟩]
    decide

/-- The logistic curve `σ(t) = 1/(1 + e⁻ᵗ)`. -/
def logistic (t : ℝ) : ℝ := (1 + Real.exp (-t))⁻¹

/-- `F = x²/2 - x³/3`, with `∇F = x - x²`, critical points `0` and `1`. -/
def cubicF (x : ℝ) : ℝ := x ^ 2 / 2 - x ^ 3 / 3

/-- The functions `f₀ = 0`, `f₁ = F`. -/
def fPair : ZMod (1 + 1) → ℝ → ℝ := fun i => if i = 0 then 0 else cubicF

/-- The open sets `U₀ = U₁ = ℝ`. -/
def hOne : ZMod (1 + 1) → ℝ → ℝ := fun _ _ => 1

theorem hasDerivAt_cubicF (x : ℝ) : HasDerivAt cubicF (x - x ^ 2) x :=
  (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv
    (by norm_num)

theorem hasDerivAt_logistic (t : ℝ) : HasDerivAt logistic (logistic t - logistic t ^ 2) t := by
  have h1 : HasDerivAt (fun s => 1 + Real.exp (-s)) (-Real.exp (-t)) t :=
    (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg (x := t))).const_add 1).congr_deriv
      (by ring)
  have hne : (1 + Real.exp (-t)) ≠ 0 := by positivity
  refine (h1.inv hne).congr_deriv ?_
  simp only [logistic]
  field_simp
  ring

theorem tendsto_logistic_atTop : Tendsto logistic atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 1)).add
    Real.tendsto_exp_neg_atTop_nhds_zero).inv₀ (by norm_num)
  show Tendsto (fun t : ℝ => (1 + Real.exp (-t))⁻¹) atTop (𝓝 1)
  simpa using h

theorem tendsto_logistic_atBot : Tendsto logistic atBot (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1
    (Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop))

theorem fPair_sub : fPair 1 - fPair 0 = cubicF := by
  have h10 : (1 : ZMod (1 + 1)) ≠ 0 := by decide
  funext x
  simp [fPair, h10]

theorem mfderiv_cubicF_eq_zero {x : ℝ} (hx : x - x ^ 2 = 0) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) cubicF x = 0 := by
  rw [(hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_cubicF x).hasFDerivAt).mfderiv, hx]
  simp
  rfl

theorem edgeInterval_oneEdge (h : oneEdge.graph.Adj 1 0) : oneEdge.edgeInterval 1 0 h = univ :=
  eq_univ_of_forall fun _ => ⟨Or.inl (isEnd_oneEdge 1), Or.inl rfl⟩

/-- Test (`d = 1`: gradient trees are flow lines of `∇(f₁ - f₀)` between critical points): the
logistic curve, from the critical point `0` of `F = f₁ - f₀` at the end to the critical point `1`
at the root, is a gradient tree on the one-edge tree.
Catalogue: rt-def-gradient-tree. -/
theorem isGradientTree_logistic :
    IsGradientTree 𝓘(ℝ, ℝ) stdMetric hOne fPair oneEdge ![1, 0] (fun _ => logistic) := by
  have hcrit : ∀ u : Fin 2, (![1, 0] : Fin 2 → ℝ) u - (![1, 0] : Fin 2 → ℝ) u ^ 2 = 0 :=
    Fin.forall_fin_two.2 ⟨by simp, by simp⟩
  have key : ∀ u v : Fin 2, G2.Adj u v → u ≠ 0 → u = 1 ∧ v = 0 := by decide
  refine ⟨fun u v huv _ => ?_, fun u v huv hT => ?_⟩
  · obtain ⟨hl, hr⟩ := labels_oneEdge u v huv
    rw [hl, hr, fPair_sub]
    exact ⟨(hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_cubicF _).hasFDerivAt).mdifferentiableAt,
      mfderiv_cubicF_eq_zero (hcrit u), one_pos, one_pos⟩
  · have hu0 : u ≠ 0 := fun h0 => hT.2 (by subst h0; exact SimpleGraph.Reachable.refl _)
    obtain ⟨rfl, rfl⟩ := key u v huv hu0
    obtain ⟨hl, hr⟩ := labels_oneEdge 1 0 huv
    rw [hl, hr, fPair_sub, edgeInterval_oneEdge]
    exact ⟨isGradientTrajectoryOn_of_hasDerivAt uniqueDiffOn_univ
        fun t _ => ⟨_, hasDerivAt_logistic t, hasDerivAt_cubicF _⟩,
      fun _ _ => ⟨one_pos, one_pos⟩, fun _ => tendsto_logistic_atBot,
      fun h => absurd (isEnd_oneEdge 1) h, fun _ => tendsto_logistic_atTop, fun h => (h rfl).elim⟩

/-- The gradient tree on the one-edge tree (`d = 1`): the logistic flow line of `∇F`,
`F = x²/2 - x³/3` on `ℝ`, from the nondegenerate critical point `0` to the critical point `1`.
Catalogue: rt-def-gradient-tree. -/
def logisticGradientTree : GradientTree 𝓘(ℝ, ℝ) stdMetric hOne fPair :=
  ⟨oneEdge, ![1, 0], fun _ => logistic, isGradientTree_logistic⟩

/-- Non-instance (direction of the edge flow): the reversed curve `σ(-t)`, from `1` at the end to
`0` at the root, is not a gradient tree: it is a flow line of `-∇(f₁ - f₀)`.
Catalogue: rt-def-gradient-tree. -/
theorem not_isGradientTree_reversed :
    ¬ IsGradientTree 𝓘(ℝ, ℝ) stdMetric hOne fPair oneEdge ![0, 1] (fun _ t => logistic (-t)) := by
  rintro ⟨-, hE⟩
  have huv : oneEdge.graph.Adj 1 0 := (G2_adj 1 0).2 (by decide)
  obtain ⟨htraj, -⟩ := hE 1 0 huv isTowardRoot_oneEdge.1
  obtain ⟨hl, hr⟩ := labels_oneEdge 1 0 huv
  rw [hl, hr, fPair_sub, edgeInterval_oneEdge] at htraj
  obtain ⟨-, -, hw⟩ := htraj 0 (mem_univ _)
  have hγ : HasDerivAt (fun t => logistic (-t)) ((logistic (-0) - logistic (-0) ^ 2) * -1) 0 :=
    (hasDerivAt_logistic (-0)).comp 0 (hasDerivAt_neg (x := 0))
  have hγm := hasMFDerivAt_iff_hasFDerivAt.2 hγ.hasFDerivAt
  rw [mfderivWithin_univ, hγm.mfderiv,
    (hasMFDerivAt_iff_hasFDerivAt.2 (hasDerivAt_cubicF _).hasFDerivAt).mfderiv] at hw
  have h := (stdMetric_inner _ _ _).symm.trans (hw 1)
  have hσ : logistic 0 = 1 / 2 := by norm_num [logistic]
  change (ContinuousLinearMap.toSpanSingleton ℝ _ : ℝ →L[ℝ] ℝ) 1 * 1 =
    (ContinuousLinearMap.toSpanSingleton ℝ _ : ℝ →L[ℝ] ℝ) 1 at h
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, mul_one,
    neg_zero, hσ] at h
  norm_num at h

end Manifold.GradientTreeSanity
