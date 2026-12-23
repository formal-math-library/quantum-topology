/-
The distance of bare maps up to reparametrisation.
-/
import Canon.Lemmas.BareCurves.CurveCharts
import Canon.Lemmas.BareCurves.Distance.Families
import Canon.Lemmas.BareCurves.Distance.Homeomorphisms
import Canon.Lemmas.BareCurves.Distance.Surfaces

/-!
# The distance of bare maps up to reparametrisation

Two bare maps are near if a diffeomorphism of their domains that is nearly conformal carries one
nearly to the other.

## Main definitions

* `BareCurves.IsWithinMap`: the maps are within `r` up to reparametrisation.
* `BareCurves.mapDist`: the distance, at most one half.

## Main results

* `BareCurves.mapDist_le_add`: near maps have nearly the same distance from a third map.
* `BareCurves.mapDist_eq_of_isIsomorphic`: the distance does not see reparametrisations.
* `BareCurves.isIsomorphic_of_mapDist_eq_zero`: maps at distance zero are isomorphic.
* `BareCurves.IsChart.locallyLipschitzOn_mapDist`: the distance is Lipschitz along charts.
-/

open BorderedRiemannSurface (IsHolomorphic)
open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {V : Type} [NormedAddCommGroup V] {X : Type} [TopologicalSpace X] {L : Set X}

/-- The bare map `v` is **within `r`** of `u` up to reparametrisation. -/
def IsWithinMap (w : X → V) (r : ℝ) (v u : BareMap L) : Prop :=
  ∃ φ : v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier,
    (∀ p, ‖w (v.toFun p) - w (u.toFun (φ p))‖ ≤ r) ∧ ∀ p, IsConformalUpTo r (surfaceDeriv φ p)

/-- **The distance** of bare maps up to reparametrisation, at most one half. -/
def mapDist (w : X → V) (v u : BareMap L) : ℝ :=
  sInf (insert (1 / 2) {r | 0 ≤ r ∧ IsWithinMap w r v u})

variable {w : X → V} {v v' u : BareMap L} {r s : ℝ}

theorem mapDist_nonneg : 0 ≤ mapDist w v u :=
  Real.sInf_nonneg fun r hr => by
    obtain rfl | hr := hr
    · norm_num
    · exact hr.1

theorem bddBelow_mapDist : BddBelow (insert (1 / 2) {r | 0 ≤ r ∧ IsWithinMap w r v u}) :=
  ⟨0, fun r hr => by
    obtain rfl | hr := hr
    · norm_num
    · exact hr.1⟩

theorem mapDist_le_half : mapDist w v u ≤ 1 / 2 :=
  csInf_le bddBelow_mapDist (mem_insert _ _)

theorem mapDist_le (hr : 0 ≤ r) (h : IsWithinMap w r v u) : mapDist w v u ≤ r :=
  csInf_le bddBelow_mapDist (mem_insert_of_mem _ ⟨hr, h⟩)

theorem exists_isWithinMap (h : mapDist w v u < r) (hr : r ≤ 1 / 2) :
    ∃ s, 0 ≤ s ∧ s < r ∧ IsWithinMap w s v u := by
  obtain ⟨s, hs, hsr⟩ := exists_lt_of_csInf_lt (insert_nonempty _ _) h
  obtain rfl | hs := hs
  · exact absurd hsr hr.not_gt
  · exact ⟨s, hs.1, hsr, hs.2⟩

/-- Near maps have near distances. -/
theorem mapDist_le_add (hs : 0 ≤ s) (h : IsWithinMap w s v' v) :
    mapDist w v' u ≤ mapDist w v u + 3 * s := by
  obtain hv | hv := (mapDist_le_half (w := w) (v := v) (u := u)).eq_or_lt
  · rw [hv]
    exact mapDist_le_half.trans (by linarith)
  refine le_of_forall_gt_imp_ge_of_dense fun r hr => ?_
  obtain ⟨r', hr0, hr1, φ, h1, h2⟩ := exists_isWithinMap (r := min (r - 3 * s) (1 / 2))
    (lt_min (by linarith) hv) (min_le_right _ _)
  obtain ⟨τ, h3, h4⟩ := h
  have h5 := hr1.trans_le (min_le_left _ _)
  have h6 := hr1.trans_le (min_le_right _ _)
  refine (mapDist_le (r := r' + 3 * s) (by positivity) ⟨τ.trans φ, fun p => ?_, fun p => ?_⟩).trans
    (by linarith)
  · refine (norm_sub_le_norm_sub_add_norm_sub _ (w (v.toFun (τ p))) _).trans ?_
    have h7 := h1 (τ p)
    have h8 := h3 p
    simp only [Diffeomorph.coe_trans, Function.comp_apply]
    linarith
  · have h7 : surfaceDeriv (τ.trans φ) p = (surfaceDeriv φ (τ p)).comp (surfaceDeriv τ p) :=
      mfderiv_comp p (φ.mdifferentiable (by simp) (τ p)) (τ.mdifferentiable (by simp) p)
    rw [h7]
    exact (h2 (τ p)).comp (by linarith) (h4 p) hs

/-- Isomorphic maps have the same distance. -/
theorem mapDist_eq_of_isIsomorphic (h : v'.IsIsomorphic v) : mapDist w v' u = mapDist w v u := by
  have key {v v' : BareMap L} (h : v'.IsIsomorphic v) : mapDist w v' u ≤ mapDist w v u := by
    obtain ⟨e, he, hev⟩ := h
    refine (mapDist_le_add le_rfl ⟨e, fun p => ?_, fun p b => ?_⟩).trans (by simp)
    · simp [← hev]
    · simp [surfaceDeriv_turn he]
  obtain ⟨e, he, hev⟩ := h
  exact (key ⟨e, he, hev⟩).antisymm (key ⟨e.symm, ⟨he.2, he.1⟩, by
    rw [← hev]
    exact funext fun q => congrArg v.toFun (e.apply_symm_apply q)⟩)

/-- **Maps at distance zero are isomorphic**, if their fibres are totally disconnected. -/
theorem isIsomorphic_of_mapDist_eq_zero (hw : Continuous w) (hw' : Function.Injective w)
    (hv : ∀ x, IsTotallyDisconnected (v.toFun ⁻¹' {x}))
    (hu : ∀ x, IsTotallyDisconnected (u.toFun ⁻¹' {x})) (h : mapDist w v u = 0) :
    v.IsIsomorphic u := by
  have h1 (n : ℕ) : ∃ φ : v.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier,
      (∀ p, ‖w (v.toFun p) - w (u.toFun (φ p))‖ ≤ 1 / (n + 2)) ∧
        ∀ p, IsConformalUpTo (1 / (n + 2)) (surfaceDeriv φ p) := by
    obtain ⟨s, hs, hsn, φ, h2, h3⟩ := exists_isWithinMap (w := w) (v := v) (u := u)
      (r := 1 / (n + 2)) (by rw [h]; positivity) (by
        rw [div_le_div_iff_of_pos_left] <;> linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    exact ⟨φ, fun p => (h2 p).trans hsn.le, fun p b => (h3 p b).trans (by gcongr)⟩
  choose φ h2 h3 using h1
  have hlim (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in hyperfilter ℕ, (1 : ℝ) / (n + 2) < ε := by
    refine Nat.hyperfilter_le_atTop ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const hε] with n hn
    exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) v.carrier
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have hf {v : BareMap L} (hv : ∀ x, IsTotallyDisconnected (v.toFun ⁻¹' {x})) (y : V) :
      IsTotallyDisconnected ((w ∘ v.toFun) ⁻¹' {y}) := fun C hC hC' x hx x' hx' =>
    hv (v.toFun x) C (fun x' hx' => hw' (Eq.trans (hC hx') (Eq.symm (hC hx)))) hC' hx hx'
  obtain ⟨e, he, hlim', hlim''⟩ := exists_homeomorph_of_eventually_dist_lt (hyperfilter ℕ)
    (hw.comp v.continuous_toFun) (hw.comp u.continuous_toFun) (hf hv) (hf hu)
    (fun n => (φ n).toHomeomorph) fun ε hε => (hlim ε hε).mono fun n hn p => by
      rw [dist_eq_norm]
      exact (h2 n p).trans_lt hn
  have hb (p : v.carrier) : e p ∈ (𝓡∂ 2).boundary u.carrier ↔ p ∈ (𝓡∂ 2).boundary v.carrier := by
    rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.boundary_eq_modelBoundary]
    exact TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding p
  have h4 : IsHolomorphic e := isHolomorphic_of_isConformalUpTo (l := (hyperfilter ℕ : Filter ℕ))
    (φ := fun n => φ n) (fun n => (φ n).contMDiff) (fun n => (φ n).injective)
    (fun n p hp => (BorderedRiemannSurface.apply_mem_interior_iff (φ n) p).2 hp) e.continuous hlim'
    fun r hr => (hlim r hr).mono fun n hn p b => (h3 n p b).trans (by gcongr)
  have h5 : IsHolomorphic e.symm := isHolomorphic_of_isConformalUpTo
    (l := (hyperfilter ℕ : Filter ℕ)) (φ := fun n => (φ n).symm)
    (fun n => (φ n).symm.contMDiff) (fun n => (φ n).symm.injective)
    (fun n p hp => (BorderedRiemannSurface.apply_mem_interior_iff (φ n).symm p).2 hp)
    e.symm.continuous hlim'' fun r hr => (hlim (r / 3) (by positivity)).mono fun n hn p => by
      have h5 := (h3 n ((φ n).symm p)).symm (D' := surfaceDeriv (φ n).symm p) ⟨by positivity, by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩
        (DFunLike.congr_fun (surfaceDeriv_symm_comp (φ n).symm p)) fun b => by
          have h6 := surfaceDeriv_symm_comp (φ n) ((φ n).symm p)
          rw [(φ n).apply_symm_apply] at h6
          exact DFunLike.congr_fun h6 b
      exact fun b => (h5 b).trans (by gcongr; linarith)
  exact ⟨⟨e.toEquiv, contMDiff_of_isHolomorphic h4 fun p => (hb p).2,
    contMDiff_of_isHolomorphic h5 fun q hq => (hb (e.symm q)).1 (by
      rwa [e.apply_symm_apply])⟩, ⟨h4, h5⟩, funext fun p => hw' (he p)⟩

/-- **The distance is Lipschitz along charts.** -/
theorem IsChart.locallyLipschitzOn_mapDist {E X P V F M : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {u₀ : BareMap (range i)}
    {J' : P → u₀.carrier → EndoField E X} {r : ℝ} {y : V → P} {v : V → BareMap (range i)}
    {θ : ∀ z, u₀.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ (v z).carrier} (h : IsChart i u₀ J' r y v θ)
    {w : X → F} (hw : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ w) (u : BareMap (range i)) :
    LocallyLipschitzOn (ball 0 r) fun z => mapDist w (v z) u := fun z₀ hz₀ => by
  obtain ⟨j, hj, hθ⟩ := h.exists_surface
  choose C hC N hN D hD h1 using fun p₀ : u₀.carrier => exists_forall_norm_sub_le_mul
    (((hw.comp_contMDiffOn h.contMDiffOn).contMDiffAt ((isOpen_ball.prod isOpen_univ).mem_nhds
      (mk_mem_prod hz₀ (mem_univ p₀)))).of_le (by exact_mod_cast le_top))
  choose C' hC' N' hN' D' hD' h2 using exists_forall_norm_apply_sub_le isOpen_ball hz₀ hj
  obtain ⟨t, -, ht⟩ := isCompact_univ.elim_nhds_subcover (fun p => D p ∩ D' p)
    fun p _ => inter_mem (hD p) (hD' p)
  set K := ∑ p ∈ t, (C p + C' p)
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun p _ => add_nonneg (hC p) (hC' p)
  have hK {p} (hp : p ∈ t) : C p ≤ K ∧ C' p ≤ K := by
    have := Finset.single_le_sum (f := fun p => C p + C' p)
      (fun p _ => add_nonneg (hC p) (hC' p)) hp
    constructor <;> linarith [hC p, hC' p]
  refine ⟨⟨3 * K, by positivity⟩, ball 0 r ∩ ⋂ p ∈ t, (N p ∩ N' p), ?_, ?_⟩
  · exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
      ((Finset.iInter_mem_sets t).2 fun p _ => inter_mem (hN p) (hN' p)))
  refine LipschitzOnWith.of_le_add_mul _ fun z' hz' z hz => ?_
  refine (mapDist_le_add (s := K * ‖z' - z‖) (by positivity)
    ⟨(θ z').symm.trans (θ z), fun q => ?_, fun q b => ?_⟩).trans_eq ?_
  · set p := (θ z').symm q with hp
    have hq : q = θ z' p := ((θ z').apply_symm_apply q).symm
    obtain ⟨p₀, hp₀, hpp⟩ := mem_iUnion₂.1 (ht (mem_univ p))
    have h3 := h1 p₀ z' (mem_iInter₂.1 hz'.2 p₀ hp₀).1 z (mem_iInter₂.1 hz.2 p₀ hp₀).1 p hpp.1
    rw [hq]
    simp only [Diffeomorph.coe_trans, Function.comp_apply, (θ z').symm_apply_apply]
    refine h3.trans ?_
    gcongr
    exact (hK hp₀).1
  · set p := (θ z').symm q with hp
    obtain ⟨p₀, hp₀, hpp⟩ := mem_iUnion₂.1 (ht (mem_univ p))
    have h3 : surfaceDeriv ((θ z').symm.trans (θ z)) q =
        (surfaceDeriv (θ z) p).comp (surfaceDeriv (θ z').symm q) :=
      mfderiv_comp q ((θ z).mdifferentiable (by simp) p) ((θ z').symm.mdifferentiable (by simp) q)
    have h4 (b) : surfaceDeriv (θ z').symm q (surfaceDeriv (θ z') p b) = b := by
      have h4 := surfaceDeriv_symm_comp (θ z') p
      rw [hp, (θ z').apply_symm_apply, ← hp] at h4
      exact DFunLike.congr_fun h4 b
    have h5 : ∀ b, surfaceDeriv (θ z') p (surfaceDeriv (θ z').symm q b) = b :=
      DFunLike.congr_fun (surfaceDeriv_symm_comp (θ z').symm q)
    set b' := surfaceDeriv (θ z').symm q b
    have h6 : surfaceDeriv (θ z').symm q (turn b) = j z' p b' := by
      rw [← h4 (j z' p b')]
      congr 1
      exact (congrArg turn (h5 b).symm).trans (hθ z' hz'.1 p b').symm
    have h7 := h2 p₀ z (mem_iInter₂.1 hz.2 p₀ hp₀).2 z' (mem_iInter₂.1 hz'.2 p₀ hp₀).2 p hpp.2
      (surfaceDeriv (θ z) p) (Function.LeftInverse.injective
        (DFunLike.congr_fun (surfaceDeriv_symm_comp (θ z) p))) (hθ z hz.1 p) b'
    rw [h3, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, h6]
    have h8 : turn (surfaceDeriv (θ z) p b') = surfaceDeriv (θ z) p (j z p b') :=
      (hθ z hz.1 p b').symm
    rw [h8]
    refine h7.trans ?_
    rw [norm_sub_rev]
    gcongr
    exact (hK hp₀).2
  · rw [dist_eq_norm, ← mul_assoc]
    rfl

end BareCurves
