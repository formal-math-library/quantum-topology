/-
Points of the limit of curves are limits of points.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Boxes
import Canon.Lemmas.EmbeddedContact.WeightedCurve.CylinderWeight
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscSum
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Positivity

/-!
# Regular points and limits

Near each point of a curve with multiplicities there are points at which the curve is an immersed
disc. A small disc across it has intersections with all curves that come near to this one.

## Main results

* `EmbeddedContact.eventually_exists_of_branches`: a curve near the points of one branch.
* `EmbeddedContact.IsWeightedCurve.exists_regular_point`
* `EmbeddedContact.TendstoCurve.eventually_exists_mem`: points of the limit are limits of points.
-/

open Complex Filter Function Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {m : ℝ × M → ℕ} {Z : ℕ → Set (ℝ × M)}
  {c : ℕ → (ℂ → ℝ × M) → ℤ} {a : ℕ → ℝ} {φ : ℂ → ℝ × M}

/-- An injective holomorphic disc has immersed points near its centre. -/
theorem IsHolomorphicMap.frequently_curveDeriv_ne_zero (hφ : IsHolomorphicMap X (ball 0 1) φ)
    (hi : InjOn φ (ball 0 1 \ {0})) :
    ∃ᶠ z : ℂ in 𝓝[≠] 0, curveDeriv (planeMap ∅ φ) z ≠ 0 := by
  by_contra h
  have h1 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ ({0}ᶜ : Set ℂ) → curveDeriv (planeMap ∅ φ) z = 0 :=
    eventually_nhdsWithin_iff.1 ((not_frequently.1 h).mono fun _ => not_not.1)
  have h2 : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ chartPart (φ 0).2 φ (ball 0 1) :=
    (hφ.isOpen_chartPart isOpen_ball (φ 0).2).mem_nhds
      ⟨mem_ball_self one_pos, mem_extChartAt_source (φ 0).2⟩
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and h2)
  have hs : ball ((ε / 2 : ℝ) : ℂ) (ε / 2) ⊆ ball 0 ε \ {0} := fun z hz => by
    rw [mem_ball_iff_norm] at hz
    refine ⟨?_, fun h => ?_⟩
    · rw [mem_ball_zero_iff]
      have h4 := norm_le_norm_sub_add z ((ε / 2 : ℝ) : ℂ)
      rw [norm_real, Real.norm_of_nonneg (by positivity)] at h4
      linarith
    · rw [mem_singleton_iff.1 h, zero_sub, norm_neg, norm_real,
        Real.norm_of_nonneg (by positivity)] at hz
      exact hz.false
  have h4 {z w : ℂ} (hz : z ∈ ball ((ε / 2 : ℝ) : ℂ) (ε / 2))
      (hw : w ∈ ball ((ε / 2 : ℝ) : ℂ) (ε / 2)) : z = w := by
    have h5 := isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ)
      (convex_ball ((ε / 2 : ℝ) : ℂ) (ε / 2)).isPreconnected
      (f := fun ζ : ℂ => ((φ ζ).1, extChartAt (𝓡 3) (φ 0).2 (φ ζ).2))
      (((hφ.isHolomorphicOn_chartMap isOpen_ball _).1.mono fun z hz =>
        (h3 z (hs hz).1).2).differentiableOn (by simp))
      (fun z hz => (hφ.fderiv_chartMap_eq_zero_iff isOpen_ball (h3 z (hs hz).1).2).2
        ((h3 z (hs hz).1).1 (hs hz).2)) hz hw
    obtain ⟨h6, h7⟩ := Prod.mk.inj h5
    have hz' := (h3 z (hs hz).1).2
    have hw' := (h3 w (hs hw).1).2
    exact hi ⟨hz'.1, (hs hz).2⟩ ⟨hw'.1, (hs hw).2⟩
      (Prod.ext h6 ((extChartAt (𝓡 3) (φ 0).2).injOn hz'.2 hw'.2 h7))
  have h5 : ((ε / 2 + ε / 4 : ℝ) : ℂ) ∈ ball ((ε / 2 : ℝ) : ℂ) (ε / 2) := by
    rw [mem_ball_iff_norm, ← ofReal_sub, norm_real, add_sub_cancel_left,
      Real.norm_of_nonneg (by positivity)]
    linarith
  have h6 := ofReal_injective (h4 h5 (mem_ball_self (by positivity)))
  linarith

omit [IsManifold (𝓡 3) ∞ M] in
/-- Smaller discs in holomorphic maps. -/
theorem IsHolomorphicMap.comp_add_mul {U V : Set ℂ} (hφ : IsHolomorphicMap X U φ) (hU : IsOpen U)
    {w : ℂ} {ρ : ℝ} (hV : ∀ z : ℂ, z ∈ V → w + ρ * z ∈ U) :
    IsHolomorphicMap X V fun z => φ (w + ρ * z) := by
  refine ⟨hφ.1.comp (by fun_prop : ContDiff ℝ ∞ fun z : ℂ => w + ρ * z).contMDiff.contMDiffOn hV,
    fun z hz v => ?_⟩
  have h1 (v : ℂ) : curveDeriv (planeMap ∅ fun z => φ (w + ρ * z)) z v =
      curveDeriv (planeMap ∅ φ) (w + ρ * z : ℂ) (ρ * v) :=
    pairDeriv_add_mul (hφ.mdifferentiableAt hU (hV z hz)) v
  rw [h1, h1, mul_left_comm]
  exact hφ.2 _ (hV z hz) _

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- **Near the points of a branch**, except its centre, a curve is this branch. -/
theorem eventually_exists_of_branches [T2Space M] {n : ℕ} {ψ : Fin n → ℂ → ℝ × M} {k : Fin n → ℕ}
    {p : ℝ × M} (h1 : ∀ j, ψ j 0 = p ∧ ContinuousOn (ψ j) (ball 0 1))
    (h2 : InjOn (fun x : Fin n × ℂ => ψ x.1 x.2) {x | x.2 ∈ ball 0 1 \ {0}})
    (h3 : ∀ j, ∀ z ∈ ball (0 : ℂ) 1 \ {0}, ψ j z ≠ p ∧ m (ψ j z) = k j)
    (h4 : ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 p, m q ≠ 0 → ∃ j, ∃ z ∈ U, ψ j z = q) (j : Fin n) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ U ∈ 𝓝 z, ∀ᶠ q in 𝓝 (ψ j z), m q ≠ 0 →
      m q = k j ∧ ∃ z' ∈ U, ψ j z' = q := by
  have hc : Tendsto (ψ j) (𝓝 0) (𝓝 p) := by
    rw [← (h1 j).1]
    exact (h1 j).2.continuousAt (ball_mem_nhds _ one_pos)
  have hV := h4 (ball 0 (1 / 2)) (ball_mem_nhds _ one_half_pos)
  filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    ((hc.eventually hV.eventually_nhds).and (ball_mem_nhds (0 : ℂ) one_half_pos))]
    with z hz0 hz1 U hU
  have hz2 : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨ball_subset_ball one_half_lt_one.le hz1.2, hz0⟩
  have hne (i : Fin n) {z' : ℂ} (hz' : z' ∈ closedBall (0 : ℂ) (1 / 2)) (h : ψ i z' = ψ j z) :
      i = j ∧ z' = z := by
    have hz'' := closedBall_subset_ball one_half_lt_one hz'
    by_cases h0 : z' = 0
    · rw [h0, (h1 i).1] at h
      exact absurd h.symm (h3 j z hz2).1
    · exact Prod.mk.inj (h2 (x₁ := (i, z')) ⟨hz'', h0⟩ (x₂ := (j, z)) hz2 h)
  have hK (i : Fin n) {K : Set ℂ} (hK : IsCompact K) (hK1 : K ⊆ ball 0 1)
      (h : ∀ z' ∈ K, ψ i z' ≠ ψ j z) : ∀ᶠ q in 𝓝 (ψ j z), ∀ z' ∈ K, ψ i z' ≠ q := by
    have h7 := (hK.image_of_continuousOn ((h1 i).2.mono hK1)).isClosed
    filter_upwards [h7.isOpen_compl.mem_nhds (by rintro ⟨z', hz', h8⟩; exact h z' hz' h8)]
      with q hq z' hz' h8 using hq ⟨z', hz', h8⟩
  obtain ⟨O, hO, hOo, hzO⟩ := _root_.mem_nhds_iff.1
    (inter_mem hU ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz2))
  have h7 : ∀ᶠ q in 𝓝 (ψ j z), ∀ i, i ≠ j → ∀ z' ∈ closedBall (0 : ℂ) (1 / 2), ψ i z' ≠ q :=
    eventually_all.2 fun i => by
      by_cases hi : i = j
      · exact .of_forall fun q h => absurd hi h
      · exact (hK i (isCompact_closedBall _ _) (closedBall_subset_ball one_half_lt_one)
          fun z' hz' h => hi (hne i hz' h).1).mono fun q h _ => h
  have h8 := hK j ((isCompact_closedBall (0 : ℂ) (1 / 2)).diff hOo)
    (sdiff_subset.trans (closedBall_subset_ball one_half_lt_one))
    fun z' hz' h => hz'.2 ((hne j hz'.1 h).2 ▸ hzO)
  filter_upwards [hz1.1, h7, h8] with q hq h7 h8 hmq
  obtain ⟨i, z', hz', rfl⟩ := hq hmq
  obtain rfl : i = j := by_contra fun hi => h7 i hi z' (ball_subset_closedBall hz') rfl
  have h10 : z' ∈ O := by_contra fun h => h8 z' ⟨ball_subset_closedBall hz', h⟩ rfl
  exact ⟨(h3 i z' (hO h10).2).2, z', (hO h10).1, rfl⟩

/-- **Regular points** are dense in a curve. -/
theorem IsWeightedCurve.exists_regular_point [T2Space M] (hm : IsWeightedCurve X univ m)
    {p : ℝ × M} (hp : m p ≠ 0) {W : Set (ℝ × M)} (hW : W ∈ 𝓝 p) :
    ∃ φ : ℂ → ℝ × M, IsHolomorphicMap X (ball 0 1) φ ∧ curveDeriv (planeMap ∅ φ) (0 : ℂ) ≠ 0 ∧
      W ∈ 𝓝 (φ 0) ∧ m (φ 0) ≠ 0 ∧ ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (φ 0), m q ≠ 0 →
        m q = m (φ 0) ∧ ∃ z ∈ U, φ z = q := by
  obtain ⟨n, ψ, k, h1, h2, h3, h4, h5⟩ := hm p (mem_univ _)
  obtain ⟨j⟩ : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hp (h5.trans (by simp))
  have hb : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hc : Tendsto (ψ j) (𝓝 0) (𝓝 p) := by
    rw [← (h1 j).2.1]
    exact ((h1 j).2.2.1.contMDiffAt hb).continuousAt
  have hd := (h1 j).2.2.frequently_curveDeriv_ne_zero fun z hz z' hz' h =>
    (Prod.mk.inj (h2 (x₁ := (j, z)) hz (x₂ := (j, z')) hz' h)).2
  obtain ⟨z, hz, hzj, hz0, hzW, hz1⟩ := (hd.and_eventually ((eventually_exists_of_branches
    (fun j => ⟨(h1 j).2.1, (h1 j).2.2.1.continuousOn⟩) h2 h3 h4 j).and
      (eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
        ((hc.eventually (eventually_mem_nhds_iff.2 hW)).and hb))))).exists
  have hz2 : z ∈ ball (0 : ℂ) 1 \ {0} := ⟨hz1, hz0⟩
  obtain ⟨δ, hδ, hδ1⟩ := Metric.isOpen_iff.1 isOpen_ball z hz1
  have hφ0 : (fun ζ : ℂ => ψ j (z + δ * ζ)) 0 = ψ j z := by simp
  refine ⟨fun ζ => ψ j (z + δ * ζ), (h1 j).2.2.comp_add_mul isOpen_ball fun ζ hζ => hδ1 ?_,
    fun h => hz (ContinuousLinearMap.ext fun v => ?_), by rwa [hφ0], ?_, fun U hU => ?_⟩
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_real, Real.norm_of_nonneg hδ.le]
    exact mul_lt_of_lt_one_right hδ (mem_ball_zero_iff.1 hζ)
  · have h6 : z + δ * (0 : ℂ) = z := by simp
    have h7 := pairDeriv_add_mul (D := ψ j) (w := z) (z := 0) (ρ := δ) (by
      rw [h6]; exact (h1 j).2.2.mdifferentiableAt isOpen_ball hz2.1) ((δ : ℂ)⁻¹ * v)
    rw [h6, mul_inv_cancel_left₀ (ofReal_ne_zero.2 hδ.ne')] at h7
    exact h7.symm.trans (DFunLike.congr_fun h _)
  · rw [hφ0, (h3 j z hz2).2]
    exact (h1 j).1.ne'
  · rw [hφ0, (h3 j z hz2).2]
    have h6 : Tendsto (fun z' : ℂ => (δ : ℂ)⁻¹ * (z' - z)) (𝓝 z) (𝓝 0) := by
      have : Continuous fun z' : ℂ => (δ : ℂ)⁻¹ * (z' - z) := by fun_prop
      simpa using this.tendsto z
    refine (hzj _ (h6 hU)).mono fun q hq hmq => ⟨(hq hmq).1, ?_⟩
    obtain ⟨-, z', hz', rfl⟩ := hq hmq
    refine ⟨_, hz', ?_⟩
    simp only [mul_inv_cancel_left₀ (ofReal_ne_zero.2 hδ.ne'), add_sub_cancel]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The chain rule in a box. -/
theorem IsBox.pairDeriv_eq {W : Set (ℂ × ℂ)} {Φ : ℂ × ℂ → ℝ × M} {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hΦ : IsBox X W Φ J) {g : ℂ → ℂ × ℂ} {g' : ℂ →L[ℝ] ℂ × ℂ} {z : ℂ} (hW : W ∈ 𝓝 (g z))
    (hg : HasFDerivAt g g' z) {D : ℂ → ℝ × M} (hD : D =ᶠ[𝓝 z] fun z => Φ (g z)) (v : ℂ) :
    pairDeriv D z v = boxDeriv Φ (g z) (g' v) := by
  have h1 := (hΦ.contMDiffOn.contMDiffAt hW).mdifferentiableAt (by simp)
  have h2 := (h1.fst.hasMFDerivAt.comp z hg.hasMFDerivAt).mfderiv
  have h3 := (h1.snd.hasMFDerivAt.comp z hg.hasMFDerivAt).mfderiv
  have h4 := (hD.fun_comp Prod.fst).mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ))
  have h5 := (hD.fun_comp Prod.snd).mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 3)
  refine Prod.ext ((DFunLike.congr_fun (h4.trans h2) v).trans ?_)
    (DFunLike.congr_fun (h5.trans h3) v)
  exact DFunLike.congr_fun mfderiv_eq_fderiv _

/-- **Regular points of the limit** are limits of points of the sets. -/
theorem TendstoCurve.eventually_exists_mem_of_disc (hX : IsTamedStructure α X)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) (hZ : TendstoCurve α X univ Z c a m)
    (hφ : IsHolomorphicMap X (ball 0 1) φ) (hd : curveDeriv (planeMap ∅ φ) (0 : ℂ) ≠ 0)
    {W : Set (ℝ × M)} (hWφ : W ∈ 𝓝 (φ 0)) (hmφ : m (φ 0) ≠ 0)
    (hr : ∀ U ∈ 𝓝 (0 : ℂ), ∀ᶠ q in 𝓝 (φ 0), m q ≠ 0 → m q = m (φ 0) ∧ ∃ z ∈ U, φ z = q) :
    ∀ᶠ n in atTop, ∃ p' ∈ W, raise (a n) p' ∈ Z n := by
  obtain ⟨r, Φ, J, hr0, -, hΦ, hΦW, hΦφ, hJ, -⟩ := hX.toIsInvariantStructure.exists_isBox hφ.1 hd
    (hφ.2 0 (mem_ball_self one_pos)) hWφ
  have hb : ball (0 : ℂ × ℂ) 3 ∈ 𝓝 ((0 : ℂ), (0 : ℂ)) := ball_mem_nhds _ (by norm_num)
  have hΦ0 : Φ (0, 0) = φ 0 := by simpa using hΦφ 0 (by simp)
  have h1 : ∀ᶠ w : ℂ in 𝓝 0, m (Φ (0, w)) ≠ 0 → ∃ z ∈ ball (0 : ℂ) (3 * r), φ z = Φ (0, w) := by
    have h2 : Tendsto (fun w : ℂ => Φ (0, w)) (𝓝 0) (𝓝 (φ 0)) := by
      rw [← hΦ0]
      exact (hΦ.contMDiffOn.contMDiffAt hb).continuousAt.tendsto.comp
        ((by fun_prop : Continuous fun w : ℂ => ((0 : ℂ), w)).tendsto 0)
    exact (h2.eventually (hr _ (ball_mem_nhds 0 (by positivity)))).mono fun w h h' => (h h').2
  obtain ⟨s, hs, h1⟩ := Metric.eventually_nhds_iff_ball.1 h1
  obtain ⟨t, ht, hts, ht1⟩ : ∃ t : ℝ, 0 < t ∧ t < s ∧ t ≤ 1 := ⟨min (s / 2) 1, by positivity,
    (min_le_left _ _).trans_lt (half_lt_self hs), min_le_right _ _⟩
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  let g (w : ℂ) : ℂ × ℂ := (0, t * (χ w * w))
  have hg : ContDiff ℝ ∞ g := contDiff_const.prodMk
    (contDiff_const.mul ((ofRealCLM.contDiff.comp χ.contDiff).mul contDiff_id))
  have hg3 (w : ℂ) : g w ∈ ball (0 : ℂ × ℂ) 3 := by
    have h2 : ‖(χ w * w : ℂ)‖ ≤ 2 := by
      by_cases hw : ‖w‖ < 2
      · rw [norm_mul, norm_real, Real.norm_of_nonneg χ.nonneg]
        exact (mul_le_of_le_one_left (norm_nonneg w) χ.le_one).trans hw.le
      · rw [χ.zero_of_le_dist (by simpa using hw)]
        simp
    rw [mem_ball_zero_iff, Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_mul,
      norm_real, Real.norm_of_nonneg ht.le]
    nlinarith [norm_nonneg (χ w * w : ℂ)]
  have hg1 {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) 1) : g w = (0, t * w) := by
    simp [g, χ.one_of_mem_closedBall hw]
  have hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun w => Φ (g w) :=
    contMDiffOn_univ.1 (hΦ.contMDiffOn.comp hg.contMDiff.contMDiffOn fun w _ => hg3 w)
  have hsign : intersectionSign α φ (fun w => Φ (g w)) 0 0 = 1 := by
    have h2 (v : ℂ) : pairDeriv φ 0 (r * v) = boxDeriv Φ (0, 0) (v, 0) := by
      have h3 := hΦ.pairDeriv_eq (g := fun z => (z, 0)) (D := fun z : ℂ => φ (0 + r * z)) (z := 0)
        hb ((hasFDerivAt_id (0 : ℂ)).prodMk (hasFDerivAt_const 0 0)) (by
          filter_upwards [ball_mem_nhds (0 : ℂ) three_pos] with z hz
          rw [zero_add, hΦφ z (mem_ball_zero_iff.1 hz)]) v
      have h4 := hφ.mdifferentiableAt isOpen_ball (mem_ball_self one_pos)
      rw [pairDeriv_add_mul (by simpa using h4)] at h3
      simpa using h3
    have h3 (v : ℂ) : pairDeriv (fun w => Φ (g w)) 0 v = boxDeriv Φ (0, 0) (0, t * v) := by
      have h4 := hΦ.pairDeriv_eq (g := fun z => (0, t * z)) (D := fun w => Φ (g w)) (z := 0)
        (by simpa using hb) ((hasFDerivAt_const (0 : ℂ) 0).prodMk
          ((hasFDerivAt_id (0 : ℂ)).const_mul (t : ℂ))) (by
            filter_upwards [closedBall_mem_nhds (0 : ℂ) one_pos] with z hz
            rw [hg1 hz]) v
      simpa using h4
    have h4 (v : ℂ × ℂ) : boxDeriv Φ (0, 0) (I • v) = X (φ 0).2 (boxDeriv Φ (0, 0) v) := by
      rw [← hJ, ← hΦ0]
      exact hΦ.boxDeriv_apply (0, 0) (mem_ball_self three_pos) v
    have h5 : pairDeriv φ 0 1 = boxDeriv Φ (0, 0) ((r : ℂ)⁻¹, 0) := by
      rw [← h2, mul_inv_cancel₀ (ofReal_ne_zero.2 hr0.ne')]
    have h6 : pairDeriv φ 0 I = X (φ 0).2 (boxDeriv Φ (0, 0) ((r : ℂ)⁻¹, 0)) := by
      have h7 := h2 ((r : ℂ)⁻¹ * I)
      rw [mul_inv_cancel_left₀ (ofReal_ne_zero.2 hr0.ne')] at h7
      rw [← h4, h7]
      simp [mul_comm]
    have hi := hΦ.injective_boxDeriv (0, 0) (mem_ball_self three_pos)
    have h7 : 0 < volume α (φ 0).2 ![boxDeriv Φ (0, 0) ((r : ℂ)⁻¹, 0),
        X (φ 0).2 (boxDeriv Φ (0, 0) ((r : ℂ)⁻¹, 0)), boxDeriv Φ (0, 0) (0, (t : ℂ)),
        X (φ 0).2 (boxDeriv Φ (0, 0) (0, (t : ℂ)))] := by
      refine hX.volume_pos _ (fun h => ?_) fun a b h => ?_
      · simpa [hr0.ne'] using congrArg Prod.fst (hi (h.trans (map_zero _).symm))
      · rw [← h4, ← map_smul, ← map_smul, ← map_add] at h
        simpa [ht.ne'] using congrArg Prod.snd (hi h)
    rw [intersectionSign, h5, h6, h3, h3, mul_one]
    rw [← h4 (0, (t : ℂ))] at h7
    have h8 : I • ((0 : ℂ), (t : ℂ)) = (0, t * I) := by simp [mul_comm]
    rw [h8] at h7
    rw [sign_pos h7]
    rfl
  have h2 := hZ.eventually_eq φ (fun w => Φ (g w)) hφ hD (mapsTo_univ _ _)
    (by rw [hg1 (by simp), mul_zero, hΦ0]) hr (fun z hz => ⟨fun h => ?_, ?_⟩) (by simp [hsign])
  · filter_upwards [h2] with n h2
    by_contra! h
    have hDn : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun w => raise (a n) (Φ (g w)) := by
      have h4 : ContDiff ℝ ∞ fun s : ℝ => (raise (a n) (s, (φ 0).2)).1 := by
        simp only [raise]
        fun_prop
      have h5 := (h4.contMDiff.comp hD.fst).prodMk hD.snd
      exact h5
    have h3 := (hc n).eq_zero hDn fun z _ => h _ (hΦW (hg3 z))
    have h4 := h2.symm.trans h3
    rw [hsign, one_mul] at h4
    exact hmφ (Int.natCast_eq_zero.1 h4)
  · rw [hg1 hz] at h
    have h3 : (t * z : ℂ) ∈ ball (0 : ℂ) s := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.le]
      exact (mul_le_of_le_one_right ht.le (mem_closedBall_zero_iff.1 hz)).trans_lt hts
    obtain ⟨w, hw, h4⟩ := h1 _ h3 h
    have h5 : ‖(r : ℂ)⁻¹ * w‖ < 3 := by
      rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hr0.le, inv_mul_lt_iff₀ hr0, mul_comm]
      exact mem_ball_zero_iff.1 hw
    have h6 := hΦφ _ h5
    rw [mul_inv_cancel_left₀ (ofReal_ne_zero.2 hr0.ne'), h4] at h6
    have h7 := hΦ.injOn (by simpa using h5) (hg1 hz ▸ hg3 z) h6
    simpa [ht.ne'] using (congrArg Prod.snd h7).symm
  · rintro rfl
    rwa [hg1 (by simp), mul_zero, hΦ0]

/-- **Points of the limit** are limits of points of the sets. -/
theorem TendstoCurve.eventually_exists_mem [T2Space M] (hX : IsTamedStructure α X)
    (hc : ∀ n, IsDiscCount (Z n) (c n)) (hm : IsWeightedCurve X univ m)
    (hZ : TendstoCurve α X univ Z c a m) {p : ℝ × M} (hp : m p ≠ 0) {W : Set (ℝ × M)}
    (hW : W ∈ 𝓝 p) : ∀ᶠ n in atTop, ∃ p' ∈ W, raise (a n) p' ∈ Z n := by
  obtain ⟨φ, hφ, hd, hWφ, hmφ, hr⟩ := hm.exists_regular_point hp hW
  exact hZ.eventually_exists_mem_of_disc hX hc hφ hd hWφ hmφ hr

end EmbeddedContact
