/-
The smoothings of a node.
-/
import Canon.Lemmas.BareCurves.NearMotion
import Canon.Lemmas.BareCurves.Node.Approach
import Canon.Lemmas.BareCurves.Node.Fill
import Canon.Lemmas.BareCurves.Node.Path
import Canon.Lemmas.BareCurves.Node.SmoothingImage
import Canon.Lemmas.BareCurves.Node.TailPatches

/-!
# The smoothings of a node

Near a regular curve with a node there are, besides its motions, the curves of one family: the
smoothings of the node.

## Main result

* `BareCurves.HasSheets.exists_smoothings`: the family, for both kinds of nodes.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

open Series

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)}

/-- A point that is not a node is not in small discs of the sheets. -/
theorem HasSheets.exists_forall_ne {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {u : S → X} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S}
    (h : HasSheets J' i t₀ u φ U Ω κ) {p : S} (hp : ∀ k, p ≠ κ k 0) :
    ∃ s ∈ Ioo (0 : ℝ) 2, ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ s → p ≠ κ k a := by
  by_cases h1 : ∃ k, ∃ a ∈ Ω, κ k a = p
  · obtain ⟨k, a, ha, rfl⟩ := h1
    have ha0 : 0 < ‖a‖ := norm_pos_iff.2 fun h0 => hp k (by rw [h0])
    have ha2 : ‖a‖ < 2 := by
      rcases h.domain with rfl | rfl
      exacts [ha.2, mem_ball_zero_iff.1 ha]
    refine ⟨‖a‖ / 2, ⟨by linarith, by linarith⟩, fun l b hb hb' h2 => ?_⟩
    obtain ⟨-, rfl⟩ := h.eq_and_eq ha hb h2
    linarith
  · push Not at h1
    exact ⟨1, ⟨one_pos, one_lt_two⟩, fun k a ha _ h2 => h1 k a ha h2.symm⟩

/-- Points with near coordinates are near. -/
theorem IsFlatChart.eventually_forall_mem [IsManifold 𝓘(ℝ, E) ∞ X] (h : IsFlatChart J' i φ U)
    (hE : Module.finrank ℝ E = 6) {x₀ : X} (hx₀ : (t₀, x₀) ∈ U) {V : Set X} (hV : V ∈ 𝓝 x₀) :
    ∀ᶠ q in 𝓝 (t₀, φ t₀ x₀), ∀ x, (q.1, x) ∈ U → φ q.1 x = q.2 → x ∈ V := by
  have : Nonempty X := ⟨x₀⟩
  obtain ⟨Z, ψ, hZ, hψ, -, h1⟩ := h.exists_inverse hE
  obtain ⟨h2, h3⟩ := h1 _ hx₀
  have h4 := (hψ.continuousOn.continuousAt (hZ.mem_nhds h2)).eventually_mem (s := V) (by rwa [h3])
  filter_upwards [h4] with q hq x hx hxq
  rwa [← hxq, (h1 (q.1, x) hx).2] at hq

/-- Near the node a smoothing is near the node. -/
private theorem norm_neck_le {a ε : ℂ} {r : ℝ} (hε : ‖ε‖ = 1) (hr : |r| ≤ ‖a‖ ^ 2) :
    ‖(![a - r / a, ε * (a + r / a), 0] : Fin 3 → ℂ)‖ ≤ 2 * ‖a‖ := by
  have h1 : ‖(r : ℂ) / a‖ ≤ ‖a‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    exact div_le_of_le_mul₀ (norm_nonneg a) (norm_nonneg a) (hr.trans_eq (sq _))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  fin_cases j
  · exact (norm_sub_le _ _).trans (by linarith)
  · change ‖ε * (a + r / a)‖ ≤ _
    rw [norm_mul, hε, one_mul]
    exact (norm_add_le _ _).trans (by linarith)
  · simp

end General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X] [ChartedSpace E X]
  [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {o : Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {σ : SymplecticForm 𝓘(ℝ, E) X} {u : BareMap (range i)} {J' : ℝ → EndoField E X} {t₀ : ℝ}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → u.carrier}
  {ε : Fin n → ℂ}

/-- **The smoothings of a node**: near a regular curve with a node there are, besides its motions,
the curves of one family only.  They are given by the maps `path r` of its domain, for small
`r > 0`, which are holomorphic off the node and quadrics near it.  At a hyperbolic node `c` is `1`,
and at an elliptic one `-1`. -/
theorem HasSheets.exists_smoothings (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (hJ : IsSmoothFamily J' t₀) (hσ : σ.IsTamed (J' t₀))
    (hu : ∀ p, Function.Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) u.toFun p)) {s : ℤˣ}
    (hs : HasSignFor (J' t₀) i closes u.toFun s) (hε : IsNodeKind Ω ε)
    (h : HasSheets J' i t₀ u.toFun φ U Ω κ)
    (huL : ∀ p ∈ (𝓡∂ 2).interior u.carrier, u.toFun p ∈ range i → ∃ k, p = κ k 0)
    (huu : ∀ x y, u.toFun x = u.toFun y → x = y ∨ ∃ k l, x = κ k 0 ∧ y = κ l 0)
    {x₀ y₀ : Series × Series} {β : Series} (hxy : HasSheetSeries φ Ω κ ε t₀ u.toFun x₀ y₀)
    (hy1 : ‖y₀.1 - monomial 1‖ ≤ 1 / 8) (hy0 : y₀.1 0 = 0) (hyβ : y₀.2 = mulInner β y₀.1)
    {w' : ℝ → u.carrier → X} (hw' : IsMotion J' t₀ u w')
    (hspeed : ∀ (w : ℝ → u.carrier → X) (x y : ℝ → Series × Series), w t₀ = u.toFun →
      (∀ p, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
        (fun q : ℝ × u.carrier => w q.1 q.2) (t₀, p)) →
      (∀ᶠ t in 𝓝 t₀, ∃ θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u.carrier, w t ∘ θ = w' t) →
      ContDiffAt ℝ ∞ x t₀ → ContDiffAt ℝ ∞ y t₀ →
      (∀ᶠ t in 𝓝 t₀, HasSheetSeries φ Ω κ ε t (w t) (x t) (y t)) → y t₀ = y₀ →
        (deriv y t₀).2 0 ≠ β 0 * (deriv y t₀).1 0)
    {c : ℝ} (hc1 : Ω = halfDisc 2 → c = 1) (hc2 : Ω = ball 0 2 → c = -1) :
    ∃ ρ > 0, ∃ (time : ℝ → ℝ) (chart : ℝ → X → Fin 3 → ℂ) (region : Set (ℝ × X))
      (path : ℝ → u.carrier → X), ρ < 1 / 2 ∧ time 0 = t₀ ∧
      ContDiffOn ℝ ∞ time (ball 0 (ρ ^ 2)) ∧
      IsFlatChart (fun r => J' (time r)) i chart region ∧ path 0 = u.toFun ∧
      (∀ p, (∀ k, p ≠ κ k 0) → ∀ᶠ q in 𝓝 ((0 : ℝ), p), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
        (fun q : ℝ × u.carrier => path q.1 q.2) q) ∧
      (∀ r ∈ ball 0 (ρ ^ 2), (∀ k, ∀ a ∈ Ω, ‖a‖ < ρ → |r| ≤ ρ * ‖a‖ →
          (r, path r (κ k a)) ∈ region ∧
            chart r (path r (κ k a)) = ![a - c * r / a, ε k * (a + c * r / a), 0]) ∧
        IsCurveOn (J' (time r)) (range i) (path r)
          {p | ∀ k, ∀ a ∈ Ω, p = κ k a → |r| < ρ * ‖a‖}) ∧
      (∀ (v : ℝ → BareMap (range i)) (f : ∀ r, u.carrier → (v r).carrier), (∀ᶠ r in 𝓝[>] 0,
        (v r).IsHolomorphic (fun _ => J' (time r)) ∧ IsClean E (v r) ∧
          SurjOn (f r) {p | ∀ k, ∀ a ∈ Ω, p = κ k a → r ≤ ‖a‖ ^ 2} univ ∧
          ∀ p, (∀ k, ∀ a ∈ Ω, p = κ k a → r ≤ ‖a‖ ^ 2) → (v r).toFun (f r p) = path r p) →
        (∀ δ > 0, ∀ᶠ r in 𝓝[>] 0, InjOn (f r) {p | ∀ k, ∀ a ∈ Ω, p = κ k a → δ < ‖a‖}) →
          Tendsto (fun r => (time r, v r)) (𝓝[>] 0) (around t₀ u)) ∧
      ∀ η > 0, ∀ᶠ q in around t₀ u, q.2.IsHolomorphic (fun _ => J' q.1) →
        (∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ q.2.carrier, q.2.toFun ∘ e = w' q.1) ∨
        IsClean E q.2 ∧ ∃ r ∈ Ioo 0 η, time r = q.1 ∧
          range q.2.toFun = path r '' {p | ∀ k, ∀ a ∈ Ω, p = κ k a → r ≤ ‖a‖ ^ 2} := by
  have hE : Module.finrank ℝ E = 6 := by rw [hi.2.1, finrank_euclideanSpace_fin]
  have h0 : (0 : ℂ) ∈ Ω := by
    rcases h.domain with rfl | rfl
    exacts [⟨le_rfl, by simp⟩, by simp]
  have hc0 : |c| = 1 := by
    rcases h.domain with h1 | h1
    · rw [hc1 h1, abs_one]
    · rw [hc2 h1, abs_neg, abs_one]
  have huJ := hw'.isHolomorphic hs
  have hup (p) : HasComplexPlaneAt (J' t₀) u.toFun p := by
    refine ⟨hu p, fun v hv => ⟨turn v, (hs.1 p v).symm, ?_⟩⟩
    have h1 : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      rw [← Fin.sum_univ_two fun k => v k ^ 2, ← EuclideanSpace.real_norm_sq_eq]
      positivity
    simpa [turn, ← sq, add_comm] using h1
  -- the surfaces with tails
  obtain ⟨O, hO, w, hw0, hws, hwT, hwu⟩ := BareCurves.exists_isTailed hi hu hJ h hσ hs ε
  have hwt : Tendsto (fun e => (e, w e)) (𝓝 (t₀, 0, 0)) (𝓝 (t₀, 0, 0) ×ˢ nearTangent E u.toFun) :=
    tendsto_id.prodMk (hw0 ▸ BareCurves.tendsto_nearTangent hO hws)
  have hO' := inter_mem hO (hwt.eventually (h.eventually_exists_isPatch hi hu hJ hσ hs (ε := ε)))
  obtain ⟨x, y, hxyw⟩ := hε.exists_hasSheetSeries hO hws (hw0 ▸ h) hwT
  obtain ⟨rfl, rfl⟩ := HasSheetSeries.eq hε hxy (hw0 ▸ hxyw.self_of_nhds.2.2)
  -- the speed
  have hk : (fderiv ℝ y (t₀, 0, 0) (1, 0, 0)).2 0 ≠
      β 0 * (fderiv ℝ y (t₀, 0, 0) (1, 0, 0)).1 0 := by
    let ι (t : ℝ) : ℝ × Series × Series := (t, 0, 0)
    have hι : ContDiff ℝ ∞ ι := contDiff_id.prodMk contDiff_const
    have h1 : HasDerivAt (y ∘ ι) (fderiv ℝ y (t₀, 0, 0) (1, 0, 0)) t₀ :=
      (hxyw.self_of_nhds.2.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t₀
        ((hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ 0))
    rw [← h1.deriv]
    refine hspeed (fun t => w (ι t)) (x ∘ ι) (y ∘ ι) hw0 (fun p => ?_) ?_
      (ContDiffAt.comp t₀ hxyw.self_of_nhds.1 hι.contDiffAt)
      (ContDiffAt.comp t₀ hxyw.self_of_nhds.2.1 hι.contDiffAt)
      ((hι.continuous.continuousAt.eventually hxyw).mono fun t ht => ht.2.2) rfl
    · exact (hws.contMDiffAt (x := (ι t₀, p)) (prod_mem_nhds hO univ_mem)).comp (t₀, p)
        ((hι.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt
    · have h2 := (tendsto_snd.comp hwt).comp hι.continuous.continuousAt
      filter_upwards [(tendsto_id.prodMk h2).eventually
        (hw'.eventually_exists_comp_eq hi hu hJ hσ hs),
        hι.continuous.continuousAt.eventually_mem hO] with t ht htO
      have hT := hwT _ htO
      exact ht hT.contMDiff (hT.hasComplexPlaneAt_of_zero h huJ.1 hup) hT.mapsTo
  -- the necks
  obtain ⟨δ, hδ, e, m, V, B, hes, he0, hm0, hV0, hB0, hV1, heq, heu⟩ :=
    exists_necks_unique (hxyw.mono fun e he => he.2.1) hy1 hy0 hyβ hk
  have hec : Tendsto e (𝓝 0) (𝓝 (t₀, 0, 0)) :=
    he0 ▸ (hes.contDiffAt (ball_mem_nhds 0 hδ)).continuousAt.fst
  obtain ⟨δ', hδ', hδe⟩ := eventually_nhds_iff_ball.1 ((hec.eventually (hxyw.and hO)).and
    (ball_mem_nhds 0 hδ))
  obtain ⟨ρ, hρ, hρδ, hρ2, path, hp0, hps, hp⟩ := exists_path hE h hup hε.norm_eq_one hO'
    (hws.mono (prod_mono_left inter_subset_left)) hw0 (fun e he => hwT e he.1)
    (fun e he => he.2 (hwT e he.1)) hxyw hδ' (hes.mono fun r hr => (hδe r hr).2) he0 hm0 hV0 hy1
    fun r hr => heq r (hδe r hr).2
  have hca {r : ℝ} : |c * r| = |r| := by rw [abs_mul, hc0, one_mul]
  have hcb {r : ℝ} (hr : r ∈ ball 0 (ρ ^ 2)) : c * r ∈ ball 0 (ρ ^ 2) := by
    simpa only [mem_ball_zero_iff, Real.norm_eq_abs, hca] using hr
  have hcδ {r : ℝ} (hr : r ∈ ball 0 (ρ ^ 2)) : c * r ∈ ball 0 δ' := ball_subset_ball hρδ (hcb hr)
  have hesc : ContDiffOn ℝ ∞ (fun r => (e (c * r), m (c * r), V (c * r), B (c * r)))
      (ball 0 (ρ ^ 2)) := hes.comp (f := fun r => c * r) (contDiff_const.mul contDiff_id).contDiffOn
    fun r hr => (hδe _ (hcδ hr)).2
  have hxs : ContDiffOn ℝ ∞ (fun r => x (e (c * r))) (ball 0 (ρ ^ 2)) := fun r hr =>
    ContDiffAt.comp_contDiffWithinAt (g := x) r (hδe _ (hcδ hr)).1.1.1 (hesc r hr).fst
  let chart (r : ℝ) (z : X) : Fin 3 → ℂ := neckChart (m (c * r)) (x (e (c * r))).1
    (x (e (c * r))).2 (V (c * r)) (B (c * r)) (φ (e (c * r)).1 z)
  let region : Set (ℝ × X) :=
    {q | q.1 ∈ ball 0 (ρ ^ 2) ∧ ((e (c * q.1)).1, q.2) ∈ U ∧ ‖φ (e (c * q.1)).1 q.2 0‖ < 1}
  have hflat : IsFlatChart (fun r => J' (e (c * r)).1) i chart region :=
    h.isFlatChart.neckChart hesc.fst.fst
      (hesc.snd.fst.prodMk (hxs.fst.prodMk (hxs.snd.prodMk hesc.snd.snd)))
      (fun r hr => hV1 _ (hδe _ (hcδ hr)).2) (L := .refl ℂ _) (fun z => Iff.rfl)
  have hneck {r : ℝ} (hr : r ∈ ball 0 (ρ ^ 2)) (k) {a : ℂ} (ha : a ∈ Ω) (haρ : ‖a‖ < ρ)
      (hra : |r| ≤ ρ * ‖a‖) : (r, path (c * r) (κ k a)) ∈ region ∧
        chart r (path (c * r) (κ k a)) = ![a - c * r / a, ε k * (a + c * r / a), 0] := by
    obtain ⟨h1, h2, h3⟩ := (hp _ (hcb hr)).1 k a ha (by linarith) (hca.trans_le hra)
    exact ⟨⟨hr, h1, h2⟩, h3.trans (by push_cast; rfl)⟩
  have hcurve {r : ℝ} (hr : r ∈ ball 0 (ρ ^ 2)) : IsCurveOn (J' (e (c * r)).1) (range i)
      (path (c * r)) {p | ∀ k, ∀ a ∈ Ω, p = κ k a → |r| < ρ * ‖a‖} := by
    have h1 := (hp _ (hcb hr)).2.2.2.2
    rwa [hca] at h1
  have hsmooth (p) (hpκ : ∀ k, p ≠ κ k 0) : ∀ᶠ q in 𝓝 ((0 : ℝ), p),
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
        (fun q : ℝ × u.carrier => path (c * q.1) q.2) q := by
    obtain ⟨s, hs, hsp⟩ := h.exists_forall_ne hpκ
    have h1 : {q : ℝ × u.carrier | q.1 ∈ ball 0 (ρ ^ 2) ∧
        ∀ k, ∀ a ∈ Ω, q.2 = κ k a → a ≠ 0 ∧ |q.1| < ρ * ‖a‖} ∈ 𝓝 ((0 : ℝ), p) := by
      filter_upwards [prod_mem_nhds (inter_mem (ball_mem_nhds 0 (pow_pos hρ 2))
        (ball_mem_nhds 0 (mul_pos hρ hs.1))) ((h.isOpen_off hs.2).mem_nhds hsp)]
        with q hq
      refine ⟨hq.1.1, fun k a ha hqa => ?_⟩
      have h2 : s < ‖a‖ := not_le.1 fun h3 => hq.2 k a ha h3 hqa
      exact ⟨norm_pos_iff.1 (hs.1.trans h2), (mem_ball_zero_iff.1 hq.1.2).trans (by gcongr)⟩
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
        fun q : ℝ × u.carrier => (c * q.1, q.2) :=
      ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    have h3 : Tendsto (fun q : ℝ × u.carrier => (c * q.1, q.2)) (𝓝 (0, p)) (𝓝 (0, p)) := by
      simpa using h2.continuous.tendsto (0, p)
    filter_upwards [h3.eventually (eventually_mem_nhds_iff.2 h1)] with q hq
    exact (hps.contMDiffAt hq).comp q h2.contMDiffAt
  refine ⟨ρ, hρ, fun r => (e (c * r)).1, chart, region, fun r => path (c * r), hρ2, by simp [he0],
    hesc.fst.fst, hflat, by simp [hp0], hsmooth, fun r hr => ⟨fun k a => hneck hr k, hcurve hr⟩,
    fun v f hv hf => ?_, fun η hη => ?_⟩
  · have hcr : Tendsto (fun r => c * r) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
    have hr0 : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ ball 0 (ρ ^ 2) :=
      nhdsWithin_le_nhds (ball_mem_nhds 0 (pow_pos hρ 2))
    refine tendsto_around_of_path hi hJ hσ hu hs h
      (e := fun r => e (c * r)) (hec.comp hcr) (w := fun r => w (e (c * r)))
      ((tendsto_snd.comp hwt).comp (hec.comp hcr))
      (((hec.comp hcr).eventually hO).mono fun r hr => hwT _ hr) (path := fun r => path (c * r))
      (by simp [hp0]) (fun p hp => (hsmooth p hp).self_of_nhds)
      (hr0.mono fun r hr => (hp _ (hcb hr)).2.2.2.1) (fun δ hδ => ?_) (fun W hW hWu => ?_) hv
    · filter_upwards [hv, hf δ hδ.1, hr0, self_mem_nhdsWithin, nhdsWithin_le_nhds
        (ball_mem_nhds (0 : ℝ) (pow_pos hδ.1 2)), nhdsWithin_le_nhds
        (ball_mem_nhds (0 : ℝ) (mul_pos hρ hδ.1))] with r h1 h2 h3 h4 h5 h6
      have h7 : {p | ∀ k, ∀ a ∈ Ω, p = κ k a → δ < ‖a‖} =
          {p | ∀ k, ∀ a ∈ Ω, ‖a‖ ≤ δ → p ≠ κ k a} :=
        Set.ext fun p => ⟨fun h k a ha ha' h' => (h k a ha h').not_ge ha',
          fun h k a ha h' => not_le.1 fun ha' => h k a ha ha' h'⟩
      refine ⟨(hcurve h3).mono (h7 ▸ h.isOpen_off (hδ.2.trans one_lt_two))
        fun p hp k a ha hpa => (mem_ball_zero_iff.1 h6).trans (by gcongr; exact hp k a ha hpa),
        fun p hp q hq hpq => h2 hp hq (h1.2.1.2.1 ?_)⟩
      have h8 {p} (hp : p ∈ {p | ∀ k, ∀ a ∈ Ω, p = κ k a → δ < ‖a‖}) (k) (a) (ha : a ∈ Ω)
          (hpa : p = κ k a) : r ≤ ‖a‖ ^ 2 :=
        (le_abs_self r).trans ((mem_ball_zero_iff.1 h5).le.trans
          (pow_le_pow_left₀ hδ.1.le (hp k a ha hpa).le 2))
      rw [h1.2.2.2 p (h8 hp), h1.2.2.2 q (h8 hq)]
      exact hpq
    · rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨k₀⟩⟩
      · exact ⟨1, one_pos, .of_forall fun r k => isEmptyElim k⟩
      obtain ⟨h1, h2⟩ := hneck (mem_ball_self (pow_pos hρ 2)) k₀ h0 (by simpa using hρ) (by simp)
      simp only [mul_zero, hp0] at h1 h2
      have h3 := hflat.eventually_forall_mem hE h1 (hW.mem_nhds (hWu k₀))
      rw [h2.trans (by ext j; fin_cases j <;> simp : _ = (0 : Fin 3 → ℂ))] at h3
      obtain ⟨δ₁, hδ₁, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
      refine ⟨min (ρ / 2) (δ₁ / 3), lt_min (by positivity) (by positivity), ?_⟩
      filter_upwards [hr0, self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) hδ₁)]
        with r hr (hr' : 0 < r) hr'' k a ha hak hra
      have h5 : ‖a‖ ≤ ρ / 2 := hak.trans (min_le_left _ _)
      have h6 : ‖a‖ ≤ δ₁ / 3 := hak.trans (min_le_right _ _)
      have h7 : |r| ≤ ‖a‖ ^ 2 := (abs_of_pos hr').trans_le hra
      obtain ⟨h8, h9⟩ := hneck hr k ha (by linarith) (by nlinarith [norm_nonneg a])
      have h10 : ‖chart r (path (c * r) (κ k a))‖ < δ₁ := by
        have h11 := norm_neck_le (hε.norm_eq_one k).1 (hca.trans_le h7)
        rw [Complex.ofReal_mul] at h11
        rw [h9]
        exact h11.trans_lt (by linarith)
      have h11 : (r, chart r (path (c * r) (κ k a))) ∈ ball ((0 : ℝ), (0 : Fin 3 → ℂ)) δ₁ := by
        rw [← ball_prod_same]
        exact ⟨hr'', mem_ball_zero_iff.2 h10⟩
      exact h4 _ h11 _ h8 rfl
  · have hm : ContinuousAt m 0 := (hes.contDiffAt (ball_mem_nhds 0 hδ)).continuousAt.snd.fst
    set s := (1 / 2 - ρ) / 2 with hs_def
    have hs0 : 0 < s := by linarith
    obtain ⟨η₁, hη₁, hmη⟩ := Metric.eventually_nhds_iff_ball.1
      ((hm.norm.eventually_lt_const (by simpa [hm0] using hs0)).and
        (inter_mem (ball_mem_nhds (0 : ℝ) (pow_pos hs0 2)) (ball_mem_nhds 0 (pow_pos hρ 2))))
    obtain ⟨P₁, hP₁, P₂, hP₂, hP⟩ := eventually_prod_iff.1 (hwu.and (tendsto_fst.eventually
      ((heu (min η η₁) (lt_min hη hη₁)).and hxyw)))
    rw [nhds_prod_eq] at hP₁
    obtain ⟨P₃, hP₃, P₄, hP₄, hP'⟩ := eventually_prod_iff.1 hP₁
    obtain ⟨P₅, hP₅, P₆, hP₆, hP''⟩ := eventually_prod_iff.1
      ((hw'.eventually_exists_comp_eq hi hu hJ hσ hs).and
        (eventually_hasComplexPlaneAt_comp hJ huJ.1 hu hs.1 (L := range i)))
    have htime : Tendsto Prod.fst (around t₀ u) (𝓝 t₀) :=
      tendsto_iSup.2 fun P => tendsto_map'_iff.2 tendsto_fst
    filter_upwards [exists_isTailed_of_around hi hc hJ hσ huJ hu hε h huL huu hxy hy1
      (hP₂.and hP₆) hP₄, htime.eventually hP₃,
      htime.eventually hP₅] with q hq hq3 hq5 hqJ
    rcases hq hqJ with ⟨e₁, he₁⟩ | ⟨T, hT, w₁, hw₁, hTw, hclean, x₁, y₁, V₁, B₁, m₁, ρ₁, hV₁, hρp,
      hρn, hser, heq₁, hrange⟩
    · obtain ⟨h1, h2⟩ := hP'' hq5 he₁.2
      obtain ⟨θ, hθ⟩ := h1 (hqJ.1.comp e₁.contMDiff) (h2 q.2 e₁ hqJ rfl) fun p hp =>
        q.2.mapsTo_boundary ((Set.ext_iff.1 (e₁.preimage_boundary (by simp)) p).2 hp)
      exact .inl ⟨θ.trans e₁, hθ⟩
    · obtain ⟨h1, h2, h3⟩ := hP (hP' hq3 hT) hw₁.1
      obtain ⟨θ, hθ, hθκ⟩ := h1 hTw
      have h4 (k) {a : ℂ} (ha : a ∈ Ω) (ha' : ‖a‖ ≤ 7 / 4) : w₁ (κ k a) = w (q.1, T) (κ k a) :=
        (congrFun hθ (κ k a)).symm.trans (congrArg (w (q.1, T)) (hθκ k a ha ha'))
      obtain ⟨rfl, rfl⟩ := HasSheetSeries.eq hε h3.2.2 fun k a ha ha' =>
        (congrArg (φ q.1) (h4 k ha (by linarith))).symm.trans (hser k a ha ha')
      obtain ⟨h5, h6, h7, rfl, rfl, rfl⟩ := h2 V₁ B₁ m₁ ρ₁ hV₁ heq₁
      have h8 : c * (c * ρ₁) = ρ₁ := by rw [← mul_assoc, ← abs_mul_abs_self c, hc0]; ring
      have h9 : 0 < c * ρ₁ := by
        rcases h.domain with h10 | h10
        · rw [hc1 h10, one_mul]
          exact hρp h10
        · rw [hc2 h10, neg_one_mul]
          exact neg_pos.2 (hρn h10)
      have h10 : c * ρ₁ = |ρ₁| := by rw [← hca, abs_of_pos h9]
      refine .inr ⟨hclean, c * ρ₁, ⟨h9, h10.trans_lt (h6.trans_le (min_le_left _ _))⟩, ?_, ?_⟩
      · rw [h8, ← h7]
      obtain ⟨h11, h12, h13⟩ := hmη ρ₁ (mem_ball_zero_iff.2 (h6.trans_le (min_le_right _ _)))
      obtain ⟨h14, h15, h16, h17, -⟩ := hp ρ₁ h13
      rw [← h7] at h14 h15 h16 h17
      ext z
      have key := h.mem_image_path_iff (fun k a ha ha' =>
        (congrArg (fun z => φ q.1 z 0) (h4 k ha ha')).symm.trans (hTw.apply_zero k a ha
          (ha'.trans_lt (by norm_num)))) hV₁ hρ (mem_ball_zero_iff.1 h13) hs0.le
        (by rw [Real.norm_eq_abs] at h11; linarith) (mem_ball_zero_iff.1 h12).le h14 h15 h16 h17 z
      rw [h8, h10, hrange z]
      refine Iff.trans (or_congr ⟨?_, ?_⟩ (or_congr ?_ Iff.rfl)) key.symm
      · rintro ⟨p, hp, hz⟩
        exact ⟨θ p, fun k a ha ha' h => hp k a ha ha' (θ.injective (h.trans (hθκ k a ha ha').symm)),
          hz.trans (congrFun hθ p).symm⟩
      · rintro ⟨p, hp, hz⟩
        obtain ⟨p, rfl⟩ := θ.surjective p
        exact ⟨p, fun k a ha ha' h => hp k a ha ha' ((congrArg θ h).trans (hθκ k a ha ha')),
          hz.trans (congrFun hθ p)⟩
      · refine exists_congr fun k => exists_congr fun a => and_congr_right fun ha =>
          and_congr_right fun _ => and_congr_right fun ha' => ?_
        rw [h4 k ha ha']

end BareCurves
