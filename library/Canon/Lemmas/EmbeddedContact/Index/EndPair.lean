/-
The intersections near two ends at one orbit, after a motion that changes its direction.
-/
import Canon.Lemmas.EmbeddedContact.Index.DiscPair
import Canon.Lemmas.EmbeddedContact.Index.EndTurns
import Canon.Lemmas.EmbeddedContact.Index.IntersectionExists
import Canon.Lemmas.EmbeddedContact.Index.Pieces

/-!
# The intersections near two ends

Let the directions `ψ` and `ψ'` be frames of the contact planes over a closed orbit, and let two
surfaces have ends there.  If the second one is moved a little in the direction `ψ'` near its
puncture and in the direction `ψ` farther away, then it meets the first one near the two punctures
as often as `ψ'` turns in the frame `ψ`, times the multiplicities.  Near ends at different orbits or
at different ends of the line there are no intersections.

## Main definitions

* `EmbeddedContact.changedMotion P P' ε t`: one motion after another one.

## Main results

* `EmbeddedContact.eventually_hasIntersectionNumber_ends`: ends at one orbit.
* `EmbeddedContact.eventually_hasIntersectionNumber_pair`: any two ends.
-/

open Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold
open BorderedFloer.Strips.Adjunction (HasOrder)

noncomputable section

namespace EmbeddedContact

/-- The motion `P'` for the part `t` of the time `ε`, then the motion `P` for the rest. -/
def changedMotion {M : Type*} (P P' : ℝ → M → M) (ε t : ℝ) (y : M) : M :=
  P ((1 - t) * ε) (P' (t * ε) y)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x}
  {u v : Parametrisation M} {p : u.Domain} {p' : v.Domain} {P P' : ℝ → M → M} {σ : ℤˣ} {C : Set M}
  {m m' : ℕ}

omit [IsManifold (𝓡 3) ∞ M] in
theorem continuous_changedMotion (hP : IsMotion P ψ) (hP' : IsMotion P' ψ') :
    Continuous fun q : ℝ × ℝ × M => changedMotion P P' q.1 q.2.1 q.2.2 :=
  hP.contMDiff.continuous.comp (f := fun q : ℝ × ℝ × M =>
    ((1 - q.2.1) * q.1, P' (q.2.1 * q.1) q.2.2)) ((by fun_prop : Continuous fun q : ℝ × ℝ × M =>
      (1 - q.2.1) * q.1).prodMk (hP'.contMDiff.continuous.comp (f := fun q : ℝ × ℝ × M =>
        (q.2.1 * q.1, q.2.2)) (by fun_prop)))

omit [IsManifold (𝓡 3) ∞ M] in
/-- For a short time the motion keeps a compact set in a neighbourhood. -/
theorem eventually_changedMotion_mem (hP : IsMotion P ψ) (hP' : IsMotion P' ψ') {K N : Set M}
    (hK : IsCompact K) (hN : N ∈ 𝓝ˢ K) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, changedMotion P P' ε t y ∈ N := by
  have h1 := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK
  filter_upwards [h1.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun ε q => changedMotion P P' ε q.1 q.2 ∈ N) fun q hq => by
      refine ((continuous_changedMotion hP hP').tendsto (0, q)).eventually
        (p := fun y => y ∈ N) ?_
      have h2 : changedMotion P P' 0 q.1 q.2 = q.2 := by
        simp [changedMotion, hP.map_zero, hP'.map_zero]
      rw [h2]
      exact mem_nhdsSet_iff_forall.1 hN q.2 hq.2] with ε hε t ht y hy
  exact hε (t, y) ⟨ht, hy⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The points that the motion keeps in an open set. -/
theorem changedMotion_mem_nhdsSet (hP : IsMotion P ψ) (hP' : IsMotion P' ψ') {K N : Set M} {ε : ℝ}
    (hN : IsOpen N) (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, changedMotion P P' ε t y ∈ N) :
    {y | ∀ t ∈ Icc (0 : ℝ) 1, changedMotion P P' ε t y ∈ N} ∈ 𝓝ˢ K :=
  mem_nhdsSet_iff_forall.2 fun y hy => isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun y t => changedMotion P P' ε t y ∈ N) fun t ht => by
      have h1 : Continuous fun q : M × ℝ => changedMotion P P' ε q.2 q.1 :=
        (continuous_changedMotion hP hP').comp (f := fun q : M × ℝ => (ε, q.2, q.1)) (by fun_prop)
      exact (h1.tendsto (y, t)).eventually (hN.mem_nhds (h t ht y hy))

/-- The order at a puncture of a function of the points of the manifold. -/
theorem Parametrisation.IsEnd.hasOrder [T2Space M] (hα : IsContactForm o α)
    (h : u.IsEnd α p σ C m) {q : M → ℂ} (hq : ∀ y ∈ C, ContinuousAt q y) {γ : ℝ → M} {T : ℝ}
    (hγ : IsReebOrbit α γ T) (hC : range γ = C) {d : ℤ}
    (hd : Ends.HasWinding (fun t => q (γ t)) T d) {K : u.Domain → ℂ}
    (hK : ∀ᶠ z in 𝓝[≠] p, ContinuousAt K z ∧ K z = q (u.map z).2) :
    HasOrder (fun ζ => K ((chartAt ℂ p).symm ζ)) (chartAt ℂ p p) (-(σ * (m * d))) := by
  have h1 : {y | q y ≠ 0} ∈ 𝓝ˢ C := mem_nhdsSet_iff_forall.2 fun y hy => by
    obtain ⟨t, rfl⟩ := hC ▸ hy
    exact (hq _ hy).eventually_ne (hd.1 t)
  have h2 := (h.tendsToEnd hα).near h1
  obtain ⟨k, hk⟩ := BorderedFloer.Strips.Adjunction.exists_hasOrder (a := chartAt ℂ p p)
    (G := fun ζ => K ((chartAt ℂ p).symm ζ)) (by
      filter_upwards [(tendsto_chartAt_symm p).eventually (hK.and h2), nhdsWithin_le_nhds
        ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source (mem_chart_source ℂ p)))]
        with ζ hζ hζ'
      exact ⟨hζ.1.1.comp ((chartAt ℂ p).continuousAt_symm hζ'), by
        rw [hζ.1.2]
        exact hζ.2 0 (left_mem_Icc.2 zero_le_one)⟩)
  exact h.order_eq hα hq hγ hC hd hK hk ▸ hk

/-- **The intersections near two ends** at one orbit, if the second one is moved in the direction
`ψ'` near the puncture and in the direction `ψ` farther away. -/
theorem eventually_hasIntersectionNumber_ends [CompactSpace M] [T2Space M]
    [IsManifold 𝓘(ℂ) ω u.Domain] [T2Space u.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] [T2Space v.Domain]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hu : ContinuousOn u.map u.interior)
    (hv : ContinuousOn v.map v.interior) (hp : u.IsEnd α p σ C m) (hp' : v.IsEnd α p' σ C m')
    (hP : IsMotion P ψ) (hP' : IsMotion P' ψ') (hψ : IsFrameOn α ψ C) (hψ' : IsFrameOn α ψ' C)
    {d : ℤ} (hd : HasTurns α J ψ ψ' C d) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ᶠ R' in 𝓝[>] (0 : ℝ),
      (∀ z ∈ puncturedDisc p R, ∀ w ∈ puncturedDisc p' R', u.map z ≠ v.moved (P ε) w) ∧
      ∀ μ : v.Domain → ℝ, Continuous μ → (∀ w, μ w ∈ Icc (0 : ℝ) 1) →
        (∀ w ∈ puncturedDisc p' R', 1 / 2 ≤ ‖discCoordinate p' R' w‖ → μ w = 0) →
        (∀ᶠ w in 𝓝 p', μ w = 1) →
        HasIntersectionNumber α (puncturedDisc p R ×ˢ puncturedDisc p' R') u.map
          (fun w => ((v.map w).1, changedMotion P P' ε (μ w) (v.map w).2)) (σ * (m * m') * d) := by
  obtain ⟨γ, T, φ, hγ, rfl, hφ, hφq, hφd⟩ := hd
  have hwind : Ends.HasWinding (fun t => frameCoord α J ψ (γ t) (ψ' (γ t))) T d :=
    ⟨fun t => frameCoord_ne_zero hα hJ (hψ _ (mem_range_self t)) (hψ' _ (mem_range_self t)).1
      (hψ' _ (mem_range_self t)).2, φ, hφ, hφq, hφd⟩
  obtain ⟨Ψ, hΨ, hΨP, hΨψ⟩ := exists_isOrbitTube hα hJ hP hγ hψ
  obtain ⟨ρ, N, κ, η, h⟩ := hΨ.exists_isTubeChart hγ
  have hC : IsCompact (range γ) := isCompact_of_mem_reebOrbits hα ⟨γ, T, hγ, rfl⟩
  have hη (t : ℝ) {ε : ℝ} (hε : 0 < ε) (hερ : ε < ρ) : η (P ε (γ t)) = ε := by
    have h1 := (h.map_eq (t / T) (w := ε) (by simpa [abs_of_pos hε])).2
    rwa [hΨP, mul_div_cancel₀ _ hγ.1.ne'] at h1
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT h.pos, nhdsWithin_le_nhds
    (eventually_changedMotion_mem hP hP' hC (h.isOpen.mem_nhdsSet.2 h.range_subset)),
    nhdsWithin_le_nhds (h.eventually_hasWinding_angle hΨ hγ hP'),
    h.eventually_hasWinding hα hJ hΨ hγ hΨψ hψ hP.contMDiff_field hP' hψ' hwind]
    with ε hε hερ hεN hε1 hεd
  have hP'c : Continuous (P' ε) :=
    hP'.contMDiff.continuous.comp (f := fun y : M => (ε, y)) (by fun_prop)
  have hPc : Continuous (P ε) :=
    hP.contMDiff.continuous.comp (f := fun y : M => (ε, y)) (by fun_prop)
  -- the distance of the moved orbits
  have hηc {Q : M → M} (hQ : Continuous Q) {y : M} (hy : Q y ∈ N) :
      ContinuousAt (fun y => η (Q y)) y :=
    (h.continuousOn.continuousAt (h.isOpen.mem_nhds hy)).comp (f := Q) hQ.continuousAt
  obtain ⟨δ, hδ, hδρ, hδε, hδη⟩ : ∃ δ > 0, 5 * δ < ρ ∧ δ < ε ∧ ∀ t, δ < ‖η (P' ε (γ t))‖ := by
    obtain ⟨c, hc, hcη⟩ := hC.exists_forall_le' (f := fun y => ‖η (P' ε y)‖) (a := 0) (by
      rintro _ ⟨t, rfl⟩
      exact (hηc hP'c (hε1.1 t)).norm.continuousWithinAt) (by
      rintro _ ⟨t, rfl⟩
      exact norm_pos_iff.2 (hεd.1 t))
    have hε0 : 0 < ε := hε
    refine ⟨min (c / 2) (min (ε / 2) (ρ / 6)), by have := h.pos; positivity, ?_, ?_, fun t => ?_⟩
    · linarith [min_le_right (c / 2) (min (ε / 2) (ρ / 6)), min_le_right (ε / 2) (ρ / 6), h.pos]
    · linarith [min_le_right (c / 2) (min (ε / 2) (ρ / 6)), min_le_left (ε / 2) (ρ / 6)]
    · linarith [min_le_left (c / 2) (min (ε / 2) (ρ / 6)), hcη _ (mem_range_self t)]
  -- the first end
  have hup : ∀ᶠ z in 𝓝[≠] p, z ∈ u.interior ∧ (u.map z).2 ∈ N ∧ ‖η (u.map z).2‖ < δ := by
    have h1 : {y ∈ N | ‖η y‖ < δ} ∈ 𝓝ˢ (range γ) := by
      refine mem_nhdsSet_iff_forall.2 ?_
      rintro _ ⟨t, rfl⟩
      have h2 := h.range_subset (mem_range_self t)
      filter_upwards [h.isOpen.mem_nhds h2, (h.continuousOn.continuousAt
        (h.isOpen.mem_nhds h2)).norm.eventually_lt continuousAt_const (by
          rwa [(h.map_orbit hΨ.map_zero hγ.1 t).2, norm_zero])] with y hy hy' using ⟨hy, hy'⟩
    filter_upwards [nhdsNE_le_cofinite p u.punctures.finite_toSet.compl_mem_cofinite,
      (hp.tendsToEnd hα).near h1] with z hz hz'
    exact ⟨hz, hz' 0 (left_mem_Icc.2 zero_le_one)⟩
  filter_upwards [self_mem_nhdsWithin, eventually_isPuncturedDisc p,
    tendsto_two_mul.eventually (eventually_isPuncturedDisc p),
    tendsto_two_mul.eventually (eventually_forall_puncturedDisc hup)] with R hR hφ hφ2 hU2
  have hR0 : 0 < R := hR
  have hsub {z : u.Domain} (hz : z ∈ puncturedDisc p R) : z ∈ puncturedDisc p (2 * R) :=
    ⟨hz.1, hz.2.1, hz.2.2.trans (by linarith)⟩
  have hU {z : u.Domain} (hz : z ∈ puncturedDisc p R) := hU2 z (hsub hz)
  obtain ⟨H, hH⟩ : ∃ H : ℝ, ∀ z ∈ puncturedDisc p R, 1 / 2 ≤ ‖discCoordinate p R z‖ →
      |(u.map z).1| ≤ H := by
    obtain ⟨H, hH⟩ := ((hφ2.isCompact (r := 1 / 4) (s := 1 / 2) (by norm_num)
      one_half_lt_one).image_of_continuousOn (f := fun z => |(u.map z).1|)
        ((continuous_fst.abs.comp_continuousOn hu).mono fun z hz => (hU2 z hz.1).1)).bddAbove
    refine ⟨H, fun z hz hz' => hH ⟨z, ⟨hsub hz, ?_⟩, rfl⟩⟩
    have h1 : discCoordinate p (2 * R) z = discCoordinate p R z / 2 := by
      simp only [discCoordinate]
      push_cast
      rw [mul_comm, div_mul_eq_div_div]
    have h2 := (hφ.bijOn.mapsTo hz).2
    rw [h1, norm_div, Complex.norm_ofNat]
    constructor <;> linarith
  -- the second end
  have hvp : ∀ᶠ w in 𝓝[≠] p', w ∈ v.interior ∧ H < (σ : ℤ) * (v.map w).1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, changedMotion P P' ε t (v.map w).2 ∈ N) ∧
        δ < ‖η (P' ε (v.map w).2)‖ ∧ δ < (η (P ε (v.map w).2)).re := by
    have h1 : {y | δ < ‖η (P' ε y)‖ ∧ δ < (η (P ε y)).re} ∈ 𝓝ˢ (range γ) := by
      refine mem_nhdsSet_iff_forall.2 ?_
      rintro _ ⟨t, rfl⟩
      have h2 : P ε (γ t) ∈ N := by
        simpa [changedMotion, hP'.map_zero] using
          hεN 0 (left_mem_Icc.2 zero_le_one) _ (mem_range_self t)
      exact (continuousAt_const.eventually_lt (hηc hP'c (hε1.1 t)).norm (hδη t)).and
        (continuousAt_const.eventually_lt (Complex.continuous_re.continuousAt.comp (hηc hPc h2))
          (by simpa [hη t hε hερ.2] using hδε))
    filter_upwards [nhdsNE_le_cofinite p' v.punctures.finite_toSet.compl_mem_cofinite,
      (hp'.tendsToEnd hα).height H, (hp'.tendsToEnd hα).near h1,
      (hp'.tendsToEnd hα).near (changedMotion_mem_nhdsSet hP hP' h.isOpen hεN)] with w h2 h3 h4 h5
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    exact ⟨h2, h3 0 h0, h5 0 h0, h4 0 h0⟩
  filter_upwards [self_mem_nhdsWithin, eventually_isPuncturedDisc p',
    eventually_forall_puncturedDisc hvp] with R' hR' hφ' hU'
  refine ⟨fun z hz w hw he => ?_, fun μ hμ hμI hμ0 hμ1 => ?_⟩
  · have h1 := (hU' w hw).2.2.2.2.trans_le (Complex.re_le_norm _)
    have h2 := (hU hz).2.2
    rw [he] at h2
    exact lt_asymm h1 h2
  let S (w : v.Domain) : M := changedMotion P P' ε (μ w) (v.map w).2
  have hS {w : v.Domain} (hw : w ∈ puncturedDisc p' R') : S w ∈ N := (hU' w hw).2.2.1 _ (hμI w)
  have hSc : ContinuousOn S (puncturedDisc p' R') :=
    (continuous_changedMotion hP hP').comp_continuousOn (continuousOn_const.prodMk
      (hμ.continuousOn.prodMk (hv.snd.mono fun w hw => (hU' w hw).1)))
  have hvd : ∀ᶠ w in 𝓝[≠] p', ContinuousAt S w ∧ S w ∈ N ∧ S w = P' ε (v.map w).2 ∧
      δ < ‖η (P' ε (v.map w).2)‖ := by
    filter_upwards [eventually_mem_puncturedDisc p' hR', nhdsWithin_le_nhds hμ1] with w hw hw'
    exact ⟨hSc.continuousAt (hφ'.isOpen.mem_nhds hw), hS hw, by
      simp [S, hw', changedMotion, hP.map_zero], (hU' w hw).2.2.2.1⟩
  have hκc {y : M} (hy : y ∈ N) : ContinuousAt κ y :=
    h.continuousOn_angle.continuousAt (h.isOpen.mem_nhds hy)
  have ho1 := hp.hasOrder hα (q := κ) (fun y hy => hκc (h.range_subset hy)) hγ rfl (d := 1)
    (by simpa [hP'.map_zero] using (h.eventually_hasWinding_angle hΨ hγ hP').self_of_nhds.2)
    (K := fun z => κ (u.map z).2) (by
      filter_upwards [eventually_mem_puncturedDisc p hR0] with z hz
      exact ⟨(hκc (hU hz).2.1).comp (f := fun z => (u.map z).2) ((hu.snd.mono fun z hz =>
        (hU hz).1).continuousAt (hφ.isOpen.mem_nhds hz)), rfl⟩)
  have ho2 := hp'.hasOrder hα (q := fun y => κ (P' ε y)) (by
    rintro _ ⟨t, rfl⟩
    exact (hκc (hε1.1 t)).comp (f := P' ε) hP'c.continuousAt) hγ rfl hε1.2
    (K := fun w => κ (S w)) (hvd.mono fun w hw => ⟨(hκc hw.2.1).comp (f := S) hw.1, by
      rw [hw.2.2.1]⟩)
  have ho3 := hp'.hasOrder hα (q := fun y => η (P' ε y)) (by
    rintro _ ⟨t, rfl⟩
    exact hηc hP'c (hε1.1 t)) hγ rfl hεd
    (K := fun w => η (S w)) (hvd.mono fun w hw => ⟨(h.continuousOn.continuousAt
      (h.isOpen.mem_nhds hw.2.1)).comp (f := S) hw.1, by rw [hw.2.2.1]⟩)
  have hm : (0 : ℝ) < m := by exact_mod_cast hp.1
  have hn (t : ℝ) : ((-(σ * (m * 1)) : ℤ) : ℝ) * t = -(m * ((σ : ℤ) * t)) := by
    push_cast
    ring
  have h1 := h.hasIntersectionNumber hΨ hδ hδρ hR0 hR' hφ hφ' (f := u.map)
    (f' := fun w => ((v.map w).1, S w)) (hu.mono fun z hz => (hU hz).1)
    ((hv.fst.mono fun w hw => (hU' w hw).1).prodMk hSc) (fun z hz => (hU hz).2) (fun w hw => hS hw)
    ?_ ho1 ho2 ho3 (fun w hw hw1 => ?_)
    (hvd.mono fun w hw => by rw [hw.2.2.1]; exact hw.2.2.2.le) (fun c => ?_) fun z hz w hw hz1 => ?_
  · convert h1 using 1
    rw [mul_one, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_natCast,
      Int.isUnit_iff_natAbs_eq.1 σ.isUnit, one_mul]
    ring
  · have h2 : (σ : ℤ) * σ = 1 := by rcases Int.units_eq_one_or σ with h2 | h2 <;> simp [h2]
    have h3 : -((σ : ℤ) * (m * 1)) * -(σ * (m' * 1)) = m * m' := by linear_combination m * m' * h2
    rw [h3]
    exact_mod_cast mul_pos hp.1 hp'.1
  · have h2 : S w = P ε (v.map w).2 := by simp [S, hμ0 w hw hw1, changedMotion, hP'.map_zero]
    show δ ≤ (η (S w)).re
    rw [h2]
    exact (hU' w hw).2.2.2.2.le
  · filter_upwards [(hp.tendsToEnd hα).height (-c / m)] with z hz
    have h2 := hz 0 (left_mem_Icc.2 zero_le_one)
    rw [div_lt_iff₀ hm] at h2
    rw [hn]
    linarith
  · have h2 := hH z hz hz1
    have h3 := (hU' w hw).2.1
    have h4 : (σ : ℤ) * (u.map z).1 ≤ |(u.map z).1| := by
      rcases Int.units_eq_one_or σ with h4 | h4 <;> simp [h4, le_abs_self, neg_le_abs]
    rw [hn, hn]
    nlinarith

variable {σ' : ℤˣ} {C' : Set M}

/-- Ends at different orbits or at different ends of the line are apart, also after a short
motion. -/
theorem eventually_exists_disjoint [T2Space M] (hα : IsContactForm o α) (hp : u.IsEnd α p σ C m)
    (hp' : v.IsEnd α p' σ' C' m') (hP : IsMotion P ψ) (hP' : IsMotion P' ψ')
    (hne : ¬(σ = σ' ∧ C = C')) : ∀ᶠ ε in 𝓝 (0 : ℝ), ∃ A B : Set (ℝ × M), Disjoint A B ∧
      (∀ᶠ z in 𝓝[≠] p, u.map z ∈ A) ∧ ∀ᶠ w in 𝓝[≠] p', ∀ t ∈ Icc (0 : ℝ) 1,
        ((v.map w).1, changedMotion P P' ε t (v.map w).2) ∈ B := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  by_cases hσ : σ = σ'
  · have hCo : C ∈ reebOrbits α := by
      obtain ⟨-, γ, T, c, hγ, hC, -⟩ := hp
      exact ⟨γ, T, hγ, hC⟩
    have hCo' : C' ∈ reebOrbits α := by
      obtain ⟨-, γ, T, c, hγ, hC, -⟩ := hp'
      exact ⟨γ, T, hγ, hC⟩
    have hC' := isCompact_of_mem_reebOrbits hα hCo'
    obtain ⟨N, N', hN, hN', hCN, hCN', hNN⟩ := SeparatedNhds.of_isCompact_isCompact
      (isCompact_of_mem_reebOrbits hα hCo) hC' (disjoint_left.2 fun x hx hx' =>
        hne ⟨hσ, eq_of_mem_reebOrbits hα hCo hCo' hx hx'⟩)
    filter_upwards [eventually_changedMotion_mem hP hP' hC' (hN'.mem_nhdsSet.2 hCN')] with ε hε
    refine ⟨univ ×ˢ N, univ ×ˢ N', disjoint_left.2 fun x hx hx' => disjoint_left.1 hNN hx.2 hx'.2,
      ((hp.tendsToEnd hα).near (hN.mem_nhdsSet.2 hCN)).mono fun z hz => ⟨mem_univ _, hz 0 h0⟩,
      ((hp'.tendsToEnd hα).near (changedMotion_mem_nhdsSet hP hP' hN' hε)).mono
        fun w hw t ht => ⟨mem_univ _, hw 0 h0 t ht⟩⟩
  · exact .of_forall fun ε => ⟨{x | 0 < ((σ : ℤ) : ℝ) * x.1}, {x | 0 < ((σ' : ℤ) : ℝ) * x.1},
      disjoint_left.2 fun x hx hx' => hσ (eq_of_pos_mul hx hx'),
      ((hp.tendsToEnd hα).height 0).mono fun z hz => hz 0 h0,
      ((hp'.tendsToEnd hα).height 0).mono fun w hw t _ => hw 0 h0⟩

/-- **The intersections near two ends**, if the second one is moved in the direction `ψ'` near the
puncture and in the direction `ψ` farther away. -/
theorem eventually_hasIntersectionNumber_pair [CompactSpace M] [T2Space M]
    [IsManifold 𝓘(ℂ) ω u.Domain] [T2Space u.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] [T2Space v.Domain]
    (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (hu : ContinuousOn u.map u.interior)
    (hv : ContinuousOn v.map v.interior) (hp : u.IsEnd α p σ C m) (hp' : v.IsEnd α p' σ' C' m')
    (hP : IsMotion P ψ) (hP' : IsMotion P' ψ') {k d : ℤ}
    (hd : σ = σ' → C = C' → IsFrameOn α ψ C ∧ IsFrameOn α ψ' C ∧ HasTurns α J ψ ψ' C d ∧
      k = σ * (m * m') * d) (hk : ¬(σ = σ' ∧ C = C') → k = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ R in 𝓝[>] (0 : ℝ), ∀ᶠ R' in 𝓝[>] (0 : ℝ),
      (∀ z ∈ puncturedDisc p R, ∀ w ∈ puncturedDisc p' R', u.map z ≠ v.moved (P ε) w) ∧
      ∀ μ : v.Domain → ℝ, Continuous μ → (∀ w, μ w ∈ Icc (0 : ℝ) 1) →
        (∀ w ∈ puncturedDisc p' R', 1 / 2 ≤ ‖discCoordinate p' R' w‖ → μ w = 0) →
        (∀ᶠ w in 𝓝 p', μ w = 1) →
        HasIntersectionNumber α (puncturedDisc p R ×ˢ puncturedDisc p' R') u.map
          (fun w => ((v.map w).1, changedMotion P P' ε (μ w) (v.map w).2)) k := by
  by_cases h : σ = σ' ∧ C = C'
  · obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3, rfl⟩ := hd rfl rfl
    exact eventually_hasIntersectionNumber_ends hα hJ hu hv hp hp' hP hP' h1 h2 h3
  · rw [hk h]
    filter_upwards [nhdsWithin_le_nhds (eventually_exists_disjoint hα hp hp' hP hP' h)] with ε hε
    obtain ⟨A, B, hAB, hA, hB⟩ := hε
    filter_upwards [eventually_forall_puncturedDisc hA] with R hR
    filter_upwards [eventually_forall_puncturedDisc hB] with R' hR'
    have h1 {z : u.Domain} (hz : z ∈ puncturedDisc p R) {w : v.Domain}
        (hw : w ∈ puncturedDisc p' R') {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
        u.map z ≠ ((v.map w).1, changedMotion P P' ε t (v.map w).2) := fun he =>
      disjoint_left.1 hAB (hR z hz) (he ▸ hR' w hw t ht)
    refine ⟨fun z hz w hw => ?_, fun μ _ hμ _ _ =>
      hasIntersectionNumber_zero fun r hr => h1 hr.1 hr.2 (hμ r.2)⟩
    simpa [changedMotion, hP'.map_zero, Parametrisation.moved] using
      h1 hz hw (left_mem_Icc.2 zero_le_one)

end EmbeddedContact
