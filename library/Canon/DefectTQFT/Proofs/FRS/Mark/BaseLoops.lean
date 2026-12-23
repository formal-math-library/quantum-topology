/-
Loops around the fragments of the model of the normal form.
-/
import Canon.DefectTQFT.Proofs.FRS.Mark.ZoneLoop
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Twist

/-!
# Loops around the model fragments

In a model whose zones are the discs of radius `29 / 10` of frames at the insertions and whose
reference shows the model fragments there, the fragment runs up the radius of angle `π / 2` and a
loop in a thin ring is turned to cross any other radius.  So loops can be added as soon as they
can in the wide rings.

## Main results

* `DefectTQFT.FRS.IsLooped.rotate`: a turned loop.
* `DefectTQFT.FRS.hasLoops_of_hasWideLoops`: loops around all fragments of the model.
-/

open CategoryTheory MonoidalCategory Set Filter Metric DGGPR
open RibbonGraphB (unitSquare smoothStep contDiff_smoothStep smoothStep_of_le smoothStep_of_ge
  smoothStep_nonneg smoothStep_le_one)
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

open _root_.DefectTQFT.Net (polar)

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {A : C} [FrobeniusObj A]
  {X : WorldSheet k A} {D : Double X}

/-- An angle between two of one period after `β` is not `β`. -/
theorem dir_ne_of_mem_period {β x y t : ℝ} (hx : x ∈ Ioo β (β + 2 * Real.pi))
    (hy : y ∈ Ioo β (β + 2 * Real.pi)) (ht : t ∈ Icc (0 : ℝ) 1) :
    Net.dir (x + (y - x) * t) ≠ Net.dir β := by
  intro he
  obtain ⟨n, hn⟩ := Net.dir_eq_dir_iff.1 he.symm
  have h := (convex_Ioo β (β + 2 * Real.pi)).add_smul_sub_mem hx hy ht
  rw [smul_eq_mul, mul_comm t, hn] at h
  have hp := Real.pi_pos
  rcases le_or_gt n 0 with h' | h'
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast h'
    nlinarith [h.1]
  · have : (1 : ℝ) ≤ n := by exact_mod_cast (show (1 : ℤ) ≤ n by omega)
    nlinarith [h.2]

/-- An angle of another direction has a lift in the period after `β`. -/
theorem exists_mem_period {α β : ℝ} (h : Net.dir α ≠ Net.dir β) :
    ∃ α' ∈ Ioo β (β + 2 * Real.pi), Net.dir α' = Net.dir α := by
  obtain ⟨n, hn⟩ := Net.exists_lift_mem_Ioo fun n he => h (Net.dir_eq_dir_iff.2 ⟨n, he⟩).symm
  exact ⟨_, hn, (Net.dir_eq_dir_iff.2 ⟨n, rfl⟩).symm⟩

/-- **A turned loop.**  Where the network is a radius in a ring, a loop there across one other
radius gives one across each other radius. -/
theorem IsLooped.rotate (Z : RTTheory k θ d) {N K : Network X} {W : Net.Disc X.carrier}
    {z : Net.Disc X.carrier} (hch : z.chart = W.chart) (hce : z.centre = W.centre)
    (hzW : z.radius < W.radius) (hoff : W.radius < W.centre 0) {α σ r R β : ℝ} (hr : 0 ≤ r)
    (hR : R ≤ z.radius) (h : IsLooped D N K z α σ r R) (hN : N.IsPlanarIn (z.openRing r R))
    (hint : W.carrier ⊆ (𝓡∂ 2).interior X.carrier)
    (hc : ∀ e, Disjoint (N.plaque e '' unitSquare) (z.openRing r R))
    (hline : ∀ ρ ∈ Ioo r R, ∀ φ,
      z.coord.symm (polar z.centre ρ φ) ∈ N.trace ↔ Net.dir φ = Net.dir β)
    (hdir : Net.dir α ≠ Net.dir β) {α' : ℝ} (hdir' : Net.dir α' ≠ Net.dir β) :
    ∃ K₁ : Network X, HaveEqualVectors Z.map Z.unit D K K₁ ∧
      IsLooped D N K₁ z α' σ r R := by
  classical
  obtain ⟨x, hx, hxα⟩ := exists_mem_period hdir
  obtain ⟨y, hy, hyα⟩ := exists_mem_period hdir'
  have hx' := h.congr_angle hxα
  obtain ⟨a, b, hra, hab, hbR, hag⟩ := h.agree
  have hco : z.coord = W.coord := by rw [Net.Disc.coord, Net.Disc.coord, hch]
  have hoffz : z.radius < z.centre 0 := hce ▸ hzW.trans hoff
  set a'' := (r + a) / 2 with ha''
  set b'' := (b + R) / 2 with hb''
  set a₁ := (a'' + a) / 2 with ha₁
  set b₁ := (b + b'') / 2 with hb₁
  set χ : ℝ → ℝ := fun ρ => smoothStep a'' a₁ ρ * (1 - smoothStep b₁ b'' ρ) with hχ
  have hχI : ∀ ρ, χ ρ ∈ Icc (0 : ℝ) 1 := fun ρ => by
    have h1 : smoothStep a'' a₁ ρ ≤ 1 := smoothStep_le_one _ _ _
    have h2 : 0 ≤ smoothStep a'' a₁ ρ := smoothStep_nonneg _ _ _
    have h3 : smoothStep b₁ b'' ρ ≤ 1 := smoothStep_le_one _ _ _
    have h4 : 0 ≤ smoothStep b₁ b'' ρ := smoothStep_nonneg _ _ _
    exact ⟨mul_nonneg h2 (by linarith), mul_le_one₀ h1 (by linarith) (by linarith)⟩
  have hχ0 : ∀ ρ ∉ Icc a'' b'', χ ρ = 0 := fun ρ hρ => by
    rcases lt_or_ge ρ a'' with h' | h'
    · simp [hχ, smoothStep_of_le (show a'' < a₁ by linarith) h'.le]
    · have h'' : b'' < ρ := not_le.1 fun h'' => hρ ⟨h', h''⟩
      simp [hχ, smoothStep_of_ge (show b₁ < b'' by linarith) h''.le]
  have hχ1 : ∀ ρ ∈ Ioo a₁ b₁, χ ρ = 1 := fun ρ hρ => by
    simp [hχ, smoothStep_of_ge (show a'' < a₁ by linarith) hρ.1.le,
      smoothStep_of_le (show b₁ < b'' by linarith) hρ.2.le]
  obtain ⟨ψ, hψs, hψ⟩ := W.exists_twist hoff (f := fun ρ => (y - x) * χ ρ)
    (show 0 < a'' by linarith) (show b'' < W.radius by linarith)
    (contDiff_const.mul ((contDiff_smoothStep _ _).mul
      (contDiff_const.sub (contDiff_smoothStep _ _))))
    fun ρ hρ => by simp [hχ0 ρ hρ]
  have hS : ψ.support = z.coord.symm '' (closedBall z.centre b'' \ ball z.centre a'') := by
    rw [hψs, hco, hce]
  have hψV : ψ.support ⊆ z.openRing r R := fun p hp => by
    obtain ⟨h1, h2, h3⟩ :=
      (Net.Disc.mem_closedRing_iff hoffz (show b'' ≤ z.radius by linarith)).1 (hS ▸ hp)
    exact ⟨h1, show r < dist (z.coord p) z.centre by linarith,
      show dist (z.coord p) z.centre < R by linarith⟩
  have hpos : ∀ p ∈ z.openRing r R, 0 < D.height p := fun p hp =>
    height_pos_of_interior D (hint ⟨hch ▸ hp.1, mem_closedBall.2 (by
      have h2 : dist (z.coord p) z.centre < R := hp.2.2
      rw [hco, hce] at h2
      linarith)⟩)
  obtain ⟨c, hc0, hcb⟩ : ∃ c, 0 < c ∧ ∀ p ∈ ψ.support, c ^ 2 < D.height p := by
    rcases ψ.support.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨p₀, hp₀, hmin⟩ := ψ.isCompact_support.exists_isMinOn hne
      D.isBoundaryDefining.contMDiff.continuous.continuousOn
    have h0 := hpos p₀ (hψV hp₀)
    refine ⟨Real.sqrt (D.height p₀) / 2, by positivity, fun p hp => ?_⟩
    have h1 : D.height p₀ ≤ D.height p := hmin hp
    rw [div_pow, Real.sq_sqrt h0.le]
    linarith
  have hmiss : ∀ t ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Ioo r R,
      z.coord.symm (polar z.centre ρ (x + (y - x) * t)) ∉ N.trace := fun t ht ρ hρ hm =>
    dir_ne_of_mem_period hx hy ht ((hline ρ hρ _).1 hm)
  refine ⟨(K.slabMotion ψ (half_pos hc0) (half_lt_self hc0)).moved,
    K.haveEqualVectors_slabMotion Z ψ _ _ hcb, ?_⟩
  refine IsLooped.congr_angle (α := x + (y - x)) ?_ (by rw [add_sub_cancel, hyα])
  refine hx'.slide hoffz rfl rfl hoffz hr hR hR hpos hN ψ (half_pos hc0) (half_lt_self hc0) hcb
    (z.isOpen_openRing r R) hψV hN.slice (s := fun ρ => ρ) (g := fun ρ => (y - x) * χ ρ)
    contDiff_id strictMono_id rfl rfl rfl (fun ρ hρ t => ?_) hag hra (show a₁ < a by linarith)
    (show b < b₁ by linarith) hbR (fun ρ hρ => by simp [hχ1 ρ hρ])
    (a' := a'') (b' := b'') (show r < a'' by linarith) (show a'' < b'' by linarith)
    (show b'' < R by linarith) (show a'' ≤ a by linarith) (show b ≤ b'' by linarith) ?_
    (fun U hU ρ hρ hcond hUN => ?_) (fun ρ hρ => ?_) (fun ρ hρ => ?_)
  · rw [hce, hco]
    exact hψ ρ ⟨hρ.1, by linarith [hρ.2]⟩ t
  · refine N.agreeOn_slabMotion ψ _ _ hcb ?_ fun e q _ _ => (hc e).mono_right hψV
    rw [hS]
    exact disjoint_compl_right
  · -- the support lies in every wider ring
    have hT : ψ.toFun 1 ⁻¹' U = U := by
      ext p
      have hU' : ∀ p ∈ ψ.support, p ∈ U := fun p hp => by
        obtain ⟨h1, h2, h3⟩ :=
          (Net.Disc.mem_closedRing_iff hoffz (show b'' ≤ z.radius by linarith)).1 (hS ▸ hp)
        exact (hcond p h1 (by linarith)).2 (by linarith)
      by_cases hp : p ∈ ψ.support
      · exact iff_of_true (hU' _ (ψ.mapsTo_support 1 hp)) (hU' _ hp)
      · rw [mem_preimage, ψ.fixed 1 p hp]
    rwa [hT]
  · simpa using hmiss 0 (left_mem_Icc.2 zero_le_one) ρ hρ
  · rw [show x + (y - x) - (y - x) * χ ρ = x + (y - x) * (1 - χ ρ) by ring]
    exact hmiss _ ⟨by linarith [(hχI ρ).2], by linarith [(hχI ρ).1]⟩ ρ hρ

variable {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ}

/-- **Loops around the model fragments**: a model with the zones of the normal form, deeper than
its collar there, whose reference shows the model fragments, has loops around all fragments once
loops can be added in the wide rings. -/
theorem hasLoops_of_hasWideLoops (Z : RTTheory k θ d) (h₀ : IsColumnData D F m κ) {P : Model D}
    (hzone : ∀ b, P.zone b = (F b).insertionDisc.shrink (29 / 10) (F b).insertionRadius_bound.1
      (F b).insertionRadius_bound.2.le)
    (hdeep : ∀ b, ∀ x ∈ (F b).insertionDisc.carrier, 1 < P.depth x)
    (href : P.ref.IsInRegion D)
    (hag : Network.AgreeOn D.height P.ref (fragmentModel isBend_slitBend h₀) P.zones)
    (hwide : ∀ b, HasWideLoops Z h₀ b) : HasLoops Z P := by
  intro b
  set W := (F b).insertionDisc
  set z := W.shrink (29 / 10) (F b).insertionRadius_bound.1 (F b).insertionRadius_bound.2.le
  obtain ⟨hcen, hR, -, hWi, -⟩ := (F b).insertionDisc_spec
  have hoff : W.radius < W.centre 0 := by rw [hR, hcen]; norm_num [discCentre]
  have hzr : (29 / 10 : ℝ) < W.radius := (F b).insertionRadius_bound.2
  have hsub : W.openRing (57 / 20) (29 / 10) ⊆ z.openPart := fun x hx =>
    ⟨hx.1, mem_ball.2 hx.2.2⟩
  have hzP : z.openPart ⊆ P.zones := fun x hx => mem_iUnion.2 ⟨b, by rw [hzone b]; exact hx⟩
  have hpos : ∀ x ∈ W.openRing (57 / 20) (29 / 10), 0 < D.height x := fun x hx =>
    height_pos_of_interior D (hWi (W.openRing_subset_carrier hzr.le hx))
  obtain ⟨hMc, hMfig⟩ := fragmentModel_exit h₀ b
  -- networks with the fragment in the zone
  have hfrag : ∀ N : Network X, N.IsInRegion D →
      Network.AgreeOn D.height N (fragmentModel isBend_slitBend h₀) z.openPart →
      N.IsLevelIn (W.openRing (57 / 20) (29 / 10)) ∧
      (∀ e, Disjoint (N.plaque e '' unitSquare) (W.openRing (57 / 20) (29 / 10))) ∧
      ∀ ρ ∈ Ioo (57 / 20 : ℝ) (29 / 10), ∀ φ,
        W.coord.symm (polar W.centre ρ φ) ∈ N.trace ↔ Net.dir φ = Net.dir (Real.pi / 2) := by
    intro N hN hagN
    have hc : ∀ e, Disjoint (N.plaque e '' unitSquare) (W.openRing (57 / 20) (29 / 10)) :=
      fun e => disjoint_left.2 fun x ⟨q, hq, hqx⟩ hx => by
        obtain ⟨e', he'⟩ := hagN.exists_plaque hq (hqx ▸ hsub hx)
        exact disjoint_left.1 (hMc e') (he' (mem_image_of_mem _ hq)) (hqx ▸ hx)
    have hfig := (hagN.mono hsub).1.trans hMfig
    have hlev := hN.isLevelIn_of_line hpos hfig
    exact ⟨hlev, hc, fun ρ hρ φ =>
      line_points (by norm_num) (by norm_num) hlev.slice hpos hc hfig hρ φ⟩
  obtain ⟨hlev, hPc, hPpts⟩ := hfrag P.ref href (hag.mono hzP)
  refine ⟨57 / 20, Real.pi / 2,
    ⟨by norm_num, by rw [hzone b]; show (57 / 20 : ℝ) < 29 / 10; norm_num, ?_, ?_, ?_⟩, ?_⟩
  · rw [hzone b]; exact hPpts
  · rw [hzone b]; exact hPc
  · rw [hzone b]; exact hlev
  rw [hzone b]
  intro r' hr' N hN hNag hpl hslice α hα σ hσ
  have hNmodel := hNag.trans (hag.mono hzP)
  obtain ⟨-, hNc, hNpts⟩ := hfrag N hN hNmodel
  obtain ⟨α₀, K, hdir, hv, hK⟩ := exists_loop_in_zone Z h₀ (hwide b) hN hNmodel hr' hpl
    (fun w hw hwW hwd => hslice w hw (hdeep b _ hwW) fun hm => by
      obtain ⟨b', hb'⟩ := mem_iUnion.1 hm
      rw [hzone b'] at hb'
      rcases eq_or_ne b' b with rfl | hne
      · exact (mem_ball.1 hb'.2).not_ge hwd
      · exact disjoint_left.1 (h₀.isInsertionDiscs.disjoint b' b hne)
          (((F b').insertionDisc.carrier_shrink_subset _ _)
            (Net.Disc.openPart_subset_carrier _ hb')) hwW) hσ
  obtain ⟨K₁, hv₁, hK₁⟩ := IsLooped.rotate Z (W := W) (z := z) rfl rfl hzr hoff
    (show (0 : ℝ) ≤ r' by linarith [hr'.1]) le_rfl hK hpl hWi
    (fun e => (hNc e).mono_right (W.openRing_mono hr'.1.le le_rfl))
    (fun ρ hρ φ => hNpts ρ ⟨hr'.1.trans hρ.1, hρ.2⟩ φ) hdir hα
  exact ⟨K₁, hv.trans hv₁, hK₁⟩

end DefectTQFT.FRS

end
