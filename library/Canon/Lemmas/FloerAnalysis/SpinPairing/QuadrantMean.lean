/-
The point measure at a crossing from one quadrant and the jumps across the two bands.
-/
import Canon.Lemmas.FloerAnalysis.CLS.DomainBoundary
import Canon.Lemmas.FloerAnalysis.IND.EulerMeasureSum
import Canon.Lemmas.FloerAnalysis.SpinClass.SurfaceJumps

/-!
# The point measure from one quadrant

Near a crossing of two curves on circles of the level the first coordinate of either band is a
continuous function which vanishes on its curve alone and changes sign there.  So a function on
the regions changes between neighbouring quarters by the jumps read in the bands, and its mean
over the quarters is its value at one of them less half of the two jumps towards that one.

## Main results

* `FloerAnalysis.SpinPairing.exists_height`: the first coordinate of a band near its curve.
* `FloerAnalysis.SpinPairing.exists_axis_jump`: its sign and the jump in a crossing chart.
* `FloerAnalysis.SpinPairing.exists_quadrant`: the point measure from one quadrant.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function PoleDegree EulerVect Metric FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FloerAnalysis.SpinPairing

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ℕ} {S : Type} [TopologicalSpace S] [Nonempty S] {ι : S → M}

/-- **The height over a curve.**  The first coordinate of the band is continuous near the curve,
vanishes on it alone, and is the parameter of the lines of constant angle through its points. -/
theorem exists_height {w : ∀ q : M, TangentSpace (𝓡 3) q} {F : LowerFlow w g}
    {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : F.Bands L)
    (hemb : Topology.IsEmbedding ι) (hrange : range ι = F.level) {i : Fin g} {c : Circle → S}
    (hc : Continuous c) (hci : range (fun s => ι (c s)) = F.circle i) {p : S} (hp : p ∈ range c) :
    ∃ (W : Set S) (h : S → ℝ), W ∈ 𝓝 p ∧ ContinuousOn h W ∧
      (∀ x ∈ W, |h x| ≤ B.ε i ∧ ∃ θ, ι x = B.param i (h x, θ)) ∧
      (∀ x ∈ W, h x = 0 ↔ x ∈ range c) ∧
      ∀ x ∈ range c, ∃ θ, ι x = B.param i (0, θ) ∧
        Tendsto (fun δ => invFun ι (B.param i (δ, θ))) (𝓝 0) (𝓝 x) ∧
        ∀ᶠ δ in 𝓝 (0 : ℝ), h (invFun ι (B.param i (δ, θ))) = δ := by
  have hC : IsCompact (F.circle i) := hci ▸ isCompact_range (hemb.continuous.comp hc)
  have hne : (F.circle i).Nonempty := hci ▸ range_nonempty _
  have hcirc : ∀ x, x ∈ range c ↔ ∃ θ, B.param i (0, θ) = ι x := fun x => by
    refine Iff.trans ?_ (mem_circle_iff (B.isRadius i) hC hne)
    rw [← hci]
    exact ⟨fun ⟨s, hs⟩ => ⟨s, congrArg ι hs⟩, fun ⟨s, hs⟩ => ⟨s, hemb.injective hs⟩⟩
  have h0 : ∀ θ : ℝ, ((0 : ℝ), θ) ∈ B.strip i := fun θ =>
    ⟨⟨by linarith [B.ε_pos i], (B.ε_pos i).le⟩, mem_univ _⟩
  have hper : ∀ δ : ℝ, Periodic (fun θ : ℝ => ((δ, θ) : ℝ × ℝ).1) (2 * π) := fun _ _ => rfl
  have hcl : IsClosed (B.band i) := by
    have e : B.band i = B.param i '' (Icc (-B.ε i) (B.ε i) ×ˢ Icc (0 : ℝ) (2 * π)) := by
      refine subset_antisymm (fun q hq => ?_)
        (image_mono (Set.prod_mono le_rfl (subset_univ _)))
      obtain ⟨u, hu, hu2, rfl⟩ := B.exists_param_Ico i hq 0
      exact ⟨u, ⟨hu.1, hu2.1, by linarith [hu2.2]⟩, rfl⟩
    rw [e]
    exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
      ((B.continuousOn_param i).mono (Set.prod_mono le_rfl (subset_univ _)))).isClosed
  set h : S → ℝ := fun x => B.descend i (fun u : ℝ × ℝ => u.1) (ι x)
  have hval : ∀ x u, u ∈ B.strip i → B.param i u = ι x → h x = u.1 := fun x u hu e => by
    simp only [h, ← e, B.descend_param i (G := fun u : ℝ × ℝ => u.1) hper hu]
  refine ⟨ι ⁻¹' B.band i, h, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨θ, hθ⟩ := (hcirc p).1 hp
    have hn : F.annulus i (B.R i) '' (Ioo (-B.ε i) (B.ε i) ×ˢ univ) ∈
        𝓝[F.level] F.annulus i (B.R i) (0, θ) :=
      image_annulus_mem_nhdsWithin (B.isRadius i) (B.ε_le i)
        (fun δ θ => B.crossing i δ θ) (by simpa using B.ε_pos i)
    rw [show F.annulus i (B.R i) (0, θ) = ι p from hθ, mem_nhdsWithin] at hn
    obtain ⟨U, hU, hpU, hUs⟩ := hn
    refine mem_of_superset ((hU.preimage hemb.continuous).mem_nhds hpU) fun x hx => ?_
    exact image_mono (Set.prod_mono Ioo_subset_Icc_self le_rfl)
      (hUs ⟨hx, hrange ▸ mem_range_self x⟩)
  · exact (B.continuousOn_descend i hper hcl le_rfl continuous_fst.continuousOn).comp
      hemb.continuous.continuousOn (mapsTo_preimage _ _)
  · rintro x ⟨u, hu, e⟩
    rw [hval x u hu e]
    exact ⟨abs_le.2 hu.1, u.2, e.symm⟩
  · rintro x ⟨u, hu, e⟩
    rw [hval x u hu e, hcirc]
    refine ⟨fun h0' => ⟨u.2, ?_⟩, fun ⟨θ, hθ⟩ => ?_⟩
    · rw [← e, ← h0']
      rfl
    · exact (B.eq_of_param i hu (h0 θ) (e.trans hθ.symm)).1
  · intro x hx
    obtain ⟨θ, hθ⟩ := (hcirc x).1 hx
    have hstr : B.strip i ∈ 𝓝 ((0 : ℝ), θ) :=
      prod_mem_nhds (Icc_mem_nhds (by linarith [B.ε_pos i]) (B.ε_pos i)) univ_mem
    have hcont : ContinuousAt (fun δ : ℝ => (δ, θ)) 0 := by fun_prop
    have hev : ∀ᶠ δ in 𝓝 (0 : ℝ), (δ, θ) ∈ B.strip i ∧
        ι (invFun ι (B.param i (δ, θ))) = B.param i (δ, θ) := by
      filter_upwards [hcont.preimage_mem_nhds hstr] with δ hδ
      refine ⟨hδ, invFun_eq ?_⟩
      show B.param i (δ, θ) ∈ range ι
      rw [hrange]
      exact F.exit_mem_level (B.crossing i δ θ (abs_le.2 hδ.1))
    refine ⟨θ, hθ.symm, ?_, hev.mono fun δ hδ => hval _ (δ, θ) hδ.1 hδ.2.symm⟩
    rw [hemb.toIsInducing.tendsto_nhds_iff, ← hθ]
    exact ((((B.continuousOn_param i).continuousAt hstr).comp
      (f := fun δ : ℝ => (δ, θ)) (x := 0) hcont).tendsto).congr'
      (hev.mono fun δ hδ => hδ.2.symm)

/-- **The jump at an axis.**  In the unit disc let a height vanish exactly on the zero line of a
coordinate and take both signs near each of its points off the zero line of a second coordinate,
with the jump `A` between them.  Then it has one sign on either side and the values on the two
sides differ by `A` up to that sign. -/
theorem exists_axis_jump {f : ℂ → ℝ} {P : ℂ → ℤ} {A : ℤ} (L L' : ℂ →L[ℝ] ℝ)
    (hf : ContinuousOn f (ball (0 : ℂ) 1)) (hf0 : ∀ z ∈ ball (0 : ℂ) 1, f z = 0 ↔ L z = 0)
    (hP : ∀ z ∈ ball (0 : ℂ) 1, ∀ z' ∈ ball (0 : ℂ) 1,
      0 < L z * L z' → 0 < L' z * L' z' → P z = P z')
    (hγ : ∀ z₀ ∈ ball (0 : ℂ) 1, L z₀ = 0 → L' z₀ ≠ 0 → ∃ γ : ℝ → ℂ, Tendsto γ (𝓝 0) (𝓝 z₀) ∧
      (∀ᶠ δ in 𝓝 (0 : ℝ), f (γ δ) = δ) ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (γ δ) - P (γ (-δ)) = A)
    {u : ℂ} (hu : u ∈ ball (0 : ℂ) 1) (hu0 : L u = 0) (hu' : L' u ≠ 0) :
    ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ (∀ z ∈ ball (0 : ℂ) 1, L z ≠ 0 → 0 < (e : ℝ) * (L z * f z)) ∧
      ∀ z ∈ ball (0 : ℂ) 1, ∀ z' ∈ ball (0 : ℂ) 1, 0 < L z → L z' < 0 → L' z' = L' z →
        ∀ z₀ ∈ ball (0 : ℂ) 1, L z₀ = 0 → 0 < L' z * L' z₀ → P z - P z' = e * A := by
  have hsame : ∀ z ∈ ball (0 : ℂ) 1, ∀ z' ∈ ball (0 : ℂ) 1, 0 < L z * L z' →
      0 < f z * f z' := by
    intro z hz z' hz' h
    have hG : IsPreconnected (ball (0 : ℂ) 1 ∩ {x | 0 < L z * L x}) :=
      ((convex_ball 0 1).inter
        (convex_halfSpace_gt (L z • L).toLinearMap.isLinear 0)).isPreconnected
    have hz0 : L z ≠ 0 := left_ne_zero_of_mul h.ne'
    exact CornerChart.mul_pos_of_isPreconnected hG (hf.mono inter_subset_left)
      (fun x hx e => (show 0 < L z * L x from hx.2).ne' (by rw [(hf0 x hx.1).1 e, mul_zero]))
      ⟨hz, mul_self_pos.2 hz0⟩ ⟨hz', h⟩
  have hpair : ∀ z₀ ∈ ball (0 : ℂ) 1, L z₀ = 0 → L' z₀ ≠ 0 →
      ∃ z ∈ ball (0 : ℂ) 1, ∃ z' ∈ ball (0 : ℂ) 1, 0 < f z ∧ f z' < 0 ∧ L z * L z' < 0 ∧
        0 < L' z * L' z₀ ∧ 0 < L' z' * L' z₀ ∧ P z - P z' = A := by
    intro z₀ hz₀ h0 h0'
    obtain ⟨γ, hγt, hγf, hγP⟩ := hγ z₀ hz₀ h0 h0'
    have hU : ∀ᶠ z in 𝓝 z₀, z ∈ ball (0 : ℂ) 1 ∧ 0 < L' z * L' z₀ :=
      (isOpen_ball.eventually_mem hz₀).and ((L'.continuous.mul continuous_const).continuousAt
        |>.eventually (lt_mem_nhds (mul_self_pos.2 h0')))
    have h1 : ∀ᶠ δ in 𝓝 (0 : ℝ), (γ δ ∈ ball (0 : ℂ) 1 ∧ 0 < L' (γ δ) * L' z₀) ∧ f (γ δ) = δ :=
      (hγt.eventually hU).and hγf
    have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), (γ (-δ) ∈ ball (0 : ℂ) 1 ∧ 0 < L' (γ (-δ)) * L' z₀) ∧
        f (γ (-δ)) = -δ :=
      (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually h1
    obtain ⟨δ, ⟨⟨⟨a1, a2⟩, a3⟩, ⟨b1, b2⟩, b3⟩, hj, hδ⟩ :=
      ((h1.and h2).filter_mono nhdsWithin_le_nhds |>.and
        (hγP.and self_mem_nhdsWithin)).exists
    have hδ' : (0 : ℝ) < δ := hδ
    refine ⟨_, a1, _, b1, by rw [a3]; exact hδ', by rw [b3]; linarith, ?_, a2, b2, hj⟩
    have n1 : L (γ δ) ≠ 0 := fun e => by linarith [a3.symm.trans ((hf0 _ a1).2 e)]
    have n2 : L (γ (-δ)) ≠ 0 := fun e => by linarith [b3.symm.trans ((hf0 _ b1).2 e)]
    rcases lt_or_gt_of_ne (mul_ne_zero n1 n2) with h | h
    · exact h
    · have := hsame _ a1 _ b1 h
      rw [a3, b3] at this
      nlinarith
  obtain ⟨zp, hzp, zm, hzm, hfp, hfm, hopp, -⟩ := hpair u hu hu0 hu'
  obtain ⟨e, he, hep⟩ : ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ 0 < (e : ℝ) * L zp := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hopp.ne) with h | h
    · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
  have hsign : ∀ z ∈ ball (0 : ℂ) 1, L z ≠ 0 → 0 < (e : ℝ) * (L z * f z) := by
    intro z hz h0
    rcases lt_or_gt_of_ne (mul_ne_zero h0 (left_ne_zero_of_mul hopp.ne)) with h | h
    · have hm : 0 < L z * L zm := by nlinarith [mul_self_pos.2 (left_ne_zero_of_mul hopp.ne)]
      have hfz : f z < 0 := by nlinarith [hsame z hz zm hzm hm]
      rcases he with rfl | rfl <;> push_cast at hep ⊢ <;> nlinarith
    · have hfz : 0 < f z := by nlinarith [hsame z hz zp hzp h]
      rcases he with rfl | rfl <;> push_cast at hep ⊢ <;> nlinarith
  refine ⟨e, he, hsign, fun z hz z' hz' hL hL' hzz z₀ hz₀ h0 hside => ?_⟩
  obtain ⟨x, hx, x', hx', hfx, hfx', hxx, sx, sx', hj⟩ :=
    hpair z₀ hz₀ h0 (right_ne_zero_of_mul hside.ne')
  have ex : 0 < (e : ℝ) * L x := by
    have := hsign x hx (left_ne_zero_of_mul hxx.ne)
    nlinarith
  have side : ∀ y, 0 < L' y * L' z₀ → 0 < L' z * L' y := fun y hy => by
    nlinarith [mul_pos hside hy, sq_nonneg (L' z₀)]
  rcases he with rfl | rfl <;> push_cast at ex
  · have hx'' : L x' < 0 := by nlinarith
    rw [hP z hz x hx (by nlinarith) (side x sx),
      hP z' hz' x' hx' (by nlinarith) (hzz ▸ side x' sx'), one_mul, hj]
  · have hx'' : 0 < L x' := by nlinarith
    rw [hP z hz x' hx' (by nlinarith) (side x' sx'),
      hP z' hz' x hx (by nlinarith) (hzz ▸ side x sx)]
    linarith

variable [ChartedSpace ℂ S] [RiemannSurface S]
  {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} {G : LowerFlow (fun q => -w q) g}
  {L L' : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : F.Bands L) (B' : G.Bands L')
  {a b : Fin g → Circle → S}

/-- **The point measure from one quadrant.**  At a crossing every neighbourhood holds a point off
the curves, beside both circles in their bands, whose value less half of the jumps towards it is
the point measure. -/
theorem exists_quadrant (hemb : Topology.IsEmbedding ι) (hrange : range ι = F.level)
    (hlev : G.level = F.level) (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    (hca : ∀ i, range (fun s => ι (a i s)) = F.circle i)
    (hcb : ∀ j, range (fun s => ι (b j s)) = G.circle j)
    {P : S → ℤ}
    (hP : ∀ z ∈ offCurves (range ∘ a) (range ∘ b),
      ∀ z' ∈ connectedComponentIn (offCurves (range ∘ a) (range ∘ b)) z, P z' = P z)
    {i j : Fin g} {A A' : ℤ}
    (hA : ∀ θ, invFun ι (B.param i (0, θ)) ∉ ⋃ k, range (b k) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        P (invFun ι (B.param i (δ, θ))) - P (invFun ι (B.param i (-δ, θ))) = A)
    (hA' : ∀ θ, invFun ι (B'.param j (0, θ)) ∉ ⋃ k, range (a k) →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        P (invFun ι (B'.param j (δ, θ))) - P (invFun ι (B'.param j (-δ, θ))) = A')
    {p : S} (hpa : p ∈ range (a i)) (hpb : p ∈ range (b j)) {V : Set S} (hV : V ∈ 𝓝 p) :
    ∃ q ∈ V ∩ offCurves (range ∘ a) (range ∘ b), ∃ sA sB : ℤ, (sA = 1 ∨ sA = -1) ∧
      (sB = 1 ∨ sB = -1) ∧
      (∃ δ θ, |δ| ≤ B.ε i ∧ 0 < (sA : ℝ) * δ ∧ ι q = B.param i (δ, θ)) ∧
      (∃ δ θ, |δ| ≤ B'.ε j ∧ 0 < (sB : ℝ) * δ ∧ ι q = B'.param j (δ, θ)) ∧
      pointMeasureAt (range ∘ a) (range ∘ b) P p =
        (P q : ℚ) - (sA * A : ℤ) / 2 - (sB * A' : ℤ) / 2 := by
  obtain ⟨Wa, hh, hWa, hhc, hhb, hh0, hhline⟩ :=
    exists_height B hemb hrange (ha.continuous i) (hca i) hpa
  obtain ⟨Wb, kk, hWb, hkc, hkb, hk0, hkline⟩ :=
    exists_height B' hemb (hrange.trans hlev.symm) (hb.continuous j) (hcb j) hpb
  obtain ⟨s, rfl⟩ := hpa
  obtain ⟨t, ht⟩ := hpb
  obtain ⟨θ₀, rfl⟩ := Circle.exp_surjective s
  obtain ⟨φ₀, rfl⟩ := Circle.exp_surjective t
  obtain ⟨r, σ, Ψ, -, -, -, -, hΨ, hsub, hsa, hsb, hax⟩ := exists_straightening_crossing
    (n := 1) one_ne_zero ha hb hab ha.contMDiff hb.contMDiff ht.symm
    (inter_mem hV (inter_mem hWa hWb))
  set p := a i (Circle.exp θ₀)
  have hc : Manifold3.IsCrossingChart univ (curveUnion (range ∘ a)) (curveUnion (range ∘ b)) p
      (CornerChart.onUniv Ψ) :=
    CornerChart.isCrossingChart_onUniv hΨ.target_eq hΨ.mem_source hΨ.map_self hax
  have hmem : ∀ z ∈ ball (0 : ℂ) 1, Ψ.symm z ∈ Ψ.source := fun z hz =>
    Ψ.map_target (hΨ.target_eq ▸ hz)
  have haxz : ∀ z ∈ ball (0 : ℂ) 1, (Ψ.symm z ∈ ⋃ k, range (a k) ↔ z.im = 0) ∧
      (Ψ.symm z ∈ ⋃ k, range (b k) ↔ z.re = 0) := fun z hz => by
    have h := hax _ (hmem z hz)
    rwa [Ψ.right_inv (hΨ.target_eq ▸ hz)] at h
  have hia : ∀ z ∈ ball (0 : ℂ) 1, (Ψ.symm z ∈ range (a i) ↔ z.im = 0) := fun z hz =>
    ⟨fun h => (haxz z hz).1.1 (mem_iUnion.2 ⟨i, h⟩), fun h => ⟨_, by
      rw [← hsa z.re ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)),
        show ((z.re : ℂ)) = z from Complex.ext rfl (by simp [h])]⟩⟩
  have hjb : ∀ z ∈ ball (0 : ℂ) 1, (Ψ.symm z ∈ range (b j) ↔ z.re = 0) := fun z hz =>
    ⟨fun h => (haxz z hz).2.1 (mem_iUnion.2 ⟨j, h⟩), fun h => ⟨_, by
      rw [← hsb z.im ((Complex.abs_im_le_norm z).trans_lt (mem_ball_zero_iff.1 hz)),
        show ((z.im : ℂ) * Complex.I) = z from Complex.ext (by simp [h]) (by simp)]⟩⟩
  have hconst : ∀ z ∈ ball (0 : ℂ) 1, ∀ z' ∈ ball (0 : ℂ) 1,
      0 < z.im * z'.im → 0 < z.re * z'.re → P (Ψ.symm z) = P (Ψ.symm z') := by
    intro z hz z' hz' hi hr
    obtain ⟨k, hk⟩ := Manifold3.exists_mem_sector (mem_ball_zero_iff.1 hz)
      (left_ne_zero_of_mul hr.ne') (left_ne_zero_of_mul hi.ne')
    have hk' : z' ∈ sector k := by
      obtain ⟨-, h2, h3⟩ := (Manifold3.mem_sector_iff k z).1 hk
      rw [Manifold3.mem_sector_iff]
      exact ⟨mem_ball_zero_iff.1 hz',
        pos_of_mul_pos_left ((mul_pos h2 hr).trans_eq (by ring)) (mul_self_nonneg z.re),
        pos_of_mul_pos_left ((mul_pos h3 hi).trans_eq (by ring)) (mul_self_nonneg z.im)⟩
    exact (CornerChart.apply_eq_quadrantPoint hP hc hk).trans
      (CornerChart.apply_eq_quadrantPoint hP hc hk').symm
  -- the paths across the axes
  have hγ : ∀ {h : S → ℝ} {γ : ℝ → S} {z₀ : ℂ} {K : ℤ}, z₀ ∈ ball (0 : ℂ) 1 →
      Tendsto γ (𝓝 0) (𝓝 (Ψ.symm z₀)) → (∀ᶠ δ in 𝓝 (0 : ℝ), h (γ δ) = δ) →
      (∀ᶠ δ in 𝓝[>] (0 : ℝ), P (γ δ) - P (γ (-δ)) = K) →
      ∃ γ' : ℝ → ℂ, Tendsto γ' (𝓝 0) (𝓝 z₀) ∧
        (∀ᶠ δ in 𝓝 (0 : ℝ), h (Ψ.symm (γ' δ)) = δ) ∧
        ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (Ψ.symm (γ' δ)) - P (Ψ.symm (γ' (-δ))) = K := by
    intro h γ z₀ K hz₀ hlim hid hjump
    have hin : ∀ᶠ δ in 𝓝 (0 : ℝ), Ψ.symm (Ψ (γ δ)) = γ δ :=
      (hlim.eventually (Ψ.open_source.eventually_mem (hmem z₀ hz₀))).mono fun δ hδ =>
        Ψ.left_inv hδ
    refine ⟨fun δ => Ψ (γ δ), ?_, ?_, ?_⟩
    · have := (Ψ.continuousAt (hmem z₀ hz₀)).tendsto.comp hlim
      rwa [Ψ.right_inv (hΨ.target_eq ▸ hz₀)] at this
    · filter_upwards [hin, hid] with δ h1 h2
      rw [h1, h2]
    · filter_upwards [hjump, hin.filter_mono nhdsWithin_le_nhds,
        ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually hin).filter_mono
          nhdsWithin_le_nhds] with δ h1 h2 h3
      rw [h2, h3, h1]
  have hγa : ∀ z₀ ∈ ball (0 : ℂ) 1, z₀.im = 0 → z₀.re ≠ 0 → ∃ γ : ℝ → ℂ,
      Tendsto γ (𝓝 0) (𝓝 z₀) ∧ (∀ᶠ δ in 𝓝 (0 : ℝ), hh (Ψ.symm (γ δ)) = δ) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (Ψ.symm (γ δ)) - P (Ψ.symm (γ (-δ))) = A := by
    intro z₀ hz₀ h0 h0'
    obtain ⟨θ, hθ, hlim, hid⟩ := hhline _ ((hia z₀ hz₀).2 h0)
    refine hγ hz₀ hlim hid (hA θ ?_)
    rw [← hθ, leftInverse_invFun hemb.injective]
    exact mt (haxz z₀ hz₀).2.1 h0'
  have hγb : ∀ z₀ ∈ ball (0 : ℂ) 1, z₀.re = 0 → z₀.im ≠ 0 → ∃ γ : ℝ → ℂ,
      Tendsto γ (𝓝 0) (𝓝 z₀) ∧ (∀ᶠ δ in 𝓝 (0 : ℝ), kk (Ψ.symm (γ δ)) = δ) ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), P (Ψ.symm (γ δ)) - P (Ψ.symm (γ (-δ))) = A' := by
    intro z₀ hz₀ h0 h0'
    obtain ⟨θ, hθ, hlim, hid⟩ := hkline _ ((hjb z₀ hz₀).2 h0)
    refine hγ hz₀ hlim hid (hA' θ ?_)
    rw [← hθ, leftInverse_invFun hemb.injective]
    exact mt (haxz z₀ hz₀).1.1 h0'
  have hsymm : ContinuousOn Ψ.symm (ball (0 : ℂ) 1) := hΨ.target_eq ▸ Ψ.continuousOn_symm
  have hb' : ∀ x y : ℝ, |x| ≤ 1 / 2 → |y| ≤ 1 / 2 → (⟨x, y⟩ : ℂ) ∈ ball (0 : ℂ) 1 := by
    intro x y hx hy
    rw [abs_le] at hx hy
    rw [mem_ball_zero_iff, Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_mk]
    nlinarith
  obtain ⟨eA, heA, hsA, hjA⟩ := exists_axis_jump (f := fun z => hh (Ψ.symm z))
    (P := fun z => P (Ψ.symm z)) (A := A) Complex.imCLM Complex.reCLM
    (hhc.comp hsymm fun z hz => (hsub (hmem z hz)).2.1)
    (fun z hz => (hh0 _ (hsub (hmem z hz)).2.1).trans (hia z hz)) hconst hγa
    (hb' (1 / 2) 0 (by norm_num) (by norm_num)) rfl (by simp)
  obtain ⟨eB, heB, hsB, hjB⟩ := exists_axis_jump (f := fun z => kk (Ψ.symm z))
    (P := fun z => P (Ψ.symm z)) (A := A') Complex.reCLM Complex.imCLM
    (hkc.comp hsymm fun z hz => (hsub (hmem z hz)).2.2)
    (fun z hz => (hk0 _ (hsub (hmem z hz)).2.2).trans (hjb z hz))
    (fun z hz z' hz' h h' => hconst z hz z' hz' h' h) hγb
    (hb' 0 (1 / 2) (by norm_num) (by norm_num)) rfl (by simp)
  set m : ℝ → ℝ → ℂ := fun x y => ⟨x / 2, y / 2⟩
  have hm : ∀ x y : ℝ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → m x y ∈ ball (0 : ℂ) 1 := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact hb' _ _ (by norm_num)
      (by norm_num)
  have hq : m 1 1 ∈ ball (0 : ℂ) 1 := hm 1 1 (Or.inl rfl) (Or.inl rfl)
  have hqs := hsub (hmem _ hq)
  refine ⟨Ψ.symm (m 1 1), ⟨hqs.1, ?_⟩, eA, eB, heA, heB, ?_, ?_, ?_⟩
  · rintro (h | h)
    · exact absurd ((haxz _ hq).1.1 h) (by simp [m])
    · exact absurd ((haxz _ hq).2.1 h) (by simp [m])
  · obtain ⟨h1, θ, h2⟩ := hhb _ hqs.2.1
    have h3 := hsA _ hq (by simp [m])
    simp [m] at h3
    exact ⟨_, θ, h1, by nlinarith, h2⟩
  · obtain ⟨h1, θ, h2⟩ := hkb _ hqs.2.2
    have h3 := hsB _ hq (by simp [m])
    simp [m] at h3
    exact ⟨_, θ, h1, by nlinarith, h2⟩
  -- the four quarters
  have e1 := hjB _ hq _ (hm (-1) 1 (Or.inr rfl) (Or.inl rfl)) (by simp [m]) (by simp [m]; norm_num)
    (by simp [m]) ⟨0, 1 / 2⟩ (hb' 0 (1 / 2) (by norm_num) (by norm_num)) rfl (by simp [m])
  have e3 := hjA _ hq _ (hm 1 (-1) (Or.inl rfl) (Or.inr rfl)) (by simp [m]) (by simp [m]; norm_num)
    (by simp [m]) ⟨1 / 2, 0⟩ (hb' (1 / 2) 0 (by norm_num) (by norm_num)) rfl (by simp [m])
  have e2 := hjA _ (hm (-1) 1 (Or.inr rfl) (Or.inl rfl)) _
    (hm (-1) (-1) (Or.inr rfl) (Or.inr rfl)) (by simp [m]) (by simp [m]; norm_num)
    (by simp [m]) ⟨-1 / 2, 0⟩ (hb' (-1 / 2) 0 (by norm_num) (by norm_num)) rfl
    (by simp [m])
  have hcross : IsCrossing (range ∘ a) (range ∘ b) p := ⟨_, hc⟩
  obtain ⟨d₁, d₂, h₁, h₂, hflip⟩ := CornerChart.exists_quarterFlip (f := P) hP
    (Classical.choose_spec hcross : Manifold3.IsCrossingChart univ _ _ p (crossingChart hcross))
    hc
  have hflip' : ∀ k, P (quadrantPoint (crossingChart hcross) k) =
      P (quadrantPoint (CornerChart.onUniv Ψ) (CornerChart.quarterFlip d₁ d₂ k)) := hflip
  rw [pointMeasureAt, dif_pos hcross, Fintype.sum_equiv
    (IND.involutive_quarterFlip h₁ h₂).toPerm _
    (fun k => (P (quadrantPoint (CornerChart.onUniv Ψ) k) : ℚ)) fun k =>
      congrArg (fun n : ℤ => (n : ℚ)) (hflip' k)]
  have hmid : ∀ k : ZMod 4, quadrantPoint (CornerChart.onUniv Ψ) k =
      Ψ.symm ((1 + Complex.I) / 2 * Complex.I ^ k.val) := fun k => rfl
  have hsum : ∀ v : ZMod 4 → ℚ, ∑ k, v k = v 0 + v 1 + v 2 + v 3 := fun v => Fin.sum_univ_four v
  rw [hsum, hmid 0, hmid 1, hmid 2, hmid 3]
  rw [show (1 + Complex.I) / 2 * Complex.I ^ ZMod.val (0 : ZMod 4) = m 1 1 by
      simp [m, Complex.ext_iff],
    show (1 + Complex.I) / 2 * Complex.I ^ ZMod.val (1 : ZMod 4) = m (-1) 1 by
      rw [show (1 : ZMod 4).val = 1 from rfl]; norm_num [m, Complex.ext_iff],
    show (1 + Complex.I) / 2 * Complex.I ^ ZMod.val (2 : ZMod 4) = m (-1) (-1) by
      rw [show (2 : ZMod 4).val = 2 from rfl]; norm_num [m, Complex.ext_iff],
    show (1 + Complex.I) / 2 * Complex.I ^ ZMod.val (3 : ZMod 4) = m 1 (-1) by
      rw [show (3 : ZMod 4).val = 3 from rfl]; norm_num [m, Complex.ext_iff, pow_succ]]
  have q1 := congrArg (fun n : ℤ => (n : ℚ)) e1
  have q2 := congrArg (fun n : ℤ => (n : ℚ)) e2
  have q3 := congrArg (fun n : ℤ => (n : ℚ)) e3
  push_cast at q1 q2 q3 ⊢
  linarith

end FloerAnalysis.SpinPairing
