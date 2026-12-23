/-
A stabilisation that puts a basepoint and two further points in position to be split off.
-/
import Canon.Lemmas.FloerAnalysis.BP.CircleCollar
import Canon.Lemmas.FloerAnalysis.BP.FingerEnd
import Canon.Lemmas.FloerAnalysis.BP.GenericShear
import Canon.Lemmas.FloerAnalysis.BP.PieceTools
import Canon.Lemmas.FloerAnalysis.HS.PantsDisc
import Canon.Lemmas.FloerAnalysis.MOV.Transport
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation
import Canon.Lemmas.Topology.SurfaceHomogeneous

/-!
# The frame of a stabilisation

A diagram is stabilised in the region of a basepoint.  The new upper circle then has this region
on both sides, so a small segment across it can be pushed until it starts at the partner of the
basepoint in the lower piece and passes the basepoint, and a small shear makes it transverse to
the upper circles.

## Main results

* `FloerAnalysis.BP.exists_stabilisation_frame`: the stabilisation and the chart.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

/-- The half of the disc of radius two to the right of `-1 / 2`. -/
def halfDisc : Set ℂ :=
  ball 0 2 ∩ {z | -(1 / 2) < z.re}

/-- The segment from `-1 / 2` to `1`. -/
def slit : Set ℂ :=
  (fun x : ℝ => (x : ℂ)) '' Icc (-(1 / 2)) 1

/-- The slit half disc is connected. -/
theorem isPreconnected_halfDisc_sdiff_slit : IsPreconnected (halfDisc \ slit) := by
  have hset : halfDisc \ slit =
      halfDisc ∩ {z | 0 < z.im} ∪ halfDisc ∩ {z | 1 < z.re} ∪ halfDisc ∩ {z | z.im < 0} := by
    ext z
    simp only [slit, Set.mem_sdiff, mem_union, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨h, hs⟩ => ?_, ?_⟩
    · rcases lt_trichotomy z.im 0 with hi | hi | hi
      · exact Or.inr ⟨h, hi⟩
      · refine Or.inl (Or.inr ⟨h, not_le.1 fun hle => hs ⟨z.re, ⟨le_of_lt h.2, hle⟩, ?_⟩⟩)
        exact Complex.ext (by simp) (by simp [hi])
      · exact Or.inl (Or.inl ⟨h, hi⟩)
    · rintro ((⟨h, h'⟩ | ⟨h, h'⟩) | ⟨h, h'⟩) <;> refine ⟨h, ?_⟩ <;> rintro ⟨x, hx, rfl⟩
      · simp at h'
      · simp only [Complex.ofReal_re] at h'
        linarith [hx.2]
      · simp at h'
  have hH : Convex ℝ halfDisc := (convex_ball 0 2).inter (convex_halfSpace_re_gt _)
  rw [hset]
  have hmem : ∀ t : ℝ, |t| ≤ 1 / 2 → (⟨3 / 2, t⟩ : ℂ) ∈ halfDisc := fun t ht => by
    refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
    · rw [Complex.norm_def, Real.sqrt_lt' two_pos, Complex.normSq_mk]
      nlinarith [abs_le.1 ht]
    · norm_num
  refine IsPreconnected.union (⟨3 / 2, -(1 / 2)⟩ : ℂ)
    (Or.inr ⟨hmem _ (by norm_num), by norm_num⟩) ⟨hmem _ (by norm_num), by norm_num⟩ ?_
    (hH.inter (convex_halfSpace_im_lt _)).isPreconnected
  exact IsPreconnected.union (⟨3 / 2, 1 / 2⟩ : ℂ) ⟨hmem _ (by norm_num), by norm_num⟩
    ⟨hmem _ (by norm_num), by norm_num⟩ (hH.inter (convex_halfSpace_im_gt _)).isPreconnected
    (hH.inter (convex_halfSpace_re_gt _)).isPreconnected

section Axis

/-- An injective linear map of the plane has non-zero determinant. -/
theorem det_ne_zero_of_injective {L : ℂ →L[ℝ] ℂ} (hL : Injective L) : L.det ≠ 0 := fun h0 => by
  have h := LinearMap.bot_lt_ker_of_det_eq_zero (f := L.toLinearMap) h0
  rw [LinearMap.ker_eq_bot.2 (show Injective L.toLinearMap from hL)] at h
  exact lt_irrefl _ h

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- About a point of an embedded circle there are small discs in which the circle is the
imaginary axis. -/
theorem exists_axis_disc {c : Circle → S} (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (s : Circle) {W : Set S} (hW : W ∈ 𝓝 (c s)) :
    ∃ (ψ : ℂ → S) (δ : ℝ), 0 < δ ∧ IsDisc ψ (ball 0 δ) ∧ ψ 0 = c s ∧ ψ '' ball 0 δ ⊆ W ∧
      ∀ z ∈ ball (0 : ℂ) δ, ψ z ∈ range c ↔ z.re = 0 := by
  have := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set b : ℝ → S := fun θ => c (s * Circle.exp θ) with hb
  have hbs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ b :=
    hc.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)
  have hb0 : b 0 = c s := by simp [hb]
  have hvel : curveVelocity b 0 ≠ 0 := by
    rw [curveVelocity, ← MOV.velocity_eq_mfderiv (hbs.mdifferentiable (by simp) 0)]
    exact (TorusChart.circle_facts hc).2.2 s
  obtain ⟨e, he0, heb⟩ := exists_axisDiffeomorph hbs hvel
  have he00 : e 0 = c s := by
    rw [← hb0, ← heb.self_of_nhds]
    simp
  have hd : ∀ z ∈ e.source, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z) := fun z hz =>
    ((IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv
      (f := e) ⟨e, hz, fun _ _ => rfl⟩ (by simp))).injective
  have hline : ContinuousAt (fun θ : ℝ => θ • Complex.I) 0 := by fun_prop
  obtain ⟨τ, hτ, hτb⟩ := Metric.mem_nhds_iff.1
    (heb.and (hline.preimage_mem_nhds (by simpa using e.open_source.mem_nhds he0)))
  -- the circle near the point is the image of small parameters
  have hfar : IsClosed (c '' ((fun θ : ℝ => s * Circle.exp θ) '' ball 0 τ)ᶜ) := by
    refine (IsCompact.image (IsClosed.isCompact ?_) hc.contMDiff.continuous).isClosed
    refine IsOpen.isClosed_compl ?_
    exact ((Homeomorph.mulLeft s).isOpenMap.comp isLocalHomeomorph_circleExp.isOpenMap)
      _ isOpen_ball
  have hnot : e 0 ∉ c '' ((fun θ : ℝ => s * Circle.exp θ) '' ball 0 τ)ᶜ := by
    rw [he00]
    rintro ⟨u, hu, he⟩
    exact hu ⟨0, mem_ball_self hτ, by simp [hc.isEmbedding.injective he]⟩
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem (inter_mem (e.open_source.mem_nhds he0)
    ((e.contMDiffOn_toFun.continuousOn.continuousAt (e.open_source.mem_nhds he0)).preimage_mem_nhds
      (inter_mem (he00 ▸ hW) (hfar.isOpen_compl.mem_nhds hnot))))
    (inter_mem (HS.eventually_det_sign e.open_source e.contMDiffOn_toFun hd he0)
      (ball_mem_nhds (0 : ℂ) hτ)))
  have hsrc : ball (0 : ℂ) δ ⊆ e.source := fun z hz => (hsub hz).1.1
  have haxis : ∀ z ∈ ball (0 : ℂ) δ, e z ∈ range c ↔ z.re = 0 := fun z hz => by
    refine ⟨?_, fun h0 => ?_⟩
    · rintro ⟨u, hu⟩
      obtain ⟨θ, hθ, rfl⟩ : u ∈ (fun θ : ℝ => s * Circle.exp θ) '' ball 0 τ := by
        by_contra h'
        exact (hsub hz).1.2.2 ⟨u, h', hu⟩
      obtain ⟨hθb, hθs⟩ : e (θ • Complex.I) = b θ ∧ θ • Complex.I ∈ e.source := hτb hθ
      have := e.toPartialEquiv.injOn hθs (hsrc hz) (hθb.trans hu)
      rw [← this]
      simp
    · have hz' : z = z.im • Complex.I := Complex.ext (by simp [h0]) (by simp)
      have him : z.im ∈ ball (0 : ℝ) τ := mem_ball_zero_iff.2
        (lt_of_le_of_lt (Complex.abs_im_le_norm z) (mem_ball_zero_iff.1 (hsub hz).2.2))
      rw [hz']
      exact ⟨_, (hτb him).1.symm⟩
  rcases (det_ne_zero_of_injective (hd 0 he0)).lt_or_gt with hneg | hpos
  · set m : ℂ → ℂ := fun z => -(Complex.conjCLE z) with hm
    have hmball : ∀ z ∈ ball (0 : ℂ) δ, m z ∈ ball (0 : ℂ) δ := fun z hz => by
      simpa [hm, Complex.norm_conj] using hz
    refine ⟨e ∘ m, δ, hδ, ⟨isOpen_ball, (e.contMDiffOn_toFun.mono hsrc).comp
        (Complex.conjCLE.contDiff.neg).contMDiff.contMDiffOn hmball,
        fun z hz z' hz' h => Complex.conjCLE.injective (neg_injective
          (e.toPartialEquiv.injOn (hsrc (hmball z hz)) (hsrc (hmball z' hz')) h)),
        fun z hz => ?_⟩, by simp [hm, he00], ?_, fun z hz => ?_⟩
    · have hnz : (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e (m z) : ℂ →L[ℝ] ℂ).det < 0 :=
        (det_ne_zero_of_injective (hd _ (hsrc (hmball z hz)))).lt_or_gt.resolve_right fun h =>
          (not_lt.2 hneg.le) ((hsub (hmball z hz)).2.1.1 h)
      rw [mfderiv_comp z ((e.contMDiffOn_toFun.contMDiffAt
        (e.open_source.mem_nhds (hsrc (hmball z hz)))).mdifferentiableAt (by simp))
        Complex.conjCLE.differentiableAt.neg.mdifferentiableAt, mfderiv_eq_fderiv,
        show fderiv ℝ m z = -(Complex.conjCLE : ℂ →L[ℝ] ℂ) from
          Complex.conjCLE.hasFDerivAt.neg.fderiv]
      refine lt_of_lt_of_eq (mul_pos_of_neg_of_neg hnz ?_) (det_comp _ _).symm
      rw [det_eq_im_conj_mul]
      simp
    · rintro _ ⟨z, hz, rfl⟩
      exact (hsub (hmball z hz)).1.2.1
    · rw [comp_apply, haxis _ (hmball z hz)]
      simp [hm]
  · exact ⟨e, δ, hδ, ⟨isOpen_ball, e.contMDiffOn_toFun.mono hsrc,
      e.toPartialEquiv.injOn.mono hsrc, fun z hz => (hsub hz).2.1.2 hpos⟩, he00,
      by rintro _ ⟨z, hz, rfl⟩; exact (hsub hz).1.2.1, haxis⟩

end Axis

section Components

variable {X Y : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  {n n' : ℕ} {γ : Fin n → Circle → X} {δ : Fin n' → Circle → Y}
  {f : OpenPartialHomeomorph X Y} {p : X}

/-- The image of a piece without the point lies in one piece of the larger family. -/
theorem image_component_subset (hγ : IsClosed (⋃ i, range (γ i))) (hsrc : f.source = {p}ᶜ)
    (hoff : ∀ x ∈ f.source, f x ∈ ⋃ i, range (δ i) → x ∈ ⋃ i, range (γ i)) {x : X}
    (hx : x ∉ ⋃ i, range (γ i)) (hxp : x ≠ p) :
    f '' (connectedComponentIn (⋃ i, range (γ i))ᶜ x \ {p}) ⊆
      connectedComponentIn (⋃ i, range (δ i))ᶜ (f x) := by
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hs : connectedComponentIn (⋃ i, range (γ i))ᶜ x \ {p} ⊆ f.source := fun y hy => by
    rw [hsrc]
    exact hy.2
  refine ((SurfaceHomogeneous.isPreconnected_diff_singleton hγ.isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn p).image f (f.continuousOn.mono hs))
    |>.subset_connectedComponentIn ⟨x, ⟨mem_connectedComponentIn hx, hxp⟩, rfl⟩ ?_
  rintro _ ⟨y, hy, rfl⟩ hmem
  exact connectedComponentIn_subset _ _ hy.1 (hoff y (hs hy) hmem)

/-- One point in every piece stays one point in every piece. -/
theorem hasPointEach_image (hγ : IsClosed (⋃ i, range (γ i))) (hsrc : f.source = {p}ᶜ)
    (hoff : ∀ x ∈ f.source, f x ∈ ⋃ i, range (δ i) → x ∈ ⋃ i, range (γ i)) {k k' : ℕ}
    {w : Fin k → X} {w' : Fin k' → Y} (hw : ∀ m, w m ∉ ⋃ i, range (γ i)) (hwp : ∀ m, w m ≠ p)
    (hww : f '' range w = range w')
    (hγw : ∀ q ∉ ⋃ i, range (γ i), ∃! m, w m ∈ connectedComponentIn (⋃ i, range (γ i))ᶜ q)
    (hδw : ∀ q ∉ ⋃ i, range (δ i), ∃! m, w' m ∈ connectedComponentIn (⋃ i, range (δ i))ᶜ q)
    {Z : Set X} (hZp : p ∉ Z) (hZγ : Disjoint Z (⋃ i, range (γ i))) (hZ : HasPointEach γ Z) :
    HasPointEach δ (f '' Z) := by
  intro q hq
  obtain ⟨m', hm', huniq⟩ := hδw q hq
  obtain ⟨-, ⟨m, rfl⟩, hfm⟩ := hww.ge (mem_range_self m')
  obtain ⟨z, ⟨hz, hzc⟩, hzu⟩ := hZ (w m) (hw m)
  refine ⟨f z, ⟨mem_image_of_mem f hz, ?_⟩, ?_⟩
  · rw [← hfm] at hm'
    rw [connectedComponentIn_eq hm']
    exact image_component_subset hγ hsrc hoff (hw m) (hwp m)
      ⟨z, ⟨hzc, fun h => hZp (mem_singleton_iff.1 h ▸ hz)⟩, rfl⟩
  · rintro _ ⟨⟨z', hz', rfl⟩, hz'c⟩
    obtain ⟨j, hj, -⟩ := hγw z' (disjoint_left.1 hZγ hz')
    obtain ⟨j', hj'⟩ := hww.le (mem_image_of_mem f (mem_range_self j))
    have h1 : f z' ∈ connectedComponentIn (⋃ i, range (δ i))ᶜ (f (w j)) := by
      refine image_component_subset hγ hsrc hoff (hw j) (hwp j) ⟨z', ⟨?_, ?_⟩, rfl⟩
      · rw [← connectedComponentIn_eq hj]
        exact mem_connectedComponentIn (disjoint_left.1 hZγ hz')
      · exact fun h => hZp (mem_singleton_iff.1 h ▸ hz')
    have h2 : w' j' ∈ connectedComponentIn (⋃ i, range (δ i))ᶜ q := by
      rw [hj', connectedComponentIn_eq hz'c, ← connectedComponentIn_eq h1]
      exact mem_connectedComponentIn fun h => hw j (hoff _ (hsrc ▸ hwp j) h)
    have h3 : f (w j) = f (w m) := by rw [← hj', huniq j' h2, hfm]
    have hjm : w j = w m := f.injOn (hsrc ▸ hwp j) (hsrc ▸ hwp m) h3
    refine congrArg f (hzu z' ⟨hz', ?_⟩)
    rw [← hjm, ← connectedComponentIn_eq hj]
    exact mem_connectedComponentIn (disjoint_left.1 hZγ hz')

end Components

variable {D : PointedDiagram} {Z : Set D.Surface}

/-- **The stabilisation and its frame.**  If `u` and `v` are the partners of the basepoint in its
lower and in its upper piece, some stabilisation of the diagram has a chart along a segment that
shows the new positions of `u` and of the basepoint and the crossing of the new upper circle. -/
theorem exists_stabilisation_frame (hZ : IsFurtherPoints D Z) (hl : HasPointEach D.lower Z)
    (hu : HasPointEach D.upper Z) (m : Fin D.k) {u v : D.Surface} (hu' : u ∈ Z) (hv' : v ∈ Z)
    (huv : u ≠ v) (hum : u ∈ connectedComponentIn (⋃ l, range (D.lower l))ᶜ (D.w m))
    (hvm : v ∈ connectedComponentIn (⋃ l, range (D.upper l))ᶜ (D.w m)) :
    ∃ (D₁ : PointedDiagram) (Z₁ : Set D₁.Surface) (i : Fin D₁.d) (m₁ : Fin D₁.k)
      (u₁ v₁ : D₁.Surface) (Φ : ℂ → D₁.Surface) (O : Set ℂ),
      PointedDiagram.IsStabilisation D Z D₁ Z₁ ∧ D₁.k = D.k ∧ IsFurtherPoints D₁ Z₁ ∧
      HasPointEach D₁.lower Z₁ ∧ HasPointEach D₁.upper Z₁ ∧ u₁ ∈ Z₁ ∧ v₁ ∈ Z₁ ∧ u₁ ≠ v₁ ∧
      v₁ ∈ connectedComponentIn (⋃ l, range (D₁.upper l))ᶜ (D₁.w m₁) ∧
      IsPairFrame D₁ Z₁ i u₁ (D₁.w m₁) Φ O := by
  classical
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  set L := ⋃ l, range (D.lower l) with hLdef
  set U := ⋃ l, range (D.upper l) with hUdef
  have hL : IsClosed L := isClosed_iUnion_of_finite fun l =>
    (isCompact_range (D.lower_isSmoothEmbedding l).contMDiff.continuous).isClosed
  have hU : IsClosed U := isClosed_iUnion_of_finite fun l =>
    (isCompact_range (D.upper_isSmoothEmbedding l).contMDiff.continuous).isClosed
  -- stabilise in the region of the basepoint
  have hwm : D.w m ∈ (L ∪ U)ᶜ := D.w_notMem m
  set R₀ := connectedComponentIn (L ∪ U)ᶜ (D.w m) with hR₀def
  have hR₀o : IsOpen R₀ := (hL.union hU).isOpen_compl.connectedComponentIn
  have hmarked : (range D.w ∪ Z).Finite := (finite_range D.w).union hZ.finite
  have hopen : IsOpen (R₀ \ (range D.w ∪ Z)) := hR₀o.sdiff hmarked.isClosed
  obtain ⟨p₀, hp₀⟩ : (R₀ \ (range D.w ∪ Z)).Nonempty := by
    obtain ⟨φ, O, hφ, hO, -, hsub⟩ := exists_disc_within (D.w m)
      (hR₀o.mem_nhds (mem_connectedComponentIn hwm))
    refine (((infinite_of_mem_nhds (0 : ℂ) (closedBall_mem_nhds 0 two_pos)).image
      (hφ.injOn.mono hO)).mono hsub).sdiff hmarked |>.nonempty
  obtain ⟨co, hcp, hct, hcs⟩ := Stab.exists_coordinates hopen hp₀
  have hR₀sub : R₀ ⊆ (L ∪ U)ᶜ := connectedComponentIn_subset _ _
  have hdis : Disjoint (co.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w) :=
    disjoint_left.2 fun x hx h => h.elim (fun h => hR₀sub (hcs hx).1 h)
      fun h => (hcs hx).2 (Or.inl h)
  have hdz : Disjoint (co.coord 0).source Z :=
    disjoint_left.2 fun x hx h => (hcs hx).2 (Or.inr h)
  have hst := Stab.isStabilisation_modelDiagram D co hct hdis hdz
  obtain ⟨D₁, hk, Z₁, hst⟩ : ∃ D₁ : PointedDiagram, D₁.k = D.k ∧ ∃ Z₁ : Set D₁.Surface,
      PointedDiagram.IsStabilisationAt D Z D₁ Z₁ (co.point 0) :=
    ⟨Stab.modelDiagram D co hct hdis, rfl, _, hst⟩
  have hstab : PointedDiagram.IsStabilisation D Z D₁ Z₁ :=
    (PointedDiagram.isStabilisation_iff _ _ _ _).2 ⟨_, hst⟩
  have : LocallyConnectedSpace D₁.Surface := ChartedSpace.locallyConnectedSpace ℂ D₁.Surface
  have : IsManifold 𝓘(ℝ, ℂ) ∞ D₁.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
  generalize hp : co.point 0 = p at hst
  have hpR : p ∈ R₀ := hp ▸ hcp.symm ▸ hp₀.1
  obtain ⟨a, b, c, f, hpoff, hc, hsrc, htgt, -, -, -, hlow, hupp, hfw, hfz⟩ := hst
  have hpw : p ∉ range D.w := fun h => hpoff (Or.inl (Or.inr h))
  have hpZ : p ∉ Z := fun h => hpoff (Or.inr h)
  have hne : ∀ x, x ≠ p → x ∈ f.source := fun x h => by
    rw [hsrc]
    exact h
  have htarget : ∀ x, x ≠ p → f x ∉ range (D₁.lower a) ∧ f x ∉ range (D₁.upper b) := fun x h => by
    have := f.map_source (hne x h)
    rw [htgt] at this
    exact ⟨fun h => this (Or.inl h), fun h => this (Or.inr h)⟩
  set L₁ := ⋃ l, range (D₁.lower l) with hL₁def
  set U₁ := ⋃ l, range (D₁.upper l) with hU₁def
  have hL₁ : L₁ = range (D₁.lower a) ∪ f '' L := by
    calc L₁ = ⋃₀ range (range ∘ D₁.lower) := (sUnion_range _).symm
      _ = _ := by rw [hlow, sUnion_insert, sUnion_range, hLdef, image_iUnion]; simp [range_comp]
  have hU₁ : U₁ = range (D₁.upper b) ∪ f '' U := by
    calc U₁ = ⋃₀ range (range ∘ D₁.upper) := (sUnion_range _).symm
      _ = _ := by rw [hupp, sUnion_insert, sUnion_range, hUdef, image_iUnion]; simp [range_comp]
  have hinj : ∀ {x y}, x ≠ p → y ≠ p → f x = f y → x = y := fun hx hy h =>
    f.injOn (hne _ hx) (hne _ hy) h
  have hLp : ∀ x ∈ L, x ≠ p := fun x hx h => hpoff (Or.inl (Or.inl (Or.inl (h ▸ hx))))
  have hUp : ∀ x ∈ U, x ≠ p := fun x hx h => hpoff (Or.inl (Or.inl (Or.inr (h ▸ hx))))
  have hoffL : ∀ x ∈ f.source, f x ∈ L₁ → x ∈ L := fun x hx h => by
    rw [hsrc] at hx
    rcases hL₁ ▸ h with h | ⟨y, hy, he⟩
    · exact absurd h (htarget x hx).1
    · exact hinj (hLp y hy) hx he ▸ hy
  have hoffU : ∀ x ∈ f.source, f x ∈ U₁ → x ∈ U := fun x hx h => by
    rw [hsrc] at hx
    rcases hU₁ ▸ h with h | ⟨y, hy, he⟩
    · exact absurd h (htarget x hx).2
    · exact hinj (hUp y hy) hx he ▸ hy
  have hwp : ∀ j, D.w j ≠ p := fun j h => hpw ⟨j, h⟩
  have hZp : ∀ x ∈ Z, x ≠ p := fun x hx h => hpZ (h ▸ hx)
  have hZoff : ∀ x ∈ Z, x ∉ L ∧ x ∉ U ∧ x ∉ range D.w := fun x hx =>
    ⟨fun h => disjoint_left.1 hZ.disjoint hx (Or.inl (Or.inl h)),
      fun h => disjoint_left.1 hZ.disjoint hx (Or.inl (Or.inr h)),
      fun h => disjoint_left.1 hZ.disjoint hx (Or.inr h)⟩
  have hl₁ : HasPointEach D₁.lower Z₁ := hfz ▸ hasPointEach_image hL hsrc hoffL
    (fun j h => D.w_notMem j (Or.inl h)) hwp hfw D.lower_component D₁.lower_component hpZ
    (disjoint_left.2 fun x hx => (hZoff x hx).1) hl
  have hu₁ : HasPointEach D₁.upper Z₁ := hfz ▸ hasPointEach_image hU hsrc hoffU
    (fun j h => D.w_notMem j (Or.inr h)) hwp hfw D.upper_component D₁.upper_component hpZ
    (disjoint_left.2 fun x hx => (hZoff x hx).2.1) hu
  have hZ₁ : IsFurtherPoints D₁ Z₁ := by
    rw [← hfz]
    refine ⟨hZ.finite.image f, disjoint_left.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩ ((h | h) | h)
    · exact (hZoff x hx).1 (hoffL x (hne _ (hZp x hx)) h)
    · exact (hZoff x hx).2.1 (hoffU x (hne _ (hZp x hx)) h)
    · obtain ⟨y, ⟨j, rfl⟩, hy⟩ := hfw.ge h
      exact (hZoff x hx).2.2 ⟨j, hinj (hwp j) (hZp x hx) hy⟩
  obtain ⟨m₁, hm₁⟩ := hfw.le (mem_image_of_mem f (mem_range_self m))
  -- the marked points of the lower piece and of the region
  set A₀ := connectedComponentIn Lᶜ (D.w m) with hA₀def
  have hRA : R₀ ⊆ A₀ := isPreconnected_connectedComponentIn.subset_connectedComponentIn
    (mem_connectedComponentIn hwm) fun x hx h => hR₀sub hx (Or.inl h)
  set A := f '' (A₀ \ {p}) with hAdef
  set R := f '' (R₀ \ {p}) with hRdef
  have hAs : A₀ \ {p} ⊆ f.source := fun x hx => hne x hx.2
  have hRs : R₀ \ {p} ⊆ f.source := fun x hx => hne x hx.2
  have hAo : IsOpen A := f.isOpen_image_of_subset_source
    (hL.isOpen_compl.connectedComponentIn.sdiff isClosed_singleton) hAs
  have hRo : IsOpen R :=
    f.isOpen_image_of_subset_source (hR₀o.sdiff isClosed_singleton) hRs
  have hAc : IsPreconnected A := (SurfaceHomogeneous.isPreconnected_diff_singleton
    hL.isOpen_compl.connectedComponentIn isPreconnected_connectedComponentIn p).image f
      (f.continuousOn.mono hAs)
  have hRc : IsPreconnected R := (SurfaceHomogeneous.isPreconnected_diff_singleton
    hR₀o isPreconnected_connectedComponentIn p).image f (f.continuousOn.mono hRs)
  have hRAsub : R ⊆ A := image_mono (sdiff_subset_sdiff_left hRA)
  have hAL : ∀ q ∈ A, q ∉ L₁ ∧ q ∉ range (D₁.upper b) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨fun h => connectedComponentIn_subset _ _ hx.1 (hoffL x (hne x hx.2) h),
      (htarget x hx.2).2⟩
  have hRU : ∀ q ∈ R, q ∉ U₁ := by
    rintro _ ⟨x, hx, rfl⟩ h
    exact hR₀sub hx.1 (Or.inr (hoffU x (hne x hx.2) h))
  set M₁ := range D₁.w ∪ Z₁ with hM₁def
  have hM₁ : M₁.Finite := (finite_range D₁.w).union hZ₁.finite
  have hwR : D₁.w m₁ ∈ R :=
    ⟨_, ⟨mem_connectedComponentIn hwm, hwp m⟩, hm₁.symm⟩
  have huA : f u ∈ A := ⟨u, ⟨hum, hZp u hu'⟩, rfl⟩
  have huM : f u ∈ M₁ := Or.inr (hfz.le (mem_image_of_mem f hu'))
  have hne_uw : f u ≠ D₁.w m₁ := fun h =>
    (hZoff u hu').2.2 ⟨m, (hinj (hZp u hu') (hwp m) (h.trans hm₁)).symm⟩
  -- a point of the new upper circle with the region on both sides
  obtain ⟨s₀, hs₀⟩ : ∃ s, D₁.upper b s ∉ range (D₁.lower a) := by
    by_contra! hall
    have hsub : ∀ s, D₁.upper b s = c := fun s =>
      mem_singleton_iff.1 (hc.le ⟨hall s, mem_range_self s⟩)
    have h01 : Circle.exp 0 = Circle.exp 1 :=
      (D₁.upper_isSmoothEmbedding b).isEmbedding.injective ((hsub _).trans (hsub _).symm)
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h01
    have hπ := Real.pi_gt_three
    rcases le_or_gt 0 k with h | h
    · have : (0 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith
  set x₀ := D₁.upper b s₀ with hx₀
  have hR₀c : IsCompact R₀ᶜ := hR₀o.isClosed_compl.isCompact
  have hRcs : R₀ᶜ ⊆ f.source := fun x hx => hne x fun h => hx (h ▸ hpR)
  set W := (f '' R₀ᶜ ∪ range (D₁.lower a) ∪ M₁)ᶜ with hWdef
  have hW : IsOpen W := (((hR₀c.image_of_continuousOn (f.continuousOn.mono hRcs)).isClosed.union
    (isCompact_range (D₁.lower_isSmoothEmbedding a).contMDiff.continuous).isClosed).union
      hM₁.isClosed).isOpen_compl
  have hx₀b : x₀ ∈ range (D₁.upper b) := mem_range_self s₀
  have hx₀W : x₀ ∈ W := by
    rintro ((⟨x, hx, he⟩ | h) | (⟨j, hj⟩ | h))
    · exact (htarget x fun h => hx (h ▸ hpR)).2 (he ▸ hx₀b)
    · exact hs₀ h
    · exact D₁.w_notMem j (Or.inr (mem_iUnion.2 ⟨b, hj ▸ hx₀b⟩))
    · exact disjoint_left.1 hZ₁.disjoint h (Or.inl (Or.inr (mem_iUnion.2 ⟨b, hx₀b⟩)))
  have hWR : ∀ q ∈ W, q ∉ range (D₁.upper b) → q ∈ R := fun q hq hqb => by
    have hqt : q ∈ f.target := by
      rw [htgt]
      exact fun h => h.elim (fun h => hq (Or.inl (Or.inr h))) hqb
    refine ⟨f.symm q, ⟨by_contra fun h => hq (Or.inl (Or.inl ⟨_, h, f.right_inv hqt⟩)), ?_⟩,
      f.right_inv hqt⟩
    have := f.map_target hqt
    rw [hsrc] at this
    exact this
  have hWL : ∀ q ∈ W, q ∉ L₁ := fun q hq h => by
    rcases hL₁ ▸ h with h | ⟨x, hx, rfl⟩
    · exact hq (Or.inl (Or.inr h))
    · exact hq (Or.inl (Or.inl ⟨x, fun h => hR₀sub h (Or.inl hx), rfl⟩))
  obtain ⟨ψ, δ, hδ, hψ, hψ0, hψW, hψb⟩ :=
    exists_axis_disc (D₁.upper_isSmoothEmbedding b) s₀ (hW.mem_nhds hx₀W)
  -- the segment, with the crossing at `-1 / 2`
  set σ : ℝ := δ / 4 with hσdef
  have hσ : 0 < σ := by positivity
  set ξ : ℂ → ℂ := fun z => (σ : ℂ) * (z + 1 / 2) with hξdef
  have hξ : MapsTo ξ (ball 0 2) (ball 0 δ) := fun z hz => by
    have h1 : ‖z + 1 / 2‖ < 3 := (norm_add_le _ _).trans_lt (by
      have := mem_ball_zero_iff.1 hz
      norm_num
      linarith)
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hσ.le]
    calc σ * ‖z + 1 / 2‖ ≤ σ * 3 := by gcongr
      _ < δ := by rw [hσdef]; linarith
  have hξs : ContDiff ℝ ∞ ξ := contDiff_const.mul (contDiff_id.add contDiff_const)
  have hξd : ∀ z, HasFDerivAt ξ (σ • ContinuousLinearMap.id ℝ ℂ) z := fun z => by
    refine (((hasFDerivAt_id z).add_const (1 / 2 : ℂ)).const_smul σ).congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [ξ, Complex.real_smul, mul_add])
  set Φ₀ := ψ ∘ ξ with hΦ₀def
  have hΦ₀ : IsDisc Φ₀ (ball 0 2) := by
    refine ⟨isOpen_ball, hψ.contMDiffOn.comp hξs.contMDiff.contMDiffOn hξ,
      fun z hz z' hz' e => ?_, fun z hz => ?_⟩
    · exact add_right_cancel (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hσ.ne')
        (hψ.injOn (hξ hz) (hξ hz') e))
    · refine det_mfderiv_comp_pos (hξs.contMDiff.mdifferentiableAt (by simp))
        (hψ.mdifferentiableAt (hξ hz)) ?_ (hψ.det_pos _ (hξ hz))
      refine lt_of_lt_of_eq ?_ (congrArg ContinuousLinearMap.det
        (mfderiv_eq_fderiv.trans (hξd z).fderiv : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ξ z = _)).symm
      show 0 < (σ • ContinuousLinearMap.id ℝ ℂ).det
      rw [det_eq_im_conj_mul]
      simp [hσ]
  have hΦ₀W : ∀ z ∈ ball (0 : ℂ) 2, Φ₀ z ∈ W := fun z hz => hψW ⟨_, hξ hz, rfl⟩
  have hΦ₀b : ∀ z ∈ ball (0 : ℂ) 2, Φ₀ z ∈ range (D₁.upper b) ↔ z.re = -(1 / 2) := fun z hz => by
    rw [hΦ₀def, comp_apply, hψb _ (hξ hz)]
    simp [ξ, hσ.ne', add_eq_zero_iff_eq_neg]
  have hΦ₀R : ∀ z ∈ ball (0 : ℂ) 2, z.re ≠ -(1 / 2) → Φ₀ z ∈ R := fun z hz h =>
    hWR _ (hΦ₀W z hz) fun hb => h ((hΦ₀b z hz).1 hb)
  have hreal : ∀ x ∈ Icc (-1 : ℝ) 1, (x : ℂ) ∈ ball (0 : ℂ) 2 := fun x hx => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h0O : (0 : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_self two_pos
  have h1O : (-1 : ℂ) ∈ ball (0 : ℂ) 2 := by simp
  -- push the middle to the basepoint
  set F₀ : Set D₁.Surface := insert (Φ₀ (-1)) (M₁ \ {D₁.w m₁}) with hF₀def
  have hF₀ : F₀.Finite := (hM₁.sdiff).insert _
  have hU₀c : IsPreconnected (R \ F₀) :=
    SurfaceHomogeneous.isPreconnected_diff_finite hRo hRc hF₀
  have h0' : Φ₀ 0 ∉ F₀ := by
    rintro (h | h)
    · exact absurd (hΦ₀.injOn h0O h1O h) (by norm_num)
    · exact hΦ₀W 0 h0O (Or.inr h.1)
  have h1' : D₁.w m₁ ∉ F₀ := by
    rintro (h | h)
    · exact hΦ₀W (-1) h1O (Or.inr (Or.inl ⟨m₁, h⟩))
    · exact h.2 rfl
  obtain ⟨e, he, hefix, he0⟩ := exists_diffeomorph_push (hRo.sdiff hF₀.isClosed) hU₀c
    (x := Φ₀ 0) (y := D₁.w m₁) ⟨hΦ₀R 0 h0O (by norm_num), h0'⟩ ⟨hwR, h1'⟩
  set Φ₁ := e ∘ Φ₀ with hΦ₁def
  have hΦ₁ : IsDisc Φ₁ (ball 0 2) := hΦ₀.comp_diffeomorph e he
  have heR : ∀ q ∈ R, e q ∈ R := fun q hq => by_contra fun h =>
    h ((e.injective (hefix (e q) fun h' => h h'.1)).symm ▸ hq)
  have heq : ∀ q z, q ∉ R \ F₀ → e (Φ₀ z) = q → Φ₀ z = q := fun q z hq h =>
    e.injective (h.trans (hefix q hq).symm)
  have hΦ₁R : ∀ z ∈ ball (0 : ℂ) 2, z.re ≠ -(1 / 2) → Φ₁ z ∈ R := fun z hz h =>
    heR _ (hΦ₀R z hz h)
  have hΦ₁b : ∀ z ∈ ball (0 : ℂ) 2, Φ₁ z ∈ range (D₁.upper b) ↔ z.re = -(1 / 2) := fun z hz => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h'
      exact (hAL _ (hRAsub (hΦ₁R z hz h'))).2 h
    · have hb := (hΦ₀b z hz).2 h
      rw [hΦ₁def, comp_apply, hefix _ fun h' => (hAL _ (hRAsub h'.1)).2 hb]
      exact hb
  have hΦ₁L : ∀ z ∈ ball (0 : ℂ) 2, Φ₁ z ∉ L₁ := fun z hz h => hWL _ (hΦ₀W z hz)
    (heq _ z (fun h' => (hAL _ (hRAsub h'.1)).1 h) rfl ▸ h)
  have hΦ₁M : ∀ z ∈ ball (0 : ℂ) 2, Φ₁ z ∈ M₁ → z = 0 := fun z hz h => by
    by_cases hw : Φ₁ z = D₁.w m₁
    · exact hΦ₁.injOn hz h0O (hw.trans he0.symm)
    · have := heq _ z (fun h' => h'.2 (Or.inr ⟨h, hw⟩)) rfl
      exact absurd (Or.inr (this ▸ h)) (hΦ₀W z hz)
  have hΦ₁neg : Φ₁ (-1) = Φ₀ (-1) := hefix _ fun h => h.2 (mem_insert _ _)
  -- pull the left end to the partner
  set K := Φ₁ '' slit with hKdef
  have hslit : slit ⊆ ball (0 : ℂ) 2 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hreal x ⟨by linarith [hx.1], hx.2⟩
  have hK : IsClosed K := ((isCompact_Icc.image Complex.continuous_ofReal).image_of_continuousOn
    (hΦ₁.contMDiffOn.continuousOn.mono hslit)).isClosed
  have hhalf : halfDisc ⊆ ball (0 : ℂ) 2 := inter_subset_left
  have hAK : IsPreconnected (A \ K) := by
    refine isPreconnected_diff_of_relNeighbourhood hAc (fun x hx => hK.closure_eq ▸ hx.1)
      (hΦ₁.isOpen_image (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re))
        hhalf) ?_ ?_ ?_
    rotate_left
    · rintro _ ⟨z, hz, rfl⟩
      exact hRAsub (hΦ₁R z (hhalf hz) (ne_of_gt hz.2))
    rotate_left
    · rintro _ ⟨⟨_, ⟨x, hx, rfl⟩, rfl⟩, hq⟩
      refine ⟨x, ⟨hslit ⟨x, hx, rfl⟩, lt_of_le_of_ne hx.1 fun h => ?_⟩, rfl⟩
      exact (hAL _ hq).2 ((hΦ₁b _ (hslit ⟨x, hx, rfl⟩)).2 (by simpa using h.symm))
    · show IsPreconnected (Φ₁ '' halfDisc \ K)
      rw [hKdef, show Φ₁ '' halfDisc \ Φ₁ '' slit = Φ₁ '' (halfDisc \ slit) from Subset.antisymm
        (fun _ ⟨⟨z, hz, he⟩, hK'⟩ => ⟨z, ⟨hz, fun h => hK' ⟨z, h, he⟩⟩, he⟩) (by
          rintro _ ⟨z, ⟨hz, hzs⟩, rfl⟩
          exact ⟨mem_image_of_mem _ hz, fun ⟨y, hy, he⟩ =>
            hzs (hΦ₁.injOn (hslit hy) (hhalf hz) he ▸ hy)⟩)]
      exact isPreconnected_halfDisc_sdiff_slit.image _
        (hΦ₁.contMDiffOn.continuousOn.mono (sdiff_subset.trans hhalf))
  set F₁ : Set D₁.Surface := M₁ \ {f u} with hF₁def
  have hF₁ : F₁.Finite := hM₁.sdiff
  have hnegA : Φ₁ (-1) ∈ (A \ K) \ F₁ := by
    refine ⟨⟨hRAsub (hΦ₁R _ h1O (by norm_num)), ?_⟩, fun h => ?_⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, he⟩
      have := hΦ₁.injOn (hslit ⟨x, hx, rfl⟩) h1O he
      rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, Complex.ofReal_inj] at this
      linarith [hx.1]
    · exact absurd (hΦ₁M _ h1O h.1) (by norm_num)
  have huA' : f u ∈ (A \ K) \ F₁ := by
    refine ⟨⟨huA, ?_⟩, fun h => h.2 rfl⟩
    rintro ⟨z, hz, he⟩
    exact hne_uw (he.symm.trans ((congrArg Φ₁ (hΦ₁M z (hslit hz) (he ▸ huM))).trans he0))
  obtain ⟨e', he', he'fix, he'1⟩ := exists_diffeomorph_push
    ((hAo.sdiff hK).sdiff hF₁.isClosed)
    (SurfaceHomogeneous.isPreconnected_diff_finite (hAo.sdiff hK) hAK hF₁) hnegA huA'
  set Φ₂ := e' ∘ Φ₁ with hΦ₂def
  have hΦ₂ : IsDisc Φ₂ (ball 0 2) := hΦ₁.comp_diffeomorph e' he'
  have he'A : ∀ q ∈ A, e' q ∈ A := fun q hq => by_contra fun h =>
    h ((e'.injective (he'fix (e' q) fun h' => h h'.1.1)).symm ▸ hq)
  have he'eq : ∀ q z, q ∉ (A \ K) \ F₁ → e' (Φ₁ z) = q → Φ₁ z = q := fun q z hq h =>
    e'.injective (h.trans (he'fix q hq).symm)
  have hΦ₂slit : ∀ z ∈ slit, Φ₂ z = Φ₁ z := fun z hz =>
    he'fix _ fun h => h.1.2 (mem_image_of_mem _ hz)
  have hΦ₂b : ∀ z ∈ ball (0 : ℂ) 2, Φ₂ z ∈ range (D₁.upper b) ↔ z.re = -(1 / 2) := fun z hz => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra h'
      exact (hAL _ (he'A _ (hRAsub (hΦ₁R z hz h')))).2 h
    · have hb := (hΦ₁b z hz).2 h
      rw [hΦ₂def, comp_apply, he'fix _ fun h' => (hAL _ h'.1.1).2 hb]
      exact hb
  have hΦ₂L : ∀ z ∈ ball (0 : ℂ) 2, Φ₂ z ∉ L₁ := fun z hz h => hΦ₁L z hz
    (he'eq _ z (fun h' => (hAL _ h'.1.1).1 h) rfl ▸ h)
  have h00 : (0 : ℂ) ∈ slit := ⟨0, by norm_num, by simp⟩
  have hΦ₂0 : Φ₂ 0 = D₁.w m₁ := (hΦ₂slit 0 h00).trans he0
  have hΦ₂1 : Φ₂ (-1) = f u := he'1
  have hΦ₂M : ∀ z ∈ ball (0 : ℂ) 2, Φ₂ z ∈ M₁ → z = 0 ∨ z = -1 := fun z hz h => by
    by_cases hw : Φ₂ z = f u
    · exact Or.inr (hΦ₂.injOn hz h1O (hw.trans hΦ₂1.symm))
    · have := he'eq _ z (fun h' => h'.2 ⟨h, hw⟩) rfl
      exact Or.inl (hΦ₁M z hz (this ▸ h))
  -- shear it to general position
  set ρ : ℝ → ℝ := fun x => x * (1 - x ^ 2) * (x + 1 / 2) with hρdef
  have hρ : ContDiff ℝ ∞ ρ := by fun_prop
  have hρ0 : ∀ x, ρ x = 0 → x = 0 ∨ x = 1 ∨ x = -1 ∨ x = -(1 / 2) := fun x hx => by
    rcases mul_eq_zero.1 hx with hx | hx
    · rcases mul_eq_zero.1 hx with hx | hx
      · exact Or.inl hx
      · rcases mul_eq_zero.1 (show (1 - x) * (1 + x) = 0 by linear_combination hx) with hx | hx
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  have hbK : ∀ x ∈ Icc (-1 : ℝ) 1, ρ x = 0 → ∀ l s, D₁.upper l s = Φ₂ x →
      x = -(1 / 2) ∧ l = b := fun x hx hx0 l s he => by
    have hU' : Φ₂ x ∈ U₁ := he ▸ mem_iUnion.2 ⟨l, mem_range_self s⟩
    rcases hρ0 x hx0 with rfl | rfl | rfl | rfl
    · rw [Complex.ofReal_zero, hΦ₂0] at hU'
      exact absurd (Or.inr hU') (D₁.w_notMem m₁)
    · refine absurd hU' (hRU _ ?_)
      rw [hΦ₂slit _ ⟨1, by norm_num, rfl⟩]
      exact hΦ₁R _ (hreal 1 (by norm_num)) (by norm_num)
    · rw [Complex.ofReal_neg, Complex.ofReal_one, hΦ₂1] at hU'
      exact absurd (Or.inl (Or.inr hU'))
        (disjoint_left.1 hZ₁.disjoint (hfz.le (mem_image_of_mem f hu')))
    · refine ⟨rfl, by_contra fun hlb => disjoint_left.1 (D₁.upper_disjoint hlb) (mem_range_self s)
        (he ▸ (hΦ₂b _ (hreal _ hx)).2 (by simp))⟩
  -- the other upper circles stay off the right part
  set C := ⋃ (l) (_ : l ≠ b), range (D₁.upper l) with hCdef
  have hC : IsClosed C := isClosed_iUnion_of_finite fun l => isClosed_iUnion_of_finite fun _ =>
    (isCompact_range (D₁.upper_isSmoothEmbedding l).contMDiff.continuous).isClosed
  have hright : ∀ x ∈ Icc (-(1 / 2) : ℝ) 1, Φ₂ x ∉ C := fun x hx h => by
    obtain ⟨l, hlb, hl⟩ := mem_iUnion₂.1 h
    have hxB := hreal x ⟨by linarith [hx.1], hx.2⟩
    by_cases hx2 : x = -(1 / 2)
    · exact disjoint_left.1 (D₁.upper_disjoint hlb) hl ((hΦ₂b _ hxB).2 (by simp [hx2]))
    · refine hRU _ ?_ (mem_iUnion.2 ⟨l, hl⟩)
      rw [hΦ₂slit _ ⟨x, hx, rfl⟩]
      exact hΦ₁R _ hxB (by simpa using hx2)
  have hev : ∀ᶠ h : ℝ in 𝓝 0, ∀ x ∈ Icc (-(1 / 2) : ℝ) 1, shear ρ h x ∈ ball (0 : ℂ) 2 →
      Φ₂ (shear ρ h x) ∉ C := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun x hx => ?_
    have hopen' : IsOpen (ball (0 : ℂ) 2 ∩ Φ₂ ⁻¹' Cᶜ) :=
      hΦ₂.contMDiffOn.continuousOn.isOpen_inter_preimage isOpen_ball hC.isOpen_compl
    have hcont : Continuous fun z : ℝ × ℝ => shear ρ z.1 (z.2 : ℂ) := by
      unfold shear
      fun_prop (disch := exact hρ.continuous)
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hopen'.mem_nhds (x := shear ρ 0 (x : ℂ))
      (by simpa [shear] using And.intro (hreal x ⟨by linarith [hx.1], hx.2⟩) (hright x hx)))]
      with z hz _ using hz.2
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 hev
  have hvert : ∀ l s, ∀ x ∈ Icc (-1 : ℝ) 1, D₁.upper l s = Φ₂ x → ρ x ≠ 0 ∨
      signedArea (HeegaardFloer.velocity (D₁.upper l) s)
        (curveVelocity (fun t : ℝ => Φ₂ t) x) ≠ 0 := fun l s x hx he => by
    by_cases hx0 : ρ x = 0
    · obtain ⟨hxe, rfl⟩ := hbK x hx hx0 l s he
      refine Or.inr (hΦ₂.signedArea_ne_zero_of_vertical (D₁.upper_isSmoothEmbedding l)
        (g := fun t : ℝ => (t : ℂ)) (hreal _ hx) he ?_ (hasDerivAt_id _).ofReal_comp (by norm_num))
      filter_upwards [isOpen_ball.mem_nhds (hreal _ hx)] with y hy hmem
      rw [(hΦ₂b y hy).1 hmem, Complex.ofReal_re, hxe]
    · exact Or.inl hx0
  obtain ⟨h, hh, hOh, htrans⟩ := exists_transverse_shear (a := -1) (b := 1) hΦ₂ hreal
    (c := D₁.upper) (fun l => (D₁.upper_isSmoothEmbedding l).contMDiff) hρ hvert hε
  have hfix : ∀ x : ℝ, ρ x = 0 → shear ρ h x = x := fun x hx => by simp [shear, hx]
  refine ⟨D₁, Z₁, b, m₁, f u, f v, Φ₂ ∘ shear ρ h, shear ρ h ⁻¹' ball 0 2, hstab, hk, hZ₁, hl₁,
    hu₁, hfz.le (mem_image_of_mem f hu'), hfz.le (mem_image_of_mem f hv'),
    fun e => huv (hinj (hZp u hu') (hZp v hv') e), ?_, ?_⟩
  · rw [hm₁]
    exact image_component_subset hU hsrc hoffU (fun h => D.w_notMem m (Or.inr h)) (hwp m)
      ⟨v, ⟨hvm, hZp v hv'⟩, rfl⟩
  refine ⟨hΦ₂.comp_shear h hρ, hOh, ?_, ?_, fun x hx => hΦ₂L _ (hOh x hx), fun x hx hmem => ?_,
    fun x hx hmem => ?_, ?_, fun x hx hmem => ?_, htrans⟩
  · rw [comp_apply, show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp, hfix _ (by norm_num [ρ])]
    simpa using hΦ₂1
  · rw [comp_apply, show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, hfix _ (by norm_num [ρ])]
    simpa using hΦ₂0
  · have hxI : x ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 hmem
    by_cases hlb : l = b
    · subst hlb
      have := (hΦ₂b _ (hOh x hxI)).1 hl
      rw [shear_re, Complex.ofReal_re] at this
      linarith [hx.1]
    · exact hεsub (mem_ball_zero_iff.2 hh) x ⟨hx.1.le, hx.2⟩ (hOh x hxI)
        (mem_iUnion₂.2 ⟨l, hlb, hl⟩)
  · rcases hΦ₂M _ (hOh x hx) hmem with h0 | h1
    · exact Or.inr (by simpa [shear_re] using congrArg Complex.re h0)
    · exact Or.inl (by simpa [shear_re] using congrArg Complex.re h1)
  · have h12 : shear ρ h (-(1 / 2) : ℂ) = -(1 / 2) := by
      have := hfix (-(1 / 2)) (by norm_num [ρ])
      simpa using this
    filter_upwards [(hΦ₂.comp_shear h hρ).isOpen.mem_nhds (x := (-(1 / 2) : ℂ)) (by
      show shear ρ h _ ∈ ball (0 : ℂ) 2
      rw [h12]
      norm_num)] with z hz
    rw [comp_apply, hΦ₂b _ hz, shear_re]
  · have := (hΦ₂b _ (hOh x hx)).1 hmem
    rwa [shear_re, Complex.ofReal_re] at this

end FloerAnalysis.BP
