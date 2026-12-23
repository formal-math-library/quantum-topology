/-
A cut of an annulus may be freed of a network that misses another cut of its class.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.ShrinkMotion
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.DiscPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Part
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Twist
import Canon.Lemmas.DefectTQFT.FRS.Realisation.InRegion

/-!
# Changing the cut of an annulus

A network in an annulus which misses a cut is turned by a twist of the annulus until it misses
another cut, when no exit lies between the starts of the cuts and their outer ends agree.

## Main results

* `DefectTQFT.FRS.Network.trace_slabMotion`, `DefectTQFT.FRS.Network.agreeOn_slabMotion`: the
  points of a moved network, and where it agrees with the network.
* `DefectTQFT.FRS.exists_freeCut`: the change of the cut.
-/

open CategoryTheory Set Metric
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc polar)

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  (N : Network X) (ψ : Clasper.SupportedIsotopy (𝓡∂ 2) X.carrier) {a b : ℝ} (ha : 0 < a)
  (hab : a < b)

/-- Where the ribbons are at height zero on the support, they move as the slice does. -/
theorem Network.slabMotion_strand_of_slice
    (hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ ψ.support → (N.strand r s).2 = 0)
    (r : Fin N.graph.ribbons) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (N.slabMotion ψ ha hab).moved.strand r s =
      (ψ.toFun 1 (N.strand r s).1, (N.strand r s).2) := by
  rw [N.slabMotion_strand ψ ha hab]
  by_cases h : (N.strand r s).1 ∈ ψ.support
  · rw [hslice r s hs h, heightCutoff_of_abs_le ha.le hab (by simpa using ha.le)]
  · rw [ψ.fixed _ _ h, ψ.fixed _ _ h]

/-- **The points of a moved network.** -/
theorem Network.trace_slabMotion
    (hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ ψ.support → (N.strand r s).2 = 0) :
    (N.slabMotion ψ ha hab).moved.trace = ψ.toFun 1 '' N.trace := by
  simp only [Network.trace, image_union, image_iUnion, image_image]
  refine congrArg₂ (· ∪ ·) rfl (iUnion_congr fun r => image_congr fun s hs => ?_)
  rw [N.slabMotion_strand_of_slice ψ ha hab hslice r hs]

/-- A point outside the support is not moved, and nothing else comes there. -/
theorem Network.slabLift_eq_self_of_notMem {p : X.carrier × ℝ} (hp : p.1 ∉ ψ.support) :
    (N.slabMotion ψ ha hab).toDiffeomorph p = p :=
  slabLift_eq_self ψ _ (contDiff_heightCutoff a b) 1 (Or.inl hp)

/-- **A moved network agrees with the network** over a set off the support, if the coupons which
meet the set avoid the support. -/
theorem Network.agreeOn_slabMotion {h : X.carrier → ℝ} (hb : ∀ x ∈ ψ.support, b ^ 2 < h x)
    {S : Set X.carrier} (hS : Disjoint ψ.support S)
    (hc : ∀ c, ∀ q ∈ RibbonGraphB.unitSquare, N.plaque c q ∈ S →
      Disjoint (N.plaque c '' RibbonGraphB.unitSquare) ψ.support) :
    Network.AgreeOn h (N.slabMotion ψ ha hab).moved N S := by
  set F := N.slabMotion ψ ha hab
  set Φ := F.toDiffeomorph
  have hmemS : ∀ p : X.carrier × ℝ, (Φ p).1 ∈ S ↔ p.1 ∈ S := fun p =>
    ψ.toFun_mem_iff (Or.inr hS) _ _
  have hfix : ∀ p : X.carrier × ℝ, p.1 ∈ S → Φ p = p := fun p hp =>
    N.slabLift_eq_self_of_notMem ψ ha hab (disjoint_right.1 hS hp)
  have hopen : ∀ p, (Φ p).2 ^ 2 < h (Φ p).1 ↔ p.2 ^ 2 < h p.1 := fun p => by
    by_cases hp : p.1 ∈ ψ.support ∧ |p.2| < b
    · have hlt : p.2 ^ 2 < b ^ 2 := by nlinarith [sq_abs p.2, abs_nonneg p.2]
      exact iff_of_true (hlt.trans (hb _ (ψ.mapsTo_support _ hp.1))) (hlt.trans (hb _ hp.1))
    · rw [show Φ p = p from slabLift_eq_self ψ _ (contDiff_heightCutoff a b) 1 ?_]
      rcases not_and_or.1 hp with h' | h'
      exacts [Or.inl h', Or.inr (heightCutoff_of_le_abs ha.le hab (not_lt.1 h'))]
  have hd : ∀ p : X.carrier × ℝ, p.1 ∈ S → ∀ v : TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) p,
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Φ p v :
        EuclideanSpace ℝ (Fin 2) × ℝ) = v := fun p hp v => by
    have hev : ⇑Φ =ᶠ[𝓝 p] id := by
      filter_upwards [(ψ.isCompact_support.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds
        (show p.1 ∈ ψ.supportᶜ from disjoint_right.1 hS hp)] with q hq
      exact N.slabLift_eq_self_of_notMem ψ ha hab hq
    rw [hev.mfderiv_eq, mfderiv_id]
    rfl
  have hsame : ∀ z : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C, z.1.1 ∈ S → movePoint Φ z = z :=
    fun z hz => figurePoint_ext (hfix _ hz) (hd _ hz _) (hd _ hz _)
  refine ⟨Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨hz, hzS⟩
    rw [F.strandFigure_moved hopen] at hz
    obtain ⟨z', hz', rfl⟩ := hz
    have hz'S : z'.1.1 ∈ S := (hmemS _).1 hzS
    rw [hsame z' hz'S]
    exact ⟨hz', hz'S⟩
  · rintro ⟨hz, hzS⟩
    refine ⟨?_, hzS⟩
    rw [F.strandFigure_moved hopen]
    exact ⟨z, hz, hsame z hzS⟩
  · rintro ⟨hw, q, hq⟩
    rw [F.couponFigure_moved] at hw
    obtain ⟨w', hw', rfl⟩ := hw
    obtain ⟨c, -, hcw⟩ := id hw'
    obtain ⟨ρ, hρ, -⟩ := hcw
    have hq' : (w'.1 q).1 ∈ S := (hmemS _).1 hq
    have he : (Φ ∘ w'.1, w'.2) = w' := Prod.ext (funext fun q' => by
      refine N.slabLift_eq_self_of_notMem ψ ha hab ?_
      rw [hρ q']
      exact disjoint_left.1 (hc c _ (ρ q).2 (by rwa [hρ q] at hq'))
        (mem_image_of_mem _ (ρ q').2)) rfl
    show ((Φ ∘ w'.1, w'.2) : _ × Arrow C) ∈ _
    rw [he]
    exact ⟨hw', q, hq'⟩
  · rintro ⟨hw, q, hq⟩
    obtain ⟨c, -, hcw⟩ := id hw
    obtain ⟨ρ, hρ, -⟩ := hcw
    refine ⟨?_, q, hq⟩
    rw [F.couponFigure_moved]
    refine ⟨w, hw, Prod.ext (funext fun q' => ?_) rfl⟩
    refine N.slabLift_eq_self_of_notMem ψ ha hab ?_
    rw [hρ q']
    exact disjoint_left.1 (hc c _ (ρ q).2 (by rwa [hρ q] at hq)) (mem_image_of_mem _ (ρ q').2)

end

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- **A cut in the same class may be freed.** -/
theorem exists_freeCut (W : Disc X.carrier) (hW : W.carrier ⊆ (𝓡∂ 2).interior X.carrier)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (hr : r₀ < W.radius) {N : Network X}
    (h : IsAnnulusPart N W r₀ hr₀ hr.le) (t u : ℝ → ℝ)
    (ht : ContDiffOn ℝ ∞ t (Icc r₀ W.radius)) (hu : ContDiffOn ℝ ∞ u (Icc r₀ W.radius))
    (hmiss : Disjoint N.trace (W.cut r₀ t)) (hend : u W.radius = t W.radius)
    (hstart : ∀ a ∈ uIcc (t r₀) (u r₀), W.coord.symm (polar W.centre r₀ a) ∉ N.trace) :
    ∃ N₂ : Network X, IsAnnulusPart N₂ W r₀ hr₀ hr.le ∧
      Network.AgreeOn D.height N₂ N (W.openPart \ (W.shrink r₀ hr₀ hr.le).carrier)ᶜ ∧
      HaveEqualVectors Z.map Z.unit D N N₂ ∧ Disjoint N₂.trace (W.cut r₀ u) ∧
      (N.IsInRegion D → N₂.IsInRegion D) := by
  set R := W.radius
  set I := Icc r₀ R
  have hoff : R < W.centre 0 :=
    radius_lt_centre_of_interior (hW (W.openPart_subset_carrier W.centrePt_mem_openPart))
  have hdisc : ∀ {ρ : ℝ}, ρ ∈ I → ∀ φ : ℝ, polar W.centre ρ φ ∈ closedBall W.centre R ∩ Net.upper :=
    fun {ρ} hρ φ => polar_mem_disc hoff hr₀.le le_rfl hρ φ
  have hcoord : ∀ {ρ : ℝ}, ρ ∈ I → ∀ φ : ℝ,
      W.coord (W.coord.symm (polar W.centre ρ φ)) = polar W.centre ρ φ :=
    fun {ρ} hρ φ => coord_symm_polar hoff hr₀.le le_rfl hρ φ
  -- the radii at which the network meets an angle between the cuts
  set g : ℝ × ℝ → X.carrier := fun p =>
    W.coord.symm (polar W.centre p.1 (t p.1 + p.2 * (u p.1 - t p.1)))
  set B : Set ℝ := Prod.fst '' ((I ×ˢ Icc (0 : ℝ) 1) ∩ g ⁻¹' N.trace)
  have hg : ContinuousOn g (I ×ˢ Icc (0 : ℝ) 1) := by
    have h1 := ht.continuousOn.comp continuous_fst.continuousOn
      (fun p (hp : p ∈ I ×ˢ Icc (0 : ℝ) 1) => hp.1)
    have h2 := hu.continuousOn.comp continuous_fst.continuousOn
      (fun p (hp : p ∈ I ×ˢ Icc (0 : ℝ) 1) => hp.1)
    refine W.continuousOn_coord_symm.comp (continuousOn_const.add (continuous_fst.continuousOn.smul
      (Net.continuous_dir.comp_continuousOn
        (h1.add (continuous_snd.continuousOn.mul (h2.sub h1))))))
      fun p hp => hdisc hp.1 _
  have hBc : IsCompact B :=
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset
      (hg.preimage_isClosed_of_isClosed (isClosed_Icc.prod isClosed_Icc) N.isClosed_trace)
      inter_subset_left).image continuous_fst
  have hBI : B ⊆ Ioo r₀ R := by
    rintro _ ⟨⟨ρ, w⟩, ⟨⟨hρ, hw⟩, hmem⟩, rfl⟩
    refine ⟨hρ.1.lt_of_ne fun e => hstart (t r₀ + w * (u r₀ - t r₀)) ?_ ?_,
      hρ.2.lt_of_ne fun e => ?_⟩
    · rcases le_total (t r₀) (u r₀) with hle | hle
      · rw [uIcc_of_le hle]
        constructor <;> nlinarith [hw.1, hw.2]
      · rw [uIcc_of_ge hle]
        constructor <;> nlinarith [hw.1, hw.2]
    · have e' : r₀ = ρ := e
      rw [mem_preimage] at hmem
      simpa [g, ← e'] using hmem
    · have e' : ρ = R := e
      refine disjoint_left.1 hmiss hmem ⟨R, right_mem_Icc.2 hr.le, ?_⟩
      simp [g, e', hend, R]
  obtain ⟨a', b', ha', hab', hb', hB⟩ : ∃ a' b', r₀ < a' ∧ a' ≤ b' ∧ b' < R ∧ B ⊆ Icc a' b' := by
    rcases B.eq_empty_or_nonempty with he | hne
    · exact ⟨(r₀ + R) / 2, (r₀ + R) / 2, by linarith, le_rfl, by linarith, by simp [he]⟩
    · exact ⟨sInf B, sSup B, (hBI (hBc.sInf_mem hne)).1,
        csInf_le_csSup hne hBc.bddBelow hBc.bddAbove,
        (hBI (hBc.sSup_mem hne)).2, subset_Icc_csInf_csSup hBc.bddBelow hBc.bddAbove⟩
  -- the angle of the twist
  set a₁ := (r₀ + a') / 2
  set b₁ := (b' + R) / 2
  have ha₁ : r₀ < a₁ ∧ a₁ < a' := ⟨by simp [a₁]; linarith, by simp [a₁]; linarith⟩
  have hb₁ : b' < b₁ ∧ b₁ < R := ⟨by simp [b₁]; linarith, by simp [b₁]; linarith⟩
  set χ : ℝ → ℝ := fun ρ => Real.smoothTransition ((ρ - a₁) / (a' - a₁)) *
    Real.smoothTransition ((b₁ - ρ) / (b₁ - b'))
  have hχ : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hχ0 : ∀ ρ, ρ ∉ Icc a₁ b₁ → χ ρ = 0 := fun ρ hρ => by
    rcases not_and_or.1 hρ with h' | h'
    · exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h']) (by linarith [ha₁.2]))) _
    · exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h']) (by linarith [hb₁.1])))
  have hχ1 : ∀ ρ ∈ Icc a' b', χ ρ = 1 := fun ρ hρ => by
    show _ * _ = _
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (by linarith [ha₁.2])).2
        (by linarith [hρ.1])), Real.smoothTransition.one_of_one_le
      ((one_le_div (by linarith [hb₁.1])).2 (by linarith [hρ.2])), _root_.mul_one]
  set f : ℝ → ℝ := fun ρ => χ ρ * (u ρ - t ρ)
  have hf : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun ρ => by
    by_cases hρ : ρ ∈ Icc a₁ b₁
    · exact hχ.contDiffAt.mul ((hu.sub ht).contDiffAt
        (Icc_mem_nhds (ha₁.1.trans_le hρ.1) (hρ.2.trans_lt hb₁.2)))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hρ] with x hx
      simp [f, hχ0 x hx]
  obtain ⟨ψ, hψs, hψ⟩ := W.exists_twist hoff (hr₀.trans ha₁.1) hb₁.2 hf
    fun ρ hρ => by simp [f, hχ0 ρ hρ]
  set r₀' := W.shrink r₀ hr₀ hr.le with hr₀'
  -- the support is inside the open annulus
  have hsupp : ψ.support ⊆ W.openPart \ r₀'.carrier := by
    rw [hψs]
    rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
    have hzt : z ∈ W.coord.target :=
      (W.parametrisation hoff).2.1 (closedBall_subset_ball hb₁.2 hz)
    have hc : W.coord (W.coord.symm z) = z := W.coord.right_inv hzt
    refine ⟨⟨W.coord_source ▸ W.coord.map_target hzt, ?_⟩, fun h' => hz' ?_⟩
    · rw [mem_preimage, hc]
      exact mem_ball.2 ((mem_closedBall.1 hz).trans_lt hb₁.2)
    · have h1 : dist (W.coord (W.coord.symm z)) W.centre ≤ r₀ := mem_closedBall.1 h'.2
      rw [hc] at h1
      exact mem_ball.2 (h1.trans_lt ha₁.1)
  have hK : ψ.support ⊆ W.carrier \ r₀'.openPart := fun x hx =>
    ⟨W.openPart_subset_carrier (hsupp hx).1,
      fun h' => (hsupp hx).2 (r₀'.openPart_subset_carrier h')⟩
  -- a height below the double
  obtain ⟨c, hc0, hc⟩ : ∃ c, 0 < c ∧ ∀ x ∈ ψ.support, c ^ 2 < D.height x := by
    have hpos : ∀ x ∈ ψ.support, 0 < D.height x := fun x hx => by
      refine (D.isBoundaryDefining.nonneg x).lt_of_ne' fun e => ?_
      have := ψ.support_subset_interior hx
      rw [← ModelWithCorners.compl_boundary] at this
      exact this ((D.isBoundaryDefining.eq_zero_iff x).1 e)
    rcases ψ.support.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    obtain ⟨x₀, hx₀, hmin⟩ := ψ.isCompact_support.exists_isMinOn hne
      D.isBoundaryDefining.contMDiff.continuous.continuousOn
    refine ⟨Real.sqrt (D.height x₀) / 2, by have := hpos x₀ hx₀; positivity, fun x hx => ?_⟩
    have h1 : D.height x₀ ≤ D.height x := hmin hx
    rw [div_pow, Real.sq_sqrt (hpos x₀ hx₀).le]
    linarith [hpos x₀ hx₀]
  set F := N.slabMotion ψ (half_pos hc0) (half_lt_self hc0)
  have hslice : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ ψ.support → (N.strand r s).2 = 0 :=
    fun r s hs hx => h.planar.slice r s hs (hK hx)
  have htr : F.moved.trace = ψ.toFun 1 '' N.trace := N.trace_slabMotion ψ _ _ hslice
  have hstrand : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      F.moved.strand r s = (ψ.toFun 1 (N.strand r s).1, (N.strand r s).2) :=
    fun r s hs => N.slabMotion_strand_of_slice ψ _ _ hslice r hs
  have hAiff : ∀ x, ψ.toFun 1 x ∈ W.carrier \ r₀'.openPart ↔ x ∈ W.carrier \ r₀'.openPart :=
    fun x => ψ.toFun_mem_iff (Or.inl hK) 1 x
  have hcut₁ : N.trace ∩ ψ.supportᶜ = F.moved.trace ∩ ψ.supportᶜ := by
    rw [htr]
    ext x
    refine ⟨fun hx => ⟨⟨x, hx.1, ψ.fixed 1 x hx.2⟩, hx.2⟩, ?_⟩
    rintro ⟨⟨y, hy, rfl⟩, hn⟩
    have hy' : y ∉ ψ.support := fun hy' => hn (ψ.mapsTo_support 1 hy')
    rw [ψ.fixed 1 y hy']
    exact ⟨hy, hy'⟩
  have hrim : W.rim ⊆ ψ.supportᶜ := fun x hx hs =>
    (mem_ball.1 (hsupp hs).1.2).ne (mem_sphere.1 hx.2)
  have hrim₀ : r₀'.rim ⊆ ψ.supportᶜ := fun x hx hs => (hsupp hs).2 (r₀'.rim_subset_carrier hx)
  refine ⟨F.moved, ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, fun hN => ?_⟩
  · intro e he
    have hl : RibbonGraphB.level e.2 ∈ Icc (0 : ℝ) 1 := by
      cases e.2 <;> simp [RibbonGraphB.level]
    rw [hstrand _ _ hl] at he
    exact h.ends e ((hAiff _).1 he)
  · intro c q hq hx
    rintro _ ⟨q', hq', rfl⟩
    exact (hAiff _).2 (h.planar.coupon_subset c q hq ((hAiff _).1 hx) (mem_image_of_mem _ hq'))
  · exact fun c q hq hx => h.planar.coupon c q hq ((hAiff _).1 hx)
  · intro r s hs hx
    rw [hstrand r s hs] at hx ⊢
    exact h.planar.slice r s hs ((hAiff _).1 hx)
  · intro r s hs hx
    rw [hstrand r s hs] at hx
    have hz := h.planar.slice r s hs ((hAiff _).1 hx)
    show (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) F.toDiffeomorph (N.strand r s)
      (N.framing r s) : EuclideanSpace ℝ (Fin 2) × ℝ) = (0, 1)
    rw [h.planar.framing r s hs ((hAiff _).1 hx)]
    exact (mfderiv_slabLift_one ψ (contDiff_heightCutoff _ _)
      (heightCutoff_eventuallyEq (half_pos hc0).le (half_lt_self hc0)
        (by rw [hz, abs_zero]; exact half_pos hc0)) _).trans
      (Prod.ext (ContinuousLinearMap.map_zero _) rfl)
  · intro r s hs hx
    rw [hstrand r s hs] at hx
    exact h.planar.colour r s hs ((hAiff _).1 hx)
  · intro c
    rcases h.coupon c with hc' | hc'
    · refine Or.inl ?_
      rintro _ ⟨q, hq, rfl⟩
      exact (ψ.toFun_mem_iff (Or.inl hsupp) 1 _).2 (hc' (mem_image_of_mem _ hq))
    · refine Or.inr (disjoint_left.2 ?_)
      rintro _ ⟨q, hq, rfl⟩ hx
      exact disjoint_left.1 hc' (mem_image_of_mem _ hq) ((hAiff _).1 hx)
  · exact h.cuts.congr ψ.isCompact_support.isClosed.isOpen_compl hrim hcut₁
  · exact h.cuts_inner.congr ψ.isCompact_support.isClosed.isOpen_compl hrim₀ hcut₁
  · rw [show F.moved.trace ∩ r₀'.rim = N.trace ∩ r₀'.rim by
      rw [← inter_eq_self_of_subset_right hrim₀, ← inter_assoc, ← inter_assoc, hcut₁]]
    exact h.exit
  · have he : F.moved.trace ∩ (W.carrier \ r₀'.openPart) =
        ψ.toFun 1 '' (N.trace ∩ (W.carrier \ r₀'.openPart)) := by
      rw [htr]
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hx⟩
        exact ⟨y, ⟨hy, (hAiff y).1 hx⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, (hAiff y).2 hy'⟩
    rw [he]
    exact h.connected.image _ (ψ.contMDiff 1).continuous.continuousOn
  · refine N.agreeOn_slabMotion ψ _ _ (fun x hx => ?_)
      (disjoint_left.2 fun x hx hx' => hx' (hsupp hx)) fun c q hq hx => ?_
    · exact (lt_of_le_of_lt (pow_le_pow_left₀ hc0.le le_rfl 2) (hc x hx))
    · rcases h.coupon c with hc' | hc'
      · exact absurd (hc' (mem_image_of_mem _ hq)) hx
      · exact hc'.mono_right hK
  · exact N.haveEqualVectors_slabMotion Z ψ _ _ hc
  · rw [htr]
    refine disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨ρ, hρ, he⟩
    -- the twist takes the freed cut to `u`
    set α := u ρ - f ρ with hα
    have hy' : y = W.coord.symm (polar W.centre ρ α) := by
      rcases hρ.2.eq_or_lt with e | e
      · have hfR : f ρ = 0 := by
          simp [f, hχ0 ρ fun h' => (hb₁.2.trans_le e.ge).not_ge h'.2]
        rw [hα, hfR, sub_zero]
        have hn : W.coord.symm (polar W.centre ρ (u ρ)) ∉ ψ.support := fun hs' => by
          have h1 : dist (W.coord (W.coord.symm (polar W.centre ρ (u ρ)))) W.centre < R :=
            mem_ball.1 (hsupp hs').1.2
          rw [hcoord hρ, Net.dist_polar, abs_of_nonneg (hr₀.le.trans hρ.1)] at h1
          exact h1.ne e
        exact ((ψ.diffeo 1).injective ((he.symm.trans (ψ.fixed 1 _ hn).symm :) ))
      · refine (ψ.diffeo 1).injective ?_
        show ψ.toFun 1 y = ψ.toFun 1 _
        rw [hψ ρ ⟨hr₀.le.trans hρ.1, e⟩ α, hα, sub_add_cancel]
        exact he.symm
    by_cases hb : ρ ∈ Icc a' b'
    · refine disjoint_left.1 hmiss hy ⟨ρ, hρ, ?_⟩
      rw [hy', hα]
      simp [f, hχ1 ρ hb]
    · refine hb (hB ⟨(ρ, 1 - χ ρ), ⟨⟨hρ, ?_, ?_⟩, ?_⟩, rfl⟩)
      · exact sub_nonneg.2 (mul_le_one₀ (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _))
      · exact sub_le_self _ (mul_nonneg (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.nonneg _))
      · show g (ρ, 1 - χ ρ) ∈ N.trace
        have e : t ρ + (1 - χ ρ) * (u ρ - t ρ) = α := by simp only [hα, f]; ring
        simp only [g, e, ← hy']
        exact hy
  · -- over the support the strands are in the slice and inside the region
    have hins : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∈ ψ.support →
        (F.moved.strand r s).2 ^ 2 < D.height (F.moved.strand r s).1 := fun r s hs hx => by
      rw [hstrand r s hs, hslice r s hs hx, zero_pow two_ne_zero]
      exact (sq_pos_of_pos hc0).trans (hc _ (ψ.mapsTo_support 1 hx))
    have hout : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (N.strand r s).1 ∉ ψ.support →
        F.moved.strand r s = N.strand r s := fun r s hs hx => by
      rw [hstrand r s hs, ψ.fixed 1 _ hx]
    refine ⟨fun r s hs => ?_, fun b hb => ?_⟩
    · by_cases hx : (N.strand r s).1 ∈ ψ.support
      · exact hins r s (Ioo_subset_Icc_self hs) hx
      · rw [hout r s (Ioo_subset_Icc_self hs) hx]
        exact hN.inner r s hs
    · have hl : RibbonGraphB.level b.2 ∈ Icc (0 : ℝ) 1 := by
        cases b.2 <;> simp [RibbonGraphB.level]
      by_cases hx : (N.strand b.1 (RibbonGraphB.level b.2)).1 ∈ ψ.support
      · have h0 := hN.free_end b hb
        rw [hslice _ _ hl hx, zero_pow two_ne_zero] at h0
        exact absurd h0 ((sq_pos_of_pos hc0).trans (hc _ hx)).ne
      · rw [hout b.1 _ hl hx]
        exact hN.free_end b hb

end DefectTQFT.FRS

end
