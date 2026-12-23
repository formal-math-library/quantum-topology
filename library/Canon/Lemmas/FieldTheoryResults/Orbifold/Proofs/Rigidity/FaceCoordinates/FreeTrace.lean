/-
A ribbon to a free face, run by its depth in the tetrahedron.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.FaceCoordinates.FreeEnd

/-!
# A ribbon to a free face, run by its depth

Along the ribbon to a free face the depth over the face falls to zero, and near the end the ribbon
is on a germ at the centre of the face.  Run by the depth, the ribbon is a trace of a leg that is
once differentiable up to that centre, which it reaches.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.exists_contDiff_leftInverse`: inverses of functions of one variable.
* `FieldTheoryResults.Orbifold.Rigidity.exists_freeTrace`: the ribbon to a free face as a trace.
-/

open Set Filter Function CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open DGGPR DefectTQFT DefectTQFT.TetraSystem DefectTQFT.DualModel RibbonGraphB BordismB
open DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold.Germs

noncomputable section

universe w v u

namespace FieldTheoryResults.Orbifold.Rigidity

/-- A function with positive continuous derivative on an interval has there a left inverse that is
once differentiable on the line, with positive derivative. -/
theorem exists_contDiff_leftInverse {f f' : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hd : ∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x)
    (hc : ContinuousOn f' (Icc a b)) (hpos : ∀ x ∈ Icc a b, 0 < f' x) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 1 g ∧ (∀ x ∈ Icc a b, g (f x) = x) ∧ ∀ y, 0 < deriv g y := by
  set F' : ℝ → ℝ := IccExtend hab.le fun x => f' x with hF'
  have hF'c : Continuous F' :=
    (hc.comp_continuous continuous_subtype_val fun x => x.2).Icc_extend'
  have hF'pos : ∀ x, 0 < F' x := fun x => hpos _ (projIcc a b hab.le x).2
  have hF'eq : ∀ x ∈ Icc a b, F' x = f' x := fun x hx => IccExtend_of_mem hab.le _ hx
  set F : ℝ → ℝ := fun x => f a + ∫ v in a..x, F' v with hF
  have hFd : ∀ x, HasDerivAt F (F' x) x := fun x =>
    ((hF'c.integral_hasStrictDerivAt a x).hasDerivAt).const_add _
  have hFeq : ∀ x ∈ Icc a b, F x = f x := by
    intro x hx
    have hdd : ∀ y ∈ Icc a b, HasDerivWithinAt (fun y => F y - f y) 0 (Icc a b) y := fun y hy =>
      ((hFd y).hasDerivWithinAt.sub (hd y hy)).congr_deriv (by rw [hF'eq y hy, sub_self])
    have h0 := constant_of_derivWithin_zero (fun y hy => (hdd y hy).differentiableWithinAt)
      (fun y hy => (hdd y (Ico_subset_Icc_self hy)).derivWithin
        (uniqueDiffOn_Icc hab y (Ico_subset_Icc_self hy))) x hx
    simpa [hF, sub_eq_zero] using h0
  have hFmono : StrictMono F := strictMono_of_deriv_pos fun x => (hFd x).deriv ▸ hF'pos x
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab.le) hc
  have hlow : ∀ x, f' x₀ ≤ F' x := fun x => hmin (projIcc a b hab.le x).2
  have hm := hpos x₀ hx₀
  have hle : ∀ x y, x ≤ y → f' x₀ * (y - x) ≤ F y - F x := fun x y hxy =>
    mul_sub_le_image_sub_of_le_deriv (fun z => (hFd z).differentiableAt)
      (fun z => (hFd z).deriv ▸ hlow z) hxy
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hFd x).continuousAt
  have hsurj : Function.Surjective F := by
    intro y
    suffices hy : y ∈ Icc (F (a + min 0 ((y - F a) / f' x₀))) (F (a + max 0 ((y - F a) / f' x₀))) by
      obtain ⟨x, -, hx⟩ := intermediate_value_Icc
        (by linarith [min_le_left (0 : ℝ) ((y - F a) / f' x₀),
          le_max_left (0 : ℝ) ((y - F a) / f' x₀)]) hFc.continuousOn hy
      exact ⟨x, hx⟩
    constructor
    · rcases le_total 0 ((y - F a) / f' x₀) with h | h
      · rw [min_eq_left h, add_zero]
        have := (le_div_iff₀ hm).1 h
        linarith
      · rw [min_eq_right h]
        have := hle (a + (y - F a) / f' x₀) a (by linarith)
        rw [sub_add_eq_sub_sub, sub_self, zero_sub, mul_neg, mul_div_cancel₀ _ hm.ne'] at this
        linarith
    · rcases le_total 0 ((y - F a) / f' x₀) with h | h
      · rw [max_eq_right h]
        have := hle a (a + (y - F a) / f' x₀) (by linarith)
        rw [add_sub_cancel_left, mul_div_cancel₀ _ hm.ne'] at this
        linarith
      · rw [max_eq_left h, add_zero]
        have := (div_le_iff₀ hm).1 h
        linarith
  set e := hFmono.orderIsoOfSurjective F hsurj
  set g : ℝ → ℝ := fun y => e.symm y with hg
  have hgd : ∀ y, HasDerivAt g (F' (g y))⁻¹ y := fun y =>
    HasDerivAt.of_local_left_inverse e.symm.continuous.continuousAt (hFd (g y)) (hF'pos _).ne'
      (Eventually.of_forall fun z => e.apply_symm_apply z)
  refine ⟨g, contDiff_one_iff_deriv.2 ⟨fun y => (hgd y).differentiableAt, ?_⟩, fun x hx => ?_,
    fun y => (hgd y).deriv ▸ inv_pos.2 (hF'pos _)⟩
  · rw [show deriv g = fun y => (F' (g y))⁻¹ from funext fun y => (hgd y).deriv]
    exact (hF'c.comp e.symm.continuous).inv₀ fun y => (hF'pos _).ne'
  · rw [← hFeq x hx]
    exact e.symm_apply_apply x

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C} {D : SpecialOrbifoldDatum k θ}
  {S S' : BordismB.ExtendedSurface} {W : BordismB S.surface S'.surface}
  {τ : OrderedTriangulation S.surface} {τ' : OrderedTriangulation S'.surface}
  {t : BordismTriangulation W τ τ'}
  {G : CobordismGraph (S := D.dualSurface S τ) (S' := D.dualSurface S' τ') W}
  {ribbonAt : Fin G.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2}
  {couponAt : Fin G.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3}

/-- **The ribbon to a free face, run by its depth, is a trace of a leg** up to the face. -/
theorem exists_freeTrace (hG : IsDualShape t G ribbonAt couponAt) (h : G.nhd.Nonempty)
    {a : Fin (orbifoldSystem t).card × Fin 4} (ha : (orbifoldSystem t).mate a = none) :
    ∃ (z n : ℝ → ℝ × ℝ × ℝ) (μ : ℝ → ℝ),
      IsLegTrace (originalSquare G couponAt h a.1 '' unitSquare) a.2 1 z n ∧
      z 1 = faceDiffeo a.2 0 ∧
      ContinuousOn μ (Icc 0 1) ∧ StrictMonoOn μ (Icc 0 1) ∧ μ 0 = 0 ∧ μ 1 = 1 ∧
      ∀ l ∈ Ico (0 : ℝ) 1, μ l ∈ Ico (0 : ℝ) 1 ∧
        z l = originalTrace G ribbonAt h a (μ l) ∧
        n l = originalFraming G ribbonAt h a (μ l) ∧
        ∃ c > (0 : ℝ), derivWithin z (Icc 0 1) l =
          c • modelVector (Dual.cellVelocity t.toTriangulation (orbifoldTet t a.1)
            ⟨G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a (μ l))),
              mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
                (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a (μ l)))
                (deriv (fun v => G.diagram.strand (legRibbon G ribbonAt a)
                  (legParam G ribbonAt a v)) (μ l))⟩) := by
  set X := originalTrace G ribbonAt h a with hX
  set N := originalFraming G ribbonAt h a with hN
  set j := a.2
  set V : ℝ → ℝ × ℝ × ℝ := fun l => modelVector (Dual.cellVelocity t.toTriangulation
    (orbifoldTet t a.1)
    ⟨G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (G.chart h)
        (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l))
        (deriv (fun v => G.diagram.strand (legRibbon G ribbonAt a)
          (legParam G ribbonAt a v)) l)⟩) with hV
  have hcs : couponAt (couponAt.symm (orbifoldTet t a.1)) = orbifoldTet t a.1 :=
    couponAt.apply_symm_apply _
  have hleg := freeLeg_mem hG h ha hcs
  simp only [legPos] at hleg
  have hin : ∀ r < (1 : ℝ), ∀ l ∈ Icc 0 r,
      G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l) ∈ openCube ∧
      G.chart h (G.diagram.strand (legRibbon G ribbonAt a) (legParam G ribbonAt a l)) ∈
        t.toTriangulation.simplex (orbifoldTet t a.1).1 := fun r hr l hl => by
    have := hleg l ⟨hl.1, hl.2.trans_lt hr⟩
    rw [legParam_eq_before (G := G)]
    exact ⟨this.1, this.2.1⟩
  have hcl : ∀ r ∈ Ioo (0 : ℝ) 1, _ :=
    fun r hr => originalTrace_clauses h hG a ⟨hr.1, hr.2.le⟩ (hin r hr.2)
  -- the depth along the ribbon
  set b : ℝ → ℝ := fun l => (legCoord j (X l)).2.2 with hb
  set b' : ℝ → ℝ := fun l => ((legVector j).symm (V l)).2.2 with hb'
  have hXd : ∀ r < (1 : ℝ), ∀ l ∈ Icc 0 r, HasDerivWithinAt X (V l) (Icc 0 r) l :=
    fun r hr l hl => hasDerivWithinAt_originalTrace h a hr.le (hin r hr) hl
  have hLd : ∀ r < (1 : ℝ), ∀ l ∈ Icc 0 r,
      HasDerivWithinAt (fun v => legCoord j (X v)) ((legVector j).symm (V l)) (Icc 0 r) l :=
    fun r hr l hl => (hasFDerivAt_legCoord j (X l)).comp_hasDerivWithinAt l (hXd r hr l hl)
  have hbd : ∀ r < (1 : ℝ), ∀ l ∈ Icc 0 r, HasDerivWithinAt b (b' l) (Icc 0 r) l :=
    fun r hr l hl => (hLd r hr l hl).snd.snd
  have hb'neg : ∀ l ∈ Ico (0 : ℝ) 1, b' l < 0 := fun l hl => by
    obtain ⟨r, hr, hr1⟩ := exists_between hl.2
    have hr0 : r ∈ Ioo (0 : ℝ) 1 := ⟨hl.1.trans_lt hr, hr1⟩
    have := ((hcl r hr0).2.2.2 l ⟨hl.1, hr.le⟩).2.2.2.2.1
    rwa [(hLd r hr1 l ⟨hl.1, hr.le⟩).derivWithin (uniqueDiffOn_Icc hr0.1 l ⟨hl.1, hr.le⟩)] at this
  have hVc : ∀ r ∈ Ioo (0 : ℝ) 1, ContinuousOn b' (Icc 0 r) := fun r hr => by
    have h1 := ((hcl r hr).1).continuousOn_derivWithin (uniqueDiffOn_Icc hr.1) le_rfl
    exact ((legVector j).symm.continuous.comp_continuousOn (h1.congr fun l hl =>
      ((hXd r hr.2 l hl).derivWithin (uniqueDiffOn_Icc hr.1 l hl)).symm)).snd.snd
  have hbpos : ∀ l ∈ Ico (0 : ℝ) 1, 0 < b l := fun l hl => by
    have := (hleg l hl).2.2.1
    show 0 < DualModel.bary (X l) j
    rw [hX, originalTrace, ← Fin.rev_rev j, bary_modelPoint,
      Dual.bary_cellCoord (hin l hl.2 l ⟨hl.1, le_rfl⟩).2, legParam_eq_before (G := G)]
    exact this
  have hbanti : StrictAntiOn b (Ico 0 1) := fun l₁ h₁ l₂ h₂ hlt => by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 l₂)
      (fun x hx => (hbd l₂ h₂.2 x hx).continuousWithinAt) (fun x hx => ?_)
      ⟨h₁.1, hlt.le⟩ ⟨h₂.1, le_rfl⟩ hlt
    rw [interior_Icc] at hx
    rw [((hbd l₂ h₂.2 x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
    exact hb'neg x ⟨hx.1.le, hx.2.trans h₂.2⟩
  have hb0 : 0 < b 0 := hbpos 0 ⟨le_rfl, zero_lt_one⟩
  -- the germ at the end
  obtain ⟨P, δ, hP, hnear⟩ := exists_germ_at_freeEnd hG h ha
  set s := orbifoldTet t a.1
  have hPs : ∀ w ∈ Icc 0 δ, (P w).1 ∈ t.toTriangulation.simplex s.1 := fun w hw => by
    rcases hw.1.lt_or_eq with h0 | rfl
    · exact Dual.cellInterior_subset s (hP.mem w ⟨h0, hw.2⟩)
    · rw [hP.base]
      exact Dual.cellPoint_mem s _
  set Q : ℝ → ℝ × ℝ × ℝ := fun w => modelPoint (Dual.cellCoord t.toTriangulation s (P w).1)
  set Q' : ℝ → ℝ × ℝ × ℝ := fun w =>
    modelVector (Dual.cellVelocity t.toTriangulation s (Dual.germVelocity P δ w))
  have hQd : ∀ w ∈ Icc 0 δ, HasDerivWithinAt Q (Q' w) (Icc 0 δ) w := fun w hw =>
    (hasFDerivAt_modelPoint _).comp_hasDerivWithinAt w
      (Dual.hasDerivWithinAt_germ t.isOfClass hP.smooth hw hPs)
  have hQ'c : ContinuousOn Q' (Icc 0 δ) := modelVector.continuous.comp_continuousOn
    (Dual.continuousOn_germVelocity t.isOfClass ((Dual.contMDiffOn_proj hP.smooth)) hP.pos hPs)
  have hQC : ContDiffOn ℝ 1 Q (Icc 0 δ) := by
    have hud := uniqueDiffOn_Icc hP.pos
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_derivWithin hud]
    exact ⟨fun w hw => (hQd w hw).differentiableWithinAt, by simp, contDiffOn_zero.2
      (hQ'c.congr fun w hw => (hQd w hw).derivWithin (hud w hw))⟩
  have hQrate : ∀ w ∈ Icc 0 δ, 0 < ((legVector j).symm (Q' w)).2.2 := fun w hw => by
    rw [← rate_revVector_legVector, ContinuousLinearEquiv.apply_symm_apply, revVector_modelVector]
    exact hP.rises w hw
  obtain ⟨g, hgC, hg, hg'⟩ := exists_contDiff_leftInverse (f := fun w => (legCoord j (Q w)).2.2)
    hP.pos (fun w hw => (((hasFDerivAt_legCoord j (Q w)).comp_hasDerivWithinAt w
      (hQd w hw)).snd.snd))
    (((legVector j).symm.continuous.comp_continuousOn hQ'c).snd.snd) hQrate
  have hQ0 : legCoord j (Q 0) = (1 / 3, 1 / 3, 0) := by
    have e : Dual.cellCoord t.toTriangulation s (P 0).1 = Dual.faceCentre j.rev := by
      rw [hP.base, Dual.cellCoord_facePoint]
    show legCoord j (modelPoint _) = _
    rw [e]
    generalize j = j
    fin_cases j <;> norm_num [legCoord, modelPoint, modelVector_apply, Dual.faceCentre, Fin.rev,
      DualModel.bary, DualModel.side, isUpper, outward, Matrix.cons_val_two, Matrix.vecTail,
      Matrix.vecHead]
  have hblim : Tendsto b (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hc : ContinuousWithinAt (fun w => (legCoord j (Q w)).2.2) (Icc 0 δ) 0 :=
      ((contDiff_legCoord j).continuous.continuousAt.comp_continuousWithinAt
        (hQd 0 (left_mem_Icc.2 hP.pos.le)).continuousWithinAt).snd.snd
    obtain ⟨η, hη, hηε⟩ := Metric.continuousWithinAt_iff.1 hc ε hε
    filter_upwards [hnear (min δ (η / 2)) (lt_min hP.pos (half_pos hη))] with l hl
    obtain ⟨w, hw, e⟩ := hl
    have h1 := hηε (x := w) ⟨hw.1.le, hw.2.trans (min_le_left _ _)⟩ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hw.1]
      linarith [hw.2, min_le_right δ (η / 2)])
    rw [hQ0] at h1
    show dist (legCoord j (X l)).2.2 0 < ε
    rw [hX, originalTrace, e]
    exact h1
  -- the parameter of the depth
  set Φ : ℝ → ℝ := fun l => 1 - b l / b 0 with hΦ
  have hΦ0 : Φ 0 = 0 := by simp [hΦ, div_self hb0.ne']
  have hΦmono : StrictMonoOn Φ (Ico 0 1) := fun x hx y hy hxy => by
    have := div_lt_div_of_pos_right (hbanti hx hy hxy) hb0
    simp only [hΦ]
    linarith
  have hΦI : ∀ l ∈ Ico (0 : ℝ) 1, Φ l ∈ Ico (0 : ℝ) 1 := fun l hl =>
    ⟨hΦ0 ▸ hΦmono.monotoneOn ⟨le_rfl, zero_lt_one⟩ hl hl.1, by
      simp only [hΦ]
      linarith [div_pos (hbpos l hl) hb0]⟩
  have hΦsurj : SurjOn Φ (Ico 0 1) (Ico 0 1) := by
    intro y hy
    have ht : Tendsto Φ (𝓝[<] (1 : ℝ)) (𝓝 1) := by
      simpa using (hblim.div_const (b 0)).const_sub 1
    obtain ⟨r, hr, hr'⟩ := ((ht.eventually (eventually_gt_nhds hy.2)).and
      (Ioo_mem_nhdsLT zero_lt_one)).exists
    have hcont : ContinuousOn Φ (Icc 0 r) := continuousOn_const.sub
      (ContinuousOn.div_const (fun x hx => (hbd r hr'.2 x hx).continuousWithinAt) _)
    obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hr'.1.le hcont
      ⟨hΦ0.symm ▸ hy.1, hr.le⟩
    exact ⟨x, ⟨hx.1, hx.2.trans_lt hr'.2⟩, hxy⟩
  set μ : ℝ → ℝ := fun l => if l < 1 then Function.invFunOn Φ (Ico 0 1) l else 1 with hμ
  have hμI : ∀ l ∈ Ico (0 : ℝ) 1, μ l ∈ Ico (0 : ℝ) 1 ∧ Φ (μ l) = l := fun l hl => by
    simp only [hμ, if_pos hl.2]
    exact ⟨hΦsurj.mapsTo_invFunOn hl, hΦsurj.rightInvOn_invFunOn hl⟩
  have hμ1 : μ 1 = 1 := by simp [hμ]
  have hμmono : StrictMonoOn μ (Icc 0 1) := fun x hx y hy hxy => by
    have hx1 : x < 1 := hxy.trans_le hy.2
    rcases hy.2.lt_or_eq with hy1 | rfl
    · refine (hΦmono.lt_iff_lt (hμI x ⟨hx.1, hx1⟩).1 (hμI y ⟨hy.1, hy1⟩).1).1 ?_
      rw [(hμI x ⟨hx.1, hx1⟩).2, (hμI y ⟨hy.1, hy1⟩).2]
      exact hxy
    · rw [hμ1]
      exact (hμI x ⟨hx.1, hx1⟩).1.2
  have hμ0 : μ 0 = 0 := hΦmono.injOn (hμI 0 ⟨le_rfl, zero_lt_one⟩).1 ⟨le_rfl, zero_lt_one⟩
    ((hμI 0 ⟨le_rfl, zero_lt_one⟩).2.trans hΦ0.symm)
  have hbμ : ∀ l ∈ Ico (0 : ℝ) 1, b (μ l) = b 0 * (1 - l) := fun l hl => by
    have := (hμI l hl).2
    simp only [hΦ] at this
    field_simp at this
    linarith
  -- near a parameter short of the end
  have hloc : ∀ l ∈ Ico (0 : ℝ) 1, ∃ r ∈ Ioo (0 : ℝ) 1, ∃ φ : ℝ → ℝ, μ l < r ∧
      ContDiff ℝ 1 φ ∧ (∀ x, 0 < deriv φ x) ∧
      ∀ᶠ x in 𝓝[Icc 0 1] l, x < 1 ∧ μ x = φ x ∧ φ x ∈ Icc 0 r := by
    intro l hl
    obtain ⟨r, hlr, hr1⟩ := exists_between (hμI l hl).1.2
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨(hμI l hl).1.1.trans_lt hlr, hr1⟩
    obtain ⟨g, hgC, hg, hg'⟩ := exists_contDiff_leftInverse (f := fun x => -b x)
      (f' := fun x => -b' x) hr.1 (fun x hx => (hbd r hr1 x hx).neg) (hVc r hr).neg
      fun x hx => neg_pos.2 (hb'neg x ⟨hx.1, hx.2.trans_lt hr1⟩)
    refine ⟨r, hr, fun x => g (b 0 * (x - 1)), hlr, hgC.comp (by fun_prop), fun x => ?_, ?_⟩
    · have : HasDerivAt (fun x => g (b 0 * (x - 1))) (deriv g (b 0 * (x - 1)) * b 0) x := by
        simpa [Function.comp_def] using ((hgC.differentiable one_ne_zero _).hasDerivAt).comp x
          (((hasDerivAt_id x).sub_const 1).const_mul (b 0))
      exact this.deriv ▸ mul_pos (hg' _) hb0
    have hlt : l < Φ r := (hμI l hl).2 ▸ hΦmono (hμI l hl).1 ⟨hr.1.le, hr1⟩ hlr
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hlt)]
      with x hx hxr
    have hxr' : x < Φ r := hxr
    have hx1 : x < 1 := hxr'.trans (hΦI r ⟨hr.1.le, hr1⟩).2
    have hμx := hμI x ⟨hx.1, hx1⟩
    have hxI : μ x ∈ Icc 0 r := ⟨hμx.1.1, ((hΦmono.lt_iff_lt hμx.1 ⟨hr.1.le, hr1⟩).1
      (hμx.2.symm ▸ hxr')).le⟩
    have e : μ x = g (b 0 * (x - 1)) := by
      rw [← hg (μ x) hxI, hbμ x ⟨hx.1, hx1⟩]
      ring_nf
    exact ⟨hx1, e, e ▸ hxI⟩
  set z : ℝ → ℝ × ℝ × ℝ := fun l => if l < 1 then X (μ l) else Q 0 with hz
  have hz1 : z 1 = Q 0 := by simp [hz]
  have hzlt : ∀ l < 1, z l = X (μ l) := fun l hl => by simp [hz, if_pos hl]
  have hμc : ∀ l ∈ Ico (0 : ℝ) 1, ContinuousWithinAt μ (Icc 0 1) l := fun l hl => by
    obtain ⟨r, -, φ, -, hφ, -, hev⟩ := hloc l hl
    exact hφ.continuous.continuousWithinAt.congr_of_eventuallyEq (hev.mono fun x hx => hx.2.1)
      (hev.self_of_nhdsWithin (Ico_subset_Icc_self hl)).2.1
  have hμc1 : Tendsto μ (𝓝[Icc 0 1] (1 : ℝ)) (𝓝 1) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set x := max 0 (1 - ε / 2)
    have hx : x ∈ Ico (0 : ℝ) 1 := ⟨le_max_left _ _, max_lt zero_lt_one (by linarith)⟩
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (hΦI x hx).2)] with y hy hy'
    have hy0 : Φ x < y := hy'
    have hle : μ y ≤ 1 := by
      rcases hy.2.lt_or_eq with h1 | rfl
      · exact (hμI y ⟨hy.1, h1⟩).1.2.le
      · exact hμ1.le
    have hlt : x < μ y := by
      rcases hy.2.lt_or_eq with h1 | rfl
      · exact (hΦmono.lt_iff_lt hx (hμI y ⟨hy.1, h1⟩).1).1 ((hμI y ⟨hy.1, h1⟩).2.symm ▸ hy0)
      · exact hμ1.symm ▸ hx.2
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor <;> linarith [le_max_right 0 (1 - ε / 2)]
  have hud := uniqueDiffOn_Icc (zero_lt_one' ℝ)
  -- the trace near the end
  have hend : ∀ᶠ l in 𝓝[Icc 0 1] (1 : ℝ),
      z l = Q (g (b 0 * (1 - l))) ∧ g (b 0 * (1 - l)) ∈ Icc 0 δ := by
    obtain ⟨r, hr, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hnear δ hP.pos)
    filter_upwards [self_mem_nhdsWithin, hμc1.eventually (eventually_gt_nhds hr)] with l hl hlr
    rcases hl.2.lt_or_eq with h1 | rfl
    · obtain ⟨w, hw, e⟩ := hsub ⟨hlr, (hμI l ⟨hl.1, h1⟩).1.2⟩
      have hXe : X (μ l) = Q w := by rw [hX, originalTrace, e]
      have := hg w ⟨hw.1.le, hw.2⟩
      rw [← hXe] at this
      have e' : g (b 0 * (1 - l)) = w := by
        rw [← hbμ l ⟨hl.1, h1⟩]
        exact this
      rw [hzlt l h1, hXe, e']
      exact ⟨rfl, hw.1.le, hw.2⟩
    · rw [hz1, sub_self, mul_zero]
      have := hg 0 (left_mem_Icc.2 hP.pos.le)
      rw [hQ0] at this
      rw [this]
      exact ⟨rfl, left_mem_Icc.2 hP.pos.le⟩
  have hzC : ContDiffOn ℝ 1 z (Icc 0 1) := fun l hl => by
    rcases hl.2.lt_or_eq with h1 | rfl
    · obtain ⟨r, hr, φ, -, hφ, -, hev⟩ := hloc l ⟨hl.1, h1⟩
      refine ContDiffWithinAt.congr_of_eventuallyEq_of_mem ?_
        (hev.mono fun x hx => (hzlt x hx.1).trans (congrArg X hx.2.1)) hl
      exact (((hcl r hr).1 (φ l) (hev.self_of_nhdsWithin hl).2.2).comp_inter l
        hφ.contDiffWithinAt (s := Icc 0 1)).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (hev.mono fun x hx => hx.2.2))
    · refine ContDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ (hend.mono fun x hx => hx.1) hl
      have hC' : ContDiff ℝ 1 fun x => g (b 0 * (1 - x)) := hgC.comp (by fun_prop)
      exact ((hQC _ (hend.self_of_nhdsWithin hl).2).comp_inter (1 : ℝ)
        hC'.contDiffWithinAt (s := Icc 0 1)).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (hend.mono fun x hx => hx.2))
  have hzb : ∀ l ∈ Icc (0 : ℝ) 1, (legCoord j (z l)).2.2 = b 0 * (1 - l) := fun l hl => by
    rcases hl.2.lt_or_eq with h1 | rfl
    · rw [hzlt l h1]
      exact hbμ l ⟨hl.1, h1⟩
    · rw [hz1, hQ0, sub_self, mul_zero]
  have hvel : ∀ l ∈ Ico (0 : ℝ) 1, ∃ c > (0 : ℝ),
      HasDerivWithinAt z (c • V (μ l)) (Icc 0 1) l := fun l hl => by
    obtain ⟨r, hr, φ, -, hφ, hφ', hev⟩ := hloc l hl
    have hl' := hev.self_of_nhdsWithin (Ico_subset_Icc_self hl)
    refine ⟨deriv φ l, hφ' l, ?_⟩
    rw [hl'.2.1]
    refine HasDerivWithinAt.congr_of_eventuallyEq ?_
      (hev.mono fun x hx => (hzlt x hx.1).trans (congrArg X hx.2.1))
      ((hzlt l hl'.1).trans (congrArg X hl'.2.1))
    have hS : {x | φ x ∈ Icc 0 r} ∈ 𝓝[Icc 0 1] l := hev.mono fun x hx => hx.2.2
    refine (((hXd r hr.2 (φ l) hl'.2.2).scomp l
      ((hφ.differentiable one_ne_zero l).hasDerivAt.hasDerivWithinAt (s := {x | φ x ∈ Icc 0 r}))
      fun x hx => hx)).mono_of_mem_nhdsWithin hS
  refine ⟨z, fun l => N (μ l), μ, ?_, ?_, fun l hl => ?_, hμmono, hμ0, hμ1,
    fun l hl => ⟨(hμI l hl).1, hzlt l hl.2, rfl, ?_⟩⟩
  rotate_left
  · rw [hz1, ← legPoint_legCoord j (Q 0), hQ0, legPoint_barycentre, faceDiffeo_apply]
    exact ((inward_zero_zero j 0).trans (by rw [sub_zero, one_smul])).symm
  · rcases hl.2.lt_or_eq with h1 | rfl
    · exact hμc l ⟨hl.1, h1⟩
    · exact hμc1.trans (by rw [hμ1])
  · obtain ⟨c, hc, hd⟩ := hvel l hl
    exact ⟨c, hc, hd.derivWithin (hud l (Ico_subset_Icc_self hl))⟩
  -- the conditions of a trace
  have hall : ∀ l ∈ Ico (0 : ℝ) 1, ∃ r ∈ Ioo (0 : ℝ) 1, μ l ∈ Icc 0 r := fun l hl => by
    obtain ⟨r, hr, hr1⟩ := exists_between (hμI l hl).1.2
    exact ⟨r, ⟨(hμI l hl).1.1.trans_lt hr, hr1⟩, (hμI l hl).1.1, hr.le⟩
  have hscale : ∀ l ∈ Ico (0 : ℝ) 1, ∃ c > (0 : ℝ), ∃ r ∈ Ioo (0 : ℝ) 1, μ l ∈ Icc 0 r ∧
      derivWithin (fun v => legCoord j (z v)) (Icc 0 1) l =
        c • derivWithin (fun v => legCoord j (X v)) (Icc 0 r) (μ l) := fun l hl => by
    obtain ⟨c, hc, hd⟩ := hvel l hl
    obtain ⟨r, hr, hm⟩ := hall l hl
    refine ⟨c, hc, r, hr, hm, ?_⟩
    have h1 : HasDerivWithinAt (fun v => legCoord j (z v))
        ((legVector j).symm (c • V (μ l))) (Icc 0 1) l :=
      (hasFDerivAt_legCoord j (z l)).comp_hasDerivWithinAt l hd
    rw [h1.derivWithin (hud l (Ico_subset_Icc_self hl)),
      (hLd r hr.2 _ hm).derivWithin (uniqueDiffOn_Icc hr.1 _ hm)]
    exact map_smul _ c (V (μ l))
  have hpos : ∀ l ∈ Ico (0 : ℝ) 1, 0 < DualModel.bary (X (μ l)) j := fun l hl =>
    hbpos _ (hμI l hl).1
  have hdet : ∀ (c : ℝ) (p q r : ℝ × ℝ × ℝ), det3 (c • p) q r = c * det3 p q r := fun c p q r => by
    simp [det3]
    ring
  refine
    { pos := zero_lt_one
      contDiffOn := hzC
      continuousOn_framing := fun l hl => ?_
      mem := fun l hl i => ?_
      start := ?_
      finish := ?_
      quarter := fun l hl => ?_
      approach := fun l hl => ?_
      framed := fun l hl => ?_
      frontUp := ?_
      beside := fun l hl p hp e => ?_ }
  · obtain ⟨r, hr, φ, -, hφ, -, hev⟩ := hloc l hl
    have hl' := hev.self_of_nhdsWithin (Ico_subset_Icc_self hl)
    have h1 : ContinuousWithinAt N (Icc 0 r) (φ l) := (hcl r hr).2.1 _ hl'.2.2
    exact (((h1.comp (hφ.continuous.continuousWithinAt (s := {x | φ x ∈ Icc 0 r}))
      fun x hx => hx).mono_of_mem_nhdsWithin
        (hev.mono fun x hx => hx.2.2 : {x | φ x ∈ Icc 0 r} ∈ 𝓝[Icc 0 1] l)).congr_of_eventuallyEq
          (hev.mono fun x hx => congrArg N hx.2.1) (congrArg N hl'.2.1)).mono Ico_subset_Icc_self
  · rw [hzlt l hl.2]
    obtain ⟨r, hr, hm⟩ := hall l hl
    obtain ⟨-, -, h2, -⟩ := (hcl r hr).2.2.2 _ hm
    by_cases hi : i = j
    · exact hi ▸ hpos l hl
    · exact h2 i hi
  · rw [hzlt 0 zero_lt_one, hμ0]
    exact (hcl (1 / 2) ⟨by norm_num, by norm_num⟩).2.2.1
  · rw [hz1]
    exact congrArg (fun v : ℝ × ℝ × ℝ => v.2.2) hQ0
  · rcases hl.2.lt_or_eq with h1 | rfl
    · rw [hzlt l h1]
      obtain ⟨r, hr, hm⟩ := hall l ⟨hl.1, h1⟩
      exact ((hcl r hr).2.2.2 _ hm).2.2.2.1
    · rw [hz1, hQ0]
      norm_num
  · have h1 : HasDerivWithinAt (fun v => (legCoord j (z v)).2.2) (b 0 * (-1)) (Icc 0 1) l :=
      (((hasDerivAt_id l).const_sub 1).const_mul (b 0)).hasDerivWithinAt.congr
        (fun x hx => hzb x hx) (hzb l hl)
    have h2 : DifferentiableWithinAt ℝ (fun v => legCoord j (z v)) (Icc 0 1) l :=
      ((contDiff_legCoord j).differentiable (by simp) _).comp_differentiableWithinAt l
        ((hzC l hl).differentiableWithinAt one_ne_zero)
    have h3 : HasDerivWithinAt (fun v => (legCoord j (z v)).2.2)
        (derivWithin (fun v => legCoord j (z v)) (Icc 0 1) l).2.2 (Icc 0 1) l :=
      h2.hasDerivWithinAt.snd.snd
    rw [(hud l hl).eq_deriv _ h3 h1]
    linarith
  · obtain ⟨c, hc, r, hr, hm, e⟩ := hscale l hl
    rw [e, hdet, hzlt l hl.2, ← mul_assoc, mul_comm _ c, mul_assoc]
    exact mul_neg_of_pos_of_neg hc (((hcl r hr).2.2.2 _ hm).2.2.2.2.2.2 (hpos l hl)).1
  · obtain ⟨c, hc, r, hr, hm, e⟩ := hscale 0 ⟨le_rfl, zero_lt_one⟩
    rw [e, hdet, ← mul_assoc, mul_comm _ c, mul_assoc]
    exact mul_neg_of_pos_of_neg hc
      ((((hcl r hr).2.2.2 _ hm).2.2.2.2.2.2 (hpos 0 ⟨le_rfl, zero_lt_one⟩)).2 hμ0)
  · rcases hl.2.lt_or_eq with h1 | rfl
    · rw [hzlt l h1] at e
      obtain ⟨r, hr, hm⟩ := hall l ⟨hl.1, h1⟩
      obtain ⟨h0, hp0⟩ := ((hcl r hr).2.2.2 _ hm).2.2.2.2.2.1 p hp e
      refine Or.inl
        ⟨hμmono.injOn ⟨hl.1, h1.le⟩ (left_mem_Icc.2 zero_le_one) (h0.trans hμ0.symm), ?_⟩
      rw [hzlt 0 zero_lt_one, hμ0]
      exact hp0
    · refine Or.inr fun p' hp' => ?_
      obtain ⟨q, hq, rfl⟩ := hp'
      rw [hzb 1 (right_mem_Icc.2 zero_le_one), sub_self, mul_zero]
      exact (originalSquare_spec h hG a.1 hq).1 j

end FieldTheoryResults.Orbifold.Rigidity

end
