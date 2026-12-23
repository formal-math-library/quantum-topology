/-
Charts over a pushed half disc and the collar below it.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.DepthChart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.CollarPlace
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.FoldPlane
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.FoldRegion
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Folded half discs

A half disc at the boundary, pushed by the embedding of a model, is continued below the line of
depth `1` into the collar: near the line the coordinates bend into depth and place, and a little
away from it they are depth and place.

## Main definitions

* `DefectTQFT.FRS.IsFold P W R rb τ θ ε Ψ`: such charts.

## Main results

* `DefectTQFT.FRS.exists_isFold`: they exist in every thin band.
-/

open CategoryTheory MonoidalCategory Set Filter Metric Function
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane Disc upper)

/-- The point of the plane with the two coordinates. -/
def pairPoint : ℝ × ℝ →L[ℝ] Plane :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (!₂[1, 0] : Plane) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (!₂[0, 1] : Plane)

/-- The two coordinates of a point of the plane. -/
def pointPair : Plane →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj (0 : Fin 2)).prod (EuclideanSpace.proj (1 : Fin 2))

theorem pairPoint_apply (p : ℝ × ℝ) : pairPoint p = !₂[p.1, p.2] := by
  ext i
  fin_cases i <;> simp [pairPoint]

theorem pointPair_apply (z : Plane) : pointPair z = (z 0, z 1) := rfl

theorem pairPoint_pointPair (z : Plane) : pairPoint (pointPair z) = z := by
  ext i
  fin_cases i <;> simp [pointPair_apply, pairPoint_apply]

theorem pointPair_pairPoint (p : ℝ × ℝ) : pointPair (pairPoint p) = p := by
  simp [pointPair_apply, pairPoint_apply]

/-- A map smooth on a half disc at the line agrees on a smaller one with a smooth map of the
plane. -/
theorem exists_contDiff_eqOn_halfDisc {H : Plane → ℝ × ℝ} {c : Plane} {R R' : ℝ} (h : R < R')
    (hH : ContDiffOn ℝ ∞ H (closedBall c R' ∩ upper)) :
    ∃ H₁ : Plane → ℝ × ℝ, ContDiff ℝ ∞ H₁ ∧ EqOn H₁ H (closedBall c R ∩ upper) := by
  obtain ⟨H₁, h₁, h₂⟩ := SeeleyExtension.exists_contMDiff_eqOn_of_local (I := 𝓘(ℝ, Plane))
    (isClosed_closedBall.inter Net.isClosed_upper) (f := H) fun x hx => by
      obtain ⟨g, O, hO, hxO, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
        (EuclideanSpace.proj (0 : Fin 2)) (e := EuclideanSpace.single 0 1) (by simp) (a := 0)
        (f := H) (U := ball c R') (hH.mono fun y hy => ⟨ball_subset_closedBall hy.1, hy.2⟩)
        (isOpen_ball.mem_nhds (closedBall_subset_ball h hx.1))
      exact ⟨O, hO.mem_nhds hxO, g, contMDiffOn_iff_contDiffOn.2 hg,
        fun y hy => hgf y hy.1 hy.2.2⟩
  exact ⟨H₁, contMDiff_iff_contDiff.1 h₁, h₂⟩

/-- Smooth maps of pairs which agree on one side of the line have one differential on it. -/
theorem fderiv_eq_of_eqOn_side {g h : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ} (hg : DifferentiableAt ℝ g p)
    (hh : DifferentiableAt ℝ h p) (hp : p.1 = 0) (he : ∀ q : ℝ × ℝ, 0 ≤ q.1 → g q = h q) :
    fderiv ℝ g p = fderiv ℝ h p := by
  have hu : UniqueDiffWithinAt ℝ (Ici (0 : ℝ) ×ˢ (univ : Set ℝ)) p :=
    ((uniqueDiffOn_Ici 0).prod uniqueDiffOn_univ) p ⟨hp.ge, trivial⟩
  refine hu.eq hg.hasFDerivAt.hasFDerivWithinAt
    (hh.hasFDerivAt.hasFDerivWithinAt.congr (fun q hq => he q hq.1) (he p hp.ge))

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}

/-- A chart over the pushed half disc and the collar below it down to the depth `1 / 2`. -/
structure IsFold (P : Model D) (W : Disc X.carrier) (R rb τ θ ε : ℝ) (Ψ : Plane → X.carrier) :
    Prop where
  drawing : IsDrawingMap Ψ (foldDomain W.centre R τ)
  mapsTo_interior : MapsTo Ψ (foldDomain W.centre R τ) ((𝓡∂ 2).interior X.carrier)
  above : ∀ z ∈ foldDomain W.centre R τ, 0 ≤ z 0 → Ψ z = P.push (W.coord.symm z)
  /-- Below the line one is in the collar, nearly over the same place. -/
  below : ∀ z ∈ foldDomain W.centre R τ, z 0 < 0 → P.depth (Ψ z) ∈ Ioo (1 / 2 : ℝ) 1 ∧
    ∃ w : Plane, w 0 = 0 ∧ |w 1 - z 1| ≤ ε ∧ P.proj (Ψ z) = W.coord.symm w
  /-- Away from the line the coordinates are depth and place. -/
  straight : ∀ z ∈ foldDomain W.centre R τ, z 0 ≤ -(θ * τ) →
    P.depth (Ψ z) = 1 + z 0 / (2 * τ) ∧ P.proj (Ψ z) = W.coord.symm !₂[0, z 1]
  shallow : ∀ z ∈ foldDomain W.centre R τ, z 0 < 0 → -(θ * τ) < z 0 →
    1 - θ / 2 < P.depth (Ψ z)
  mem : ∀ x, P.depth x ∈ Ioo (1 / 2 : ℝ) 1 → ∀ w : Plane, w 0 = 0 →
    |w 1 - W.centre 1| ≤ rb → P.proj x = W.coord.symm w → x ∈ Ψ '' foldDomain W.centre R τ
  /-- Across the line the depth increases. -/
  rises : ∀ z ∈ foldDomain W.centre R τ, z 0 = 0 →
    0 < fderiv ℝ (P.depth ∘ Ψ) z (EuclideanSpace.single 0 1)

/-- **Folded half discs exist.** -/
theorem exists_isFold (P : Model D) (W : Disc X.carrier) (hW : W.centre 0 = 0) {R R' : ℝ}
    (hR : 0 < R) (hRR' : R < R') (ht : closedBall W.centre R' ∩ upper ⊆ W.coord.target) :
    ∃ τ₁ > 0, ∀ τ ∈ Ioo 0 τ₁, ∀ θ ∈ Ioo (0 : ℝ) 1, ∀ rb ε : ℝ, 0 < rb → 0 < ε →
      rb + ε + τ < R → ∃ Ψ, IsFold P W R rb τ θ ε Ψ := by
  classical
  set c := W.centre
  set R₂ := (R + R') / 2 with hR₂
  have hR₂' : R₂ < R' := by linarith
  have hR₂R : R < R₂ := by linarith
  let W' : Disc X.carrier :=
    ⟨W.chart, W.chart_mem, W.centre, W.centre_mem, R', by linarith, ht, Or.inl hW⟩
  set C₂ : Set Plane := closedBall c R₂ ∩ upper with hC₂
  set f : Plane → X.carrier := P.push ∘ W.coord.symm with hf
  have hf₂ : IsDrawingMap f C₂ := isDrawingMap_halfDisc P.contMDiff_push P.injective_push
    P.injective_mfderiv_push (W := W') (by linarith) hR₂'.le
  have hf' : IsDrawingMap f (closedBall c R' ∩ upper) := isDrawingMap_halfDisc P.contMDiff_push
    P.injective_push P.injective_mfderiv_push (W := W') (by linarith) le_rfl
  -- the boundary points of the line
  set J : Set Plane := closedBall c R' ∩ {z | z 0 = 0} with hJ
  have hJu : J ⊆ closedBall c R' ∩ upper := fun z hz => ⟨hz.1, le_of_eq hz.2.symm⟩
  have hJt : J ⊆ W.coord.target := fun z hz => ht (hJu hz)
  set S : Set X.carrier := W.coord.symm '' J with hS
  have hSc : IsClosed S := (((isCompact_closedBall c R').inter_right (isClosed_eq
    (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const)).image_of_continuousOn
    (W.chart.continuousOn_extend_symm.mono hJt)).isClosed
  have hsrc : ∀ z ∈ W.coord.target, W.coord.symm z ∈ W.chart.source := fun z hz =>
    W.coord_source ▸ W.coord.map_target hz
  have hSφ : S ⊆ W.chart.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact hsrc z (hJt hz)
  have hbdy : ∀ z ∈ J, W.coord.symm z ∈ (𝓡∂ 2).boundary X.carrier := fun z hz =>
    (Net.isBoundaryPoint_iff_zero W.chart (hsrc z (hJt hz))).2 (by
      show W.coord (W.coord.symm z) 0 = 0
      rw [W.coord.right_inv (hJt hz)]
      exact hz.2)
  obtain ⟨G, hG, hGS⟩ := exists_collarPlace P.isCollar W.chart_mem hSc hSφ
  set F : X.carrier → ℝ × ℝ := fun x => (P.depth x - 1, G x) with hF
  have hFs : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ F :=
    (P.isCollar.1.contMDiff.sub contMDiff_const).prodMk_space hG
  have hFd : ∀ x, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) F x := fun x =>
    hFs.mdifferentiableAt (by simp)
  have hFJ : ∀ z ∈ J, F (f z) = pointPair z := fun z hz => by
    obtain ⟨h1, h2⟩ := P.push_boundary _ (hbdy z hz)
    refine Prod.ext ?_ ?_
    · show P.depth (P.push (W.coord.symm z)) - 1 = z 0
      rw [h1, sub_self]
      exact hz.2.symm
    · show G (P.push (W.coord.symm z)) = z 1
      rw [hGS _ h1.le (h2.symm ▸ mem_image_of_mem _ hz), h2]
      show W.coord (W.coord.symm z) 1 = z 1
      rw [W.coord.right_inv (hJt hz)]
  obtain ⟨H, hH, hHf⟩ := exists_contDiff_eqOn_halfDisc hR₂'
    (contMDiffOn_iff_contDiffOn.1 (hFs.comp_contMDiffOn hf'.smooth))
  set h₀ : ℝ × ℝ → ℝ × ℝ := H ∘ pairPoint with hh₀
  have hh₀s : ContDiff ℝ ∞ h₀ := hH.comp pairPoint.contDiff
  have hline : ∀ v, |v - c 1| ≤ R₂ → pairPoint (0, v) ∈ C₂ ∧ pairPoint (0, v) ∈ J := fun v hv => by
    have hd : dist (pairPoint (0, v)) c = |v - c 1| := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [pairPoint_apply, hW, Real.sqrt_sq_eq_abs]
    refine ⟨⟨mem_closedBall.2 (hd.trans_le hv), ?_⟩,
      ⟨mem_closedBall.2 (hd.trans_le (hv.trans hR₂'.le)), ?_⟩⟩
    · simp [upper, pairPoint_apply]
    · simp [pairPoint_apply]
  have hh₀l : ∀ v, |v - c 1| ≤ R₂ → h₀ (0, v) = (0, v) := fun v hv => by
    show H (pairPoint (0, v)) = (0, v)
    rw [hHf (hline v hv).1]
    exact (hFJ _ (hline v hv).2).trans (pointPair_pairPoint _)
  have hd0 : ∀ v, HasDerivAt (fun u : ℝ => (u, v)) ((1 : ℝ), (0 : ℝ)) 0 := fun v =>
    (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 v)
  -- the depth increases across the line
  have hpos : ∀ v, |v - c 1| ≤ R → 0 < fderiv ℝ (fun p => (h₀ p).1) (0, v) (1, 0) := by
    intro v hv
    set z := pairPoint (0, v) with hz
    obtain ⟨hzC, hzJ⟩ := hline v (hv.trans hR₂R.le)
    have hz0 : z 0 = 0 := hzJ.2
    have ha : HasDerivAt (fun u => (h₀ (u, v)).1) (fderiv ℝ (fun p => (h₀ p).1) (0, v) (1, 0)) 0 :=
      ((contDiff_fst.comp hh₀s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 (hd0 v)
    have hge : 0 ≤ fderiv ℝ (fun p => (h₀ p).1) (0, v) (1, 0) := by
      refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope_zero.1 ha).mono_left
        (nhdsGT_le_nhdsNE 0)) ?_
      have hcont : ContinuousAt (fun u => pairPoint (u, v)) 0 :=
        (pairPoint.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
      have hball : ball c R₂ ∈ 𝓝 (pairPoint (0, v)) := isOpen_ball.mem_nhds
        (mem_ball.2 ((le_of_eq (by
          rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
          simp [pairPoint_apply, hW, Real.sqrt_sq_eq_abs])).trans_lt (hv.trans_lt hR₂R)))
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (hcont.preimage_mem_nhds hball)] with u hu hub
      have hu0 : (0 : ℝ) < u := hu
      have hmem : pairPoint (u, v) ∈ C₂ :=
        ⟨ball_subset_closedBall hub, by simp [upper, pairPoint_apply, hu0.le]⟩
      have hle : 0 ≤ (h₀ (u, v)).1 := by
        show 0 ≤ (H (pairPoint (u, v))).1
        rw [hHf hmem]
        exact sub_nonneg.2 (P.one_le_depth_push _)
      simp only [zero_add, hh₀l v (hv.trans hR₂R.le), sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hu0.le) hle
    refine lt_of_le_of_ne hge fun h0 => ?_
    -- else the differential of the depth vanishes
    have hu : UniqueDiffWithinAt ℝ C₂ z := hf₂.uniqueDiffOn z hzC
    set L := drawDeriv f C₂ z with hL
    have h1 : HasMFDerivWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ × ℝ) (F ∘ f) C₂ z
        ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) F (f z)).comp L) :=
      (hFd _).hasMFDerivAt.comp_hasMFDerivWithinAt z (hf₂.hasMFDerivWithinAt hzC)
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ × ℝ) H C₂ z (fderiv ℝ H z) :=
      (hH.differentiable (by simp) z).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
    have he := hu.uniqueMDiffWithinAt.eq
      (h1.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun y hy => hHf hy) (hHf hzC)) h2
    have hF1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (f z)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) F (f z))) := by
      have := (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := F (f z))).add_const
        1).hasMFDerivAt.comp (f z) (hFd (f z)).hasMFDerivAt
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      simp [hF]
    refine P.isCollar.mfderiv_ne_zero (x := f z) (le_of_eq (P.push_boundary _ (hbdy z hzJ)).1) ?_
    rw [hF1.mfderiv]
    have hsurj : Surjective L :=
      (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 (hf₂.injective_drawDeriv hzC)
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨w', rfl⟩ := hsurj w
    show ((mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) F (f z)).comp L w').1 = 0
    refine (congrArg Prod.fst (DFunLike.congr_fun he w')).trans ?_
    rw [← pairPoint_pointPair w']
    have hz' : fderiv ℝ (fun p => (h₀ p).1) (0, v) =
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ H z)).comp pairPoint :=
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := H z)).comp (pairPoint (0, v))
        (hH.differentiable (by simp) (pairPoint (0, v))).hasFDerivAt).comp (0, v)
          (pairPoint.hasFDerivAt (x := (0, v)))).fderiv
    show ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ H z)).comp pairPoint)
      (pointPair w') : ℝ) = 0
    rw [← hz']
    have hvz : HasDerivAt (fun t => (h₀ ((0 : ℝ), t)).1)
        (fderiv ℝ (fun p => (h₀ p).1) (0, v) (0, 1)) v :=
      ((contDiff_fst.comp hh₀s).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt v
        ((hasDerivAt_const v (0 : ℝ)).prodMk (hasDerivAt_id v))
    have h3 : fderiv ℝ (fun p => (h₀ p).1) (0, v) (0, 1) = 0 := by
      refine hvz.unique ((hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq ?_)
      filter_upwards [Ioo_mem_nhds (show c 1 - R₂ < v by linarith [(abs_le.1 hv).1])
        (show v < c 1 + R₂ by linarith [(abs_le.1 hv).2])] with t ht'
      simp [hh₀l t (abs_le.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩)]
    have hdec : pointPair w' = (pointPair w').1 • ((1, 0) : ℝ × ℝ) +
        (pointPair w').2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
    rw [hdec, map_add, map_smul, map_smul, h3, ← h0, smul_zero, smul_zero, add_zero]
  obtain ⟨τ₁, hτ₁, hplane⟩ := exists_foldPlane (a₀ := fun p => (h₀ p).1) (b₀ := fun p => (h₀ p).2)
    (contDiff_fst.comp hh₀s) (contDiff_snd.comp hh₀s) (c := c 1) hR hR₂R
    (fun v hv => by simp [hh₀l v hv]) (fun v hv => by simp [hh₀l v hv]) hpos
  refine ⟨τ₁, hτ₁, fun τ hτ θ hθ rb ε₀ hrb hε₀ hrbR => ?_⟩
  set ε := min ε₀ (R₂ - R) with hεdef
  have hε : 0 < ε := lt_min hε₀ (by linarith)
  have hεle : ε ≤ ε₀ := min_le_left _ _
  obtain ⟨g, hgs, hgu, hgd, hginj, hgS, hgcov⟩ :=
    hplane τ hτ θ hθ rb ε hrb hε (by linarith [hτ.1])
  set dom := foldDomain c R τ with hdom
  have hdomo : IsOpen dom := isOpen_foldDomain c R τ
  set B : Set (ℝ × ℝ) := Icc (-τ) 0 ×ˢ Icc (c 1 - R) (c 1 + R) with hB
  have hκ : ∀ z ∈ dom, z 0 ≤ 0 → pointPair z ∈ B := fun z hz h0 => by
    obtain ⟨h1, h2⟩ := foldDomain_subset hW hz
    obtain ⟨h3, h4⟩ := abs_lt.1 h2
    exact ⟨⟨h1.1.le, h0⟩, by show c 1 - R ≤ z 1; linarith, by show z 1 ≤ c 1 + R; linarith⟩
  have hC : ∀ z ∈ dom, 0 ≤ z 0 → z ∈ C₂ := fun z hz h0 =>
    ⟨(closedBall_subset_closedBall hR₂R.le) (ball_subset_closedBall hz.1), h0⟩
  set T : Set X.carrier := {x | P.depth x ≤ 1} with hT
  have : Nonempty X.carrier := ⟨W.centrePt⟩
  set Ψ : Plane → X.carrier := fun z => if 0 ≤ z 0 then f z else
    invFunOn (fun x => (P.proj x, P.depth x)) T
      (W.coord.symm (pairPoint (0, (g (pointPair z)).2)), 1 + (g (pointPair z)).1) with hΨ
  have hbelow : ∀ z ∈ dom, z 0 < 0 →
      P.depth (Ψ z) = 1 + (g (pointPair z)).1 ∧
      P.proj (Ψ z) = W.coord.symm (pairPoint (0, (g (pointPair z)).2)) ∧
      P.depth (Ψ z) ∈ Ioo (1 / 2 : ℝ) 1 ∧
      |(g (pointPair z)).2 - c 1| ≤ R₂ := fun z hz h0 => by
    obtain ⟨hb, ha1, ha2, -, -⟩ := hgS _ (hκ z hz h0.le)
    have ha1 := ha1 h0
    have ha2 := ha2 (show -τ < (pointPair z).1 from (foldDomain_subset hW hz).1.1)
    have hb' : |(g (pointPair z)).2 - c 1| ≤ R₂ := by
      have hB' := (foldDomain_subset hW hz).2
      calc |(g (pointPair z)).2 - c 1| ≤ |(g (pointPair z)).2 - z 1| + |z 1 - c 1| :=
            abs_sub_le _ _ _
        _ ≤ ε + R := add_le_add hb hB'.le
        _ ≤ R₂ := by linarith [min_le_right ε₀ (R₂ - R)]
    have hmem : ∃ x ∈ T, (P.proj x, P.depth x) =
        (W.coord.symm (pairPoint (0, (g (pointPair z)).2)), 1 + (g (pointPair z)).1) :=
      P.isCollar.2.2.2.2.surjOn ⟨hbdy _ (hline _ hb').2, by linarith, by linarith⟩
    have he := invFunOn_eq (f := fun x => (P.proj x, P.depth x)) hmem
    have hΨz : Ψ z = invFunOn (fun x => (P.proj x, P.depth x)) T
        (W.coord.symm (pairPoint (0, (g (pointPair z)).2)), 1 + (g (pointPair z)).1) :=
      if_neg (not_le.2 h0)
    rw [← hΨz] at he
    have h1 : P.depth (Ψ z) = 1 + (g (pointPair z)).1 := congrArg Prod.snd he
    exact ⟨h1, congrArg Prod.fst he, ⟨by linarith, by linarith⟩, hb'⟩
  have habove : ∀ z ∈ dom, 0 ≤ z 0 → Ψ z = f z := fun z _ h0 => if_pos h0
  have hFΨ : ∀ z ∈ dom, F (Ψ z) = g (pointPair z) := fun z hz => by
    rcases lt_or_ge (z 0) 0 with h0 | h0
    · obtain ⟨h1, h2, h3, h4⟩ := hbelow z hz h0
      refine Prod.ext ?_ ?_
      · show P.depth (Ψ z) - 1 = _
        rw [h1]
        ring
      · show G (Ψ z) = _
        rw [hGS _ h3.2.le (h2 ▸ mem_image_of_mem _ (hline _ h4).2), h2]
        show W.coord (W.coord.symm _) 1 = _
        rw [W.coord.right_inv (hJt (hline _ h4).2)]
        simp [pairPoint_apply]
    · rw [habove z hz h0, hgu _ h0]
      exact ((hHf (hC z hz h0)).symm.trans (congrArg H (pairPoint_pointPair z).symm)).trans
        (Prod.ext rfl rfl)
  -- the depth
  have hdepth : ∀ z ∈ dom, P.depth (Ψ z) = 1 + (g (pointPair z)).1 := fun z hz => by
    have h : P.depth (Ψ z) - 1 = _ := congrArg Prod.fst (hFΨ z hz)
    linarith
  have hint : ∀ z ∈ dom, Ψ z ∈ (𝓡∂ 2).interior X.carrier := fun z hz => by
    rw [← ModelWithCorners.compl_boundary]
    intro hb
    have h := (P.isCollar.1.eq_zero_iff _).2 hb
    rcases lt_or_ge (z 0) 0 with h0 | h0
    · linarith [(hbelow z hz h0).2.2.1.1]
    · rw [habove z hz h0] at h
      linarith [P.one_le_depth_push (W.coord.symm z), (show P.depth (f z) = 0 from h),
        (show P.depth (f z) = P.depth (P.push (W.coord.symm z)) from rfl)]
  -- at the line and below it depth and place are coordinates
  have hbij : ∀ z ∈ dom, z 0 ≤ 0 →
      Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) F (Ψ z)) := fun z hz h0 => by
    have hdim : Module.finrank ℝ Plane = Module.finrank ℝ (ℝ × ℝ) := by simp
    set M : Plane →L[ℝ] ℝ × ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) F (Ψ z) with hM
    suffices h : Injective M ∨ Surjective M by
      have hiff := LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
        (f := M.toLinearMap)
      exact h.elim (fun hi => ⟨hi, hiff.1 hi⟩) fun hs => ⟨hiff.2 hs, hs⟩
    rcases lt_or_eq_of_le h0 with h0 | h0
    · obtain ⟨h1, h2, h3, h4⟩ := hbelow z hz h0
      refine Or.inl ?_
      have hw := (hline _ h4).2
      have hwball : pairPoint (0, (g (pointPair z)).2) ∈ ball c R' :=
        closedBall_subset_ball hR₂' (hline _ h4).1.1
      refine injective_mfderiv_depth_place P.isCollar W.chart_mem h3.2.le (by linarith [h3.1])
        (h2 ▸ hsrc _ (hJt hw)) (G := G) ?_
      have hn : W.chart.source ∩ W.coord ⁻¹' ball c R' ∈ 𝓝 (P.proj (Ψ z)) := by
        rw [h2]
        refine inter_mem (W.chart.open_source.mem_nhds (hsrc _ (hJt hw))) ?_
        refine ((W.chart.contMDiffAt_extend W.chart_mem (hsrc _ (hJt hw))).continuousAt
          |>.preimage_mem_nhds (isOpen_ball.mem_nhds ?_))
        show W.coord (W.coord.symm _) ∈ ball c R'
        rw [W.coord.right_inv (hJt hw)]
        exact hwball
      filter_upwards [(P.continuousAt_proj h3.2.le).preimage_mem_nhds hn, P.continuous_depth.continuousAt.preimage_mem_nhds
        (Iio_mem_nhds h3.2)] with y hy hy1
      refine hGS y (le_of_lt hy1) ⟨W.coord (P.proj y), ⟨ball_subset_closedBall hy.2, ?_⟩,
        W.coord.left_inv (by rw [W.coord_source]; exact hy.1)⟩
      exact (Net.isBoundaryPoint_iff_zero W.chart hy.1).1 (P.proj_mem_boundary (le_of_lt hy1))
    · refine Or.inr ?_
      have hzC := hC z hz h0.ge
      rw [habove z hz h0.ge] at hM
      have h1 : HasMFDerivWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ × ℝ) (F ∘ f) C₂ z
          (M.comp (drawDeriv f C₂ z)) := by
        rw [hM]
        exact (hFd _).hasMFDerivAt.comp_hasMFDerivWithinAt z (hf₂.hasMFDerivWithinAt hzC)
      have h2 : HasMFDerivWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ × ℝ) H C₂ z (fderiv ℝ H z) :=
        (hH.differentiable (by simp) z).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
      have he := (hf₂.uniqueDiffOn z hzC).uniqueMDiffWithinAt.eq
        (h1.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun y hy => hHf hy) (hHf hzC)) h2
      have hgz := hgd _ (hκ z hz h0.le)
      rw [fderiv_eq_of_eqOn_side (hgs.differentiable (by simp) _)
        (hh₀s.differentiable (by simp) _) (show (pointPair z).1 = 0 from h0)
        fun q hq => (hgu q hq).trans (Prod.ext rfl rfl)] at hgz
      have hfd : fderiv ℝ h₀ (pointPair z) = (fderiv ℝ H z).comp pairPoint := by
        rw [hh₀, fderiv_comp _ (hH.differentiable (by simp) _) pairPoint.differentiableAt,
          pairPoint.fderiv, pairPoint_pointPair]
      rw [hfd] at hgz
      have hs := (LinearMap.injective_iff_surjective
        (f := ((fderiv ℝ H z).comp pairPoint).toLinearMap)).1 hgz
      intro p
      obtain ⟨q, hq⟩ := hs p
      refine ⟨drawDeriv f C₂ z (pairPoint q), ?_⟩
      exact (DFunLike.congr_fun he (pairPoint q)).trans hq
  have hinjT : InjOn (fun x => (P.proj x, P.depth x)) T := P.isCollar.2.2.2.2.injOn
  have hΨinj : InjOn Ψ dom := fun z hz z' hz' e => by
    have hdz := congrArg P.depth e
    rcases lt_or_ge (z 0) 0 with h0 | h0 <;> rcases lt_or_ge (z' 0) 0 with h0' | h0'
    · have hg' := congrArg F e
      rw [hFΨ z hz, hFΨ z' hz'] at hg'
      rw [← pairPoint_pointPair z, hginj (hκ z hz h0.le) (hκ z' hz' h0'.le) hg',
        pairPoint_pointPair]
    · rw [habove z' hz' h0'] at hdz
      linarith [(hbelow z hz h0).2.2.1.2, P.one_le_depth_push (W.coord.symm z'),
        (show P.depth (f z') = P.depth (P.push (W.coord.symm z')) from rfl)]
    · rw [habove z hz h0] at hdz
      linarith [(hbelow z' hz' h0').2.2.1.2, P.one_le_depth_push (W.coord.symm z),
        (show P.depth (f z) = P.depth (P.push (W.coord.symm z)) from rfl)]
    · rw [habove z hz h0, habove z' hz' h0'] at e
      exact hf₂.injOn (hC z hz h0) (hC z' hz' h0') e
  have hC' : ∀ z ∈ dom, 0 < z 0 → C₂ ∈ 𝓝 z := fun z hz h0 =>
    inter_mem (mem_of_superset (hdomo.mem_nhds hz) fun y hy =>
      closedBall_subset_closedBall hR₂R.le (ball_subset_closedBall hy.1))
      (mem_of_superset ((EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.preimage_mem_nhds
        (Ioi_mem_nhds h0)) fun y hy => le_of_lt (show (0 : ℝ) < y 0 from hy))
  have hΨf : ∀ z ∈ dom, 0 < z 0 → Ψ =ᶠ[𝓝 z] f := fun z hz h0 => by
    filter_upwards [hC' z hz h0] with y hy
    exact if_pos hy.2
  have hΨs : ContMDiffOn 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Ψ dom := fun z hz => by
    refine ContMDiffAt.contMDiffWithinAt ?_
    rcases lt_or_ge 0 (z 0) with h0 | h0
    · exact ((hf₂.smooth z (hC z hz h0.le)).contMDiffAt (hC' z hz h0)).congr_of_eventuallyEq
        (hΨf z hz h0)
    obtain ⟨e, hxe, heq⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv
      (I := 𝓡∂ 2) (J := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) (by simp) (hint z hz)
      (Eventually.of_forall fun y => hFs y) (hbij z hz h0)
    have hgt : g (pointPair z) ∈ e.target := by
      rw [← hFΨ z hz, heq hxe]
      exact e.map_source hxe
    have hsym : e.symm (g (pointPair z)) = Ψ z := by
      rw [← hFΨ z hz, heq hxe]
      exact e.left_inv hxe
    have hcomp : ContMDiffAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ (fun y => e.symm (g (pointPair y))) z :=
      ((e.contMDiffOn_invFun _ hgt).contMDiffAt (e.open_target.mem_nhds hgt)).comp z
        (hgs.comp pointPair.contDiff).contMDiff.contMDiffAt
    refine hcomp.congr_of_eventuallyEq ?_
    have hfc : ∀ᶠ y in 𝓝 z, 0 ≤ y 0 → f y ∈ e.source := by
      rcases lt_or_eq_of_le h0 with h0 | h0
      · filter_upwards [(EuclideanSpace.proj (0 : Fin 2)).continuous.continuousAt.preimage_mem_nhds
          (Iio_mem_nhds h0)] with y hy hy0
        exact absurd hy0 (not_le.2 hy)
      · have h1 := (hf₂.smooth z (hC z hz h0.ge)).continuousWithinAt.preimage_mem_nhdsWithin
          (e.open_source.mem_nhds (habove z hz h0.ge ▸ hxe))
        obtain ⟨O, hOo, hzO, hO⟩ := mem_nhdsWithin.1 h1
        filter_upwards [hOo.mem_nhds hzO, hdomo.mem_nhds hz] with y hy hyd hy0
        exact hO ⟨hy, hC y hyd hy0⟩
    have hsc : ContinuousAt (fun y => e.symm (g (pointPair y))) z := hcomp.continuousAt
    have hpx : P.depth (Ψ z) ≤ 1 := by
      rcases lt_or_eq_of_le h0 with h | h
      · exact (hbelow z hz h).2.2.1.2.le
      · rw [habove z hz h.ge]
        exact ((P.push_boundary _ (hbdy z ⟨closedBall_subset_closedBall hR₂'.le
          (hC z hz h.ge).1, h⟩)).1).le
    have hpz : W.chart.source ∩ W.coord ⁻¹' ball c R' ∈ 𝓝 (P.proj (Ψ z)) := by
      obtain ⟨w, hw, hwR, hwp⟩ : ∃ w ∈ J, w ∈ ball c R' ∧ P.proj (Ψ z) = W.coord.symm w := by
        rcases lt_or_eq_of_le h0 with h | h
        · obtain ⟨-, h2, -, h4⟩ := hbelow z hz h
          exact ⟨_, (hline _ h4).2, closedBall_subset_ball hR₂' (hline _ h4).1.1, h2⟩
        · have hzJ : z ∈ J := ⟨closedBall_subset_closedBall hR₂'.le (hC z hz h.ge).1, h⟩
          refine ⟨z, hzJ, closedBall_subset_ball hR₂' (hC z hz h.ge).1, ?_⟩
          rw [habove z hz h.ge]
          exact (P.push_boundary _ (hbdy z hzJ)).2
      rw [hwp]
      refine inter_mem (W.chart.open_source.mem_nhds (hsrc _ (hJt hw)))
        ((W.chart.contMDiffAt_extend W.chart_mem (hsrc _ (hJt hw))).continuousAt
          |>.preimage_mem_nhds (isOpen_ball.mem_nhds ?_))
      show W.coord (W.coord.symm _) ∈ ball c R'
      rw [W.coord.right_inv (hJt hw)]
      exact hwR
    filter_upwards [hdomo.mem_nhds hz, hfc,
      ((hgs.continuous.comp pointPair.continuous).continuousAt).preimage_mem_nhds
        (e.open_target.mem_nhds hgt),
      hsc.preimage_mem_nhds (hsym.symm ▸ ((P.continuousAt_proj hpx).preimage_mem_nhds hpz))]
      with y hyd hyf hyt hyp
    rcases lt_or_ge (y 0) 0 with hy0 | hy0
    · obtain ⟨h1, h2, h3, h4⟩ := hbelow y hyd hy0
      set x := e.symm (g (pointPair y)) with hx
      have hFx : F x = g (pointPair y) := (heq (e.map_target hyt)).trans (e.right_inv hyt)
      have hx1 : P.depth x = 1 + (g (pointPair y)).1 := by
        have h : P.depth x - 1 = _ := congrArg Prod.fst hFx
        linarith
      refine hinjT h3.2.le (show x ∈ T from (show P.depth x ≤ 1 by linarith [h3.2])) ?_
      refine Prod.ext ?_ (h1.trans hx1.symm)
      show P.proj (Ψ y) = P.proj x
      have hxs : P.proj x ∈ W.chart.source := hyp.1
      have hx0 : W.coord (P.proj x) 0 = 0 := (Net.isBoundaryPoint_iff_zero W.chart hxs).1
        (P.proj_mem_boundary (by linarith [h3.2]))
      have hxS : P.proj x ∈ S := ⟨_, ⟨ball_subset_closedBall hyp.2, hx0⟩,
        W.coord.left_inv (by rw [W.coord_source]; exact hxs)⟩
      have hG' : G x = (g (pointPair y)).2 := congrArg Prod.snd hFx
      rw [hGS x (by linarith [h3.2]) hxS] at hG'
      rw [h2, show pairPoint (0, (g (pointPair y)).2) = W.coord (P.proj x) by
        ext i
        fin_cases i
        · simpa [pairPoint_apply] using hx0.symm
        · show pairPoint (0, (g (pointPair y)).2) 1 = W.coord (P.proj x) 1
          rw [show pairPoint (0, (g (pointPair y)).2) 1 = (g (pointPair y)).2 by simp [pairPoint_apply]]
          exact hG'.symm]
      exact W.coord.left_inv (by rw [W.coord_source]; exact hxs)
    · show Ψ y = e.symm (g (pointPair y))
      rw [← hFΨ y hyd, habove y hyd hy0, heq (hyf hy0)]
      exact (e.left_inv (hyf hy0)).symm
  have hdraw : IsDrawingMap Ψ dom := by
    refine ⟨convex_foldDomain c R τ, ?_, hΨs, hΨinj, fun z hz => ?_⟩
    · rw [hdomo.interior_eq]
      exact ⟨c, mem_ball_self hR, show -τ < c 0 by rw [hW]; linarith [hτ.1]⟩
    rw [mfderivWithin_of_isOpen hdomo hz]
    rcases lt_or_ge 0 (z 0) with h0 | h0
    · rw [(hΨf z hz h0).mfderiv_eq, ← mfderivWithin_of_mem_nhds (hC' z hz h0)]
      exact hf₂.injective_deriv z (hC z hz h0.le)
    · have h1 := (hFd (Ψ z)).hasMFDerivAt.comp z
        (((hΨs z hz).contMDiffAt (hdomo.mem_nhds hz)).mdifferentiableAt (by simp)).hasMFDerivAt
      have h2 : HasMFDerivAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ × ℝ) (F ∘ Ψ) z
          ((fderiv ℝ g (pointPair z)).comp pointPair) :=
        ((hgs.differentiable (by simp) _).hasFDerivAt.comp z
          pointPair.hasFDerivAt).hasMFDerivAt.congr_of_eventuallyEq
            (mem_of_superset (hdomo.mem_nhds hz) hFΨ)
      have he := hasMFDerivAt_unique h1 h2
      intro u v huv
      have h3 : (fderiv ℝ g (pointPair z)).comp pointPair u =
          (fderiv ℝ g (pointPair z)).comp pointPair v := by
        refine (DFunLike.congr_fun he u).symm.trans ((congrArg _ huv).trans (DFunLike.congr_fun he v))
      have h4 : pointPair u = pointPair v := hgd _ (hκ z hz h0) h3
      exact (pairPoint_pointPair u).symm.trans
        ((congrArg pairPoint h4).trans (pairPoint_pointPair v))
  refine ⟨Ψ, hdraw, hint, habove, fun z hz h0 => ?_, fun z hz h0 => ?_, fun z hz h0 hθz => ?_,
    fun x hx w hw hwc hpx => ?_, fun z hz h0 => ?_⟩
  · obtain ⟨-, h2, h3, -⟩ := hbelow z hz h0
    refine ⟨h3, _, by simp [pairPoint_apply], ?_, h2⟩
    simpa [pairPoint_apply] using
      (show |(g (pointPair z)).2 - z 1| ≤ ε₀ from (hgS _ (hκ z hz h0.le)).1.trans hεle)
  · have h0' : z 0 < 0 := h0.trans_lt (by linarith [mul_pos hθ.1 hτ.1])
    obtain ⟨h1, h2, -, -⟩ := hbelow z hz h0'
    have hs := (hgS _ (hκ z hz h0'.le)).2.2.2.1 h0
    rw [h1, h2, hs]
    refine ⟨rfl, congrArg _ ?_⟩
    rw [pairPoint_apply]
    rfl
  · rw [hdepth z hz]
    linarith [(hgS _ (hκ z hz h0.le)).2.2.2.2 hθz]
  · have hq1 : P.depth x - 1 ∈ Ioo (-(1 / 2) : ℝ) 0 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨p, hp, hgp⟩ := hgcov (P.depth x - 1, w 1) hq1 hwc
    have hclose : |w 1 - p.2| ≤ ε := by
      have := (hgS p (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp)).1
      rwa [hgp] at this
    have hzd : pairPoint p ∈ dom := by
      refine ⟨mem_ball.2 ?_, ?_⟩
      · have h2 : |p.2 - c 1| ≤ rb + ε := by
          calc |p.2 - c 1| ≤ |p.2 - w 1| + |w 1 - c 1| := abs_sub_le _ _ _
            _ ≤ rb + ε := by rw [abs_sub_comm p.2]; linarith
        have h1 : |p.1| ≤ τ := abs_le.2 ⟨hp.1.1.le, hp.1.2.le.trans hτ.1.le⟩
        rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_lt' hR, Fin.sum_univ_two]
        simp only [pairPoint_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          hW, sub_zero, Real.norm_eq_abs]
        nlinarith [abs_nonneg p.1, abs_nonneg (p.2 - c 1)]
      · show -τ < pairPoint p 0
        simpa [pairPoint_apply] using hp.1.1
    refine ⟨pairPoint p, hzd, ?_⟩
    have h0 : pairPoint p 0 < 0 := by simpa [pairPoint_apply] using hp.1.2
    obtain ⟨h1, h2, h3, -⟩ := hbelow _ hzd h0
    rw [pointPair_pairPoint, hgp] at h1 h2
    refine hinjT h3.2.le hx.2.le (Prod.ext (h2.trans ?_) (h1.trans (by show 1 + (P.depth x - 1) = _; ring)))
    show W.coord.symm (pairPoint (0, w 1)) = P.proj x
    rw [hpx, pairPoint_apply]
    refine congrArg _ ?_
    ext i
    fin_cases i
    · simpa using hw.symm
    · simp
  · have h1 : HasFDerivAt (P.depth ∘ Ψ)
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (fderiv ℝ g (pointPair z))).comp pointPair) z := by
      refine ((((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp _
        (hgs.differentiable (by simp) _).hasFDerivAt).comp z pointPair.hasFDerivAt).const_add
          1).congr_of_eventuallyEq ?_
      filter_upwards [hdomo.mem_nhds hz] with y hy
      exact hdepth y hy
    rw [h1.fderiv, fderiv_eq_of_eqOn_side (hgs.differentiable (by simp) _)
      (hh₀s.differentiable (by simp) _) (show (pointPair z).1 = 0 from h0)
      fun q hq => (hgu q hq).trans (Prod.ext rfl rfl)]
    have h2 := hpos (z 1) (foldDomain_subset hW hz).2.le
    rw [show (0, z 1) = pointPair z from Prod.ext h0.symm rfl] at h2
    rw [show (fun p => (h₀ p).1) = Prod.fst ∘ h₀ from rfl,
      fderiv_comp _ differentiableAt_fst (hh₀s.differentiable (by simp) _), fderiv_fst] at h2
    show (0 : ℝ) < (fderiv ℝ h₀ (pointPair z) (pointPair (EuclideanSpace.single 0 1))).1
    rw [show pointPair (EuclideanSpace.single 0 1) = ((1, 0) : ℝ × ℝ) by
      simp [pointPair_apply]]
    exact h2

end DefectTQFT.FRS

end
