/-
The modules of the boundary under a line of depth `1` in a column chart.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Column
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.CollarMap
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Region

/-!
# The modules under a line of depth `1`

A vertical of a column chart runs at depth `1` with the boundary on its right, so upwards it runs
against the direction of the boundary: below an insertion it is over the segment of `M`, above it
over that of `N`.

## Main results

* `DefectTQFT.FRS.segmentLabel_eq_on_interval`: no change away from the insertions.
* `DefectTQFT.FRS.segmentLabel_line`: the two sides of an insertion.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {P : Model D}

omit [RightRigidCategory C] in
/-- Along an interval of boundary points which are no insertions the module is constant. -/
theorem segmentLabel_eq_on_interval {g : ℝ → X.carrier} {I : Set ℝ} (hI : I.OrdConnected)
    (hg : ContinuousOn g I) (hgI : ∀ t ∈ I, g t ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt)
    {t t' : ℝ} (ht : t ∈ I) (ht' : t' ∈ I) :
    X.segmentLabel ⟨g t, hgI t ht⟩ = X.segmentLabel ⟨g t', hgI t' ht'⟩ := by
  have : PreconnectedSpace I :=
    isPreconnected_iff_preconnectedSpace.1 hI.isPreconnected
  exact (X.isLocallyConstant_segmentLabel.comp_continuous
    (f := fun v : I => (⟨g v.1, hgI v.1 v.2⟩ :
      ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)))
    (hg.domRestrict.subtype_mk _)).apply_eq_of_preconnectedSpace ⟨t, ht⟩ ⟨t', ht'⟩

/-- The places of a vertical of depth `1` are continuous boundary points. -/
theorem continuousOn_proj_line {Γ : ColumnChart X} {ℓ : ℝ} {J : Set ℝ}
    (hJ : ∀ t ∈ J, (ℓ, t) ∈ Γ.dom ∧ P.depth (Γ (ℓ, t)) = 1) :
    ContinuousOn (fun t => P.proj (Γ (ℓ, t))) J := fun t ht =>
  (P.continuousAt_proj (hJ t ht).2.le).comp_continuousWithinAt
    (f := fun t => Γ (ℓ, t)) ((Γ.mdifferentiableAt (hJ t ht).1).continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

/-- **A place along the boundary at an insertion.**  A function read at depth `1` over an
insertion tells on which side one is, and decreases along vectors that keep the depth and have
the boundary on their right. -/
theorem exists_place (β : X.Bdry) {p : X.carrier} (hd1 : P.depth p = 1)
    (hp : P.proj p = X.bdryPt β) :
    ∃ F : X.carrier → ℝ, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) F p ∧ F p = 0 ∧
      (∀ u w : TangentSpace (𝓡∂ 2) p,
        (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth p u) < 0 →
        (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth p w) = 0 →
        IsPositivePair X.orientation p u w →
          (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F p w) < 0) ∧
      ∀ᶠ x in 𝓝 p, ∀ y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt), P.proj x = y.1 →
        (0 < F x → X.segmentLabel y = X.bdrySource β) ∧
          (F x < 0 → X.segmentLabel y = X.bdryTarget β) := by
  set y₀ := X.bdryPt β with hy₀
  obtain ⟨η, Ψ, hΨ⟩ := exists_isCollarMap X.orientation P.isCollar (X.bdryPt_boundary β)
  obtain ⟨v, hv⟩ := exists_isBoundaryPositive X.orientation (X.bdryPt β)
  obtain ⟨O, hO, hlab⟩ := X.segmentLabel_near β v hv
  obtain ⟨s, -, hs⟩ := exists_sign_isBoundaryPositive X.orientation (X.bdryPt β)
  have hv1 : (tangentCoord v) 1 ≠ 0 := right_ne_zero_of_mul ((hs v).1 hv).2.ne'
  set m : ℝ := |(tangentCoord v) 1| with hm
  have hm0 : 0 < m := abs_pos.2 hv1
  set E := extChartAt (𝓡∂ 2) y₀ with hE
  set F : X.carrier → ℝ := fun x => (E (P.proj x) 1 - E y₀ 1) * (tangentCoord v) 1 with hF
  set z₀ : Plane := !₂[1, 0] with hz₀
  have hz : z₀ ∈ collarBox η := ⟨by simp [hz₀], by simp [hz₀, hΨ.pos]⟩
  have hΨp : Ψ z₀ = p :=
    P.isCollar.2.2.2.2.injOn (show P.depth (Ψ z₀) ≤ 1 by rw [hΨ.depth_eq _ hz]; simp [hz₀]) hd1.le
      (Prod.ext ((hΨ.proj_line _ hz (by simp [hz₀])).trans hp.symm)
        ((hΨ.depth_eq _ hz).trans ((show z₀ 0 = 1 by simp [hz₀]).trans hd1.symm)))
  have hFd : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ) F p := by
    have hπp : P.proj p ∈ (chartAt (EuclideanHalfSpace 2) y₀).source := by
      rw [hp]
      exact mem_chart_source (EuclideanHalfSpace 2) y₀
    have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (fun x => E (P.proj x) 1) p :=
      ((EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt).comp p
        ((contMDiffAt_extChartAt' hπp).comp p
          (P.isCollar.2.1 p hd1.le))
    exact ((h1.sub contMDiffAt_const).mul contMDiffAt_const).mdifferentiableAt (by simp)
  refine ⟨F, hFd, by simp [hF, hp], fun u w hu hw huw => ?_, ?_⟩
  · have hFz : ∀ z ∈ collarBox η, F (Ψ z) = m * z 1 := fun z hz' => by
      have habs : |F (Ψ z)| = m * |z 1| := by
        show |(E (P.proj (Ψ z)) 1 - E y₀ 1) * (tangentCoord v) 1| = _
        rw [abs_mul, hΨ.place z hz', hm, mul_comm]
      obtain ⟨hpos, hneg⟩ := hΨ.side z hz' v hv
      rcases lt_trichotomy (z 1) 0 with h | h | h
      · have hF0 : F (Ψ z) < 0 := hneg h
        rw [abs_of_neg hF0, abs_of_neg h] at habs
        linarith
      · rw [h, mul_zero]
        rw [h, abs_zero, mul_zero] at habs
        exact abs_eq_zero.1 habs
      · have hF0 : 0 < F (Ψ z) := hpos h
        rwa [abs_of_pos hF0, abs_of_pos h] at habs
    set L : Plane →L[ℝ] Plane := drawDeriv Ψ (collarBox η) z₀ with hL
    set Ld : Plane →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth p with hLd
    set LF : Plane →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) F p with hLF
    have huq := (hΨ.drawing.uniqueDiffOn z₀ hz).uniqueMDiffWithinAt
    have hd' : ∀ a, Ld (L a) = a 0 := fun a => by
      have h1 : HasMFDerivWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) (P.depth ∘ Ψ) (collarBox η) z₀
          (Ld.comp L) :=
        (hΨp.symm ▸ (P.isCollar.1.contMDiff.mdifferentiableAt (x := p) (by simp)).hasMFDerivAt :
          HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (Ψ z₀) Ld).comp_hasMFDerivWithinAt z₀
          (hΨ.drawing.hasMFDerivWithinAt hz)
      have h2 : HasMFDerivWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) (P.depth ∘ Ψ) (collarBox η) z₀
          (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt
          |>.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall fun z hz' => hΨ.depth_eq z hz')
            (hΨ.depth_eq _ hz))
      exact DFunLike.congr_fun (huq.eq h1 h2) a
    have hF' : ∀ a, LF (L a) = m * a 1 := fun a => by
      have h1 : HasMFDerivWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) (F ∘ Ψ) (collarBox η) z₀ (LF.comp L) :=
        (hΨp.symm ▸ hFd.hasMFDerivAt :
          HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) F (Ψ z₀) LF).comp_hasMFDerivWithinAt z₀
          (hΨ.drawing.hasMFDerivWithinAt hz)
      have h2 : HasMFDerivWithinAt 𝓘(ℝ, Plane) 𝓘(ℝ, ℝ) (F ∘ Ψ) (collarBox η) z₀
          (m • (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ)) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul
          m).hasMFDerivAt.hasMFDerivWithinAt
          |>.congr_of_eventuallyEq (eventually_nhdsWithin_of_forall hFz) (hFz _ hz))
      exact DFunLike.congr_fun (huq.eq h1 h2) a
    have hsurj : Function.Surjective L := (LinearMap.injective_iff_surjective
      (f := L.toLinearMap)).1 (hΨ.drawing.injective_drawDeriv hz)
    obtain ⟨a, rfl⟩ := hsurj u
    obtain ⟨b, rfl⟩ := hsurj w
    have ha0 : a 0 < 0 := (hd' a).symm.trans_lt hu
    have hb0 : b 0 = 0 := (hd' b).symm.trans hw
    have hab : 0 < area a b := by
      refine (hΨ.positive z₀ hz a b).1 ?_
      rw [hΨp]
      exact huw
    have he : area a b = a 0 * b 1 := by simp [area, hb0]
    have hb1 : b 1 < 0 := by nlinarith
    show LF (L b) < 0
    rw [hF']
    exact mul_neg_of_pos_of_neg hm0 hb1
  · filter_upwards [(P.continuousAt_proj hd1.le).preimage_mem_nhds (show O ∈ 𝓝 (P.proj p) by rw [hp]; exact hO)] with x hx y hy
    have hyO : y.1 ∈ O := hy ▸ hx
    obtain ⟨h1, h2⟩ := hlab y hyO
    simp only [hF, hy]
    exact ⟨fun h => h1 h, fun h => h2 h⟩

/-- **The two sides of an insertion under a vertical of depth `1`.** -/
theorem segmentLabel_line {Γ : ColumnChart X} {ℓ : ℝ} {J : Set ℝ} (hJo : J.OrdConnected)
    (hJ : ∀ t ∈ J, (ℓ, t) ∈ Γ.dom ∧ P.depth (Γ (ℓ, t)) = 1) {tc : ℝ} (htc : J ∈ 𝓝 tc)
    (hright : (show ℝ from
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) P.depth (Γ (ℓ, tc)) (Γ.diff (ℓ, tc) (1, 0))) < 0)
    {β : X.Bdry} (hβ : P.proj (Γ (ℓ, tc)) = X.bdryPt β)
    (honly : ∀ t ∈ J, t ≠ tc → P.proj (Γ (ℓ, t)) ∉ range X.bdryPt)
    {t : ℝ} (ht : t ∈ J) {y : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt)}
    (hy : P.proj (Γ (ℓ, t)) = y.1) :
    (t < tc → X.segmentLabel y = X.bdrySource β) ∧
      (tc < t → X.segmentLabel y = X.bdryTarget β) := by
  have htcJ : tc ∈ J := mem_of_mem_nhds htc
  obtain ⟨hdom, hd1⟩ := hJ tc htcJ
  obtain ⟨F, hFd, hF0, hFneg, hlab⟩ := exists_place β hd1 hβ
  have hJev : ∀ᶠ u in 𝓝 tc, u ∈ J := htc
  have hline : ∀ {G : X.carrier → ℝ} {M : Plane →L[ℝ] ℝ},
      HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) G (Γ (ℓ, tc)) M →
        HasDerivAt (fun u => G (Γ (ℓ, u))) (M (Γ.diff (ℓ, tc) (0, 1))) tc := fun {G M} hG => by
    have h1 := hG.comp (ℓ, tc) (Γ.mdifferentiableAt hdom).hasMFDerivAt
    exact (hasMFDerivAt_iff_hasFDerivAt.1 h1).comp_hasDerivAt tc
      ((hasDerivAt_const tc ℓ).prodMk (hasDerivAt_id tc))
  have hkeep := (hline (P.isCollar.1.contMDiff.mdifferentiableAt (x := Γ (ℓ, tc))
      (by simp)).hasMFDerivAt).unique ((hasDerivAt_const tc (1 : ℝ)).congr_of_eventuallyEq
      (hJev.mono fun u hu => (hJ u hu).2))
  have hder := hline hFd.hasMFDerivAt
  have hd := hFneg _ _ hright hkeep (Γ.positive _ hdom)
  have hsign : ∀ᶠ u in 𝓝[≠] tc, F (Γ (ℓ, u)) * (u - tc) < 0 := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hder).eventually (gt_mem_nhds hd)
    filter_upwards [h1, self_mem_nhdsWithin] with u hu hne
    rw [slope_def_field, hF0, sub_zero] at hu
    have hne' : u - tc ≠ 0 := sub_ne_zero.2 hne
    have h2 : F (Γ (ℓ, u)) / (u - tc) * ((u - tc) * (u - tc)) < 0 :=
      mul_neg_of_neg_of_pos hu (mul_self_pos.2 hne')
    rwa [← mul_assoc, div_mul_cancel₀ _ hne'] at h2
  -- the labels near the insertion
  set g : ℝ → X.carrier := fun u => P.proj (Γ (ℓ, u)) with hg
  have hgc : ContinuousOn g J := continuousOn_proj_line hJ
  have hgb : ∀ u ∈ J, g u ∈ (𝓡∂ 2).boundary X.carrier := fun u hu =>
    P.proj_mem_boundary (hJ u hu).2.le
  have hlab' := ((Γ.mdifferentiableAt hdom).continuousAt.comp (f := fun u => (ℓ, u))
    (continuousAt_const.prodMk continuousAt_id)).tendsto.eventually hlab
  have hside : ∀ (I : Set ℝ), I.OrdConnected → I ⊆ J → tc ∉ I → t ∈ I →
      ∀ u ∈ I, ∀ hu : g u ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt,
        X.segmentLabel y = X.segmentLabel ⟨g u, hu⟩ := fun I hI hIJ htI htIn u hu hgu => by
    have := segmentLabel_eq_on_interval hI (hgc.mono hIJ)
      (fun w hw => ⟨hgb w (hIJ hw), honly w (hIJ hw) fun e => htI (e ▸ hw)⟩) htIn hu
    rw [show y = ⟨g t, _⟩ from Subtype.ext hy.symm]
    exact this
  constructor
  · intro hlt
    have hev : ∀ᶠ u in 𝓝[<] tc, (t < u ∧ u < tc) ∧ u ∈ J ∧
        (∀ z : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt), P.proj (Γ (ℓ, u)) = z.1 →
          (0 < F (Γ (ℓ, u)) → X.segmentLabel z = X.bdrySource β) ∧
            (F (Γ (ℓ, u)) < 0 → X.segmentLabel z = X.bdryTarget β)) ∧
        F (Γ (ℓ, u)) * (u - tc) < 0 := by
      filter_upwards [Ioo_mem_nhdsLT hlt, nhdsWithin_le_nhds hJev, nhdsWithin_le_nhds hlab',
        nhdsWithin_mono tc (fun u (hu : u < tc) => hu.ne) hsign] with u h1 h2 h3 h4
      exact ⟨⟨h1.1, h1.2⟩, h2, h3, h4⟩
    obtain ⟨u, ⟨h1, h2⟩, huJ, huO, huF⟩ := hev.exists
    have hu : g u ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt := ⟨hgb u huJ, honly u huJ h2.ne⟩
    rw [hside (Icc t u) ordConnected_Icc (hJo.out ht huJ) (fun h => h2.not_ge h.2)
      (left_mem_Icc.2 h1.le) u (right_mem_Icc.2 h1.le) hu]
    exact (huO ⟨g u, hu⟩ rfl).1 (pos_of_mul_neg_left huF (by linarith))
  · intro hlt
    have hev : ∀ᶠ u in 𝓝[>] tc, (tc < u ∧ u < t) ∧ u ∈ J ∧
        (∀ z : ↥((𝓡∂ 2).boundary X.carrier \ range X.bdryPt), P.proj (Γ (ℓ, u)) = z.1 →
          (0 < F (Γ (ℓ, u)) → X.segmentLabel z = X.bdrySource β) ∧
            (F (Γ (ℓ, u)) < 0 → X.segmentLabel z = X.bdryTarget β)) ∧
        F (Γ (ℓ, u)) * (u - tc) < 0 := by
      filter_upwards [Ioo_mem_nhdsGT hlt, nhdsWithin_le_nhds hJev, nhdsWithin_le_nhds hlab',
        nhdsWithin_mono tc (fun u (hu : tc < u) => hu.ne') hsign] with u h1 h2 h3 h4
      exact ⟨⟨h1.1, h1.2⟩, h2, h3, h4⟩
    obtain ⟨u, ⟨h1, h2⟩, huJ, huO, huF⟩ := hev.exists
    have hu : g u ∈ (𝓡∂ 2).boundary X.carrier \ range X.bdryPt := ⟨hgb u huJ, honly u huJ h1.ne'⟩
    rw [hside (Icc u t) ordConnected_Icc (hJo.out huJ ht) (fun h => h1.not_ge h.1)
      (right_mem_Icc.2 h2.le) u (left_mem_Icc.2 h2.le) hu]
    exact (huO ⟨g u, hu⟩ rfl).2 (neg_of_mul_neg_left huF (by linarith))

end DefectTQFT.FRS

end
