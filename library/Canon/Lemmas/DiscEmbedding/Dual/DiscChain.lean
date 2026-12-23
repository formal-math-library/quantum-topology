/-
Thickened discs follow chains of implants in their interiors.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar.Shrink
import Canon.Lemmas.DiscEmbedding.Dual.DualPosition
import Canon.Lemmas.DiscEmbedding.Dual.TubeChain

/-!
# Thickened discs follow chains of implants

Over the open disc, read in the plane, a thickened disc is a tube in the interior.  So a chain
of implants inside the open disc is covered by thickenings; near the rim the new one is the old
one rescaled in the fibres.

## Main results

* `DiscEmbedding.IsImplantChain.comp_isOpenEmbedding`: chains seen through an open embedding.
* `DiscEmbedding.exists_thickening_of_isImplantChain`: the thickening over the end of a chain.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} {N₀ : Type*} [TopologicalSpace N₀] [ChartedSpace HM N₀]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y] {O : Set X} {f f' : X → N₀}

/-- A chain of implants fixes the points outside `O`. -/
theorem IsImplantChain.apply_of_notMem (h : IsImplantChain E I O f f') {x : X} (hx : x ∉ O) :
    f' x = f x := by
  induction h with
  | refl => rfl
  | @tail g g' _ hstep ih =>
    obtain ⟨q, N, C, Θ, U, K, ι, -, -, -, -, -, -, -, -, -, -, hUO, -, rfl⟩ := hstep
    rw [domainImplant_of_notMem _ fun hxU => hx (hUO hxU), ih]

/-- Composed with an open embedding whose range holds `O` a chain stays a chain. -/
theorem IsImplantChain.comp_isOpenEmbedding (h : IsImplantChain E I O f f') {e : Y → X}
    (he : Topology.IsOpenEmbedding e) (hO : O ⊆ range e) :
    IsImplantChain E I (e ⁻¹' O) (f ∘ e) (f' ∘ e) := by
  induction h with
  | refl => exact .refl
  | @tail g g' _ hstep ih =>
    refine ih.tail ?_
    obtain ⟨q, N, C, Θ, U, K, ι, hN, hq, hC, hΘ, h0, hadd, hfix, hι, hK, hKU, hUO, hfixE, rfl⟩ :=
      hstep
    refine ⟨q, N, C, Θ, e ⁻¹' U, e ⁻¹' K, ι ∘ e, hN, hq, hC, hΘ, h0, hadd, hfix,
      ⟨hι.isOpen.preimage he.continuous, hι.continuousOn.comp he.continuous.continuousOn
        fun y hy => hy, fun y hy => hι.mapsTo hy, fun y hy => hι.apply_eq _ hy⟩,
      he.isInducing.isCompact_preimage' hK ((hKU.trans hUO).trans hO),
      preimage_mono hKU, preimage_mono hUO, fun y hy hyK => hfixE _ hy hyK, funext fun y => ?_⟩
    by_cases hy : e y ∈ U
    · rw [comp_apply, domainImplant_of_mem _ hy,
        domainImplant_of_mem _ (show y ∈ e ⁻¹' U from hy)]
      rfl
    · rw [comp_apply, domainImplant_of_notMem _ hy,
        domainImplant_of_notMem _ (show y ∉ e ⁻¹' U from hy)]
      rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M]

omit [T2Space M] in
/-- Over the open disc a thickening is smooth at every point. -/
theorem contMDiffAt_of_isNormalThickening {f : (EuclideanSpace ℝ (Fin 2)) → M}
    {F : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) → M}
    (hF : Manifold.IsNormalThickening f F) {p : (EuclideanSpace ℝ (Fin 2)) ×
        (EuclideanSpace ℝ (Fin 2))}
    (hp : p.1 ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) 1) : ContMDiffAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞
        F p :=
  hF.contMDiffOn.contMDiffAt (mem_of_superset ((isOpen_ball.prod isOpen_univ).mem_nhds
    (show p ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) 1 ×ˢ univ from ⟨hp, mem_univ _⟩))
    (prod_mono ball_subset_closedBall Subset.rfl))

omit [T2Space M] in
/-- Over the open disc a thickening lies in the interior. -/
theorem mem_interior_of_isNormalThickening {f : (EuclideanSpace ℝ (Fin 2)) → M}
    {F : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) → M}
    (hF : Manifold.IsNormalThickening f F) {x : (EuclideanSpace ℝ (Fin 2))}
        (hx : x ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) 1) (v : (EuclideanSpace ℝ (Fin 2))) :
    F (x, v) ∈ (𝓡∂ 4).interior M :=
  ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => by
    linarith [mem_ball_zero_iff.1 hx, mem_sphere_zero_iff_norm.1
      ((hF.mem_boundary_iff x (ball_subset_closedBall hx) v).1 hb)]

/-- The coordinates of the open disc applied to the first factor. -/
private def openDisc (p : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) :
    (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) :=
        (OpenPartialHomeomorph.univUnitBall p.1, p.2)

/-- Their inverse. -/
private def openDiscInv (p : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) :
    (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) :=
  (OpenPartialHomeomorph.univUnitBall.symm p.1, p.2)

/-- A smooth map of the product of the planes with a smooth left inverse near a point has
bijective differential there. -/
private theorem bijective_fderiv_of_eventually_leftInverse
    {a b : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) ×
        (EuclideanSpace ℝ (Fin 2))} {q : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))}
    (ha : ContDiffAt ℝ ∞ a q) (hb : ContDiffAt ℝ ∞ b (a q)) (hab : b ∘ a =ᶠ[𝓝 q] id) :
    Bijective (fderiv ℝ a q) := by
  have hc := fderiv_comp q (hb.differentiableAt (by simp)) (ha.differentiableAt (by simp))
  rw [hab.fderiv_eq, fderiv_id] at hc
  have hinj : Injective (fderiv ℝ a q) :=
    LeftInverse.injective (g := fderiv ℝ b (a q)) fun w =>
      (congrArg (fun T : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) →L[ℝ]
          (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) => T w) hc).symm
  exact ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ a q).toLinearMap) hinj⟩

/-- The coordinates of the open disc are smooth. -/
private theorem contDiff_openDisc : ContDiff ℝ ∞ openDisc :=
  (OpenPartialHomeomorph.contDiff_univUnitBall.comp contDiff_fst).prodMk contDiff_snd

/-- Their inverse is smooth over the open disc. -/
private theorem contDiffAt_openDiscInv {p : (EuclideanSpace ℝ (Fin 2)) ×
    (EuclideanSpace ℝ (Fin 2))} (hp : p.1 ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) 1) :
    ContDiffAt ℝ ∞ openDiscInv p :=
  (((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := (⊤ : ℕ∞))).contDiffAt
    (isOpen_ball.mem_nhds hp)).comp p contDiffAt_fst).prodMk contDiffAt_snd

/-- The coordinates of the open disc are smooth with bijective differential, and so is their
inverse over the open disc. -/
private theorem openDisc_spec (p : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2))) :
    ContMDiffAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ openDisc p ∧
    Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) openDisc p) ∧
    (p.1 ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) 1 →
      ContMDiffAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ openDiscInv p ∧
      Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) openDiscInv p)) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv, mfderiv_eq_fderiv]
  set u := OpenPartialHomeomorph.univUnitBall (E := (EuclideanSpace ℝ (Fin 2)))
  have hball : (openDisc p).1 ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) 1 := u.map_source (x := p.1)
      (mem_univ _)
  refine ⟨contDiff_openDisc.contMDiff.contMDiffAt,
    bijective_fderiv_of_eventually_leftInverse contDiff_openDisc.contDiffAt
        (contDiffAt_openDiscInv hball)
      (Eventually.of_forall fun z => Prod.ext (u.left_inv (mem_univ _)) rfl),
    fun hp => ⟨(contDiffAt_openDiscInv hp).contMDiffAt, bijective_fderiv_of_eventually_leftInverse
      (contDiffAt_openDiscInv hp) contDiff_openDisc.contDiffAt ?_⟩⟩
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hp)]
    with z hz
  exact Prod.ext (u.right_inv hz) rfl

/-- **Thickened discs follow chains.**  The end of a chain of implants inside the open disc has a
thickening which near the rim is the first one rescaled in the fibres. -/
theorem exists_thickening_of_isImplantChain {f f' : (EuclideanSpace ℝ (Fin 2)) → M}
    {F : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) → M}
    (hF : Manifold.IsNormalThickening f F)
    (h : IsImplantChain (ℂ × ℂ) (𝓡∂ 4) (ball 0 1) f f') :
    ∃ F', Manifold.IsNormalThickening f' F' ∧ IsRescaledNearRim F F' := by
  classical
  set u := OpenPartialHomeomorph.univUnitBall (E := (EuclideanSpace ℝ (Fin 2)))
  have hus : u.source = univ := rfl
  have hut : u.target = ball (0 : (EuclideanSpace ℝ (Fin 2))) 1 := rfl
  have hball : ∀ y, u y ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) 1 := fun y => hut ▸ u.map_source
      (hus ▸ mem_univ y)
  have hue : Topology.IsOpenEmbedding u := u.isOpenEmbedding hus
  have hinvb : ∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) 1, u (u.symm x) = x := fun x hx =>
      u.right_inv (hut ▸ hx)
  have hrange : ball (0 : (EuclideanSpace ℝ (Fin 2))) 1 ⊆ range u := fun x hx => ⟨_, hinvb x hx⟩
  have hnhds : ∀ x ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) 1, ∀ v : (EuclideanSpace ℝ (Fin 2)),
      closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1 ×ˢ univ ∈ 𝓝 (x, v) := fun x hx v =>
    mem_of_superset ((isOpen_ball.prod isOpen_univ).mem_nhds
      (show (x, v) ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) 1 ×ˢ univ from ⟨hx, mem_univ v⟩))
      (prod_mono ball_subset_closedBall Subset.rfl)
  -- the tube over the open disc
  set G : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) → M := F ∘ openDisc
  have hGc : ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ G := fun p =>
    (contMDiffAt_of_isNormalThickening hF (p := openDisc p) (hball _)).comp p (openDisc_spec p).1
  have hGb : ∀ p, Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) G p) := fun p => by
    rw [show G = F ∘ openDisc from rfl, mfderiv_comp p
      ((contMDiffAt_of_isNormalThickening hF (p := openDisc p) (hball _)).mdifferentiableAt
        (by simp)) ((openDisc_spec p).1.mdifferentiableAt (by simp))]
    have hb : Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) F (openDisc p)) := by
      rw [← mfderivWithin_of_mem_nhds (show closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 1 ×ˢ univ ∈
          𝓝 (openDisc p) from
        hnhds _ (hball p.1) p.2)]
      exact hF.bijective_mfderivWithin _ (ball_subset_closedBall (hball p.1)) _
    exact hb.comp (openDisc_spec p).2.1
  have hcore : (fun y => G (y, 0)) = f ∘ u :=
    funext fun y => hF.apply_zero _ (ball_subset_closedBall (hball y))
  obtain ⟨G', σ, L, hL, -, hσ, hσi, hσr, hG', hG'b, hG'i, hG'0, hG'L⟩ :=
    exists_tube_of_isImplantChain (by simp) hGc hGb
      (fun p => mem_interior_of_isNormalThickening hF (hball _) _)
      (hcore ▸ h.comp_isOpenEmbedding hue hrange)
  have hσ0 : σ 0 = 0 := by
    obtain ⟨a, -, ha⟩ := hσr 0
    rw [ha, smul_zero]
  have hT := isNormalThickening_comp_fibre hF hσ (fun v => ⟨hσi v,
    LinearMap.surjective_of_injective (f := (fderiv ℝ σ v).toLinearMap) (hσi v)⟩) hσ0
  set F' : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)) → M := fun p =>
    if p.1 ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) 1 then G' (openDiscInv p) else F (p.1, σ p.2)
  have hL' : IsClosed (u '' L) := (hL.image hue.continuous).isClosed
  have hoff : ∀ x ∉ u '' L, ∀ v, F' (x, v) = (F ∘ Prod.map id σ) (x, v) := fun x hx v => by
    simp only [F', openDiscInv, comp_apply, Prod.map_apply, id_eq]
    split_ifs with hxb
    · rw [hG'L _ (fun hxL => hx ⟨_, hxL, hinvb x hxb⟩) v]
      exact congrArg F (Prod.ext (hinvb x hxb) rfl)
    · rfl
  have hin : ∀ p : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)), p.1 ∈ ball
      (0 : (EuclideanSpace ℝ (Fin 2))) 1 → F' =ᶠ[𝓝 p] G' ∘ openDiscInv := fun p hp => by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hp)]
      with z hz
    exact if_pos hz
  have hout : ∀ p : (EuclideanSpace ℝ (Fin 2)) × (EuclideanSpace ℝ (Fin 2)), p.1 ∉ u '' L → F'
      =ᶠ[𝓝 p] F ∘ Prod.map id σ := fun p hp => by
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (hL'.isOpen_compl.mem_nhds hp)]
      with z hz
    exact hoff z.1 hz z.2
  have hcase : ∀ x : (EuclideanSpace ℝ (Fin 2)), x ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) 1 ∨ x ∉
      u '' L := fun x =>
    or_iff_not_imp_right.2 fun hx => by
      obtain ⟨y, -, rfl⟩ := not_not.1 hx
      exact hball y
  refine ⟨F', ⟨fun p hp => ?_, fun x hx v => ?_, fun x hx => ?_, fun x hx v => ?_⟩, ?_⟩
  · rcases hcase p.1 with hb | hL
    · exact (((hG' _).comp p ((openDisc_spec p).2.2 hb).1).congr_of_eventuallyEq
        (hin p hb)).contMDiffWithinAt
    · exact (hT.contMDiffOn p hp).congr_of_eventuallyEq ((hout p hL).filter_mono
        nhdsWithin_le_nhds) (hout p hL).self_of_nhds
  · rcases hcase x with hb | hL
    · rw [mfderivWithin_of_mem_nhds (hnhds x hb v), (hin (x, v) hb).mfderiv_eq,
        mfderiv_comp (x, v) ((hG' _).mdifferentiableAt (by simp))
          (((openDisc_spec (x, v)).2.2 hb).1.mdifferentiableAt (by simp))]
      exact (hG'b _).comp ((openDisc_spec (x, v)).2.2 hb).2
    · rw [((hout (x, v) hL).filter_mono nhdsWithin_le_nhds).mfderivWithin_eq
        (hout (x, v) hL).self_of_nhds]
      exact hT.bijective_mfderivWithin x hx v
  · by_cases hb : x ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) 1
    · rw [(hin (x, 0) hb).self_of_nhds, comp_apply, openDiscInv, hG'0, comp_apply]
      exact congrArg f' (hinvb x hb)
    · rw [hoff x ((hcase x).resolve_left hb), h.apply_of_notMem hb]
      exact hT.apply_zero x hx
  · by_cases hb : x ∈ ball (0 : (EuclideanSpace ℝ (Fin 2))) 1
    · rw [(hin (x, v) hb).self_of_nhds]
      refine iff_of_false (((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 (hG'i _))
        fun hs => ?_
      linarith [mem_ball_zero_iff.1 hb, mem_sphere_zero_iff_norm.1 hs]
    · rw [hoff x ((hcase x).resolve_left hb)]
      exact hT.mem_boundary_iff x hx v
  · obtain ⟨ρ, hρ, hρL⟩ : ∃ ρ < (1 : ℝ), ∀ x ∈ u '' L, ‖x‖ ≤ ρ := by
      rcases (u '' L).eq_empty_or_nonempty with he | hne
      · exact ⟨0, one_pos, by simp [he]⟩
      · obtain ⟨x, hx, hmax⟩ := (hL.image hue.continuous).exists_isMaxOn hne
          continuous_norm.continuousOn
        obtain ⟨y, -, rfl⟩ := hx
        exact ⟨_, mem_ball_zero_iff.1 (hball y), fun z hz => hmax hz⟩
    refine ⟨(1 - ρ) / 2, σ, by linarith, hσ, hσi, hσr, fun x hx _ v => ?_⟩
    exact hoff x (fun hxL => by linarith [hρL x hxL]) v

end DiscEmbedding
