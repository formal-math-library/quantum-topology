/-
An ideal triangulation of the exterior of the figure-eight knot.
-/
import Canon.Bridge.Proofs.Hyperbolic.FigureEightComplement
import Canon.Bridge.Proofs.Knot.Cable
import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Bridge.Proofs.Knot.TubeExterior
import Canon.Bridge.Proofs.TuraevViro.FigureEightExterior
import Canon.Bridge.Proofs.TuraevViro.FigureEightTruncation
import Canon.Other.Proofs.Lemmas.Knot.GordonLuecke.Reduction.Exterior

/-!
# The ideal triangulation of the figure-eight knot exterior

The orbits of depth at least `1/100` are carried into the complement of the knot as a compact side
of a bicollared torus.  The torus bounds a solid torus around the knot, in which the rest of the
complement is a product, so the side is an exterior of the knot.

## Main results

* `Knot.Tube.exists_isIdeal_exterior_figureEight`
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold

namespace Canon.UpperHalfSpace3.FigureEight

open FigureEight.Surgery SolidTorus Smoothing

variable {f : Circle × ℂ → SphereThree} {Φ : OrbitSpace → SphereThree}

/-- The deep orbits, embedded as the complement of the core of a tube, form an exterior of a solid
torus around the core, and the rest is the chart. -/
theorem exists_tube_around_core (hf : IsOpenEmbedding f) (hΦ : IsOpenEmbedding Φ)
    (hr : range Φ = (range fun z => f (z, 0))ᶜ) :
    ∃ g : Circle × ℂ → SphereThree, IsOpenEmbedding g ∧
      (Φ '' deepCore)ᶜ = g '' (univ ×ˢ ball 0 1) ∧
      ∃ M : Torus ≃ₜ Torus, ∀ u : Torus, Φ (depthChart (M u, 0)) = g (u.1, (u.2 : ℂ)) := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  set K := range fun z => f (z, 0) with hK
  have hc : IsOpenEmbedding (Φ ∘ depthChart) := hΦ.comp isOpenEmbedding_depthChart
  obtain ⟨χ, ⟨g, hg, hgχ⟩, hχb⟩ := exists_tube_of_bicollared_torus handleStraightens hc
  obtain rfl : χ = fun p => g (p.1, p.2) := funext hgχ
  obtain ⟨M, hM⟩ := Canon.exists_homeomorph_of_range_eq
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft 0))
    (hg.continuous.comp (by fun_prop : Continuous fun v : Torus => (v.1, (v.2 : ℂ))))
    (hg.injective.comp fun u v h =>
      Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2))
    (show range (fun x => (Φ ∘ depthChart) (x, 0)) = _ by rw [← hχb, ← range_comp]; rfl)
  replace hM : ∀ u : Torus, Φ (depthChart (M u, 0)) = g (u.1, (u.2 : ℂ)) := hM
  set Y := Φ '' deepCore with hY
  set A := Φ '' {y | orbitDepth y < 1 / 100} with hA
  have hTY : ∀ u : Torus, g (u.1, (u.2 : ℂ)) ∈ Y := fun u =>
    ⟨_, show 1 / 100 ≤ orbitDepth _ by rw [orbitDepth_depthChart, depthLevel_zero], hM u⟩
  have hYc : IsClosed Y := by
    obtain ⟨e⟩ := nonempty_homeomorph_deepCore
    have := compactSpace_corePoint
    have : CompactSpace (TuraevViro.GluedSpace coreSide pairingEquiv fun _ _ => True) :=
      Quot.compactSpace
    exact ((isCompact_iff_compactSpace.2 e.compactSpace).image hΦ.continuous).isClosed
  have hYA : Yᶜ = A ∪ K := by
    ext x
    by_cases hx : x ∈ K
    · refine iff_of_true ?_ (Or.inr hx)
      rintro ⟨y, -, rfl⟩
      exact hr.le (mem_range_self y) hx
    · obtain ⟨y, rfl⟩ := hr.ge hx
      simp only [Y, A, mem_compl_iff, hΦ.injective.mem_set_image, mem_union, or_iff_left hx]
      exact (not_le : ¬ 1 / 100 ≤ orbitDepth y ↔ orbitDepth y < 1 / 100)
  -- the outer part is connected, as the knot has no interior
  have hO : IsPreconnected Yᶜ := by
    have hAc : IsPreconnected A := by
      rw [hA, show {y | orbitDepth y < 1 / 100} = depthChart '' (univ ×ˢ Ioi 0) from ?_]
      · exact ((isPreconnected_univ.prod isPreconnected_Ioi).image _
          continuous_depthChart.continuousOn).image _ hΦ.continuous.continuousOn
      · refine Subset.antisymm (fun y hy => ?_) ?_
        · obtain ⟨x, rfl⟩ := range_depthChart.ge
            (show orbitDepth y < sliceBound from lt_trans hy (by norm_num [sliceBound]))
          rw [mem_ofPred_eq, orbitDepth_depthChart, depthLevel_lt_iff] at hy
          exact ⟨x, ⟨mem_univ _, hy⟩, rfl⟩
        · rintro _ ⟨x, ⟨-, hx⟩, rfl⟩
          exact (orbitDepth_depthChart x).trans_lt (depthLevel_lt_iff.2 hx)
    refine hAc.subset_closure (hYA ▸ subset_union_left) ?_
    rw [hYA]
    refine union_subset subset_closure fun x hx => mem_closure_iff.2 fun N hN hxN => ?_
    by_contra hempty
    have hNO : N ∩ Yᶜ ⊆ K := fun y hy =>
      (hYA.le hy.2).resolve_left fun h => hempty ⟨y, hy.1, h⟩
    obtain ⟨z, rfl⟩ := hx
    have hz : (0 : ℂ) ∈ (fun w => (z, w)) ⁻¹' (f ⁻¹' (N ∩ Yᶜ)) :=
      ⟨hxN, hYA.ge (Or.inr ⟨z, rfl⟩)⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (((hN.inter hYc.isOpen_compl).preimage hf.continuous).preimage (by fun_prop)) 0 hz
    obtain ⟨z', hz'⟩ := hNO (hball (show ((ε / 2 : ℝ) : ℂ) ∈ ball 0 ε by
      simp [abs_of_pos hε, hε]))
    exact absurd (Complex.ofReal_eq_zero.1 (congrArg Prod.snd (hf.injective hz')).symm)
      (half_pos hε).ne'
  set U := g '' (univ ×ˢ ball (0 : ℂ) 1)
  set V := (g '' (univ ×ˢ closedBall (0 : ℂ) 1))ᶜ
  have hUo : IsOpen U := hg.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hVo : IsOpen V :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hg.continuous).isClosed.isOpen_compl
  have hdis : Disjoint U V :=
    disjoint_compl_right.mono_left (image_mono (prod_mono_right ball_subset_closedBall))
  have hOUV : Yᶜ ⊆ U ∪ V := fun x hx => by
    by_cases h : x ∈ g '' (univ ×ˢ closedBall (0 : ℂ) 1)
    · obtain ⟨q, ⟨-, hq⟩, rfl⟩ := h
      rcases (mem_closedBall_zero_iff.1 hq).lt_or_eq with h' | h'
      · exact Or.inl ⟨q, ⟨mem_univ _, mem_ball_zero_iff.2 h'⟩, rfl⟩
      · exact absurd (hTY (q.1, ⟨q.2, mem_sphere_zero_iff_norm.2 h'⟩)) hx
    · exact Or.inr h
  rcases (Yᶜ ∩ U).eq_empty_or_nonempty with hout | hmeet
  · -- a solid torus of deep orbits would make a loop of the torus null-homotopic
    exfalso
    have hin : ∀ w : ℂ, ‖w‖ ≤ 1 → g (1, w) ∈ Y := fun w hw => by
      by_contra h
      exact (hOUV h).elim (fun h' => (hout ▸ ⟨h, h'⟩ : g (1, w) ∈ (∅ : Set SphereThree)))
        fun h' => h' ⟨(1, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩
    let q : ℂ → SphereThree := fun w => g (1, (max 1 ‖w‖)⁻¹ • w)
    have hq : ∀ w, q w ∈ Y := fun w => hin _ (by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
      exact le_max_right _ _)
    have hqc : Continuous q := hg.continuous.comp (continuous_const.prodMk
      (((continuous_const.max continuous_norm).inv₀ fun w =>
        (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id))
    have hqr : ∀ w, q w ∈ range Φ := fun w => image_subset_range _ _ (hq w)
    let D : C(ℂ, OrbitSpace) := ⟨fun w => hΦ.isEmbedding.toHomeomorph.symm ⟨q w, hqr w⟩,
      hΦ.isEmbedding.toHomeomorph.symm.continuous.comp (hqc.subtype_mk _)⟩
    let μ : C(Circle, Torus) := ⟨fun z => M (1, z), M.continuous.comp (by fun_prop)⟩
    have hμ := nullhomotopic_of_depthChart_disc μ D fun z => hΦ.injective (by
      show (hΦ.isEmbedding.toHomeomorph (hΦ.isEmbedding.toHomeomorph.symm ⟨q z, hqr z⟩) :
        SphereThree) = Φ (depthChart (M (1, z), 0))
      rw [Homeomorph.apply_symm_apply, hM]
      simp [q, Circle.norm_coe])
    refine not_nullhomotopic_meridianCurve ?_
    convert hμ.comp_right (M.symm : C(Torus, Torus)) using 1
    exact ContinuousMap.ext fun z => (M.symm_apply_apply (1, z)).symm
  · have hOU : Yᶜ ⊆ U := hO.subset_left_of_subset_union hUo hVo hdis hOUV hmeet
    refine ⟨g, hg, hOU.antisymm ?_, M, hM⟩
    have hUc : IsPreconnected U := (isPreconnected_univ.prod
      (convex_ball (0 : ℂ) 1).isPreconnected).image _ hg.continuous.continuousOn
    refine hUc.subset_left_of_subset_union hYc.isOpen_compl
      (hΦ.isOpenMap _ (isOpen_lt continuous_const continuous_orbitDepth))
      (disjoint_compl_left.mono_right (image_mono fun y (hy : 1 / 100 < orbitDepth y) => hy.le))
      (fun x hx => ?_) (hmeet.mono fun x hx => ⟨hx.2, hx.1⟩)
    by_cases hxY : x ∈ Y
    · obtain ⟨y, hy, rfl⟩ := hxY
      refine Or.inr ⟨y, show 1 / 100 < orbitDepth y from lt_of_le_of_ne hy fun he => ?_, rfl⟩
      obtain ⟨⟨v, t⟩, rfl⟩ := range_depthChart.ge
        (show orbitDepth y < sliceBound from he ▸ by norm_num [sliceBound])
      obtain rfl : t = 0 := depthLevel_injective (by
        rw [← orbitDepth_depthChart (v, t), ← he, depthLevel_zero])
      obtain ⟨u, rfl⟩ := M.surjective v
      exact boundary_notMem_image_ball hg u (hM u ▸ hx)
    · exact Or.inl hxY

/-- The chart at the depths up to `1/100` is the solid torus less the knot. -/
theorem exists_puncturedTube_homeomorph (hΦ : IsOpenEmbedding Φ)
    (hr : range Φ = (range fun z => f (z, 0))ᶜ) {g : Circle × ℂ → SphereThree}
    (hg : IsOpenEmbedding g) (hY : (Φ '' deepCore)ᶜ = g '' (univ ×ˢ ball 0 1))
    {M : Torus ≃ₜ Torus} (hM : ∀ u : Torus, Φ (depthChart (M u, 0)) = g (u.1, (u.2 : ℂ)))
    {C : Set (Circle × ℂ)} (hC : ∀ p, p ∈ C ↔ g p ∈ range fun z => f (z, 0)) :
    ∃ Θ : Torus × Ici (0 : ℝ) ≃ₜ {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ C},
      ∀ x, g ((Θ x).1.1, ((Θ x).1.2 : ℂ)) = Φ (depthChart (x.1, x.2)) := by
  let F₁ : Torus × Ici (0 : ℝ) → SphereThree := fun x => Φ (depthChart (x.1, x.2))
  have hF₁ : IsEmbedding F₁ := (hΦ.comp isOpenEmbedding_depthChart).isEmbedding.comp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
  let F₂ : {p : SolidTorus // (p.1, (p.2 : ℂ)) ∉ C} → SphereThree := fun p => g (p.1.1, p.1.2)
  have hF₂ : IsEmbedding F₂ := (hg.isEmbedding.comp
    (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)).comp IsEmbedding.subtypeVal
  have hrange : range F₁ = range F₂ := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨v, t⟩, rfl⟩
      have hmem : F₁ (v, t) ∈ g '' (univ ×ˢ closedBall 0 1) := by
        rcases (mem_Ici.1 t.2).eq_or_lt with h0 | h0
        · obtain ⟨u, rfl⟩ := M.surjective v
          refine ⟨(u.1, (u.2 : ℂ)), ⟨mem_univ _, mem_closedBall_zero_iff.2 (Circle.norm_coe u.2).le⟩, ?_⟩
          rw [← hM u]
          exact congrArg (fun s : ℝ => Φ (depthChart (M u, s))) h0
        · refine image_mono (prod_mono_right ball_subset_closedBall) (hY.le fun ⟨y, hy, e⟩ => ?_)
          rw [hΦ.injective e] at hy
          exact absurd hy (not_le.2 ((orbitDepth_depthChart _).trans_lt (depthLevel_lt_iff.2 h0)))
      obtain ⟨q, ⟨-, hq⟩, e⟩ := hmem
      refine ⟨⟨(q.1, ⟨q.2, hq⟩), fun h => ?_⟩, e⟩
      exact hr.le (mem_range_self _) (e ▸ (hC _).1 h)
    · rintro _ ⟨⟨⟨z, w⟩, hp⟩, rfl⟩
      obtain ⟨y, hy⟩ := hr.ge fun h => hp ((hC _).2 h)
      have hle : orbitDepth y ≤ 1 / 100 := by
        rcases (mem_closedBall_zero_iff.1 w.2).lt_or_eq with h' | h'
        · refine (not_le.1 fun h => ?_).le
          exact (hY.ge ⟨(z, w), ⟨mem_univ _, mem_ball_zero_iff.2 h'⟩, rfl⟩) ⟨y, h, hy⟩
        · rw [show y = depthChart (M (z, ⟨w, mem_sphere_zero_iff_norm.2 h'⟩), 0) from
            hΦ.injective (hy.trans (hM (z, ⟨w, mem_sphere_zero_iff_norm.2 h'⟩)).symm),
            orbitDepth_depthChart, depthLevel_zero]
      obtain ⟨⟨v, t⟩, rfl⟩ := range_depthChart.ge
        (show orbitDepth y < sliceBound from hle.trans_lt (by norm_num [sliceBound]))
      rw [orbitDepth_depthChart, depthLevel_le_iff] at hle
      exact ⟨(v, ⟨t, hle⟩), hy⟩
  refine ⟨hF₁.toHomeomorph.trans ((Homeomorph.setCongr hrange).trans hF₂.toHomeomorph.symm),
    fun x => ?_⟩
  exact congrArg Subtype.val (hF₂.toHomeomorph.apply_symm_apply _)

/-- The deep orbits are the exterior of a narrower tube about the core. -/
theorem exists_deepCore_homeomorph_exterior (hf : IsOpenEmbedding f) (hΦ : IsOpenEmbedding Φ)
    (hr : range Φ = (range fun z => f (z, 0))ᶜ) :
    ∃ f₃ : Circle × ℂ → SphereThree, IsOpenEmbedding f₃ ∧
      (range fun z => f₃ (z, 0)) = (range fun z => f (z, 0)) ∧
      Nonempty (deepCore ≃ₜ knotExterior (fun p : SolidTorus => f₃ (p.1, p.2))) := by
  obtain ⟨g, hg, hY, M, hM⟩ := exists_tube_around_core hf hΦ hr
  have hK : ∀ z, f (z, 0) ∈ g '' (univ ×ˢ ball 0 1) := fun z => hY.le fun ⟨y, _, e⟩ =>
    hr.le (mem_range_self y) (e ▸ ⟨z, rfl⟩)
  obtain ⟨r, ⟨hr0, -⟩, hrs⟩ := exists_pos_image_subset hf.continuous
    (hg.isOpenMap _ (isOpen_univ.prod isOpen_ball)) hK
  let f₃ : Circle × ℂ → SphereThree := f ∘ squeezeTube r
  have hf₃ : IsOpenEmbedding f₃ := hf.comp (isOpenEmbedding_squeezeTube r)
  have hcore : (range fun z => f₃ (z, 0)) = range fun z => f (z, 0) := by simp [f₃]
  have hsub : ∀ s : Set (Circle × ℂ), f₃ '' s ⊆ g '' (univ ×ˢ ball 0 1) := fun s => by
    rintro _ ⟨p, -, rfl⟩
    exact hrs ⟨squeezeTube r p,
      ⟨mem_univ _, mem_closedBall_zero_iff.2 (norm_squeezeTube_lt hr0 p).le⟩, rfl⟩
  set C := g ⁻¹' (f₃ '' (univ ×ˢ {0})) with hC
  have hC' : ∀ p, p ∈ C ↔ g p ∈ range fun z => f (z, 0) := fun p => by
    rw [hC, mem_preimage, ← hcore]
    exact ⟨fun ⟨⟨z, w⟩, ⟨_, hw⟩, e⟩ => ⟨z, by rw [mem_singleton_iff] at hw; subst hw; exact e⟩,
      fun ⟨z, e⟩ => ⟨(z, 0), ⟨mem_univ _, rfl⟩, e⟩⟩
  obtain ⟨Θ, hΘ⟩ := exists_puncturedTube_homeomorph hΦ hr hg hY hM hC'
  let j : C(Torus, Torus × Ici (0 : ℝ)) :=
    ⟨fun u => (u, ⟨0, self_mem_Ici⟩), continuous_id.prodMk continuous_const⟩
  let J : ContinuousMap.HomotopyEquiv Torus (Torus × Ici (0 : ℝ)) :=
    { toFun := j
      invFun := ⟨Prod.fst, continuous_fst⟩
      left_inv := by rfl
      right_inv := ⟨{
        toFun := fun x => (x.2.1, ⟨(x.1 : ℝ) * x.2.2, mul_nonneg x.1.2.1 x.2.2.2⟩)
        continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
          (Continuous.subtype_mk (by fun_prop) _)
        map_zero_left := fun x => Prod.ext rfl (Subtype.ext (zero_mul _))
        map_one_left := fun x => Prod.ext rfl (Subtype.ext (one_mul _)) }⟩ }
  let E := (M.toHomotopyEquiv.trans J).trans Θ.toHomotopyEquiv
  have hE : ∀ u, (E.toFun u).1 = boundaryMap u := fun u => by
    have h := hg.injective ((hΘ (M u, ⟨0, self_mem_Ici⟩)).trans (hM u))
    exact Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2)
  obtain ⟨k, hk, hk0, hk1, hkr⟩ := exists_product_of_bijective_nested handleStraightens hg hf₃
    (hsub _) hC.symm E.toFun hE fun x =>
      (FundamentalGroupoidFunctor.equivOfHomotopyEquiv E).fullyFaithfulFunctor.map_bijective _ _
  obtain ⟨Ψ, -, -⟩ :=
    GordonLuecke.exists_homeomorph_knotExterior_of_product hg hk hk0 hkr (hsub _)
  refine ⟨f₃, hf₃, hcore, ⟨(((hΦ.isEmbedding.homeomorphImage deepCore).trans
    (Homeomorph.setCongr ?_)).trans Ψ)⟩⟩
  rw [knotExterior_eq, ← hY, compl_compl]

end Canon.UpperHalfSpace3.FigureEight

namespace Knot

open Canon.UpperHalfSpace3.FigureEight

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- An exterior of a knot isotopic to the figure-eight knot has an ideal triangulation. -/
theorem Tube.exists_isIdeal_exterior_figureEight (hK : K.IsotopicB figureEight.toSphere)
    (T : Tube K) : ∃ G : TuraevViro.GluedTetrahedra T.exterior, G.IsIdeal := by
  obtain ⟨T₀, -, -, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere
    figureEight.toSphere isOpen_univ (Set.subset_univ _)
  have him : figureEight.toPeriodOne.image = Canon.KnotExample.eightKnot.image := by
    refine Set.iUnion_congr fun i => congrArg Set.range (funext fun t => ?_)
    show figureEightCurve (2 * Real.pi * t) = Canon.KnotExample.eightCurve t
    simp only [Canon.KnotExample.eightCurve, Canon.KnotExample.eightRadius, figureEightCurve]
    ring_nf
  have hcar : figureEight.toSphere.carrier = Canon.KnotExample.eightKnot.sphereImage := by
    rw [← Link.sphereImage_toPeriodOne, Canon.Link.sphereImage, Canon.Link.sphereImage, him]
  have hcore : (range fun z => T₀.circleTube 0 (z, 0)) = Canon.KnotExample.eightKnot.sphereImage :=
    (T₀.range_circleTube_core 0).trans (Tube.range_eq_carrier.trans hcar)
  obtain ⟨e⟩ := _root_.Hyperbolic.nonempty_eightKnot_compl_homeomorph_orbitSpace
  have hΦ : IsOpenEmbedding (Subtype.val ∘ e.symm) := IsOpenEmbedding.comp
    (IsOpen.isOpenEmbedding_subtypeVal (hcar ▸ T₀.tubeCore_solidTorus ▸
      (isCompact_range (T₀.isTube_solidTorus.isEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const : Continuous Canon.SolidTorus.core))).isClosed.isOpen_compl))
    e.symm.isOpenEmbedding
  obtain ⟨f₃, hf₃, hcore₃, ⟨h⟩⟩ := exists_deepCore_homeomorph_exterior
    (T₀.isOpenEmbedding_circleTube 0) hΦ (by
      rw [e.symm.surjective.range_comp, Subtype.range_coe, hcore])
  obtain ⟨h'⟩ := Canon.IsTube.nonempty_homeomorph_knotExterior_of_isSmoothTube
    ⟨f₃, hf₃, fun _ => rfl⟩ T₀.isSmoothTube_solidTorus (hcore₃ : _ = _)
  obtain ⟨h''⟩ := T.nonempty_homeomorph_exterior_figureEight hK T₀
  exact nonempty_isIdeal_core
    (((h.trans h').trans (Homeomorph.setCongr T₀.knotExterior_solidTorus)).trans h''.symm)

end Knot

end
