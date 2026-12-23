/-
The cycle rank of a spine is at most the genus.
-/
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.Homfly.GraphBasis.Proofs.Existence.Model
import Canon.Homfly.GraphBasis.Proofs.Spine.Interface
import Canon.Homfly.GraphBasis.Proofs.Spine.Turns
import Canon.Lemmas.RibbonGraph.LegDirection
import Canon.Lemmas.SkeinStructure.GraphBasis.Count.Graph
import Canon.Lemmas.SkeinStructure.GraphBasis.LogPotential
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationLagrangian
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.HandleClasses
import Canon.Other.Proofs.Lemmas.Topology.WindingHom

/-!
# The cycle rank of a spine is at most the genus

The turns of the inner ribbons give classes of the handlebody.  Their restrictions to the surface
lie in an isotropic subspace, of dimension at most the genus, and a combination of them which
vanishes there has a potential, so it comes from a function of the coupons.

## Main results

* `SkeinStructure.GraphBasis.finrank_range_map_le`
* `SkeinStructure.GraphBasis.IsSpine.card_innerRibbon_le`
-/

open Set Function Filter Manifold Topology CategoryTheory MonoidalCategory RibbonGraphB DGGPR
open BordismB Module
open scoped Manifold ContDiff Real

noncomputable section

universe v u

namespace SkeinStructure.GraphBasis

/-- **Half lives.**  The classes of a surface of genus `G` that extend into a filling form a
space of dimension at most `G`. -/
theorem finrank_range_map_le {S : ClosedOrientedManifold 2} [ConnectedSpace S.carrier]
    (W : BordismB (ClosedOrientedManifold.empty 2) S) {G : ℕ}
    (e : S.carrier ≃ₜ (Model.surface G).carrier)
    (out : C(S.carrier, W.carrier)) (hout : ∀ y, out y = W.outEnd y) :
    finrank ℝ (LinearMap.range (Canon.RealFirstCohomology.map out)) ≤ G := by
  let j : C(W.toOther.carrier, W.carrier) :=
    ⟨(Manifold.ModelChange.homeomorph _ W.carrier _).symm,
      (Manifold.ModelChange.homeomorph _ W.carrier _).symm.continuous⟩
  have hj : j.comp (Canon.FiniteGauge.outInclusion W.toOther) = out := by
    ext y
    show W.outCollar (0, y) = out y
    rw [hout]
    refine congrArg W.outCollar (Prod.ext (halfLine_ext ?_) rfl)
    simp [halfLineCoord, halfLineMk]
    rfl
  set L := LinearMap.range (Canon.RealFirstCohomology.map out)
  have hiso : L ≤ S.toOther.cupForm.orthogonal L := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    have h := W.toOther.cupForm_eq_of_extension (Canon.RealFirstCohomology.map j v)
      (Canon.RealFirstCohomology.map j u)
    rw [Subsingleton.elim (Canon.RealFirstCohomology.map (Canon.FiniteGauge.inInclusion W.toOther)
      (Canon.RealFirstCohomology.map j v)) 0, map_zero, LinearMap.zero_apply] at h
    have hmap : ∀ w, Canon.RealFirstCohomology.map (Canon.FiniteGauge.outInclusion W.toOther)
        (Canon.RealFirstCohomology.map j w) = Canon.RealFirstCohomology.map out w := fun w => by
      rw [← hj]
      refine AddMonoidHom.ext fun z => congrArg w ?_
      exact (Canon.singularHomologyMap_comp _ _ z).symm
    rw [hmap, hmap] at h
    exact h.symm
  have hdim := S.toOther.finrank_realFirstCohomology_of_hasEulerChar
    ((Canon.StandardSurface.hasEulerChar_surface G).of_homeomorph e.symm)
  have := Canon.ClosedOrientedManifold.finiteDimensional_realFirstCohomology S.toOther
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal
    (B := S.toOther.cupForm) S.toOther.cupForm_isAlt.isRefl L
  rw [LinearMap.BilinForm.orthogonal_top_eq_bot S.toOther.cupForm_nondegenerate, inf_bot_eq,
    finrank_bot, add_zero, hdim] at h
  have hle : finrank ℝ L ≤ finrank ℝ (S.toOther.cupForm.orthogonal L) :=
    Submodule.finrank_mono hiso
  linarith

/-- The change of the logarithm along a loop is the winding on the class of its curve. -/
theorem pathLogChange_eq_planarWindingHom {X : Type} [TopologicalSpace X] (f : C(X, ℂ))
    (h0 : ∀ x, f x ≠ 0) {x : X} (γ : Path x x) :
    Complex.pathLogChange f γ = (Canon.planarWindingHom f h0
      (Canon.loopHomologyClass γ.circleCurve) : ℂ) * (2 * π * Complex.I) := by
  obtain ⟨k, hk⟩ := Canon.exists_hasLogShift
    (f := fun t : ℝ => f (γ.circleCurve (Circle.exp (2 * π * t)))) (by fun_prop)
    (fun t => by
      show f _ = f _
      rw [mul_add, mul_one, Circle.exp_add, Circle.exp_two_pi, mul_one]) fun t => h0 _
  rw [Canon.planarWindingHom_loopHomologyClass h0 hk]
  obtain ⟨θ, hθ, hexp, hshift⟩ := hk
  rw [show Complex.pathLogChange f γ = θ (1 : ℝ) - θ (0 : ℝ) from
    Complex.logChange_eq (ℓ := fun t : unitInterval => θ t) (hθ.comp continuous_subtype_val)
      fun t => (hexp _).trans (congrArg f (γ.circleCurve_exp t))]
  have := hshift 0
  rw [zero_add] at this
  rw [this, add_sub_cancel_left]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : DecoratedSurface C} [ConnectedSpace S.surface.carrier]
  {M : DecoratedCobordism DecoratedSurface.empty S}

/-- **The cycle rank.**  A spine of a connected surface of genus `G` has at most as many inner
ribbons as `G` and one less than the number of its coupons together. -/
theorem IsSpine.card_innerRibbon_le (hM : M.graph.IsSpine) {G : ℕ}
    (e : S.surface.carrier ≃ₜ (Model.surface G).carrier) :
    Nat.card (InnerRibbon M.graph.diagram.graph) ≤
      G + (M.graph.diagram.graph.coupons - 1) := by
  classical
  rw [Nat.card_eq_fintype_card]
  by_cases hne : M.graph.nhd.Nonempty
  swap
  · have : IsEmpty (InnerRibbon M.graph.diagram.graph) := ⟨fun r => hne ⟨_,
      M.graph.support_subset_nhd (strand_mem_inter_openCube M.graph r
        (left_mem_Icc.2 zero_le_one))⟩⟩
    simp [Fintype.card_eq_zero]
  obtain ⟨h, h0⟩ := IsSpine.exists_homeomorph hM
  choose f hf0 hfr hfo hfp using fun r => exists_turn M.graph h hne r
  have : LocallyPathConnectedSpace M.toBordismB.carrier :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace (2 + 1)) _
  let out : C(S.surface.carrier, M.toBordismB.carrier) :=
    ⟨M.toBordismB.outEnd, M.toBordismB.isOpenEmbedding_outCollar.continuous.comp
      (continuous_const.prodMk continuous_id)⟩
  let v : InnerRibbon M.graph.diagram.graph → Canon.RealFirstCohomology S.surface.carrier :=
    fun r => Canon.RealFirstCohomology.map out
      ((Int.castAddHom ℝ).comp (Canon.planarWindingHom (f r) (hf0 r)))
  let Ψ : (InnerRibbon M.graph.diagram.graph → ℝ) →ₗ[ℝ]
      Canon.RealFirstCohomology S.surface.carrier :=
    ∑ r, (LinearMap.proj r).smulRight (v r)
  let δ : (Fin M.graph.diagram.graph.coupons → ℝ) →ₗ[ℝ]
      (InnerRibbon M.graph.diagram.graph → ℝ) :=
    LinearMap.pi fun r => if ha : M.graph.diagram.graph.annular r.1 = false then
      LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (couponAt ⟨r.1, ha, r.2⟩ true) -
        LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (couponAt ⟨r.1, ha, r.2⟩ false)
      else 0
  have hΨ : finrank ℝ (LinearMap.range Ψ) ≤ G := by
    have : Module.Finite ℝ (Canon.RealFirstCohomology S.surface.carrier) :=
      Canon.ClosedOrientedManifold.finiteDimensional_realFirstCohomology S.surface.toOther
    suffices hle : LinearMap.range Ψ ≤ LinearMap.range (Canon.RealFirstCohomology.map out) from
      (Submodule.finrank_mono hle).trans (finrank_range_map_le M.toBordismB e out fun _ => rfl)
    rintro _ ⟨α, rfl⟩
    simp only [Ψ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply]
    exact Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
  have hδ : finrank ℝ (LinearMap.range δ) ≤ M.graph.diagram.graph.coupons - 1 := by
    have hsum := δ.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at hsum
    rcases Nat.eq_zero_or_pos M.graph.diagram.graph.coupons with hV | hV
    · omega
    have : 0 < finrank ℝ (LinearMap.ker δ) := by
      refine Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨fun _ => 1, ?_⟩, fun h => ?_⟩
      · ext r
        simp only [δ, LinearMap.pi_apply, Pi.zero_apply]
        split_ifs <;> simp
      · simpa using congrFun (congrArg Subtype.val h) ⟨0, hV⟩
    omega
  suffices hker : LinearMap.ker Ψ ≤ LinearMap.range δ by
    have hsum := Ψ.finrank_range_add_finrank_ker
    rw [Module.finrank_pi] at hsum
    have := (Submodule.finrank_mono hker).trans hδ
    omega
  intro α hα
  have hturn : ∀ c : C(Circle, S.surface.carrier), ∑ r, α r *
      (Canon.planarWindingHom (f r) (hf0 r) (Canon.loopHomologyClass (out.comp c)) : ℝ) = 0 := by
    intro c
    have h1 := DFunLike.congr_fun (LinearMap.mem_ker.1 hα) (Canon.loopHomologyClass c)
    simp only [Ψ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smulRight_apply,
      LinearMap.proj_apply] at h1
    rw [← Canon.singularHomologyMap_loopHomologyClass]
    simpa [v, Canon.RealFirstCohomology.map] using h1
  have hloop : ∀ (x : M.toBordismB.carrier) (γ : Path x x), (∀ t, γ t ∉ M.graph.support) →
      pathTurn (fun r => f r) α γ = 0 := by
    intro x γ hγ
    have hc : ∀ z, γ.circleCurve z ∉ M.graph.support := fun z => by
      obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = z := ⟨_, Circle.exp_arg z⟩
      have hper : Circle.exp s = Circle.exp (2 * π * Int.fract (s / (2 * π))) := by
        rw [Int.fract, mul_sub, mul_div_cancel₀ _ (by positivity), Circle.exp_sub,
          show 2 * π * (⌊s / (2 * π)⌋ : ℝ) = (⌊s / (2 * π)⌋ : ℤ) * (2 * π) by ring,
          Circle.exp_int_mul_two_pi, div_one]
      rw [hper, γ.circleCurve_exp ⟨_, Int.fract_nonneg _, (Int.fract_lt_one _).le⟩]
      exact hγ _
    let c₁ : C(Circle, {x : M.toBordismB.carrier // x ∉ M.graph.support}) :=
      ⟨fun z => ⟨γ.circleCurve z, hc z⟩, γ.circleCurve.continuous.subtype_mk _⟩
    let c₂ : C(Circle, S.surface.carrier) :=
      ⟨fun z => (h (c₁ z)).1.1, continuous_subtype_val.comp
        (continuous_fst.comp (h.continuous.comp c₁.continuous))⟩
    have hhom : γ.circleCurve.Homotopic (out.comp c₂) := by
      refine ⟨⟨⟨fun q => (h.symm ((h (c₁ q.2)).1, ⟨(1 - (q.1 : ℝ)) * ((h (c₁ q.2)).2 : ℝ),
        mul_nonneg (sub_nonneg.2 q.1.2.2) (h (c₁ q.2)).2.2.1,
        (mul_le_of_le_one_left (h (c₁ q.2)).2.2.1 (sub_le_self 1 q.1.2.1)).trans_lt
          (h (c₁ q.2)).2.2.2⟩)).1, ?_⟩, fun z => ?_, fun z => ?_⟩⟩
      · have h2 := h.continuous.comp (c₁.continuous.comp (continuous_snd (X := unitInterval)))
        exact continuous_subtype_val.comp (h.symm.continuous.comp ((continuous_fst.comp h2).prodMk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_subtype_val.comp (continuous_snd.comp h2))).subtype_mk _)))
      · simp only [Icc.coe_zero, sub_zero, one_mul, Subtype.coe_eta, Prod.mk.eta,
          h.symm_apply_apply]
        rfl
      · have hp : M.toBordismB.outEnd (h (c₁ z)).1.1 ∉ M.graph.support := fun hm =>
          (h (c₁ z)).1.2 ((M.graph.outEnd_mem_support_iff _).1 hm)
        show (h.symm _).1 = M.toBordismB.outEnd (h (c₁ z)).1.1
        refine congrArg Subtype.val ((h.symm_apply_eq).2 ?_ :
          h.symm _ = (⟨_, hp⟩ : {x // x ∉ M.graph.support}))
        rw [h0 ⟨_, hp⟩ (h (c₁ z)).1 rfl]
        simp
        rfl
    have hclass : ∀ r, Canon.planarWindingHom (f r) (hf0 r)
        (Canon.loopHomologyClass γ.circleCurve) =
        Canon.planarWindingHom (f r) (hf0 r) (Canon.loopHomologyClass (out.comp c₂)) := fun r => by
      rw [Canon.loopHomologyClass_eq_map γ.circleCurve,
        Canon.loopHomologyClass_eq_map (out.comp c₂),
        Canon.Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic hhom]
    have h2 : pathTurn (fun r => f r) α γ = ∑ r, α r * ((Canon.planarWindingHom (f r) (hf0 r)
        (Canon.loopHomologyClass (out.comp c₂)) : ℝ) * (2 * π)) :=
      Finset.sum_congr rfl fun r _ => by
      rw [pathLogChange_eq_planarWindingHom (f r) (hf0 r) γ, hclass r]
      simp
    rw [h2]
    simp only [← mul_assoc, ← Finset.sum_mul, hturn c₂, zero_mul]
  have hloc : ∀ x ∈ M.graph.support, ∃ B, IsOpen B ∧ x ∈ B ∧
      IsPreconnected (B \ M.graph.support) ∧ ∀ r, ∃ ℓ : M.toBordismB.carrier → ℂ,
        ContinuousOn ℓ B ∧ ∀ y ∈ B, Complex.exp (ℓ y) = f r y := by
    intro x hx
    by_cases hc : ∃ c, x ∈ M.graph.chart hne '' (M.graph.diagram.plaque c '' unitSquare)
    · let O : Set M.toBordismB.carrier := ⋂ r, f r ⁻¹' Complex.slitPlane
      have hO : ∀ c, M.graph.chart hne '' (M.graph.diagram.plaque c '' unitSquare) ⊆ O := by
        rintro c _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        exact mem_iInter.2 fun r => by
          show f r _ ∈ Complex.slitPlane
          rw [hfp r c q hq]
          exact Complex.one_mem_slitPlane
      obtain ⟨c, hxc⟩ := hc
      obtain ⟨B, hB, hxB, hBO, hBc⟩ := exists_isPreconnected_diff_graph M.graph
        (isOpen_iInter_of_finite fun r => Complex.isOpen_slitPlane.preimage (f r).continuous)
        hx (hO c hxc) fun _ c _ => hO c
      exact ⟨B, hB, hxB, hBc, fun r => ⟨fun y => Complex.log (f r y),
        (f r).continuous.continuousOn.clog fun y hy => (mem_iInter.1 (hBO hy) r :),
        fun y _ => Complex.exp_log (hf0 r y)⟩⟩
    · obtain ⟨O, hO, hxO, hlog⟩ :=
        exists_isOpen_forall_log (fun r => (f r).continuous) hf0 x
      obtain ⟨B, hB, hxB, hBO, hBc⟩ := exists_isPreconnected_diff_graph M.graph hO hx hxO
        fun _ c hxc => absurd ⟨c, hxc⟩ hc
      exact ⟨B, hB, hxB, hBc, fun r => (hlog r).imp fun ℓ hℓ =>
        ⟨hℓ.1.mono hBO, fun y hy => hℓ.2 y (hBO hy)⟩⟩
  obtain ⟨Φ, hΦ⟩ := exists_pathTurn_eq_sub (fun r => (f r).continuous) hf0
    M.graph.isClosed_support (dense_compl_graph_support M)
    (IsSpine.isPathConnected_compl hM) hloc hloop
  -- the potential is constant on every coupon
  let pt : Fin M.graph.diagram.graph.coupons → ℝ × ℝ → M.toBordismB.carrier := fun c q =>
    M.graph.chart hne (M.graph.diagram.plaque c q)
  have hconst : ∀ c, ∀ q ∈ unitSquare, Φ (pt c q) = Φ (pt c (0, 0)) := by
    intro c q hq
    have hq0 : ((0, 0) : ℝ × ℝ) ∈ unitSquare := ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
    have hseg : ∀ t : unitInterval, AffineMap.lineMap (0, 0) q (t : ℝ) ∈ unitSquare := fun t =>
      ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).lineMap_mem hq0 hq t.2
    let γ : Path (pt c (0, 0)) (pt c q) :=
      { toFun := fun t => pt c (AffineMap.lineMap (0, 0) q (t : ℝ))
        continuous_toFun := ((M.graph.contMDiffOn_chart hne).continuousOn.comp
          (M.graph.diagram.plaque_contDiff c).continuous.continuousOn (fun p hp =>
            M.graph.support_subset_nhd ⟨Or.inr (mem_iUnion.2 ⟨c, p, hp, rfl⟩),
              M.graph.diagram.plaque_mem_openCube c p hp⟩)).comp_continuous
          (AffineMap.lineMap_continuous.comp continuous_subtype_val) hseg
        source' := by simp
        target' := by simp }
    have h3 := hΦ _ _ γ
    have h4 : pathTurn (fun r => f r) α γ = 0 := Finset.sum_eq_zero fun r _ => by
      have h5 : (fun t => f r (γ t)) = fun _ => (1 : ℂ) :=
        funext fun t => hfp r c _ (hseg t)
      simp [Complex.pathLogChange, h5, Complex.logChange_const one_ne_zero]
    linarith
  refine ⟨fun c => Φ (pt c (0, 0)) / (2 * π), funext fun r => ?_⟩
  let γ : Path (M.graph.chart hne (M.graph.diagram.strand r.1 0))
      (M.graph.chart hne (M.graph.diagram.strand r.1 1)) :=
    { toFun := fun t => M.graph.chart hne (M.graph.diagram.strand r.1 t)
      continuous_toFun := ((M.graph.contMDiffOn_chart hne).continuousOn.comp
        (M.graph.diagram.strand_contDiff r.1).continuous.continuousOn fun s hs =>
          M.graph.support_subset_nhd (strand_mem_inter_openCube M.graph r hs)).comp_continuous
        continuous_subtype_val fun t => t.2
      source' := rfl
      target' := rfl }
  have hγ : pathTurn (fun r => f r) α γ = α r * (2 * π) := by
    rw [pathTurn, Finset.sum_eq_single r]
    · have h5 : (fun t => f r (γ t)) =
          fun t : unitInterval => Complex.exp (2 * π * Complex.I * (t : ℝ)) :=
        funext fun t => hfr r t t.2
      simp [Complex.pathLogChange, h5, Complex.logChange_exp_two_pi]
    · intro r' _ hr'
      have h5 : (fun t => f r' (γ t)) = fun _ => (1 : ℂ) :=
        funext fun t => hfo r' r (Ne.symm hr') t t.2
      simp [Complex.pathLogChange, h5, Complex.logChange_const one_ne_zero]
    · simp
  rw [hΦ] at hγ
  simp only [δ, LinearMap.pi_apply]
  by_cases ha : M.graph.diagram.graph.annular r.1 = false
  · have hend : ∀ x, Φ (M.graph.chart hne (M.graph.diagram.strand r.1 (level x))) =
        Φ (pt (couponAt ⟨r.1, ha, r.2⟩ x) (0, 0)) := fun x => by
      obtain ⟨t, ht, hleg⟩ := M.graph.diagram.exists_isLegAt
        (couponAt_mem (IsSpine.legs_bottom hM) ⟨r.1, ha, r.2⟩ x)
      rw [hleg.1]
      exact hconst _ (t, level true) ⟨Ioo_subset_Icc_self ht, by simp [level]⟩
    have h1 := hend true
    have h2 := hend false
    simp only [level, if_true, Bool.false_eq_true, if_false] at h1 h2
    simp only [dif_pos ha, LinearMap.sub_apply, LinearMap.proj_apply]
    rw [← sub_div, ← h1, ← h2]
    field_simp
    linarith
  · rw [dif_neg ha, LinearMap.zero_apply]
    have hper := (M.graph.diagram.annular_periodic r.1 (by simpa using ha)).1 0
    rw [zero_add] at hper
    rw [hper, sub_self] at hγ
    rcases mul_eq_zero.1 hγ.symm with h | h
    · exact h.symm
    · exact absurd h (by positivity)

end SkeinStructure.GraphBasis

end
