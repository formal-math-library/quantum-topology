/-
Almost complex structures in the coordinates given by a curve and its normal discs.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphCriterion

/-!
# Almost complex structures on normal discs

The points of a holomorphic curve and its normal discs are coordinates of `ℝ × M` near the curve.
In these coordinates a smooth structure is smooth, and at the points of the curve the structure of
the symplectisation is the standard one.

## Main results

* `EmbeddedContact.modelDeriv_constantMove`: the derivative of the coordinates.
* `EmbeddedContact.IsNormalBox.contDiffOn_normalStructure`: smooth structures are smooth.
* `EmbeddedContact.normalStructure_zero`: the structure at the points of the curve.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes FloerAnalysis Manifold Manifold3 Metric Set
open GaugeAnalysis (curveDeriv_mul_I)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {e : v.Domain → ℝ × Space}
  {E : TangentBundle (𝓡 3) M → M} {Y : v.Domain → ℂ} {z : v.Domain} {r : ℝ} {x₀ : M}
  {κ : ℂ → v.Domain} {Ω : Set ℂ} {ζ w : ℂ}

section Boxes

variable (h : IsNormalBox α J E v e Y r x₀ κ Ω) (hζ : ζ ∈ Ω) (hw : ‖w‖ < r)
include h hζ hw

/-- A structure in the coordinates given by the curve and its normal discs, in a chart. -/
theorem IsNormalBox.normalStructure_eq (X : M → ℝ × Space →L[ℝ] ℝ × Space) :
    let G := normalDerivInChart α J E v e Y x₀ (κ ζ) w
    normalStructure α J X E v e Y (κ ζ) w =
      G.2.inverse.comp ((chartStructure X x₀ G.1).comp G.2) := by
  intro G
  have hG : G.2.IsInvertible := (h.isBoundedMap.mapsTo (x := (ζ, w)) ⟨hζ, mem_ball_zero_iff.2 hw⟩).2
  have hD := h.isInvertible_normalDeriv hζ hw
  set D := normalDeriv α J E v e Y (κ ζ) w
  refine ContinuousLinearMap.ext fun a => hG.injective ?_
  have h1 : G.2 (G.2.inverse.comp ((chartStructure X x₀ G.1).comp G.2) a) =
      chartStructure X x₀ G.1 (G.2 a) := hG.self_apply_inverse _
  refine Eq.trans ?_ (h1.trans (chartStructure_lineChange (h.mem_source hζ hw) X (D a))).symm
  exact congrArg (lineChange _ x₀ _) (hD.self_apply_inverse _)

end Boxes

theorem map_constantMove_zero (hE : IsLocalAddition E) :
    (constantMove α J E v e 0).map = v.map := funext fun z => by
  change ((v.map z).1 + (complexLine α J (v.map z).2 (e z) 0).1,
    E ⟨(v.map z).2, (complexLine α J (v.map z).2 (e z) 0).2⟩) = v.map z
  rw [map_zero]
  exact Prod.ext (add_zero _) (hE.apply_zero _)

/-- The derivative at the points of the curve. -/
theorem normalDeriv_zero (hE : IsLocalAddition E) (c d : ℂ) :
    normalDeriv α J E v e Y z 0 (c, d) =
      curveDeriv v z (Y z * c) + complexLine α J (v.map z).2 (e z) d := by
  set x := (v.map z).2
  set L := complexLine α J x (e z)
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun w => (v.map z).1 + (L w).1) 0
      ((ContinuousLinearMap.fst ℝ ℝ Space).comp L) :=
    (((ContinuousLinearMap.fst ℝ ℝ Space).comp L).hasFDerivAt.const_add _).hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, Space) (fun w => (L w).2) 0
      ((ContinuousLinearMap.snd ℝ ℝ Space).comp L) :=
    ((ContinuousLinearMap.snd ℝ ℝ Space).comp L).hasFDerivAt.hasMFDerivAt
  have h0 : (L 0).2 = 0 := congrArg Prod.snd (map_zero L)
  have h3 : MDifferentiableAt 𝓘(ℝ, Space) (𝓡 3) (fun w : Space => E ⟨x, w⟩) (L 0).2 := by
    rw [h0]
    have h6 : ContMDiffAt 𝓘(ℝ, Space) (𝓡 3).tangent ∞
        (fun w : Space => (⟨x, w⟩ : TangentBundle (𝓡 3) M)) 0 :=
      Bundle.contMDiffAt_totalSpace.2 ⟨contMDiffAt_const,
        contMDiffAt_id.congr_of_eventuallyEq (.of_forall fun w =>
          tangentCoordChange_self (mem_extChartAt_source x))⟩
    exact (ContMDiffAt.comp (0 : Space) (hE.contMDiffAt x).self_of_nhds h6).mdifferentiableAt
      (by simp)
  have h4 := h3.hasMFDerivAt.comp 0 h2
  have h5 : curveDeriv (planeMap ∅ fun w => (constantMove α J E v e w).map z) (0 : ℂ) d = L d := by
    refine Prod.ext (DFunLike.congr_fun h1.mfderiv d) ((DFunLike.congr_fun h4.mfderiv d).trans ?_)
    change mfderiv 𝓘(ℝ, Space) (𝓡 3) (fun w : Space => E ⟨x, w⟩) (L 0).2 (L d).2 = (L d).2
    rw [h0]
    exact hE.mfderiv_zero x _
  exact congrArg₂ (· + ·) (congrArg (fun f : v.Domain → ℝ × M =>
    curveDeriv { v with map := f } z (Y z * c)) (map_constantMove_zero hE)) h5

/-- The derivative of the map given by a coordinate of the surface and the normal discs. -/
theorem modelDeriv_constantMove {b : ℂ → ℂ} (hκ : IsCoordinate v Y κ b Ω) (hζ : ζ ∈ Ω)
    (hG : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun q : v.Domain × ℂ => (constantMove α J E v e q.2).map q.1) (κ ζ, w)) (x : ℂ × ℂ) :
    (fderiv ℝ (fun q : ℂ × ℂ => ((constantMove α J E v e q.2).map (κ q.1)).1) (ζ, w) x,
      modelDeriv (fun q : ℂ × ℂ => ((constantMove α J E v e q.2).map (κ q.1)).2) (ζ, w) x) =
      normalDeriv α J E v e Y (κ ζ) w (conj (b ζ) * x.1, x.2) := by
  have h0 := ((hκ.contMDiffOn.contMDiffAt (hκ.isOpen.mem_nhds hζ)).mdifferentiableAt
    (by simp)).hasMFDerivAt
  have h1 := (HasMFDerivAt.comp (f := Prod.fst) (ζ, w) h0
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (ζ, w))).hasMFDerivAt).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (ζ, w))).hasMFDerivAt
  have h2 := HasMFDerivAt.comp (f := fun q : ℂ × ℂ => (κ q.1, q.2)) (ζ, w) hG.fst.hasMFDerivAt h1
  have h3 := HasMFDerivAt.comp (f := fun q : ℂ × ℂ => (κ q.1, q.2)) (ζ, w) hG.snd.hasMFDerivAt h1
  have h4 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ ζ x.1 = Y (κ ζ) * (conj (b ζ) * x.1) :=
    (hκ.mfderiv_apply hζ x.1).trans (by ring)
  rw [← mfderiv_eq_fderiv]
  refine Prod.ext ((DFunLike.congr_fun h2.mfderiv x).trans
    ((mfderiv_prod_eq_add_apply hG.fst).trans ?_)) ((DFunLike.congr_fun h3.mfderiv x).trans
      ((mfderiv_prod_eq_add_apply hG.snd).trans ?_))
  · exact congrArg (fun a : ℂ => (constantMove α J E v e w).heightDeriv (κ ζ) a +
      Parametrisation.heightDeriv (planeMap ∅ fun w => (constantMove α J E v e w).map (κ ζ)) w x.2)
        h4
  · exact congrArg (fun a : ℂ => (constantMove α J E v e w).projDeriv (κ ζ) a +
      Parametrisation.projDeriv (planeMap ∅ fun w => (constantMove α J E v e w).map (κ ζ)) w x.2) h4

theorem contDiff_planeTerm {n : WithTop ℕ∞} :
    ContDiff ℝ n fun y : (ℂ × ℂ →L[ℝ] ℂ × ℂ) × ℂ × ℂ => planeTerm y.1 y.2 := by
  have h1 : ContDiff ℝ n fun y : (ℂ × ℂ →L[ℝ] ℂ × ℂ) × ℂ × ℂ => y.1 (1, y.2.1) := by fun_prop
  have h2 := (ofRealCLM.comp reCLM).contDiff.comp h1.fst
  have h3 := (ofRealCLM.comp imCLM).contDiff.comp h1.fst
  have h4 : ContDiff ℝ n fun y : (ℂ × ℂ →L[ℝ] ℂ × ℂ) × ℂ × ℂ => y.2.1 := by fun_prop
  have h5 : ContDiff ℝ n fun y : (ℂ × ℂ →L[ℝ] ℂ × ℂ) × ℂ × ℂ => y.2.2 := by fun_prop
  exact (h4.add (contDiff_const.mul h5)).add
    (contDiff_const.mul ((h1.snd.sub (h2.mul h4)).sub (h3.mul h5)))

section Boxes

variable (h : IsNormalBox α J E v e Y r x₀ κ Ω)
include h

theorem IsNormalBox.isOpen : IsOpen (Ω ×ˢ ball (0 : ℂ) r) :=
  let ⟨_, hκ, _⟩ := h.exists_isCoordinate
  hκ.isOpen.prod isOpen_ball

theorem IsNormalBox.isBoundedMap_inverse : IsBoundedMap (Ω ×ˢ ball 0 r) univ
    fun x : ℂ × ℂ => (normalDerivInChart α J E v e Y x₀ (κ x.1) x.2).2.inverse :=
  h.isBoundedMap.comp h.isOpen (g := fun y => y.2.inverse) (fun y hy =>
    (hy.2.contDiffAt_map_inverse.comp y contDiffAt_snd).contDiffWithinAt)
      ((isOpen_extChartAt_target x₀).prod isOpen_isInvertible) (mapsTo_univ _ _)

/-- Smooth structures are smooth in the coordinates given by the curve and its normal discs. -/
theorem IsNormalBox.contDiffOn_normalStructure {X : M → ℝ × Space →L[ℝ] ℝ × Space}
    (hX : ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target) :
    ContDiffOn ℝ ∞ (fun x : ℂ × ℂ => normalStructure α J X E v e Y (κ x.1) x.2)
      (Ω ×ˢ ball 0 r) :=
  have hG := h.isBoundedMap.contDiffOn
  (h.isBoundedMap_inverse.contDiffOn.clm_comp ((hX.comp hG.fst fun _ hx =>
    (h.isBoundedMap.mapsTo hx).1).clm_comp hG.snd)).congr fun _ hx =>
      h.normalStructure_eq hx.1 (mem_ball_zero_iff.1 hx.2) X

/-- Bounds for the derivatives of structures in these coordinates. -/
theorem IsNormalBox.hasUniformDerivBounds_normalStructure {ι : Type*} {n : ℕ∞} {U : Set Space}
    (hU : IsOpen U) {X : ι → M → ℝ × Space →L[ℝ] ℝ × Space}
    (hX : HasUniformDerivBounds n (fun i => chartStructure (X i) x₀) U)
    (hm : ∀ x ∈ Ω ×ˢ ball (0 : ℂ) r, (normalDerivInChart α J E v e Y x₀ (κ x.1) x.2).1 ∈ U) :
    HasUniformDerivBounds n (fun i (x : ℂ × ℂ) => normalStructure α J (X i) E v e Y (κ x.1) x.2)
      (Ω ×ˢ ball 0 r) := by
  have hB := h.isOpen.uniqueDiffOn (𝕜 := ℝ)
  have hG := (h.isBoundedMap.1.comp_index fun _ : ι => ()).of_le (le_top (a := n))
  have hI := (h.isBoundedMap_inverse.1.comp_index fun _ : ι => ()).of_le (le_top (a := n))
  have hX' := hX.comp (hG.clm_comp (.fst ℝ _ _) hB) hU.uniqueDiffOn hB fun _ => hm
  exact (hI.bilinear (hX'.bilinear (hG.clm_comp (.snd ℝ _ _) hB) (ContinuousLinearMap.compL ℝ _ _ _)
    hB) (ContinuousLinearMap.compL ℝ _ _ _) hB).congr fun i _ hx =>
      h.normalStructure_eq hx.1 (mem_ball_zero_iff.1 hx.2) (X i)

/-- Bounds for the derivatives of functions of structures and of vectors. -/
theorem IsNormalBox.hasUniformDerivBounds_comp {ι Z : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] {n : ℕ∞} {g : (ℂ × ℂ →L[ℝ] ℂ × ℂ) × ℂ × ℂ → Z} (hg : ContDiff ℝ n g)
    {X : ι → M → ℝ × Space →L[ℝ] ℝ × Space}
    (hX : HasUniformDerivBounds n (fun i (x : ℂ × ℂ) =>
      normalStructure α J (X i) E v e Y (κ x.1) x.2) (Ω ×ˢ ball 0 r)) :
    HasUniformDerivBounds n (fun i (x : ℂ × ℂ × ℂ × ℂ) =>
      g (normalStructure α J (X i) E v e Y (κ x.1) x.2.1, x.2.2)) (Ω ×ˢ ball 0 r) := by
  obtain ⟨_, hκ, -⟩ := h.exists_isCoordinate
  have hB : UniqueDiffOn ℝ (Ω ×ˢ ball (0 : ℂ × ℂ × ℂ) r) :=
    (hκ.isOpen.prod isOpen_ball).uniqueDiffOn
  have h1 := hX.comp_affine h.isOpen.uniqueDiffOn hB (fun _ => (ContinuousLinearMap.fst ℝ ℂ _).prod
    ((ContinuousLinearMap.fst ℝ ℂ _).comp (.snd ℝ ℂ _))) (fun _ => 0) (fun _ => le_rfl)
    fun _ x hx => by
      have h2 : ‖x.2.1‖ < r := (norm_fst_le x.2).trans_lt (mem_ball_zero_iff.1 hx.2)
      simpa [h2] using hx.1
  have h2 := (HasUniformDerivBounds.of_clm (ι := ι) (n := n) (ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ))
    (isBounded_ball (x := 0) (r := r)) isOpen_ball.uniqueDiffOn).comp_affine
      isOpen_ball.uniqueDiffOn hB (fun _ => ContinuousLinearMap.snd ℝ ℂ _) (fun _ => 0)
        (fun _ => le_rfl) fun _ x hx => by simpa using hx.2
  have h3 := h1.prodMk h2 hB
  obtain ⟨R, -, hR⟩ := h3.exists_norm_le
  have h4 := (HasUniformDerivBounds.of_contDiffOn_isCompact (ι := ι) (n := n)
    hg.contDiffOn uniqueDiffOn_univ (isCompact_closedBall 0 (R + 1))
    (subset_univ _) ball_subset_closedBall isOpen_ball.uniqueDiffOn).comp h3
      isOpen_ball.uniqueDiffOn hB fun i x hx => mem_ball_zero_iff.2
        ((hR i x hx).trans_lt (lt_add_one R))
  simpa using h4

/-- Bounds for the derivatives of the terms of the equations. -/
theorem IsNormalBox.hasUniformDerivBounds_graphTerm {ι : Type*} {n : ℕ∞}
    {X : ι → M → ℝ × Space →L[ℝ] ℝ × Space}
    (hX : HasUniformDerivBounds n (fun i (x : ℂ × ℂ) =>
      normalStructure α J (X i) E v e Y (κ x.1) x.2) (Ω ×ˢ ball 0 r)) :
    HasUniformDerivBounds n (fun i (x : ℂ × ℂ × ℂ × ℂ) =>
      graphTerm α J (X i) E v e Y (κ x.1) x.2) (Ω ×ˢ ball 0 r) :=
  h.hasUniformDerivBounds_comp contDiff_planeTerm hX

end Boxes

/-- At the points of the curve the coordinates are complex. -/
theorem normalStructure_zero (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hE : IsLocalAddition E) (hv : v.IsHolomorphicAt α J z)
    (hD : (normalDeriv α J E v e Y z 0).IsInvertible) (x : ℂ × ℂ) :
    normalStructure α J (complexStructure α J) E v e Y z 0 x = (I * x.1, I * x.2) := by
  refine hD.injective ((hD.self_apply_inverse _).trans ?_)
  have h1 : ((constantMove α J E v e 0).map z).2 = (v.map z).2 :=
    congrArg Prod.snd (congrFun (map_constantMove_zero hE) z)
  rw [h1]
  change complexStructure α J (v.map z).2 (normalDeriv α J E v e Y z 0 (x.1, x.2)) = _
  rw [normalDeriv_zero hE, normalDeriv_zero hE, map_add, complexStructure_complexLine hα hJ,
    ← curveDeriv_mul_I hα hJ hv, mul_left_comm]

end EmbeddedContact
