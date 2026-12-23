/-
The class of a local modification is determined away from the cube and by compatibility.
-/
import Canon.CGP.ZInvariant
import Canon.Lemmas.CGP.Modification.BigonComplement
import Canon.Lemmas.CGP.Modification.Example
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Lemmas.QuantumGroup.TypicalDegree
import Canon.Lemmas.RibbonGraph.Edge
import Canon.Lemmas.RibbonGraph.SpaceFrame

/-!
# The class of a local modification is unique

Let `(T', ω')` be a local modification of `(T, ω)` in the image of a cube, in a Hausdorff
3-manifold.  Compatibility fixes the value of `ω'` on the meridians of the new edge coloured
`V_α`, whose colour is homogeneous of one degree only.  Together with the values away from the
image of the cube this fixes the class: the closed curves away from the cube and one meridian of
that edge generate the first homology of the complement of `T'`.

## Main results

* `CGP.eq_of_isCompatible_of_map_eq`: two compatible classes of the complement of a modified
  graph which agree away from the image of the cube are equal.
* `CGP.IsProjectiveModification.exists_cube_class_iff`: a local modification comes with an
  embedded cube such that `ω'` is the only compatible class that agrees with `ω` away from it.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB CategoryTheory
  MonoidalCategory Set

noncomputable section

namespace CGP

variable {r : ℕ} [NeZero r] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}

section Parts

variable {K : Set X}

/-- If the part of a graph in `K` is the image of a figure of space, the points of the graph in
`K` are images of points of the figure, and conversely the images are points of the graph. -/
theorem mem_support_iff_of_part_eq_image {T : InManifold (WeightModuleB r) o}
    {β : ℝ × ℝ × ℝ → X}
    {F : Figure (WeightModuleB r)}
    (h : ManifoldFigure.part T.figure K = Figure.image (𝓡∂ (2 + 1)) β F) {x : X} :
    (x ∈ T.support ∧ x ∈ K → x ∈ β '' (Prod.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1)) ∧
      (x ∈ β '' (Prod.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1) → x ∈ T.support) := by
  rw [← Figure.image_fst_union_iUnion_range (I := 𝓡∂ (2 + 1)), ← h, InManifold.support_eq_figure]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩ | hx, hK⟩
    · exact Or.inl ⟨z, ⟨hz, hK⟩, rfl⟩
    · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
      exact Or.inr (mem_iUnion₂.2 ⟨w, ⟨hw, ⟨x, hxw, hK⟩⟩, hxw⟩)
  · rintro (⟨z, hz, rfl⟩ | hx)
    · exact Or.inl ⟨z, hz.1, rfl⟩
    · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
      exact Or.inr (mem_iUnion₂.2 ⟨w, hw.1, hxw⟩)

/-- Two graphs with the same part outside `K` have the same points outside `K`. -/
theorem support_subset_union_of_part_compl_eq {T T' : InManifold (WeightModuleB r) o}
    (h : ManifoldFigure.part T.figure Kᶜ = ManifoldFigure.part T'.figure Kᶜ) :
    T'.support ⊆ T.support ∪ K := by
  intro x hx
  by_cases hK : x ∈ K
  · exact Or.inr hK
  rw [InManifold.support_eq_figure] at hx
  refine Or.inl ?_
  rw [InManifold.support_eq_figure]
  rcases hx with ⟨z, hz, rfl⟩ | hx
  · have h1 : z ∈ (ManifoldFigure.part T.figure Kᶜ).1 := h ▸ ⟨hz, hK⟩
    exact Or.inl ⟨z, h1.1, rfl⟩
  · obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
    have h1 : w ∈ (ManifoldFigure.part T.figure Kᶜ).2 := h ▸ ⟨hw, x, hxw, hK⟩
    exact Or.inr (mem_iUnion₂.2 ⟨w, h1.1, hxw⟩)

end Parts

variable {N : Set (ℝ × ℝ × ℝ)} {β : ℝ × ℝ × ℝ → X}

/-- An orientation-preserving smooth map of an open set of space into a 3-manifold carries open
subsets to open sets. -/
theorem isOpen_image_of_preservesAt (hN : IsOpen N)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ β N)
    (hβo : ∀ p ∈ N,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o β p)
    {U : Set (ℝ × ℝ × ℝ)} (hUN : U ⊆ N) (hU : IsOpen U) : IsOpen (β '' U) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨p, hp, rfl⟩
  have hsurj : Function.Surjective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β p) := by
    obtain ⟨L, hL, -⟩ := hβo p (hUN hp)
    intro v
    obtain ⟨u, hu⟩ := L.surjective v
    exact ⟨u, (hL u).symm.trans hu⟩
  rw [← Manifold.map_nhds_eq_of_surjective_mfderiv
    (((hβ p (hUN hp)).contMDiffAt (hN.mem_nhds (hUN hp))).of_le (by simp)) hsurj
    (BoundarylessManifold.isInteriorPoint)]
  exact Filter.image_mem_map (hU.mem_nhds hp)

section Meridian

variable {P V W : WeightModuleB r} {f : P ⟶ V ⊗ W} {g : V ⊗ W ⟶ P}

/-- The leg of `Γ` coloured `V` passes upwards through the point `(1 / 2, 1 / 4, 1 / 2)`. -/
theorem exists_mem_figure_bigon_left :
    ∃ z ∈ (RibbonDiagramB.bigon f g).figure.1, z.1 = (1 / 2, 1 / 4, 1 / 2) ∧ z.2.2.2 = V ∧
      ∃ s : ℝ, 0 < s ∧ z.2.1 = (0, 0, s) := by
  have hmem : ∃ z ∈ (RibbonDiagramB.bigon f g).figure.1, z.1 = (1 / 2, 1 / 4, 1 / 2) := by
    have h := ribbon_mem_bigonPoints f g (y := 1 / 4) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
      (Or.inl (by rw [bigonWidth_half]; norm_num))
    rcases h with ⟨z, hz, hzq⟩ | h
    · exact ⟨z, hz, hzq⟩
    · obtain ⟨w, hw, x, hx⟩ := mem_iUnion₂.1 h
      obtain ⟨b, hb⟩ := eq_of_mem_figure_bigon_snd f g hw
      rw [hb] at hx
      obtain ⟨⟨a, c⟩, _, hc0, hc1⟩ := x
      have h3 : (squeeze b (RibbonDiagramB.square (a, c))).2.2 = 1 / 2 := congrArg (·.2.2) hx
      dsimp only at hc0 hc1
      cases b <;> simp [squeeze, RibbonDiagramB.square, level] at h3 <;> exfalso <;> linarith
  obtain ⟨z, hz, hzq⟩ := hmem
  refine ⟨z, hz, hzq, ?_⟩
  rcases mem_figure_bigon f g hz with ⟨-, t, -, h⟩ | ⟨hV, t, -, h, s, hs, hu⟩ |
    ⟨-, t, -, h, -⟩
  · rw [hzq] at h
    norm_num at h
  · refine ⟨hV, s, hs, ?_⟩
    rw [hzq] at h
    obtain rfl : (1 / 2 : ℝ) = t := congrArg (·.2.2) h
    have h0 : bigonSlope (1 / 2) = 0 := by
      rw [bigonSlope_of_le le_rfl, deriv_smoothStep_of_gt (by norm_num)
        (by norm_num : (2 / 3 : ℝ) < 6 * (1 / 2) - 2), mul_zero]
    rw [hu, h0]
    simp
  · rw [hzq] at h
    obtain rfl : (1 / 2 : ℝ) = t := congrArg (·.2.2) h
    rw [bigonWidth_half] at h
    norm_num at h

/-- The points of `Γ` lie in the cube. -/
theorem bigonPoints_subset_Icc : bigonSupport f g ⊆ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  obtain ⟨Λ, hΛ⟩ := (RibbonDiagramB.bigon f g).isDrawn
  have hsub := Λ.figure_subset_cube
  rw [hΛ] at hsub
  rintro q (⟨z, hz, rfl⟩ | hq)
  · exact hsub.1 z hz
  · obtain ⟨w, hw, u, rfl⟩ := mem_iUnion₂.1 hq
    exact interior_subset (openCube_subset_interior_cube (hsub.2 w hw u))

/-- The affine map of space whose flat disc is a small disc across the leg coloured `V`. -/
def leftFrame (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 4, 1 / 2) + (1 / 16 : ℝ) • p

/-- The derivative of the affine map multiplies vectors by `1 / 16`. -/
theorem hasFDerivAt_leftFrame (p : ℝ × ℝ × ℝ) :
    HasFDerivAt leftFrame ((1 / 16 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p :=
  ((hasFDerivAt_id p).const_smul (1 / 16 : ℝ)).const_add _

/-- The affine map is smooth. -/
theorem contDiff_leftFrame : ContDiff ℝ ∞ leftFrame :=
  contDiff_const.add (contDiff_id.const_smul (1 / 16 : ℝ))

variable {T : InManifold (WeightModuleB r) o}

/-- **The meridian of the new edge.**  The small circle around the leg coloured `V` at the
middle height is a meridian of an edge coloured `V` of a graph which is `Γ` in the cube. -/
theorem exists_isEdge_isMeridian_leftCircle (hN : IsOpen N)
    (hcube : Icc (0 : ℝ × ℝ × ℝ) 1 ⊆ N)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ β N) (hinj : InjOn β N)
    (hβo : ∀ p ∈ N,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o β p)
    (hpart : ManifoldFigure.part T.figure (β '' Icc 0 1) =
      Figure.image (𝓡∂ (2 + 1)) β (RibbonDiagramB.bigon f g).figure)
    (e : C(↥leftTube, ↥(T.support)ᶜ)) (he : ∀ q, (e q : X) = β q) :
    ∃ d : Set X, T.IsEdge d V ∧ T.IsMeridian d (e.comp leftCircle) := by
  obtain ⟨z, hz, hzq, hzV, s, hs, hu⟩ := exists_mem_figure_bigon_left (f := f) (g := g)
  have hzs : (⟨β z.1, mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β z.1 z.2.1,
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β z.1 z.2.2.1, z.2.2.2⟩ :
      Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) ∈
        (ManifoldFigure.part T.figure (β '' Icc 0 1)).1 := by
    rw [hpart]
    exact ⟨z, hz, rfl⟩
  obtain ⟨d, hd, hdV⟩ := T.exists_isEdge_of_mem_strands hzs.1
  rw [hzV] at hdV
  have h0 : leftFrame 0 = z.1 := by
    rw [hzq]
    simp [leftFrame]
  refine ⟨d, hdV, leftFrame ⁻¹' N, β ∘ leftFrame, hN.preimage contDiff_leftFrame.continuous,
    fun w hw => hcube ?_,
    hβ.comp contDiff_leftFrame.contMDiff.contMDiffOn fun _ h => h,
    fun p hp q hq hpq => ?_, fun p hp => ?_, fun w hw hmem => ?_, ?_, fun u => ?_⟩
  · have h1 := mem_closedBall_zero_iff.1 hw
    have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans h1)
    have him := abs_le.1 ((Complex.abs_im_le_norm w).trans h1)
    simp only [leftFrame, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mem_Icc, Prod.le_def,
      Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
    exact ⟨⟨by linarith, by linarith, by norm_num⟩, by linarith, by linarith, by norm_num⟩
  · have h1 := hinj hp hq hpq
    simpa [leftFrame] using h1
  · refine (hβo _ hp).comp (preservesAt_space_of_det3_pos ?_)
      (((hβ _ hp).contMDiffAt (hN.mem_nhds hp)).mdifferentiableAt (by simp))
      (contDiff_leftFrame.contMDiff.mdifferentiableAt (by simp))
    rw [(hasFDerivAt_leftFrame p).fderiv]
    norm_num [det3]
  · have h1 := mem_closedBall_zero_iff.1 hw
    have hre := abs_le.1 ((Complex.abs_re_le_norm w).trans h1)
    have him := abs_le.1 ((Complex.abs_im_le_norm w).trans h1)
    have hI : leftFrame (w.re, w.im, 0) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 := by
      simp only [leftFrame, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mem_Icc, Prod.le_def,
        Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one]
      exact ⟨⟨by linarith, by linarith, by norm_num⟩, by linarith, by linarith, by norm_num⟩
    obtain ⟨q, hq, hqe⟩ := (mem_support_iff_of_part_eq_image hpart).1
      ⟨hmem, mem_image_of_mem β hI⟩
    obtain ⟨hx, h2⟩ := mem_bigonPoints_cases f g hq
    have hqN : q ∈ N := hcube (bigonPoints_subset_Icc hq)
    have heq := hinj hqN (hcube hI) hqe
    rw [heq] at hx h2
    simp only [leftFrame, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero,
      bigonWidth_half] at hx h2
    refine Complex.ext (show w.re = 0 by linarith) (show w.im = 0 from ?_)
    rcases h2 with ⟨h, -⟩ | ⟨-, h | h⟩ | ⟨-, h | h⟩
    · linarith
    · norm_num at h
    · norm_num at h
    · linarith
    · linarith
  · refine ⟨V, (0, 0, 16 * s), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) β z.1 z.2.2.1, hdV,
      ?_, by positivity, ?_⟩
    · show β (leftFrame 0) ∈ d
      rw [h0]
      exact hd
    · refine Eq.mpr (congrArg (· ∈ T.strands) ?_) hzs.1
      refine sigma_tangent_ext (congrArg β h0) (Prod.ext ?_ (Prod.ext rfl hzV.symm))
      refine (mfderiv_comp_apply_of_eq h0
        (((hβ _ (hcube ?_)).contMDiffAt (hN.mem_nhds (hcube ?_))).mdifferentiableAt (by simp))
        (hasFDerivAt_leftFrame 0).differentiableAt _).trans ?_
      · rw [hzq]; norm_num [mem_Icc, Prod.le_def]
      · rw [hzq]; norm_num [mem_Icc, Prod.le_def]
      · rw [(hasFDerivAt_leftFrame 0).fderiv, hu]
        simp
        rfl
  · show (e (leftCircle u) : X) = β (leftFrame ((u : ℂ).re, (u : ℂ).im, 0))
    rw [he]
    refine congrArg β ?_
    show tubePoint leftCurve (1 / 16) (1 / 2) u = _
    rw [tubePoint, leftCurve, bigonWidth_half]
    simp only [leftFrame, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero]
    norm_num

end Meridian

variable [T2Space X]

/-- **Uniqueness.**  Let the graph `T'` be `Γ_α` in the image of the cube.  Two classes of its
complement with which it is compatible, and which agree away from the image of the cube, are
equal. -/
theorem eq_of_isCompatible_of_map_eq {T' : InManifold (WeightModuleB r) o}
    {P W : WeightModuleB r} {α : ℂ} {f : P ⟶ typicalModule r α ⊗ W}
    {g : typicalModule r α ⊗ W ⟶ P} (hN : IsOpen N) (hcube : cube ⊆ N)
    (hβ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ β N) (hinj : InjOn β N)
    (hβo : ∀ p ∈ N,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt o β p)
    (hpart : ManifoldFigure.part T'.figure (β '' cube) =
      Figure.image (𝓡∂ (2 + 1)) β (RibbonDiagramB.bigon f g).figure)
    (i : C(↥(T'.support ∪ β '' cube)ᶜ, ↥(T'.support)ᶜ)) (hi : ∀ y, (i y : X) = y)
    {w₁ w₂ : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h₁ : IsCompatible r T' w₁) (h₂ : IsCompatible r T' w₂)
    (hout : singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 i w₁ =
      singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 i w₂) : w₁ = w₂ := by
  revert hcube hpart i
  rw [cube_eq_Icc]
  intro hcube hpart i hi hout
  have hcont : ContinuousOn β N := hβ.continuousOn
  have hSΓ : ∀ q ∈ Icc (0 : ℝ × ℝ × ℝ) 1, β q ∈ T'.support ↔ q ∈ bigonSupport f g := by
    refine fun q hq => ⟨fun h => ?_, fun h =>
      (mem_support_iff_of_part_eq_image hpart).2 (mem_image_of_mem β h)⟩
    obtain ⟨p, hp, hpe⟩ := (mem_support_iff_of_part_eq_image hpart).1 ⟨h, mem_image_of_mem β hq⟩
    exact hinj (hcube (bigonPoints_subset_Icc hp)) (hcube hq) hpe ▸ hp
  have hLI : leftTube ⊆ Icc (0 : ℝ × ℝ × ℝ) 1 :=
    curveTube_subset_Icc le_rfl (by norm_num) (by norm_num) (by norm_num)
  let e : C(↥leftTube, ↥(T'.support)ᶜ) :=
    ⟨fun q => ⟨β q, fun h => notMem_bigonPoints_of_mem_leftTube f g q.2
      ((hSΓ q (hLI q.2)).1 h)⟩,
      (hcont.comp_continuous continuous_subtype_val fun q => hcube (hLI q.2)).subtype_mk _⟩
  obtain ⟨d, hd, hμ⟩ :=
    exists_isEdge_isMeridian_leftCircle hN hcube hβ hinj hβo hpart e fun _ => rfl
  have hmer : ∀ {w}, IsCompatible r T' w →
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop (e.comp leftCircle)) w =
          ((α + r - 1 : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) := fun h =>
    (hasDegree_typicalModule_iff r α _).1 (h d _ hd _ hμ)
  refine sub_eq_zero.1 (eq_zero_of_map_compl_cube_of_evalLoop_leftCircle f g hN hcube hcont hinj
    (fun U hUN hU => isOpen_image_of_preservesAt hN hβ hβo hUN hU)
    T'.isCompact_support.isClosed hSΓ (w₁ - w₂) i hi ?_ e (fun _ => rfl) ?_)
  · rw [map_sub, hout, sub_self]
  · rw [map_sub, hmer h₁, hmer h₂, sub_self]

/-- **The class of a local modification is unique.**  In a Hausdorff manifold a local
modification comes with an embedded cube such that `ω'` is the only class of the complement of
`T'` which is compatible with `T'` and agrees with `ω` away from the image of the cube. -/
theorem IsProjectiveModification.exists_cube_class_iff {T T' : InManifold (WeightModuleB r) o}
    {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    {w' : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
    (h : IsProjectiveModification T w T' w') :
    ∃ (β : ℝ × ℝ × ℝ → X) (ι : C(↥(T.support ∪ β '' cube)ᶜ, ↥(T.support)ᶜ))
        (ι' : C(↥(T.support ∪ β '' cube)ᶜ, ↥(T'.support)ᶜ)),
      ContinuousOn β cube ∧ InjOn β cube ∧ (∀ y, (ι y : X) = y) ∧ (∀ y, (ι' y : X) = y) ∧
        ∀ v : singularCohomologyB ℤ ↥(T'.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1,
          IsCompatible r T' v ∧
              singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι w =
                singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 ι' v ↔
            v = w' := by
  obtain ⟨P, W, α, f, g, N, β, -, -, -, hN, hcube, hβ, hinj, hβo, hpT, hpart, hpc,
    ⟨ι, ι', hι, hι', hw⟩, hcompat⟩ := h
  refine ⟨β, ι, ι', hβ.continuousOn.mono hcube, hinj.mono hcube, hι, hι',
    fun v => ⟨fun ⟨hv, hvw⟩ => ?_, fun hv => hv ▸ ⟨hcompat, hw⟩⟩⟩
  let i : C(↥(T'.support ∪ β '' cube)ᶜ, ↥(T'.support)ᶜ) :=
    ⟨fun y => ⟨y, fun h => y.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
  have hsub : T.support ⊆ T'.support ∪ β '' cube := support_subset_union_of_part_compl_eq hpc.symm
  let k : C(↥(T'.support ∪ β '' cube)ᶜ, ↥(T.support ∪ β '' cube)ᶜ) :=
    ⟨fun y => ⟨y, fun h => h.elim (fun h => y.2 (hsub h)) fun h => y.2 (Or.inr h)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hk : i = ι'.comp k := ContinuousMap.ext fun y => Subtype.ext (hι' (k y)).symm
  refine eq_of_isCompatible_of_map_eq hN hcube hβ hinj hβo hpart i (fun _ => rfl) hv hcompat ?_
  rw [hk, singularCohomologyB.map_comp, LinearMap.comp_apply, LinearMap.comp_apply,
    hvw.symm.trans hw]

end CGP
