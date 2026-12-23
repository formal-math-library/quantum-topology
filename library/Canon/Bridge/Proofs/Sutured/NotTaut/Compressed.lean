/-
The raised surface compressed along an essential loop that dies in the manifold.
-/
import Canon.Bridge.Proofs.Sutured.EndFlow.InteriorModel
import Canon.Bridge.Proofs.Sutured.NotTaut.CompressedParts
import Canon.Bridge.Proofs.Sutured.NotTaut.RaisedSurface
import Canon.Lemmas.SingularHomology.SphereSquareCircle
import Canon.Lemmas.Topology.DiscCone
import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelCompression
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.CompressEuler

/-!
# A compressible upper surface

If a loop of `R₊` is essential there and null-homotopic in the manifold, a disc bounded by it,
pushed below the raised surface, gives a compression of that surface in the interior.  The
compressed surface is again the zero level of a straight sided height; its Euler characteristic is
two more, and its parts away from the boundary have Euler characteristic at most zero.

## Main results

* `Sutured.NotTaut.exists_compressed_height`: the compressed height.
-/

open Set Filter Function Metric Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.NotTaut

attribute [local instance] boundaryCharts isManifold_boundaryCharts

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- **The compressed height.** -/
theorem exists_compressed_height (hγ : γ.IsBalanced)
    {c : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M → M} (hc : IsCollar c)
    {T : (𝓡∂ 3).boundary M → ℝ} (hTc : IsCoordinate γ T) (ℓ : C(Circle, γ.rPlus))
    (hnull : ((⟨Subtype.val, continuous_subtype_val⟩ : C(γ.rPlus, M)).comp ℓ).Nullhomotopic)
    (hne : ¬ ℓ.Nullhomotopic) {χ : ℤ} (hχ : Canon.HasEulerChar γ.rPlus χ) :
    ∃ G : M → ℝ, IsSidedHeight γ G ∧ IsStraight c G (fun y => Profile.rise (T y)) ∧
      Canon.HasEulerChar (G ⁻¹' {0}) (χ + 2) ∧
      ∀ U ⊆ G ⁻¹' {0}, IsClosed U → (∃ O, IsOpen O ∧ U = G ⁻¹' {0} ∩ O) →
        Disjoint U ((𝓡∂ 3).boundary M) → ∃ χ', Canon.HasEulerChar U χ' ∧ χ' ≤ 0 := by
  classical
  obtain ⟨G, hG, hstr, e, push, hret, hpush, hinvint, hbelow, hbd⟩ :=
    exists_raisedSurface hc hTc hγ
  obtain ⟨P, iP, hT2, iC, iM, ι, hι⟩ := EndFlow.exists_interiorModel M
  -- the disc in the model of the interior
  obtain ⟨D, hD⟩ := Circle.exists_extension_closedBall_of_nullhomotopic hnull
  have hin : ∀ z, push (D z) ∈ range ι := fun z => hι.range_eq ▸ (hbelow _).2
  let r := hι.isOpenEmbedding.isEmbedding.toHomeomorph
  let F₀ : C(closedBall (0 : ℂ) 1, P) :=
    ⟨fun z => r.symm ⟨push (D z), hin z⟩,
      r.symm.continuous.comp ((push.continuous.comp D.continuous).subtype_mk hin)⟩
  have hF₀ : ∀ z, ι (F₀ z) = push (D z) := fun z =>
    congrArg Subtype.val (r.apply_symm_apply ⟨push (D z), hin z⟩)
  have : Nonempty P := ⟨F₀ ⟨0, mem_closedBall_self zero_le_one⟩⟩
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have := hι.isOpenEmbedding.isEmbedding.isInducing.secondCountableTopology
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) P
  have hGs : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G := hG.contMDiff
  let H : P → ℝ := fun y => -G (ι y)
  have hHs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H :=
    contDiff_neg.contMDiff.comp (hGs.comp hι.contMDiff)
  have hreg : ∀ y ∈ (univ : Set P), H y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y ≠ 0 := by
    intro y _ hy h0
    obtain ⟨v, -, hv⟩ := hG.regular (ι y) (neg_eq_zero.1 hy)
    have hd := ((hGs.mdifferentiableAt (by simp)).hasMFDerivAt (x := ι y)).comp y
      ((hι.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt (x := y))
    have h1 := DFunLike.congr_fun (hd.neg.mfderiv.symm.trans h0) ((hι.derivEquiv y).symm v)
    refine hv ?_
    rw [← (hι.derivEquiv y).apply_symm_apply v]
    exact neg_eq_zero.1 h1
  let toC : EuclideanSpace ℝ (Fin 2) → ℂ := Complex.orthonormalBasisOneI.repr.symm
  have htoC : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, toC p ∈ closedBall (0 : ℂ) 1 :=
    fun p hp => mem_closedBall_zero_iff.2 <|
      (Complex.orthonormalBasisOneI.repr.symm.norm_map p).le.trans (mem_closedBall_zero_iff.1 hp)
  let F₁ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → P := fun p => F₀ ⟨toC p, htoC p p.2⟩
  let F : EuclideanSpace ℝ (Fin 2) → P :=
    Function.extend Subtype.val F₁ fun _ => Classical.arbitrary P
  have hFval : ∀ p, F p.1 = F₁ p := Subtype.val_injective.extend_apply _ _
  have hF : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict,
      show (closedBall 0 1).domRestrict F = F₁ from funext hFval]
    exact F₀.continuous.comp
      ((Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val).subtype_mk _)
  have hFW : MapsTo F (closedBall 0 1) {y | y ∈ (univ : Set P) ∧ 0 ≤ H y} := fun p hp => by
    refine ⟨mem_univ _, ?_⟩
    show 0 ≤ -G (ι _)
    rw [hFval ⟨p, hp⟩, hF₀, neg_nonneg]
    exact (hbelow _).1
  -- its rim is the loop in the level
  have hrim : ∀ z, ι (F₁ ⟨z.1, sphere_subset_closedBall z.2⟩) =
      e.invFun (ℓ (SphereSquare.circleHomeomorph z)) :=
    fun z => by
      rw [hF₀, ← hpush]
      exact congrArg push (hD (SphereSquare.circleHomeomorph z))
  let R₀ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {y // y ∈ (univ : Set P) ∧ H y = 0}) :=
    ⟨fun z => ⟨F z, mem_univ _, by
      show -G (ι (F z.1)) = 0
      rw [hFval ⟨z.1, sphere_subset_closedBall z.2⟩, hrim, neg_eq_zero]
      exact (e.invFun (ℓ _)).2⟩,
      (hF.comp_continuous continuous_subtype_val fun z =>
        sphere_subset_closedBall z.2).subtype_mk _⟩
  have hR₀ : ¬ R₀.Nullhomotopic := fun hn => hne (by
    let k : C({y // y ∈ (univ : Set P) ∧ H y = 0}, G ⁻¹' {0}) :=
      ⟨fun y => ⟨ι y, neg_eq_zero.1 y.2.2⟩,
        (hι.contMDiff.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have heq : ℓ = ((e.toFun.comp k).comp R₀).comp
        (⟨SphereSquare.circleHomeomorph.symm, SphereSquare.circleHomeomorph.symm.continuous⟩ :
          C(Circle, _)) := by
      refine ContinuousMap.ext fun u => (hret (ℓ u)).symm.trans (congrArg e.toFun (Subtype.ext ?_))
      show (e.invFun (ℓ u) : M) = ι (F (SphereSquare.circleHomeomorph.symm u).1)
      rw [hFval ⟨_, sphere_subset_closedBall (SphereSquare.circleHomeomorph.symm u).2⟩, hrim,
        SphereSquare.circleHomeomorph.apply_symm_apply]
    rw [heq]
    exact (hn.comp_right _).comp_left _)
  obtain ⟨d, f, H', K, δ, hd, -, -, hK, hKd, hKH, hH', hreg', hzero, hδd, hδ⟩ :=
    Canon.exists_compressed_level isOpen_univ hHs.contMDiffOn hreg hF hFW R₀ (fun _ => rfl) hR₀
  -- back into the manifold
  let G' : M → ℝ := extend ι (fun y => -H' y) G
  have hG'ι : ∀ y, G' (ι y) = -H' y := hι.isOpenEmbedding.injective.extend_apply _ _
  have hKc : IsClosed (ι '' K) := (hK.image hι.contMDiff.continuous).isClosed
  have hoff : ∀ x ∉ ι '' K, G' x = G x := fun x hx => by
    by_cases h : x ∈ range ι
    · obtain ⟨y, rfl⟩ := h
      rw [hG'ι, hKH (fun hy => hx (mem_image_of_mem ι hy)), neg_neg]
    · exact extend_apply' _ _ _ h
  have hevG : ∀ x ∉ ι '' K, G' =ᶠ[𝓝 x] G := fun x hx =>
    eventuallyEq_of_mem (hKc.isOpen_compl.mem_nhds hx) fun z hz => hoff z hz
  have hbdK : ∀ x ∈ (𝓡∂ 3).boundary M, x ∉ ι '' K := fun x hx h =>
    disjoint_left.1 (𝓡∂ 3).disjoint_interior_boundary
      (hι.range_eq ▸ image_subset_range ι K h) hx
  have hsH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H' := contMDiffOn_univ.1 hH'
  have hG's : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ G' := fun x => by
    by_cases hx : x ∈ ι '' K
    · obtain ⟨y, -, rfl⟩ := hx
      have hl := hι.isLocalDiffeomorph y
      refine (((contDiff_neg.contMDiff.comp hsH) _).comp (ι y)
        hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with z hz
      exact (congrArg G' (hl.localInverse_right_inv hz)).symm.trans (hG'ι _)
    · exact (hGs x).congr_of_eventuallyEq (hevG x hx)
  have hrP : γ.rPlus ⊆ (𝓡∂ 3).boundary M := fun x hx =>
    γ.boundary_eq.superset (Or.inl (Or.inl (Or.inl hx)))
  have hrM : γ.rMinus ⊆ (𝓡∂ 3).boundary M := fun x hx =>
    γ.boundary_eq.superset (Or.inl (Or.inl (Or.inr hx)))
  have hG' : IsSidedHeight γ G' := by
    refine ⟨⟨hG's, fun x hx => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩
    · by_cases h : x ∈ ι '' K
      · obtain ⟨y, -, rfl⟩ := h
        obtain ⟨w, hw⟩ : ∃ w : EuclideanSpace ℝ (Fin 3),
            mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H' y w ≠ (0 : ℝ) := by
          by_contra! hall
          exact hreg' y (mem_univ y) (neg_eq_zero.1 ((hG'ι y).symm.trans hx))
            (ContinuousLinearMap.ext hall)
        refine ⟨mfderiv (𝓡 3) (𝓡∂ 3) ι y w, fun hb => absurd hb (disjoint_left.1
          (𝓡∂ 3).disjoint_interior_boundary (hι.mem_interior y)), fun h0 => hw ?_⟩
        have hd := ((hG's.mdifferentiableAt (by simp)).hasMFDerivAt (x := ι y)).comp y
          ((hι.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt (x := y))
        have hd' := ((hsH.mdifferentiableAt (by simp)).hasMFDerivAt (x := y)).neg
        rw [show G' ∘ ι = -H' from funext hG'ι] at hd
        have h1 := DFunLike.congr_fun (hasMFDerivAt_unique hd hd') w
        exact neg_eq_zero.1 (h1.symm.trans h0)
      · obtain ⟨v, hv, hdv⟩ := hG.regular x ((hoff x h).symm.trans hx)
        exact ⟨v, hv, by rwa [(hevG x h).mfderiv_eq]⟩
    · rw [hoff x (hbdK x (hrM hx))]; exact hG.neg_of_mem x hx
    · rw [hoff x (hbdK x (hrP hx))]; exact hG.pos_of_mem x hx
  have hstr' : IsStraight c G' (fun y => Profile.rise (T y)) := by
    obtain ⟨δ₀, hδ₀, hs⟩ := hstr
    obtain ⟨a, ha, hKa⟩ := (hK.image hι.contMDiff.continuous).exists_forall_le'
      hc.contMDiff_depth.continuous.continuousOn (fun x hx =>
        (hc.depth_pos_iff x).2 (hι.range_eq ▸ image_subset_range ι K hx))
    refine ⟨min δ₀ (min 1 a), lt_min hδ₀ (lt_min one_pos ha), fun q hq => ?_⟩
    obtain ⟨hq₁, hq₂, hq₃⟩ := lt_min_iff.1 hq |>.imp_right lt_min_iff.1
    rw [hoff _ fun h => (hKa _ h).not_gt ((hc.depth_apply hq₂.le).le.trans_lt hq₃), hs q hq₁]
  -- the compression chart
  let := Canon.spaceHalfCharts P
  let d' := d.trans (hι.isOpenEmbedding.toOpenPartialHomeomorph ι)
  have hsrc : d'.source = d.source := by simp [d']
  have hd'ι : ∀ p, d' p = ι (d p) := fun p => rfl
  have htgt : ∀ {x}, x ∈ d'.target → x ∈ range ι := fun {x} hx =>
    ⟨d (d'.symm x), (hd'ι _).symm.trans (d'.right_inv hx)⟩
  have he : Canon.IsCompressionChart (G ⁻¹' {0}) d' := by
    refine ⟨hsrc.trans hd.source_eq, fun x hx => hι.range_eq ▸ htgt hx, fun p hp => ?_⟩
    rw [← hd.mem_iff p (hsrc ▸ hp)]
    exact ⟨fun h => ⟨mem_univ _, neg_eq_zero.2 h⟩, fun h => neg_eq_zero.1 h.2⟩
  have hlevel : G' ⁻¹' {0} = Canon.compressed (G ⁻¹' {0}) d' := by
    have hy : ∀ y, y ∈ d.target ↔ ι y ∈ d'.target := fun y => by
      constructor
      · intro h
        rw [← d.right_inv h]
        exact d'.map_source (hsrc.symm ▸ d.map_target h)
      · intro h
        rw [hι.isOpenEmbedding.injective
          ((d'.right_inv h).symm.trans (hd'ι (d'.symm (ι y))))]
        exact d.map_source (hsrc ▸ d'.map_target h)
    have hiff : ∀ y, H' y = 0 ↔ ι y ∈ Canon.compressed (G ⁻¹' {0}) d' := fun y => by
      have h0 : H' y = 0 ↔ y ∈ Canon.compressed {y | y ∈ (univ : Set P) ∧ H y = 0} d :=
        ⟨fun h => hzero ▸ ⟨mem_univ _, h⟩, fun h => (hzero.symm ▸ h :
          y ∈ {y | y ∈ (univ : Set P) ∧ H' y = 0}).2⟩
      by_cases ht : y ∈ d.target
      · have hp := d.map_target ht
        rw [h0, ← d.right_inv ht, ← hd'ι,
          Canon.IsCompressionChart.mem_compressed_iff hp,
          Canon.IsCompressionChart.mem_compressed_iff (e := d') (hsrc.symm ▸ hp)]
      · rw [h0, Canon.IsCompressionChart.mem_compressed_iff_of_notMem ht,
          Canon.IsCompressionChart.mem_compressed_iff_of_notMem (e := d') fun h => ht ((hy y).2 h)]
        exact ⟨fun h => neg_eq_zero.1 h.2, fun h => ⟨mem_univ _, neg_eq_zero.2 h⟩⟩
    ext x
    by_cases hx : x ∈ range ι
    · obtain ⟨y, rfl⟩ := hx
      rw [← hiff]
      exact (show G' (ι y) = 0 ↔ _ by rw [hG'ι, neg_eq_zero])
    · rw [Canon.IsCompressionChart.mem_compressed_iff_of_notMem fun h => hx (htgt h)]
      show G' x = 0 ↔ G x = 0
      rw [hoff x fun h => hx (image_subset_range ι K h)]
  -- the rim is essential
  let R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, ↥(G ⁻¹' {0} ∩ (𝓡∂ 3).interior M)) :=
    ⟨fun z => ⟨ι (δ z), neg_eq_zero.1 (δ z).2.2, hι.mem_interior _⟩,
      (hι.contMDiff.continuous.comp (continuous_subtype_val.comp δ.continuous)).subtype_mk _⟩
  have hR : ¬ R.Nullhomotopic := fun hn => hδ (by
    have hran : ∀ x : ↥(G ⁻¹' {0} ∩ (𝓡∂ 3).interior M), (x : M) ∈ range ι := fun x => by
      rw [hι.range_eq]
      exact x.2.2
    let k : C(↥(G ⁻¹' {0} ∩ (𝓡∂ 3).interior M), {y // y ∈ (univ : Set P) ∧ H y = 0}) :=
      ⟨fun x => ⟨r.symm ⟨x, hran x⟩, mem_univ _, neg_eq_zero.2 (by
          have h : ι (r.symm ⟨x, hran x⟩) = x :=
            congrArg Subtype.val (r.apply_symm_apply _)
          rw [h]
          exact x.2.1)⟩,
        (r.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
    rw [show δ = k.comp R from ContinuousMap.ext fun z => Subtype.ext
      (r.symm_apply_apply (δ z).1).symm]
    exact hn.comp_right k)
  have hno : ¬ Canon.BoundsDiscIn (G ⁻¹' {0}) (d' '' (sphere 0 1 ×ˢ {0})) := fun hb => by
    refine hG.isSmoothTwoSidedSurface.not_boundsDiscIn_of_not_nullhomotopic R hR ?_
    convert hb using 1
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨((z : EuclideanSpace ℝ (Fin 2)), 0), ⟨z.2, rfl⟩, (congrArg ι (hδd z)).symm⟩
    · rintro ⟨⟨z, t⟩, ⟨hz, rfl : t = 0⟩, rfl⟩
      exact ⟨⟨z, hz⟩, congrArg ι (hδd ⟨z, hz⟩)⟩
  refine ⟨G', hG', hstr', ?_, fun U hU hUc hUo hUb => ?_⟩
  · rw [hlevel]
    exact he.hasEulerChar_compressed (hχ.of_homotopyEquiv e.symm)
  · exact he.exists_hasEulerChar_nonpos o hG.isSmoothTwoSidedSurface
      (hlevel ▸ hG'.isSmoothTwoSidedSurface) (fun x hx => hbd x hx) hno (hlevel ▸ hU) hUc
      (hlevel ▸ hUo) hUb

end Sutured.NotTaut

end
