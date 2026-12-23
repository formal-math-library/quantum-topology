/-
Interior sums of four-dimensional bordisms are unique.
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.StableInvariance.Sum
import Canon.Lemmas.Manifold.DiscTheoremBalls
import Canon.Lemmas.Surface.InteriorModelUnoriented

/-!
# Uniqueness of interior sums

A sum depends only on the balls up to the radius two: outside the closed balls of radius one half
the two pieces still cover the sum, and they overlap where both coordinates have norm less than
two.  By the disc theorem a sum of two connected bordisms does not depend on the balls at all.

## Main results

* `HandleCalculus.exists_diffeomorph_eqOn_two`: the disc theorem on balls of radius two.
* `HandleCalculus.equiv_of_sumData_eqOn`: sums along balls that agree up to radius two.
* `HandleCalculus.interiorSum_unique`: interior sums of connected bordisms are unique.
-/

open Set Function Filter Topology Metric Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open BordismB

/-- Four-dimensional Euclidean space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

variable {A B : ClosedOrientedManifold 3}
  {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
  {W W' W'' : BordismB A B}
  {o o' : _root_.Orientation ℝ R4 (Fin (finrank ℝ R4))}
  {i₁ i₁' : R4 → W.carrier} {i₂ i₂' : R4 → S.carrier}
  {j₁ : W.carrier → W'.carrier} {j₂ : S.carrier → W'.carrier}
  {j₁' : W.carrier → W''.carrier} {j₂' : S.carrier → W''.carrier}

/-- The norm of an inverted vector is the reciprocal norm. -/
theorem norm_inversion_unit (v : R4) : ‖EuclideanGeometry.inversion 0 1 v‖ = 1 / ‖v‖ := by
  rw [Manifold.inversion_eq_div_sq_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne ‖v‖ 0 with e | e
  · simp [e]
  · field_simp

/-- Every point of a sum is in one of the pieces outside the closed ball of radius one half. -/
theorem sumData_exists_outside (h : IsSumData o S W W' i₁ i₂ j₁ j₂) (z : W'.carrier) :
    (∃ x ∉ i₁ '' closedBall 0 (1 / 2), j₁ x = z) ∨
      ∃ y ∉ i₂ '' closedBall 0 (1 / 2), j₂ y = z := by
  rcases h.cover.symm.subset (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · by_cases hK : x ∈ i₁ '' closedBall 0 (1 / 2)
    · obtain ⟨v, hv, rfl⟩ := hK
      have hv0 : v ≠ 0 := fun e => hx (congrArg i₁ e)
      refine Or.inr ⟨_, ?_, (h.glue v hv0).symm⟩
      rintro ⟨w, hw, e⟩
      rw [h.right_inj e, mem_closedBall_zero_iff, norm_inversion_unit,
        div_le_iff₀ (norm_pos_iff.2 hv0)] at hw
      rw [mem_closedBall_zero_iff] at hv
      linarith
    · exact Or.inl ⟨x, hK, rfl⟩
  · by_cases hK : y ∈ i₂ '' closedBall 0 (1 / 2)
    · obtain ⟨w, hw, rfl⟩ := hK
      have hw0 : w ≠ 0 := fun e => hy (congrArg i₂ e)
      have hv0 : EuclideanGeometry.inversion 0 1 w ≠ 0 := fun e =>
        hw0 ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e)
      refine Or.inl ⟨_, ?_, (h.glue _ hv0).trans (congrArg (j₂ ∘ i₂)
        (EuclideanGeometry.inversion_inversion _ one_ne_zero _))⟩
      rintro ⟨u, hu, e⟩
      rw [h.left_inj e, mem_closedBall_zero_iff, norm_inversion_unit,
        div_le_iff₀ (norm_pos_iff.2 hw0)] at hu
      rw [mem_closedBall_zero_iff] at hw
      linarith
    · exact Or.inr ⟨y, hK, rfl⟩

/-- The map between two sums along balls that agree up to radius two. -/
theorem exists_sumMap (h : IsSumData o S W W' i₁ i₂ j₁ j₂)
    (h' : IsSumData o' S W W'' i₁' i₂' j₁' j₂') (e₁ : EqOn i₁ i₁' (ball 0 2))
    (e₂ : EqOn i₂ i₂' (ball 0 2)) :
    ∃ f : W'.carrier → W''.carrier, (∀ x ∉ i₁ '' closedBall 0 (1 / 2), f (j₁ x) = j₁' x) ∧
      ∀ y ∉ i₂ '' closedBall 0 (1 / 2), f (j₂ y) = j₂' y := by
  have hk₁ : ∀ x ∉ i₁ '' closedBall 0 (1 / 2), x ≠ i₁ 0 := fun x hx e =>
    hx ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have hk₂ : ∀ y ∉ i₂ '' closedBall 0 (1 / 2), y ≠ i₂ 0 := fun y hy e =>
    hy ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have key : ∀ x ∉ i₁ '' closedBall 0 (1 / 2), ∀ y ∉ i₂ '' closedBall 0 (1 / 2),
      j₁ x = j₂ y → j₁' x = j₂' y := by
    intro x hx y hy e
    obtain ⟨v, hv, rfl, rfl⟩ := h.exists_of_eq (hk₁ x hx) (hk₂ y hy) e
    have hvpos := norm_pos_iff.2 hv
    have h1 : 1 / 2 < ‖v‖ := lt_of_not_ge fun hle => hx ⟨v, mem_closedBall_zero_iff.2 hle, rfl⟩
    have h2 : 1 / 2 < 1 / ‖v‖ := lt_of_not_ge fun hle =>
      hy ⟨_, mem_closedBall_zero_iff.2 (by rwa [norm_inversion_unit]), rfl⟩
    have hv2 : ‖v‖ < 2 := by
      rw [lt_div_iff₀ hvpos] at h2
      linarith
    have hw2 : ‖EuclideanGeometry.inversion 0 1 v‖ < 2 := by
      rw [norm_inversion_unit, div_lt_iff₀ hvpos]
      linarith
    rw [e₁ (mem_ball_zero_iff.2 hv2), e₂ (mem_ball_zero_iff.2 hw2)]
    exact h'.glue v hv
  have hex : ∀ z : W'.carrier, ∃ w : W''.carrier,
      (∀ x ∉ i₁ '' closedBall 0 (1 / 2), j₁ x = z → j₁' x = w) ∧
        ∀ y ∉ i₂ '' closedBall 0 (1 / 2), j₂ y = z → j₂' y = w := by
    intro z
    rcases sumData_exists_outside h z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · exact ⟨j₁' x, fun a ha e => by rw [h.inj_left (hk₁ a ha) (hk₁ x hx) e],
        fun b hb e => (key x hx b hb e.symm).symm⟩
    · exact ⟨j₂' y, fun a ha e => key a ha y hy e,
        fun b hb e => by rw [h.injOn₂ (hk₂ b hb) (hk₂ y hy) e]⟩
  choose f hf₁ hf₂ using hex
  exact ⟨f, fun x hx => (hf₁ _ x hx rfl).symm, fun y hy => (hf₂ _ y hy rfl).symm⟩

/-- **Sums along balls that agree up to radius two are diffeomorphic**, by a positive
diffeomorphism which reads each gluing map as the other outside the balls of radius one half. -/
theorem exists_diffeomorph_of_sumData_eqOn (h : IsSumData o S W W' i₁ i₂ j₁ j₂)
    (h' : IsSumData o' S W W'' i₁' i₂' j₁' j₂') (e₁ : EqOn i₁ i₁' (ball 0 2))
    (e₂ : EqOn i₂ i₂' (ball 0 2)) :
    ∃ φ : W'.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W''.carrier,
      W'.orientation.Preserves W''.orientation φ ∧
      (∀ x ∉ i₁ '' closedBall 0 (1 / 2), φ (j₁ x) = j₁' x) ∧
      (∀ y ∉ i₂ '' closedBall 0 (1 / 2), φ (j₂ y) = j₂' y) ∧
      (∀ a, φ (W'.inEnd a) = W''.inEnd a) ∧ ∀ b, φ (W'.outEnd b) = W''.outEnd b := by
  obtain ⟨f, hf₁, hf₂⟩ := exists_sumMap h h' e₁ e₂
  obtain ⟨g, hg₁, hg₂⟩ := exists_sumMap h' h e₁.symm e₂.symm
  have hsub : closedBall (0 : R4) (1 / 2) ⊆ ball 0 2 := closedBall_subset_ball (by norm_num)
  have hK₁ : i₁' '' closedBall 0 (1 / 2) = i₁ '' closedBall 0 (1 / 2) :=
    ((e₁.mono hsub).image_eq).symm
  have hK₂ : i₂' '' closedBall 0 (1 / 2) = i₂ '' closedBall 0 (1 / 2) :=
    ((e₂.mono hsub).image_eq).symm
  rw [hK₁] at hg₁
  rw [hK₂] at hg₂
  have hgf : ∀ z, g (f z) = z := fun z => by
    rcases sumData_exists_outside h z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hf₁ x hx, hg₁ x hx]
    · rw [hf₂ y hy, hg₂ y hy]
  have hfg : ∀ z, f (g z) = z := fun z => by
    rcases sumData_exists_outside h' z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [hK₁] at hx
      rw [hg₁ x hx, hf₁ x hx]
    · rw [hK₂] at hy
      rw [hg₂ y hy, hf₂ y hy]
  have h0 : i₁' 0 = i₁ 0 := (e₁ (mem_ball_self two_pos)).symm
  have h0' : i₂' 0 = i₂ 0 := (e₂ (mem_ball_self two_pos)).symm
  have ho₁ : IsOpen (i₁ '' closedBall 0 (1 / 2))ᶜ :=
    ((isCompact_closedBall _ _).image h.left.contMDiff.continuous).isClosed.isOpen_compl
  have ho₂ : IsOpen (i₂ '' closedBall 0 (1 / 2))ᶜ :=
    ((isCompact_closedBall _ _).image h.right.contMDiff.continuous).isClosed.isOpen_compl
  have hk₁ : ∀ x ∉ i₁ '' closedBall 0 (1 / 2), x ≠ i₁ 0 := fun x hx e =>
    hx ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have hk₂ : ∀ y ∉ i₂ '' closedBall 0 (1 / 2), y ≠ i₂ 0 := fun y hy e =>
    hy ⟨0, mem_closedBall_self (by norm_num), e.symm⟩
  have hloc : ∀ z, IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ f z ∧
      W'.orientation.PreservesAt W''.orientation f z := by
    intro z
    rcases sumData_exists_outside h z with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · have hev : f ∘ j₁ =ᶠ[𝓝 x] j₁' :=
        eventually_of_mem (ho₁.mem_nhds hx) fun a ha => hf₁ a ha
      have h1 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j₁' x :=
        h'.smooth₁ ⟨x, fun e => hk₁ x hx (e.trans h0)⟩
      have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (h.smooth₁ ⟨x, hk₁ x hx⟩)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 hev.symm)
      refine ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (h.preserves₁ x (hk₁ x hx))
        ((h'.preserves₁ x fun e => hk₁ x hx (e.trans h0)).congr_of_eventuallyEq hev.symm)
        (h2.contMDiffAt.mdifferentiableAt (by simp))
        ((h.smooth₁ ⟨x, hk₁ x hx⟩).contMDiffAt.mdifferentiableAt (by simp))⟩
    · have hev : f ∘ j₂ =ᶠ[𝓝 y] j₂' :=
        eventually_of_mem (ho₂.mem_nhds hy) fun a ha => hf₂ a ha
      have h1 : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ j₂' y :=
        h'.smooth₂ ⟨y, fun e => hk₂ y hy (e.trans h0')⟩
      have h2 := Manifold.isLocalDiffeomorphAt_of_comp_right (h.smooth₂ ⟨y, hk₂ y hy⟩)
        (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 hev.symm)
      refine ⟨h2, Manifold.Orientation.PreservesAt.of_comp_right (h.preserves₂ y (hk₂ y hy))
        ((h'.preserves₂ y fun e => hk₂ y hy (e.trans h0')).congr_of_eventuallyEq hev.symm)
        (h2.contMDiffAt.mdifferentiableAt (by simp))
        ((h.smooth₂ ⟨y, hk₂ y hy⟩).contMDiffAt.mdifferentiableAt (by simp))⟩
  have hl : IsLocalDiffeomorph (𝓡∂ 4) (𝓡∂ 4) ∞ f := fun z => (hloc z).1
  have hbd : ∀ x ∈ (𝓡∂ 4).boundary W.carrier, x ∉ i₁ '' closedBall 0 (1 / 2) := by
    rintro _ hx ⟨v, -, rfl⟩
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint (i₁ v)).1
      (((h.left v).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint) hx
  refine ⟨hl.diffeomorphOfBijective ⟨LeftInverse.injective hgf, RightInverse.surjective hfg⟩,
    fun z => (hloc z).2, hf₁, hf₂, fun a => ?_, fun b => ?_⟩
  · show f (W'.inEnd a) = W''.inEnd a
    rw [← h.map_inEnd, hf₁ _ (hbd _ (inEnd_mem_boundary W a)), h'.map_inEnd]
  · show f (W'.outEnd b) = W''.outEnd b
    rw [← h.map_outEnd, hf₁ _ (hbd _ (outEnd_mem_boundary W b)), h'.map_outEnd]

/-- **Sums along balls that agree up to radius two are equivalent.** -/
theorem equiv_of_sumData_eqOn (h : IsSumData o S W W' i₁ i₂ j₁ j₂)
    (h' : IsSumData o' S W W'' i₁' i₂' j₁' j₂') (e₁ : EqOn i₁ i₁' (ball 0 2))
    (e₂ : EqOn i₂ i₂' (ball 0 2)) : W'.Equiv W'' :=
  let ⟨φ, hφ, _, _, hin, hout⟩ := exists_diffeomorph_of_sumData_eqOn h h' e₁ e₂
  equiv_of_boundary φ hφ hin hout

/-- A chart on four-space scaled by two. -/
theorem isLocalDiffeomorph_comp_two {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] {i : R4 → M}
    (hi : IsLocalDiffeomorph 𝓘(ℝ, R4) (𝓡∂ 4) ∞ i) :
    IsLocalDiffeomorph 𝓘(ℝ, R4) (𝓡∂ 4) ∞ fun v => i ((2 : ℝ) • v) := fun v =>
  IsLocalDiffeomorphAt.comp _ _
    ((ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero) :
      R4 ≃L[ℝ] R4).toDiffeomorph.isLocalDiffeomorph v) (hi _)

/-- Scaling by two preserves the orientations induced on four-space. -/
theorem preserves_comp_two {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
    {og : Manifold.Orientation (𝓡∂ 4) M} {i : R4 → M}
    (hi : IsLocalDiffeomorph 𝓘(ℝ, R4) (𝓡∂ 4) ∞ i)
    (ho : (Manifold.Orientation.euclidean 4).Preserves og i) :
    (Manifold.Orientation.euclidean 4).Preserves og fun v => i ((2 : ℝ) • v) := by
  let D : R4 ≃L[ℝ] R4 := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  intro v
  refine Manifold.Orientation.PreservesAt.comp (ho _) ?_
    ((hi _).contMDiffAt.mdifferentiableAt (by simp)) D.differentiableAt.mdifferentiableAt
  refine ⟨D.toLinearEquiv, fun u => ?_, ?_⟩
  · have hd : HasFDerivAt (D : R4 → R4) (D : R4 →L[ℝ] R4) v := D.hasFDerivAt
    exact (DFunLike.congr_fun hd.hasMFDerivAt.mfderiv u).symm
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    have key : ∀ w : _root_.Orientation ℝ R4 (Fin (finrank ℝ R4)),
        _root_.Orientation.map (Fin (finrank ℝ R4)) D.toLinearEquiv w = w := fun w => by
      rw [_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)]
      have : (D.toLinearEquiv : R4 →ₗ[ℝ] R4) = (2 : ℝ) • LinearMap.id := by ext u; simp [D]
      rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one]
      positivity
    exact key _

/-- A diffeomorphism carrying one chart to another up to radius two, preserving all orientations
and fixing the boundary. -/
theorem exists_diffeomorph_eqOn_two {C D : ClosedOrientedManifold 3} (X : BordismB C D)
    [ConnectedSpace X.carrier] (og : Manifold.Orientation (𝓡∂ 4) X.carrier) {i i' : R4 → X.carrier}
    (hi : IsLocalDiffeomorph 𝓘(ℝ, R4) (𝓡∂ 4) ∞ i) (hinj : Injective i)
    (ho : (Manifold.Orientation.euclidean 4).Preserves og i)
    (hi' : IsLocalDiffeomorph 𝓘(ℝ, R4) (𝓡∂ 4) ∞ i') (hinj' : Injective i')
    (ho' : (Manifold.Orientation.euclidean 4).Preserves og i') :
    ∃ g : X.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ X.carrier, X.IsMove g ∧ EqOn (g ∘ i) i' (ball 0 2) := by
  have hint : IsPreconnected ((𝓡∂ 4).interior X.carrier) := by
    have := Manifold.connectedSpace_interior (J := 𝓡∂ 4) (F := X.carrier)
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  have h2 : Injective fun v : R4 => (2 : ℝ) • v := smul_right_injective R4 two_ne_zero
  obtain ⟨g, hgo, ⟨K, -, hKW, hgK⟩, hgi⟩ := Manifold.exists_diffeomorph_eqOn_ball_of_isPreconnected
    og (ModelWithCorners.isOpen_interior (n := ∞) (by simp)) hint (fun x hx => hx)
    (isLocalDiffeomorph_comp_two hi) (hinj.comp h2) (preserves_comp_two hi ho)
    (fun v => ((hi _).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
    (isLocalDiffeomorph_comp_two hi') (hinj'.comp h2) (preserves_comp_two hi' ho')
    (fun v => ((hi' _).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
  refine ⟨g, ⟨hgo _, fun x hx => hgK x fun h =>
    (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hKW h) hx⟩, fun v hv => ?_⟩
  have := hgi ((1 / 2 : ℝ) • v) (by
    rw [mem_ball_zero_iff] at hv
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith)
  simpa [smul_smul] using this

/-- **Interior sums of connected bordisms are unique.** -/
theorem interiorSum_unique [ConnectedSpace W.carrier] [ConnectedSpace S.carrier]
    (h : IsInteriorSum S W W') (h' : IsInteriorSum S W W'') : W'.Equiv W'' := by
  obtain ⟨a₁, a₂, b₁, b₂, hd⟩ := h.exists_euclidean
  obtain ⟨c₁, c₂, d₁, d₂, hd'⟩ := h'.exists_euclidean
  obtain ⟨g₁, hg₁, he₁⟩ := exists_diffeomorph_eqOn_two W W.orientation hd.left hd.left_inj
    hd.preserves hd'.left hd'.left_inj hd'.preserves
  obtain ⟨g₂, hg₂, he₂⟩ := exists_diffeomorph_eqOn_two S (-S.orientation) hd.right hd.right_inj
    hd.reverses hd'.right hd'.right_inj hd'.reverses
  exact equiv_of_sumData_eqOn
    ((hd.map g₁ hg₁.1 (fun a => hg₁.2 _ (inEnd_mem_boundary W a))
      (fun b => hg₁.2 _ (outEnd_mem_boundary W b))).map_summand g₂ hg₂.1) hd' he₁ he₂

end HandleCalculus
