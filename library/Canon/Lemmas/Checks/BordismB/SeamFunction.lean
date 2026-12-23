/-
A defining function of an embedded manifold with boundary.
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Defining functions of embedded manifolds with boundary

Let `e : S → X` be a smooth injective map with bijective differentials, `S` compact with boundary
and of any dimension.  Near the image of any point of `S` the inverse of `e`, read in a chart of
`S`, extends to a smooth map into the model space, whose coordinate `0` is nonnegative exactly on
the image of `e`.  So `S` is diffeomorphic to every other such manifold with the same image, and
near a part of the boundary that goes into the interior of `X` the image of `e` is the region
`0 ≤ h` of a smooth function which is regular there.

## Main results

* `Checks.EmbeddedPiece.exists_local_leftInverse`: the extended coordinates.
* `Checks.EmbeddedPiece.exists_diffeomorph_of_range_eq`: pieces with the same image differ by a
  diffeomorphism.
* `Checks.EmbeddedPiece.exists_definingFunction`: the function.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Checks.EmbeddedPiece

variable {n : ℕ} [NeZero n] {S : Type*} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace n) S] [IsManifold (𝓡∂ n) ∞ S]
  {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {e : S → X}

/-- **Coordinates extended across the image of the boundary.**  Near the image of a point `b`
there is a smooth map to the model space which on the image of `e` is the chart at `b` and whose
coordinate `0` is nonnegative exactly on that image. -/
theorem exists_local_leftInverse (hes : ContMDiff (𝓡∂ n) I' ∞ e) (he : Injective e)
    (hed : ∀ x, Bijective (mfderiv (𝓡∂ n) I' e x)) (b : S) :
    ∃ (U : Set X) (L : X → EuclideanSpace ℝ (Fin n)), IsOpen U ∧ e b ∈ U ∧
      ContMDiffOn I' 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ L U ∧
      (∀ x, e x ∈ U → x ∈ (extChartAt (𝓡∂ n) b).source ∧
        L (e x) = extChartAt (𝓡∂ n) b x) ∧
      ∀ y ∈ U, (y ∈ range e ↔ 0 ≤ L y 0) := by
  set ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n) with hℓ
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ) with he₀
  have hℓe₀ : ℓ e₀ = 1 := by simp [hℓ, he₀]
  have hrange : range (𝓡∂ n) = {u | 0 ≤ ℓ u} := range_modelWithCornersEuclideanHalfSpace n
  set ch := extChartAt (𝓡∂ n) b with hch
  set κ := extChartAt I' (e b) with hκ
  set φ := writtenInExtChartAt (𝓡∂ n) I' b e with hφ
  set u₀ := ch b with hu₀
  have hnonneg : ∀ w, 0 ≤ ℓ (ch w) := fun w => by
    have h : ch w ∈ range (𝓡∂ n) := mem_range_self _
    rwa [hrange] at h
  -- the domain of the map read in the charts
  set c := chartAt (EuclideanHalfSpace n) b with hc
  set D : Set (EuclideanSpace ℝ (Fin n)) :=
    (𝓡∂ n).symm ⁻¹' (c.target ∩ c.symm ⁻¹' (e ⁻¹' κ.source)) with hD
  have hDo : IsOpen D := (c.isOpen_inter_preimage_symm
    ((isOpen_extChartAt_source (e b)).preimage hes.continuous)).preimage
      (𝓡∂ n).continuous_symm
  have hDt : ∀ u ∈ D, 0 ≤ ℓ u → u ∈ ch.target ∧ e (ch.symm u) ∈ κ.source := by
    intro u hu hu0
    refine ⟨?_, hu.2⟩
    rw [hch, extChartAt_target]
    exact ⟨hu.1, by rwa [hrange]⟩
  have hu₀D : u₀ ∈ D := by
    have h := mem_extChartAt_target (I := 𝓡∂ n) b
    rw [extChartAt_target] at h
    refine ⟨h.1, ?_⟩
    change e (ch.symm u₀) ∈ κ.source
    rw [hu₀, hch, extChartAt_to_inv]
    exact mem_extChartAt_source (e b)
  have hφD : ContDiffOn ℝ ∞ φ (D ∩ {u | 0 ≤ ℓ u}) :=
    ((contMDiff_iff.1 hes).2 b (e b)).mono fun u hu => hDt u hu.1 hu.2
  -- an extension and its inverse
  obtain ⟨g, O, hOo, hu₀O, hg, hgφ⟩ :=
    SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds ℓ hℓe₀ (a := 0) hφD
      (hDo.mem_nhds hu₀D)
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        mfderiv (𝓡∂ n) I' e b :=
    ⟨ContinuousLinearEquiv.ofBijective (mfderiv (𝓡∂ n) I' e b)
      (LinearMap.ker_eq_bot.2 (hed b).1) (LinearMap.range_eq_top.2 (hed b).2), by ext v; rfl⟩
  have hgd : HasFDerivAt g
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) u₀ := by
    have h1 : HasFDerivAt g (fderiv ℝ g u₀) u₀ :=
      ((hg.contDiffAt (hOo.mem_nhds hu₀O)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivWithinAt g (mfderiv (𝓡∂ n) I' e b) (range (𝓡∂ n)) u₀ := by
      have h3 : HasFDerivWithinAt φ (mfderiv (𝓡∂ n) I' e b) (range (𝓡∂ n)) u₀ :=
        ((hes b).mdifferentiableAt (by simp)).hasMFDerivAt.2
      refine h3.congr_of_eventuallyEq ?_ (hgφ u₀ hu₀O (hnonneg b))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hOo.mem_nhds hu₀O), self_mem_nhdsWithin]
        with u hu hu'
      rw [hrange] at hu'
      exact hgφ u hu hu'
    rw [hA, ← ((𝓡∂ n).uniqueDiffOn u₀ (mem_range_self _)).eq h1.hasFDerivWithinAt h2]
    exact h1
  obtain ⟨Γ, hu₀Γ, hΓs, hΓg, -, hΓi⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn (hOo.inter hDo)
      (a := u₀) ⟨hu₀O, hu₀D⟩ (hg.mono inter_subset_left) hgd
  -- the neighbourhood
  set Q : Set S := ch.source ∩ ch ⁻¹' Γ.source with hQ
  have hQo : IsOpen Q := isOpen_extChartAt_preimage' b Γ.open_source
  have hbQ : b ∈ Q := ⟨mem_extChartAt_source b, hu₀Γ⟩
  have hK : IsClosed (e '' Qᶜ) := (hQo.isClosed_compl.isCompact.image hes.continuous).isClosed
  have hφe : ∀ x ∈ Q, Γ (ch x) = κ (e x) ∧ e x ∈ κ.source := fun x hx => by
    have h1 := hDt (ch x) (hΓs hx.2).2 (hnonneg x)
    rw [hΓg, hgφ _ (hΓs hx.2).1 (hnonneg x)]
    rw [ch.left_inv hx.1] at h1
    refine ⟨?_, h1.2⟩
    change κ (e (ch.symm (ch x))) = κ (e x)
    rw [ch.left_inv hx.1]
  refine ⟨κ.source ∩ κ ⁻¹' Γ.target ∩ (e '' Qᶜ)ᶜ, fun y => Γ.symm (κ y),
    (isOpen_extChartAt_preimage' (e b) Γ.open_target).inter hK.isOpen_compl,
    ⟨⟨mem_extChartAt_source (e b), ?_⟩, fun ⟨x, hx, hxb⟩ => hx (he hxb ▸ hbQ)⟩, ?_,
    fun x hx => ?_, fun y hy => ⟨?_, fun h0 => ?_⟩⟩
  · rw [mem_preimage, ← (hφe b hbQ).1]
    exact Γ.map_source hu₀Γ
  · refine (contMDiffOn_iff_contDiffOn.2 hΓi).comp
      ((contMDiffOn_extChartAt (x := e b)).mono fun y hy => ?_) fun y hy => hy.1.2
    rw [← extChartAt_source I']
    exact hy.1.1
  · have hxQ : x ∈ Q := by_contra fun h => hx.2 ⟨x, h, rfl⟩
    refine ⟨hxQ.1, ?_⟩
    change Γ.symm (κ (e x)) = ch x
    rw [← (hφe x hxQ).1, Γ.left_inv hxQ.2]
  · rintro ⟨x, rfl⟩
    have hxQ : x ∈ Q := by_contra fun h => hy.2 ⟨x, h, rfl⟩
    change 0 ≤ ℓ (Γ.symm (κ (e x)))
    rw [← (hφe x hxQ).1, Γ.left_inv hxQ.2]
    exact hnonneg x
  · obtain ⟨⟨hyκ, hyt⟩, -⟩ := hy
    have hu : Γ.symm (κ y) ∈ Γ.source := Γ.map_target hyt
    have hu0 : 0 ≤ ℓ (Γ.symm (κ y)) := h0
    obtain ⟨hut, hus⟩ := hDt _ (hΓs hu).2 hu0
    refine ⟨ch.symm (Γ.symm (κ y)), κ.injOn hus hyκ ?_⟩
    have h1 := Γ.right_inv hyt
    rw [hΓg, hgφ _ (hΓs hu).1 hu0] at h1
    exact h1

/-- **The inverse of the embedding is smooth on its image**, up to the image of the boundary. -/
theorem contMDiffOn_invFun [Nonempty S] (hes : ContMDiff (𝓡∂ n) I' ∞ e) (he : Injective e)
    (hed : ∀ x, Bijective (mfderiv (𝓡∂ n) I' e x)) :
    ContMDiffOn I' (𝓡∂ n) ∞ (invFun e) (range e) := by
  rintro _ ⟨b, rfl⟩
  obtain ⟨U, L, hUo, hbU, hL, hLe, -⟩ := exists_local_leftInverse hes he hed b
  have h : ContMDiffOn I' (𝓡∂ n) ∞ (fun y => (extChartAt (𝓡∂ n) b).symm (L y))
      (U ∩ range e) := by
    refine (contMDiffOn_extChartAt_symm b).comp (hL.mono inter_subset_left) ?_
    rintro _ ⟨hy, x, rfl⟩
    rw [mem_preimage, (hLe x hy).2]
    exact (extChartAt (𝓡∂ n) b).map_source (hLe x hy).1
  have h2 : ContMDiffOn I' (𝓡∂ n) ∞ (invFun e) (U ∩ range e) := h.congr fun y hy => by
    obtain ⟨x, rfl⟩ := hy.2
    rw [leftInverse_invFun he x, (hLe x hy.1).2, (extChartAt (𝓡∂ n) b).left_inv (hLe x hy.1).1]
  refine (h2 (e b) ⟨hbU, b, rfl⟩).mono_of_mem_nhdsWithin ?_
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hbU)) self_mem_nhdsWithin

/-- **Two pieces with the same image differ by a diffeomorphism.** -/
theorem exists_diffeomorph_of_range_eq {S' : Type*} [TopologicalSpace S'] [CompactSpace S']
    [ChartedSpace (EuclideanHalfSpace n) S'] [IsManifold (𝓡∂ n) ∞ S'] {e' : S' → X}
    (hes : ContMDiff (𝓡∂ n) I' ∞ e) (he : Injective e)
    (hed : ∀ x, Bijective (mfderiv (𝓡∂ n) I' e x)) (hes' : ContMDiff (𝓡∂ n) I' ∞ e')
    (he' : Injective e') (hed' : ∀ x, Bijective (mfderiv (𝓡∂ n) I' e' x))
    (hr : range e = range e') : ∃ θ : S ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ S', ∀ x, e' (θ x) = e x := by
  set θ : S ≃ S' := (Equiv.ofInjective e he).trans
    ((Equiv.setCongr hr).trans (Equiv.ofInjective e' he').symm)
  have hθ : ∀ x, e' (θ x) = e x := fun x => Equiv.apply_ofInjective_symm he' _
  have hθ' : ∀ y, e (θ.symm y) = e' y := fun y => by rw [← hθ, θ.apply_symm_apply]
  refine ⟨⟨θ, fun x => ?_, fun y => ?_⟩, hθ⟩
  · have : Nonempty S' := ⟨θ x⟩
    have h := (contMDiffOn_invFun hes' he' hed').comp_contMDiff hes fun x => hr ▸ mem_range_self x
    refine (h x).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    exact ((congrArg (invFun e') (hθ z)).symm.trans (leftInverse_invFun he' _)).symm
  · have : Nonempty S := ⟨θ.symm y⟩
    have h := (contMDiffOn_invFun hes he hed).comp_contMDiff hes' fun x => hr ▸ mem_range_self x
    refine (h y).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
    exact ((congrArg (invFun e) (hθ' z)).symm.trans (leftInverse_invFun he _)).symm

/-- **A defining function.**  When a closed part `B` of the boundary is carried to interior points
of `X`, a smooth function on `X` is, near the image of `B`, nonnegative exactly on the image of `e`;
it is zero there exactly at the image of the boundary, and has nonzero differential at the image of
`B`. -/
theorem exists_definingFunction [SigmaCompactSpace X] (hes : ContMDiff (𝓡∂ n) I' ∞ e)
    (he : Injective e) (hed : ∀ x, Bijective (mfderiv (𝓡∂ n) I' e x)) {B : Set S}
    (hB : IsClosed B) (hBb : B ⊆ (𝓡∂ n).boundary S) (hint : ∀ b ∈ B, I'.IsInteriorPoint (e b)) :
    ∃ (h : X → ℝ) (W : Set X), ContMDiff I' 𝓘(ℝ) ∞ h ∧ IsOpen W ∧ e '' B ⊆ W ∧
      (∀ y ∈ W, y ∈ range e ↔ 0 ≤ h y) ∧
      (∀ x, e x ∈ W → h (e x) = 0 → x ∈ (𝓡∂ n).boundary S) ∧
      ∀ b ∈ B, h (e b) = 0 ∧ mfderiv I' 𝓘(ℝ) h (e b) ≠ 0 := by
  choose U L hUo hbU hL hLe hLr using exists_local_leftInverse hes he hed
  have hKc : IsClosed (e '' B) := (hB.isCompact.image hes.continuous).isClosed
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I' hKc U hUo
    (by rintro _ ⟨b, -, rfl⟩; exact mem_iUnion.2 ⟨b, hbU b⟩)
  have hsupp : ∀ i y, 0 < ρ i y → y ∈ U i := fun i y hy =>
    hρ i (subset_tsupport _ hy.ne')
  have hterm : ∀ i y, y ∈ range e → 0 ≤ ρ i y * L i y 0 := fun i y hy => by
    rcases (ρ.nonneg i y).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · exact mul_nonneg (ρ.nonneg i y) ((hLr i y (hsupp i y h)).1 hy)
  have hfin : ∀ y, (support fun i => ρ i y * L i y 0).Finite := fun y =>
    (ρ.locallyFinite.point_finite y).subset fun i hi => left_ne_zero_of_mul hi
  have hhs : ContMDiff I' 𝓘(ℝ) ∞ fun y => ∑ᶠ i, ρ i y * L i y 0 :=
    ρ.contMDiff_finsum_smul (g := fun i y => L i y 0) fun i y hy =>
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contMDiff.contMDiffAt.comp y
        ((hL i).contMDiffAt ((hUo i).mem_nhds (hρ i hy)))
  refine ⟨fun y => ∑ᶠ i, ρ i y * L i y 0, ⋃ i, {y | 0 < ρ i y}, hhs,
    isOpen_iUnion fun i => isOpen_lt continuous_const (ρ i).contMDiff.continuous,
    fun y hy => mem_iUnion.2 (ρ.exists_pos_of_mem hy), fun y hy => ⟨fun hr =>
      finsum_nonneg fun i => hterm i y hr, fun h0 => ?_⟩, fun x hx h0 => ?_, fun b hb => ⟨?_, ?_⟩⟩
  · by_contra hr
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    have hneg : ∀ i, 0 < ρ i y → ρ i y * L i y 0 < 0 := fun i hi =>
      mul_neg_of_pos_of_neg hi (not_le.1 fun h => hr ((hLr i y (hsupp i y hi)).2 h))
    refine absurd h0 (not_le.2 ?_)
    change ∑ᶠ i, ρ i y * L i y 0 < 0
    rw [finsum_eq_sum _ (hfin y)]
    refine Finset.sum_neg (fun i hi => ?_) ⟨j, ?_⟩
    · refine hneg i (lt_of_le_of_ne (ρ.nonneg i y) fun h => ?_)
      simp [← h] at hi
    · simpa using (hneg j hj).ne
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    obtain ⟨hxs, hLx⟩ := hLe i x (hsupp i _ hi)
    have h1 : ρ i (e x) * L i (e x) 0 ≤ 0 :=
      (single_le_finsum i (hfin (e x)) fun j => hterm j (e x) (mem_range_self x)).trans h0.le
    have h2 : L i (e x) 0 ≤ 0 := nonpos_of_mul_nonpos_right h1 hi
    have h3 : 0 ≤ L i (e x) 0 := (hLr i (e x) (hsupp i _ hi)).1 (mem_range_self x)
    exact (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hxs).2
      (hLx ▸ le_antisymm h2 h3)
  · refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
    rcases (ρ.nonneg i (e b)).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · obtain ⟨hbs, hLb⟩ := hLe i b (hsupp i _ h)
      rw [hLb, (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hbs).1 (hBb hb), mul_zero]
  -- one coordinate has nonzero differential, and the sum dominates it on the image
  intro hzero
  obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_image_of_mem e hb)
  set κ := extChartAt I' (e b) with hκ
  set z := κ (e b) with hz
  set q : EuclideanSpace ℝ (Fin n) → ℝ := fun w => L i (κ.symm w) 0 with hq
  have hzt : κ.target ∈ 𝓝 z := mem_interior_iff_mem_nhds.1
    (ModelWithCorners.isInteriorPoint_iff.1 (hint b hb))
  have hr : range I' ∈ 𝓝 z := mem_of_superset hzt (extChartAt_target_subset_range (e b))
  have hLi : ContMDiffAt I' 𝓘(ℝ) ∞ (fun y => L i y 0) (e b) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).contMDiff.contMDiffAt.comp (e b)
      ((hL i).contMDiffAt ((hUo i).mem_nhds (hsupp i _ hi)))
  set G : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := mfderiv I' 𝓘(ℝ) (fun y => L i y 0) (e b) with hG
  have hqd : HasFDerivAt q G z :=
    ((hLi.mdifferentiableAt (by simp)).hasMFDerivAt.2).hasFDerivAt hr
  set h' : X → ℝ := fun y => ∑ᶠ i, ρ i y * L i y 0 with hh'
  set G' : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := mfderiv I' 𝓘(ℝ) h' (e b) with hG'
  have hd : HasFDerivAt (h' ∘ κ.symm) G' z :=
    (((hhs (e b)).mdifferentiableAt (by simp)).hasMFDerivAt.2).hasFDerivAt hr
  obtain ⟨v, hv⟩ : ∃ v : EuclideanSpace ℝ (Fin n), G v = 1 := by
    obtain ⟨hbs, -⟩ := hLe i b (hsupp i _ hi)
    obtain ⟨M, hM⟩ := isInvertible_mfderiv_extChartAt (I := 𝓡∂ n) hbs
    have hev : (fun x => L i (e x) 0) =ᶠ[𝓝 b] fun x => extChartAt (𝓡∂ n) i x 0 := by
      filter_upwards [((hUo i).preimage hes.continuous).mem_nhds (hsupp i _ hi)] with x hx
      rw [(hLe i x hx).2]
    have h1 := HasMFDerivAt.comp b (hLi.mdifferentiableAt (by simp)).hasMFDerivAt
      ((hes b).mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := HasMFDerivAt.comp b
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin n)).hasFDerivAt.hasMFDerivAt
      (mdifferentiableAt_extChartAt (I := 𝓡∂ n) (x := i)
        (by rwa [extChartAt_source] at hbs)).hasMFDerivAt
    have h3 := hasMFDerivAt_unique (h1.congr_of_eventuallyEq hev.symm) h2
    refine ⟨mfderiv (𝓡∂ n) I' e b (M.symm (EuclideanSpace.single 0 1)), ?_⟩
    refine (congrArg (fun T : TangentSpace (𝓡∂ n) b →L[ℝ] ℝ =>
      T (M.symm (EuclideanSpace.single 0 1))) h3).trans ?_
    have h4 : mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (extChartAt (𝓡∂ n) i) b
        (M.symm (EuclideanSpace.single 0 1)) = EuclideanSpace.single (0 : Fin n) (1 : ℝ) := by
      rw [← hM]
      exact M.apply_symm_apply _
    exact (congrArg (fun u : EuclideanSpace ℝ (Fin n) => u 0) h4).trans (by simp)
  have hκb : κ.symm z = e b := extChartAt_to_inv (e b)
  have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hz0 : q z = 0 ∧ h' (κ.symm z) = 0 := by
    rw [hq, hκb]
    dsimp only
    rw [hκb]
    obtain ⟨hbs, hLb⟩ := hLe i b (hsupp i _ hi)
    refine ⟨by rw [hLb]; exact (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hbs).1 (hBb hb),
      finsum_eq_zero_of_forall_eq_zero fun j => ?_⟩
    rcases (ρ.nonneg j (e b)).eq_or_lt with h | h
    · rw [← h, zero_mul]
    · obtain ⟨hbs, hLb⟩ := hLe j b (hsupp j _ h)
      rw [hLb, (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hbs).1 (hBb hb), mul_zero]
  have hl0 : z = z + (0 : ℝ) • v := by simp
  have hsq : Tendsto (fun t : ℝ => t⁻¹ * q (z + t • v)) (𝓝[>] 0) (𝓝 1) := by
    have := ((hl0 ▸ hqd).comp_hasDerivAt (0 : ℝ) hline).tendsto_slope_zero_right
    simp only [comp_apply, zero_add, ← hl0, hz0.1, sub_zero, smul_eq_mul] at this
    rwa [hv] at this
  have hsh : Tendsto (fun t : ℝ => t⁻¹ * h' (κ.symm (z + t • v))) (𝓝[>] 0) (𝓝 0) := by
    have := ((hl0 ▸ hd).comp_hasDerivAt (0 : ℝ) hline).tendsto_slope_zero_right
    simp only [comp_apply, zero_add, ← hl0, hz0.2, sub_zero, smul_eq_mul] at this
    rwa [show G' = 0 from hzero, zero_apply] at this
  have hlc : Tendsto (fun t : ℝ => κ.symm (z + t • v)) (𝓝[>] 0) (𝓝 (e b)) := by
    have h1 : Tendsto (fun t : ℝ => z + t • v) (𝓝[>] 0) (𝓝 z) :=
      (tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa [← hl0] using hline.continuousAt.tendsto))
    rw [← hκb]
    exact (continuousAt_extChartAt_symm (e b)).tendsto.comp h1
  have hρt : Tendsto (fun t : ℝ => ρ i (κ.symm (z + t • v))) (𝓝[>] 0) (𝓝 (ρ i (e b))) :=
    ((ρ i).contMDiff.continuous.tendsto (e b)).comp hlc
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), ρ i (κ.symm (z + t • v)) * (t⁻¹ * q (z + t • v)) ≤
      t⁻¹ * h' (κ.symm (z + t • v)) := by
    filter_upwards [self_mem_nhdsWithin, hlc.eventually ((hUo i).mem_nhds (hsupp i _ hi)),
      hsq.eventually (lt_mem_nhds zero_lt_one)] with t ht htU htq
    set y := κ.symm (z + t • v)
    have hy : y ∈ range e := (hLr i y htU).2 (pos_of_mul_pos_right htq (inv_pos.2 ht).le).le
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      (single_le_finsum i (hfin y) fun j => hterm j y hy) (inv_pos.2 ht).le
  exact absurd (le_of_tendsto_of_tendsto (hρt.mul hsq) hsh hle) (by simpa using hi)

end Checks.EmbeddedPiece
