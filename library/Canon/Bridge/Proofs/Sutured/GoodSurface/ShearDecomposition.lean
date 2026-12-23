/-
Decompositions along a sheared surface.
-/
import Canon.Bridge.Proofs.Sutured.CutSmoothing.Decomposition
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.ShearPicture
import Canon.Bridge.Proofs.Sutured.GradientLikeExistence
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Moved

/-!
# Decompositions along a sheared surface

A finger move changes where the boundary of a surface runs in the annuli and so the corner curves.
A plane motion of the boundary of the cut carries the old picture to the new one; followed by the
shear it exhibits a decomposition of the old surface as one of the sheared surface.

## Main results

* `Sutured.GoodSurface.Window.Bend.isDecomposition_of_shear`
* `Sutured.GoodSurface.Window.Bend.isDecomposition_moved`: the same for the move of a bend.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.GoodSurface.Window.Bend

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {W : Window S} (B : W.Bend)

/-- The shear is the identity outside a compact box of the window. -/
theorem exists_isCompact_shear : ∃ K : Set (EuclideanHalfSpace 3), IsCompact K ∧
    ∀ p ∉ W.chart '' K, B.shear p = p := by
  refine ⟨Subtype.val ⁻¹' {y | ∀ i, |y i| ≤ 2 * reach + 1},
    (isClosed_Ici.preimage
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).continuous
        ).isClosedEmbedding_subtypeVal.isCompact_preimage (isCompact_coords_le _), fun p hp => ?_⟩
  by_cases h : p ∈ range W.chart
  swap
  · exact B.shear_of_notMem h
  obtain ⟨x, rfl⟩ := h
  have hx : x ∉ Subtype.val ⁻¹' {y | ∀ i, |y i| ≤ 2 * reach + 1} := fun h => hp ⟨x, h, rfl⟩
  simp only [mem_preimage, mem_ofPred_eq, not_forall, not_le] at hx
  obtain ⟨i, hi⟩ := hx
  have hR : 10 ≤ reach := ten_le_reach
  rw [B.shear_chart, shearMap, show B.newHeight (x.1 0) (x.1 1) (x.1 2) = x.1 2 from ?_, point_coords]
  rw [newHeight, add_eq_left, mul_eq_zero, mul_eq_zero]
  fin_cases i
  · refine Or.inl (Or.inl (cutoff_eq_zero ?_))
    rw [abs_mul, abs_of_pos (three_pos (α := ℝ))]
    simp only [Fin.zero_eta] at hi
    linarith
  · exact Or.inl (Or.inr (B.height_eq_zero _ (by simp only [Fin.mk_one] at hi; linarith)))
  · refine Or.inr (cutoff_eq_zero ?_)
    rw [abs_div, abs_of_pos (by linarith : 0 < reach), le_div_iff₀ (by linarith)]
    simp only [Fin.reduceFinMk] at hi
    linarith

/-- The shear preserves the orientation. -/
theorem preservesAt_shear (p : M) : o.PreservesAt o B.shear p := by
  obtain ⟨Φ, hΦ⟩ := B.exists_diffeomorph_shear
  by_cases hp : p ∈ range W.chart
  · have h₀ : o.PreservesAt o B.shear (W.chart (point 0 2 0)) := by
      refine (o.preservesAt_id _).congr_of_eventuallyEq (eventuallyEq_of_mem
        ((W.isOpenEmbedding.isOpenMap _ (isOpen_lt continuous_const
          ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
            continuous_subtype_val))).mem_nhds (show W.chart (point 0 2 0) ∈
              W.chart '' {x : EuclideanHalfSpace 3 | (1 : ℝ) < x.1 1} from ⟨_, by simp, rfl⟩)) ?_)
      rintro _ ⟨x, hx, rfl⟩
      exact (B.shear_chart_of_one_le (hx.le.trans (le_abs_self _))).symm
    exact h₀.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (isPreconnected_range W.isOpenEmbedding.continuous)
      (fun x _ => hΦ ▸ Φ.isLocalDiffeomorph x) (mem_range_self _) hp
  · obtain ⟨K, hK, hout⟩ := B.exists_isCompact_shear
    exact (o.preservesAt_id _).congr_of_eventuallyEq (eventuallyEq_of_mem
      (((hK.image W.isOpenEmbedding.continuous).isClosed.isOpen_compl).mem_nhds
        fun h => hp (image_subset_range _ _ h)) fun y hy => (hout y hy).symm)

/-- The moved parts lie on the boundary of the cut. -/
theorem preimage_inter_cut_subset (hT : γ.tori = ∅) :
    B.shear ⁻¹' (γ.annuli ∪ γ.rPlus ∪ γ.rMinus) ∩ S.cut ⊆ S.cutBoundary := by
  rintro p ⟨hp, hc⟩
  refine Or.inl ⟨hc, ?_⟩
  by_cases h : p ∈ range W.chart
  · obtain ⟨x, rfl⟩ := h
    obtain ⟨h₁, h₂, h₃⟩ := B.shear_mem_iffs x
    rw [W.chart_mem_boundary_iff hT]
    rcases hp with (hp | hp) | hp
    exacts [(h₁.1 hp).1, (h₂.1 hp).1, (h₃.1 hp).1]
  · rw [mem_preimage, B.shear_of_notMem h] at hp
    rcases hp with (hp | hp) | hp
    · obtain ⟨i, q, -, rfl⟩ := mem_iUnion.1 hp
      exact γ.collar_subset i (mem_range_self q)
    exacts [γ.boundary_eq.superset (.inl (.inl (.inl hp))),
      γ.boundary_eq.superset (.inl (.inl (.inr hp)))]

/-- The moved part lies on the boundary of the cut. -/
theorem movedPart_subset (hT : γ.tori = ∅) (σ : ℤˣ) : B.movedPart σ ⊆ S.cutBoundary := by
  refine union_subset (fun p hp => B.preimage_inter_cut_subset hT ⟨?_, hp.2⟩)
    (S.side_subset_cutBoundary σ)
  have h := hp.1
  rw [mem_preimage] at h ⊢
  split_ifs at h
  exacts [Or.inl (Or.inr h), Or.inr h]

/-- A homeomorphism resting on `∂M'` up to a plane motion carries subsets as the motion does. -/
theorem image_comp_eq {M' : Type} {h : M' → M} {D : Set M'}
    (hD : h '' D = S.cutBoundary) {ψ : S.cutBoundary ≃ₜ S.cutBoundary} {T : M' → M'}
    (hT : ∀ b ∈ D, ∀ hb : h b ∈ S.cutBoundary, h (T b) = ψ ⟨h b, hb⟩) {K : Set M'} (hK : K ⊆ D)
    {U : Set S.cutBoundary} (hU : Subtype.val '' U = h '' K) :
    h '' (T '' K) = Subtype.val '' (ψ '' U) := by
  have hmem : ∀ b ∈ K, h b ∈ S.cutBoundary := fun b hb => hD.subset (mem_image_of_mem h (hK hb))
  rw [image_image, image_image]
  ext y
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨x, hx, e⟩ := hU.superset (mem_image_of_mem h hb)
    refine ⟨x, hx, ?_⟩
    show (ψ x : M) = h (T b)
    rw [hT b (hK hb) (hmem b hb)]
    exact congrArg (fun z => (ψ z : M)) (Subtype.ext e)
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨b, hb, e⟩ := hU.subset (mem_image_of_mem _ hx)
    refine ⟨b, hb, ?_⟩
    show h (T b) = (ψ x : M)
    rw [hT b (hK hb) (hmem b hb)]
    exact congrArg (fun z => (ψ z : M)) (Subtype.ext e)

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'}

/-- **Shears keep decompositions.**  If `S'` has the sheared cut and copies, a decomposition along
`S` is one along `S'`. -/
theorem isDecomposition_of_shear (hγ : γ.IsBalanced) (S' : DecomposingSurface γ)
    (hcut : S'.cut = B.shear '' S.cut) (hside : ∀ σ, S'.side σ = B.shear '' S.side σ)
    (hdec : S.IsDecomposition γ') : S'.IsDecomposition γ' := by
  have hT := hγ.tori_eq_empty
  obtain ⟨h, hh, hr, hs, hpos, d, hd, hd0, hdA, hdb, hA, hp, hm⟩ := hdec
  obtain ⟨p, hpA, hpP, hcore⟩ := S.exists_picture hT hh hr hd hd0 hdA hdb hA
  obtain ⟨ψ, d₂, hψ, hd₂, hd₂0, hd₂A, himgN, himgP⟩ := B.exists_shearPicture hT p hpA hpP
    (fun f hf hfi => DecomposingSurface.isOpenEmbedding_cutBoundary hh hr hf hfi)
    (DecomposingSurface.exists_planeChart_cutBoundary hh hr)
  obtain ⟨V, P, hV, hP, hPV, -, hmeet, hext⟩ :=
    DecomposingSurface.exists_deep hh hr isCompact_empty (empty_subset _)
  obtain ⟨T, hTV, hTb⟩ := hext ψ hψ
  obtain ⟨Φ, hΦ⟩ := B.exists_diffeomorph_shear
  let e := Φ.toHomeomorph
  have he : ∀ x, e x = B.shear x := fun x => congrFun hΦ x
  have hee : ⇑e = B.shear := funext he
  have hD := DecomposingSurface.image_boundary_eq hh hr
  have hTD : T '' (𝓡∂ 3).boundary M' = (𝓡∂ 3).boundary M' := by
    refine hh.injective.image_injective ?_
    rw [image_comp_eq hD (fun b hb hb' => (hTb b hb hb').2) subset_rfl
      (U := univ) (by rw [image_univ, Subtype.range_coe, hD]), image_univ, ψ.surjective.range_eq,
      image_univ, Subtype.range_coe, hD]
  have himg : ∀ {K : Set M'} {U : Set S.cutBoundary}, K ⊆ (𝓡∂ 3).boundary M' →
      Subtype.val '' U = h '' K →
        (B.shear ∘ h ∘ T) '' K = B.shear '' (Subtype.val '' (ψ '' U)) := fun hK hU => by
    rw [image_comp, image_comp,
      image_comp_eq hD (fun b hb hb' => (hTb b hb hb').2) hK hU]
  -- the strata of the sheared surface
  have hpre : ∀ A : Set M, B.shear '' (B.shear ⁻¹' A ∩ S.cut) = A ∩ S'.cut := fun A => by
    rw [hcut, image_preimage_inter]
  have hmoved : ∀ σ, B.shear '' B.movedPart σ = S'.keptPart σ := fun σ => by
    rw [movedPart, image_union, hpre, DecomposingSurface.keptPart, hside]
  have hvalP : ∀ σ, Subtype.val '' (Subtype.val ⁻¹' B.movedPart σ : Set S.cutBoundary) =
      B.movedPart σ := fun σ => by
    rw [Subtype.image_preimage_coe, inter_eq_right]
    exact B.movedPart_subset hT σ
  have hvalA : Subtype.val '' ((fun x : S.cutBoundary => B.shear x) ⁻¹' γ.annuli) =
      B.shear ⁻¹' γ.annuli ∩ S.cut := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, S.cutBoundary_subset_cut x.2⟩
    · intro hy
      exact ⟨⟨y, B.preimage_inter_cut_subset hT ⟨Or.inl (Or.inl hy.1), hy.2⟩⟩, hy.1, rfl⟩
  -- the band
  have hK : (S'.side 1 ∩ γ.rMinus) ∪ (S'.side (-1) ∩ γ.rPlus) =
      B.shear '' (B.movedPart 1 ∩ B.movedPart (-1)) := by
    rw [← S'.keptPart_inter, image_inter (hee ▸ e.injective), hmoved, hmoved]
  have hsymm : ∀ z : ↥((S'.side 1 ∩ γ.rMinus) ∪ (S'.side (-1) ∩ γ.rPlus)),
      e.symm z ∈ B.movedPart 1 ∩ B.movedPart (-1) := fun z => by
    obtain ⟨y, hy, hyz⟩ := hK.subset z.2
    rwa [← hyz, ← he, e.symm_apply_apply]
  let κ : ↥((S'.side 1 ∩ γ.rMinus) ∪ (S'.side (-1) ∩ γ.rPlus)) ≃ₜ
      ↥((Subtype.val ⁻¹' B.movedPart 1 : Set S.cutBoundary) ∩
        Subtype.val ⁻¹' B.movedPart (-1)) :=
    { toFun := fun z => ⟨⟨e.symm z, B.movedPart_subset hT 1 (hsymm z).1⟩, hsymm z⟩
      invFun := fun x => ⟨e x.1.1, hK.superset ⟨x.1.1, x.2, (he _).symm⟩⟩
      left_inv := fun z => Subtype.ext (e.apply_symm_apply _)
      right_inv := fun x => Subtype.ext (Subtype.ext (e.symm_apply_apply _))
      continuous_toFun := ((e.symm.continuous.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        (e.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _ }
  let d' : ↥((S'.side 1 ∩ γ.rMinus) ∪ (S'.side (-1) ∩ γ.rPlus)) × Icc (-1 : ℝ) 1 → M :=
    fun a => e (d₂ (κ a.1, a.2))
  have hrd : range d' = B.shear '' (Subtype.val '' range d₂) := by
    rw [← range_comp, ← range_comp, ← hee]
    exact Surjective.range_comp (κ.prodCongr (Homeomorph.refl ↥(Icc (-1 : ℝ) 1))).surjective
      (⇑e ∘ Subtype.val ∘ d₂)
  have hnew : B.shear '' (Subtype.val ''
      ((fun x : S.cutBoundary => B.shear x) ⁻¹' γ.annuli ∪ range d₂)) =
      ((γ.annuli ∪ γ.tori) ∩ S'.cut) ∪ range d' := by
    rw [image_union, image_union, hvalA, hpre, hrd, hT, union_empty]
  -- the boundary picture
  have hsub : γ'.rPlus ⊆ (𝓡∂ 3).boundary M' ∧ γ'.rMinus ⊆ (𝓡∂ 3).boundary M' ∧
      γ'.annuli ∪ γ'.tori ⊆ (𝓡∂ 3).boundary M' :=
    ⟨fun a ha => γ'.boundary_eq.superset (.inl (.inl (.inl ha))),
      fun a ha => γ'.boundary_eq.superset (.inl (.inl (.inr ha))),
      union_subset (iUnion_subset fun i => (image_subset_range _ _).trans (γ'.collar_subset i))
        fun a ha => γ'.boundary_eq.superset (.inl (.inr ha))⟩
  have hcore' : Subtype.val '' (p.annuli ∪ range p.band) = h '' (γ'.annuli ∪ γ'.tori) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hcore x).1 hx
    · intro hy
      exact ⟨⟨y, hD.subset (image_mono hsub.2.2 hy)⟩, (hcore _).2 hy, rfl⟩
  have hemb : IsClosedEmbedding (Subtype.val : S.cutBoundary → M) :=
    S.isCompact_cutBoundary.isClosed.isClosedEmbedding_subtypeVal
  have hclR : ∀ (σ : ℤˣ) {R : Set M'}, R ⊆ (𝓡∂ 3).boundary M' →
      h '' R = closure (S.keptPart σ \ (((γ.annuli ∪ γ.tori) ∩ S.cut) ∪ range d)) →
      (B.shear ∘ h ∘ T) '' R =
        closure (S'.keptPart σ \ (((γ.annuli ∪ γ.tori) ∩ S'.cut) ∪ range d')) := by
    intro σ R hR hRσ
    rw [himg hR (U := closure (p.part σ \ (p.annuli ∪ range p.band))), ψ.image_closure, himgP,
      ← hemb.closure_image_eq, ← hee, e.image_closure, hee, image_sdiff Subtype.val_injective,
      image_sdiff (hee ▸ e.injective), hvalP, hmoved, hnew]
    rw [← hemb.closure_image_eq, image_sdiff Subtype.val_injective, hcore', hpP,
      S.coe_image_cutParts, hRσ, hA]
  have hhT : Continuous (B.shear ∘ h ∘ T) := (hee ▸ e.continuous).comp (hh.continuous.comp T.continuous)
  refine S'.isDecomposition_of_eventuallyEq (h := B.shear ∘ h) ((hΦ ▸ Φ.contMDiff).comp_contMDiffOn hs)
    (fun x hx v hv => ?_) hhT ((hee ▸ e.injective).comp (hh.injective.comp T.injective))
    (by rw [range_comp, range_comp, T.surjective.range_eq, image_univ, hr, hcut]) hP
    (fun x hx _ => (hV.eventually_mem (hPV hx)).mono fun y hy => ?_) hmeet
    ⟨d', ?_, fun z => ?_, fun a ha => ?_, ?_, ?_, ?_, ?_⟩
  · have hint : IsOpen ((𝓡∂ 3).interior M') := (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
    exact hv.map_preservesAt ((B.preservesAt_shear (h x)).comp
      (preservesAt_of_isPositiveFrame (hpos x hx)) ((hΦ ▸ Φ.mdifferentiable (by simp)) _)
      ((hs.contMDiffAt (hint.mem_nhds hx)).mdifferentiableAt (by simp)))
  · show B.shear (h (T y)) = B.shear (h y)
    rw [hTV hy, id_eq]
  · exact e.isEmbedding.comp (IsEmbedding.subtypeVal.comp
      (hd₂.comp (κ.prodCongr (Homeomorph.refl ↥(Icc (-1 : ℝ) 1))).isEmbedding))
  · show e (d₂ (κ z, _) : M) = z
    rw [hd₂0]
    exact e.apply_symm_apply _
  · have := hd₂A (κ a.1, a.2) (he _ ▸ ha)
    rwa [← he, show e ((κ a.1).1 : M) = (a.1 : M) from e.apply_symm_apply _] at this
  · rw [hrd, himg subset_rfl (U := univ) (by rw [image_univ, Subtype.range_coe, hD]), image_univ,
      ψ.surjective.range_eq]
    exact image_mono (image_mono (subset_univ _))
  · rw [himg hsub.2.2 hcore', himgN, hnew]
  · rw [hclR 1 hsub.1 (by rw [S.keptPart_one]; exact hp), S'.keptPart_one]
  · rw [hclR (-1) hsub.2.1 (by rw [S.keptPart_neg_one]; exact hm), S'.keptPart_neg_one]

omit [CompactSpace M'] [T2Space M'] in
/-- The skew keeps the cut and the two copies. -/
theorem skewing_image_eq {A : Set M} (hA : A = S.cut ∨ ∃ σ, A = S.side σ) :
    B.skewing '' A = A := by
  obtain ⟨Φ, hΦ⟩ := B.exists_diffeomorph_skewing
  have key : ∀ p, B.skewing p ∈ A ↔ p ∈ A := fun p => by
    by_cases h : p ∈ range W.chart
    · obtain ⟨x, rfl⟩ := h
      have e : (B.skewMap x).1 2 = x.1 2 := by simp [skewMap]
      rw [B.skewing_chart]
      rcases hA with rfl | ⟨σ, rfl⟩
      · rw [W.chart_mem_cut_iff, W.chart_mem_cut_iff, e]
      · rw [W.chart_mem_side_iff, W.chart_mem_side_iff, e]
    · rw [B.skewing_of_notMem h]
  ext y
  refine ⟨fun ⟨p, hp, hpy⟩ => hpy ▸ (key p).2 hp, fun hy => ?_⟩
  obtain ⟨p, rfl⟩ := (hΦ ▸ Φ.surjective : Surjective B.skewing) y
  exact mem_image_of_mem _ ((key p).1 hy)

/-- **Bends keep decompositions.** -/
theorem isDecomposition_moved (hγ : γ.IsBalanced) (h : IsDecomposingTube γ (B.move ∘ S.tube))
    (hdec : S.IsDecomposition γ') : (moved S B.move h).IsDecomposition γ' := by
  obtain ⟨Φ, hΦ⟩ := B.exists_diffeomorph_move
  refine B.isDecomposition_of_shear hγ _ ?_ (fun σ => ?_) hdec
  · rw [cut_moved S (hΦ ▸ Φ.bijective) h, move, image_comp, B.skewing_image_eq (Or.inl rfl)]
  · rw [side_moved S h σ, move, image_comp, B.skewing_image_eq (Or.inr ⟨σ, rfl⟩)]

end Sutured.GoodSurface.Window.Bend
