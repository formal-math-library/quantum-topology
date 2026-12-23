/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Spanning.Loops.Space
import Canon.DGGPR.Proofs.Local.RowMove
import Canon.Homfly.GraphBasis.Proofs.Spanning.Transfer

/-!
# Graphs of the standard handlebody drawn near the loops

The drawing space of the standard handlebody is its inside, seen in the cube.  As the handlebody
off the loops is a collar of the surface, a graph in it is compressed into every neighbourhood of
the loops, and the vector of its filling is a multiple of that of a figure drawn there.

## Main results

* `ShortProofs.SurgeryHQFT.exists_spaceDiffeo_conj`: a compactly supported diffeomorphism of the
  inside seen in the cube.
* `ShortProofs.SurgeryHQFT.IsLocalTheory.exists_shown_near_loops`: graphs drawn near the loops.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning RibbonGraphB
open FieldTheoryResults.SurgeryHQFT SkeinStructure.GraphBasis BordismB

noncomputable section

universe w v u

namespace ShortProofs.SurgeryHQFT

variable {g : ℕ}

/-- The map to the cube undoes the map back to space. -/
theorem toCube_cubeShear (p : ℝ × ℝ × ℝ) : toCube g (cubeShear g p) = p := by
  have := halfSide_pos g
  have h : cubeSides g = (2 * halfSide g, 2 * halfSide g) := rfl
  have hs := fun q => Model.shearInv_shearMap g (o := cubeOrigin g) (a := cubeSides g) (c := 2)
    ⟨by rw [h]; positivity, by rw [h]; positivity⟩ two_ne_zero 0 q
  exact ((hs _).symm.trans (congrArg _ (cubeShear_toCube g (cubeShear g p)))).trans (hs p)

/-- The inside of the handlebody lies in the box around it. -/
theorem abs_lt_of_mem_openSolid {q : ℝ × ℝ × ℝ} (hq : q ∈ Model.openSolid g) :
    |q.1| < halfSide g ∧ |q.2.1| < halfSide g ∧ |q.2.2| < sheetHeight g := by
  have h : q.2.2 ^ 2 < sheetProfile g (q.1, q.2.1) := by
    have h' : _ < Canon.HandlebodyProfile.rounded g (Skein.ofCoords3 q) := hq
    rw [Canon.HandlebodyProfile.rounded, Skein.ofCoords3_apply,
      Canon.HandlebodyProfile.profile_congr (q' := !₂[q.1, q.2.1, 0]) (by simp) (by simp)] at h'
    simp only [Matrix.cons_val] at h'
    show _ < Canon.HandlebodyProfile.profile g !₂[q.1, q.2.1, 0] - _
    linarith
  have hdisc : q.1 ^ 2 + q.2.1 ^ 2 < discSq g :=
    ((sheetProfile_pos_iff g).1 ((sq_nonneg _).trans_lt h)).1
  have hside : discSq g ≤ halfSide g ^ 2 := by
    have h1 := (rimGap_mem g).1
    simp only [discSq, halfSide]
    nlinarith [Nat.cast_nonneg (α := ℝ) g]
  have hR := halfSide_pos g
  refine ⟨abs_lt_of_sq_lt_sq ?_ hR.le, abs_lt_of_sq_lt_sq ?_ hR.le,
    abs_lt_of_sq_lt_sq (h.trans_le ?_) (sheetHeight_pos g).le⟩
  · nlinarith [sq_nonneg q.2.1]
  · nlinarith [sq_nonneg q.1]
  · rw [sq_sheetHeight, sheetProfile]
    exact sub_le_sub_right (Canon.HandlebodyProfile.profile_le_edge g _) _

/-- Interior points of the handlebody are read inside. -/
theorem toSpace_mem_openSolid {w : (Model.bordism g).carrier}
    (hw : w ∈ (𝓡∂ (2 + 1)).interior (Model.bordism g).carrier) :
    Model.toSpace g w ∈ Model.openSolid g := by
  by_contra h
  have hle : Model.toSpace g w ∈ Model.solid g := Model.range_toSpace g ▸ mem_range_self w
  obtain ⟨p, hp⟩ : ∃ p, Model.toSpace g w = p := ⟨_, rfl⟩
  rw [hp] at h hle
  have he : Canon.HandlebodyProfile.rounded g (Skein.ofCoords3 p) =
      Canon.StandardCollar.level g / 2 := le_antisymm (not_lt.1 h) hle
  rw [Canon.HandlebodyProfile.rounded, Skein.ofCoords3_apply,
    Canon.HandlebodyProfile.profile_congr (q' := !₂[p.1, p.2.1, 0]) (by simp) (by simp)] at he
  simp only [Matrix.cons_val] at he
  have hsurf : p ∈ surfaceInSpace g := by
    show p.2.2 ^ 2 = sheetProfile g (p.1, p.2.1)
    rw [sheetProfile]
    linarith
  obtain ⟨x, hx⟩ := exists_outEnd_eq g hsurf
  obtain rfl : (Model.bordism g).outEnd x = w := Model.injective_toSpace g (hx.trans hp.symm)
  rw [← ModelWithCorners.compl_boundary, (Model.bordism g).boundary_eq] at hw
  exact hw (Or.inr ⟨(halfLineMk 0, x), halfLineCoord_mk_of_nonneg le_rfl, rfl⟩)

section Conjugate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Limits.HasZeroMorphisms C]

/-- The drawing space is the inside of the handlebody seen in the cube. -/
theorem mem_drawingSpace_loopModel_iff {p : ℝ × ℝ × ℝ} :
    p ∈ drawingSpace (loopModel g : DecoratedCobordism DecoratedSurface.empty
      (loopSurface g : DecoratedSurface C)) ↔
      p ∈ openCube ∧ cubeShear g p ∈ Model.openSolid g :=
  ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨h, h.1⟩⟩

/-- The inside of the handlebody seen in the cube is in the drawing space. -/
theorem toCube_mem_drawingSpace {q : ℝ × ℝ × ℝ} (hq : q ∈ Model.openSolid g) :
    toCube g q ∈ drawingSpace (loopModel g : DecoratedCobordism DecoratedSurface.empty
      (loopSurface g : DecoratedSurface C)) := by
  obtain ⟨h1, h2, h3⟩ := abs_lt_of_mem_openSolid hq
  exact mem_drawingSpace_loopModel_iff.2
    ⟨toCube_mem_openCube g h1 h2 h3, (cubeShear_toCube g q).symm ▸ hq⟩

/-- **A compactly supported diffeomorphism of the inside, seen in the cube.** -/
theorem exists_spaceDiffeo_conj
    (ψ : (Model.bordism g).carrier ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (Model.bordism g).carrier)
    (hor : (Model.bordism g).orientation.Preserves (Model.bordism g).orientation ψ)
    {K : Set (Model.bordism g).carrier} (hK : IsCompact K)
    (hKi : K ⊆ (𝓡∂ (2 + 1)).interior (Model.bordism g).carrier) (hfix : ∀ x ∉ K, ψ x = x) :
    ∃ Θ : SpaceDiffeo, IsSupportedIn Θ (drawingSpace (loopModel g :
        DecoratedCobordism DecoratedSurface.empty (loopSurface g : DecoratedSurface C))) ∧
      ∀ p ∈ drawingSpace (loopModel g :
          DecoratedCobordism DecoratedSurface.empty (loopSurface g : DecoratedSurface C)),
        Θ p = toCube g (Model.toSpace g (ψ (Model.ofSpace g (cubeShear g p)))) := by
  classical
  set M : DecoratedCobordism DecoratedSurface.empty (loopSurface g : DecoratedSurface C) :=
    loopModel g
  set V := drawingSpace M
  have hV : IsOpen V := isOpen_drawingSpace M
  set K' := toCube g '' (Model.toSpace g '' K)
  have hK' : IsCompact K' :=
    (hK.image (Model.contMDiff_toSpace g).continuous).image (contDiff_toCube g).continuous
  have hK'V : K' ⊆ V := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact toCube_mem_drawingSpace (toSpace_mem_openSolid (hKi hx))
  let F : ((Model.bordism g).carrier → (Model.bordism g).carrier) → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
    fun φ p => if p ∈ V then toCube g (Model.toSpace g (φ (Model.ofSpace g (cubeShear g p))))
      else p
  have hsolid : ∀ {p}, p ∈ V → cubeShear g p ∈ Model.openSolid g := fun hp =>
    (mem_drawingSpace_loopModel_iff.1 hp).2
  have hoff : ∀ φ : (Model.bordism g).carrier → (Model.bordism g).carrier,
      (∀ x ∉ K, φ x = x) → ∀ p ∉ K', F φ p = p := fun φ hφ p hp => by
    by_cases hpV : p ∈ V
    · have e := Model.toSpace_ofSpace g (Model.openSolid_subset_solid g (hsolid hpV))
      show (if p ∈ V then _ else _) = p
      rw [if_pos hpV, hφ _ fun h => hp ⟨_, ⟨_, h, e⟩, toCube_cubeShear p⟩, e, toCube_cubeShear]
    · exact if_neg hpV
  have hinside : ∀ φ : (Model.bordism g).carrier → (Model.bordism g).carrier, Injective φ →
      (∀ x ∉ K, φ x = x) → ∀ {p}, p ∈ V →
      φ (Model.ofSpace g (cubeShear g p)) ∈ (𝓡∂ (2 + 1)).interior (Model.bordism g).carrier := by
    intro φ hinj hφ p hp
    by_cases h : Model.ofSpace g (cubeShear g p) ∈ K
    · exact hKi (Classical.byContradiction fun h' => h' ((hinj (hφ _ h')).symm ▸ h))
    · rw [hφ _ h]
      exact isInteriorPoint_ofSpace (hsolid hp)
  have hinv : ∀ (φ φ' : (Model.bordism g).carrier → (Model.bordism g).carrier), Injective φ' →
      (∀ x ∉ K, φ' x = x) → (∀ x, φ (φ' x) = x) → ∀ p, F φ (F φ' p) = p := by
    intro φ φ' hinj hφ' h p
    by_cases hp : p ∈ V
    · have hin := hinside φ' hinj hφ' hp
      have e : F φ' p = toCube g (Model.toSpace g (φ' (Model.ofSpace g (cubeShear g p)))) :=
        if_pos hp
      show (if F φ' p ∈ V then _ else _) = p
      rw [e, if_pos (toCube_mem_drawingSpace (toSpace_mem_openSolid hin)), cubeShear_toCube,
        Model.ofSpace_toSpace, h,
        Model.toSpace_ofSpace g (Model.openSolid_subset_solid g (hsolid hp)), toCube_cubeShear]
    · have e : F φ' p = p := if_neg hp
      show (if F φ' p ∈ V then _ else _) = p
      rw [e, if_neg hp]
  have hshear : ContDiff ℝ ∞ (cubeShear g) :=
    Model.contDiff_shearMap g _ _ _ contDiff_const
  have hread : ∀ (φ : (Model.bordism g).carrier → (Model.bordism g).carrier), ∀ p ∈ V,
      F φ =ᶠ[𝓝 p] fun q => toCube g (Model.toSpace g (φ (Model.ofSpace g (cubeShear g q)))) :=
    fun φ p hp => eventually_of_mem (hV.mem_nhds hp) fun q hq => if_pos hq
  have hsmooth : ∀ φ : (Model.bordism g).carrier → (Model.bordism g).carrier,
      ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ φ → (∀ x ∉ K, φ x = x) →
      ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (F φ) := by
    intro φ hφs hφ p
    by_cases hp : p ∈ V
    · refine ContMDiffAt.congr_of_eventuallyEq ?_ (hread φ p hp)
      exact (contDiff_toCube g).contMDiff.contMDiffAt.comp p
        ((Model.contMDiff_toSpace g).contMDiffAt.comp p (hφs.contMDiffAt.comp p
          (((Model.contMDiffOn_ofSpace g).contMDiffAt
            ((Model.isOpen_openSolid g).mem_nhds (hsolid hp))).comp p
              hshear.contMDiff.contMDiffAt)))
    · exact contMDiffAt_id.congr_of_eventuallyEq (eventually_of_mem
        (hK'.isClosed.isOpen_compl.mem_nhds fun h => hp (hK'V h)) (hoff φ hφ))
  have hfix' : ∀ x ∉ K, ψ.symm x = x := fun x hx => by
    conv_lhs => rw [← hfix x hx]
    exact ψ.symm_apply_apply x
  let Θ : SpaceDiffeo :=
    { toFun := F ψ
      invFun := F ψ.symm
      left_inv := hinv _ _ ψ.injective hfix ψ.symm_apply_apply
      right_inv := hinv _ _ ψ.symm.injective hfix' ψ.apply_symm_apply
      contMDiff_toFun := hsmooth _ ψ.contMDiff hfix
      contMDiff_invFun := hsmooth _ ψ.symm.contMDiff hfix' }
  refine ⟨Θ, ⟨fun p => ?_, K', hK', hK'V, hoff _ hfix⟩, fun p hp => if_pos hp⟩
  by_cases hp : p ∈ V
  · refine det3_pos_of_preservesAt ?_
    have hpos : ∀ q, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (cubeShear g) q := fun q =>
      preservesAt_space_of_det3_pos (Model.det3_fderiv_shearMap_pos g (a := cubeSides g)
        ⟨by have := halfSide_pos g; positivity, by have := halfSide_pos g; positivity⟩ two_pos
        contDiff_const q)
    have hd : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (cubeShear g) q := fun q =>
      (hshear.differentiable (by simp) q).mdifferentiableAt
    have hdof : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) (Model.ofSpace g)
        (cubeShear g p) :=
      ((Model.contMDiffOn_ofSpace g).contMDiffAt
        ((Model.isOpen_openSolid g).mem_nhds (hsolid hp))).mdifferentiableAt (by simp)
    refine Manifold.Orientation.PreservesAt.of_comp_left (hpos _) ?_ (hd _)
      (Θ.contMDiff.mdifferentiableAt (by simp))
    have h1 := (Model.preservesAt_ofSpace g (hsolid hp)).comp (hpos p) hdof (hd p)
    have h2 := (hor _).comp h1 (ψ.contMDiff.mdifferentiableAt (by simp)) (hdof.comp p (hd p))
    have h3 := (Model.preserves_toSpace g _).comp h2
      ((Model.contMDiff_toSpace g).mdifferentiableAt (by simp))
      ((ψ.contMDiff.mdifferentiableAt (by simp)).comp p (hdof.comp p (hd p)))
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [hread ψ p hp] with q hq
    show _ = cubeShear g (F ψ q)
    rw [hq, cubeShear_toCube]
    rfl
  · have e : (Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) =ᶠ[𝓝 p] id :=
      eventually_of_mem (hK'.isClosed.isOpen_compl.mem_nhds fun h => hp (hK'V h)) (hoff _ hfix)
    rw [e.fderiv_eq, fderiv_id]
    norm_num [det3]

end Conjugate

/-- **Compression to the loops.**  A compact set of interior points of the handlebody is carried
into every neighbourhood of the loops by a diffeomorphism which keeps the orientation and moves
only a compact set of interior points. -/
theorem exists_compression_loops (hg : 0 < g) {U L : Set (Model.bordism g).carrier} (hU : IsOpen U)
    (hloop : Model.toSpace g ⁻¹' loopSupport g ⊆ U) (hLc : IsCompact L)
    (hLi : L ⊆ (𝓡∂ (2 + 1)).interior (Model.bordism g).carrier) :
    ∃ (ψ : (Model.bordism g).carrier ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ (Model.bordism g).carrier)
      (K : Set (Model.bordism g).carrier), IsCompact K ∧
      K ⊆ (𝓡∂ (2 + 1)).interior (Model.bordism g).carrier ∧ (∀ x ∉ K, ψ x = x) ∧
      (Model.bordism g).orientation.Preserves (Model.bordism g).orientation ψ ∧ ψ '' L ⊆ U := by
  let p₀ : (Model.surface g).carrier := Classical.arbitrary (Canon.HandlebodyProfile.Surface g)
  let B := Model.bordism g
  let G : Set B.carrier := (modelLoops hg p₀).support
  have hG : G = Model.toSpace g ⁻¹' loopSupport g :=
    Set.ext fun x => mem_support_modelLoops_iff hg p₀ x
  have hbox : ∀ {s : Set ℝ}, s ⊆ Icc 0 1 → IsCompact s → ∀ {e : ℝ × ℝ × ℝ → B.carrier},
      IsBoxEmbedding (modelBare g p₀).toCobordism e →
      IsCompact (e '' (s ×ˢ Icc (0 : ℝ) 1 ×ˢ {(0 : ℝ)})) := by
    rintro s hs hsc e ⟨U, -, hU, he, -⟩
    exact (hsc.prod (isCompact_Icc.prod isCompact_singleton)).image_of_continuousOn
      (he.continuousOn.mono ((Set.prod_mono hs (Set.prod_mono subset_rfl
        (singleton_subset_iff.2 (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 by norm_num)))).trans hU))
  have hGc : IsClosed G := ((isCompact_iUnion fun c =>
      hbox subset_rfl isCompact_Icc ((modelLoops hg p₀).isBoxEmbedding_coupon c)).union
    (isCompact_iUnion fun a => hbox (singleton_subset_iff.2 ⟨by norm_num, by norm_num⟩)
      isCompact_singleton ((modelLoops hg p₀).isBoxEmbedding_arc a))).isClosed
  have hGi : G ⊆ (𝓡∂ (2 + 1)).interior B.carrier := (modelLoops hg p₀).support_subset_interior
  have hbd : (𝓡∂ (2 + 1)).boundary B.carrier = B.outCollar '' {q | halfLineCoord q.1 = 0} := by
    refine B.boundary_eq.trans (union_eq_right.2 ?_)
    rintro _ ⟨q, -, rfl⟩
    exact isEmptyElim q.2
  have hband : ∀ {S : Set B.carrier}, IsCompact S → S ⊆ (𝓡∂ (2 + 1)).interior B.carrier →
      ∃ ε > 0, ∀ q, halfLineCoord q.1 < ε → B.outCollar q ∉ S := by
    intro S hS hSi
    have hc : Topology.IsClosedEmbedding fun q : {q : EuclideanHalfSpace 1 ×
        (Model.surface g).carrier // halfLineCoord q.1 ≤ 1} => B.outCollar q.1 := by
      have : CompactSpace {q : EuclideanHalfSpace 1 × (Model.surface g).carrier //
          halfLineCoord q.1 ≤ 1} := by
        refine isCompact_iff_compactSpace.1 (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image
          continuous_halfLineMk).prod isCompact_univ |>.of_isClosed_subset
            (isClosed_le (continuous_halfLineCoord.comp continuous_fst) continuous_const) ?_)
        exact fun q hq => ⟨⟨_, ⟨halfLineCoord_nonneg _, hq⟩, halfLineMk_coord _⟩, trivial⟩
      exact (B.isOpenEmbedding_outCollar.continuous.comp continuous_subtype_val).isClosedEmbedding
        fun a b h => Subtype.ext (B.injective_outCollar h)
    rcases (((halfLineCoord ∘ Prod.fst) ∘ Subtype.val) ''
      ((fun q : {q : EuclideanHalfSpace 1 × (Model.surface g).carrier // halfLineCoord q.1 ≤ 1} =>
        B.outCollar q.1) ⁻¹' S)).eq_empty_or_nonempty.imp_right
          ((hc.isCompact_preimage hS).image ((continuous_halfLineCoord.comp continuous_fst).comp
            continuous_subtype_val)).exists_isLeast with h | h
    · exact ⟨1, one_pos, fun q hq hmem => Set.eq_empty_iff_forall_notMem.1 h _
        ⟨⟨q, hq.le⟩, hmem, rfl⟩⟩
    · obtain ⟨m, ⟨⟨q₀, hq₀⟩, hm, rfl⟩, hmin⟩ := h
      refine ⟨halfLineCoord q₀.1, (halfLineCoord_nonneg _).lt_of_ne fun e => ?_,
        fun q hq hmem => (hmin ⟨⟨q, hq.le.trans hq₀⟩, hmem, rfl⟩).not_gt hq⟩
      have := hSi hm
      rw [← ModelWithCorners.compl_boundary, hbd] at this
      exact this ⟨q₀, e.symm, rfl⟩
  obtain ⟨ε₀, hε₀, hG₀⟩ := hband hGc.isCompact hGi
  obtain ⟨ε, hε, hL⟩ := hband hLc hLi
  obtain ⟨e, he⟩ := exists_modelLoops_retraction hg p₀
  let h : {x // x ∉ G} ≃ₜ {p : (Model.surface g).carrier // p ∉ (∅ : Set _)} × Ico (0 : ℝ) 1 :=
    e.trans (((Homeomorph.Set.univ (Model.surface g).carrier).symm.trans
      (Homeomorph.setCongr (Set.compl_empty).symm)).prodCongr (Homeomorph.refl _))
  obtain ⟨s, Φ, hs0, hs1, hsε, hΦ⟩ := exists_diffeomorph_product
    (B := (Model.surface g).carrier) (c := B.outCollar) B.isLocalDiffeomorph_outCollar
    B.injective_outCollar hbd hGc isClosed_empty hε₀
    (fun q hq => iff_of_false (hG₀ q hq) (notMem_empty _)) h fun x p hx => by
      have key : e x = (p.1, ⟨0, le_rfl, zero_lt_one⟩) := by
        obtain ⟨x, hx'⟩ := x
        obtain rfl : x = (modelBare g p₀).incl₁ p.1 := hx
        exact he p.1 hx'
      refine Prod.ext (Subtype.ext ?_) ?_
      · show (e x).1 = p.1
        rw [key]
      · show (e x).2 = _
        rw [key]
  obtain ⟨ψ, K, hK, hKi, hfix, hor, hψ⟩ := exists_compression_of_diffeomorph B.orientation
    B.isLocalDiffeomorph_outCollar B.injective_outCollar hbd hGc isClosed_empty hs0 hs1
    (fun q hq => iff_of_false (hG₀ q (hq.trans_lt hsε)) (notMem_empty _)) Φ hΦ hU
    (hG.subset.trans hloop) hε
    (L := L) fun q hq hmem => (hL q hq hmem).elim
  exact ⟨ψ, K, hK, fun x hx => (hKi hx).1, hfix, hor, hψ⟩

section Theory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C]
  {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty} {θ : 𝟭 C ≅ 𝟭 C}

/-- **Graphs drawn near the loops.**  The vector of a filling of the standard surface by the
standard handlebody is a multiple of that of a figure shown by the handlebody in any given
neighbourhood of its loops. -/
theorem IsLocalTheory.exists_shown_near_loops (hT : IsLocalTheory θ obj map μ u)
    (hS : HasDiagramSubstitution θ map u) (hg : 0 < g)
    (T : CobordismGraph (S := DecoratedSurface.empty) (S' := (loopSurface g : DecoratedSurface C))
      (loopModel g : DecoratedCobordism DecoratedSurface.empty
        (loopSurface g : DecoratedSurface C)).toBordismB) (n : ℤ) {N : Set (ℝ × ℝ × ℝ)}
    (hN : IsOpen N) (hloop : toCube g '' loopSupport g ⊆ N) :
    ∃ G, IsShown (loopModel g : DecoratedCobordism DecoratedSurface.empty
        (loopSurface g : DecoratedSurface C)) G ∧ PointsIn G N ∧
      ∃ c : k, SkeinStructure.GraphBasis.fillingVector map u
          (⟨(loopModel g : DecoratedCobordism DecoratedSurface.empty
            (loopSurface g : DecoratedSurface C)).toBordismB, T, n⟩ :
            DecoratedCobordism DecoratedSurface.empty (loopSurface g : DecoratedSurface C)) =
        c • figureValue (SkeinStructure.GraphBasis.fillingVector map u) (loopModel g) G := by
  classical
  let M : DecoratedCobordism DecoratedSurface.empty (loopSurface g : DecoratedSurface C) :=
    loopModel g
  have hM : M.graph.IsSpine :=
    IsSpine.intro (fun _ => rfl)
      (fun c => (List.length_map _).trans_le (length_vertexEnds_le g 0 c))
      (exists_homeomorph_support_compl g 0 Fin.elim0)
  have hnone : ∀ a ∈ M.graph.top.pts, False := fun a ha => by
    obtain ⟨i, -⟩ := ha
    exact i.elim0
  obtain ⟨D, hD, hDV, c, hc⟩ := hT.exists_drawnFilling_smul hM T n (isOpen_drawingSpace M)
    subset_rfl (fun p hp => ⟨M.graph.support_subset_nhd hp, hp.2⟩)
    fun a ha => (hnone a ha).elim
  have hcube : D.support ⊆ openCube := fun p hp => by
    rcases DGGPR.mem_openCube_or_face D hp with h | ⟨top, a, ha, rfl⟩
    · exact h
    cases top
    · exact absurd ha (notMem_empty a)
    · exact (hnone a ha).elim
  have hDV' : D.support ⊆ drawingSpace M := fun p hp => hDV ⟨hp, hcube hp⟩
  set L := (fun p => Model.ofSpace g (cubeShear g p)) '' D.support
  have hLc : IsCompact L := (RibbonGraphB.Diagram.isCompact_support D).image_of_continuousOn
    ((Model.contMDiffOn_ofSpace g).continuousOn.comp
      (Model.contDiff_shearMap g _ _ _ contDiff_const).continuous.continuousOn
      fun p hp => (mem_drawingSpace_loopModel_iff.1 (hDV' hp)).2)
  have hLi : L ⊆ (𝓡∂ (2 + 1)).interior (Model.bordism g).carrier := by
    rintro _ ⟨p, hp, rfl⟩
    exact isInteriorPoint_ofSpace (mem_drawingSpace_loopModel_iff.1 (hDV' hp)).2
  obtain ⟨ψ, K, hK, hKi, hfix, hor, hψ⟩ := exists_compression_loops hg
    (U := (fun x => toCube g (Model.toSpace g x)) ⁻¹' N) (L := L)
    (hN.preimage ((contDiff_toCube g).continuous.comp (Model.contMDiff_toSpace g).continuous))
    (fun x hx => hloop ⟨_, hx, rfl⟩) hLc hLi
  obtain ⟨Θ, hΘ, hΘeq⟩ := exists_spaceDiffeo_conj (C := C) ψ hor hK hKi hfix
  have hG₀ := isShown_innerFigure (M := M) D hD
  have hN' : ∀ p ∈ D.support, Θ p ∈ N := fun p hp => by
    rw [hΘeq p (hDV' hp)]
    exact hψ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  refine ⟨(innerFigure D.figure).map Θ, hG₀.map hΘ, ⟨?_, ?_⟩, c, hc.trans ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hN' _ (D.fst_mem_support_of_mem_figure hz.1)
  · rintro _ ⟨_, ⟨d, rfl⟩, rfl⟩ q
    exact hN' _ (D.plaque_mem_support d q.2)
  · have hv := hT.isLocalFunction hS (loopSurface g : DecoratedSurface C)
    rw [hv.figureValue_map hG₀ hΘ, hv.figureValue_eq D hD (.refl _) (map_refl _).symm]

end Theory

end ShortProofs.SurgeryHQFT

end
