import Canon.DGGPR.Proofs.ClosedInvariant.TradeLaw
import Canon.DGGPR.Proofs.Spanning.Compression.Compress
import Canon.DGGPR.StateSpace.Proofs.Bound.CouponBallLegs

/-!
# Fillings pushed down to a compressed surface

The lower piece of the surgered cylinder of a compression carries no coupon.  So fillings of a
surface followed by it still have no ribbon of a colour from a given set on a coupon, and by the
law of a surgery trade their vectors span at least as much as those of the fillings.  The marks of
the compressed surface are those of the surface and two of the colour of the trade, one of each
sign.

## Main definitions

* `FieldTheoryResults.DGGPR.marksRow`: a row listing the marks of a surface.

## Main results

* `FieldTheoryResults.DGGPR.AvoidsAtCoupons.glue`: gluing with a piece without coupons.
* `FieldTheoryResults.DGGPR.exists_pushedFillings`: one compression.
-/

open scoped Manifold ContDiff Topology
open CategoryTheory MonoidalCategory Set RibbonGraphB BordismB
open _root_.DGGPR _root_.DGGPR.Spanning _root_.DGGPR.Universal Canon.SpinTQFT DefectTQFT.RT

noncomputable section

namespace FieldTheoryResults.DGGPR

universe v u

section Graphs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' S'' : DecoratedSurface C}

/-- Gluing with a piece without coupons puts no new colour on a coupon. -/
theorem AvoidsAtCoupons.glue {M : DecoratedCobordism S S'} {N : DecoratedCobordism S' S''}
    {X : DecoratedCobordism S S''} {𝒢 : Set C} (hM : AvoidsAtCoupons 𝒢 M)
    (hN : N.graph.figure.2 = ∅) (hV : M.IsGluing N X) : AvoidsAtCoupons 𝒢 X := by
  obtain ⟨j₁, j₂, hg, -, h1, h2, -⟩ := hV
  intro z hz w hw hzw
  rcases h2.subset hw with ⟨w₀, hw₀, rfl⟩ | ⟨w₀, hw₀, -⟩
  swap
  · exact absurd (hN.subset hw₀) (notMem_empty _)
  obtain ⟨q, hq⟩ := hzw
  replace hq : j₁ (w₀.1 q) = z.1 := hq
  obtain ⟨h, wd, ⟨cd, rfl⟩, -, hs₀⟩ := (CobordismGraph.mem_figure_snd_iff _ _).1 hw₀
  obtain ⟨q₀, hq₀⟩ := (show w₀.1 q ∈ _ from hs₀.range_eq ▸ mem_range_self q)
  have hout : ∀ y, w₀.1 q ≠ M.toBordismB.outEnd y := fun y => by
    rw [← hq₀]
    exact CobordismGraph.chart_ne_outEnd M.graph h (plaque_mem_nhd M.graph cd q₀) y
  have hnot : z.1 ∉ range (j₁ ∘ M.toBordismB.outEnd) := by
    rintro ⟨y, e⟩
    exact hout y (hg.injective_left (e.trans hq.symm)).symm
  rcases h1.subset (show z ∈ {z ∈ X.graph.figure.1 |
      z.1 ∉ range (j₁ ∘ M.toBordismB.outEnd)} from ⟨hz, hnot⟩) with h' | h'
  · obtain ⟨z₀, hz₀, rfl⟩ := h'
    exact hM z₀ hz₀ w₀ hw₀ ⟨q, hg.injective_left hq⟩
  · obtain ⟨z₀, -, rfl⟩ := h'
    obtain ⟨y, hy, -⟩ := (hg.eq_iff _ _).1 hq
    exact absurd hy (hout y)

/-- The colours of the ribbons of a graph are finitely many. -/
theorem finite_colours (W : DecoratedCobordism S S') :
    ((fun z => z.2.2.2) '' W.graph.figure.1).Finite := by
  refine (finite_range W.graph.diagram.colouring.ribbon).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨h, w, hw, -, rfl⟩ := (CobordismGraph.mem_figure_fst_iff _ _).1 hz
  obtain ⟨r, s, -, a, -, b, -, γ, rfl⟩ := hw
  exact mem_range_self r

/-- A row listing the colours and signs of the marks of a surface. -/
def marksRow (S : DecoratedSurface C) : List (C × Bool) :=
  S.finite_marks.toFinset.toList.map fun p => (p.colour, p.positive)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- Every list of the marks gives the row of the marks up to order. -/
theorem marksRow_perm {ms : List (MarkedPoint C S.surface)} (hnd : ms.Nodup)
    (h : ∀ p, p ∈ ms ↔ p ∈ S.marks) :
    (marksRow S).Perm (ms.map fun p => (p.colour, p.positive)) :=
  ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) hnd).2 fun p => by simp [h]).map _

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- An entry of the row is the colour and sign of a mark. -/
theorem mem_marksRow {a : C × Bool} :
    a ∈ marksRow S ↔ ∃ p ∈ S.marks, (p.colour, p.positive) = a := by
  simp [marksRow]

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The marks of the middle surface of a compression. -/
theorem marksRow_middle_perm {B : BandSurgery S}
    {γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier} {c : γ.CutAndCap}
    (K : B.LevelCut c) (hc : c.band = B.band) (G : C) :
    (marksRow (K.middle hc G)).Perm ((G, true) :: (G, false) :: marksRow S) := by
  classical
  let push : ↥S.marks → MarkedPoint C (cutSurface c) := fun p =>
    BandSurgery.LevelCut.pushMark c p.1 (B.mark_notMem_curve hc p.2)
  let ctr := BandSurgery.LevelCut.centreMark c G
  have hpush : Function.Injective push := fun p q h =>
    Subtype.ext (BandSurgery.LevelCut.injOn_pushMark p.2 q.2 (B.mark_notMem_curve hc p.2)
      (B.mark_notMem_curve hc q.2) (congrArg MarkedPoint.pt h))
  have hne : ∀ p b, push p ≠ ctr b := fun p b h =>
    BandSurgery.LevelCut.toFun_ne_centre (B.mark_notMem_curve hc p.2) b (congrArg MarkedPoint.pt h)
  let ms : List ↥S.marks := S.finite_marks.toFinset.toList.pmap (fun p h => ⟨p, h⟩)
    fun p h => by simpa using h
  have hms : ∀ p, p ∈ ms := fun p => by simp [ms, List.mem_pmap]
  have hmap : ms.map (fun p => (p.1.colour, p.1.positive)) = marksRow S := by
    simp [ms, marksRow, List.map_pmap, List.pmap_eq_map]
  refine ((marksRow_perm (S := K.middle hc G) (ms := ctr true :: ctr false :: ms.map push) ?_
    ?_).trans ?_)
  · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, (List.Nodup.pmap
      (fun p hp q hq h => congrArg Subtype.val h) (Finset.nodup_toList _)).map hpush⟩⟩
    · simp only [List.mem_cons, List.mem_map, not_or, not_exists, not_and]
      exact ⟨fun h => Bool.false_ne_true (congrArg MarkedPoint.positive h).symm,
        fun p _ h => hne p true h⟩
    · simp only [List.mem_map, not_exists, not_and]
      exact fun p _ h => hne p false h
  · intro p
    simp only [List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | rfl | ⟨q, -, rfl⟩)
      exacts [Or.inr ⟨true, rfl⟩, Or.inr ⟨false, rfl⟩, Or.inl ⟨q, rfl⟩]
    · rintro (⟨q, rfl⟩ | ⟨b, rfl⟩)
      · exact Or.inr (Or.inr ⟨q, hms q, rfl⟩)
      · cases b
        exacts [Or.inr (Or.inl rfl), Or.inl rfl]
  · rw [List.map_cons, List.map_cons, List.map_map]
    exact List.Perm.of_eq (congrArg₂ List.cons rfl (congrArg₂ List.cons rfl hmap))

/-- The trade of a compression, with no coupon in the piece below. -/
theorem exists_lowerTrade {B : BandSurgery S}
    {γ : Canon.SimpleClosedCurve (𝓡 2) S.surface.toOther.carrier} {c : γ.CutAndCap}
    (K : B.LevelCut c) (hc : c.band = B.band) (G : C)
    (f : RibbonDiagramB.obj (B.startRow G) ⟶ RibbonDiagramB.obj (B.startRow G)) :
    ∃ (lower : DecoratedCobordism S (K.middle hc G))
      (upper : DecoratedCobordism (K.middle hc G) S) (V W : DecoratedCobordism S S)
      (τ : Fin 1 → Circle × ℂ → V.toBordismB.carrier)
      (σ : Fin 1 → Circle × ℂ → W.toBordismB.carrier)
      (ψ : V.toBordismB.carrier → W.toBordismB.carrier) (χ : ℝ × ℝ × ℝ → V.toBordismB.carrier)
      (U : Set (ℝ × ℝ × ℝ)) (graph rest : BordismFigure C V.toBordismB.carrier),
      lower.graph.figure.2 = ∅ ∧
      lower.IsAdmissible ∧ upper.IsAdmissible ∧ lower.IsGluing upper V ∧ W.IsAdmissible ∧
      W.IsMappingCylinder (Diffeomorph.refl _ S.surface.carrier _) ∧
      IsSurgeryTrade (B.startRow G) f G V W τ σ ψ χ U graph rest ∧
      ∀ t ∈ Ioo (-1 : ℝ) 2, χ (1 / 2, 1 / 4, t) ∈ Canon.coreCircle (τ 0) ∧
        χ (1 / 2, 3 / 4, t) ∉ Canon.coreCircle (τ 0) := by
  obtain ⟨T₁, T₂, h₁, h₂⟩ := K.exists_halves hc G
  -- the expression of one coupon, in the whole column and in the part of it above
  obtain ⟨T₀, hT₀⟩ := B.exists_isCubeFamilyIn_start G 0
  obtain ⟨X, hX⟩ := exists_couponMember_of_row _ _ f _ _ _ _ _ _ hT₀
  obtain ⟨φ, hφ, -, hXf⟩ := hX.member ()
  obtain ⟨Y, hY⟩ := exists_couponMember_of_row _ _ f _ _ _ _ _ _ (K.isCubeFamilyIn_upper 0 h₂)
  obtain ⟨θ, hθ, -, hYf⟩ := hY.member ()
  have hT := (X.graph.figure_map φ hφ).trans hXf
  have hoff : ∀ p ∈ columnRegion, B.columnChart p ∉ range K.lowerMap := fun p hp =>
    K.columnChart_notMem_range_lowerMap hp
  have hcoup : ∀ w ∈ (X.graph.map φ hφ).figure.2, ∀ q, w.1 q ∉ range K.lowerMap := by
    intro w hw q
    rcases hT.le.2 hw with h | ⟨w₀, hw₀, -, he⟩
    · exact h.elim
    obtain ⟨q', e⟩ : w.1 q ∈ range (B.columnChart ∘ w₀.1) := he.range_eq ▸ mem_range_self q
    exact e ▸ hoff _ (column_subset_columnRegion (mem_column_of_coupon _ hw₀ q'))
  have hsame : {z ∈ (X.graph.map φ hφ).figure.1 | z.1 ∈ range K.lowerMap} =
      {z ∈ (B.verticals ⊔ Spanning.coreFigure B.upTube G).1 | z.1 ∈ range K.lowerMap} := by
    rw [hT, B.verticals_sup_core_eq]
    ext z
    constructor <;> rintro ⟨hz | ⟨p, hp, rfl⟩, hl⟩ <;>
      first
      | exact ⟨Or.inl hz, hl⟩
      | exact absurd hl (hoff _ (column_subset_columnRegion (columnSlab_subset_column hp.2)))
  obtain ⟨n₂, hg⟩ := K.exists_isGluing hc (T₂ := Y.graph.map θ hθ) (T := X.graph.map φ hφ) h₁
    (by
      have hT₂ : (Y.graph.map θ hθ).figure =
          (K.above (X.graph.map φ hφ).figure).map K.upperInv := by
        rw [CobordismGraph.figure_map, hYf, hT, K.map_upperInv_sup_column]
      rw [hT₂, K.map_upperInv_map_upperMap]) hsame hcoup 0
  obtain ⟨W, σ, ψ, hW, hcyl, htr⟩ := B.exists_isSurgeryTrade G f (X.graph.map φ hφ) 0 hT
  refine ⟨_, _, _, W, _, σ, ψ, _, _, _, _, ?_, K.isAdmissible_lower hc G T₁ 0,
    K.isAdmissible_upper hc G (Y.graph.map θ hθ) n₂, hg, hW, hcyl, htr,
    fun t ht => B.columnLines_core ht⟩
  have h := congrArg Prod.snd h₁
  rw [K.below_startFigure] at h
  exact image_eq_empty.1 h

end Graphs

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i}
  {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {dp dm D : k}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

/-- **One compression of fillings.** A connected surface with first Betti number `b + 2` and a
projective mark has a connected one with first Betti number `b`, its marks and the pair of `G`,
and fillings of it whose vectors span at least as much as those of the given fillings; colours
that avoid the coupons of these avoid those of the new ones. -/
theorem exists_pushedFillings (hC : TensorCat.IsFiniteTensorCategory k C)
    (h1 : Simple (𝟙_ C)) (hθ : TensorCat.IsRibbon θ)
    (hu : TensorCat.IsDistinguishedInvertible (𝟙_ C))
    (hm : TensorCat.IsDualCoendMul (𝟭 C) hF m) (hε : TensorCat.IsCoendCounit (𝟭 C) F i ε)
    {θF : F ≅ F} (hθF : ∀ X : C, i X ≫ θF.hom = ((θ.hom.app X : X ⟶ X) ▷ (ᘁX : C)) ≫ i X)
    (hΛ : Λ ≠ 0) (hΛi : TensorCat.IsTwoSidedIntegral m ε Λ)
    (hdp : Λ ≫ θF.hom ≫ ε = dp • 𝟙 (𝟙_ C)) (hdm : Λ ≫ θF.inv ≫ ε = dm • 𝟙 (𝟙_ C))
    (hd : dp * dm ≠ 0) (hD : D ^ 2 = dp * dm)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hZ : IsInvariantExtension θ hF Λ t D dm Z) {G : C}
    (hepi : Epi (TensorCat.toRightCoendLeg i G)) {S : DecoratedSurface C}
    (hS : ConnectedSpace S.surface.carrier) (hP : ∃ a ∈ marksRow S, Projective a.1)
    {b : ℕ} (hb : betti S = b + 2) {ι : Type*} [Finite ι]
    (W : ι → DecoratedCobordism DecoratedSurface.empty S) (hW : ∀ j, (W j).IsAdmissible) :
    ∃ (R : DecoratedSurface C) (W' : ι → DecoratedCobordism DecoratedSurface.empty R)
      (hW' : ∀ j, (W' j).IsAdmissible),
      ConnectedSpace R.surface.carrier ∧ betti R = b ∧
      (marksRow R).Perm ((G, true) :: (G, false) :: marksRow S) ∧
      (∀ (𝒢 : Set C) (j : ι), AvoidsAtCoupons 𝒢 (W j) → AvoidsAtCoupons 𝒢 (W' j)) ∧
      Module.finrank k (Submodule.span k (Set.range fun j =>
          Space.vector (value (L := cobordismLaws C) hZ.congr)
            (Cob.homMk (S := 𝟙_ _) (T := ⟨S⟩) (W j) (hW j)))) ≤
        Module.finrank k (Submodule.span k (Set.range fun j =>
          Space.vector (value (L := cobordismLaws C) hZ.congr)
            (Cob.homMk (S := 𝟙_ _) (T := ⟨R⟩) (W' j) (hW' j)))) := by
  have hpts : HasProjectivePoints S := fun x => by
    obtain ⟨a, ha, haP⟩ := hP
    obtain ⟨p, hp, rfl⟩ := mem_marksRow.1 ha
    exact ⟨p, hp, (PreconnectedSpace.connectedComponent_eq_univ x).symm ▸ mem_univ _, haP⟩
  obtain ⟨B, γ, c, hc, hproj, ⟨K⟩, hcard, hrank, -⟩ :=
    exists_compression hpts (show betti S ≠ 0 by omega)
  obtain ⟨f, z, δ, hlaw⟩ := hZ.exists_trade_law hC h1 hθ hu hm hε hθF hΛ hΛi hdp hdm hd hD ht
    hepi (B.mark.colour, B.mark.positive) hproj
  obtain ⟨lower, upper, V, I, τ, σ, ψ, χ, U, graph, rest, hlc, hl, hup, hgl, hI, hcyl, htr,
    hleft⟩ := exists_lowerTrade K hc G f
  let W' := fun j => Cob.glue (⟨W j, hW j⟩ : {M // DecoratedCobordism.IsAdmissible M}) ⟨lower, hl⟩
  have hconn : ConnectedSpace (K.middle hc G).surface.carrier := by
    have h₁ : Nat.card (ConnectedComponents (cutSurface c).carrier) = 1 := by
      rw [hcard]
      exact Nat.card_eq_one_iff_unique.2
        ⟨inferInstance, ⟨ConnectedComponents.mk (Classical.arbitrary _)⟩⟩
    obtain ⟨hs, ⟨x⟩⟩ := Nat.card_eq_one_iff_unique.1 h₁
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    exact
      { toPreconnectedSpace :=
          preconnectedSpace_iff_connectedComponent.2 fun y => eq_univ_iff_forall.2 fun y' =>
            ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim _ _)
        toNonempty := ⟨x⟩ }
  refine ⟨K.middle hc G, fun j => (W' j).1, fun j => (W' j).2, hconn, ?_,
    marksRow_middle_perm K hc G, fun 𝒢 j h =>
      h.glue hlc (Cob.isGluing_glue ⟨W j, hW j⟩ ⟨lower, hl⟩), ?_⟩
  · have e : betti (K.middle hc G) + 2 = betti S := hrank
    omega
  let τ' := value (L := cobordismLaws C) hZ.congr
  let up : (⟨K.middle hc G⟩ : Cob (cobordismLaws C)) ⟶ ⟨S⟩ :=
    Cob.homMk (S := ⟨K.middle hc G⟩) (T := ⟨S⟩) upper hup
  have := FiniteDimensional.span_of_finite k (finite_range fun j =>
    Space.vector τ' (Cob.homMk (S := 𝟙_ _) (T := ⟨K.middle hc G⟩) (W' j).1 (W' j).2))
  refine le_trans (Submodule.finrank_mono (t := (Submodule.span k (Set.range fun j =>
    Space.vector τ' (Cob.homMk (S := 𝟙_ _) (T := ⟨K.middle hc G⟩) (W' j).1 (W' j).2))).map
      (Space.map (τ := τ') up)) ?_) (Submodule.finrank_map_le _ _)
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  let x := Cob.homMk (L := cobordismLaws C) (S := 𝟙_ _) (T := ⟨S⟩) (W j) (hW j)
  obtain ⟨a, ha⟩ := htr.exists_value_whiskerRight_eq hZ.mul hlaw hZ.congr hleft
    (hgl.isAdmissible hl hup) hI (𝟙_ (Cob (cobordismLaws C))) (x ≫ (ρ_ _).inv)
  refine ⟨a • Space.vector τ' (Cob.homMk (S := 𝟙_ _) (T := ⟨K.middle hc G⟩) (W' j).1 (W' j).2),
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self j)), ?_⟩
  refine Space.ext_evaluate fun y => ?_
  have hy := ha ((ρ_ _).hom ≫ y)
  rw [← Cob.homMk_comp (L := cobordismLaws C) (S := ⟨S⟩) (T := ⟨K.middle hc G⟩) (U := ⟨S⟩) hl hup
      (hgl.isAdmissible hl hup) hgl,
    ← Cob.ofIso_eq_homMk (L := cobordismLaws C) (S := ⟨S⟩) (T := ⟨S⟩) (SurfaceIso.refl S) hI hcyl,
    show Cob.ofIso (S := (⟨S⟩ : Cob (cobordismLaws C))) (T := ⟨S⟩) (SurfaceIso.refl S) = 𝟙 _ from
      Cob.ofIso_refl _] at hy
  simp only [id_whiskerRight, Category.id_comp, Category.assoc,
    rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc] at hy
  rw [map_smul, map_smul]
  simp only [Space.map_vector, Space.evaluate_vector, smul_eq_mul, τ', up]
  rw [← Cob.homMk_comp (L := cobordismLaws C) (S := 𝟙_ _) (T := ⟨S⟩) (U := ⟨K.middle hc G⟩)
    (hW j) hl (W' j).2 (Cob.isGluing_glue ⟨W j, hW j⟩ ⟨lower, hl⟩)]
  simpa [x] using hy.symm

end FieldTheoryResults.DGGPR
