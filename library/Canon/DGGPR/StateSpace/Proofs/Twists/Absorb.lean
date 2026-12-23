/-
Turns in the column of a coupon are absorbed by the coupon.
-/
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.DGGPR.Proofs.Local.Substitution
import Canon.DGGPR.Proofs.Local.VectorLinearity
import Canon.DGGPR.StateSpace.Proofs.Handle.Readings
import Canon.DGGPR.StateSpace.Proofs.Twists.CouponColumn
import Canon.DGGPR.StateSpace.Proofs.Twists.MovedFilling
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnedColumn

/-!
# Turns absorbed by the coupon

A filling which shows, in the column round its coupon, the coupon followed by a turn of the ribbons
over the middle part of a row has the class of the filling whose coupon is followed by the twist
of that part.

## Main definitions

* `FieldTheoryResults.DGGPR.middleTwist`: the twist of the middle part of a bracketing of the ends.

## Main results

* `FieldTheoryResults.DGGPR.classOf_movedFilling_eq_rowClass`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function TensorCat
  Canon.SpinTQFT DGGPR DGGPR.Universal DGGPR.Spanning DGGPR.StateSpace
open DefectTQFT.RT (IsRestingAngle)
open DefectTQFT.HandlebodyModel (HandlebodyDiffeo mdifferentiableAt_ofSpace)

noncomputable section

universe v

namespace FieldTheoryResults.DGGPR

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RigidCategory C]

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

/-- The twist of the middle part `P` of a bracketing `L ⊗ (P ⊗ R)` of a list of ends. -/
def middleTwist (θ : 𝟭 C ≅ 𝟭 C) (L P R : FreeMonoidalCategory (C × Bool)) {l : List (C × Bool)}
    (h : RibbonDiagramB.ends (L.tensor (P.tensor R)) = l) : rowObj l ⟶ rowObj l :=
  (rowObjIso (L.tensor (P.tensor R)) h).hom ≫
    (RibbonDiagramB.obj L ◁ (θ.hom.app (RibbonDiagramB.obj P) ▷ RibbonDiagramB.obj R)) ≫
    (rowObjIso (L.tensor (P.tensor R)) h).inv

variable {θ : 𝟭 C ≅ 𝟭 C} {g : ℕ} {s : Shrink} {row : List (C × Bool)} {X : Fin (g + 1) → C}
  {φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)} {A h : ℝ → ℝ} {ψ : HandlebodyDiffeo g}
  {hψ : (Handlebody.bordism g).orientation.Preserves (Handlebody.bordism g).orientation ψ}
  {hfix : ∀ w, (Handlebody.toSpace g w).1 < 3 / 2 → ψ w = w}

omit [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C]
  [RigidCategory C] in
/-- The turning layer has no coupons. -/
theorem snd_turnedLayer (L P R : FreeMonoidalCategory (C × Bool)) (ang : ℝ → ℝ) :
    (blockLayer L R ((RibbonDiagramB.boundary P).tubeFigure fun t => Block.spin 1 (ang t))).2 =
      ∅ := by
  simp [blockLayer, Figure.map, Boundary.cylinder, Boundary.tubeFigure_snd]

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The column with a turn lies in the column. -/
theorem mem_column_turnedColumn (L P R : FreeMonoidalCategory (C × Bool)) (ang : ℝ → ℝ)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (L.tensor (P.tensor R))) :
    (∀ z ∈ (turnedColumn L P R f ang).1, z.1 ∈ column) ∧
      ∀ w ∈ (turnedColumn L P R f ang).2, ∀ q, w.1 q ∈ column := by
  refine ⟨fun z hz => columnSlab_subset_column hz.2, fun w hw q => ?_⟩
  simp only [turnedColumn, blockColumn, slabFigure, Prod.snd_sup, sup_eq_union, mem_union,
    Figure.map, snd_turnedLayer, image_empty, mem_empty_iff_false, or_false, mem_image] at hw
  obtain ⟨w₀, hw₀, rfl⟩ := hw
  simp only [RibbonDiagramB.figure, Prod.snd_sup, Prod.snd_iSup, iSup_eq_iUnion, sup_eq_union,
    mem_union, mem_iUnion, RibbonDiagramB.legFigure, mem_empty_iff_false, exists_false, false_or,
    or_false, mem_singleton_iff] at hw₀
  subst hw₀
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
  show RibbonGraphB.squeeze false (RibbonDiagramB.square (q : ℝ × ℝ)) ∈ column
  simp only [RibbonGraphB.squeeze, level,
    RibbonDiagramB.square, column, unitSquare, mem_ofPred_eq, mem_prod, mem_Icc,
    Bool.false_eq_true, if_false]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- The graph outside a column does not depend on the colour of the coupon. -/
theorem columnRest_eq (φ' : 𝟙_ C ⟶ rowObj (fillingRow g row X)) :
    columnRest g s row X φ' A h = columnRest g s row X φ A h := by
  have e : (rowCubeFigure g row X φ').1 = (rowCubeFigure g row X φ).1 :=
    Set.ext fun z => mem_rowCubeFigure.trans mem_rowCubeFigure.symm
  simp only [columnRest, Figure.map, e]

/-- **A turn in the column is absorbed by the coupon.** A moved filling which shows the coupon of
a filling followed by a turn of the middle part has the class of the filling with the coupon
followed by the twist of the middle part. -/
theorem classOf_movedFilling_eq_rowClass [IsAlgClosed k] {F : C}
    {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F} {m : F ⊗ F ⟶ F} {ε : F ⟶ 𝟙_ C} {Λ : 𝟙_ C ⟶ F}
    {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {dm D : k}
    {hF : IsDualCoend (𝟭 C) F i}
    {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k}
    (hC : IsFiniteTensorCategory k C) (h1 : Simple (𝟙_ C)) (hθ : IsRibbon θ)
    (hu : IsDistinguishedInvertible (𝟙_ C)) (hm : IsDualCoendMul (𝟭 C) hF m)
    (hε : IsCoendCounit (𝟭 C) F i ε) (hΛi : IsTwoSidedIntegral m ε Λ)
    (ht : ModifiedTrace.IsRightTrace θ (isProjective C) t)
    (hZ : IsInvariantExtension θ hF Λ t D dm Z) {L' : CobordismLaws C}
    (hrow : ∃ i, Projective (row.get i).1) (L P R : FreeMonoidalCategory (C × Bool))
    (hY : RibbonDiagramB.ends (L.tensor (P.tensor R)) = fillingRow g row X) (hc : IsColumn g A h)
    (hA : (rowSpots (L.tensor (P.tensor R))).map (fun b => (A b.1, b.2)) =
      fillingLegs g s row X)
    {ang : ℝ → ℝ} (hang : IsRestingAngle ang) (h0 : ang 0 = 0) (h2π : ang 1 = 2 * Real.pi)
    (hfig : (movedFilling g s row X φ ψ hψ hfix).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g) (columnRest g s row X φ A h) ⊔
        Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g)
          ((turnedColumn L P R (φ ≫ (rowObjIso _ hY).hom) ang).map (couponColumn A h))) :
    (pointedKernel (value (L := L') hZ.congr)).classOf
        (Cob.homMk (S := 𝟙_ (Cob L')) (T := ⟨rowSurface g s row⟩)
          (movedFilling g s row X φ ψ hψ hfix)
          (isAdmissible_movedFilling (isAdmissible_rowFilling (.inl hrow)))) =
      rowClass L' (value hZ.congr) g s hrow X (φ ≫ middleTwist θ L P R hY) := by
  set f := φ ≫ (rowObjIso (L.tensor (P.tensor R)) hY).hom
  set φ' := φ ≫ middleTwist θ L P R hY with hφ'
  obtain ⟨E, hE, Ψ, K, hK, hKo, hfixΨ, hdet, hEfig⟩ :=
    exists_turnedExpression k hθ L P R hang h0 h2π f
  let E' : Fin 2 → RibbonDiagramB C FreeMonoidalCategory.unit (L.tensor (P.tensor R)) :=
    ![E, (RibbonDiagramB.coupon _ _ (φ' ≫ (rowObjIso _ hY).hom)).comp (RibbonDiagramB.id _)]
  have heval : RibbonDiagramB.eval θ (E' 0) = RibbonDiagramB.eval θ (E' 1) := by
    show RibbonDiagramB.eval θ E = RibbonDiagramB.eval θ
      ((RibbonDiagramB.coupon _ _ (φ' ≫ (rowObjIso _ hY).hom)).comp (RibbonDiagramB.id _))
    rw [hE]
    have hcancel : ∀ {a b c : C} (p : a ⟶ b) (e : b ≅ c) (n : c ⟶ c),
        (p ≫ e.hom) ≫ n = ((p ≫ e.hom ≫ n ≫ e.inv) ≫ e.hom) ≫ 𝟙 c := by simp
    exact hcancel _ _ _
  set col := couponColumn A h
  set χ := Handlebody.ofSpace g ∘ col
  set U := col ⁻¹' Handlebody.openSolid g
  have hcs : ContDiff ℝ ∞ col :=
    contDiff_couponColumn hc.contDiff_abscissa hc.contDiff_level
  have hUo : IsOpen U := (Handlebody.isOpen_openSolid g).preimage hcs.continuous
  have hcU : column ⊆ U := hc.mapsTo_openSolid
  have hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U :=
    (Handlebody.contMDiffOn_ofSpace g).comp (contMDiff_iff_contDiff.2 hcs).contMDiffOn
      fun _ hp => hp
  have hinjS : InjOn (Handlebody.ofSpace g) (Handlebody.openSolid g) := fun p hp q hq e => by
    rw [← Handlebody.toSpace_ofSpace g (Handlebody.openSolid_subset_solid g hp), e,
      Handlebody.toSpace_ofSpace g (Handlebody.openSolid_subset_solid g hq)]
  have hinj : InjOn χ U := fun p hp q hq e =>
    injective_couponColumn hc.strictMono_abscissa hc.strictMono_level (hinjS hp hq e)
  have hor : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Handlebody.bordism g).orientation χ p := fun p hp =>
    (Handlebody.preservesAt_ofSpace g hp).comp
      (preservesAt_couponColumn hc.contDiff_abscissa hc.contDiff_level hc.deriv_abscissa_pos
        hc.deriv_level_pos p)
      (mdifferentiableAt_ofSpace hp)
      (hcs.differentiable (by simp) p).mdifferentiableAt
  have himg : ∀ T : Figure C, (∀ z ∈ T.1, z.1 ∈ U) →
      Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g) (T.map col) =
        Figure.image (𝓡∂ (2 + 1)) χ T := fun T hT =>
    figureImage_map (fun z hz => mdifferentiableAt_ofSpace (hT z hz))
      (hcs.differentiable (by simp))
  set rest := Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g) (columnRest g s row X φ A h)
  have hrest : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab := by
    rintro _ ⟨z, ⟨hz, hout⟩, rfl⟩ ⟨p, hp, e⟩
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    exact hout ⟨p, hp, hinjS (hcU (columnSlab_subset_column hp))
      ((mem_rowNhd_of_mem_rowCubeFigure s).1 z₀ hz₀).2 e⟩
  have hrest₂ : rest.2 = ∅ := by simp [rest, Figure.image, columnRest]
  have hKs : K ⊆ columnSlab := fun p hp => by
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := hKo hp
    exact ⟨⟨⟨a.le, a'.le⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
  have hKU : K ⊆ U := hKs.trans (columnSlab_subset_column.trans hcU)
  obtain ⟨H, hH, hHχ, hΨU, hout⟩ :=
    exists_chartDiffeo hUo hχ hinj hor Ψ hdet hK hKU hfixΨ
  obtain ⟨hin₁, hin₂⟩ := mem_column_turnedColumn L P R ang f
  have hfam : IsCubeFamilyIn ![movedFilling g s row X φ ψ hψ hfix, rowFilling g s row X φ'] E'
      (Handlebody.bordism g) χ U rest 0 := by
    refine ⟨hUo, hcU, hχ, hinj, hor, hrest, fun w hw => ?_, fun j => ?_⟩
    · rw [hrest₂] at hw
      exact hw.elim
    fin_cases j
    · refine ⟨H, hH, rfl, ?_⟩
      rw [show E' ((fun i => i) ⟨0, _⟩) = E from rfl, hEfig]
      refine (congrArg (BordismFigure.map (C := C) H)
        (hfig.trans (congrArg (rest ⊔ ·) (himg _ fun z hz => hcU (hin₁ z hz))))).trans ?_
      exact map_sup_figureImage hUo hχ (Ψ.contMDiff.contDiff.differentiable (by simp)) hΨU hK
        hKU H hHχ hout rest (fun z hz hz' => hrest z hz (image_mono hKs hz'))
        (fun w hw => by simp [hrest₂] at hw) _ (fun z hz => hcU (hin₁ z hz))
        fun w hw q => hcU (hin₂ w hw q)
    · obtain ⟨e, he, hef, -⟩ :=
        DecoratedCobordism.isDiffeomorphic_refl (rowFilling g s row X φ')
      refine ⟨e, he, rfl, hef.trans ?_⟩
      simp only [E', Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      refine ((figure_rowFilling_space (g := g) (s := s) (row := row) (X := X) (φ := φ')).trans
        (rowFigure_eq_column hc (L.tensor (P.tensor R)) hY hA)).trans ?_
      rw [columnRest_eq (φ := φ) φ']
      exact congrArg (rest ⊔ ·)
        (himg _ fun z hz => hcU (columnSlab_subset_column hz.2))
  have hadm : ∀ j, (![movedFilling g s row X φ ψ hψ hfix, rowFilling g s row X φ'] j :
      DecoratedCobordism DecoratedSurface.empty (rowSurface g s row)).IsAdmissible :=
    Fin.forall_fin_two.2 ⟨isAdmissible_movedFilling (hψ := hψ) (hfix := hfix)
        (isAdmissible_rowFilling (.inl hrow)),
      isAdmissible_rowFilling (.inl hrow)⟩
  have hP : ∃ e ∈ (RibbonDiagramB.OtherBridge.line
      (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool))).ends ++
      (RibbonDiagramB.OtherBridge.line (L.tensor (P.tensor R))).ends, Projective e.1 := by
    obtain ⟨j, hj⟩ := hrow
    refine ⟨row.get j, List.mem_append_right _ ?_, hj⟩
    rw [RibbonDiagramB.OtherBridge.ends_line, hY]
    exact List.mem_append_left _ (List.get_mem _ _)
  have hvec := IsCubeFamily.vector_eq (L := L') (T := ⟨rowSurface g s row⟩) hZ.congr
    ⟨_, χ, U, rest, 0, hfam⟩ hadm fun V hV hVa => by
      have := hZ.sum_mul_eq_zero_of_isCubeFamily hC h1 hθ hu hm hε hΛi ht hP ![1, -1]
        (by rw [Fin.sum_univ_two, heval, ← add_smul]; norm_num) hV hVa
      simpa [Fin.sum_univ_two, add_neg_eq_zero] using this
  refine (bijective_toUniversal (τ := value (L := L') hZ.congr)
    (P := fun T : Cob L' => HasProjectivePoints T.surface)
    (hasProjectivePoints_rowSurface hrow)).1 ?_
  rw [rowClass, toUniversal_classOf, toUniversal_classOf]
  exact hvec

end FieldTheoryResults.DGGPR

end
