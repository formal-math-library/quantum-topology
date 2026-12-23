/-
The capped filling and the filling with the capped coupon in one column.
-/
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.DGGPR.Proofs.Local.ColumnMaps
import Canon.DGGPR.StateSpace.Proofs.Model.CapCoupon
import Canon.DGGPR.StateSpace.Proofs.Model.CappedFilling

/-!
# Caps as cube families

A filling with two marks at the feet of a site capped and the filling whose coupon is followed by
the cap show, in one column, an expression with the value of the capped coupon and that coupon
under straight ribbons.  Outside the column they are one figure.

## Main results

* `FieldTheoryResults.DGGPR.exists_cappedFamily`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function DGGPR
  DGGPR.Spanning
open DGGPR.Finger
open CGP (tubeWidth)
open DGGPR.StateSpace
open DefectTQFT.HandlebodyModel (footAbscissa footAbscissa_lt footAbscissa_two_mul)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {g : ℕ} {s : Shrink} {C : Type u}

/-- The feet of the loops stay to the right of the segment for marks. -/
theorem le_of_mem_footLegs {X : Fin (g + 1) → C} {a : ℝ × C × Bool} (ha : a ∈ footLegs X) :
    31 / 20 ≤ a.1 := by
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 ha
  have h0 : footAbscissa 0 = 31 / 20 := by
    rw [show (0 : ℕ) = 2 * 0 from rfl, footAbscissa_two_mul]
    norm_num
  rcases n.eq_zero_or_pos with rfl | hn
  · exact h0.ge
  · exact h0.ge.trans (footAbscissa_lt hn).le

/-- The abscissae of the ends on the coupon of a filling increase. -/
theorem pairwise_fillingLegs (row : List (C × Bool)) (X : Fin (g + 1) → C) :
    (fillingLegs g s row X).Pairwise fun a b => a.1 < b.1 := by
  refine List.pairwise_append.2 ⟨List.pairwise_ofFn.2 fun i i' hi => ?_,
    List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => footAbscissa_lt h),
    fun p hp q hq => ?_⟩
  · exact add_lt_add_left (mul_lt_mul_of_pos_left
      (Handlebody.strictMono_rowPlace row.length hi) s.scale_pos) _
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    linarith [(abs_le.1 (abs_rowSpot_le (s := s) row.length i)).2, le_of_mem_footLegs hq]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {row : List (C × Bool)} {X : Fin (g + 1) → C} {b : Bool} {A h₀ h₁ : ℝ → ℝ} {κ : ℝ}

/-- The coupon of a column in the handlebody is that of a filling. -/
theorem IsCapColumn.snd_image_coupon (hc : IsCapColumn g b A h₀ h₁) (s : Shrink)
    (Y : FreeMonoidalCategory (C × Bool)) (hY : RibbonDiagramB.ends Y = fillingRow g row X)
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)) :
    (Figure.image (𝓡∂ (2 + 1)) (rowChart g Shrink.id)
      (((RibbonDiagramB.coupon FreeMonoidalCategory.unit Y
        (φ ≫ (rowObjIso Y hY).hom)).figure.map (squeeze false)).map
        (capChart g b A h₀ h₁ κ))).2 =
    (Figure.image (𝓡∂ (2 + 1)) (rowChart g Shrink.id)
      ((rowCubeFigure g row X φ).map (cubeShrink g s))).2 := by
  have hs := (hc.isSameCoupon_capChart (κ := κ) s).comp_left (rowChart g Shrink.id)
  have hArr : Arrow.mk ((Handlebody.handleColouring g φ).coupon (0 : Fin 1)) =
      Arrow.mk ((RibbonDiagramB.rowIso FreeMonoidalCategory.unit).hom ≫
        (φ ≫ (rowObjIso Y hY).hom) ≫ (RibbonDiagramB.rowIso Y).inv) :=
    (Handlebody.arrow_handleColouring g φ _).trans (arrow_rowObjIso Y hY φ).symm
  ext w
  simp only [Prod.snd_sup, sup_eq_union, Set.mem_union, Figure.image, Figure.map,
    RibbonDiagramB.figure, Prod.snd_iSup, iSup_eq_iUnion, mem_iUnion, mem_image, mem_ofPred_eq,
    mem_empty_iff_false, exists_false, false_or, or_false, RibbonDiagramB.legFigure,
    mem_singleton_iff, rowCubeFigure, exists_exists_and_eq_and, exists_eq_left, Diagram.figure,
    Diagram.couponFigure, mem_range, exists_exists_eq_and]
  constructor
  · rintro ⟨_, rfl, hc1, hc2⟩
    exact ⟨(0 : Fin 1), hc1.trans hArr.symm, hs.symm.trans hc2⟩
  · rintro ⟨⟨c, hclt⟩, hc1, hc2⟩
    obtain rfl : c = 0 := Nat.lt_one_iff.1 hclt
    exact ⟨_, rfl, hc1.trans hArr, hs.trans hc2⟩

/-- The coupons of the column with a cap and of straight ribbons are the coupon. -/
theorem snd_cappedColumn (y z : ℝ → ℝ) (L R : FreeMonoidalCategory (C × Bool)) (D : C)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (L.tensor ((capRow D).tensor R))) :
    (cappedColumn y z L R D f).2 =
      ((RibbonDiagramB.coupon _ _ f).figure.map (squeeze false)).2 := by
  show ((RibbonDiagramB.coupon _ _ f).figure.map (squeeze false)).2 ∪
    ((blockLayer L R (capFigure y z D)).map (squeeze true)).2 = _
  have e : (blockLayer L R (capFigure y z D)).2 = ∅ := by
    simp [blockLayer, capFigure, Figure.map, Boundary.cylinder]
  simp only [Figure.map, e, image_empty, union_empty]

/-- The coupons of straight ribbons over a coupon are the coupon. -/
theorem snd_straightColumn (Y : FreeMonoidalCategory (C × Bool))
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj Y) :
    (columnFigure ((RibbonDiagramB.coupon _ Y f).comp (RibbonDiagramB.id Y))).2 =
      ((RibbonDiagramB.coupon _ Y f).figure.map (squeeze false)).2 := by
  show (((RibbonDiagramB.coupon _ Y f).figure.map (squeeze false)) ⊔
    (RibbonDiagramB.boundary Y).cylinder.map (squeeze true)).2 = _
  simp [Figure.map, Boundary.cylinder]

/-- A coupon in the lower half lies in the column. -/
theorem squeeze_coupon_mem_column {Y : FreeMonoidalCategory (C × Bool)}
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj Y) :
    ∀ w ∈ ((RibbonDiagramB.coupon _ Y f).figure.map (squeeze false)).2, ∀ q, w.1 q ∈ column := by
  intro w hw q
  simp only [Figure.map, mem_image, RibbonDiagramB.figure, Prod.snd_sup, Prod.snd_iSup,
    iSup_eq_iUnion, sup_eq_union, mem_union, mem_iUnion, RibbonDiagramB.legFigure,
    mem_empty_iff_false, exists_false, false_or, or_false, mem_singleton_iff, exists_eq_left]
    at hw
  subst hw
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
  show squeeze false (RibbonDiagramB.square (q : ℝ × ℝ)) ∈ column
  simp only [squeeze, level, RibbonDiagramB.square, column, unitSquare, mem_ofPred_eq, mem_prod,
    mem_Icc, Bool.false_eq_true, if_false]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The capped filling and the filling with the capped coupon are a cube family** of two
expressions with equal values. -/
theorem exists_cappedFamily (hθ : TensorCat.IsRibbon θ) {s' : Shrink} {row' : List (C × Bool)}
    {D : C} {m m₁ : Set (MarkedPoint C (Handlebody.surface g))} {hm : m.Finite} {hm₁ : m₁.Finite}
    {hi : InjOn MarkedPoint.pt m} {hi₁ : InjOn MarkedPoint.pt m₁}
    (σ : Site (⟨Handlebody.extendedSurface g, m, hm, hi⟩ : DecoratedSurface C))
    (hplane : ∀ a, σ.plane a = (siteDisc g 1 b).map g (squash (tubeWidth 1) a))
    (hcol : σ.spot.colour = D) {lL lR : List (ℝ × C × Bool)}
    (hlegs : rowLegs s row = lL ++ capLegs b D ++ lR) (hlegs' : rowLegs s' row' = lL ++ lR)
    (hfarL : ∀ a ∈ lL, a.1 ≤ capCentre b - 3 / 10)
    (hfarR : ∀ a ∈ lR, capCentre b + 3 / 10 ≤ a.1)
    {L R : FreeMonoidalCategory (C × Bool)} (hL : lL.map Prod.snd = RibbonDiagramB.ends L)
    (hR : (lR ++ footLegs X).map Prod.snd = RibbonDiagramB.ends R)
    (h : RibbonDiagramB.ends (L.tensor ((capRow D).tensor R)) = fillingRow g row X)
    (h' : RibbonDiagramB.ends (L.tensor (FreeMonoidalCategory.unit.tensor R)) =
      fillingRow g row' X)
    (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X))
    (G₀ G₁ : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface C))
      (S' := (⟨Handlebody.extendedSurface g, m₁, hm₁, hi₁⟩ : DecoratedSurface C))
      (Handlebody.bordism g))
    (hG₀ : G₀.figure = capped (R := DecoratedSurface.empty)
      (S := (⟨Handlebody.extendedSurface g, m, hm, hi⟩ : DecoratedSurface C))
      (Handlebody.bordism g) σ (rowFilling g s row X φ).graph.figure)
    (hG₁ : G₁.figure =
      (rowFilling g s' row' X (φ ≫ middleCap θ L R D h h')).graph.figure) :
    ∃ E : Fin 2 → RibbonDiagramB C FreeMonoidalCategory.unit
        (L.tensor (FreeMonoidalCategory.unit.tensor R)),
      RibbonDiagramB.eval θ (E 0) = RibbonDiagramB.eval θ (E 1) ∧
      IsCubeFamily
        ![(⟨Handlebody.bordism g, G₀, 0⟩ : DecoratedCobordism
            (DecoratedSurface.empty : DecoratedSurface C)
            ⟨Handlebody.extendedSurface g, m₁, hm₁, hi₁⟩), ⟨Handlebody.bordism g, G₁, 0⟩] E := by
  set φ' := φ ≫ middleCap θ L R D h h' with hφ'
  set lR' := lR ++ footLegs X with hlR'
  have hall : fillingLegs g s' row' X = lL ++ lR' := by
    rw [fillingLegs_eq, hlegs', hlR', List.append_assoc]
  have hpw := hall ▸ pairwise_fillingLegs (s := s') row' X
  have hbd : ∀ a ∈ lL ++ lR', a.1 ∈ Ioo (-(6 / 5) : ℝ) (3 * g + 447 / 100) := fun a ha =>
    fillingLegs_mem (hall.symm ▸ ha)
  have hfarR' : ∀ a ∈ lR', capCentre b + 3 / 10 ≤ a.1 := fun a ha => by
    rcases List.mem_append.1 ha with h | h
    · exact hfarR a h
    · linarith [le_of_mem_footLegs h, (abs_le.1 (abs_capCentre b).le).2]
  have hfar : ∀ a ∈ lL ++ lR', 3 / 10 ≤ |a.1 - capCentre b| := fun a ha => by
    rcases List.mem_append.1 ha with h | h
    · exact le_abs.2 (Or.inr (by linarith [hfarL a h]))
    · exact le_abs.2 (Or.inl (by linarith [hfarR' a h]))
  have hfar₀ : ∀ a ∈ lL ++ lR, 3 / 10 ≤ |a.1 - capCentre b| := fun a ha =>
    hfar a (by simp only [hlR', List.mem_append] at ha ⊢; tauto)
  obtain ⟨A, h₀, h₁, hc, hP, h0⟩ := exists_isCapColumn (g := g) (b := b) L R D lL lR' hL hR
    (List.pairwise_append.1 hpw).1 (List.pairwise_append.1 hpw).2.1
    (fun a ha => ⟨(hbd a (List.mem_append_left _ ha)).1, hfarL a ha⟩)
    fun a ha => ⟨hfarR' a ha, (hbd a (List.mem_append_right _ ha)).2⟩
  obtain ⟨κ, hκ, hκU⟩ := hc.exists_capScale
  set f := φ ≫ (rowObjIso (L.tensor ((capRow D).tensor R)) h).hom with hf
  obtain ⟨f', hf', E₀, hE₀, Ψ, K, hK, hKo, hfix, hdet, hEfig, -⟩ :=
    exists_cappedExpression (isCapProfile_arch g) hθ L R D f
  have hf'' : φ' ≫ (rowObjIso (L.tensor (FreeMonoidalCategory.unit.tensor R)) h').hom = f' := by
    have key : ∀ {a b b' c c' : C} (u : a ⟶ b) (e : b ≅ b') (n : b' ⟶ c') (e' : c ≅ c'),
        (u ≫ e.hom ≫ n ≫ e'.inv) ≫ e'.hom = (u ≫ e.hom) ≫ n := fun u e n e' => by simp
    rw [hf', hf, hφ', middleCap]
    exact key φ _ _ _
  set E₁ := (RibbonDiagramB.coupon FreeMonoidalCategory.unit _
    (φ' ≫ (rowObjIso (L.tensor (FreeMonoidalCategory.unit.tensor R)) h').hom)).comp
      (RibbonDiagramB.id _) with hE₁
  refine ⟨![E₀, E₁], ?_, ?_⟩
  · show RibbonDiagramB.eval θ E₀ = RibbonDiagramB.eval θ E₁
    rw [hE₁]
    exact hE₀.trans (congrArg (fun p => RibbonDiagramB.eval θ
      ((RibbonDiagramB.coupon FreeMonoidalCategory.unit _ p).comp (RibbonDiagramB.id _))) hf''.symm)
  set rc := rowChart g Shrink.id
  set P := capChart g b A h₀ h₁ κ
  set χ := rc ∘ P
  set U := P ⁻¹' rowNhd g Shrink.id
  have hcs : ContDiff ℝ ∞ P := hc.contDiff_capChart
  have hUo : IsOpen U := (isOpen_rowNhd g Shrink.id).preimage hcs.continuous
  have hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ U :=
    (contMDiffOn_rowChart g Shrink.id).comp (contMDiff_iff_contDiff.2 hcs).contMDiffOn
      fun _ hp => hp
  have hmd : ∀ p ∈ rowNhd g Shrink.id, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) rc p :=
    fun p hp => ((contMDiffOn_rowChart g Shrink.id).contMDiffAt
      ((isOpen_rowNhd g Shrink.id).mem_nhds hp)).mdifferentiableAt (by simp)
  have hinj : InjOn χ U := fun p hp q hq e =>
    hc.injective_capChart hκ.ne' (injOn_rowChart g Shrink.id hp hq e)
  have hor : ∀ p ∈ U, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Handlebody.bordism g).orientation χ p := fun p hp =>
    (preservesAt_rowChart g Shrink.id hp).comp (hc.preservesAt_capChart hκ p)
      (hmd _ hp) (hcs.differentiable (by simp) p).mdifferentiableAt
  have himg : ∀ T : Figure C, (∀ z ∈ T.1, z.1 ∈ U) →
      Figure.image (𝓡∂ (2 + 1)) rc (T.map P) = Figure.image (𝓡∂ (2 + 1)) χ T := fun T hT =>
    figureImage_map (fun z hz => hmd _ (hT z hz)) (hcs.differentiable (by simp))
  set F' := (rowCubeFigure g row' X φ').map (cubeShrink g s') with hF'
  have hF'U : ∀ z ∈ F'.1, z.1 ∈ rowNhd g Shrink.id := by
    rintro _ ⟨z₀, hz₀, rfl⟩
    exact cubeShrink_mem_rowNhd ((mem_rowNhd_of_mem_rowCubeFigure s').1 z₀ hz₀)
  set restCube := {z ∈ F'.1 | 877 / 3000 ≤ z.1.2.2} with hrc
  set rest : BordismFigure C (Handlebody.bordism g).carrier :=
    (pushPoint rc '' restCube, ∅) with hrestdef
  obtain ⟨-, -, -, htop⟩ := hc.low_values
  have hrest : ∀ z ∈ rest.1, z.1 ∉ χ '' columnSlab := by
    rintro _ ⟨z, ⟨hz, hz2⟩, rfl⟩ ⟨p, hp, e⟩
    have ez : P p = z.1 := injOn_rowChart g Shrink.id (hκU p (columnSlab_subset_column hp))
      (hF'U z hz) e
    have hfarz : ∀ q, z.1.1 = Handlebody.xinv g q → 3 / 10 ≤ |q - capCentre b| →
        z.1.2.2 < 877 / 3000 := fun q hq hq' => by
      have ea : A (shearPlace p) = q :=
        (Handlebody.strictMono_xinv g).injective ((congrArg Prod.fst ez).trans hq)
      rw [← ez]
      show capTime b h₀ h₁ (A (shearPlace p)) p.2.2 < _
      rw [ea, ← htop, ← capTime_far (h₀ := h₀) (h₁ := h₁) hq' 2]
      exact hc.strictMono_capTime q hp.2.2
    rw [hF'] at hz
    rcases fst_shrunkFigure.subset hz with ⟨a, ha, t, -, x, -, y, -, w, rfl⟩ | hl
    · exact (hfarz a.1 rfl (hfar₀ a (hlegs' ▸ ha))).not_ge hz2
    · obtain ⟨q, hq, e1, -, -⟩ := exists_of_mem_loopRibbons hl
      exact (hfarz q e1 (le_abs.2 (Or.inl
        (by linarith [(abs_le.1 (abs_capCentre b).le).2])))).not_ge hz2
  -- below the top of the column the figures are what the column shows
  have hstraight : ((columnFigure E₁).map P).1 =
      cubeLines g (lL ++ lR')
      fun _ => Ico (1 / 6 : ℝ) (877 / 3000) := by
    rw [hE₁, hc.fst_image_straightColumn hκ, h0]
    exact cubeLines_congr fun a ha => by rw [capTime_far (hfar a ha), htop]
  have hsplit : F'.1 = restCube ∪ cubeLines g (lL ++ lR')
      fun _ => Ico (1 / 6 : ℝ) (877 / 3000) := by
    rw [← hall, ← sep_shrunkFigure_low (φ := φ'), hrc]
    ext z
    exact ⟨fun hz => (le_or_gt _ _).imp (⟨hz, ·⟩) (⟨hz, ·⟩), fun hz => hz.elim And.left And.left⟩
  have hcapped : ((cappedColumn capSide (capLevel g) L R D f).map P).1 =
      cubeLines g (lL ++ lR') (fun _ => Ico (1 / 6 : ℝ) (877 / 3000)) ∪
        cubeLines g (capLegs b D) (fun _ => Ico (1 / 6) (rowTime g 2)) ∪
        cubeBand (archWindow g b) D {t | arch t 2 ≤ 2} := by
    rw [hc.fst_image_cappedColumn hκ L R D lL lR' hP h0 hfar f]
    exact congrArg (fun S => S ∪ _ ∪ _)
      (cubeLines_congr fun a ha => by rw [capTime_far (hfar a ha), htop])
  have hcolU : column ⊆ U := hκU
  have hin₀ : ∀ z ∈ (cappedColumn capSide (capLevel g) L R D f).1, z.1 ∈ U := fun z hz =>
    hcolU (columnSlab_subset_column ((mem_cappedColumn _ _ L R D f z).1 hz).2)
  have hin₁ : ∀ z ∈ (columnFigure E₁).1, z.1 ∈ U := fun z hz =>
    hcolU (columnSlab_subset_column hz.2)
  have hsnd : ∀ T T' : Figure C, T.2 = T'.2 → (Figure.image (𝓡∂ (2 + 1)) rc (T.map P)).2 =
      (Figure.image (𝓡∂ (2 + 1)) rc (T'.map P)).2 := fun T T' e => by
    simp only [Figure.image, Figure.map, e]
  have hfig₀ : G₀.figure =
      rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (cappedColumn capSide (capLevel g) L R D f) := by
    rw [hG₀, capped_rowFilling σ hplane hcol hlegs hfar₀, ← himg _ hin₀]
    refine Prod.ext ?_ ?_
    · show pushPoint rc '' _ = pushPoint rc '' restCube ∪ pushPoint rc '' _
      rw [← image_union, hcapped]
      refine congrArg _ ?_
      rw [show cubeLines g (lL ++ lR) (fun _ => Ico (1 / 6 : ℝ) 1) ∪ loopRibbons g X = F'.1 by
        rw [hF', fst_shrunkFigure, hlegs'], hsplit]
      simp only [union_assoc]
    · refine Eq.trans ?_ (empty_union _).symm
      show _ = (Figure.image (𝓡∂ (2 + 1)) rc ((cappedColumn _ _ L R D f).map P)).2
      exact (hc.snd_image_coupon (κ := κ) s _ h φ).symm.trans
        (hsnd _ _ (snd_cappedColumn _ _ L R D f).symm)
  have hfig₁ : G₁.figure = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure E₁) := by
    rw [hG₁, figure_rowFilling_cube, ← himg _ hin₁]
    refine Prod.ext ?_ ?_
    · show pushPoint rc '' F'.1 = pushPoint rc '' restCube ∪ pushPoint rc '' _
      rw [← image_union, hstraight, ← hsplit]
    · refine Eq.trans ?_ (empty_union _).symm
      exact (hc.snd_image_coupon (κ := κ) s' _ h' φ').symm.trans
        (hsnd _ _ (snd_straightColumn _ _).symm)
  have hKs : K ⊆ columnSlab := fun p hp => by
    obtain ⟨⟨a, a'⟩, ⟨b, b'⟩, c, c'⟩ := hKo hp
    exact ⟨⟨⟨a.le, a'.le⟩, by linarith, by linarith⟩, by linarith, by linarith⟩
  have hKU : K ⊆ U := hKs.trans (columnSlab_subset_column.trans hcolU)
  obtain ⟨H, hH, hHχ, hΨU, hout⟩ := exists_chartDiffeo hUo hχ hinj hor Ψ hdet hK hKU hfix
  refine ⟨Handlebody.bordism g, χ, U, rest, 0,
    ⟨hUo, hcolU, hχ, hinj, hor, hrest, fun _ hw => hw.elim, fun j => ?_⟩⟩
  fin_cases j
  · refine ⟨H, hH, rfl, ?_⟩
    show G₀.figure.map H = rest ⊔ Figure.image (𝓡∂ (2 + 1)) χ (columnFigure E₀)
    rw [hfig₀, hEfig]
    exact map_sup_figureImage hUo hχ (Ψ.contMDiff.contDiff.differentiable (by simp)) hΨU hK
      hKU H hHχ hout rest (fun z hz hz' => hrest z hz (image_mono hKs hz')) (fun w hw => hw.elim)
      _ hin₀ fun w hw q =>
        hcolU (squeeze_coupon_mem_column f w ((snd_cappedColumn _ _ L R D f).subset hw) q)
  · obtain ⟨e, he, hef, -⟩ := DecoratedCobordism.isDiffeomorphic_refl
      (⟨Handlebody.bordism g, G₁, 0⟩ :
        DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
        ⟨Handlebody.extendedSurface g, m₁, hm₁, hi₁⟩)
    exact ⟨e, he, rfl, hef.trans hfig₁⟩

end FieldTheoryResults.DGGPR

end
