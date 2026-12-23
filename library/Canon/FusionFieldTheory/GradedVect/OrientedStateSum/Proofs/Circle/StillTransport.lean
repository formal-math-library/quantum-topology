/-
Pins, rows and loops transported along homotopies of boundaries with still rows.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.ElbowSnakes
import Canon.FusionFieldTheory.Proofs.Boundary.PathTriangle

/-!
# Transport along still rows

Strict boundaries on the cylinder of a diagram of curves whose rows are those of one theory of
curves let pins and rows stand still: each pinned cut has one invertible cell from its boundary at
the first end to that at the second. These cells carry the values on rows, commute with the cells
of paths of cuts and are carried by maps of labels.

## Main results

* `FusionFieldTheory.Extension.IsBoundaryIso.comp`: cells of paths compose along triangles.
* `FusionFieldTheory.Extension.exists_stillTransport`: **pins stand still.**
* `FusionFieldTheory.Extension.IsRowValue.stillTransport`: **values on still rows.**
* `FusionFieldTheory.Extension.IsBoundaryIso.stillTransport_natural`: **squares of paths.**
* `FusionFieldTheory.Extension.IsBoundaryIso.map_label_cylinderPath`: maps of labels.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open SSet.modelCategoryQuillen
open MonoidalCategory (tensorRight)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels join joinIndex lineIndex)
open SimplexCategory (σ δ const)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {F G : Local.Diagram 1} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M} {m m' : ℕ}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a b : LabelBicat hM m}
  {u : levelPoint (pinned (labelCells M m)) 0}

/-- Cells of paths of restricted boundaries are those at the image paths. -/
theorem isBoundaryIso_whiskerLeft_iff (t : F ⟶ G)
    {W : joinIndex ⋙ G ⟶ onLevels shiftLevels ⋙ M}
    {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋1⦌} {x : ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋1⦌}
    {Fa Fa' : e ⟶ a} {w : Fa ≅ Fa'} :
    IsBoundaryIso (Functor.whiskerLeft joinIndex t ≫ W) u κ x w ↔
      IsBoundaryIso W u (imageCurve t κ) x w := by
  refine exists_congr fun E ↦ and_congr_left' ((isPinnedBox_whiskerLeft_iff t W).trans ?_)
  rw [← cutsAt_imageCurve]
  rfl

/-- The head standing still along a triangle. -/
theorem imageAt_stillTriangle (hu : imageAt (pinnedι _) u = headValue h₀ 0) :
    imageAt (pinnedι _) (((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).σ 0 (stillPin u)) =
      headValue h₀ 2 := by
  refine (SSet.σ_naturality_apply _ 0 _).trans ((congrArg _ (imageAt_stillPin hu)).trans ?_)
  refine (SSet.σ_naturality_apply _ 0 _).symm.trans ?_
  exact congrArg (h₀.app (op ⦋2⦌))
    (SSet.yonedaEquiv.symm.injective (CartesianMonoidalCategory.toUnit_unique _ _))

/-- **Cells of paths compose along triangles** of cuts with pins. -/
theorem IsBoundaryIso.comp {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
    (hW : IsStrictBoundary φ W m h₀) (hu : imageAt (pinnedι _) u = headValue h₀ 0)
    (z : (F.obj (lineIndex m ⦋0⦌)) _⦋2⦌) (y : ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋2⦌)
    (hy : imageAt (pinnedι _) y = (curveCells φ m 0 0).app (op ⦋2⦌) z)
    {F₀ F₁ F₂ : e ⟶ a} {w₂ : F₀ ≅ F₁} {w₀ : F₁ ≅ F₂} {w₁ : F₀ ≅ F₂}
    (h₂ : IsBoundaryIso W u ((F.obj (lineIndex m ⦋0⦌)).δ 2 z)
      (((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ 2 y) w₂)
    (h₀' : IsBoundaryIso W u ((F.obj (lineIndex m ⦋0⦌)).δ 0 z)
      (((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ 0 y) w₀)
    (h₁ : IsBoundaryIso W u ((F.obj (lineIndex m ⦋0⦌)).δ 1 z)
      (((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ 1 y) w₁) :
    w₂ ≪≫ w₀ = w₁ := by
  obtain ⟨E, hE⟩ := exists_isPinnedBox (a := 0) (b := 0) hW (cutsAt (σ (0 : Fin 1)) z)
    ![((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).σ 0 (stillPin u), y] (imageAt_stillTriangle hu)
    (Fin.forall_fin_one.2 (hy.trans
      (congrArg ((curveCells φ m 0 0).app (op ⦋2⦌)) ((cutsAt_cutsAt _ _ z).trans
        ((congrArg (cutsAt · z) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans (cutsAt_id z))).symm)))
  have hδ : ∀ d, ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ d
      (((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).σ 0 (stillPin u)) = stillPin u := by
    intro d
    fin_cases d
    · exact SSet.δ_comp_σ_self_apply (i := 0) _
    · exact SSet.δ_comp_σ_succ_apply (i := 0) _
    · exact (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) _).trans
        (congrArg _ (δ_stillPin u 1))
  have hface : ∀ (d : Fin 3) {P Q : e ⟶ a} {w : P ≅ Q},
      IsBoundaryIso W u ((F.obj (lineIndex m ⦋0⦌)).δ d z)
        (((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ d y) w →
      HoPoint.arrow (p := P.point) (q := Q.point) w.hom =
        (pathArrow (SSet.stdSimplex.δ d ≫ SSet.yonedaEquiv.symm E)).map
          (constMap (pinned (labelCells M m) _⦋1⦌)) := by
    intro d P Q w hw
    obtain ⟨E', hE', he'⟩ := hw
    have h : IsPinnedBox W (((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ d E)
        (cutsAt (σ (0 : Fin 1)) ((F.obj (lineIndex m ⦋0⦌)).δ d z))
        ![stillPin u, ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ d y] := by
      convert hE.δ d using 1
      · exact SSet.δ_naturality_apply _ d z
      · funext i
        fin_cases i
        exacts [(hδ d).symm, rfl]
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, h.unique hE']
    exact he'
  exact Iso.ext (HoPoint.comp_eq_of_pathTriangle (SSet.yonedaEquiv.symm E) _ _ _ (hface 2 h₂)
    (hface 0 h₀') (hface 1 h₁))

section Cylinder

variable {H : joinIndex ⋙ (F ⋙ tensorRight (Δ[1] : SSet.{0})) ⟶ onLevels shiftLevels ⋙ M}
  {A B : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  (hH : IsStrictBoundary
    (Functor.whiskerLeft forgetLast (Canon.mapSpace.proj F Δ[1]) ≫ φ) H m h₀)
  (hu : imageAt (pinnedι _) u = headValue h₀ 0)
  (hA : ∀ d, SSet.ι₀ ≫ H.app d = A.app d) (hB : ∀ d, SSet.ι₁ ≫ H.app d = B.app d)

omit hH hu in
include hA hB in
/-- The ends of boundaries on the cylinder are their restrictions. -/
theorem eq_whiskerLeft_cylinderEnd :
    A = Functor.whiskerLeft joinIndex (cylinderEnd F 0) ≫ H ∧
      B = Functor.whiskerLeft joinIndex (cylinderEnd F 1) ≫ H :=
  ⟨NatTrans.ext (funext fun d ↦ (hA d).symm), NatTrans.ext (funext fun d ↦ (hB d).symm)⟩

include hH hu hA hB in
/-- **Pins stand still.** A pinned cut with its boundary at the first end has one at the second,
with the same pin, and the cell of the path along the cylinder joins the two. -/
theorem exists_stillTransport (hue : markOf (pinnedMark _) u = e.mark)
    {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌} {x : levelPoint (pinned (labelCells M m)) 0}
    (hx : imageAt (pinnedι _) x = (curveCells φ m 0 0).app (op ⦋0⦌) κ) {Fa : e ⟶ a}
    (hFa : IsBoundary A u κ x Fa.edge) :
    ∃ (Fb : e ⟶ a) (w : Fa ≅ Fb), IsBoundary B u κ x Fb.edge ∧
      IsBoundaryIso H u (cylinderPath κ) (stillPin x) w := by
  obtain ⟨rfl, rfl⟩ := eq_whiskerLeft_cylinderEnd hA hB
  have hxa : markOf (pinnedMark _) x = a.mark := by
    have he : endOf Fa.edge = x := (congrArg (levelMap · Fa.edge) (by decide)).trans
      ((hFa.column 1).trans (degenerateColumn_zero _))
    exact he ▸ Fa.end_eq
  rw [isBoundary_whiskerLeft_iff] at hFa
  obtain ⟨Fb, hFb⟩ := exists_isBoundary (a := a) (κ := imageCurve (cylinderEnd F 1) κ) hH hu hue
    hx hxa
  obtain ⟨w, hw⟩ := exists_isBoundaryIso (κ := cylinderPath κ) (x := stillPin x) hH hu
    ((SSet.σ_naturality_apply _ 0 x).trans ((congrArg _ hx).trans
      (SSet.σ_naturality_apply (curveCells φ m 0 0) 0 κ).symm))
    (by rw [(δ_cylinderPath κ).1, δ_stillPin]; exact hFa)
    (by rw [(δ_cylinderPath κ).2, δ_stillPin]; exact hFb)
  exact ⟨Fb, w, (isBoundary_whiskerLeft_iff _ H).2 hFb, hw⟩

include hH hu hA hB in
/-- **Values on still rows.** The cells of the still cuts carry the value on a row at the first end
to that on the same row at the second. -/
theorem IsRowValue.stillTransport {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌} {R : a ⟶ b}
    (hR : mapPoint (pinnedι _) R.edge = (curveCells φ m 1 0).app (op ⦋0⦌) κ)
    {Fa Fa' : e ⟶ a} {Fb Fb' : e ⟶ b} {wa : Fa ≅ Fa'} {wb : Fb ≅ Fb'}
    (hwa : IsBoundaryIso H u (cylinderPath (cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ))
      (stillPin (startOf R.edge)) wa)
    (hwb : IsBoundaryIso H u (cylinderPath (cutsAt (const ⦋0⦌ ⦋1⦌ 1) κ))
      (stillPin (endOf R.edge)) wb)
    (hFa' : IsBoundary B u (cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ) (startOf R.edge) Fa'.edge)
    (hFb' : IsBoundary B u (cutsAt (const ⦋0⦌ ⦋1⦌ 1) κ) (endOf R.edge) Fb'.edge)
    {V : Fa ≫ R ⟶ Fb} (hV : IsRowValue A u κ V) :
    IsRowValue B u κ (wa.inv ▷ R ≫ V ≫ wb.hom) := by
  obtain ⟨rfl, rfl⟩ := eq_whiskerLeft_cylinderEnd hA hB
  rw [isBoundary_whiskerLeft_iff, ← cutsAt_imageCurve] at hFa' hFb'
  rw [isRowValue_whiskerLeft_iff] at hV ⊢
  obtain ⟨V', hV'⟩ := exists_isRowValue (R := R) (κ := imageCurve (cylinderEnd F 1) κ) hH hu hR
    hFa' hFb'
  let Γ := ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).σ 0 R.edge
  obtain ⟨wa', η, wb', ha, hb, hη, h⟩ := hV.path hH hu (δ_cylinderPath κ).1 (δ_cylinderPath κ).2 Γ
    ((SSet.σ_naturality_apply _ 0 R.edge).trans ((congrArg _ hR).trans
      (SSet.σ_naturality_apply (curveCells φ m 1 0) 0 κ).symm))
    (SSet.δ_comp_σ_succ_apply (i := 0) R.edge) (SSet.δ_comp_σ_self_apply (i := 0) R.edge) hV'
  have hcol : ∀ v : Fin 2, columnAt v Γ = stillPin (levelMap (const ⦋0⦌ ⦋1⦌ v) R.edge) :=
    fun v ↦ SSet.σ_naturality_apply _ 0 R.edge
  obtain rfl : wa' = wa := by
    refine ha.unique ?_
    rw [show cutsAt (const ⦋0⦌ ⦋1⦌ 0) (cylinderPath κ) = _ from map_cylinderPath _ κ, hcol,
      show levelMap (const ⦋0⦌ ⦋1⦌ 0) R.edge = startOf R.edge from
        congrArg (levelMap · R.edge) (by decide)]
    exact hwa
  obtain rfl : wb' = wb := by
    refine hb.unique ?_
    rw [show cutsAt (const ⦋0⦌ ⦋1⦌ 1) (cylinderPath κ) = _ from map_cylinderPath _ κ, hcol,
      show levelMap (const ⦋0⦌ ⦋1⦌ 1) R.edge = endOf R.edge from
        congrArg (levelMap · R.edge) (by decide)]
    exact hwb
  obtain rfl : η = Iso.refl R := by
    refine Iso.ext (HoPoint.arrow_injective (hη.trans ?_))
    rw [← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const, pathArrow_const, HoArrow.map_id_arrow, constMap_app_zero_apply]
    exact (HoPoint.arrow_id R.point).symm
  convert hV' using 1
  rw [h]
  simp

include hH hu hA hB in
/-- **Squares of paths.** The cells of still cuts commute with the cells of a path of cuts at the
two ends. -/
theorem IsBoundaryIso.stillTransport_natural
    {ℓ : (F.obj (lineIndex m ⦋0⦌)) _⦋1⦌} {y : ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋1⦌}
    (hy : imageAt (pinnedι _) y = (curveCells φ m 0 0).app (op ⦋1⦌) ℓ)
    {Fa Fa' Fb Fb' : e ⟶ a}
    (hFa : IsBoundary A u ((F.obj (lineIndex m ⦋0⦌)).δ 1 ℓ)
      (((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ 1 y) Fa.edge)
    (hFb' : IsBoundary B u ((F.obj (lineIndex m ⦋0⦌)).δ 0 ℓ)
      (((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ 0 y) Fb'.edge)
    {v : Fa ≅ Fa'} {v' : Fb ≅ Fb'} {w : Fa ≅ Fb} {w' : Fa' ≅ Fb'}
    (hv : IsBoundaryIso A u ℓ y v) (hv' : IsBoundaryIso B u ℓ y v')
    (hw : IsBoundaryIso H u (cylinderPath ((F.obj (lineIndex m ⦋0⦌)).δ 1 ℓ))
      (stillPin (((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ 1 y)) w)
    (hw' : IsBoundaryIso H u (cylinderPath ((F.obj (lineIndex m ⦋0⦌)).δ 0 ℓ))
      (stillPin (((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).δ 0 y)) w') :
    v ≪≫ w' = w ≪≫ v' := by
  obtain ⟨rfl, rfl⟩ := eq_whiskerLeft_cylinderEnd hA hB
  rw [isBoundary_whiskerLeft_iff] at hFa hFb'
  rw [isBoundaryIso_whiskerLeft_iff] at hv hv'
  let X := F.obj (lineIndex m ⦋0⦌)
  let Y := (pinned (labelCells M m) _⦋0⦌) _⦋0⦌
  -- the diagonal
  let d : ((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj (lineIndex m ⦋0⦌)) _⦋1⦌ :=
    (ℓ, SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
  have hd₁ : ((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj (lineIndex m ⦋0⦌)).δ 1 d =
      imageCurve (cylinderEnd F 0) (X.δ 1 ℓ) :=
    Prod.ext rfl (ULift.ext _ _ (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))))
  have hd₀ : ((F ⋙ tensorRight (Δ[1] : SSet.{0})).obj (lineIndex m ⦋0⦌)).δ 0 d =
      imageCurve (cylinderEnd F 1) (X.δ 0 ℓ) :=
    Prod.ext rfl (ULift.ext _ _ (SimplexCategory.Hom.ext _ _
      (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl))))
  obtain ⟨wd, hwd⟩ := exists_isBoundaryIso (κ := d) (x := y) hH hu hy
    (Fa := Fa) (Fa' := Fb') (by rw [hd₁]; exact hFa) (by rw [hd₀]; exact hFb')
  -- the two triangles
  have hy₂ : ∀ i : Fin 2, imageAt (pinnedι _) (Y.σ i y) =
      (curveCells φ m 0 0).app (op ⦋2⦌) (X.σ i ℓ) := fun i ↦
    (SSet.σ_naturality_apply _ i y).trans ((congrArg _ hy).trans
      (SSet.σ_naturality_apply (curveCells φ m 0 0) i ℓ).symm)
  have h₁ : v ≪≫ w' = wd := by
    refine IsBoundaryIso.comp hH hu (X.σ 1 ℓ, SSet.stdSimplex.objEquiv.symm (σ (0 : Fin 2)))
      (Y.σ 1 y) (hy₂ 1) ?_ ?_ ?_
    · convert hv using 1
      · exact Prod.ext (SSet.δ_comp_σ_succ_apply (i := 1) ℓ) (ULift.ext _ _
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))))
      · exact SSet.δ_comp_σ_succ_apply (i := 1) y
    · convert hw' using 1
      · exact Prod.ext (SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) ℓ)
          (ULift.ext _ _ (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))))
      · exact SSet.δ_comp_σ_of_le_apply (i := 0) (j := 0) (by decide) y
    · convert hwd using 1
      · exact Prod.ext (SSet.δ_comp_σ_self_apply (i := 1) ℓ) (ULift.ext _ _ (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))))
      · exact SSet.δ_comp_σ_self_apply (i := 1) y
  have h₂ : w ≪≫ v' = wd := by
    refine IsBoundaryIso.comp hH hu (X.σ 0 ℓ, SSet.stdSimplex.objEquiv.symm (σ (1 : Fin 2)))
      (Y.σ 0 y) (hy₂ 0) ?_ ?_ ?_
    · convert hw using 1
      · exact Prod.ext (SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) ℓ)
          (ULift.ext _ _ (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))))
      · exact SSet.δ_comp_σ_of_gt_apply (i := 1) (j := 0) (by decide) y
    · convert hv' using 1
      · exact Prod.ext (SSet.δ_comp_σ_self_apply (i := 0) ℓ) (ULift.ext _ _
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))))
      · exact SSet.δ_comp_σ_self_apply (i := 0) y
    · convert hwd using 1
      · exact Prod.ext (SSet.δ_comp_σ_succ_apply (i := 0) ℓ) (ULift.ext _ _ (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i <;> rfl))))
      · exact SSet.δ_comp_σ_succ_apply (i := 0) y
  exact h₁.trans h₂.symm

omit hH hu hA hB in
/-- Maps of labels carry the cells of still cuts to those of the images. -/
theorem IsBoundaryIso.map_label_cylinderPath (g : @Quiver.Hom SegalGamma _ m m')
    {u' : levelPoint (pinned (labelCells M m')) 0} (hu' : labelPin g u = u')
    {e' a' : LabelBicat hM m'} (he : (labelMap hM g).obj e = e')
    (ha : (labelMap hM g).obj a = a') {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌}
    {x : levelPoint (pinned (labelCells M m)) 0} {Fa Fa' : e ⟶ a} {w : Fa ≅ Fa'}
    (hw : IsBoundaryIso H u (cylinderPath κ) (stillPin x) w) :
    IsBoundaryIso H u' (cylinderPath (labelCut g κ)) (stillPin (labelPin g x))
      ((labelHom hM g he ha).mapIso w) := by
  have h := hw.map_label g hu' he ha
  rwa [show labelCut g (cylinderPath κ) = _ from map_cylinderPath _ κ,
    show labelPin g (stillPin x) = stillPin (labelPin g x) from SSet.σ_naturality_apply _ 0 x] at h

end Cylinder

end FusionFieldTheory.Extension
