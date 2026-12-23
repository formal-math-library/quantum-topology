/-
Rows along paths of squares with still sides.
-/
import Canon.FusionFieldTheory.Proofs.Extension.MemberComponents
import Canon.FusionFieldTheory.Proofs.Extension.RowTarget
import Canon.FusionFieldTheory.Proofs.Extension.StillBoundary
import Canon.FusionFieldTheory.Proofs.Extension.SignRows

/-!
# Rows along paths of still squares

Along a path of squares whose columns stand still at one pinned point, over paths of curves whose
ends stand still at one cut, the pins of the rows form a path. Its two cells carry the first
square to the last and carry every value on the first rows to that on the last, whatever the
theory of boundaries.

## Main results

* `FusionFieldTheory.Extension.isBoundaryIso_refl_of_still`: boundaries of constant paths.
* `FusionFieldTheory.Extension.IsRowValue.eq_of_stillPath`: values along paths with still ends,
  `eq_of_stillPath_map`: the same after maps of targets.
* `FusionFieldTheory.Extension.exists_frame_of_stillPath`: **rows along paths of still squares.**
* `FusionFieldTheory.Extension.RowMembers.exists_frame_of_stillEdge`: the same for members.
-/

open CategoryTheory Simplicial Opposite Limits HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Slices (forgetLast)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.CircleValue (cellMap)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

open SimplexCategory (σ δ const)

variable {F F' : Local.Diagram 1} {q : F ⟶ F'} {M : Local.Diagram 2} {φ : forgetLast ⋙ F ⟶ M}
  {m : ℕ} {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e a : LabelBicat hM m}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M.obj (Local.Index.mk m (cellIndex 0 0))}
  {W₀ : joinIndex ⋙ F' ⟶ onLevels shiftLevels ⋙ M}
  {u p : levelPoint (pinned (labelCells M m)) 0} {κ₀ : (F'.obj (lineIndex m ⦋0⦌)) _⦋0⦌}

/-- **Boundaries of constant paths.** Over a path of cuts whose image stands still, with pins
standing still, the cell of the path of boundaries is the identity. -/
theorem isBoundaryIso_refl_of_still {P : e ⟶ a} (hP : IsBoundary W₀ u κ₀ p P.edge)
    {κ : (F.obj (lineIndex m ⦋0⦌)) _⦋1⦌}
    (hκ : imageCurve q κ = (F'.obj (lineIndex m ⦋0⦌)).σ 0 κ₀)
    {x : ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌) _⦋1⦌}
    (hx : x = ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).σ 0 p) :
    IsBoundaryIso (Functor.whiskerLeft joinIndex q ≫ W₀) u κ x (Iso.refl P) := by
  refine ⟨((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).σ 0 P.edge, ?_, ?_⟩
  · refine (isPinnedBox_whiskerLeft_iff q W₀).2 ?_
    subst hx
    refine ((cutsAt_imageCurve q (σ (0 : Fin 1)) κ).symm.trans (congrArg (cutsAt _) hκ)).symm ▸ ?_
    convert hP.σ 0 using 1
    · exact SSet.σ_naturality_apply _ 0 κ₀
    · funext i
      fin_cases i <;> rfl
  · rw [← SSet.stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const, pathArrow_const, HoArrow.map_id_arrow, constMap_app_zero_apply]
    exact HoPoint.arrow_id P.point

/-- **Values along paths with still ends.** Along a path of rows whose ends stand still, every
value on the first row is the cell of the path beside the boundary followed by that on the last. -/
theorem IsRowValue.eq_of_stillPath
    (hW : IsStrictBoundary φ (Functor.whiskerLeft joinIndex q ≫ W₀) m h₀)
    (hu : imageAt (pinnedι _) u = headValue h₀ 0) {P : e ⟶ a}
    (hP : IsBoundary W₀ u κ₀ p P.edge) {κ₁ : (F.obj (lineIndex m ⦋1⦌)) _⦋1⦌}
    (hκ : ∀ v : Fin 2, imageCurve q (cutsAt (const ⦋0⦌ ⦋1⦌ v) κ₁) =
      (F'.obj (lineIndex m ⦋0⦌)).σ 0 κ₀)
    {Γ : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌) _⦋1⦌}
    (hΓ : imageAt (pinnedι _) Γ = (curveCells φ m 1 0).app (op ⦋1⦌) κ₁)
    (hΓv : ∀ v : Fin 2, columnAt v Γ = ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).σ 0 p)
    {R R' : a ⟶ a} (hR : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ 1 Γ = R.edge)
    (hR' : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ 0 Γ = R'.edge) {η : R ≅ R'}
    (hη : HoPoint.arrow (p := R.point) (q := R'.point) η.hom =
      (pathArrow (SSet.yonedaEquiv.symm Γ)).map (constMap (pinned (labelCells M m) _⦋1⦌)))
    {V : P ≫ R ⟶ P} {V' : P ≫ R' ⟶ P}
    (hV : IsRowValue W₀ u (imageCurve q ((F.obj (lineIndex m ⦋1⦌)).δ 1 κ₁)) V)
    (hV' : IsRowValue W₀ u (imageCurve q ((F.obj (lineIndex m ⦋1⦌)).δ 0 κ₁)) V') :
    P ◁ η.hom ≫ V' = V := by
  obtain ⟨wa, ζ, wb, hwa, hwb, hζ, h⟩ := IsRowValue.path hW hu (κ₁ := κ₁) rfl rfl Γ hΓ hR hR'
    ((isRowValue_whiskerLeft_iff q W₀).2 hV) ((isRowValue_whiskerLeft_iff q W₀).2 hV')
  obtain rfl : wa = Iso.refl P :=
    hwa.unique (isBoundaryIso_refl_of_still hP (hκ 0) (hΓv 0))
  obtain rfl : wb = Iso.refl P :=
    hwb.unique (isBoundaryIso_refl_of_still hP (hκ 1) (hΓv 1))
  obtain rfl : ζ = η := Iso.ext (HoPoint.arrow_injective (hζ.trans hη.symm))
  simpa using h.symm

/-- **Values along paths with still ends, after a map of targets.** The image of the cell of the
path carries every value on the image of the first row to that on the image of the last. -/
theorem IsRowValue.eq_of_stillPath_map {M' : Local.Diagram 2} (ψ : M ⟶ M')
    {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj M')}
    {h₀' : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶ M'.obj (Local.Index.mk m (cellIndex 0 0))}
    {W₀ : joinIndex ⋙ F' ⟶ onLevels shiftLevels ⋙ M'}
    {u : levelPoint (pinned (labelCells M' m)) 0}
    (hW : IsStrictBoundary (φ ≫ ψ) (Functor.whiskerLeft joinIndex q ≫ W₀) m h₀')
    (hu : imageAt (pinnedι _) u = headValue h₀' 0) {e : LabelBicat hM' m}
    {P : e ⟶ (targetMap hM hM' (Functor.curry.map ψ) m).obj a}
    (hP : IsBoundary W₀ u κ₀ (targetPin ψ p) P.edge) {κ₁ : (F.obj (lineIndex m ⦋1⦌)) _⦋1⦌}
    (hκ : ∀ v : Fin 2, imageCurve q (cutsAt (const ⦋0⦌ ⦋1⦌ v) κ₁) =
      (F'.obj (lineIndex m ⦋0⦌)).σ 0 κ₀)
    {Γ : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌) _⦋1⦌}
    (hΓ : imageAt (pinnedι _) Γ = (curveCells φ m 1 0).app (op ⦋1⦌) κ₁)
    (hΓv : ∀ v : Fin 2, columnAt v Γ = ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).σ 0 p)
    {R R' : a ⟶ a} (hR : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ 1 Γ = R.edge)
    (hR' : ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ 0 Γ = R'.edge) {η : R ≅ R'}
    (hη : HoPoint.arrow (p := R.point) (q := R'.point) η.hom =
      (pathArrow (SSet.yonedaEquiv.symm Γ)).map (constMap (pinned (labelCells M m) _⦋1⦌)))
    {V : P ≫ (targetMap hM hM' (Functor.curry.map ψ) m).map R ⟶ P}
    {V' : P ≫ (targetMap hM hM' (Functor.curry.map ψ) m).map R' ⟶ P}
    (hV : IsRowValue W₀ u (imageCurve q ((F.obj (lineIndex m ⦋1⦌)).δ 1 κ₁)) V)
    (hV' : IsRowValue W₀ u (imageCurve q ((F.obj (lineIndex m ⦋1⦌)).δ 0 κ₁)) V') :
    P ◁ (targetMap hM hM' (Functor.curry.map ψ) m).map₂ η.hom ≫ V' = V := by
  let Φ := targetMap hM hM' (Functor.curry.map ψ) m
  let pM := pinnedMap (targetCells ψ m)
  refine IsRowValue.eq_of_stillPath (φ := φ ≫ ψ) (Γ := targetPin ψ Γ)
    (η := Φ.map₂Iso η) hW hu hP hκ ?_ (fun v ↦ ?_) ?_ ?_ ?_ hV hV'
  · rw [imageAt_targetPin, hΓ]
    exact congrArg (fun t ↦ t.app (op ⦋1⦌) κ₁)
      (show curveCells φ m 1 0 ≫ ψ.app _ = curveCells (φ ≫ ψ) m 1 0 from rfl)
  · rw [columnAt_imageAt, hΓv]
    exact SSet.σ_naturality_apply _ 0 p
  · exact (SSet.δ_naturality_apply _ 1 Γ).symm.trans (congrArg (mapPoint pM) hR)
  · exact (SSet.δ_naturality_apply _ 0 Γ).symm.trans (congrArg (mapPoint pM) hR')
  · refine (cellArrowOf_targetHom (Functor.curry.map ψ) rfl rfl η.hom).trans ?_
    rw [show cellArrowOf hM η.hom = _ from hη, HoArrow.map_map, ← constMap_naturality,
      ← HoArrow.map_map, pathArrow_map, SSet.yonedaEquiv_symm_comp]

/-- **Rows along paths of still squares.** Along a path of squares over paths of curves with still
ends, the cells of the paths of the rows, pinned with columns standing still, carry the first
square to the last and every value on the first rows to that on the last. -/
theorem exists_frame_of_stillPath {κ : Fin 2 → (F.obj (lineIndex m ⦋1⦌)) _⦋1⦌}
    (hκ : ∀ j v : Fin 2, imageCurve q (cutsAt (const ⦋0⦌ ⦋1⦌ v) (κ j)) =
      (F'.obj (lineIndex m ⦋0⦌)).σ 0 κ₀)
    {U : ((labelCells M m _⦋1⦌) _⦋1⦌) _⦋1⦌}
    (hU : ∀ j : Fin 2, rowAt (const ⦋0⦌ ⦋1⦌ j) U = (curveCells φ m 1 0).app (op ⦋1⦌) (κ j))
    (hUv : ∀ v : Fin 2, columnAt v U =
      ((labelCells M m _⦋0⦌) _⦋1⦌).σ 0 (imageAt (pinnedι _) (degenerateColumn 1 p)))
    {k k' : ((pinned (labelCells M m) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : imageAt (pinnedι _) k = ((labelCells M m _⦋1⦌) _⦋1⦌).δ 1 U)
    (hk' : imageAt (pinnedι _) k' = ((labelCells M m _⦋1⦌) _⦋1⦌).δ 0 U)
    (hkv : ∀ v : Fin 2, columnAt v k = degenerateColumn 1 p)
    (hkv' : ∀ v : Fin 2, columnAt v k' = degenerateColumn 1 p) {f g f' g' : a ⟶ a}
    (hf : edgeSource (pinned (labelCells M m) _⦋1⦌) k = f.edge)
    (hg : edgeTarget (pinned (labelCells M m) _⦋1⦌) k = g.edge)
    (hf' : edgeSource (pinned (labelCells M m) _⦋1⦌) k' = f'.edge)
    (hg' : edgeTarget (pinned (labelCells M m) _⦋1⦌) k' = g'.edge) :
    ∃ (γ : f ≅ f') (γ' : g ≅ g'),
      (HoPoint.edgeHom (p := f.point) (q := g.point) k hf hg : f ⟶ g) ≫ γ'.hom =
          γ.hom ≫ (HoPoint.edgeHom (p := f'.point) (q := g'.point) k' hf' hg' : f' ⟶ g') ∧
      (∀ {W₀ : joinIndex ⋙ F' ⟶ onLevels shiftLevels ⋙ M}
        {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
          M.obj (Local.Index.mk m (cellIndex 0 0))}
        {u : levelPoint (pinned (labelCells M m)) 0},
        IsStrictBoundary φ (Functor.whiskerLeft joinIndex q ≫ W₀) m h₀ →
        imageAt (pinnedι _) u = headValue h₀ 0 →
        ∀ {e : LabelBicat hM m} {P : e ⟶ a}, IsBoundary W₀ u κ₀ p P.edge →
          (∀ (V : P ≫ f ⟶ P) (V' : P ≫ f' ⟶ P),
            IsRowValue W₀ u (imageCurve q ((F.obj (lineIndex m ⦋1⦌)).δ 1 (κ 0))) V →
            IsRowValue W₀ u (imageCurve q ((F.obj (lineIndex m ⦋1⦌)).δ 0 (κ 0))) V' →
              P ◁ γ.hom ≫ V' = V) ∧
          ∀ (V : P ≫ g ⟶ P) (V' : P ≫ g' ⟶ P),
            IsRowValue W₀ u (imageCurve q ((F.obj (lineIndex m ⦋1⦌)).δ 1 (κ 1))) V →
            IsRowValue W₀ u (imageCurve q ((F.obj (lineIndex m ⦋1⦌)).δ 0 (κ 1))) V' →
              P ◁ γ'.hom ≫ V' = V) ∧
      ∀ {M' : Local.Diagram 2} (ψ : M ⟶ M')
        {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj M')}
        {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
          M'.obj (Local.Index.mk m (cellIndex 0 0))}
        {W₀ : joinIndex ⋙ F' ⟶ onLevels shiftLevels ⋙ M'}
        {u : levelPoint (pinned (labelCells M' m)) 0},
        IsStrictBoundary (φ ≫ ψ) (Functor.whiskerLeft joinIndex q ≫ W₀) m h₀ →
        imageAt (pinnedι _) u = headValue h₀ 0 →
        ∀ {e : LabelBicat hM' m} {P : e ⟶ (targetMap hM hM' (Functor.curry.map ψ) m).obj a},
          IsBoundary W₀ u κ₀ (targetPin ψ p) P.edge →
          (∀ (V : P ≫ (targetMap hM hM' (Functor.curry.map ψ) m).map f ⟶ P)
              (V' : P ≫ (targetMap hM hM' (Functor.curry.map ψ) m).map f' ⟶ P),
            IsRowValue W₀ u (imageCurve q ((F.obj (lineIndex m ⦋1⦌)).δ 1 (κ 0))) V →
            IsRowValue W₀ u (imageCurve q ((F.obj (lineIndex m ⦋1⦌)).δ 0 (κ 0))) V' →
              P ◁ (targetMap hM hM' (Functor.curry.map ψ) m).map₂ γ.hom ≫ V' = V) ∧
          (∀ (V : P ≫ (targetMap hM hM' (Functor.curry.map ψ) m).map g ⟶ P)
              (V' : P ≫ (targetMap hM hM' (Functor.curry.map ψ) m).map g' ⟶ P),
            IsRowValue W₀ u (imageCurve q ((F.obj (lineIndex m ⦋1⦌)).δ 1 (κ 1))) V →
            IsRowValue W₀ u (imageCurve q ((F.obj (lineIndex m ⦋1⦌)).δ 0 (κ 1))) V' →
              P ◁ (targetMap hM hM' (Functor.curry.map ψ) m).map₂ γ'.hom ≫ V' = V) := by
  let still := ((pinned (labelCells M m) _⦋0⦌) _⦋1⦌).σ 0 (degenerateColumn 1 p)
  obtain ⟨Γ, hΓ, hΓv, hΓe⟩ := exists_pinned_gridPath U (fun _ ↦ still)
    (fun v ↦ (SSet.σ_naturality_apply _ 0 _).trans (hUv v).symm) ![k', k]
    (fun d ↦ by fin_cases d; exacts [hk'.symm, hk.symm]) fun d v ↦ by
      fin_cases d
      exacts [(SSet.δ_comp_σ_self_apply (i := 0) _).trans (hkv' v).symm,
        (SSet.δ_comp_σ_succ_apply (i := 0) _).trans (hkv v).symm]
  obtain ⟨w, w', hw, hw', hnat⟩ := exists_rowCells_of_squarePath
    (hrows := isSegalSpace_cells_row hM m) (hcols := isSegalSpace_cells_column hM m)
    (hΓe 1) (hΓe 0) (p := f.point) (q := g.point) (p' := f'.point) (q' := g'.point) hf hg hf' hg'
  have himgr : ∀ j : Fin 2, imageAt (pinnedι _) (rowAt (const ⦋0⦌ ⦋1⦌ j) Γ) =
      (curveCells φ m 1 0).app (op ⦋1⦌) (κ j) := fun j ↦
    (rowAt_imageAt (pinnedι _) _ Γ).symm.trans ((congrArg (rowAt _) hΓ).trans (hU j))
  have hcolr : ∀ j v : Fin 2, columnAt v (rowAt (const ⦋0⦌ ⦋1⦌ j) Γ) =
      ((pinned (labelCells M m) _⦋0⦌) _⦋0⦌).σ 0 p := fun j v ↦
    (columnAt_rowAt _ v Γ).trans ((congrArg (rowAt _) (hΓv v)).trans
      ((SSet.σ_naturality_apply _ 0 _).trans (congrArg _
        ((rowAt_degenerateColumn _ p).trans (degenerateColumn_zero p)))))
  have hd : ∀ (j : Fin 2) (d : Fin 2) {R : a ⟶ a}, rowAt (const ⦋0⦌ ⦋1⦌ j) (![k', k] d) = R.edge →
      ((pinned (labelCells M m) _⦋1⦌) _⦋0⦌).δ d (rowAt (const ⦋0⦌ ⦋1⦌ j) Γ) = R.edge :=
    fun j d {_} hR ↦ (SSet.δ_naturality_apply _ d Γ).symm.trans ((congrArg _ (hΓe d)).trans hR)
  have harrow : ∀ (j : Fin 2) {R R' : a ⟶ a} {η : R ≅ R'},
      HoPoint.arrow (p := R.point) (q := R'.point) η.hom =
        (pathArrow (SSet.yonedaEquiv.symm Γ ≫ (pinned (labelCells M m) _⦋1⦌).map
          (const ⦋0⦌ ⦋1⦌ j).op)).map (constMap (pinned (labelCells M m) _⦋1⦌)) →
      HoPoint.arrow (p := R.point) (q := R'.point) η.hom =
        (pathArrow (SSet.yonedaEquiv.symm (rowAt (const ⦋0⦌ ⦋1⦌ j) Γ))).map
          (constMap (pinned (labelCells M m) _⦋1⦌)) := fun j {_ _ _} hη ↦
    hη.trans (congrArg (fun t ↦ (pathArrow t).map _) (SSet.yonedaEquiv_symm_comp _ _))
  exact ⟨isoOfCell w, isoOfCell w', hnat,
    fun {_ _ _} hW hu {_ _} hP ↦
      ⟨fun _ _ ↦ IsRowValue.eq_of_stillPath hW hu hP (hκ 0) (himgr 0) (hcolr 0) (hd 0 1 hf)
          (hd 0 0 hf') (harrow 0 (η := isoOfCell w) hw),
        fun _ _ ↦ IsRowValue.eq_of_stillPath hW hu hP (hκ 1) (himgr 1) (hcolr 1) (hd 1 1 hg)
          (hd 1 0 hg') (harrow 1 (η := isoOfCell w') hw')⟩,
    fun {_} ψ {_ _ _ _} hW hu {_ _} hP ↦
      ⟨fun _ _ ↦ IsRowValue.eq_of_stillPath_map ψ hW hu hP (hκ 0) (himgr 0) (hcolr 0) (hd 0 1 hf)
          (hd 0 0 hf') (harrow 0 (η := isoOfCell w) hw),
        fun _ _ ↦ IsRowValue.eq_of_stillPath_map ψ hW hu hP (hκ 1) (himgr 1) (hcolr 1) (hd 1 1 hg)
          (hd 1 0 hg') (harrow 1 (η := isoOfCell w') hw')⟩⟩

namespace RowMembers

variable (D : RowMembers φ m)

/-- The curve of a row of a pinned square of members is the slice of the row of its member. -/
theorem squareRow_curve_eq (j : Fin 2) (z : (D.Pins 1 1) _⦋0⦌) :
    (D.squareRow j ≫ D.curve 1).app (op ⦋0⦌) z = (D.slice 1).app (op ⦋0⦌)
      ((D.members.map (cellMap m (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋1⦌ j))).app (op ⦋0⦌)
        ((pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z)) :=
  congrArg ((D.slice 1).app (op ⦋0⦌)) (congrArg (fun k ↦ k.app (op ⦋0⦌) z)
    (D.pinMap_snd (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋1⦌ j)))

/-- **Rows along paths of still members.** Two pinned squares with columns standing still, over
members joined by a path whose columns have still values and whose rows have still ends, have
rows joined by cells which carry the one square to the other and keep every value. -/
theorem exists_frame_of_stillEdge
    {γ : (D.members.obj (Local.Index.mk m (cellIndex 1 1))) _⦋1⦌}
    (hκ : ∀ j v : Fin 2, imageCurve q (cutsAt (const ⦋0⦌ ⦋1⦌ v) ((D.slice 1).app (op ⦋1⦌)
        ((D.members.map (cellMap m (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋1⦌ j))).app (op ⦋1⦌) γ))) =
      (F'.obj (lineIndex m ⦋0⦌)).σ 0 κ₀)
    (hval : ∀ v : Fin 2, (D.value.app _).app (op ⦋1⦌)
        ((D.members.map (cellMap m (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌))).app (op ⦋1⦌) γ) =
      ((labelCells M m _⦋0⦌) _⦋1⦌).σ 0 (imageAt (pinnedι _) (degenerateColumn 1 p)))
    {z z' : (D.Pins 1 1) _⦋0⦌}
    (hγ : (D.members.obj (Local.Index.mk m (cellIndex 1 1))).δ 1 γ =
      (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z)
    (hγ' : (D.members.obj (Local.Index.mk m (cellIndex 1 1))).δ 0 γ =
      (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z')
    (hzv : ∀ v : Fin 2, columnAt v ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) =
      degenerateColumn 1 p)
    (hzv' : ∀ v : Fin 2, columnAt v ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z') =
      degenerateColumn 1 p)
    {f g f' g' : a ⟶ a}
    (hf : edgeSource (pinned (labelCells M m) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = f.edge)
    (hg : edgeTarget (pinned (labelCells M m) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z) = g.edge)
    (hf' : edgeSource (pinned (labelCells M m) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z') = f'.edge)
    (hg' : edgeTarget (pinned (labelCells M m) _⦋1⦌)
      ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) z') = g'.edge) :
    ∃ (i : f ≅ f') (i' : g ≅ g'),
      (HoPoint.edgeHom (p := f.point) (q := g.point) _ hf hg : f ⟶ g) ≫ i'.hom =
          i.hom ≫ (HoPoint.edgeHom (p := f'.point) (q := g'.point) _ hf' hg' : f' ⟶ g') ∧
      (∀ {W₀ : joinIndex ⋙ F' ⟶ onLevels shiftLevels ⋙ M}
        {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
          M.obj (Local.Index.mk m (cellIndex 0 0))}
        {u : levelPoint (pinned (labelCells M m)) 0},
        IsStrictBoundary φ (Functor.whiskerLeft joinIndex q ≫ W₀) m h₀ →
        imageAt (pinnedι _) u = headValue h₀ 0 →
        ∀ {e : LabelBicat hM m} {P : e ⟶ a}, IsBoundary W₀ u κ₀ p P.edge →
          (∀ (V : P ≫ f ⟶ P) (V' : P ≫ f' ⟶ P),
            IsRowValue W₀ u (imageCurve q ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) z)) V →
            IsRowValue W₀ u (imageCurve q ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) z')) V' →
              P ◁ i.hom ≫ V' = V) ∧
          ∀ (V : P ≫ g ⟶ P) (V' : P ≫ g' ⟶ P),
            IsRowValue W₀ u (imageCurve q ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) z)) V →
            IsRowValue W₀ u (imageCurve q ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) z')) V' →
              P ◁ i'.hom ≫ V' = V) ∧
      ∀ {M' : Local.Diagram 2} (ψ : M ⟶ M')
        {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj M')}
        {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
          M'.obj (Local.Index.mk m (cellIndex 0 0))}
        {W₀ : joinIndex ⋙ F' ⟶ onLevels shiftLevels ⋙ M'}
        {u : levelPoint (pinned (labelCells M' m)) 0},
        IsStrictBoundary (φ ≫ ψ) (Functor.whiskerLeft joinIndex q ≫ W₀) m h₀ →
        imageAt (pinnedι _) u = headValue h₀ 0 →
        ∀ {e : LabelBicat hM' m} {P : e ⟶ (targetMap hM hM' (Functor.curry.map ψ) m).obj a},
          IsBoundary W₀ u κ₀ (targetPin ψ p) P.edge →
          (∀ (V : P ≫ (targetMap hM hM' (Functor.curry.map ψ) m).map f ⟶ P)
              (V' : P ≫ (targetMap hM hM' (Functor.curry.map ψ) m).map f' ⟶ P),
            IsRowValue W₀ u (imageCurve q ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) z)) V →
            IsRowValue W₀ u (imageCurve q ((D.squareRow 0 ≫ D.curve 1).app (op ⦋0⦌) z')) V' →
              P ◁ (targetMap hM hM' (Functor.curry.map ψ) m).map₂ i.hom ≫ V' = V) ∧
          (∀ (V : P ≫ (targetMap hM hM' (Functor.curry.map ψ) m).map g ⟶ P)
              (V' : P ≫ (targetMap hM hM' (Functor.curry.map ψ) m).map g' ⟶ P),
            IsRowValue W₀ u (imageCurve q ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) z)) V →
            IsRowValue W₀ u (imageCurve q ((D.squareRow 1 ≫ D.curve 1).app (op ⦋0⦌) z')) V' →
              P ◁ (targetMap hM hM' (Functor.curry.map ψ) m).map₂ i'.hom ≫ V' = V) := by
  let κ : Fin 2 → (F.obj (lineIndex m ⦋1⦌)) _⦋1⦌ := fun j ↦ (D.slice 1).app (op ⦋1⦌)
    ((D.members.map (cellMap m (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋1⦌ j))).app (op ⦋1⦌) γ)
  have hend : ∀ (d : Fin 2) (y : (D.Pins 1 1) _⦋0⦌),
      (D.members.obj (Local.Index.mk m (cellIndex 1 1))).δ d γ =
        (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) y → ∀ j,
      (F.obj (lineIndex m ⦋1⦌)).δ d (κ j) = (D.squareRow j ≫ D.curve 1).app (op ⦋0⦌) y :=
    fun d y hy j ↦ (SSet.δ_naturality_apply _ d _).symm.trans ((congrArg _
      ((SSet.δ_naturality_apply _ d γ).symm.trans (congrArg _ hy))).trans
        (D.squareRow_curve_eq j y).symm)
  have himg : ∀ (d : Fin 2) (y : (D.Pins 1 1) _⦋0⦌),
      (D.members.obj (Local.Index.mk m (cellIndex 1 1))).δ d γ =
        (pullback.snd _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) y →
      imageAt (pinnedι _) ((pullback.fst _ _ : D.Pins 1 1 ⟶ _).app (op ⦋0⦌) y) =
        ((labelCells M m _⦋1⦌) _⦋1⦌).δ d ((D.value.app _).app (op ⦋1⦌) γ) :=
    fun d y hy ↦ (congrArg (fun k ↦ k.app (op ⦋0⦌) y)
      (pullback.condition : (pullback.fst _ _ : D.Pins 1 1 ⟶ _) ≫ _ = _)).trans
        ((congrArg _ hy.symm).trans (SSet.δ_naturality_apply _ d γ))
  have hrow : ∀ j : Fin 2, rowAt (W := labelCells M m) (a := 1) (b := 1) (n := 1) (const ⦋0⦌ ⦋1⦌ j)
      ((D.value.app _).app (op ⦋1⦌) γ) =
      (curveCells φ m 1 0).app (op ⦋1⦌) (κ j) := fun j ↦ by
    refine congrArg (fun k ↦ k.app (op ⦋1⦌) γ) (?_ : D.value.app _ ≫
      (labelCells M m _⦋1⦌).map (const ⦋0⦌ ⦋1⦌ j).op =
        D.members.map (cellMap m (𝟙 ⦋1⦌) (const ⦋0⦌ ⦋1⦌ j)) ≫ D.slice 1 ≫ curveCells φ m 1 0)
    rw [← D.value_row, D.value.naturality, ← labelCells_map (M := M), op_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
    rfl
  have hcol : ∀ v : Fin 2, columnAt (W := labelCells M m) (a := 1) (b := 1) (n := 1) v
      ((D.value.app _).app (op ⦋1⦌) γ) =
      ((labelCells M m _⦋0⦌) _⦋1⦌).σ 0 (imageAt (pinnedι _) (degenerateColumn 1 p)) := fun v ↦ by
    refine Eq.trans (congrArg (fun k ↦ k.app (op ⦋1⦌) γ) (?_ : D.value.app _ ≫
      vertexApp (labelCells M m) (op ⦋1⦌) (op ⦋1⦌) v =
        D.members.map (cellMap m (const ⦋0⦌ ⦋1⦌ v) (𝟙 ⦋1⦌)) ≫ D.value.app _)) (hval v)
    rw [D.value.naturality, ← labelCells_map (M := M), op_id, CategoryTheory.Functor.map_id,
      Category.comp_id]
    rfl
  obtain ⟨i, i', hnat, h, h'⟩ := exists_frame_of_stillPath (hM := hM) (a := a) (κ := κ)
    (U := (D.value.app _).app (op ⦋1⦌) γ) hκ hrow hcol (himg 1 z hγ) (himg 0 z' hγ') hzv hzv'
    hf hg hf' hg'
  refine ⟨i, i', hnat, fun {W₀ h₀ u} hW hu {e P} hP ↦ ?_,
    fun {M'} ψ {hM' h₀ W₀ u} hW hu {e P} hP ↦ ?_⟩
  · have := h hW hu hP
    simp only [hend 1 z hγ, hend 0 z' hγ'] at this
    exact this
  · have := h' ψ hW hu hP
    simp only [hend 1 z hγ, hend 0 z' hγ'] at this
    exact this

end RowMembers

end FusionFieldTheory.Extension
