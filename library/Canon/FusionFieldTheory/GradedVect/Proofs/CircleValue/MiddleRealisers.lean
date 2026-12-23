/-
Loops of the values at the middle of a cut circle along a group acting at the framed point.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.MiddleLoops
import Canon.FusionFieldTheory.Proofs.Boundary.MiddleConjugates
import Canon.FusionFieldTheory.Proofs.Boundary.SelectedPairLoops
import Canon.FusionFieldTheory.Proofs.Extension.TargetMap

/-!
# Loops at the middle of a cut circle along an action

When loops of parameters act faithfully on the value of a family at the framed point, which is the
regular boundary of `Vec_G^ω`, and the values at downward points are regular boundaries of the
opposite category, the loops of the values at the middle of a cut circle become translations of
the regular boundary of the product whose first degrees are distinct, so they have distinct
classes, already before mapping the diagram, for every lift of these values with constant pins.

## Main results

* `FusionFieldTheory.CircleValue.eq_of_middlePathArrow_eq`: **distinct classes of loops.**
-/

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherCat.Bridge CobordismLow
open TensorCat TensorCat.VecG
open HigherCat hiding cellIndex
open CobordismLow.DimensionTwo.DualPart (cellIndex labelCells isSegalSpace_cells_column
  levelMap_const_levelMap_σ fstLabel sndLabel oneLabel twoLabel
  LabelBicat labelMap labelHom TensorObj isMarked_label isSegalSpace_cells_row)
open CobordismLow.DimensionOne (openBord toListBord)
open CobordismLow.DimensionOne.Lists (singlePoint familyVertex)
open HigherCat.Bridge (markOf startOf endOf pinned pinnedMark)
open CobordismLow.Slices (circleVertex UnitCircle)
open CobordismGeneral.Assembly (framesPoint)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels)
open FusionFieldTheory.Extension (forgetColour targetMap cellArrowOf_targetHom)
open FusionFieldTheory.Boundary (IsPathCell exists_isPathCell exists_conjugateDegrees
  exists_translationClasses_of_iso eq_of_iso_pair simple_unit_product)
open TensorCat.FinTensorCat (vect)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.CircleValue

variable {S : SSet.{0}} {M : Local.Diagram 2}
  (W : joinCurves ⋙ MonoidalCategory.tensorRight S ⟶ onLevels shiftLevels ⋙ M)
  {z : (Functor.const _).obj (MonoidalCategoryStruct.tensorUnit SSet.{0}) ⟶
    onLevels colLevels ⋙ M}
  (hh : W ≫ headRestrict M = pointFrom _ ≫ z) {φ : joinCurves ⟶ M}
  (ht : W ≫ tailRestrict M = Canon.mapSpace.proj joinCurves S ≫ φ)
  {Y : Type} [TopologicalSpace Y]
  {hT : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {k : Type} [Field k]
  {G : Type} [Group G] [Finite G] {ω : groupCohomology.mulCocycles₃ G kˣ}
  {E : FinTensorCat.{0, 0, 1} k}
  (P : FinTensorCat.Product (VecG.finTensorCat k ω) (VecG.finTensorCat k ω).mop E)

section Separation

variable (R : Dualizable.TCReading k (LabelBicat hT oneLabel))
  (ue : TensorObj hT (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k)))
  (wm : TensorObj hT (R.pt (VecG.finTensorCat k ω)) (R.pt (VecG.finTensorCat k ω).mop) (R.pt E))
  (ju : (TensorObj.tensor ue wm).obj (R.one (vectRegular (VecG.finTensorCat k ω)),
    R.one (vectRegular (VecG.finTensorCat k ω).mop)) ≅ R.one (vectRegular E))
  (hju : ∀ (h : vectRegular (VecG.finTensorCat k ω) ⟶ vectRegular (VecG.finTensorCat k ω))
    (a : (VecG.finTensorCat k ω).carrier),
    Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
      (VecG.finTensorCat k ω).carrier) ≅ a) →
      ∃ F : vectRegular E ⟶ vectRegular E,
        (TensorObj.tensor ue wm).map (Prod.mkHom (R.two h) (𝟙 _)) ≫ ju.hom = ju.hom ≫ R.two F ∧
          Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
            P.functor.obj (a, MonoidalCategoryStruct.tensorUnit _)))
  (jv : (TensorObj.tensor ue wm).obj (R.one (vectRegular (VecG.finTensorCat k ω)),
    R.one (vectRegular (VecG.finTensorCat k ω).mop)) ≅ R.one (vectRegular E))
  (hjv : ∀ (h : vectRegular (VecG.finTensorCat k ω).mop ⟶ vectRegular (VecG.finTensorCat k ω).mop)
    (b : (VecG.finTensorCat k ω).mop.carrier),
    Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
      (VecG.finTensorCat k ω).mop.carrier) ≅ b) →
      ∃ F : vectRegular E ⟶ vectRegular E,
        (TensorObj.tensor ue wm).map (Prod.mkHom (𝟙 _) (R.two h)) ≫ jv.hom = jv.hom ≫ R.two F ∧
          Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
            P.functor.obj (MonoidalCategoryStruct.tensorUnit _, b)))

include hh ht ju hju jv hjv in
/-- **Distinct loops at regular boundaries.** For lifts `τ` at the framed point and `Θ` at the
middle, if loops of parameters give a faithful action on the value of `τ`, a regular boundary, and
the values at downward points are regular boundaries, two loops with one class along `Θ` are
equal. -/
theorem eq_of_regularLoops (c : C(UnitCircle, Y))
    {σ : (curves.obj (DimensionOne.Index.mk 1 2)) _⦋0⦌}
    (hσ : ((forgetColour Y).app _).app (op ⦋0⦌) (circleVertex c) = σ)
    {τ Θ : S ⟶ (pinned (labelCells M 1) _⦋1⦌) _⦋0⦌}
    {y y' : Fin 2 → levelPoint (pinned (labelCells M 1)) 0}
    (hτ : τ ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      familyAt W 1 (pointAt (framesPoint 1)))
    (hy : ∀ v : Fin 2,
      τ ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v))
    (hΘ : Θ ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      familyAt W 1 (pointAt ((curves.map (corner 1)).app (op ⦋0⦌) σ)))
    (hy' : ∀ v : Fin 2,
      Θ ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y' v))
    {s : S _⦋0⦌}
    (hdown : ∀ (n : DimensionOne.Lists.Name) (o : (openBord.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌),
      (toListBord.app _).app (op ⦋0⦌) o = familyVertex (singlePoint false n) →
      ∀ (Φ : S ⟶ (pinned (labelCells M 1) _⦋1⦌) _⦋0⦌)
        (y₃ : Fin 2 → levelPoint (pinned (labelCells M 1)) 0),
        Φ ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
          familyAt W 1 (pointAt ((openCurves.app _).app (op ⦋0⦌) o)) →
        (∀ v : Fin 2,
          Φ ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y₃ v)) →
        ∀ {p q : LabelBicat hT oneLabel} (v : p ⟶ q), v.edge = Φ.app (op ⦋0⦌) s →
          ∃ (V₀ : R.pt (vect k) ⟶ p) (V₁ : q ⟶ R.pt (VecG.finTensorCat k ω).mop),
            DimensionTwo.DualPart.IsInvertible V₀ ∧ DimensionTwo.DualPart.IsInvertible V₁ ∧
              Nonempty (V₀ ≫ v ≫ V₁ ≅ R.one (vectRegular (VecG.finTensorCat k ω).mop)))
    {a b : LabelBicat hT oneLabel} {u : a ⟶ b} (hu : u.edge = τ.app (op ⦋0⦌) s)
    {U₀ : R.pt (vect k) ⟶ a} {U₁ : b ⟶ R.pt (VecG.finTensorCat k ω)}
    (hU₀ : DimensionTwo.DualPart.IsInvertible U₀) (hU₁ : DimensionTwo.DualPart.IsInvertible U₁)
    (iu : U₀ ≫ u ≫ U₁ ≅ R.one (vectRegular (VecG.finTensorCat k ω)))
    (α : G → (u ⟶ u)) (hα : ∀ g h, α g ≫ α h = α (g * h)) (hα' : Function.Injective α)
    (l : G → (Δ[1] ⟶ S)) (hl : ∀ g i, intervalVertex i ≫ l g = SSet.const s)
    (hlα : ∀ g, IsPathCell (α g) (l g ≫ τ)) {g h : G}
    (e : (pathArrow (l g ≫ Θ)).map (constMap (pinned (labelCells M 1) _⦋1⦌)) =
      (pathArrow (l h ≫ Θ)).map (constMap (pinned (labelCells M 1) _⦋1⦌))) : g = h := by
  have : SSet.KanComplex ((labelCells M 1 _⦋0⦌) _⦋0⦌) :=
    (isSegalSpace_cells_row hT oneLabel (op ⦋0⦌)).1 0
  have hend : ∀ (g : G) {K : SSet.{0}} (T : S ⟶ K) (i : Fin 2),
      pathEnd (l g ≫ T) i = T.app (op ⦋0⦌) s := fun g K T i ↦ by
    rw [pathEnd, ← Category.assoc, hl g i, SSet.const_comp]
    exact SSet.yonedaEquiv_const _
  let a' : LabelBicat hT oneLabel := ⟨markOf (pinnedMark (labelCells M 1)) (y' 0)⟩
  let b' : LabelBicat hT oneLabel := ⟨markOf (pinnedMark (labelCells M 1)) (y' 1)⟩
  have hv : ∀ (v : Fin 2), (vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v).app (op ⦋0⦌)
      (Θ.app (op ⦋0⦌) s) = y' v := fun v ↦
    (congrArg (fun t ↦ t.app (op ⦋0⦌) s) (hy' v)).trans (const_app_vertex _ s)
  let w : a' ⟶ b' := ⟨Θ.app (op ⦋0⦌) s, congrArg (markOf _) (Eq.trans (by
      rw [startOf, show SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 by decide])
      (hv 0)), congrArg (markOf _) (Eq.trans (by
      rw [endOf, show SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 by decide])
      (hv 1))⟩
  choose β hβ using fun g ↦
    (exists_isPathCell (hC := hT) (f := w) (f' := w) (l g ≫ Θ) (hend g Θ 0) (hend g Θ 1)).imp
      fun _ ↦ And.right
  obtain ⟨p, q, c₁, d₁, c₂, d₂, hc₁, hd₁, hc₂, hd₂, f, D₀, D₁, κ, E₀, E₁, κ',
    ⟨hD₀, hD₁, hE₀, hE₁⟩, hη, n, o, c₃, d₃, hc₃, hd₃, Φ, y₃, ho, hΦ, hΦv, hf⟩ :=
    exists_middleLoops W hh ht hT s c hσ hτ hy hΘ hy' hu (w := w) rfl
  choose η hηi hη using fun g ↦ hη (l g) (hl g)
  obtain ⟨V₀, V₁, hV₀, hV₁, ⟨iv⟩⟩ := hdown n o ho Φ y₃ hΦ hΦv _ hf
  obtain ⟨W₀, W₁, j, ψ, -, -, hj⟩ := exists_conjugateDegrees R P ue wm ⟨p, hc₁, hc₃, hc₂⟩
    ⟨q, hd₁, hd₃, hd₂⟩ f κ κ' hD₀ hD₁ hE₀ hE₁ hU₀ hU₁ iu hV₀ hV₁ iv ju hju jv hjv α hα hα' β η
    (fun g ↦ (hη g _ _ (hlα g) (hβ g)).1) (fun g ↦ (hη g _ _ (hlα g) (hβ g)).2)
  have hgh : β g = β h := (hβ g).eq ((hβ h).trans e.symm)
  obtain ⟨F, x, hF, ⟨iF⟩⟩ := hj g
  obtain ⟨F', x', hF', ⟨iF'⟩⟩ := hj h
  obtain ⟨Ψ, hiff, -, -, -, hΨ⟩ := exists_translationClasses_of_iso R E j
  obtain ⟨i⟩ := (hiff _ _).1 ((hΨ F _ ⟨iF⟩).trans (hF.symm.trans
    ((congrArg (fun t ↦ W₀ ◁ t ▷ W₁) hgh).trans (hF'.trans (hΨ F' _ ⟨iF'⟩).symm))))
  have : CategoryTheory.Simple (MonoidalCategoryStruct.tensorUnit E.carrier) :=
    simple_unit_product P (Dualizable.exists_eq_smul_id_vecG ω)
  exact ψ.injective (inv_injective (eq_of_iso_pair P i).1)

end Separation

/-- Restrictions of the first column commute with maps of diagrams. -/
theorem headRestrict_comp_whiskerLeft {M M' : Local.Diagram 2} (ψ : M ⟶ M') :
    headRestrict M ≫ Functor.whiskerLeft (onLevels colLevels) ψ =
      Functor.whiskerLeft (onLevels shiftLevels) ψ ≫ headRestrict M' :=
  NatTrans.ext (funext fun _ ↦ ψ.naturality _)

/-- Restrictions of the outer faces commute with maps of diagrams. -/
theorem tailRestrict_comp_whiskerLeft {M M' : Local.Diagram 2} (ψ : M ⟶ M') :
    tailRestrict M ≫ ψ = Functor.whiskerLeft (onLevels shiftLevels) ψ ≫ tailRestrict M' :=
  NatTrans.ext (funext fun _ ↦ ψ.naturality _)

/-- The values of an image of a family are images of its values. -/
theorem familyAt_comp_whiskerLeft {X : Local.Index 2 ⥤ SSet.{0}} {S : SSet.{0}}
    {M M' : Local.Diagram 2}
    (W : X ⋙ MonoidalCategory.tensorRight S ⟶ onLevels shiftLevels ⋙ M) (ψ : M ⟶ M') (r : ℕ)
    (q : (X.obj (Local.Index.mk r (cellIndex 0 0))) _⦋0⦌) :
    familyAt (W ≫ Functor.whiskerLeft (onLevels shiftLevels) ψ) r q =
      familyAt W r q ≫
        ((HigherCat.Bridge.cellsMap 1 ((Functor.curry.map ψ).app r)).app (op ⦋1⦌)).app (op ⦋0⦌) :=
  ((congrArg (lift (SSet.const q) (𝟙 S) ≫ ·) (Category.assoc _ _ _)).trans
    (congrArg (fun t ↦ lift (SSet.const q) (𝟙 S) ≫ W.app _ ≫ t) (ψ.naturality _).symm)).trans
      (((congrArg (lift (SSet.const q) (𝟙 S) ≫ ·) (Category.assoc _ _ _).symm)).trans
        (Category.assoc _ _ _).symm)

variable {M' : Local.Diagram 2} (ψ : M ⟶ M')
  {hT' : IsSymmetricMonoidalComplete (Functor.curry.obj M')}

/-- The constant pins of an image of a family are images of its pins. -/
theorem pinnedMap_vertexApp_const {K K' : SimplicialObject (SimplicialObject SSet.{0})}
    (χ : K ⟶ K') {τ : S ⟶ (pinned K _⦋1⦌) _⦋0⦌} {y : Fin 2 → levelPoint (pinned K) 0}
    (hy : ∀ v : Fin 2, τ ≫ vertexApp (pinned K) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v))
    (v : Fin 2) :
    (τ ≫ ((pinnedMap χ).app (op ⦋1⦌)).app (op ⦋0⦌)) ≫
        vertexApp (pinned K') (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (mapPoint (pinnedMap χ) (y v)) := by
  have e : ((pinnedMap χ).app (op ⦋1⦌)).app (op ⦋0⦌) ≫
      vertexApp (pinned K') (op ⦋1⦌) (op ⦋0⦌) v = vertexApp (pinned K) (op ⦋1⦌) (op ⦋0⦌) v ≫
        ((pinnedMap χ).app (op ⦋0⦌)).app (op ⦋0⦌) :=
    (congrArg (fun t ↦ t.app (op ⦋0⦌))
      ((pinnedMap χ).naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op)).symm
  rw [Category.assoc, e, reassoc_of% (hy v)]
  exact SSet.const_comp _ _

variable (R : Dualizable.TCReading k (LabelBicat hT' oneLabel))
  (ue : TensorObj hT' (R.pt (vect k)) (R.pt (vect k)) (R.pt (vect k)))
  (wm : TensorObj hT' (R.pt (VecG.finTensorCat k ω)) (R.pt (VecG.finTensorCat k ω).mop) (R.pt E))
  (ju : (TensorObj.tensor ue wm).obj (R.one (vectRegular (VecG.finTensorCat k ω)),
    R.one (vectRegular (VecG.finTensorCat k ω).mop)) ≅ R.one (vectRegular E))
  (hju : ∀ (h : vectRegular (VecG.finTensorCat k ω) ⟶ vectRegular (VecG.finTensorCat k ω))
    (a : (VecG.finTensorCat k ω).carrier),
    Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
      (VecG.finTensorCat k ω).carrier) ≅ a) →
      ∃ F : vectRegular E ⟶ vectRegular E,
        (TensorObj.tensor ue wm).map (Prod.mkHom (R.two h) (𝟙 _)) ≫ ju.hom = ju.hom ≫ R.two F ∧
          Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
            P.functor.obj (a, MonoidalCategoryStruct.tensorUnit _)))
  (jv : (TensorObj.tensor ue wm).obj (R.one (vectRegular (VecG.finTensorCat k ω)),
    R.one (vectRegular (VecG.finTensorCat k ω).mop)) ≅ R.one (vectRegular E))
  (hjv : ∀ (h : vectRegular (VecG.finTensorCat k ω).mop ⟶ vectRegular (VecG.finTensorCat k ω).mop)
    (b : (VecG.finTensorCat k ω).mop.carrier),
    Nonempty (h.toFunctor.obj (MonoidalCategoryStruct.tensorUnit
      (VecG.finTensorCat k ω).mop.carrier) ≅ b) →
      ∃ F : vectRegular E ⟶ vectRegular E,
        (TensorObj.tensor ue wm).map (Prod.mkHom (𝟙 _) (R.two h)) ≫ jv.hom = jv.hom ≫ R.two F ∧
          Nonempty (F.toFunctor.obj (MonoidalCategoryStruct.tensorUnit E.carrier) ≅
            P.functor.obj (MonoidalCategoryStruct.tensorUnit _, b)))

include hh ht ju hju jv hjv in
/-- **Loops at the middle have distinct classes.** Let loops of parameters act faithfully on the
value at the framed point, which a map of diagrams sends to the regular boundary. Then the loops of
every lift of the values at the middle with constant pins have distinct classes. -/
theorem eq_of_middlePathArrow_eq (c : C(UnitCircle, Y))
    {σ : (curves.obj (DimensionOne.Index.mk 1 2)) _⦋0⦌}
    (hσ : ((forgetColour Y).app _).app (op ⦋0⦌) (circleVertex c) = σ)
    {τ T : S ⟶ (pinned (labelCells M 1) _⦋1⦌) _⦋0⦌}
    {y q : Fin 2 → levelPoint (pinned (labelCells M 1)) 0}
    (hτ : τ ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      familyAt W 1 (pointAt (framesPoint 1)))
    (hy : ∀ v : Fin 2,
      τ ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v))
    {s : S _⦋0⦌}
    (hdown : ∀ (n : DimensionOne.Lists.Name) (o : (openBord.obj (DimensionOne.Index.mk 1 0)) _⦋0⦌),
      (toListBord.app _).app (op ⦋0⦌) o = familyVertex (singlePoint false n) →
      ∀ (Φ : S ⟶ (pinned (labelCells M' 1) _⦋1⦌) _⦋0⦌)
        (y₃ : Fin 2 → levelPoint (pinned (labelCells M' 1)) 0),
        Φ ≫ ((pinnedι (labelCells M' 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
          familyAt (W ≫ Functor.whiskerLeft (onLevels shiftLevels) ψ) 1
            (pointAt ((openCurves.app _).app (op ⦋0⦌) o)) →
        (∀ v : Fin 2,
          Φ ≫ vertexApp (pinned (labelCells M' 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y₃ v)) →
        ∀ {p p' : LabelBicat hT' oneLabel} (v : p ⟶ p'), v.edge = Φ.app (op ⦋0⦌) s →
          ∃ (V₀ : R.pt (vect k) ⟶ p) (V₁ : p' ⟶ R.pt (VecG.finTensorCat k ω).mop),
            DimensionTwo.DualPart.IsInvertible V₀ ∧ DimensionTwo.DualPart.IsInvertible V₁ ∧
              Nonempty (V₀ ≫ v ≫ V₁ ≅ R.one (vectRegular (VecG.finTensorCat k ω).mop)))
    {a b : LabelBicat hT oneLabel} {f : a ⟶ b} (hf : f.edge = τ.app (op ⦋0⦌) s)
    [((targetMap hT hT' (Functor.curry.map ψ) oneLabel).mapFunctor a b).Faithful]
    {U₀ : R.pt (vect k) ⟶ (targetMap hT hT' (Functor.curry.map ψ) oneLabel).obj a}
    {U₁ : (targetMap hT hT' (Functor.curry.map ψ) oneLabel).obj b ⟶
      R.pt (VecG.finTensorCat k ω)}
    (hU₀ : DimensionTwo.DualPart.IsInvertible U₀) (hU₁ : DimensionTwo.DualPart.IsInvertible U₁)
    (iu : U₀ ≫ (targetMap hT hT' (Functor.curry.map ψ) oneLabel).map f ≫ U₁ ≅
      R.one (vectRegular (VecG.finTensorCat k ω)))
    (ρ : G → (f ⟶ f)) (hρ : ∀ g h, ρ g ≫ ρ h = ρ (g * h)) (hρ' : Function.Injective ρ)
    (l : G → (circle ⟶ S)) (hl : ∀ g i, intervalVertex i ≫ circleProj ≫ l g = SSet.const s)
    (hlρ : ∀ g, IsPathCell (ρ g) ((circleProj ≫ l g) ≫ τ))
    (hT₁ : T ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) =
      familyAt W 1 (pointAt ((curves.map (corner 1)).app (op ⦋0⦌) σ)))
    (hTv : ∀ v : Fin 2,
      T ≫ vertexApp (pinned (labelCells M 1)) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (q v))
    {g h : G}
    (he : (pathArrow ((circleProj ≫ l g) ≫ T)).map (constMap (pinned (labelCells M 1) _⦋1⦌)) =
      (pathArrow ((circleProj ≫ l h) ≫ T)).map (constMap (pinned (labelCells M 1) _⦋1⦌))) :
    g = h := by
  let W' := W ≫ Functor.whiskerLeft (onLevels shiftLevels) ψ
  let cM := HigherCat.Bridge.cellsMap 1 ((Functor.curry.map ψ).app oneLabel)
  have hh' : W' ≫ headRestrict M' =
      pointFrom _ ≫ z ≫ Functor.whiskerLeft (onLevels colLevels) ψ := by
    rw [Category.assoc, ← headRestrict_comp_whiskerLeft, reassoc_of% hh]
  have ht' : W' ≫ tailRestrict M' = Canon.mapSpace.proj joinCurves S ≫ φ ≫ ψ := by
    rw [Category.assoc, ← tailRestrict_comp_whiskerLeft, reassoc_of% ht]
  have hlift : ∀ {T : S ⟶ (pinned (labelCells M 1) _⦋1⦌) _⦋0⦌} {q},
      T ≫ ((pinnedι (labelCells M 1)).app (op ⦋1⦌)).app (op ⦋0⦌) = familyAt W 1 q →
        (T ≫ ((pinnedMap cM).app (op ⦋1⦌)).app (op ⦋0⦌)) ≫
          ((pinnedι (labelCells M' 1)).app (op ⦋1⦌)).app (op ⦋0⦌) = familyAt W' 1 q :=
    fun {T q} h ↦ by
      rw [familyAt_comp_whiskerLeft, ← h, Category.assoc, Category.assoc]
      exact congrArg (fun t ↦ T ≫ (t.app (op ⦋1⦌)).app (op ⦋0⦌)) (pinnedMap_comp_pinnedι cM)
  have : ∀ i j, SSet.KanComplex (((labelCells M 1).obj i).obj j) := fun i j ↦
    (isSegalSpace_cells_row hT oneLabel i).kanComplex_obj j
  have hT₂ := hlift hT₁
  refine eq_of_regularLoops W' hh' ht' P R ue wm ju hju jv hjv c hσ (hlift hτ)
    (pinnedMap_vertexApp_const cM hy) hT₂ (pinnedMap_vertexApp_const cM hTv)
    hdown
    (u := (targetMap hT hT' (Functor.curry.map ψ) oneLabel).map f)
    ((Extension.edge_targetHom (F := Functor.curry.map ψ) rfl rfl f).trans
      (congrArg (mapPoint (pinnedMap cM)) hf))
    hU₀ hU₁ iu (fun g ↦ (targetMap hT hT' (Functor.curry.map ψ) oneLabel).map₂ (ρ g))
    (fun g h ↦ ((targetMap hT hT' (Functor.curry.map ψ) oneLabel).map₂_comp (ρ g)
      (ρ h)).symm.trans (congrArg _ (hρ g h)))
    (fun g h e ↦ hρ' (((targetMap hT hT' (Functor.curry.map ψ) oneLabel).mapFunctor
      a b).map_injective e))
    (fun g ↦ circleProj ≫ l g) hl (fun g ↦
      (cellArrowOf_targetHom (F := Functor.curry.map ψ) rfl rfl (ρ g)).trans (by
        rw [hlρ g, HoArrow.map_map, ← constMap_naturality, ← HoArrow.map_map, pathArrow_map,
          Category.assoc])) ?_
  have := congrArg (HoArrow.map ((pinnedMap cM).app (op ⦋1⦌))) he
  simp only [HoArrow.map_map, ← constMap_naturality] at this
  simpa only [← HoArrow.map_map, pathArrow_map, Category.assoc] using this

end FusionFieldTheory.CircleValue
