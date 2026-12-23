import Canon.CobordismLow.DimensionOne.Proofs.Cells.Base
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.EdgeArr
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Setting

/-!
# The values of families of lists

A map out of the families of lists, read in two directions, gives every family over one level an
object of the homotopy bicategory over its labels and every family over two levels a 1-morphism.
Pullbacks along maps of labels and of levels go to the pseudofunctors of the maps of labels and to
faces, so a family over three levels is a composite, a straight component is an identity up to
invertible ones, and a family over several labels is a tensor product of its parts.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.familyValue`, `familyObj`, `familyArr`.
* `CobordismLow.DimensionTwo.DualPart.nonempty_familyArr_comp_iso`,
  `nonempty_familyArr_id_iso`, `nonempty_tensor_familyArr_iso`.
* `CobordismLow.DimensionTwo.DualPart.isInvertible_familyArr_strand`.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
open CobordismLow.DimensionOne.Lists (Family listsDiagram singleStrand singlePoint)
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {Z : Local.Diagram 2} (hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z))
  (z : Slices.forgetLast ⋙ listsDiagram ⟶ Z) {m m' k k' : ℕ}

/-- The index of the cells over `⟨m⟩` and `k + 1` levels. -/
abbrev cellPlace (m k : ℕ) : Local.Index 2 :=
  Local.Index.mk m ((cellIndexFunctor 1 2).obj (⦋k⦌, ⦋0⦌))

/-- The value of a family. -/
def familyValue (F : Family m k) :
    levelPoint (NUpleSimplicialSpace.cells 1 ((Functor.curry.obj Z).obj (m : SegalGamma))) k :=
  (z.app (cellPlace m k)).app (op ⦋0⦌)
    (ComposableArrows.mk₀ F)

/-- Values are natural in maps of levels. -/
theorem levelMap_familyValue (θ : ⦋k'⦌ ⟶ ⦋k⦌) (F : Family m k) :
    levelMap θ (familyValue z F) = familyValue z (F.pull some θ.toOrderHom) := by
  let u : cellPlace m k ⟶ cellPlace m k' :=
    (𝟙 _, ((cellIndexFunctor 1 2).map
      ((θ, 𝟙 ⦋0⦌) : ((⦋k'⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋k⦌, ⦋0⦌))).op)
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (z.naturality u) (op ⦋0⦌))
    (ComposableArrows.mk₀ F)
  refine Eq.trans ?_ (h.symm.trans (congrArg ((z.app (cellPlace m k')).app (op ⦋0⦌))
    (ComposableArrows.ext₀ (F := ((Slices.forgetLast ⋙ listsDiagram).map u).app (op ⦋0⦌)
      (ComposableArrows.mk₀ F)) (G := ComposableArrows.mk₀ (F.pull some θ.toOrderHom)) ?_)))
  · rfl
  · exact congrArg (fun φ => F.pull φ θ.toOrderHom) (DimensionOne.Lists.labelMap_id _)

/-- Values are natural in maps of labels. -/
theorem mapPoint_familyValue (g : @Quiver.Hom SegalGamma _ m m') (F : Family m k) :
    mapPoint (cellsMap 1 ((Functor.curry.obj Z).map g)) (familyValue z F) =
      familyValue z (F.pull (DimensionOne.Lists.labelMap g) OrderHom.id) := by
  let u : cellPlace m k ⟶ cellPlace m' k := (g, 𝟙 _)
  refine Eq.trans ?_ ((ConcreteCategory.congr_hom (NatTrans.congr_app (z.naturality u) (op ⦋0⦌))
    (ComposableArrows.mk₀ F)).symm.trans (congrArg ((z.app (cellPlace m' k)).app (op ⦋0⦌))
    (ComposableArrows.ext₀ (F := ((Slices.forgetLast ⋙ listsDiagram).map u).app (op ⦋0⦌)
      (ComposableArrows.mk₀ F))
      (G := ComposableArrows.mk₀ (F.pull (DimensionOne.Lists.labelMap g) OrderHom.id)) ?_)))
  · rfl
  · rfl

/-- Families joined by a renaming have values in one component. -/
theorem π₀_mk_familyValue_of_hom {F G : Family m k} (f : F ⟶ G) :
    SSet.π₀.mk (familyValue z F) = SSet.π₀.mk (familyValue z G) := by
  let e : ((Slices.forgetLast ⋙ listsDiagram).obj (cellPlace m k)) _⦋1⦌ := ComposableArrows.mk₁ f
  refine π₀_mk_app_eq (z.app (cellPlace m k)) (SSet.π₀.sound (SSet.Edge.mk e ?_ ?_))
  · exact ComposableArrows.ext₀ rfl
  · exact ComposableArrows.ext₀ rfl

/-- The object of a family over one level. -/
abbrev familyObj (x : Family m 0) : LabelBicat hZ (m : SegalGamma) :=
  ⟨familyValue z x⟩

/-- The images of the objects of families are those of their images. -/
theorem labelMap_familyObj (g : @Quiver.Hom SegalGamma _ m m') (x : Family m 0) :
    (labelMap hZ g).obj (familyObj hZ z x) =
      familyObj hZ z (x.pull (DimensionOne.Lists.labelMap g) OrderHom.id) :=
  congrArg MarkedBicat.mk (mapPoint_familyValue z g x)

/-- The 1-morphism of a family over two levels, between named objects. -/
def familyArr (F : Family m 1) {A B : LabelBicat hZ (m : SegalGamma)}
    (hA : familyObj hZ z (F.pull some (DimensionOne.Lists.faceLevels 0 1)) = A)
    (hB : familyObj hZ z (F.pull some (DimensionOne.Lists.faceLevels 0 0)) = B) : A ⟶ B :=
  edgeArr (familyValue z F)
    ((levelMap_familyValue z _ F).trans (congrArg MarkedBicat.mark hA))
    ((levelMap_familyValue z _ F).trans (congrArg MarkedBicat.mark hB))

/-- **A family over three levels is a composite.** -/
theorem nonempty_familyArr_comp_iso (σ : Family m 2) {F F' F'' : Family m 1}
    (h₂ : σ.pull some (DimensionOne.Lists.faceLevels 1 2) = F)
    (h₀ : σ.pull some (DimensionOne.Lists.faceLevels 1 0) = F')
    (h₁ : σ.pull some (DimensionOne.Lists.faceLevels 1 1) = F'')
    {A B D : LabelBicat hZ (m : SegalGamma)} {hA hB hB' hD hA' hD'} :
    Nonempty ((familyArr hZ z F'' hA' hD' : A ⟶ D) ≅
      (familyArr hZ z F hA hB : A ⟶ B) ≫ familyArr hZ z F' hB' hD) := by
  have e : ∀ (i j : Fin 3) (d : Fin 3),
      SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left = SimplexCategory.δ d →
      edgeOf _ (familyValue z σ) i j =
        familyValue z (σ.pull some (DimensionOne.Lists.faceLevels 1 d)) := fun i j d h =>
    (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ (familyValue z σ)) h).trans
      (levelMap_familyValue z _ σ)
  exact nonempty_edgeArr_comp_iso (familyValue z σ)
    ((e 0 1 2 (by decide)).trans (congrArg (familyValue z) h₂))
    ((e 1 2 0 (by decide)).trans (congrArg (familyValue z) h₀))
    ((e 0 2 1 (by decide)).trans (congrArg (familyValue z) h₁)) _ _ _ _ _ _

/-- **A degenerate family is an identity.** -/
theorem nonempty_familyArr_id_iso (x : Family m 0) {F : Family m 1}
    (hF : x.pull some DimensionOne.Lists.degLevels = F) {A : LabelBicat hZ (m : SegalGamma)}
    (hx : familyObj hZ z x = A) {hA hB} :
    Nonempty ((familyArr hZ z F hA hB : A ⟶ A) ≅ 𝟙 A) := by
  subst hF hx
  exact nonempty_edgeArr_iso_id (levelMap_familyValue z _ x).symm _ _

/-- A renamed straight component is invertible. -/
theorem isInvertible_familyArr_strand (s : Bool) (a a' : DimensionOne.Lists.Name)
    {A B : LabelBicat hZ ((1 : ℕ) : SegalGamma)}
    {hA : familyObj hZ z ((singleStrand s a a').pull some
      (DimensionOne.Lists.faceLevels 0 1)) = A}
    {hB : familyObj hZ z ((singleStrand s a a').pull some
      (DimensionOne.Lists.faceLevels 0 0)) = B} :
    IsInvertible (familyArr hZ z (singleStrand s a a') hA hB) := by
  refine isInvertible_edgeArr _ _ (x := familyValue z (singlePoint s a)) ?_
  rw [levelMap_familyValue, DimensionOne.Lists.singlePoint_pull_degLevels]
  exact π₀_mk_familyValue_of_hom z (DimensionOne.Lists.renameStrand s a a' a a)

/-- **A family over several labels is a tensor product.** Read through a map of labels into two,
the tensor product of the two images of its 1-morphism is the image along the fold. -/
theorem nonempty_tensor_familyArr_iso {A B D A' B' D' : LabelBicat hZ oneLabel}
    (w : TensorObj hZ A B D) (w' : TensorObj hZ A' B' D') (F : Family m 1)
    (g : @Quiver.Hom SegalGamma _ m twoLabel) {F₀ F₁ H : Family 1 1}
    (h₀ : F.pull (DimensionOne.Lists.labelMap (g ≫ fstLabel)) OrderHom.id = F₀)
    (h₁ : F.pull (DimensionOne.Lists.labelMap (g ≫ sndLabel)) OrderHom.id = F₁)
    (h : F.pull (DimensionOne.Lists.labelMap (g ≫ gammaFold)) OrderHom.id = H)
    (hw : familyObj hZ z ((F.pull some (DimensionOne.Lists.faceLevels 0 1)).pull
      (DimensionOne.Lists.labelMap g) OrderHom.id) = w.pair)
    (hw' : familyObj hZ z ((F.pull some (DimensionOne.Lists.faceLevels 0 0)).pull
      (DimensionOne.Lists.labelMap g) OrderHom.id) = w'.pair)
    {hA hA' hB hB' hD hD'} :
    Nonempty ((TensorObj.tensor w w').obj
        ((familyArr hZ z F₀ hA hA' : A ⟶ A'), (familyArr hZ z F₁ hB hB' : B ⟶ B')) ≅
      (familyArr hZ z H hD hD' : D ⟶ D')) := by
  let F' := F.pull (DimensionOne.Lists.labelMap g) OrderHom.id
  have img : ∀ (f : twoLabel ⟶ oneLabel) {G : Family 1 1},
      F.pull (DimensionOne.Lists.labelMap (g ≫ f)) OrderHom.id = G →
      mapPoint (cellsMap 1 ((Functor.curry.obj Z).map f)) (familyValue z F') =
        familyValue z G := fun f G hG => by
    have e : DimensionOne.Lists.labelMap (g ≫ f) =
        fun β => (DimensionOne.Lists.labelMap g β).bind (DimensionOne.Lists.labelMap f) := by
      funext β
      simp only [DimensionOne.Lists.labelMap, Functor.map_comp]
      rfl
    rw [mapPoint_familyValue, ← hG, DimensionOne.Lists.Family.pull_pull, e]
    rfl
  have face : ∀ (i : Fin 2) {x : LabelBicat hZ twoLabel},
      familyObj hZ z ((F.pull some (DimensionOne.Lists.faceLevels 0 i)).pull
        (DimensionOne.Lists.labelMap g) OrderHom.id) = x →
      levelMap (SimplexCategory.δ i) (familyValue z F') = x.mark := fun i x hx => by
    rw [← hx, levelMap_familyValue, DimensionOne.Lists.Family.pull_pull,
      DimensionOne.Lists.Family.pull_pull]
    refine congrArg (familyValue z) (congrArg₂ (F.pull · ·) (funext fun β => ?_) rfl)
    exact Option.bind_fun_some _
  exact nonempty_tensor_edgeArr_iso w w' (e := familyValue z F') (face 1 hw) (face 0 hw')
    (img fstLabel h₀) (img sndLabel h₁) (img gammaFold h)

/-- Images of invertible 1-morphisms along maps of labels are invertible. -/
theorem isInvertible_labelHom {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
    {hC : IsSymmetricMonoidalComplete C} {l l' : SegalGamma} (g : l ⟶ l')
    {x y : LabelBicat hC l} {a b : LabelBicat hC l'} (hx : (labelMap hC g).obj x = a)
    (hy : (labelMap hC g).obj y = b) {f : x ⟶ y} (hf : IsInvertible f) :
    IsInvertible ((labelHom hC g hx hy).obj f) := by
  subst hx hy
  obtain ⟨f', ⟨i⟩, ⟨j⟩⟩ := hf
  let T := labelMap hC g
  exact ⟨T.map f', ⟨(T.mapId x).symm ≪≫ T.map₂Iso i ≪≫ T.mapComp f f'⟩,
    ⟨(T.mapComp f' f).symm ≪≫ T.map₂Iso j ≪≫ T.mapId y⟩⟩

end CobordismLow.DimensionTwo.DualPart
