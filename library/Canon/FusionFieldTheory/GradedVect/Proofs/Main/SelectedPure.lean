/-
The right adjoint of the lower side at a selected boundary is the upper side.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedInverse
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SphereFrames
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedLower

/-!
# The right adjoint in the frame of a selected boundary

Let an oriented theory have at its minimum a square with idle columns and the arrow of a unit of
the short edges of a selected boundary up to an invertible cell. The squares over its sides then
stand in the frame of that boundary: the upper one is a counit moved by an invertible cell. Once
the moved counit closes the unit to the identity, the class of the right adjoint of the lower side
in a part is the class of the upper side.

## Main results

* `FusionFieldTheory.Extension.exists_frames_homMk_eq`: **the right adjoint.**
-/

open CategoryTheory Simplicial Opposite Limits HigherBord Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace (truncation)
open CobordismLow
open CobordismLow.DimensionTwo.DualPart hiding sideValue
open CobordismLow.Local (model)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (forgetLast)
open CobordismGeneral.Values (planeCapBoundary planeVertex)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.CircleValue (curves pointLines emptyLines toPointLines arcCurve)
open FusionFieldTheory.Dualizable (HasEdgesIn EdgeClasses separableEdges TCReading)
open FusionFieldTheory.TwoDim
open TensorCat
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FusionFieldTheory.Extension

variable {k : Type} [Field k] [CharZero k] {A D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) (hD : IsSymmetricMonoidalComplete D) {Fc : Set (EdgeClasses A)}
  (hFc : Fc ⊆ separableEdges P) {ι : D ⟶ A}
  (hι : ∀ m K, CobordismLow.DualLink.IsComponentInclusion ((ι.app m).app K) ∧
    ∀ z, z ∈ Set.range (((ι.app m).app K).app (op ⦋0⦌)) ↔ HasEdgesIn Fc m K z)
  {hC : IsSymmetricMonoidalComplete (D ⋙ truncation 2 1)}
  {hN : IsSymmetricMonoidalComplete (Functor.curry.obj (model (A ⋙ truncation 2 1)))}
  {hNA : IsSymmetricMonoidalComplete (Functor.curry.obj (model (arrows A)))}
  (R : TCReading k (LabelBicat hN oneLabel)) {E : FinTensorCat.{0, 0, 1} k}
  {M : FinBimodCat k (FinTensorCat.vect k) E}
  (hR : ∀ s t : M ⟶ M, HasTwoCells hNA (modelHom_comp_eq_id (identityArrow_arrowSource A))
    (modelHom_comp_eq_id (identityArrow_arrowTarget A)) (R.two s) (R.two t) ↔ Nontrivial (s ⟶ t))
  {v : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj (D ⋙ truncation 2 1))) _⦋0⦌}
  {G : fieldBord (structureClassType 2 (Signs 2)) ⟶ model (D ⋙ truncation 2 1)}
  {π : pointDiagram ⟶ model (D ⋙ truncation 2 1)}
  (h : levelInclusion ≫ G = Functor.whiskerLeft forgetLast orientedSlice ≫ strictHom v)
  (hG : orientedEmpty.ι ≫ G = toPoint orientedEmpty.toDiagram ≫ π)
  (hv : emptyCurves.ι ≫ strictHom v = toPoint emptyCurves.toDiagram ≫ π)
  {g' : planeRegular.toDiagram ⟶ model (D ⋙ truncation 2 1)}
  (hcut : planeInclusion ≫ g' =
    Functor.whiskerLeft forgetLast planeSlice ≫ RotationSphere.forgetColour ≫ strictHom v)
  {F : Local.Diagram 1} {q : curves ⟶ F} {r : pointLines ⟶ F}
  (hr : (Rotation.emptyPart (frameType 1 1)).ι ≫ q = toPointLines emptyLines ≫ r)

include P hD hFc hι in
/-- At a space equal to one of 1-morphisms of the part, a pure arrow with a pure inverse `b` has
only right adjoints of the class of `b`. -/
theorem homMk_eq_of_hasRightAdjointArr_of_pure {o : (D.obj oneLabel).Obj}
    {X : NUpleSimplicialSpace.{0} 2} (hXD : (D.obj oneLabel).homSpace o o = X)
    (hX : IsCompleteNFoldSegal X) {u v : X.Obj} {d : (X.homSpace u v).Obj}
    {b g : (X.homSpace v u).Obj} (hadj : HasRightAdjointArr hX d g)
    (hd : Boundary.IsPure (hoCat.mk d)) (hb : Boundary.IsPure (hoCat.mk b))
    (h : hoCat.homMk d ≫ hoCat.homMk b = 𝟙 _) : hoCat.homMk g = hoCat.homMk b :=
  Boundary.homMk_eq_of_pure_part P hD hFc hι hXD hX hadj.some hd hb h

include P hD hFc hι hR h hG hv hcut hr in
/-- **The right adjoint.** Squares over the sides stand in the frame of the selected boundary; if
the counit there closes the unit to the identity, the sphere has value one and right adjoints of
the lower side in the part have the class of the upper side. -/
theorem exists_frames_homMk_eq (hd : HasDuals (D ⋙ truncation 2 1))
    {L : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary planeVertex)
        (model (D ⋙ truncation 2 1))).app (op ⦋0⦌) (mapSpace.ofHom g')))
    (hLp : ∀ i : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    (ha : a.mark = pointCell π 0 0) {f₁ : a ⟶ b} {f₂ : b ⟶ a} {r' : a ⟶ b} (adj : f₂ ⊣ r')
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 1 2)
    {k' : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk' : imageAt (pinnedι _) k' = (G.app _).app (op ⦋0⦌) minimumMember)
    (hkv : ∀ j : Fin 2, columnAt j k' = idleColumn (pinPoint (pointCell π 0 0)))
    {x₀ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 1}
    (hx₀ : x₀ = levelMap (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0)))
    {w : (isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel).isPinned.Cell
      x₀ (edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2)}
    (hw : HoPoint.arrow w = HoArrow.ofEdge k')
    {adjU : f₁ ⊣ f₂}
    {φ : (isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel).isPinned.Cell
      x₀ (idArr a).edge} [IsIso φ]
    (hφ : w ≫ bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
        (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm)) =
      φ ≫ (show (idArr a).point ⟶ (compArr f₁ f₂).point from adjU.unit))
    {W₁ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ model (D ⋙ truncation 2 1)}
    {h₁' : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
      (model (D ⋙ truncation 2 1)).obj (Local.Index.mk 1 (cellIndex 0 0))}
    {u₁ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0}
    (hW₁ : IsStrictBoundary (strictHom v) (Functor.whiskerLeft joinIndex q ≫ W₁) 1 h₁')
    (hu₁ : imageAt (pinnedι _) u₁ = headValue h₁' 0)
    {a₁ : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel} {P₁ : a₁ ⟶ a}
    (hP₁ : IsInvertible P₁)
    (hP₁b : IsBoundary W₁ u₁ ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex)
      (pinPoint (pointCell π 0 0)) P₁.edge)
    (e₀ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj a)
        (R.pt (FinTensorCat.vect k)))
    (e₁ : Bicategory.Equivalence ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).obj b) (R.pt E))
    (i : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hN
      (modelMap (Functor.whiskerRight ι (truncation 2 1))) oneLabel).map f₁ ≅
        (e₀.hom ≫ R.one M) ≫ e₁.inv)
    (hl : ∀ {Y : M ⟶ M} (τ : 𝟙 M ⟶ Y), τ ≠ 0 → IsSplitMono τ) :
    ∃ (zl zu : ((orientedMembers h 1).Pins 1 1) _⦋0⦌) (Fr g g₀ : a ⟶ a)
      (hgu : edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu) = g.edge)
      (hfu : edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu) = Fr.edge)
      (hfx : Fr.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) (pinPoint (pointCell π 0 0)))
      (β : g₀ ≅ f₁ ≫ f₂) (γ : g ≅ g₀) (θ : f₁ ≫ f₂ ⟶ f₁ ≫ f₂) (adj₂ : f₂ ⊣ f₁),
      IsIso θ ∧
      (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl = lowerMember ∧
      (pullback.snd _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu = upperMember ∧
      (∀ j : Fin 2,
        columnAt j ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) =
          idleColumn (pinPoint (pointCell π 0 0))) ∧
      (∀ j : Fin 2,
        columnAt j ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zu) =
          idleColumn (pinPoint (pointCell π 0 0))) ∧
      edgeSource (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) = Fr.edge ∧
      edgeTarget (pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌)
        ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zl) = g.edge ∧
      (∃ hg₀L : edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2 = g₀.edge,
        β.hom = (eqToHom (congrArg HoPoint.mk hg₀L.symm) ≫
          bracket (i := 0) (j := 1) (k := 2) (f := f₁) (g := f₂) (by decide) (by decide)
            (eqToHom (congrArg HoPoint.mk h₁.symm)) (eqToHom (congrArg HoPoint.mk h₂.symm)) :)) ∧
      γ.inv ≫ (HoPoint.edgeHom (p := g.point) (q := Fr.point) _ hgu hfu : g ⟶ Fr) ≫
          (idleIso Fr hfx).hom =
        β.hom ≫ θ ≫ adj₂.counit ∧
      (∀ {Z' : Local.Diagram 2} (ψ : model (D ⋙ truncation 2 1) ⟶ Z')
        {hZ' : IsSymmetricMonoidalComplete (Functor.curry.obj Z')}
        {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
          Z'.obj (Local.Index.mk 1 (cellIndex 0 0))}
        {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ Z'}
        {u : levelPoint (pinned (diagramCells Z')) 0},
        IsStrictBoundary (strictHom v ≫ ψ) (Functor.whiskerLeft joinIndex q ≫ W₀) 1 h₀ →
        imageAt (pinnedι _) u = headValue h₀ 0 →
        ∀ {e : LabelBicat hZ' oneLabel} {P : e ⟶ (targetMap
            (Local.isSymmetricMonoidalComplete_curry_model hC) hZ' (Functor.curry.map ψ)
              oneLabel).obj a},
          IsBoundary W₀ u ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex)
            (targetPin ψ (pinPoint (pointCell π 0 0))) P.edge →
          ∀ (V : P ≫ (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ'
              (Functor.curry.map ψ) oneLabel).map g ⟶ P)
            (V' : P ≫ (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ'
              (Functor.curry.map ψ) oneLabel).map g₀ ⟶ P),
            IsRowValue W₀ u (imageCurve q (((orientedMembers h 1).squareRow 1 ≫
              (orientedMembers h 1).curve 1).app (op ⦋0⦌) zl)) V →
            IsRowValue W₀ u
              ((arcCurve q).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))) V' →
              P ◁ (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hZ'
                (Functor.curry.map ψ) oneLabel).map₂ γ.hom ≫ V' = V) ∧
      (∀ {W₀ : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ model (D ⋙ truncation 2 1)}
        {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
          (model (D ⋙ truncation 2 1)).obj (Local.Index.mk 1 (cellIndex 0 0))}
        {u : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0},
        IsStrictBoundary (strictHom v) (Functor.whiskerLeft joinIndex q ≫ W₀) 1 h₀ →
        imageAt (pinnedι _) u = headValue h₀ 0 →
        ∀ {P : a ⟶ a},
          IsBoundary W₀ u ((r.app (lineIndex 1 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex)
            (pinPoint (pointCell π 0 0)) P.edge →
          ∀ {V : P ≫ g₀ ⟶ P}, IsRowValue W₀ u
              ((arcCurve q).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare planeVertex))) V →
          ∀ (ι : 𝟙 a ⟶ P) {x : a ⟶ a} (ψ : f₁ ≫ f₂ ⟶ x) (o : x ⟶ P) [IsIso o],
            β.hom ≫ ψ ≫ o = (λ_ g₀).inv ≫ ι ▷ g₀ ≫ V → θ ≫ ψ = ψ) ∧
      (adjU.unit ≫ θ ≫ adj₂.counit = 𝟙 _ →
        SSet.π₀.mk ((G.app _).app (op ⦋0⦌) sphereMember) = SSet.π₀.mk (pointCell π 1 1)) ∧
      (adjU.unit ≫ θ ≫ adj₂.counit = 𝟙 _ →
        ∀ {o : (D.obj oneLabel).Obj} {u' v' : ((D.obj oneLabel).homSpace o o).Obj}
        (d : (((D.obj oneLabel).homSpace o o).homSpace u' v').Obj)
        (b₀ g₁ : (((D.obj oneLabel).homSpace o o).homSpace v' u').Obj),
        HasRightAdjointArr (isCompleteNFoldSegal_homSpace (hD.2 oneLabel) o o) d g₁ →
        ∀ {p₀ : levelPoint (pinned (diagramCells (model (D ⋙ truncation 2 1)))) 0}
          {kl kb : ((pinned (diagramCells (model (D ⋙ truncation 2 1))) _⦋1⦌) _⦋1⦌) _⦋0⦌},
        imageAt (pinnedι _) kl = (G.app _).app (op ⦋0⦌) lowerMember →
        imageAt (pinnedι _) kb = (G.app _).app (op ⦋0⦌) upperMember →
        imageAt (pinnedι _) p₀ = pointCell π 0 0 →
        markOf (pinnedMark _) p₀ = mapPoint (Bridge.cellsMap 1
          ((toModel (D ⋙ truncation 2 1)).app oneLabel)) (labelMark o) →
        (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
            (op ⦋0⦌) kl = (idleColumn p₀, idleColumn p₀) →
        (squareColumns (pinned (diagramCells (model (D ⋙ truncation 2 1)))) (op ⦋1⦌)).app
            (op ⦋0⦌) kb = (idleColumn p₀, idleColumn p₀) →
        ∀ {U V U' V' : HoPoint ((isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
            oneLabel).isPinned.segal 1)}
          (iu : U ≅ U') (iv : V ≅ V') (x : U' ⟶ V') (y : V' ⟶ U'),
        HoPoint.arrow x = (labelArrow D (appendObj ⦋0⦌ _ d)).map (modelLabels D) →
        HoPoint.arrow y = (labelArrow D (appendObj ⦋0⦌ _ b₀)).map (modelLabels D) →
        HoPoint.arrow (iu.hom ≫ x ≫ iv.inv) = HoArrow.ofEdge kl →
        HoPoint.arrow (iv.hom ≫ y ≫ iu.inv) = HoArrow.ofEdge kb →
        hoCat.homMk g₁ = hoCat.homMk b₀) := by
  obtain ⟨zl, zu, zk, Fr, g, f₀, g₀, hzl, hzu, hzk, hzk', hlv, huv, hfx, hfl, hgl, hgu, hfu, hf₀,
    hg₀⟩ := exists_selectedRows hC h hG hk' hkv ha
  have hkv' : ∀ j : Fin 2,
      columnAt j ((pullback.fst _ _ : (orientedMembers h 1).Pins 1 1 ⟶ _).app (op ⦋0⦌) zk) =
        idleColumn (pinPoint (pointCell π 0 0)) := fun j ↦ hzk'.symm ▸ hkv j
  have hw' := hw.trans (congrArg HoArrow.ofEdge hzk'.symm)
  have hf₀x := hf₀.symm.trans ((congrArg HoArrow.src hw').symm.trans hx₀)
  have hg₀L : edgeOf (pinned (diagramCells (model (D ⋙ truncation 2 1)))) L 0 2 = g₀.edge :=
    (congrArg HoArrow.tgt hw').trans hg₀
  let β := isoOfCell (rowComp h₁.symm h₂.symm hg₀L)
  obtain ⟨i₀, γ, θ, adj₂, hθ, -, hlow, hup, hval, hfix⟩ := exists_selectedFrames hC h hG hv hcut
    hr hd hL hLp adj h₁ h₂ hzl hzu hzk hlv huv hkv' hfl hgl hgu hfu hf₀ hg₀ hfx hfx hf₀x hW₁ hu₁
    hP₁ hP₁b hg₀L (isoOfCell_rowComp_hom h₁.symm h₂.symm hg₀L)
  refine ⟨zl, zu, Fr, g, g₀, hgu, hfu, hfx, β, γ, θ, adj₂, hθ, hzl, hzu, hlv, huv, hfl, hgl,
    ⟨hg₀L, isoOfCell_rowComp_hom h₁.symm h₂.symm hg₀L⟩, hup, hval, hfix,
    fun hone ↦ π₀_mk_sphereMember_of_frames hι (hC := hC) h h₁ h₂ hzl hzu hfl hgl hgu hfu hf₀ hg₀
      hfx hw' hφ hg₀L (isoOfCell_rowComp_hom h₁.symm h₂.symm hg₀L) i₀ γ θ adj₂ hlow hup hone e₀,
    fun hone {o u' v'} d b₀ g₁ hadj {p₀ kl kb} hkl hkb hp₀ hm₀ hcl hcb {U V U' V'} iu iv x y hx hy
      hxl hyb ↦ ?_⟩
  obtain ⟨hd', hb', hdb⟩ := isPure_and_comp_eq_id_of_frames P hD hFc hι (hC := hC) R hR h hkl hkb
    hp₀ hm₀ hcl hcb iu iv x y hx hy hxl hyb ha h₁ h₂ hzl hzu hlv huv hfl hgl hgu hfu hf₀ hg₀ hfx hw'
    hφ hg₀L (isoOfCell_rowComp_hom h₁.symm h₂.symm hg₀L) i₀ γ θ adj₂ hlow hup hone e₀ e₁ i hl
  exact homMk_eq_of_hasRightAdjointArr_of_pure P hD hFc hι rfl _ hadj hd' hb' hdb

end FusionFieldTheory.Extension
