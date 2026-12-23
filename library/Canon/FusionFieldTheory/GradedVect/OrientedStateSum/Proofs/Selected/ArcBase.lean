/-
The value of a family on the arc of the cap beside the selected square.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.LoopValues
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedSelection
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectionValues
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedArcConjugates

/-!
# The arc beside the selected square

A family has one cell on the arc of the cap beside an invertible boundary. At a parameter this is
the class of the arrow at the arc up to an isomorphism to the boundary, so a cell of the long edge
which that class inverts is inverted by the cell of the family there. A selection read beside an
invertible boundary is one of the two cells themselves. The two halves of the circle move along
an isomorphism of its middle.

## Main results

* `FusionFieldTheory.Extension.isIso_comp_value`: values at one parameter.
* `FusionFieldTheory.Extension.isIso_targetHom_map_comp`: values of a family at a parameter.
* `FusionFieldTheory.Extension.hasTwoCells_of_selected`: the selection without the boundary.
* `FusionFieldTheory.exists_halves_iso`: halves of a circle at a moved middle.
* `FusionFieldTheory.CircleValue.isIso_map_arcValue`: **the cell at a parameter of the family.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed Limits Canon.Bordism HigherBord
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast directionSimplices)
open CobordismGeneral.Values (planeCapBoundary)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels joinIndex lineIndex)
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

namespace Extension

section Value

variable {F : Local.Diagram 1} {M M' : Local.Diagram 2}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
  {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj M')}
  {κ : (F.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌} {a : LabelBicat hM oneLabel}
  {q : levelPoint (pinned (diagramCells M)) 0}

/-- **Values at one parameter.** A cell into a row which the value at that row inverts, read
through an isomorphism from the identity to the boundary, is inverted by every cell with the same
value beside an invertible boundary. -/
theorem isIso_comp_value {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
    (hq : markOf (pinnedMark (diagramCells M)) q = a.mark)
    (hc : cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ = cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) κ)
    {l Fa P : a ⟶ a} {V : Fa ≫ l ⟶ Fa} (hV : IsRowValue W q κ V) (hP : IsInvertible P)
    {v : l ⟶ 𝟙 a} (hv : IsRowValue W q κ (P ◁ v ≫ (ρ_ P).hom)) (ι : 𝟙 a ≅ Fa) {f : a ⟶ a}
    (w : f ⟶ l) (h : IsIso (w ≫ (λ_ l).inv ≫ ι.hom ▷ l ≫ V)) : IsIso (w ≫ v) := by
  obtain ⟨-, rfl⟩ := hv.exists_head_unitor rfl hq hq hc hP hV
  have e : (λ_ l).inv ≫ ι.hom ▷ l ≫ Fa ◁ v ≫ (ρ_ Fa).hom = v ≫ ι.hom := by
    rw [← Bicategory.whisker_exchange_assoc]
    simp
  rw [e, ← Category.assoc] at h
  exact IsIso.of_isIso_comp_right _ ι.hom

variable {c : M ⟶ M'} {ψ : M' ⟶ M} (hc : c ≫ ψ = 𝟙 M)

set_option backward.isDefEq.respectTransparency false in
/-- **Values of a family at a parameter.** Where evaluation is a retraction of the constants, the
evaluation of a cell of a family on an arc inverts what the value there inverts. -/
theorem isIso_targetHom_map_comp {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M'}
    (hq : markOf (pinnedMark (diagramCells M)) q = a.mark)
    (hκ : cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) κ = cutsAt (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) κ)
    {l Fa : a ⟶ a} {P : (targetMap hM hM' (Functor.curry.map c) oneLabel).obj a ⟶
      (targetMap hM hM' (Functor.curry.map c) oneLabel).obj a}
    (hP : IsInvertible P)
    {v : (targetMap hM hM' (Functor.curry.map c) oneLabel).map l ⟶
      𝟙 ((targetMap hM hM' (Functor.curry.map c) oneLabel).obj a)}
    (hv : IsRowValue W (targetPin c q) κ (P ◁ v ≫ (ρ_ P).hom)) {V : Fa ≫ l ⟶ Fa}
    (hV : IsRowValue (W ≫ Functor.whiskerLeft _ ψ) q κ V) (ι : 𝟙 a ≅ Fa) {f : a ⟶ a}
    (w : f ⟶ l) (h : IsIso (w ≫ (λ_ l).inv ≫ ι.hom ▷ l ≫ V)) :
    IsIso ((targetHom (hC := hM') (hC' := hM) (Functor.curry.map ψ) (targetMap_section_obj hc a)
      (targetMap_section_obj hc a)).map
        ((targetMap hM hM' (Functor.curry.map c) oneLabel).map₂ w ≫ v)) := by
  let E := targetMap_section_obj (hM := hM) (hM' := hM') (m := 1) hc a
  let T := targetHom (hC := hM') (hC' := hM) (Functor.curry.map ψ) E E
  let v₀ : l ⟶ 𝟙 a := eqToHom (targetHom_section_obj hc l).symm ≫ T.map v ≫
    (targetHomId (Functor.curry.map ψ) E).hom
  have hv₀ : IsRowValue (W ≫ Functor.whiskerLeft _ ψ) q κ
      (T.obj P ◁ v₀ ≫ (ρ_ (T.obj P)).hom) := by
    refine Eq.mp (congrArg (IsRowValue _ q κ) ?_) (hv.map_section hc)
    rw [targetHom_map_whiskerLeft_rightUnitor]
    simp only [v₀, T, Bicategory.whiskerLeft_comp, Category.assoc,
      Bicategory.whiskerLeft_eqToHom]
  have := isIso_comp_value hq hκ hV (isInvertible_targetHom _ E E hP) hv₀ ι w h
  have e : T.map ((targetMap hM hM' (Functor.curry.map c) oneLabel).map₂ w ≫ v) =
      eqToHom (targetHom_section_obj hc f) ≫ (w ≫ v₀) ≫
        (targetHomId (Functor.curry.map ψ) E).inv := by
    rw [T.map_comp, targetHom_section_map hc w]
    simp [v₀, T]
  change IsIso (T.map _)
  rw [e]
  infer_instance

end Value

section Selected

variable {Z Z' : Local.Diagram 2} {hZ : IsSymmetricMonoidalComplete (Functor.curry.obj Z)}
  {hZ' : IsSymmetricMonoidalComplete (Functor.curry.obj Z')} (ψ : Z ⟶ Z')
  {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
  {i : Functor.curry.obj Z' ⟶ AR} {s t : AR ⟶ Functor.curry.obj Z'} (hs : i ≫ s = 𝟙 _)
  (ht : i ≫ t = 𝟙 _)

set_option backward.isDefEq.respectTransparency false in
/-- **The selection without the boundary.** Two different arrows from an idle value to the image
of a square followed by a value, read beside an invertible boundary, are two different arrows from
the image of the idle comparison to that of the cell of the square followed by the value. -/
theorem hasTwoCells_of_selected {a : LabelBicat hZ oneLabel} {f g : a ⟶ a} (w : f ⟶ g)
    {x₀ : levelPoint (pinned (diagramCells Z)) 0}
    (hfx₀ : f.edge = levelMap (SimplexCategory.σ (0 : Fin 1)) x₀)
    {k : ((pinned (diagramCells Z) _⦋1⦌) _⦋1⦌) _⦋0⦌} (hk : cellArrowOf hZ w = HoArrow.ofEdge k)
    {v : (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map g ⟶
      𝟙 ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).obj a)}
    {e : LabelBicat hZ' oneLabel} {Q : e ⟶ (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).obj a}
    (hQ : IsInvertible Q)
    (hf : edgeSource (pinned (diagramCells Z') _⦋1⦌)
      (imageAt (pinnedMap (diagramCellsMap ψ)) k) =
        ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map f).edge)
    (hg : edgeTarget (pinned (diagramCells Z') _⦋1⦌)
      (imageAt (pinnedMap (diagramCellsMap ψ)) k) =
        ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map g).edge)
    (hfx : ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map f).edge =
      levelMap (SimplexCategory.σ (0 : Fin 1))
        (mapPoint (pinnedMap (diagramCellsMap ψ)) x₀))
    (h : HasTwoCells hA hs ht
      (Bicategory.whiskerLeft Q (g := (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map f)
        (h := 𝟙 ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).obj a))
          (idleIso ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map f) hfx).hom ≫
            (ρ_ Q).hom)
      (Bicategory.whiskerLeft Q (g := (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map f)
        (h := (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map g)
          (HoPoint.edgeHom (p := ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map f).point)
            (q := ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map g).point)
            (imageAt (pinnedMap (diagramCellsMap ψ)) k) hf hg :
              (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map f ⟶
                (targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map g) ≫
        Q ◁ v ≫ (ρ_ Q).hom)) :
    HasTwoCells hA hs ht
      ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map₂ (idleIso f hfx₀).hom ≫
        ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).mapId a).hom)
      ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map₂ w ≫ v) := by
  rw [edgeHom_imageAt_eq_map₂ ψ w hk hf hg, ← Bicategory.whiskerLeft_comp_assoc,
    hasTwoCells_comp_right_iff hs ht, hasTwoCells_whiskerLeft_iff hs ht hQ] at h
  rwa [show (idleIso ((targetMap hZ hZ' (Functor.curry.map ψ) oneLabel).map f) hfx).hom = _ from
    (map₂_idleIso (targetMarkMap hZ hZ' (Functor.curry.map ψ) oneLabel) hfx₀).symm] at h

end Selected

end Extension

section Halves

open CategoryTheory.Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  (F : B ⥤ᵖ B') {a b : B} {p q : B'} (e₀ : Bicategory.Equivalence (F.obj a) p)
  (e₁ : Bicategory.Equivalence (F.obj b) q) {c X X' : p ⟶ q} {d : q ⟶ p} {f R : a ⟶ b}
  {g : b ⟶ a}

/-- **Halves at a moved middle.** Cells over conjugates of two halves of a circle are, along an
isomorphism of its middle, over conjugates of the halves moved along it. -/
theorem exists_halves_iso (j₁ : F.map f ≅ (e₀.hom ≫ c) ≫ e₁.inv)
    (j₂ : F.map g ≅ e₁.hom ≫ d ≫ e₀.inv) {cf : f ⟶ R} {cg : R ≫ g ⟶ 𝟙 a}
    (m₀ : F.map R ≅ (e₀.hom ≫ X) ≫ e₁.inv) (i : X ≅ X') {K : c ⟶ X} {δ : X ≫ d ⟶ 𝟙 p}
    (hf : F.map₂ cf ≫ m₀.hom = j₁.hom ≫ (e₀.hom ◁ K) ▷ e₁.inv)
    (hg : F.map₂ cg ≫ (F.mapId a).hom ≫ e₀.unit.hom ≫ e₀.hom ◁ (λ_ e₀.inv).inv =
      (conjugateMapCompIso F e₀ e₁ m₀ j₂).hom ≫ e₀.hom ◁ (δ ▷ e₀.inv))
    {v₁ : c ⟶ X'} {δ' : X' ≫ d ⟶ 𝟙 p} (hv₁ : v₁ = K ≫ i.hom) (hδ : δ' = i.inv ▷ d ≫ δ) :
    ∃ m : F.map R ≅ (e₀.hom ≫ X') ≫ e₁.inv,
      F.map₂ cf ≫ m.hom = j₁.hom ≫ (e₀.hom ◁ v₁) ▷ e₁.inv ∧
      F.map₂ cg ≫ (F.mapId a).hom ≫ e₀.unit.hom ≫ e₀.hom ◁ (λ_ e₀.inv).inv =
        (conjugateMapCompIso F e₀ e₁ m j₂).hom ≫ e₀.hom ◁ (δ' ▷ e₀.inv) := by
  refine ⟨m₀ ≪≫ whiskerRightIso (whiskerLeftIso e₀.hom i) e₁.inv, ?_, ?_⟩
  · simp [hv₁, reassoc_of% hf]
  · subst hδ
    rw [hg]
    simp only [conjugateMapCompIso, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc, comp_whiskerRight, ← whisker_exchange_assoc]
    rw [reassoc_of% (conjugateCompIso_hom_naturality e₀ e₁ i.hom)]
    simp

end Halves

namespace CircleValue

open FusionFieldTheory.Extension

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
  (s : directionSimplices _⦋0⦌) {S : SSet.{0}}
  {hMS : IsSymmetricMonoidalComplete (Functor.curry.obj (model C ⋙ ihom S))}

set_option backward.isDefEq.respectTransparency false in
include hcut in
/-- **The cell at a parameter of the family.** Where a cell of the long edge is inverted by the
classes of the arrows at the square of the cap of the member at a parameter, it is inverted there
by the cell of the family on the arc. -/
theorem isIso_map_arcValue {L : levelPoint (pinned (diagramCells (model C))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
      (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0))
    {W : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ (model C ⋙ ihom S)} (p : S _⦋0⦌)
    {a : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {q : levelPoint (pinned (diagramCells (model C))) 0}
    (hq : markOf (pinnedMark (diagramCells (model C))) q = a.mark)
    {d : ((pinned (diagramCells (model C)) _⦋1⦌) _⦋0⦌) _⦋0⦌} {Fa : a ⟶ a} (hFa : Fa.edge = d)
    {Φ : (closedArcs : SSet.{0}) ⟶ arrowsInto (pinned (diagramCells (model C)) _⦋1⦌) d}
    (hΦ : (Φ ≫ hoPullback.snd _ _) ≫
        ((pinnedι (diagramCells (model C))).app (op ⦋1⦌)).app (op ⦋0⦌) =
      closedArcs.ι ≫ (strictHom u).app (Local.Index.mk 1 (cellIndex 1 0)))
    (hΦp : (Φ ≫ hoPullback.snd _ _) ≫ squareColumns (pinned (diagramCells (model C))) (op ⦋0⦌) =
      SSet.const (pinPoint (pointCell π 0 0), pinPoint (pointCell π 0 0)))
    (hcls : ∀ t : (closedArcs : SSet.{0}) _⦋0⦌, ∃ l : a ⟶ a,
      l.edge = (Φ ≫ hoPullback.snd _ _).app _ t ∧
      ∃ V : Fa ≫ l ⟶ Fa,
        IsRowValue (W ≫ Functor.whiskerLeft (onLevels shiftLevels) (powerAt p (model C))) q
          ((arcCurve collapse).app _ t) V ∧
        ∀ r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌) l.edge d) _⦋0⦌,
          (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d l.edge).app _ r = Φ.app _ t →
          ∀ v : l ⟶ Fa, HoPoint.arrow v = ⟨l.edge, d, SSet.π₀.mk r⟩ →
            ∃ ι : 𝟙 a ≅ Fa,
              v = (Bicategory.leftUnitor l).inv ≫ Bicategory.whiskerRight ι.hom l ≫ V)
    {long : a ⟶ a} (hl : long.edge = edgeOf (pinned (diagramCells (model C))) L 0 2)
    {v : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
        (Functor.curry.map (constPower (model C) S)) oneLabel).map long ⟶
      𝟙 ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
        (Functor.curry.map (constPower (model C) S)) oneLabel).obj a)}
    {P : (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
        (Functor.curry.map (constPower (model C) S)) oneLabel).obj a ⟶
      (targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
        (Functor.curry.map (constPower (model C) S)) oneLabel).obj a}
    (hP : IsInvertible P)
    (hv : IsRowValue W (targetPin (constPower (model C) S) (m := 1) q)
      ((arcCurve collapse).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)))
      (P ◁ v ≫ (ρ_ P).hom))
    {f : a ⟶ a} (w : f ⟶ long)
    {x : levelPoint (pinned (diagramCells (model C))) 1} (hx : f.edge = x)
    {wk : (isMarked_pinned
      (isSegalSpace_cells_row (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
      (isSegalSpace_cells_column
        (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))).isPinned.Cell x
        (edgeOf (pinned (diagramCells (model C))) L 0 2)}
    (hw : HoPoint.arrow (show f.point ⟶ long.point from w) = HoPoint.arrow wk)
    (hiso : ∀ r : (HigherCat.mapSpace (pinned (diagramCells (model C)) _⦋1⦌)
        (edgeOf (pinned (diagramCells (model C))) L 0 2) d) _⦋0⦌,
      (sourceIncl (pinned (diagramCells (model C)) _⦋1⦌) d _).app (op ⦋0⦌) r =
          Φ.app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)) →
      ∀ v : (⟨edgeOf (pinned (diagramCells (model C))) L 0 2⟩ : HoPoint
          ((isMarked_pinned (isSegalSpace_cells_row
            (Local.isSymmetricMonoidalComplete_curry_model hC) (1 : ℕ))
            (isSegalSpace_cells_column (Local.isSymmetricMonoidalComplete_curry_model hC)
              (1 : ℕ))).isPinned.segal 1)) ⟶ ⟨d⟩,
        HoPoint.arrow v =
            ⟨edgeOf (pinned (diagramCells (model C))) L 0 2, d, SSet.π₀.mk r⟩ →
          IsIso (wk ≫ v)) :
    IsIso ((targetHom (hC := hMS) (hC' := Local.isSymmetricMonoidalComplete_curry_model hC)
      (Functor.curry.map (powerAt p (model C))) (targetMap_section_obj (constPower_powerAt p) a)
      (targetMap_section_obj (constPower_powerAt p) a)).map
        ((targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hMS
          (Functor.curry.map (constPower (model C) S)) oneLabel).map₂ w ≫ v)) := by
  let t := topCut.app (op ⦋0⦌) (cornerSquare s)
  obtain ⟨⟨le, hls, hlt⟩, hle, V, hV, hclass⟩ := hcls t
  have hτ : (Φ ≫ hoPullback.snd _ _).app (op ⦋0⦌) t =
      edgeOf (pinned (diagramCells (model C))) L 0 2 :=
    TwoDim.arcEdge_topCut hcut s hL hLp (Φ ≫ hoPullback.snd _ _) hΦ hΦp
  obtain ⟨ge, hgs, hgt⟩ := long
  obtain ⟨de, hds, hdt⟩ := Fa
  dsimp only at hle hl hFa
  have hle' := hle.trans hτ
  subst hle' hl hFa hx
  obtain ⟨r, hr⟩ := exists_sourceIncl_eq (Φ.app (op ⦋0⦌) t) hτ
  obtain ⟨z, hz⟩ := HoPoint.exists_arrow_eq
    (hZ := (isMarked_label (Local.isSymmetricMonoidalComplete_curry_model hC)
      oneLabel).isPinned.segal 1)
    ⟨_, _, SSet.π₀.mk r⟩ (p := ⟨edgeOf (pinned (diagramCells (model C))) L 0 2⟩) (q := ⟨de⟩)
    rfl rfl
  obtain ⟨ι, hι⟩ := hclass r hr z hz
  obtain rfl := HoPoint.arrow_injective hw
  have hend : ∀ i : Fin 2, cutsAt (F := collapsedCurves) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
      ((arcCurve collapse).app (op ⦋0⦌) t) =
      (collapsedCurves.map (emptyLine ⦋0⦌)).app (op ⦋0⦌)
        (((pushout.inr (Rotation.emptyPart (frameType 1 1)).ι (toPointLines emptyLines)).app
          (lineIndex 0 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) := fun i ↦
    (congrArg (fun τ ↦ τ.app (op ⦋0⦌) t)
      (arcCurve_end collapse _ (fun {T} k ↦ emptyLine_of_constant collapse (pushout.inr _ _)
        pushout.condition k) i)).trans (SSet.const_app_vertex _ _)
  have h := hiso r hr z hz
  have hwz : IsIso (w ≫ (show (⟨_, hgs, hgt⟩ : a ⟶ a) ⟶ ⟨de, hds, hdt⟩ from z)) :=
    (isoOfCell (f := f) (g := ⟨de, hds, hdt⟩) (@asIso _ _ _ _ _ h)).isIso_hom
  rw [hι] at hwz
  exact isIso_targetHom_map_comp (constPower_powerAt p) hq ((hend 0).trans (hend 1).symm) hP hv
    hV ι w hwz

end CircleValue

end FusionFieldTheory
