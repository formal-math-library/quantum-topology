/-
The values on the arc of a family restricted along parameters.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.CircleValue.FamilySelection
import Canon.FusionFieldTheory.GradedVect.Proofs.Extension.SelectedSelection
import Canon.FusionFieldTheory.Proofs.Extension.RowHead
import Canon.FusionFieldTheory.Proofs.Extension.RowSection

/-!
# The values along loops

Along a map of parameters the constant families of the selected edges are the constant families
of the parameters downstairs, and at every pin over the head the value of the restricted family on
the arc of the cap is an invertible boundary beside one cell. Two different arrows from a
constant cell closed by a counit to this cell are two different arrows between the restrictions
of the endomorphism and of the composite of the halves.

## Main results

* `FusionFieldTheory.Extension.IsRowValue.exists_head_unitor`: other pins of the head.
* `FusionFieldTheory.Extension.exists_cell_of_comp`: cells read along a composite of targets.
* `FusionFieldTheory.CircleValue.exists_loopValue`: **the value along parameters.**
-/

open CategoryTheory Simplicial Opposite MonoidalClosed Limits Canon.Bordism
open HigherCat hiding cellIndex pinned mapSpace
open HigherCat.Bridge
open CobordismLow
open CobordismLow.DimensionOne (constPower)
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.Local (model)
open CobordismLow.Slices (forgetLast directionSimplices)
open CobordismGeneral.Values (planeCapBoundary)
open FusionFieldTheory.Codiagonal (onLevels shiftLevels colLevels joinIndex lineIndex)
open FusionFieldTheory.Extension
open FusionFieldTheory.RotationSphere
open FusionFieldTheory.TwoDim
open Canon (mapSpace)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

namespace Extension

open SimplexCategory (σ δ const)

section Head

variable {F : Local.Diagram 1} {M : Local.Diagram 2} {W : joinIndex ⋙ F ⟶ onLevels shiftLevels ⋙ M}
  {m : ℕ} {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)} {e e' a : LabelBicat hM m}
  {u u' : levelPoint (pinned (labelCells M m)) 0} {κ : (F.obj (lineIndex m ⦋1⦌)) _⦋0⦌}

/-- **Other pins of the head.** Where both ends of a row are one pin over one cut, a value beside
an invertible boundary at one pin of the head is the same cell beside the boundary at another. -/
theorem IsRowValue.exists_head_unitor (hu : imageAt (pinnedι _) u' = imageAt (pinnedι _) u)
    (hue : markOf (pinnedMark _) u = e.mark) (hue' : markOf (pinnedMark _) u' = e'.mark)
    (hc : cutsAt (const ⦋0⦌ ⦋1⦌ 0) κ = cutsAt (const ⦋0⦌ ⦋1⦌ 1) κ) {R : a ⟶ a}
    {P : e ⟶ a} {v : R ⟶ 𝟙 a} (hV : IsRowValue W u κ (P ◁ v ≫ (ρ_ P).hom))
    (hP : IsInvertible P) {Q : e' ⟶ a} {V : Q ≫ R ⟶ Q} (hV' : IsRowValue W u' κ V) :
    IsInvertible Q ∧ V = Q ◁ v ≫ (ρ_ Q).hom := by
  obtain ⟨H, H', ⟨η⟩, ⟨η'⟩, hH, -⟩ :=
    exists_equivalence_of_pins (hrows := isSegalSpace_cells_row hM m)
      (hcols := isSegalSpace_cells_column hM m) (y := u') (y' := u) hu
      (a := e') (a' := e) hue' hue
  obtain ⟨s, hs⟩ := exists_headChange (W := W) hH
  have hx : startOf R.edge = endOf R.edge := by
    have h₀ := hV.isBoundary.1.column 1
    have h₁ := hV.isBoundary.2.column 1
    have h := h₀.symm.trans h₁
    simpa [degenerateColumn_zero] using h
  have hmid : ∀ {κ₀ κ₁ : (F.obj (lineIndex m ⦋0⦌)) _⦋0⦌}
      {x₀ x₁ : levelPoint (pinned (labelCells M m)) 0} (_ : κ₀ = κ₁) (_ : x₀ = x₁)
      (h : IsBoundary W u κ₀ x₀ P.edge) (h' : IsBoundary W u' κ₀ x₀ Q.edge)
      (k : IsBoundary W u κ₁ x₁ P.edge) (k' : IsBoundary W u' κ₁ x₁ Q.edge),
      s h h' = s k k' := by
    rintro _ _ _ _ rfl rfl h h' k k'
    rfl
  let S := s hV.isBoundary.1 hV'.isBoundary.1
  refine ⟨(IsInvertible.comp ⟨H', ⟨η⟩, ⟨η'⟩⟩ hP).of_iso S, ?_⟩
  have h := hs hV hV'
  rw [← hmid hc hx hV.isBoundary.1 hV'.isBoundary.1 hV.isBoundary.2 hV'.isBoundary.2] at h
  rw [← cancel_epi (S.hom ▷ R), ← cancel_epi (α_ H P R).inv, ← h]
  simp [S, Bicategory.whiskerLeft_comp, ← Bicategory.whisker_exchange_assoc]

end Head

section Composite

/-- Cells moved along equalities of their ends move back. -/
theorem comp_eqToHom_symm {B : Type*} [Category B] {P P' Q Q' : B} (h : P = P') (h' : Q = Q')
    {p : P ⟶ Q} {p' : P' ⟶ Q'} (e : p ≫ eqToHom h' = eqToHom h ≫ p') :
    p' ≫ eqToHom h'.symm = eqToHom h.symm ≫ p := by
  subst h h'
  simpa using e.symm

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hC : IsSymmetricMonoidalComplete C}
  {M M' : Local.Diagram 2} {hM : IsSymmetricMonoidalComplete (Functor.curry.obj M)}
  {hM' : IsSymmetricMonoidalComplete (Functor.curry.obj M')} {F₀ : Local.Diagram 1}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- **Cells along a composite.** A cell to the identity of an image, carried along a map of
targets, is a cell at the image under the composite, with the same values and relations. -/
theorem exists_cell_of_comp (F : C ⟶ Functor.curry.obj M) (ψ : M ⟶ M')
    {G : C ⟶ Functor.curry.obj M'} (hG : F ≫ Functor.curry.map ψ = G)
    {a : LabelBicat hC oneLabel} {l : a ⟶ a}
    (v : (targetMap hC hM F oneLabel).map l ⟶ 𝟙 ((targetMap hC hM F oneLabel).obj a)) :
    let Φ := targetMap hC hM F oneLabel
    let Tm := targetMap hM hM' (Functor.curry.map ψ) oneLabel
    ∃ v' : (targetMap hC hM' G oneLabel).map l ⟶ 𝟙 ((targetMap hC hM' G oneLabel).obj a),
      (∀ (W : joinIndex ⋙ F₀ ⟶ onLevels shiftLevels ⋙ M')
        (u : levelPoint (pinned (labelCells M' 1)) 0) (κ : (F₀.obj (lineIndex 1 ⦋1⦌)) _⦋0⦌)
        {e : LabelBicat hM oneLabel} {P : e ⟶ Φ.obj a}, IsInvertible P →
        IsRowValue W u κ (Tm.map P ◁ (Tm.map₂ v ≫ (Tm.mapId (Φ.obj a)).hom) ≫
          (ρ_ (Tm.map P)).hom) →
        ∃ Q : Tm.obj e ⟶ (targetMap hC hM' G oneLabel).obj a, IsInvertible Q ∧
          IsRowValue W u κ (Q ◁ v' ≫ (ρ_ Q).hom)) ∧
      ∀ {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
        {i : Functor.curry.obj M' ⟶ AR} {s t : AR ⟶ Functor.curry.obj M'} (hs : i ≫ s = 𝟙 _)
        (ht : i ≫ t = 𝟙 _),
        (∀ x : l ⟶ 𝟙 a, HasTwoCells hA hs ht ((targetMap hC hM' G oneLabel).map₂ x ≫
            ((targetMap hC hM' G oneLabel).mapId a).hom) v' ↔
          HasTwoCells hA hs ht (Tm.map₂ (Φ.map₂ x ≫ (Φ.mapId a).hom)) (Tm.map₂ v)) ∧
        ∀ {f : a ⟶ a} (x : f ⟶ 𝟙 a) (y : f ⟶ l),
          HasTwoCells hA hs ht ((targetMap hC hM' G oneLabel).map₂ x ≫
              ((targetMap hC hM' G oneLabel).mapId a).hom)
              ((targetMap hC hM' G oneLabel).map₂ y ≫ v') ↔
            HasTwoCells hA hs ht (Tm.map₂ (Φ.map₂ x ≫ (Φ.mapId a).hom))
              (Tm.map₂ (Φ.map₂ y ≫ v)) := by
  intro Φ Tm
  subst hG
  let Φ' := targetMap hC hM' (F ≫ Functor.curry.map ψ) oneLabel
  let N := targetHomTrans (hC := hC) (hC' := hM) (hC'' := hM') (x := a) (y := a)
    (G := Functor.curry.map ψ) F rfl rfl rfl rfl rfl
    (targetMap_obj_trans F rfl a).symm (targetMap_obj_trans F rfl a).symm
  have hedge : ∀ f : a ⟶ a, Tm.map (Φ.map f) = Φ'.map f := fun f ↦ MarkedArr.ext' <| by
    have e' : pinnedMap (Bridge.cellsMap 1 ((F ≫ Functor.curry.map ψ).app oneLabel)) =
        pinnedMap (Bridge.cellsMap 1 (F.app oneLabel)) ≫
          pinnedMap (Bridge.cellsMap 1 ((Functor.curry.map ψ).app oneLabel)) := by
      rw [Bridge.pinnedMap_comp]
      rfl
    exact (Bridge.mapPoint_comp _ _ _).symm.trans
      (congrArg (fun χ ↦ Bridge.mapPoint χ f.edge) e'.symm)
  have hN : ∀ f : a ⟶ a, N.hom.app f = eqToHom (hedge f) := fun f ↦ by
    simp [N, targetHomTrans]
  have hnat : ∀ {f f' : a ⟶ a} (x : f ⟶ f'),
      Tm.map₂ (Φ.map₂ x) ≫ eqToHom (hedge f') = eqToHom (hedge f) ≫ Φ'.map₂ x := fun x ↦ by
    rw [← hN, ← hN]
    exact N.hom.naturality x
  -- both comparisons at the identity carry the idle comparison to the idle comparison
  have hid : eqToHom (hedge (𝟙 a)) ≫ (Φ'.mapId a).hom =
      Tm.map₂ (Φ.mapId a).hom ≫ (Tm.mapId (Φ.obj a)).hom := by
    let T₁ := targetMarkMap hC hM F oneLabel
    let T₂ := targetMarkMap hM hM' (Functor.curry.map ψ) oneLabel
    let T₃ := targetMarkMap hC hM' (F ≫ Functor.curry.map ψ) oneLabel
    let I := idleIso (𝟙 a) (x := basePoint a) (edgeOf_degenerate _).symm
    have q₁ : (Φ.map (𝟙 a)).edge =
        levelMap (σ (0 : Fin 1)) (Bridge.mapPoint T₁.space (basePoint a)) :=
      (congrArg (Bridge.mapPoint T₁.space) (edgeOf_degenerate (basePoint a)).symm).trans
        (levelMap_mapPoint _ _ _).symm
    have q₂ : (Tm.map (Φ.map (𝟙 a))).edge =
        levelMap (σ (0 : Fin 1))
          (Bridge.mapPoint T₂.space (Bridge.mapPoint T₁.space (basePoint a))) :=
      (congrArg (Bridge.mapPoint T₂.space) q₁).trans (levelMap_mapPoint _ _ _).symm
    have q₃ : (Φ'.map (𝟙 a)).edge =
        levelMap (σ (0 : Fin 1)) (Bridge.mapPoint T₃.space (basePoint a)) :=
      (congrArg (Bridge.mapPoint T₃.space) (edgeOf_degenerate (basePoint a)).symm).trans
        (levelMap_mapPoint _ _ _).symm
    have h₁ : Φ.map₂ I.hom ≫ (Φ.mapId a).hom = (idleIso (Φ.map (𝟙 a)) q₁).hom :=
      map₂_idleIso T₁ (edgeOf_degenerate _).symm
    have h₂ : Tm.map₂ (idleIso (Φ.map (𝟙 a)) q₁).hom ≫ (Tm.mapId (Φ.obj a)).hom =
        (idleIso (Tm.map (Φ.map (𝟙 a))) q₂).hom :=
      map₂_idleIso T₂ q₁
    have h₃ : Φ'.map₂ I.hom ≫ (Φ'.mapId a).hom = (idleIso (Φ'.map (𝟙 a)) q₃).hom :=
      map₂_idleIso T₃ (edgeOf_degenerate _).symm
    have key : ∀ {R R' : Tm.obj (Φ.obj a) ⟶ Tm.obj (Φ.obj a)} (h : R = R')
        {x x' : levelPoint (pinned (labelCells M' 1)) 0}
        (hR : R.edge = levelMap (σ (0 : Fin 1)) x) (hR' : R'.edge = levelMap (σ (0 : Fin 1)) x'),
        x = x' → (idleIso R hR).hom = eqToHom h ≫ (idleIso R' hR').hom := by
      rintro R _ rfl x _ hR hR' rfl
      simp
    refine (Iso.cancel_iso_hom_left (Tm.map₂Iso (Φ.map₂Iso I)) _ _).1 ?_
    refine ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ (Φ'.mapId a).hom) (hnat I.hom))).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (eqToHom (hedge _) ≫ ·) h₃)).trans ?_
    refine (key (hedge (𝟙 a)) q₂ q₃ ((Bridge.mapPoint_comp _ _ _).symm.trans
      (congrArg (fun χ ↦ Bridge.mapPoint χ (basePoint a)) ?_))).symm.trans ?_
    · exact (Bridge.pinnedMap_comp _ _).trans rfl
    refine h₂.symm.trans ?_
    refine (congrArg (fun t ↦ Tm.map₂ t ≫ (Tm.mapId (Φ.obj a)).hom) h₁.symm).trans ?_
    exact (congrArg (· ≫ (Tm.mapId (Φ.obj a)).hom) (PrelaxFunctor.map₂_comp _ _ _)).trans
      (Category.assoc _ _ _)
  let J : ∀ f : a ⟶ a, Φ'.map f ≅ Tm.map (Φ.map f) := fun f ↦ eqToIso (hedge f).symm
  have hJ : ∀ {f f' : a ⟶ a} (x : f ⟶ f'),
      Φ'.map₂ x ≫ (J f').hom = (J f).hom ≫ Tm.map₂ (Φ.map₂ x) := fun {f f'} x ↦
    comp_eqToHom_symm (hedge f) (hedge f') (hnat x)
  -- a cell to the identity is the image of its image
  have hx : ∀ {f : a ⟶ a} (x : f ⟶ 𝟙 a), Φ'.map₂ x ≫ (Φ'.mapId a).hom =
      (J f).hom ≫ Tm.map₂ (Φ.map₂ x ≫ (Φ.mapId a).hom) ≫ (Tm.mapId (Φ.obj a)).hom := fun {f} x ↦ by
    rw [PrelaxFunctor.map₂_comp, Category.assoc, ← hid, reassoc_of% hnat x]
    simp [J]
  have hy : ∀ {f : a ⟶ a} (y : f ⟶ l),
      Φ'.map₂ y ≫ (J l).hom ≫ Tm.map₂ v ≫ (Tm.mapId (Φ.obj a)).hom =
        (J f).hom ≫ Tm.map₂ (Φ.map₂ y ≫ v) ≫ (Tm.mapId (Φ.obj a)).hom := fun {f} y ↦ by
    rw [reassoc_of% hJ y, PrelaxFunctor.map₂_comp, Category.assoc]
  refine ⟨(J l).hom ≫ Tm.map₂ v ≫ (Tm.mapId (Φ.obj a)).hom, fun W u κ {e P} hP hV ↦
    ⟨Tm.map P, isInvertible_targetHom _ rfl rfl hP, ?_⟩,
    fun hs ht ↦ ⟨fun x ↦ ?_, fun {f} x y ↦ ?_⟩⟩
  · refine Eq.mp (congrArg (IsRowValue W u κ) ?_) (IsRowValue.congr_row (hedge l).symm hV)
    simp only [J, eqToIso.hom, Bicategory.whiskerLeft_comp, Category.assoc,
      Bicategory.whiskerLeft_eqToHom]
  · rw [hx, hasTwoCells_comp_iff hs ht (J l),
      hasTwoCells_comp_right_iff hs ht (Tm.mapId (Φ.obj a))]
  · rw [hx, hy, hasTwoCells_comp_iff hs ht (J f),
      hasTwoCells_comp_right_iff hs ht (Tm.mapId (Φ.obj a))]

end Composite

end Extension

namespace CircleValue

open SimplexCategory (σ δ const)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} (hC : IsSymmetricMonoidalComplete C)
  {u : (coherentNat (forgetLast ⋙ curves) (Functor.uncurry.obj C)) _⦋0⦌}
  {g : planeRegular.toDiagram ⟶ model C} {π : pointDiagram ⟶ model C}
  (hcut : planeInclusion ≫ g =
    Functor.whiskerLeft forgetLast planeSlice ≫ forgetColour ≫ strictHom u)
  (s : directionSimplices _⦋0⦌) {S : SSet.{0}}
  {hM : IsSymmetricMonoidalComplete (Functor.curry.obj (model C ⋙ ihom S))}
  {W₀ : joinIndex ⋙ collapsedCurves ⟶ onLevels shiftLevels ⋙ (model C ⋙ ihom S)}
  {h₀ : MonoidalCategoryStruct.tensorUnit SSet.{0} ⟶
    (model C ⋙ ihom S).obj (Local.Index.mk 1 (cellIndex 0 0))}
  (hW : IsStrictBoundary (strictHom u ≫ constPower (model C) S)
    (Functor.whiskerLeft joinIndex collapse ≫ W₀) 1 h₀)
  {u₀ : levelPoint (pinned (diagramCells (model C ⋙ ihom S))) 0}
  (hu₀ : imageAt (pinnedι _) u₀ = headValue h₀ 0)
  {e : LabelBicat hM (1 : ℕ)}
  (hue : markOf (pinnedMark (diagramCells (model C ⋙ ihom S))) u₀ = e.mark)

set_option maxHeartbeats 1000000 in
include hcut hW hu₀ hue in
/-- **The value along parameters.** The halves of a family select along every map of parameters
one cell at the constant families downstairs: at every pin over the head the value of the
restricted family on the arc of the cap is an invertible boundary beside it, and two different
arrows from a constant cell closed by a counit to it are two different arrows to the restriction
of the composite of the halves. -/
theorem exists_loopValue {L : levelPoint (pinned (diagramCells (model C))) 2}
    (hL : mapPoint (pinnedι _) L = boundaryTop ((mapSpace.precomp (planeCapBoundary s)
      (model C)).app (op ⦋0⦌) (mapSpace.ofHom g)))
    (hLp : ∀ i : Fin 2, levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ (![0, 2] i)) L =
      pinPoint (pointCell π 0 0))
    {a b : LabelBicat (Local.isSymmetricMonoidalComplete_curry_model hC) oneLabel}
    {f₁ : a ⟶ b} {f₂ : b ⟶ a} (adj : f₂ ⊣ f₁) {l : a ⟶ a}
    (h₁ : f₁.edge = edgeOf (pinned (diagramCells (model C))) L 0 1)
    (h₂ : f₂.edge = edgeOf (pinned (diagramCells (model C))) L 1 2)
    (hl : l.edge = edgeOf (pinned (diagramCells (model C))) L 0 2) :
    let Φ := targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hM
      (Functor.curry.map (constPower (model C) S)) oneLabel
    ∃ (P : e ⟶ Φ.obj a) (Q : e ⟶ Φ.obj b) (_ : IsInvertible P) (R : Φ.obj a ⟶ Φ.obj b)
      (w : P ≫ R ≅ Q) (u' : Φ.map f₁ ⟶ R) (c₂ : R ≫ Φ.map f₂ ⟶ 𝟙 (Φ.obj a))
      (u'' : R ⟶ Φ.map f₁) (vS : Φ.map l ⟶ 𝟙 (Φ.obj a)),
      u'' = (Φ.mapAdjunction adj).homEquiv₂ c₂ ≫ (λ_ (Φ.map f₁)).hom ∧
      IsRowValue W₀ u₀ ((arcCurve collapse).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)))
        (Bicategory.whiskerLeft (c := Φ.obj a) P vS ≫ (ρ_ P).hom) ∧
      IsRowValue W₀ u₀ (cutsAt (SimplexCategory.δ (2 : Fin 3)) (topCurve collapse s))
        (Bicategory.whiskerLeft (c := Φ.obj b) P u' ≫ w.hom) ∧
      IsRowValue W₀ u₀ (cutsAt (SimplexCategory.δ (0 : Fin 3)) (topCurve collapse s))
        (w.inv ▷ Φ.map f₂ ≫ (α_ P R (Φ.map f₂)).hom ≫
          Bicategory.whiskerLeft (c := Φ.obj a) P c₂ ≫ (ρ_ P).hom) ∧
      ∀ {K : SSet.{0}} (r : K ⟶ S)
        {hK : IsSymmetricMonoidalComplete (Functor.curry.obj (model C ⋙ ihom K))},
        let ΦK := targetMap (Local.isSymmetricMonoidalComplete_curry_model hC) hK
          (Functor.curry.map (constPower (model C) K)) oneLabel
        let Tm := targetMap hM hK
          (Functor.curry.map (Functor.whiskerLeft (model C) (pre r))) oneLabel
        ∃ v : ΦK.map l ⟶ 𝟙 (ΦK.obj a),
          (∀ {u₁ : levelPoint (pinned (diagramCells (model C ⋙ ihom K))) 0}
            {e₁ : LabelBicat hK oneLabel},
            imageAt (pinnedι _) u₁ =
              headValue (h₀ ≫ (Functor.whiskerLeft (model C) (pre r)).app _) 0 →
            markOf (pinnedMark _) u₁ = e₁.mark →
            ∃ Q₁ : e₁ ⟶ ΦK.obj a, IsInvertible Q₁ ∧
              IsRowValue (W₀ ≫ Functor.whiskerLeft _ (Functor.whiskerLeft (model C) (pre r))) u₁
                ((arcCurve collapse).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)))
                (Bicategory.whiskerLeft (c := ΦK.obj a) Q₁ v ≫ (ρ_ Q₁).hom)) ∧
          ∀ {AR : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2} {hA : IsSymmetricMonoidalComplete AR}
            {i : Functor.curry.obj (model C ⋙ ihom K) ⟶ AR}
            {s t : AR ⟶ Functor.curry.obj (model C ⋙ ihom K)} (hs : i ≫ s = 𝟙 _)
            (ht : i ≫ t = 𝟙 _),
            (∀ k : f₁ ⟶ f₁,
              HasTwoCells hA hs ht (ΦK.map₂ ((isoOfCell (rowComp h₁.symm h₂.symm hl.symm)).hom ≫
                  k ▷ f₂ ≫ adj.counit) ≫ (ΦK.mapId a).hom) v ↔
                HasTwoCells hA hs ht (Tm.map₂ (Φ.map₂ k)) (Tm.map₂ (u' ≫ u''))) ∧
            ∀ {f : a ⟶ a} (x : f ⟶ 𝟙 a) (y : f ⟶ l),
              HasTwoCells hA hs ht (ΦK.map₂ x ≫ (ΦK.mapId a).hom) (ΦK.map₂ y ≫ v) ↔
                HasTwoCells hA hs ht (Tm.map₂ (Φ.map₂ x ≫ (Φ.mapId a).hom))
                  (Tm.map₂ (Φ.map₂ y ≫ vS)) := by
  intro Φ
  obtain ⟨P, Q, hP, R, w, u', c₂, u'', v, hu'', hVf, hVg, hVl, hres⟩ :=
    exists_familySelection hC hcut s hW hu₀ hue hL hLp adj h₁ h₂ hl
  refine ⟨P, Q, hP, R, w, u', c₂, u'', v, hu'', hVl, hVf, hVg, fun {K} r {hK} ↦ ?_⟩
  intro ΦK Tm
  let ψ := Functor.whiskerLeft (model C) (pre r)
  obtain ⟨v', hv', hiff⟩ := exists_cell_of_comp (hM' := hK) (F₀ := collapsedCurves)
    (Functor.curry.map (constPower (model C) S)) ψ
    ((Functor.curry.map_comp _ _).symm.trans
      (congrArg Functor.curry.map (constPower_comp_pre (model C) r))) v
  obtain ⟨hV, hsel⟩ := hres r (hK := hK)
  refine ⟨v', fun {u₁ e₁} hu₁ hue₁ ↦ ?_,
    fun hs ht ↦ ⟨fun k ↦ ((hiff hs ht).1 _).trans (hsel hs ht k), (hiff hs ht).2⟩⟩
  obtain ⟨Q₀, hQ₀, hV₀⟩ := hv' _ _ _ hP hV
  have hW' : IsStrictBoundary (strictHom u ≫ constPower (model C) K)
      (Functor.whiskerLeft joinIndex collapse ≫ W₀ ≫ Functor.whiskerLeft _ ψ) 1
      (h₀ ≫ ψ.app _) := by
    have h := hW.map_target ψ
    rwa [Category.assoc, constPower_comp_pre, Category.assoc] at h
  obtain ⟨Q₁, -, -, -, -, -, -, -, V, -, -, hV₁, -⟩ :=
    exists_familyHalves hC hcut s hW' hu₁ hue₁ hL hLp h₁ h₂ hl
  have hend : ∀ i : Fin 2, cutsAt (F := collapsedCurves) (const ⦋0⦌ ⦋1⦌ i)
      ((arcCurve collapse).app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s))) =
      (collapsedCurves.map (emptyLine ⦋0⦌)).app (op ⦋0⦌)
        (((pushout.inr (Rotation.emptyPart (frameType 1 1)).ι (toPointLines emptyLines)).app
          (lineIndex 0 ⦋0⦌)).app (op ⦋0⦌) HigherCat.pointVertex) := fun i ↦
    (congrArg (fun t ↦ t.app (op ⦋0⦌) (topCut.app (op ⦋0⦌) (cornerSquare s)))
      (arcCurve_end collapse _ (fun {T} k ↦ emptyLine_of_constant collapse (pushout.inr _ _)
        pushout.condition k) i)).trans (SSet.const_app_vertex _ _)
  have hu : imageAt (pinnedι _) u₁ = imageAt (pinnedι _) (targetPin ψ (m := 1) u₀) :=
    hu₁.trans ((congrArg (imageAt (targetCells ψ 1)) hu₀).symm.trans
      (imageAt_targetPin ψ u₀).symm)
  have hue₀ : markOf (pinnedMark _) (targetPin ψ (m := 1) u₀) = (Tm.obj e).mark := by
    exact ((targetMarkMap hM hK (Functor.curry.map ψ) oneLabel).markOf_mapPoint u₀).trans
      (congrArg (targetMarkMap hM hK (Functor.curry.map ψ) oneLabel).marks hue)
  obtain ⟨hQ₁, rfl⟩ := hV₀.exists_head_unitor hu hue₀ hue₁ ((hend 0).trans (hend 1).symm) hQ₀ hV₁
  exact ⟨Q₁, hQ₁, hV₁⟩

end CircleValue

end FusionFieldTheory
