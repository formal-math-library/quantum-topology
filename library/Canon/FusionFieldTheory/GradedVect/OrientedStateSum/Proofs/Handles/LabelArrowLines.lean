/-
Morphisms of labels as lines with ends at units.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LabelLines
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LabelBirths
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LabelPairs
import Canon.Lemmas.HigherCat.ComponentCategory
import Canon.Lemmas.HigherCat.EvaluationInvertible
import Canon.Lemmas.HigherCat.InvertibleGammaLine
import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.PathArrow
import Canon.Lemmas.HigherFusion.GappedBoundary.ArrowIsoClass

/-!
# Morphisms of labels as lines

The labels of `m` circles map to the lines with ends at units, naturally in the change of label.
So an arrow of labels gives a line of length one with its ends at the two labels, whose component
depends only on the morphism of the homotopy category, and a composite of morphisms gives a line of
length two with these three faces.  Where the value at zero circles is contractible every line of
length one is, up to a path, the line of an arrow.

## Main results

* `FusionFieldTheory.Handles.labelLines`: labels as lines, with `labelHubMap_comp_labelLines`.
* `FusionFieldTheory.Handles.π₀_mk_arrowLine_congr`: **equal morphisms give one component.**
* `FusionFieldTheory.Handles.exists_line_of_comp`: **composites as lines of length two.**
* `FusionFieldTheory.Handles.exists_arrowLine`: **every line is the line of an arrow.**
* `FusionFieldTheory.Handles.exists_arrowLine_of_ends`: the same with given ends.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd toUnit)
open FusionFieldTheory.CosliceTwo (lineLevel lineHom)

noncomputable section

namespace FusionFieldTheory.Handles

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2)

/-- The lines with ends at the units of a functor out of `Γ`, at a label. -/
abbrev unitRelHom (m : ℕ) : NUpleSimplicialSpace.{0} 1 :=
  relHom (n := 1) (C.map (SegalGamma.unitHom (m : ℕ)))

/-- A change of label commutes with the units. -/
theorem unitRelHom_comp {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)) :
    C.map (SegalGamma.unitHom (m : ℕ)) ≫ C.map f =
      𝟙 _ ≫ C.map (SegalGamma.unitHom (m' : ℕ)) := by
  rw [Category.id_comp, ← Functor.map_comp,
    SegalGamma.hom_zero_ext (SegalGamma.unitHom (m : ℕ) ≫ f) (SegalGamma.unitHom (m' : ℕ))]

variable {C} (e : (C.obj (0 : ℕ)).Obj)

/-- **Labels as lines with ends at units.** -/
def labelLines (m : ℕ) :
    homSpace (n := 0 + 1) (C.obj (m : SegalGamma)) (gammaBase C e (m : SegalGamma))
      (gammaBase C e (m : SegalGamma)) ⟶ unitRelHom C m :=
  hoPullbackFunctor.map (𝟙 _) (lift ((C.obj (0 : ℕ)).objPoint e) ((C.obj (0 : ℕ)).objPoint e))
    (𝟙 _) (by simp [ends])
    (by ext : 1 <;> simp [objPoint_comp_curryMap, gammaBase])

/-- **Labels as lines follow a change of label.** -/
theorem labelHubMap_comp_labelLines {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)) :
    labelHubMap (j := 0 + 1) e f ≫ labelLines e m' =
      labelLines e m ≫ relHomMap (𝟙 _) (C.map f) (unitRelHom_comp C f) := by
  unfold labelLines relHomMap labelHubMap homSpaceMapOfEq
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
    (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  apply hoPullbackFunctor.map_congr
  · simp
  · simp [curryMap_id]
  · simp

variable {m : ℕ}
  {x y z : (homSpace (n := 0 + 1) (C.obj (m : SegalGamma)) (gammaBase C e (m : SegalGamma))
    (gammaBase C e (m : SegalGamma))).Obj}

/-- The spaces of labels, with their dimension explicit. -/
abbrev labelHub (e : (C.obj (0 : ℕ)).Obj) (m : ℕ) : NUpleSimplicialSpace.{0} (0 + 1) :=
  homSpace (n := 0 + 1) (C.obj (m : SegalGamma)) (gammaBase C e (m : SegalGamma))
    (gammaBase C e (m : SegalGamma))

/-- The change of label on the spaces of labels, with its dimension explicit. -/
abbrev labelChange (e : (C.obj (0 : ℕ)).Obj) {m m' : ℕ}
    (p : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)) : labelHub e m ⟶ labelHub e m' :=
  labelHubMap (j := 0 + 1) e p

/-- The line of length zero of a label. -/
def objLine (x : (labelHub e m).Obj) : ((unitRelHom C m).obj (op (lineLevel ⦋0⦌))) _⦋0⦌ :=
  ((labelLines e m).app (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) ((labelHub e m).objZero x)

/-- **The line of length one of an arrow of labels.** -/
def arrowLine (f : ((labelHub e m).homSpace x y).Obj) :
    ((unitRelHom C m).obj (op (lineLevel ⦋1⦌))) _⦋0⦌ :=
  ((labelLines e m).app (op (lineLevel ⦋1⦌))).app (op ⦋0⦌)
    ((homSpaceFst (labelHub e m) x y (zeroIndex 0)).app (op ⦋0⦌) f)

/-- Labels as lines commute with the maps of lengths. -/
theorem map_labelLines_app {a b : SimplexCategory} (c : a ⟶ b)
    (s : ((labelHub e m).obj (op (lineLevel b))) _⦋0⦌) :
    ((unitRelHom C m).map (lineHom c).op).app (op ⦋0⦌)
        (((labelLines e m).app (op (lineLevel b))).app (op ⦋0⦌) s) =
      ((labelLines e m).app (op (lineLevel a))).app (op ⦋0⦌)
        (((labelHub e m).map (lineHom c).op).app (op ⦋0⦌) s) :=
  (congrArg (fun φ ↦ φ.app (op ⦋0⦌) s) ((labelLines e m).naturality (lineHom c).op)).symm

/-- Points in one component go to lines in one component. -/
theorem π₀_mk_labelLines_app {a : SimplexCategory}
    {s t : ((labelHub e m).obj (op (lineLevel a))) _⦋0⦌} (h : SSet.π₀.mk s = SSet.π₀.mk t) :
    SSet.π₀.mk (((labelLines e m).app (op (lineLevel a))).app (op ⦋0⦌) s) =
      SSet.π₀.mk (((labelLines e m).app (op (lineLevel a))).app (op ⦋0⦌) t) :=
  Bridge.π₀_mk_app_eq _ h

/-- **The first end is the source.** -/
theorem π₀_mk_source_arrowLine (f : ((labelHub e m).homSpace x y).Obj) :
    SSet.π₀.mk (((unitRelHom C m).map
        (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op).app (op ⦋0⦌) (arrowLine e f)) =
      SSet.π₀.mk (objLine e x) := by
  rw [arrowLine, map_labelLines_app]
  exact π₀_mk_labelLines_app e (π₀_mk_source_homSpaceFst (labelHub e m) x y (zeroIndex 0) f)

/-- **The second end is the target.** -/
theorem π₀_mk_target_arrowLine (f : ((labelHub e m).homSpace x y).Obj) :
    SSet.π₀.mk (((unitRelHom C m).map
        (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op).app (op ⦋0⦌) (arrowLine e f)) =
      SSet.π₀.mk (objLine e y) := by
  rw [arrowLine, map_labelLines_app]
  exact π₀_mk_labelLines_app e (π₀_mk_target_homSpaceFst (labelHub e m) x y (zeroIndex 0) f)

/-- **The line of an identity is degenerate.** -/
theorem arrowLine_idHom :
    arrowLine e ((labelHub e m).idHom x) =
      ((unitRelHom C m).map (lineHom (SimplexCategory.σ (0 : Fin 1))).op).app (op ⦋0⦌)
        (objLine e x) := by
  refine Eq.trans ?_ (map_labelLines_app e (SimplexCategory.σ (0 : Fin 1))
    ((labelHub e m).objZero x)).symm
  exact congrArg (((labelLines e m).app (op (lineLevel ⦋1⦌))).app (op ⦋0⦌))
    (homSpaceFst_idHom (labelHub e m) x)

variable (hC : IsCompleteNFoldSegal (C.obj (m : SegalGamma)))

include hC in
/-- The labels form a Segal space. -/
theorem isSegalSpace_labelHub : IsSegalSpace (labelHub e m).zeroSlice :=
  isSegalSpace_zeroSlice_of_isNFoldSegal (hC.1.homSpace _ _)

include hC in
/-- **Equal morphisms give lines in one component.** -/
theorem π₀_mk_arrowLine_congr {f g : ((labelHub e m).homSpace x y).Obj}
    (h : hoCat.homMk f = hoCat.homMk g) :
    SSet.π₀.mk (arrowLine e f) = SSet.π₀.mk (arrowLine e g) :=
  π₀_mk_labelLines_app e (Bridge.π₀_mk_app_eq (homSpaceFst (labelHub e m) x y (zeroIndex 0))
    (hoCat.π₀_mk_eq_of_homMk_eq (isSegalSpace_labelHub e hC) h))

include hC in
/-- **A composite gives a line of length two with the three faces.** -/
theorem exists_line_of_comp (f : ((labelHub e m).homSpace x y).Obj)
    (g : ((labelHub e m).homSpace y z).Obj) (h : ((labelHub e m).homSpace x z).Obj)
    (w : hoCat.homMk f ≫ hoCat.homMk g = hoCat.homMk h) :
    ∃ T : ((unitRelHom C m).obj (op (lineLevel ⦋2⦌))) _⦋0⦌,
      SSet.π₀.mk (((unitRelHom C m).map (lineHom (SimplexCategory.δ 2)).op).app (op ⦋0⦌) T) =
          SSet.π₀.mk (arrowLine e f) ∧
      SSet.π₀.mk (((unitRelHom C m).map (lineHom (SimplexCategory.δ 0)).op).app (op ⦋0⦌) T) =
          SSet.π₀.mk (arrowLine e g) ∧
      SSet.π₀.mk (((unitRelHom C m).map (lineHom (SimplexCategory.δ 1)).op).app (op ⦋0⦌) T) =
          SSet.π₀.mk (arrowLine e h) := by
  obtain ⟨t, hf, hg, hh⟩ :=
    (GammaLine.homMk_comp_eq_iff (isSegalSpace_labelHub e hC) f g h).1 w
  let H := labelHub e m
  refine ⟨((labelLines e m).app (op (lineLevel ⦋2⦌))).app (op ⦋0⦌)
    ((compSpaceFst H x y z (zeroIndex 0)).app (op ⦋0⦌) t), ?_, ?_, ?_⟩ <;>
    rw [map_labelLines_app] <;> refine π₀_mk_labelLines_app e ?_
  · exact (congrArg SSet.π₀.mk (congrArg (fun φ ↦ φ.app (op ⦋0⦌) t)
      (compFirst_comp_homSpaceFst H x y z (zeroIndex 0))).symm).trans
        (Bridge.π₀_mk_app_eq (homSpaceFst H x y (zeroIndex 0)) hf)
  · exact (congrArg SSet.π₀.mk (congrArg (fun φ ↦ φ.app (op ⦋0⦌) t)
      (compSecond_comp_homSpaceFst H x y z (zeroIndex 0))).symm).trans
        (Bridge.π₀_mk_app_eq (homSpaceFst H y z (zeroIndex 0)) hg)
  · exact (congrArg SSet.π₀.mk (congrArg (fun φ ↦ φ.app (op ⦋0⦌) t)
      (compComposite_comp_homSpaceFst H x y z (zeroIndex 0))).symm).trans
        (Bridge.π₀_mk_app_eq (homSpaceFst H x z (zeroIndex 0)) hh)

/-- Labels as lines keep the cells. -/
theorem labelLines_app_comp_fst (L : Fin 1 → SimplexCategory) :
    (labelLines e m).app (op L) ≫ hoPullback.fst ((C.obj (m : SegalGamma)).ends.app (op L))
      (((curryMap (C.map (SegalGamma.unitHom (m : ℕ)))).app (op ⦋0⦌) ⊗ₘ
        (curryMap (C.map (SegalGamma.unitHom (m : ℕ)))).app (op ⦋0⦌)).app (op L)) =
      homSpaceFst (m := 1) (C.obj (m : SegalGamma)) (gammaBase C e (m : SegalGamma))
        (gammaBase C e (m : SegalGamma)) L := by
  dsimp only [labelLines, hoPullbackFunctor.map, homSpaceFst]
  exact (hoPullback.map_fst _ _ _ _ _).trans (Category.comp_id _)

/-- The cell of a line. -/
abbrev unitLineCell {a : SimplexCategory} (ℓ : ((unitRelHom C m).obj (op (lineLevel a))) _⦋0⦌) :
    ((C.obj (m : SegalGamma)).obj (op ((consFunctor 1).obj (⦋1⦌, lineLevel a)))) _⦋0⦌ :=
  ((hoPullback.fst ((C.obj (m : SegalGamma)).ends.app (op (lineLevel a)))
      (((curryMap (C.map (SegalGamma.unitHom (m : ℕ)))).app (op ⦋0⦌) ⊗ₘ
        (curryMap (C.map (SegalGamma.unitHom (m : ℕ)))).app (op ⦋0⦌)).app
          (op (lineLevel a)))).app (op ⦋0⦌) ℓ :)

/-- The cell of the line of an arrow is the cell of the arrow. -/
theorem unitLineCell_arrowLine (f : ((labelHub e m).homSpace x y).Obj) :
    unitLineCell (arrowLine e f) =
      (homSpaceFst (m := 1) (C.obj (m : SegalGamma)) (gammaBase C e (m : SegalGamma))
        (gammaBase C e (m : SegalGamma)) (lineLevel ⦋1⦌)).app (op ⦋0⦌)
          ((homSpaceFst (labelHub e m) x y (zeroIndex 0)).app (op ⦋0⦌) f) :=
  congrArg (fun φ ↦ φ.app (op ⦋0⦌) ((homSpaceFst (labelHub e m) x y (zeroIndex 0)).app (op ⦋0⦌) f))
    (labelLines_app_comp_fst e (m := m) (lineLevel ⦋1⦌))

/-- The square of a line of length one. -/
abbrev lineSquare (ℓ : ((unitRelHom C m).obj (op (lineLevel ⦋1⦌))) _⦋0⦌) :
    ((((C.obj (m : SegalGamma)).cells 1).obj (op ⦋1⦌)).obj (op ⦋1⦌)) _⦋0⦌ :=
  ((Dualizable.placeInv (C.obj (m : SegalGamma)) (op ⦋1⦌)).app (op ⦋1⦌)).app (op ⦋0⦌)
    (unitLineCell ℓ)

/-- **The line of an arrow lies over its square.** -/
theorem lineSquare_arrowLine (f : ((labelHub e m).homSpace x y).Obj) :
    lineSquare (arrowLine e f) =
      arrowSquare (n := 0) (X := C.obj (m : SegalGamma)) (a := gammaBase C e (m : SegalGamma))
        (b := gammaBase C e (m : SegalGamma)) (x := x) (y := y) f :=
  congrArg (fun u ↦ ((Dualizable.placeInv (C.obj (m : SegalGamma)) (op ⦋1⦌)).app
    (op ⦋1⦌)).app (op ⦋0⦌) u) (unitLineCell_arrowLine e f)

/-- **The line of the image of an arrow under a change of label.** -/
theorem arrowLine_map {m' : ℕ} (p : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ))
    (f : ((labelHub e m).homSpace x y).Obj) :
    arrowLine e (objMap (homSpaceMap (n := 0) (labelChange e p) x y) f) =
      ((relHomMap (𝟙 _) (C.map p) (unitRelHom_comp C p)).app (op (lineLevel ⦋1⦌))).app (op ⦋0⦌)
        (arrowLine e f) := by
  have hfst : (homSpaceMap (n := 0) (labelChange e p) x y).app (op (zeroIndex 0)) ≫
      homSpaceFst (labelHub e m') _ _ (zeroIndex 0) =
        homSpaceFst (labelHub e m) x y (zeroIndex 0) ≫
          (labelChange e p).app (op (lineLevel ⦋1⦌)) := by
    dsimp only [homSpaceMap, hoPullbackFunctor.map, homSpaceFst]
    exact hoPullback.map_fst _ _ _ _ _
  exact (congrArg (((labelLines e m').app (op (lineLevel ⦋1⦌))).app (op ⦋0⦌))
    (congrArg (fun φ ↦ φ.app (op ⦋0⦌) f) hfst)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (NatTrans.congr_app (labelHubMap_comp_labelLines e p) (op (lineLevel ⦋1⦌))) (op ⦋0⦌)) _)

include hC in
/-- **Labels as lines are weakly equivalent** where the value at zero circles has contractible
levels. -/
theorem isWeakEquivalence_labelLines_app (hA : IsSymmetricMonoidal C)
    (h0 : IsCompleteNFoldSegal (C.obj (0 : ℕ))) (a : SimplexCategory) :
    IsWeakEquivalence ((labelLines e m).app (op (lineLevel a))) := by
  let U : NUpleSimplicialSpace.{0} (1 + 1) := C.obj (0 : ℕ)
  let X : NUpleSimplicialSpace.{0} (1 + 1) := C.obj (m : SegalGamma)
  let K : (Fin 1 → SimplexCategory)ᵒᵖ := op (lineLevel a)
  have kX : ∀ M, SSet.KanComplex (X.obj M) := fun M ↦
    hC.1.1.kanComplex_obj (Fin.last _) M.unop
  have kU : ∀ M, SSet.KanComplex (U.obj M) := fun M ↦
    h0.1.1.kanComplex_obj (Fin.last _) M.unop
  have : SSet.KanComplex ((X.curry _⦋1⦌).obj K) := kX _
  have : SSet.KanComplex ((X.curry _⦋0⦌).obj K) := kX _
  have : SSet.KanComplex ((U.curry _⦋0⦌).obj K) := kU _
  have : SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : SSet.KanComplex ((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).obj K) :=
    kanComplex_tensor ((U.curry _⦋0⦌).obj K) ((U.curry _⦋0⦌).obj K)
  have : SSet.KanComplex (((Functor.const (Fin 1 → SimplexCategory)ᵒᵖ).obj Δ[0]).obj K) :=
    kanComplex_of_isTerminal SSet.stdSimplex.isTerminalObj₀
  have idW : ∀ T : SSet.{0}, IsWeakEquivalence (𝟙 T) := fun T ↦
    isWeakEquivalence_of_isIso _
  have : SSet.KanComplex ((U.curry _⦋0⦌).obj K ⊗ (U.curry _⦋0⦌).obj K) :=
    kanComplex_tensor _ _
  have hU : IsWeakEquivalence (toUnit ((U.curry _⦋0⦌).obj K)) :=
    hA.isWeakEquivalence_toUnit_obj_zero _
  have h₂ : IsWeakEquivalence (toUnit ((U.curry _⦋0⦌).obj K ⊗ (U.curry _⦋0⦌).obj K)) := by
    rw [CartesianMonoidalCategory.toUnit_unique (toUnit _)
      ((toUnit _ ⊗ₘ toUnit _) ≫ (λ_ (𝟙_ SSet.{0})).hom)]
    exact (isWeakEquivalence_tensorHom_of_kanComplex hU hU).comp
      (isWeakEquivalence_of_isIso _)
  have h₁ : IsWeakEquivalence (toUnit (Δ[0] : SSet.{0})) := by
    have : IsIso (toUnit (Δ[0] : SSet.{0})) :=
      Limits.isIso_of_isTerminal SSet.stdSimplex.isTerminalObj₀
        CartesianMonoidalCategory.isTerminalTensorUnit _
    exact isWeakEquivalence_of_isIso _
  dsimp only [labelLines, hoPullbackFunctor.map]
  refine isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (idW _)
    (h₂.of_comp_right ?_) (idW _) _ _
  exact (congrArg IsWeakEquivalence
    (CartesianMonoidalCategory.toUnit_unique _ (toUnit _))).mpr h₁

include hC in
/-- **Every line is, up to a path, the line of an arrow**, where the value at zero circles has
contractible levels. -/
theorem exists_arrowLine (hA : IsSymmetricMonoidal C)
    (h0 : IsCompleteNFoldSegal (C.obj (0 : ℕ)))
    (ℓ : ((unitRelHom C m).obj (op (lineLevel ⦋1⦌))) _⦋0⦌) :
    ∃ (x y : (labelHub e m).Obj) (f : ((labelHub e m).homSpace x y).Obj),
      SSet.π₀.mk (arrowLine e f) = SSet.π₀.mk ℓ := by
  have hw := isWeakEquivalence_labelLines_app e hC hA h0 ⦋1⦌
  obtain ⟨c, hc⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk ℓ)
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective c
  let Y : SimplicialObject SSet.{0} := zeroSlice (n := 0) (labelHub e m)
  let s' : (Y _⦋1⦌) _⦋0⦌ := s
  obtain ⟨x, hx⟩ := HigherFusion.ArrowIsoClass.exists_objZero_eq (n := 0) (X := labelHub e m)
    (edgeSource Y s')
  obtain ⟨y, hy⟩ := HigherFusion.ArrowIsoClass.exists_objZero_eq (n := 0) (X := labelHub e m)
    (edgeTarget Y s')
  let f : ((labelHub e m).homSpace x y).Obj := mapSpace.point Y s' hx.symm hy.symm
  refine ⟨x, y, f, ?_⟩
  have hf : (homSpaceFst (m := 0) (labelHub e m) x y (zeroIndex 0)).app (op ⦋0⦌) f = s' := by
    dsimp only [f, homSpaceFst, mapSpace.point]
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    erw [hoPullback.lift_fst]
    exact SSet.yonedaEquiv_const _
  rw [← hc, SSet.mapπ₀_mk]
  exact congrArg (fun t ↦ SSet.π₀.mk (((labelLines e m).app (op (lineLevel ⦋1⦌))).app (op ⦋0⦌) t))
    hf

include hC in
/-- Every line of length zero is, up to a path, that of a label. -/
theorem exists_objLine (hA : IsSymmetricMonoidal C) (h0 : IsCompleteNFoldSegal (C.obj (0 : ℕ)))
    (ℓ : ((unitRelHom C m).obj (op (lineLevel ⦋0⦌))) _⦋0⦌) :
    ∃ x : (labelHub e m).Obj, SSet.π₀.mk (objLine e x) = SSet.π₀.mk ℓ := by
  obtain ⟨c, hc⟩ :=
    (isWeakEquivalence_labelLines_app e hC hA h0 ⦋0⦌).bijective_mapπ₀.2 (SSet.π₀.mk ℓ)
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective c
  obtain ⟨x, rfl⟩ := HigherFusion.ArrowIsoClass.exists_objZero_eq (n := 0) (X := labelHub e m) s
  exact ⟨x, (SSet.mapπ₀_mk _ _).symm.trans hc⟩

include hC in
/-- **A line with its ends at two labels is, up to a path, the line of an arrow between them.** -/
theorem exists_arrowLine_of_ends (hA : IsSymmetricMonoidal C)
    (h0 : IsCompleteNFoldSegal (C.obj (0 : ℕ))) {x y : (labelHub e m).Obj}
    (ℓ : ((unitRelHom C m).obj (op (lineLevel ⦋1⦌))) _⦋0⦌)
    (hx : SSet.π₀.mk (((unitRelHom C m).map
        (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op).app (op ⦋0⦌) ℓ) =
      SSet.π₀.mk (objLine e x))
    (hy : SSet.π₀.mk (((unitRelHom C m).map
        (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op).app (op ⦋0⦌) ℓ) =
      SSet.π₀.mk (objLine e y)) :
    ∃ f : ((labelHub e m).homSpace x y).Obj, SSet.π₀.mk (arrowLine e f) = SSet.π₀.mk ℓ := by
  have hw := isWeakEquivalence_labelLines_app e hC hA h0
  obtain ⟨c, hc⟩ := (hw ⦋1⦌).bijective_mapπ₀.2 (SSet.π₀.mk ℓ)
  obtain ⟨s, rfl⟩ := SSet.π₀.mk_surjective c
  rw [SSet.mapπ₀_mk] at hc
  have key : ∀ (i : Fin 2) (z : (labelHub e m).Obj),
      SSet.π₀.mk (((unitRelHom C m).map
          (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op).app (op ⦋0⦌) ℓ) =
        SSet.π₀.mk (objLine e z) →
      SSet.π₀.mk (((labelHub e m).map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).op).app
          (op ⦋0⦌) s) = SSet.π₀.mk ((labelHub e m).objZero z) := fun i z hz ↦ by
    refine (hw ⦋0⦌).bijective_mapπ₀.1 ?_
    refine (SSet.mapπ₀_mk _ _).trans (Eq.trans ?_ (SSet.mapπ₀_mk _ _).symm)
    rw [← map_labelLines_app]
    exact (Bridge.π₀_mk_app_eq _ hc).trans hz
  let Y : SimplicialObject SSet.{0} := zeroSlice (n := 0) (labelHub e m)
  let s' : (Y _⦋1⦌) _⦋0⦌ := s
  have : SSet.KanComplex (Y _⦋0⦌) := (isSegalSpace_labelHub e hC).1 0
  obtain ⟨γ⟩ := nonempty_edge_of_π₀_mk_eq (K := Y _⦋0⦌) (x := edgeSource Y s')
    (y := (labelHub e m).objZero x) (key 0 x hx)
  obtain ⟨δ⟩ := nonempty_edge_of_π₀_mk_eq (K := Y _⦋0⦌) (x := edgeTarget Y s')
    (y := (labelHub e m).objZero y) (key 1 y hy)
  refine ⟨SSet.yonedaEquiv (mapSpace.pathPoint Y s'
    (SSet.yonedaEquiv.symm γ.edge) (SSet.yonedaEquiv.symm δ.edge)
    (intervalVertex_zero_comp_edge γ) (intervalVertex_one_comp_edge γ)
    (intervalVertex_zero_comp_edge δ) (intervalVertex_one_comp_edge δ)), ?_⟩
  refine Eq.trans ?_ hc
  refine congrArg (fun t ↦ SSet.π₀.mk (((labelLines e m).app (op (lineLevel ⦋1⦌))).app (op ⦋0⦌) t))
    ?_
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (hoPullback.mk_fst ..)).trans (SSet.yonedaEquiv_const _))

/-- **The line of the label of a unit lies among the units.** -/
theorem π₀_mk_objLine_idHom (hA : IsSymmetricMonoidal C)
    (w : (((C.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌))) _⦋0⦌) :
    SSet.π₀.mk (objLine e (idHom (n := 0 + 1) (C.obj (m : SegalGamma))
        (gammaBase C e (m : SegalGamma)))) =
      SSet.π₀.mk (((relUnit (C.map (SegalGamma.unitHom (m : ℕ)))).app
        (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) w) := by
  let g := idHom (n := 0 + 1) (C.obj (m : SegalGamma)) (gammaBase C e (m : SegalGamma))
  let t := (toZero ((consFunctor 0).obj (⦋0⦌, zeroIndex 0))).op
  let U : NUpleSimplicialSpace.{0} (0 + 1) := (C.obj (0 : ℕ)).curry _⦋1⦌
  let d : U.Obj := SSet.yonedaEquiv (((C.obj (0 : ℕ)).objPoint e).app (op (zeroIndex (0 + 1))) ≫
    ((C.obj (0 : ℕ)).curry.σ 0).app (op (zeroIndex (0 + 1))))
  have hd : ((labelLines e m).app (op (zeroIndex (0 + 1)))).app (op ⦋0⦌) g =
      ((relUnit (C.map (SegalGamma.unitHom (m : ℕ)))).app (op (zeroIndex (0 + 1)))).app (op ⦋0⦌)
        d := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv ?_).trans
      (SSet.yonedaEquiv_comp _ _))
    dsimp only [labelLines, relUnit, hoPullbackFunctor.map, hoPullbackFunctor.lift]
    erw [hoPullback.lift_map, hoPullback.comp_lift]
    apply hoPullback.lift_congr
    · have h₁ := curryMap_naturality (C.map (SegalGamma.unitHom (m : ℕ)))
        (SimplexCategory.σ (0 : Fin 1)).op
      have h₂ := objPoint_comp_curryMap (C.map (SegalGamma.unitHom (m : ℕ))) e
      exact (Category.comp_id _).trans (congrArg (fun φ ↦ φ.app (op (zeroIndex (0 + 1))))
        ((congrArg (· ≫ _) h₂.symm).trans ((Category.assoc _ _ _).trans
          (congrArg (_ ≫ ·) h₁.symm))))
    · have hσ : ∀ j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
        fun j ↦ Subsingleton.elim _ _
      have h' : lift ((C.obj (0 : ℕ)).objPoint e) ((C.obj (0 : ℕ)).objPoint e) =
          ((C.obj (0 : ℕ)).objPoint e ≫ (C.obj (0 : ℕ)).curry.σ 0) ≫ (C.obj (0 : ℕ)).ends := by
        ext : 1 <;> simp [NUpleSimplicialSpace.ends, SimplicialObject.σ, ← Functor.map_comp,
          ← op_comp, hσ]
      exact (Category.id_comp _).trans (congrArg (fun φ ↦ φ.app (op (zeroIndex (0 + 1)))) h')
  have h : objLine e g = ((relUnit (C.map (SegalGamma.unitHom (m : ℕ)))).app
      (op (lineLevel ⦋0⦌))).app (op ⦋0⦌) (((C.obj (0 : ℕ)).curry _⦋1⦌).map t |>.app (op ⦋0⦌) d) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app ((labelLines e m).naturality t) (op ⦋0⦌))
      g).trans ((congrArg (((unitRelHom C m).map t).app (op ⦋0⦌)) hd).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((relUnit (C.map (SegalGamma.unitHom (m : ℕ)))).naturality t) (op ⦋0⦌)) d).symm)
  refine (congrArg SSet.π₀.mk h).trans (Bridge.π₀_mk_app_eq _ ?_)
  refine (hA.isWeakEquivalence_toUnit_obj_zero _).bijective_mapπ₀.1 ?_
  exact (SSet.mapπ₀_mk _ _).trans (SSet.mapπ₀_mk _ _).symm

end FusionFieldTheory.Handles
