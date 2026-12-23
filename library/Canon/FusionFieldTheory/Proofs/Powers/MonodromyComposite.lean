/-
The monodromy of a family of composites with a moving middle object.
-/
import Canon.FusionFieldTheory.Proofs.Powers.HomSpacePre
import Canon.FusionFieldTheory.Proofs.Powers.MonodromyLift

/-!
# Monodromies of composites with a moving middle family

Let `u` and `u'` be families of arrows over the circle between a constant object and a family
`b`. The lift of the loop of a family `m` of endomorphisms of the constant object carries the
value of every cell from `m` into `u ≫ u'` to itself followed by absorbing the monodromy of `b`.
So the monodromy of the composite is absorbing that monodromy.

* `FusionFieldTheory.pathHomSpace`: paths of arrows as arrows between constant paths.
* `FusionFieldTheory.familyCell`: the value of a cell from a family into a composite.
* `FusionFieldTheory.exists_monodromy_composite`: **the monodromy of the composite.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismLow.DimensionOne (evalPower constPower)
open FusionFieldTheory.Dualizable (isMarked_cells pt arr arrFunctor zeroArrow zeroFunctor levelsMap)
open FusionFieldTheory.Boundary
open FusionFieldTheory.Extension (homImage)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory

section Lift

variable {m : ℕ} {W : NUpleSimplicialSpace.{0} (m + 1)} [SSet.KanComplex (W.zeroSlice _⦋0⦌)]

/-- A family over the circle has a morphism from the constant path at its value to its path
which starts at the identity and ends at its monodromy. -/
theorem exists_monodromy_path (hW : IsCompleteNFoldSegal W)
    (hI : IsCompleteNFoldSegal (pathUple W)) (a : (powerSpace circle W).Obj)
    {μ : hoCat.mk (objMap (evalPower W circleBase) a) ⟶
      hoCat.mk (objMap (evalPower W circleBase) a)}
    (hμ : HoPoint.arrow ((zeroFunctor hW).map μ) = (pathSpaceArrow (circleLoop (W := W.zeroSlice)
      ((powerSpace circle W).objZero a))).map (constMap W.zeroSlice)) :
    ∃ w : hoCat.mk (objMap (pathUple.const W) (objMap (evalPower W circleBase) a)) ⟶
        hoCat.mk (objMap (circleRestrict W) a),
      HoPoint.arrow ((zeroFunctor hW).map ((hoCat.map (pathUple.ev W 0)).map w)) =
          HoPoint.arrow ((zeroFunctor hW).map
            (𝟙 (hoCat.mk (objMap (evalPower W circleBase) a)))) ∧
        HoPoint.arrow ((zeroFunctor hW).map ((hoCat.map (pathUple.ev W 1)).map w)) =
          HoPoint.arrow ((zeroFunctor hW).map μ) := by
  have hZ := (isCompleteSegalSpace_zeroSlice hW).1
  have hZI : IsSegalSpace (W.zeroSlice ⋙ ihom (Δ[1] : SSet.{0})) :=
    (isCompleteSegalSpace_zeroSlice hI).1
  let z := objMap (evalPower W circleBase) a
  let P : HoPoint hZI := ⟨(pathUple W).objZero (objMap (pathUple.const W) z)⟩
  let Q : HoPoint hZI := ⟨(pathUple W).objZero (objMap (circleRestrict W) a)⟩
  have hP : P.point = (pathSpace.const (W.zeroSlice _⦋0⦌)).app (op ⦋0⦌) (W.objZero z) :=
    objZero_objMap (pathUple.const W) z
  have hQ : Q.point = circleLoop (W := W.zeroSlice) ((powerSpace circle W).objZero a) :=
    objZero_objMap (circleRestrict W) a
  have hP₀ : ((intervalEnd hZ hZI 0).obj P).point = W.objZero z :=
    (congrArg ((pathSpace.ev (W.zeroSlice _⦋0⦌) 0).app (op ⦋0⦌)) hP).trans
      (congrArg (fun k ↦ k.app (op ⦋0⦌) (W.objZero z))
        (pathSpace.const_ev (W.zeroSlice _⦋0⦌) 0))
  have hQ₀ : ((intervalEnd hZ hZI 0).obj Q).point = W.objZero z :=
    (congrArg ((pathSpace.ev (W.zeroSlice _⦋0⦌) 0).app (op ⦋0⦌)) hQ).trans
      ((congrArg (fun t ↦ (t.app (op ⦋0⦌)).app (op ⦋0⦌) ((powerSpace circle W).objZero a))
        (circleRestrict_evalPower W.zeroSlice 0)).trans (evalPower_objZero a))
  obtain ⟨w₀, hw₀⟩ := (bijective_intervalEnd_map (hW := hZ) P Q).2
    (eqToHom (congrArg HoPoint.mk (hP₀.trans hQ₀.symm)))
  have h₀ : HoPoint.arrow ((intervalEnd hZ hZI 0).map w₀) = HoArrow.id (W.objZero z) := by
    exact (congrArg HoPoint.arrow hw₀).trans
      ((HoPoint.arrow_eqToHom _).trans (congrArg HoArrow.id hP₀))
  obtain ⟨w, hw⟩ := (zeroFunctor hI).map_surjective
    (X := hoCat.mk (objMap (pathUple.const W) z)) (Y := hoCat.mk (objMap (circleRestrict W) a)) w₀
  have key : ∀ i, HoPoint.arrow ((zeroFunctor hW).map ((hoCat.map (pathUple.ev W i)).map w)) =
      HoPoint.arrow ((intervalEnd hZ hZI i).map w₀) := fun i ↦ by
    refine (arrow_zeroFunctor_map hI hW (pathUple.ev W i) w).trans
      (Eq.trans ?_ (HoPoint.arrow_map _ w₀).symm)
    exact congrArg (fun t ↦ (HoPoint.arrow t).map (levelsMap (pathUple.ev W i))) hw
  refine ⟨w, ((key 0).trans h₀).trans ?_, (key 1).trans ?_⟩
  · exact ((congrArg HoPoint.arrow ((zeroFunctor hW).map_id _)).trans
      (HoPoint.arrow_eqToHom (rfl : (zeroFunctor hW).obj (hoCat.mk z) = _))).symm
  · exact (arrow_intervalEnd_one_eq w₀ hP h₀).trans ((congrArg (fun t ↦ (pathSpaceArrow
      (L := W.zeroSlice _⦋0⦌) t).map (constMap W.zeroSlice)) hQ).trans hμ.symm)

end Lift

variable {n : ℕ} (X : NUpleSimplicialSpace.{0} (n + 2))

/-- Paths of arrows as arrows between constant paths. -/
def pathHomSpace (c : X.Obj) {p : (pathUple X).Obj} (hp : p = objMap (pathUple.const X) c) :
    pathUple (X.homSpace c c) ⟶ (pathUple X).homSpace p p :=
  powerHomSpace (Δ[1] : SSet.{0}) X c c ≫
    homSpaceMapOfEq (X := powerSpace (Δ[1] : SSet.{0}) X) (Y := pathUple X) (𝟙 _) hp.symm hp.symm

variable {c : X.Obj} {p : (pathUple X).Obj} (hp : p = objMap (pathUple.const X) c)

/-- The values of paths of arrows at the ends. -/
theorem pathHomSpace_ev (i : Fin 2) (he : objMap (pathUple.ev X i) p = c) :
    pathHomSpace X c hp ≫ homSpaceMapOfEq (pathUple.ev X i) he he =
      pathUple.ev (X.homSpace c c) i := by
  have hev : ∀ {k : ℕ} (Z : NUpleSimplicialSpace.{0} k),
      evalPower Z (SSet.stdSimplex.obj₀Equiv.symm i) = pathUple.ev Z i := fun Z ↦
    NatTrans.ext (funext fun _ ↦ rfl)
  have hc := objMap_evalPower_constObj (K := (Δ[1] : SSet.{0}))
    (SSet.stdSimplex.obj₀Equiv.symm i) c
  refine Eq.trans ?_ ((powerHomSpace_evalPower (Δ[1] : SSet.{0}) X _ c c hc hc).trans (hev _))
  refine (Category.assoc _ _ _).trans ?_
  refine congrArg (powerHomSpace (Δ[1] : SSet.{0}) X c c ≫ ·) ?_
  refine (homSpaceMapOfEq_comp _ _ _ _ _ _ hc hc).symm.trans ?_
  exact homSpaceMapOfEq_congr ((Category.id_comp _).trans (hev X).symm) _ _ hc hc

/-- Paths of arrows of a restricted family of arrows are those of the family. -/
theorem circleRestrict_pathHomSpace (h : objMap (circleRestrict X) (constObj circle c) = p) :
    circleRestrict (X.homSpace c c) ≫ pathHomSpace X c hp =
      powerHomSpace circle X c c ≫ homSpaceMapOfEq (circleRestrict X) h h := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) (powerHomSpace_pre circleProj X c c (h.trans hp) (h.trans hp))).trans ?_
  refine (Category.assoc _ _ _).trans (congrArg (powerHomSpace circle X c c ≫ ·) ?_)
  refine (homSpaceMapOfEq_comp _ _ _ _ _ _ h h).symm.trans ?_
  exact homSpaceMapOfEq_congr (Category.comp_id _) _ _ h h

/-- The path of the constant family on an arrow. -/
theorem const_pathHomSpace :
    pathUple.const (X.homSpace c c) ≫ pathHomSpace X c hp =
      homSpaceMapOfEq (pathUple.const X) hp.symm hp.symm := by
  have e : ∀ {k : ℕ} (Z : NUpleSimplicialSpace.{0} k),
      pathUple.const Z = constPower Z (Δ[1] : SSet.{0}) := fun Z ↦
    NatTrans.ext (funext fun _ ↦ rfl)
  refine (Category.assoc _ _ _).symm.trans ?_
  refine (congrArg (· ≫ _) ((congrArg (· ≫ _) (e _)).trans
    (constPower_powerHomSpace (Δ[1] : SSet.{0}) X c c))).trans ?_
  refine (homSpaceMapOfEq_comp (constPower X (Δ[1] : SSet.{0})) (𝟙 _) (rfl : _ = objMap _ c)
    (rfl : _ = objMap _ c) _ _ hp.symm hp.symm).symm.trans ?_
  exact homSpaceMapOfEq_congr ((Category.comp_id _).trans (e X).symm) _ _ hp.symm hp.symm

/-- A cell before a cell into a composite goes before its named image. -/
theorem imageInto_comp_left {L B : Type*} [Bicategory L] [Bicategory B] (F : Pseudofunctor L B)
    {a b c : L} {a₀ b₀ c₀ : B} (ha : F.obj a = a₀) (hb : F.obj b = b₀) (hc : F.obj c = c₀)
    {k j : a ⟶ c} {g : a ⟶ b} {g' : b ⟶ c} {k₀ j₀ : a₀ ⟶ c₀} {g₀ : a₀ ⟶ b₀} {g₀' : b₀ ⟶ c₀}
    (ik : (homImage F ha hc).obj k ≅ k₀) (ij : (homImage F ha hc).obj j ≅ j₀)
    (ig : (homImage F ha hb).obj g ≅ g₀) (ig' : (homImage F hb hc).obj g' ≅ g₀') (ξ : k ⟶ j)
    (Θ : j ⟶ g ≫ g') :
    imageInto F ha hb hc ik ig ig' (ξ ≫ Θ) =
      (ik.inv ≫ (homImage F ha hc).map ξ ≫ ij.hom) ≫ imageInto F ha hb hc ij ig ig' Θ := by
  simp [imageInto]

variable {X} (hX : IsCompleteNFoldSegal X) {XK : NUpleSimplicialSpace.{0} (n + 2)}
  (hXK : IsCompleteNFoldSegal XK) (φ : powerSpace circle X ⟶ XK) (B : XK ⟶ X) (τ : X ⟶ XK)
  (hφ : φ ≫ B = evalPower X circleBase) (hτφ : constPower X circle ≫ φ = τ) (hτ : τ ≫ B = 𝟙 X)

omit hτ in
include hp hX in
/-- The value at an end of a path of arrows is its value. -/
theorem arrow_pathHomSpace_map {q q' : (pathUple (X.homSpace c c)).Obj}
    (w : hoCat.mk q ⟶ hoCat.mk q') (i : Fin 2) (he : objMap (pathUple.ev X i) p = c) :
    HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_homSpace hX c c)).map
        ((hoCat.map (homSpaceMapOfEq (pathUple.ev X i) he he)).map
          ((hoCat.map (pathHomSpace X c hp)).map w))) =
      HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_homSpace hX c c)).map
        ((hoCat.map (pathUple.ev (X.homSpace c c) i)).map w)) := by
  have hXI := Core.isCompleteNFoldSegal_pathUple hX
  have hW := isCompleteNFoldSegal_homSpace hX c c
  have hWI := Core.isCompleteNFoldSegal_pathUple hW
  have hV := isCompleteNFoldSegal_homSpace hXI p p
  refine (arrow_zeroFunctor_map hV hW _ ((hoCat.map (pathHomSpace X c hp)).map w)).trans ?_
  refine ((congrArg (HoArrow.map _) (arrow_zeroFunctor_map hWI hV (pathHomSpace X c hp) w)).trans
    (HoArrow.map_map _ _ _)).trans ?_
  refine Eq.trans ?_ (arrow_zeroFunctor_map hWI hW (pathUple.ev (X.homSpace c c) i) w).symm
  exact congrArg (fun F ↦ HoArrow.map (levelsMap F) _) (pathHomSpace_ev X hp i he)

include hτφ in
/-- Constant families go to constant arrows. -/
theorem objMap_map_constObj (c : X.Obj) : objMap φ (constObj circle c) = objMap τ c :=
  (NatTrans.comp_app_apply _ _ _ _).symm.trans (congrArg (fun F ↦ objMap F c) hτφ)

/-- Families of endomorphisms as arrows between constant families. -/
abbrev familyArrow (m : (powerSpace circle (X.homSpace c c)).Obj) :
    (XK.homSpace (objMap τ c) (objMap τ c)).Obj :=
  objMap (homSpaceMapOfEq φ (objMap_map_constObj φ τ hτφ c) (objMap_map_constObj φ τ hτφ c))
    (objMap (powerHomSpace circle X c c) m)

include hφ in
/-- The value of a family of arrows between constant families is its value. -/
theorem objMap_familyArrow_value (m : (powerSpace circle (X.homSpace c c)).Obj) :
    objMap (homSpaceMapOfEq B (objMap_const τ B hτ c) (objMap_const τ B hτ c))
        (familyArrow φ τ hτφ m) =
      objMap (evalPower (X.homSpace c c) circleBase) m :=
  (objMap_homSpaceMapOfEq_of_comp_eq φ B hφ (objMap_map_constObj φ τ hτφ c)
      (objMap_map_constObj φ τ hτφ c) (objMap_const τ B hτ c) (objMap_const τ B hτ c)
      (objMap_evalPower_constObj circleBase c) (objMap_evalPower_constObj circleBase c)
      _).trans
    ((NatTrans.comp_app_apply _ _ _ _).symm.trans
      (congrArg (fun F ↦ objMap F m) (powerHomSpace_evalPower circle X circleBase c c _ _)))

variable {b : XK.Obj}

/-- The value at the base point of a cell from a family of endomorphisms of a constant object
into a composite. -/
abbrev familyCell {u : (XK.homSpace (objMap τ c) b).Obj} {u' : (XK.homSpace b (objMap τ c)).Obj}
    {m : (powerSpace circle (X.homSpace c c)).Obj}
    (ζ : arr hXK (familyArrow φ τ hτφ m) ⟶ arr hXK u ≫ arr hXK u') :
    arr hX (objMap (evalPower (X.homSpace c c) circleBase) m) ⟶
      arr hX (valueOut τ B hτ u) ≫ arr hX (valueIn τ B hτ u') :=
  imageInto (cellsMarkMap hXK hX B).pseudofunctor
    (obj_cellsMarkMap hXK hX _ (objMap_const τ B hτ c))
    (obj_cellsMarkMap hXK hX _ rfl) (obj_cellsMarkMap hXK hX _ (objMap_const τ B hτ c))
    (eqToIso ((cellsHom_obj_arr hXK hX _ _ _ _).trans
      (congrArg (arr hX) (objMap_familyArrow_value φ B τ hφ hτφ hτ m))))
    (eqToIso (cellsHom_obj_arr hXK hX _ _ _ u)) (eqToIso (cellsHom_obj_arr hXK hX _ _ _ u')) ζ

/-- A cell with renamed ends has at an image the arrow of the image of its class. -/
theorem arrow_cellsHom_map_eqToHom {k : ℕ} {Y Y' : NUpleSimplicialSpace.{0} (k + 2)}
    (hY : IsCompleteNFoldSegal Y) (hY' : IsCompleteNFoldSegal Y') (φ : Y ⟶ Y') {x y : Y.Obj}
    {x' y' : Y'.Obj} (hx : objMap φ x = x') (hy : objMap φ y = y')
    {p q p' q' : (Y.homSpace x y).Obj} (ep : p = p') (eq : q = q') {g g' : pt hY' x' ⟶ pt hY' y'}
    (eg : g = (cellsHom hY hY' φ hx hy).obj (arr hY p'))
    (eg' : (cellsHom hY hY' φ hx hy).obj (arr hY q') = g') (α : hoCat.mk p ⟶ hoCat.mk q) :
    HoPoint.arrow (hZ := (isMarked_cells hY').isPinned.segal 1)
        (show g ⟶ g' from eqToHom eg ≫
          (cellsHom hY hY' φ hx hy).map (eqToHom (congrArg (arr hY) ep).symm ≫
            (arrFunctor hY x y).map α ≫ eqToHom (congrArg (arr hY) eq)) ≫ eqToHom eg') =
      HoPoint.arrow (hZ := (isMarked_cells hY').isPinned.segal 1)
        ((arrFunctor hY' x' y').map ((hoCat.map (homSpaceMapOfEq φ hx hy)).map α)) := by
  subst ep eq
  rw [arrow_eqToHom_cell]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact arrow_cellsHom_map hY hY' φ hx hy α

/-- Morphisms with one class give one cell. -/
theorem arrow_arrFunctor_map_eq {k : ℕ} {Y : NUpleSimplicialSpace.{0} (k + 2)}
    (hY : IsCompleteNFoldSegal Y) {x y : Y.Obj} {p q p' q' : hoCat (Y.homSpace x y)}
    {α : p ⟶ q} {β : p' ⟶ q'}
    (h : HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_homSpace hY x y)).map α) =
      HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_homSpace hY x y)).map β)) :
    HoPoint.arrow (hZ := (isMarked_cells hY).isPinned.segal 1) ((arrFunctor hY x y).map α) =
      HoPoint.arrow (hZ := (isMarked_cells hY).isPinned.segal 1) ((arrFunctor hY x y).map β) :=
  (HoPoint.arrow_map _ _).trans ((congrArg (HoArrow.map _) h).trans (HoPoint.arrow_map _ _).symm)

/-- A cell of arrows before the image of a cell into a composite goes to its image before the
image along the composite of the maps. -/
theorem imageInto_arrow_comp {k : ℕ} {Z Y Y' : NUpleSimplicialSpace.{0} (k + 2)}
    (hZ : IsCompleteNFoldSegal Z) (hY : IsCompleteNFoldSegal Y) (hY' : IsCompleteNFoldSegal Y')
    (ψ : Z ⟶ Y) (φ : Y ⟶ Y') (χ : Z ⟶ Y') (e : ψ ≫ φ = χ) {x z y : Z.Obj} {x₁ z₁ y₁ : Y.Obj}
    {x₀ z₀ y₀ : Y'.Obj} (hx₁ : objMap ψ x = x₁) (hz₁ : objMap ψ z = z₁) (hy₁ : objMap ψ y = y₁)
    (hx : objMap φ x₁ = x₀) (hz : objMap φ z₁ = z₀) (hy : objMap φ y₁ = y₀)
    (hx' : objMap χ x = x₀) (hz' : objMap χ z = z₀) (hy' : objMap χ y = y₀)
    {l : (Z.homSpace x y).Obj} {g : (Z.homSpace x z).Obj} {g' : (Z.homSpace z y).Obj}
    {p q p' l₁ : (Y.homSpace x₁ y₁).Obj} {g₁ : (Y.homSpace x₁ z₁).Obj}
    {g₁' : (Y.homSpace z₁ y₁).Obj} {p₀ l₀ : (Y'.homSpace x₀ y₀).Obj}
    {g₀ : (Y'.homSpace x₀ z₀).Obj} {g₀' : (Y'.homSpace z₀ y₀).Obj}
    (el₁ : (cellsHom hZ hY ψ hx₁ hy₁).obj (arr hZ l) = arr hY l₁)
    (eg₁ : (cellsHom hZ hY ψ hx₁ hz₁).obj (arr hZ g) = arr hY g₁)
    (eg₁' : (cellsHom hZ hY ψ hz₁ hy₁).obj (arr hZ g') = arr hY g₁')
    (ep : (cellsHom hY hY' φ hx hy).obj (arr hY p') = arr hY' p₀)
    (el : (cellsHom hY hY' φ hx hy).obj (arr hY l₁) = arr hY' l₀)
    (eg : (cellsHom hY hY' φ hx hz).obj (arr hY g₁) = arr hY' g₀)
    (eg' : (cellsHom hY hY' φ hz hy).obj (arr hY g₁') = arr hY' g₀')
    (el' : (cellsHom hZ hY' χ hx' hy').obj (arr hZ l) = arr hY' l₀)
    (eg₂ : (cellsHom hZ hY' χ hx' hz').obj (arr hZ g) = arr hY' g₀)
    (eg₂' : (cellsHom hZ hY' χ hz' hy').obj (arr hZ g') = arr hY' g₀')
    (hp : p = p') (hq : q = l₁) (α : hoCat.mk p ⟶ hoCat.mk q)
    (α₀ : hoCat.mk p₀ ⟶ hoCat.mk l₀)
    (hα : HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_homSpace hY' x₀ y₀)).map
        ((hoCat.map (homSpaceMapOfEq φ hx hy)).map α)) =
      HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_homSpace hY' x₀ y₀)).map α₀))
    (ζ : arr hZ l ⟶ arr hZ g ≫ arr hZ g') :
    imageInto (cellsMarkMap hY hY' φ).pseudofunctor (obj_cellsMarkMap hY hY' φ hx)
        (obj_cellsMarkMap hY hY' φ hz) (obj_cellsMarkMap hY hY' φ hy) (eqToIso ep) (eqToIso eg)
        (eqToIso eg')
        ((eqToHom (congrArg (arr hY) hp).symm ≫ (arrFunctor hY x₁ y₁).map α ≫
            eqToHom (congrArg (arr hY) hq)) ≫
          imageInto (cellsMarkMap hZ hY ψ).pseudofunctor (obj_cellsMarkMap hZ hY ψ hx₁)
            (obj_cellsMarkMap hZ hY ψ hz₁) (obj_cellsMarkMap hZ hY ψ hy₁) (eqToIso el₁)
            (eqToIso eg₁) (eqToIso eg₁') ζ) =
      (arrFunctor hY' x₀ y₀).map α₀ ≫
        imageInto (cellsMarkMap hZ hY' χ).pseudofunctor (obj_cellsMarkMap hZ hY' χ hx')
          (obj_cellsMarkMap hZ hY' χ hz') (obj_cellsMarkMap hZ hY' χ hy') (eqToIso el')
          (eqToIso eg₂) (eqToIso eg₂') ζ := by
  refine (imageInto_comp_left _ _ _ _ _ (eqToIso el) _ _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (imageInto_comp (cellsMarkMap hZ hY ψ) (cellsMarkMap hY hY' φ)
    ((comp_cellsMarkMap hZ hY hY' ψ φ).trans (congrArg (cellsMarkMap hZ hY') e))
    (obj_cellsMarkMap hZ hY ψ hx₁) (obj_cellsMarkMap hZ hY ψ hz₁) (obj_cellsMarkMap hZ hY ψ hy₁)
    (obj_cellsMarkMap hY hY' φ hx) (obj_cellsMarkMap hY hY' φ hz) (obj_cellsMarkMap hY hY' φ hy)
    (obj_cellsMarkMap hZ hY' χ hx') (obj_cellsMarkMap hZ hY' χ hz')
    (obj_cellsMarkMap hZ hY' χ hy') el₁ eg₁ eg₁' el eg eg' el' eg₂ eg₂' ζ)).trans ?_
  have key := (arrow_cellsHom_map_eqToHom hY hY' φ hx hy hp hq ep.symm el α).trans
    (arrow_arrFunctor_map_eq hY' hα)
  have h₀ := HoPoint.arrow_injective (hZ := (isMarked_cells hY').isPinned.segal 1) key
  rw [eqToIso.inv, eqToIso.hom]
  exact congrArg (fun t : arr hY' p₀ ⟶ arr hY' l₀ ↦ t ≫ _) h₀

variable [SSet.KanComplex (X.zeroSlice _⦋0⦌)] [SSet.KanComplex ((X.homSpace c c).zeroSlice _⦋0⦌)]
  [IsIso φ]
  {a : (X.homSpace (objMap B b) (objMap B b)).Obj}
  (ha : zeroArrow a = (pathSpaceArrow (L := X.zeroSlice _⦋0⦌)
    ((pathUple X).objZero (objMap (inv φ ≫ circleRestrict X) b))).map (constMap X.zeroSlice))

include ha in
/-- **The monodromy of the composite.** The value of a cell from a family `m` into `u ≫ u'`
carries the monodromy of `m` to absorbing that of the middle family. -/
theorem exists_monodromy_composite (u : (XK.homSpace (objMap τ c) b).Obj)
    (u' : (XK.homSpace b (objMap τ c)).Obj) :
    ∃ (φu : arr hX (valueOut τ B hτ u) ≫ arr hX a ≅ arr hX (valueOut τ B hτ u))
      (ψu : arr hX (valueIn τ B hτ u') ≅ arr hX a ≫ arr hX (valueIn τ B hτ u')),
      ∀ (m : (powerSpace circle (X.homSpace c c)).Obj)
        (μ : hoCat.mk (objMap (evalPower (X.homSpace c c) circleBase) m) ⟶
          hoCat.mk (objMap (evalPower (X.homSpace c c) circleBase) m)),
        HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_homSpace hX c c)).map μ) =
            (pathSpaceArrow (circleLoop (W := (X.homSpace c c).zeroSlice)
              ((powerSpace circle (X.homSpace c c)).objZero m))).map
                (constMap (X.homSpace c c).zeroSlice) →
        ∀ ζ : arr hXK (familyArrow φ τ hτφ m) ⟶ arr hXK u ≫ arr hXK u',
          familyCell hX hXK φ B τ hφ hτφ hτ ζ ≫ _ ◁ ψu.hom ≫ (α_ _ (arr hX a) _).inv ≫
              φu.hom ▷ _ =
            (arrFunctor hX c c).map μ ≫ familyCell hX hXK φ B τ hφ hτφ hτ ζ := by
  let hXI := Core.isCompleteNFoldSegal_pathUple hX
  let W := X.homSpace c c
  let hW := isCompleteNFoldSegal_homSpace hX c c
  suffices key₀ : ∀ r : XK ⟶ pathUple X, (∀ i, r ≫ pathUple.ev X i = B) →
      τ ≫ r = pathUple.const X → φ ≫ r = circleRestrict X →
      zeroArrow a = (pathSpaceArrow (L := X.zeroSlice _⦋0⦌)
        ((pathUple X).objZero (objMap r b))).map (constMap X.zeroSlice) → _ by
    refine key₀ (inv φ ≫ circleRestrict X) (fun i ↦ (Category.assoc _ _ _).trans
      ((congrArg (inv φ ≫ ·) ((circleRestrict_pathUple_ev i).trans hφ.symm)).trans
        (IsIso.inv_hom_id_assoc _ _))) ?_ (IsIso.hom_inv_id_assoc _ _) ha
    exact (congrArg (· ≫ inv φ ≫ circleRestrict X) hτφ.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (IsIso.hom_inv_id_assoc _ _)).trans constPower_circleRestrict))
  intro r hB hconst hr ha
  have hσ : (τ ≫ r) ≫ pathUple.ev X 0 = 𝟙 X :=
    (Category.assoc _ _ _).trans ((congrArg (τ ≫ ·) (hB 0)).trans hτ)
  have h₁ : ∀ p q, (hoCat.map (homSpaceMapOfEq (τ ≫ r) (x := p) (y := q) rfl rfl)).IsEquivalence :=
    fun p q ↦ isEquivalence_hoCat_map_homSpaceMapOfEq_of_comp_ev hX hσ rfl rfl
  have h₂ : ∀ (p q : (pathUple X).Obj) (p' q' : X.Obj) (hp : objMap (pathUple.ev X 0) p = p')
      (hq : objMap (pathUple.ev X 0) q = q'),
      (hoCat.map (homSpaceMapOfEq (pathUple.ev X 0) hp hq)).IsEquivalence := fun _ _ _ _ hp hq ↦
    isEquivalence_hoCat_map_homSpaceMapOfEq_ev hX 0 hp hq
  obtain ⟨η, ⟨he⟩, ⟨hf⟩⟩ := exists_arr_path_lift hX
    (fun i ↦ objMap_restrict r (pathUple.ev X) B hB i b)
    (fun i ↦ objMap_constPath τ r (pathUple.ev X) B hB hτ i (objMap B b))
    (congrArg (fun F ↦ objMap F (objMap B b)) hconst) ha
  obtain ⟨φu, ψu, h⟩ := @exists_endCell_halves n XK (pathUple X) X hXI hX τ r (pathUple.ev X) B
    hB hτ h₁ h₂ c b u u' η he (arr hX a) hf
  refine ⟨φu, ψu, fun m μ hμ ζ ↦ ?_⟩
  obtain ⟨w, hw₀, hw₁⟩ := exists_monodromy_path hW (Core.isCompleteNFoldSegal_pathUple hW) m hμ
  let z := objMap (evalPower W circleBase) m
  let σc := objMap (τ ≫ r) c
  have hp : σc = objMap (pathUple.const X) c := congrArg (fun F ↦ objMap F c) hconst
  have hcirc : objMap (circleRestrict X) (constObj circle c) = σc :=
    ((NatTrans.comp_app_apply _ _ _ _).symm.trans
      (congrArg (fun F ↦ objMap F c) constPower_circleRestrict)).trans hp.symm
  have hφc := objMap_map_constObj φ τ hτφ c
  let M := familyArrow φ τ hτφ m
  have ek : objMap (pathHomSpace X c hp) (objMap (pathUple.const W) z) =
      objMap (homSpaceMapOfEq (τ ≫ r) rfl rfl) z :=
    (NatTrans.comp_app_apply _ _ _ _).symm.trans
      ((congrArg (fun F ↦ objMap F z) (const_pathHomSpace X hp)).trans
        (congrArg (fun F ↦ objMap F z) (homSpaceMapOfEq_congr hconst.symm _ _ rfl rfl)))
  have eM : objMap (pathHomSpace X c hp) (objMap (circleRestrict W) m) =
      objMap (homSpaceMapOfEq r (x' := σc) (y' := σc) rfl rfl) M :=
    (NatTrans.comp_app_apply _ _ _ _).symm.trans
      ((congrArg (fun F ↦ objMap F m) (circleRestrict_pathHomSpace X hp hcirc)).trans
        ((NatTrans.comp_app_apply _ _ _ _).trans (objMap_homSpaceMapOfEq_of_comp_eq φ r hr
          hφc hφc (rfl : _ = σc) (rfl : _ = σc) hcirc hcirc _).symm))
  let ξ : arr hXI (objMap (homSpaceMapOfEq (τ ≫ r) rfl rfl) z) ⟶
      arr hXI (objMap (homSpaceMapOfEq r (x' := σc) (y' := σc) rfl rfl) M) :=
    eqToHom (congrArg (arr hXI) ek).symm ≫
      (arrFunctor hXI σc σc).map ((hoCat.map (pathHomSpace X c hp)).map w) ≫
        eqToHom (congrArg (arr hXI) eM)
  let rζ := imageInto (cellsMarkMap hXK hXI r).pseudofunctor
    (obj_cellsMarkMap hXK hXI _ (rfl : _ = σc)) (obj_cellsMarkMap hXK hXI _ rfl)
    (obj_cellsMarkMap hXK hXI _ (rfl : _ = σc))
    (eqToIso (cellsHom_obj_arr hXK hXI r (x' := σc) (y' := σc) rfl rfl M))
    (eqToIso (cellsHom_obj_arr hXK hXI r (x' := σc) rfl rfl u))
    (eqToIso (cellsHom_obj_arr hXK hXI r (y' := σc) rfl rfl u')) ζ
  have hend : ∀ i (ν : hoCat.mk z ⟶ hoCat.mk z),
      HoPoint.arrow ((zeroFunctor hW).map ((hoCat.map (pathUple.ev W i)).map w)) =
        HoPoint.arrow ((zeroFunctor hW).map ν) →
      endCell hXI hX τ r (pathUple.ev X) B hB hτ i (ξ ≫ rζ) =
        (arrFunctor hX c c).map ν ≫ familyCell hX hXK φ B τ hφ hτφ hτ ζ := fun i ν hν ↦ by
    have hc := objMap_constPath τ r (pathUple.ev X) B hB hτ i c
    have eMi : objMap (homSpaceMapOfEq (pathUple.ev X i) hc hc)
        (objMap (homSpaceMapOfEq r (x' := σc) (y' := σc) rfl rfl) M) = z :=
      (objMap_homSpaceMapOfEq_of_comp_eq r (pathUple.ev X i) (hB i) rfl rfl _ _ _ _ _).trans
        (objMap_familyArrow_value φ B τ hφ hτφ hτ m)
    exact imageInto_arrow_comp hXK hXI hX r (pathUple.ev X i) B (hB i) rfl rfl rfl hc
      (objMap_restrict r (pathUple.ev X) B hB i b) hc
      (objMap_const _ _ hτ c) rfl (objMap_const _ _ hτ c)
      _ _ _ _ ((cellsHom_obj_arr hXI hX _ hc hc _).trans (congrArg (arr hX) eMi)) _ _ _ _ _
      ek eM ((hoCat.map (pathHomSpace X c hp)).map w) ν
      ((arrow_pathHomSpace_map hp hX w i hc).trans hν) ζ
  have key := h (ξ ≫ rζ)
  rw [hend 0 (𝟙 _) hw₀, hend 1 μ hw₁, (arrFunctor hX c c).map_id, Category.id_comp] at key
  exact key

end FusionFieldTheory
