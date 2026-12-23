/-
Cells back and forth which are those of adjoint arrows.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.CellsImages
import Canon.FusionFieldTheory.Proofs.Boundary.PartTransfer
import Canon.FusionFieldTheory.Proofs.Boundary.TwistedFamily
import Canon.FusionFieldTheory.Proofs.RotationSphere.InvertibleInduction
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CornerAdjoint
import Canon.FusionFieldTheory.GradedVect.Proofs.Main.SelectedLower
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.CellDetection

/-!
# Cells of adjoint arrows

Two classes of cells back and forth between edges of a complete 3-fold Segal space are those of
adjoint arrows when they are, up to isomorphisms of the edges, the classes of two arrows of a
space of arrows which are adjoint there. For the classes of given arrows this is that these are
adjoint. The property is invariant along levelwise weak equivalences and under whiskering by
invertible 1-morphisms, so adjoint arrows of a space of arrows are carried to any space of arrows
between equivalent ends.

## Main definitions

* `FusionFieldTheory.Colour.arrowCell`: the class of cells of an arrow between arrows.
* `FusionFieldTheory.Colour.AreAdjointCells`: the property.

## Main results

* `FusionFieldTheory.Colour.AreAdjointCells.nonempty_adjunction`: at given arrows.
* `FusionFieldTheory.Colour.areAdjointCells_whisker_iff`: **invertible 1-morphisms.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open CobordismLow.DimensionTwo.DualPart
open CobordismGeneral.Algebras (markObj)
open FusionFieldTheory.Dualizable
open FusionFieldTheory.Extension (HasRightAdjointArr)
open FusionFieldTheory.RotationSphere (pointIso homFunctor_map_eq pathEnd mapPoint_pathEnd_const
  isCompleteNFoldSegal_pathUple)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Colour

section Conjugate

variable {m : ℕ} {H : NUpleSimplicialSpace.{0} (m + 2)} (hH : IsCompleteNFoldSegal H)
  {u v u' v' : H.Obj}

/-- Arrows with inverse classes are adjoint. -/
theorem nonempty_adjunction_arr_of_inverse {a : (H.homSpace u v).Obj} {a' : (H.homSpace v u).Obj}
    (h : hoCat.homMk a ≫ hoCat.homMk a' = 𝟙 _) (h' : hoCat.homMk a' ≫ hoCat.homMk a = 𝟙 _) :
    Nonempty (Bicategory.Adjunction (arr hH a) (arr hH a')) :=
  Bicategory.nonempty_adjunction_of_iso_id
    (Boundary.nonempty_comp_arr_iso_id hH a a' h).some.symm
    (Boundary.nonempty_comp_arr_iso_id hH a' a h').some

/-- An arrow between two arrows which compose to a third is theirs up to isomorphism. -/
theorem nonempty_comp_comp_arr_iso {p q r s : H.Obj} (a : (H.homSpace p q).Obj)
    (b : (H.homSpace q r).Obj) (c : (H.homSpace r s).Obj) (g : (H.homSpace p s).Obj)
    (h : hoCat.homMk a ≫ hoCat.homMk b ≫ hoCat.homMk c = hoCat.homMk g) :
    Nonempty (arr hH a ≫ arr hH b ≫ arr hH c ≅ arr hH g) := by
  obtain ⟨bc, hbc, ⟨i⟩⟩ := exists_comp_arr_iso hH b c
  obtain ⟨abc, habc, ⟨j⟩⟩ := exists_comp_arr_iso hH a bc
  obtain ⟨k⟩ := nonempty_arr_iso hH (habc.trans ((congrArg (_ ≫ ·) hbc).trans h))
  exact ⟨Bicategory.whiskerLeftIso _ i ≪≫ j ≪≫ k⟩

/-- Arrows whose classes are those of adjoint ones moved by isomorphisms are adjoint. -/
theorem nonempty_adjunction_arr_of_comm {d : (H.homSpace u v).Obj} {e : (H.homSpace v u).Obj}
    {d' : (H.homSpace u' v').Obj} {e' : (H.homSpace v' u').Obj}
    (α : hoCat.mk u ≅ hoCat.mk u') (β : hoCat.mk v ≅ hoCat.mk v')
    (h₁ : hoCat.homMk d ≫ β.hom = α.hom ≫ hoCat.homMk d')
    (h₂ : hoCat.homMk e ≫ α.hom = β.hom ≫ hoCat.homMk e')
    (adj : Nonempty (Bicategory.Adjunction (arr hH d) (arr hH e))) :
    Nonempty (Bicategory.Adjunction (arr hH d') (arr hH e')) := by
  obtain ⟨adj⟩ := adj
  obtain ⟨a, ha⟩ := exists_homMk_eq hH α.hom
  obtain ⟨a', ha'⟩ := exists_homMk_eq hH α.inv
  obtain ⟨b, hb⟩ := exists_homMk_eq hH β.hom
  obtain ⟨b', hb'⟩ := exists_homMk_eq hH β.inv
  obtain ⟨A⟩ := nonempty_adjunction_arr_of_inverse hH (a := a') (a' := a)
    (by rw [ha', ha, Iso.inv_hom_id]) (by rw [ha, ha', Iso.hom_inv_id])
  obtain ⟨B⟩ := nonempty_adjunction_arr_of_inverse hH (a := b) (a' := b')
    (by rw [hb, hb', Iso.hom_inv_id]) (by rw [hb', hb, Iso.inv_hom_id])
  obtain ⟨i⟩ := nonempty_comp_comp_arr_iso hH a' d b d'
    (by rw [ha', hb, h₁, Iso.inv_hom_id_assoc])
  obtain ⟨j⟩ := nonempty_comp_comp_arr_iso hH b' e a e'
    (by rw [hb', ha, h₂, Iso.inv_hom_id_assoc])
  exact ⟨((A.comp (adj.comp B)).ofIsoLeft i).ofIsoRight (Bicategory.associator _ _ _ ≪≫ j)⟩

variable {H' : NUpleSimplicialSpace.{0} (m + 2)} (hH' : IsCompleteNFoldSegal H') (φ : H ⟶ H')
  {d : (H.homSpace u v).Obj} {e : (H.homSpace v u).Obj}

/-- Images of adjoint arrows are adjoint. -/
theorem nonempty_adjunction_arr_map
    (adj : Nonempty (Bicategory.Adjunction (arr hH d) (arr hH e))) :
    Nonempty (Bicategory.Adjunction (arr hH' (objMap (homSpaceMapOfEq φ rfl rfl) d))
      (arr hH' (objMap (homSpaceMapOfEq φ rfl rfl) e))) :=
  adj.elim fun a => nonempty_adjunction_arr_objMap (hX := hH) (adj := a) φ hH'

/-- Adjointness is reflected by a map which is an equivalence on the classes of arrows. -/
theorem nonempty_adjunction_arr_of_map
    (hφ : ∀ x x', (hoCat.map (homSpaceMapOfEq φ (x := x) (y := x') rfl rfl)).IsEquivalence)
    (adj : Nonempty (Bicategory.Adjunction (arr hH' (objMap (homSpaceMapOfEq φ rfl rfl) d))
      (arr hH' (objMap (homSpaceMapOfEq φ rfl rfl) e)))) :
    Nonempty (Bicategory.Adjunction (arr hH d) (arr hH e)) := by
  have := hφ
  have := fun x x' : H.Obj =>
    Boundary.isEquivalence_homImage_cells hH hH' φ (x := x) (y := x') rfl rfl
  obtain ⟨a⟩ := adj
  exact Boundary.nonempty_adjunction_of_homImage _ (Boundary.obj_cellsMarkMap hH hH' φ rfl)
    (Boundary.obj_cellsMarkMap hH hH' φ rfl)
    ((a.ofIsoLeft (eqToIso (Boundary.cellsHom_obj_arr hH hH' φ rfl rfl d).symm)).ofIsoRight
      (eqToIso (Boundary.cellsHom_obj_arr hH hH' φ rfl rfl e).symm))

end Conjugate

/-- Adjoint arrows of a 2-fold space stay adjoint when moved by isomorphisms. -/
theorem hasRightAdjointArr_of_comm {H : NUpleSimplicialSpace.{0} 2} (hH : IsCompleteNFoldSegal H)
    {u v u' v' : H.Obj} {d : (H.homSpace u v).Obj} {e : (H.homSpace v u).Obj}
    {d' : (H.homSpace u' v').Obj} {e' : (H.homSpace v' u').Obj}
    (α : hoCat.mk u ≅ hoCat.mk u') (β : hoCat.mk v ≅ hoCat.mk v')
    (h₁ : hoCat.homMk d ≫ β.hom = α.hom ≫ hoCat.homMk d')
    (h₂ : hoCat.homMk e ≫ α.hom = β.hom ≫ hoCat.homMk e') (adj : HasRightAdjointArr hH d e) :
    HasRightAdjointArr hH d' e' :=
  nonempty_adjunction_arr_of_comm (m := 0) hH α β h₁ h₂ adj

variable {X X' : NUpleSimplicialSpace.{0} 3} {hX : IsCompleteNFoldSegal X}
  {hX' : IsCompleteNFoldSegal X'}

/-- The class of cells of an arrow between two arrows. -/
def arrowCell (hX : IsCompleteNFoldSegal X) {x y : X.Obj} {u v : (X.homSpace x y).Obj}
    (d : ((X.homSpace x y).homSpace u v).Obj) :
    (edgeFunctor (n := 1) hX x y).obj (hoCat.mk u) ⟶
      (edgeFunctor (n := 1) hX x y).obj (hoCat.mk v) :=
  (edgeFunctor (n := 1) hX x y).map (hoCat.homMk d)

/-- Every class of cells between the edges of two arrows is that of an arrow between them. -/
theorem exists_arrowCell_eq (hX : IsCompleteNFoldSegal X) {x y : X.Obj}
    {u v : (X.homSpace x y).Obj}
    (φ : (edgeFunctor (n := 1) hX x y).obj (hoCat.mk u) ⟶
      (edgeFunctor (n := 1) hX x y).obj (hoCat.mk v)) : ∃ d, arrowCell hX d = φ := by
  obtain ⟨g, rfl⟩ := (bijective_map_pairPins (n := 1) hX x y
    ((zeroFunctor (isCompleteNFoldSegal_homSpace hX x y)).obj (hoCat.mk u))
    ((zeroFunctor (isCompleteNFoldSegal_homSpace hX x y)).obj (hoCat.mk v))).2 φ
  obtain ⟨t, rfl⟩ := (zeroFunctor (isCompleteNFoldSegal_homSpace hX x y)).map_surjective g
  obtain ⟨d, rfl⟩ := hoCat.exists_homMk_eq
    (isCompleteSegalSpace_zeroSlice (isCompleteNFoldSegal_homSpace hX x y)).1 t
  exact ⟨d, rfl⟩

/-- Classes of cells back and forth which are those of adjoint arrows between two arrows, up to
isomorphisms of the edges. -/
def AreAdjointCells (hX : IsCompleteNFoldSegal X)
    {p q : HoPoint ((isMarked_cells (n := 1) hX).isPinned.segal 1)} (φ : p ⟶ q) (ψ : q ⟶ p) :
    Prop :=
  ∃ (x y : X.Obj) (u v : (X.homSpace x y).Obj) (d : ((X.homSpace x y).homSpace u v).Obj)
    (e : ((X.homSpace x y).homSpace v u).Obj)
    (i : (edgeFunctor (n := 1) hX x y).obj (hoCat.mk u) ≅ p)
    (j : (edgeFunctor (n := 1) hX x y).obj (hoCat.mk v) ≅ q),
    arrowCell hX d ≫ j.hom = i.hom ≫ φ ∧
      arrowCell hX e ≫ i.hom = j.hom ≫ ψ ∧
      HasRightAdjointArr (isCompleteNFoldSegal_homSpace hX x y) d e

/-- Adjoint arrows are adjoint cells. -/
theorem areAdjointCells_of_adjunction {x y : X.Obj} {u v : (X.homSpace x y).Obj}
    {d : ((X.homSpace x y).homSpace u v).Obj} {e : ((X.homSpace x y).homSpace v u).Obj}
    (adj : HasRightAdjointArr (isCompleteNFoldSegal_homSpace hX x y) d e) :
    AreAdjointCells hX (arrowCell hX d) (arrowCell hX e) :=
  ⟨x, y, u, v, d, e, Iso.refl _, Iso.refl _, (Category.comp_id _).trans (Category.id_comp _).symm,
    (Category.comp_id _).trans (Category.id_comp _).symm, adj⟩

/-- The property is invariant under invertible cells. -/
theorem AreAdjointCells.conj {p q p' q' : HoPoint ((isMarked_cells (n := 1) hX).isPinned.segal 1)}
    {φ : p ⟶ q} {ψ : q ⟶ p} (h : AreAdjointCells hX φ ψ) (α : p ≅ p') (β : q ≅ q')
    {φ' : p' ⟶ q'} {ψ' : q' ⟶ p'} (h₁ : φ ≫ β.hom = α.hom ≫ φ') (h₂ : ψ ≫ α.hom = β.hom ≫ ψ') :
    AreAdjointCells hX φ' ψ' := by
  obtain ⟨x, y, u, v, d, e, i, j, hd, he, adj⟩ := h
  exact ⟨x, y, u, v, d, e, i ≪≫ α, j ≪≫ β, by rw [Iso.trans_hom, reassoc_of% hd, h₁]; simp,
    by rw [Iso.trans_hom, reassoc_of% he, h₂]; simp, adj⟩

/-- The property along two identifications of the edges. -/
theorem areAdjointCells_iff_of_eq
    {p q p' q' : HoPoint ((isMarked_cells (n := 1) hX).isPinned.segal 1)}
    (ea : p = p') (eb : q = q') {φ : p ⟶ q} {ψ : q ⟶ p} {φ' : p' ⟶ q'} {ψ' : q' ⟶ p'}
    (h₁ : φ ≫ eqToHom eb = eqToHom ea ≫ φ') (h₂ : ψ ≫ eqToHom ea = eqToHom eb ≫ ψ') :
    AreAdjointCells hX φ ψ ↔ AreAdjointCells hX φ' ψ' := by
  subst ea eb
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h₁ h₂
  subst h₁ h₂
  exact Iff.rfl

/-- An object is determined by its mark. -/
theorem objMark_injective : Function.Injective (objMark (n := 1) X) := fun x y h =>
  (markObj_objMark X x).symm.trans ((congrArg (markObj X) h).trans (markObj_objMark X y))

/-- Cells of adjoint arrows at given arrows are those of adjoint ones. -/
theorem AreAdjointCells.nonempty_adjunction {x y : X.Obj} {u v : (X.homSpace x y).Obj}
    {d : ((X.homSpace x y).homSpace u v).Obj} {e : ((X.homSpace x y).homSpace v u).Obj}
    (h : AreAdjointCells hX (arrowCell hX d) (arrowCell hX e)) :
    HasRightAdjointArr (isCompleteNFoldSegal_homSpace hX x y) d e := by
  obtain ⟨x', y', u', v', d', e', i, j, hd, he, adj⟩ := h
  have hm := markOf_eq_of_cell (h := isMarked_cells hX) i.hom
  obtain rfl : x' = x := objMark_injective (((arr (n := 1) hX u').start_eq.symm.trans hm.1).trans
    (arr (n := 1) hX u).start_eq)
  obtain rfl : y' = y := objMark_injective (((arr (n := 1) hX u').end_eq.symm.trans hm.2).trans
    (arr (n := 1) hX u).end_eq)
  let F := arrFunctor (n := 1) hX x' y'
  let i' : F.obj (hoCat.mk u') ≅ F.obj (hoCat.mk u) := isoOfCell i
  let j' : F.obj (hoCat.mk v') ≅ F.obj (hoCat.mk v) := isoOfCell j
  refine hasRightAdjointArr_of_comm (isCompleteNFoldSegal_homSpace hX x' y')
    (F.preimageIso i') (F.preimageIso j') (F.map_injective ?_) (F.map_injective ?_) adj
  all_goals rw [Functor.map_comp, Functor.map_comp, Functor.preimageIso_hom,
    Functor.preimageIso_hom, Functor.map_preimage, Functor.map_preimage]
  exacts [hd, he]

/-- Images of adjoint arrows of a 2-fold space are adjoint. -/
theorem hasRightAdjointArr_map {H H' : NUpleSimplicialSpace.{0} 2} (hH : IsCompleteNFoldSegal H)
    (hH' : IsCompleteNFoldSegal H') (φ : H ⟶ H') {u v : H.Obj} {d : (H.homSpace u v).Obj}
    {e : (H.homSpace v u).Obj} (adj : HasRightAdjointArr hH d e) :
    HasRightAdjointArr hH' (objMap (homSpaceMapOfEq φ rfl rfl) d)
      (objMap (homSpaceMapOfEq φ rfl rfl) e) :=
  nonempty_adjunction_arr_map (m := 0) hH hH' φ adj

/-- Adjointness of arrows of a 2-fold space is reflected by levelwise weak equivalences. -/
theorem hasRightAdjointArr_of_map {H H' : NUpleSimplicialSpace.{0} 2}
    (hH : IsCompleteNFoldSegal H) (hH' : IsCompleteNFoldSegal H') (φ : H ⟶ H')
    (hφ : ∀ K, IsWeakEquivalence (φ.app K)) {u v : H.Obj} {d : (H.homSpace u v).Obj}
    {e : (H.homSpace v u).Obj}
    (adj : HasRightAdjointArr hH' (objMap (homSpaceMapOfEq φ rfl rfl) d)
      (objMap (homSpaceMapOfEq φ rfl rfl) e)) :
    HasRightAdjointArr hH d e :=
  nonempty_adjunction_arr_of_map (m := 0) hH hH' φ
    (fun x x' => Core.isEquivalence_map_homSpaceMapOfEq hH hH' hφ (x := x) (x' := x') rfl rfl) adj

section Pseudofunctor

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {B' : Type u₂} [Bicategory.{w₂, v₂} B']
  (T : B ⥤ᵖ B') {a b : B} (i : a ⟶ b) (c : B)

/-- A pseudofunctor commutes with whiskering before. -/
theorem nonempty_precomp_map_iso :
    Nonempty (T.mapFunctor b c ⋙ Bicategory.precomp _ (T.map i) ≅
      Bicategory.precomp c i ⋙ T.mapFunctor a c) :=
  ⟨NatIso.ofComponents (fun f => (T.mapComp i f).symm) fun φ => by
    change T.map i ◁ T.map₂ φ ≫ (T.mapComp i _).inv = (T.mapComp i _).inv ≫ T.map₂ (i ◁ φ)
    simp [T.map₂_whisker_left]⟩

/-- A pseudofunctor commutes with whiskering after. -/
theorem nonempty_postcomp_map_iso :
    Nonempty (T.mapFunctor c a ⋙ Bicategory.postcomp _ (T.map i) ≅
      Bicategory.postcomp c i ⋙ T.mapFunctor c b) :=
  ⟨NatIso.ofComponents (fun f => (T.mapComp f i).symm) fun φ => by
    change T.map₂ φ ▷ T.map i ≫ (T.mapComp _ i).inv = (T.mapComp _ i).inv ≫ T.map₂ (φ ▷ i)
    simp [T.map₂_whisker_right]⟩

end Pseudofunctor

section Map

variable (hX hX')

/-- The functor of classes of cells of a map of spaces. -/
abbrev cellsImage (F : X ⟶ X') : HoPoint ((isMarked_cells (n := 1) hX).isPinned.segal 1) ⥤
    HoPoint ((isMarked_cells (n := 1) hX').isPinned.segal 1) :=
  HoPoint.map ((Bridge.pinnedMap (Bridge.cellsMap 1 F)).app (op ⦋1⦌))

variable {hX hX'} (F : X ⟶ X') {x y : X.Obj} {x' y' : X'.Obj} (hx : objMap F x = x')
  (hy : objMap F y = y')

/-- The image of an arrow between two arrows. -/
def cellArrowImage {u v : (X.homSpace x y).Obj} (d : ((X.homSpace x y).homSpace u v).Obj) :
    ((X'.homSpace x' y').homSpace (objMap (homSpaceMapOfEq F hx hy) u)
      (objMap (homSpaceMapOfEq F hx hy) v)).Obj :=
  objMap (homSpaceMapOfEq (homSpaceMapOfEq F hx hy) rfl rfl) d

/-- Edges of arrows go to those of their images. -/
theorem cellsImage_obj (u : (X.homSpace x y).Obj) :
    (cellsImage hX hX' F).obj ((edgeFunctor (n := 1) hX x y).obj (hoCat.mk u)) =
      (edgeFunctor (n := 1) hX' x' y').obj (hoCat.mk (objMap (homSpaceMapOfEq F hx hy) u)) :=
  congrArg HoPoint.mk (mapPoint_edge_arrFunctor (n := 1) F hx hy hX hX' u)

/-- Classes of arrows go to those of their images. -/
theorem cellsImage_map_arrowCell {u v : (X.homSpace x y).Obj}
    (d : ((X.homSpace x y).homSpace u v).Obj) :
    (cellsImage hX hX' F).map (arrowCell hX d) ≫ eqToHom (cellsImage_obj F hx hy v) =
      eqToHom (cellsImage_obj F hx hy u) ≫
        arrowCell hX' (cellArrowImage F hx hy d) := by
  have key : ∀ {a b a' b' : HoPoint ((isMarked_cells (n := 1) hX').isPinned.segal 1)}
      (ea : a = a') (eb : b = b') (φ : a ⟶ b) (φ' : a' ⟶ b'),
      HoPoint.arrow φ = HoPoint.arrow φ' → φ ≫ eqToHom eb = eqToHom ea ≫ φ' := by
    rintro a b _ _ rfl rfl φ φ' h
    simp [HoPoint.arrow_injective h]
  refine key _ _ _ _ ((HoPoint.arrow_map _ _).trans ?_)
  refine ((Boundary.arrow_homImage _ (Boundary.obj_cellsMarkMap (n := 1) hX hX' F hx)
    (Boundary.obj_cellsMarkMap (n := 1) hX hX' F hy) ((arrFunctor (n := 1) hX x y).map
      (hoCat.homMk d))).symm.trans
        (Boundary.arrow_cellsHom_map (n := 1) hX hX' F hx hy (hoCat.homMk d))).trans ?_
  rw [hoCat.map_map_homMk]
  rfl

include hx hy in
/-- Images of adjoint arrows are adjoint. -/
theorem hasRightAdjointArr_objMap {u v : (X.homSpace x y).Obj}
    {d : ((X.homSpace x y).homSpace u v).Obj} {e : ((X.homSpace x y).homSpace v u).Obj}
    (adj : HasRightAdjointArr (isCompleteNFoldSegal_homSpace hX x y) d e) :
    HasRightAdjointArr (isCompleteNFoldSegal_homSpace hX' x' y')
      (cellArrowImage F hx hy d)
      (cellArrowImage F hx hy e) :=
  hasRightAdjointArr_map (isCompleteNFoldSegal_homSpace hX x y)
    (isCompleteNFoldSegal_homSpace hX' x' y') (homSpaceMapOfEq F hx hy) adj

/-- Images of cells of adjoint arrows are such. -/
theorem AreAdjointCells.map {p q : HoPoint ((isMarked_cells (n := 1) hX).isPinned.segal 1)}
    {φ : p ⟶ q} {ψ : q ⟶ p} (h : AreAdjointCells hX φ ψ) :
    AreAdjointCells hX' ((cellsImage hX hX' F).map φ) ((cellsImage hX hX' F).map ψ) := by
  obtain ⟨x, y, u, v, d, e, i, j, hd, he, adj⟩ := h
  have hn := fun {u v : (X.homSpace x y).Obj} (d : ((X.homSpace x y).homSpace u v).Obj) =>
    cellsImage_map_arrowCell (hX := hX) (hX' := hX') F rfl rfl d
  have h' := (areAdjointCells_iff_of_eq _ _ (hn d) (hn e)).2 (areAdjointCells_of_adjunction
    (hasRightAdjointArr_objMap (hX := hX) (hX' := hX') F rfl rfl adj))
  refine h'.conj ((cellsImage hX hX' F).mapIso i) ((cellsImage hX hX' F).mapIso j) ?_ ?_
  · rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp, hd]
  · rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp, he]

include hx hy in
/-- Adjointness is reflected by levelwise weak equivalences. -/
theorem hasRightAdjointArr_of_cellArrowImage (hF : ∀ K, IsWeakEquivalence (F.app K))
    {u v : (X.homSpace x y).Obj} {d : ((X.homSpace x y).homSpace u v).Obj}
    {e : ((X.homSpace x y).homSpace v u).Obj}
    (adj : HasRightAdjointArr (isCompleteNFoldSegal_homSpace hX' x' y')
      (cellArrowImage F hx hy d) (cellArrowImage F hx hy e)) :
    HasRightAdjointArr (isCompleteNFoldSegal_homSpace hX x y) d e :=
  hasRightAdjointArr_of_map (isCompleteNFoldSegal_homSpace hX x y)
    (isCompleteNFoldSegal_homSpace hX' x' y') (homSpaceMapOfEq F hx hy)
    (isWeakEquivalence_homSpaceMapOfEq_app F hx hy hX.1.kanComplex_level hX'.1.kanComplex_level hF)
    adj

/-- **Cells of adjoint arrows are reflected by levelwise weak equivalences.** -/
theorem areAdjointCells_map_iff (hF : ∀ K, IsWeakEquivalence (F.app K))
    {p q : HoPoint ((isMarked_cells (n := 1) hX).isPinned.segal 1)} (φ : p ⟶ q) (ψ : q ⟶ p) :
    AreAdjointCells hX' ((cellsImage hX hX' F).map φ) ((cellsImage hX hX' F).map ψ) ↔
      AreAdjointCells hX φ ψ := by
  constructor
  swap
  · intro h
    exact AreAdjointCells.map (hX := hX) (hX' := hX') (p := p) (q := q) (φ := φ) (ψ := ψ) F h
  intro h
  obtain ⟨x, hx⟩ := Boundary.pt_surjective (n := 1) hX ⟨markOf _ (startOf p.point)⟩
  obtain ⟨y, hy⟩ := Boundary.pt_surjective (n := 1) hX ⟨markOf _ (endOf p.point)⟩
  have hm := markOf_eq_of_cell (h := isMarked_cells (n := 1) hX) φ
  obtain ⟨u, hu⟩ := exists_arrFunctor_obj_eq (n := 1) hX x y
    ⟨p.point, (congrArg MarkedBicat.mark hx).symm, (congrArg MarkedBicat.mark hy).symm⟩
  obtain ⟨v, hv⟩ := exists_arrFunctor_obj_eq (n := 1) hX x y
    ⟨q.point, hm.1.symm.trans (congrArg MarkedBicat.mark hx).symm,
      hm.2.symm.trans (congrArg MarkedBicat.mark hy).symm⟩
  obtain rfl : (edgeFunctor (n := 1) hX x y).obj (hoCat.mk u) = p :=
    congrArg (fun f : MarkedArr _ _ _ => f.point) hu
  obtain rfl : (edgeFunctor (n := 1) hX x y).obj (hoCat.mk v) = q :=
    congrArg (fun f : MarkedArr _ _ _ => f.point) hv
  obtain ⟨d, rfl⟩ := exists_arrowCell_eq hX φ
  obtain ⟨e, rfl⟩ := exists_arrowCell_eq hX ψ
  have hn₁ := cellsImage_map_arrowCell (hX := hX) (hX' := hX') F rfl rfl d
  have hn₂ := cellsImage_map_arrowCell (hX := hX) (hX' := hX') F rfl rfl e
  have h' := (areAdjointCells_iff_of_eq _ _ hn₁ hn₂).1 h
  exact areAdjointCells_of_adjunction (hasRightAdjointArr_of_cellArrowImage (hX := hX) (hX' :=
    hX') F
    rfl rfl hF h'.nonempty_adjunction)

end Map

section Whisker

variable {a b c a' b' a'' b'' : MarkedBicat (isMarked_cells (n := 1) hX)}

/-- A functor between categories of 1-morphisms keeps and reflects cells of adjoint arrows. -/
structure PreservesAdjointCells (hX : IsCompleteNFoldSegal X) {Y : NUpleSimplicialSpace.{0} 3}
    (hY : IsCompleteNFoldSegal Y) {a b : MarkedBicat (isMarked_cells (n := 1) hX)}
    {c d : MarkedBicat (isMarked_cells (n := 1) hY)} (G : (a ⟶ b) ⥤ (c ⟶ d)) : Prop where
  iff {f g : a ⟶ b} (φ : f ⟶ g) (ψ : g ⟶ f) :
    AreAdjointCells hY (p := (G.obj f).point) (q := (G.obj g).point) (G.map φ) (G.map ψ) ↔
      AreAdjointCells hX (p := f.point) (q := g.point) φ ψ

variable {W V : NUpleSimplicialSpace.{0} 3} {hW : IsCompleteNFoldSegal W}
  {hV : IsCompleteNFoldSegal V} {c₀ d₀ : MarkedBicat (isMarked_cells (n := 1) hW)}
  {c₁ d₁ : MarkedBicat (isMarked_cells (n := 1) hV)}

/-- Isomorphic functors keep cells of adjoint arrows together. -/
theorem PreservesAdjointCells.of_iso {G G' : (a ⟶ b) ⥤ (c₀ ⟶ d₀)}
    (h : PreservesAdjointCells hX hW G) (e : G ≅ G') : PreservesAdjointCells hX hW G' :=
  ⟨fun {f g} φ ψ => Iff.trans ⟨fun h' => h'.conj (pointIso (e.app f)).symm (pointIso (e.app g)).symm
      (e.inv.naturality φ) (e.inv.naturality ψ),
    fun h' => h'.conj (pointIso (e.app f)) (pointIso (e.app g))
      (e.hom.naturality φ) (e.hom.naturality ψ)⟩ (h.iff φ ψ)⟩

/-- A functor before one which keeps cells of adjoint arrows does when the composite does. -/
theorem PreservesAdjointCells.of_comp {G : (a ⟶ b) ⥤ (c₀ ⟶ d₀)}
    {G' : (c₀ ⟶ d₀) ⥤ (c₁ ⟶ d₁)} (h' : PreservesAdjointCells hW hV G')
    (h : PreservesAdjointCells hX hV (G ⋙ G')) : PreservesAdjointCells hX hW G := ⟨fun φ ψ =>
  (h'.iff (G.map φ) (G.map ψ)).symm.trans (h.iff φ ψ)⟩

/-- A functor after an equivalence which keeps cells of adjoint arrows does when the composite
does. -/
theorem PreservesAdjointCells.of_equivalence {G : (a ⟶ b) ⥤ (c₀ ⟶ d₀)} [G.IsEquivalence]
    {G' : (c₀ ⟶ d₀) ⥤ (c₁ ⟶ d₁)} (h : PreservesAdjointCells hX hW G)
    (h' : PreservesAdjointCells hX hV (G ⋙ G')) : PreservesAdjointCells hW hV G' :=
  PreservesAdjointCells.of_iso (G := G.inv ⋙ G ⋙ G')
    ⟨fun φ ψ => (h'.iff _ _).trans ((h.iff _ _).symm.trans (by
      have e : PreservesAdjointCells hW hW (G.inv ⋙ G) :=
        PreservesAdjointCells.of_iso (G := 𝟭 _) ⟨fun _ _ => Iff.rfl⟩
          G.asEquivalence.counitIso.symm
      exact e.iff φ ψ))⟩
    ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight G.asEquivalence.counitIso G' ≪≫
      Functor.leftUnitor G')

/-- Whiskering by the 1-morphism keeps and reflects cells of adjoint arrows, on both sides. -/
structure PreservesAdjoint (hX : IsCompleteNFoldSegal X)
    {a b : MarkedBicat (isMarked_cells (n := 1) hX)} (i : a ⟶ b) : Prop where
  left (c : MarkedBicat (isMarked_cells (n := 1) hX)) :
    PreservesAdjointCells hX hX (Bicategory.precomp c i)
  right (c : MarkedBicat (isMarked_cells (n := 1) hX)) :
    PreservesAdjointCells hX hX (Bicategory.postcomp c i)

/-- Isomorphic 1-morphisms keep cells of adjoint arrows together. -/
theorem PreservesAdjoint.of_iso {i j : a ⟶ b} (hi : PreservesAdjoint hX i) (e : i ≅ j) :
    PreservesAdjoint hX j where
  left c := (hi.left c).of_iso ((Bicategory.precomposing _ _ c).mapIso e)
  right c := (hi.right c).of_iso ((Bicategory.postcomposing c _ _).mapIso e)

/-- Identities keep cells of adjoint arrows. -/
theorem preservesAdjoint_id (a : MarkedBicat (isMarked_cells (n := 1) hX)) :
    PreservesAdjoint hX (𝟙 a) where
  left c := (⟨fun _ _ => Iff.rfl⟩ : PreservesAdjointCells hX hX (𝟭 (a ⟶ c))).of_iso
    (Bicategory.leftUnitorNatIso a c).symm
  right c := (⟨fun _ _ => Iff.rfl⟩ : PreservesAdjointCells hX hX (𝟭 (c ⟶ a))).of_iso
    (Bicategory.rightUnitorNatIso c a).symm

/-- Composites keep cells of adjoint arrows. -/
theorem PreservesAdjoint.comp {i : a ⟶ b} {j : b ⟶ c} (hi : PreservesAdjoint hX i)
    (hj : PreservesAdjoint hX j) : PreservesAdjoint hX (i ≫ j) where
  left d := (⟨fun φ ψ => ((hi.left d).iff _ _).trans ((hj.left d).iff φ ψ)⟩ :
      PreservesAdjointCells hX hX (Bicategory.precomp d j ⋙ Bicategory.precomp d i)).of_iso
    (Bicategory.associatorNatIsoRight i j d).symm
  right d := (⟨fun φ ψ => ((hj.right d).iff _ _).trans ((hi.right d).iff φ ψ)⟩ :
      PreservesAdjointCells hX hX (Bicategory.postcomp d i ⋙ Bicategory.postcomp d j)).of_iso
    (Bicategory.associatorNatIsoLeft d i j)

/-- An inverse of a 1-morphism which keeps cells of adjoint arrows does. -/
theorem PreservesAdjoint.of_inverse {i : a ⟶ b} {j : b ⟶ a} (hi : PreservesAdjoint hX i)
    (u : i ≫ j ≅ 𝟙 a) (v : j ≫ i ≅ 𝟙 b) : PreservesAdjoint hX j where
  left c := (hi.left c).of_comp ((((preservesAdjoint_id (hX := hX) a).of_iso u.symm).left c).of_iso
    (Bicategory.associatorNatIsoRight i j c))
  right c := (hi.right c).of_comp ((((preservesAdjoint_id (hX := hX) b).of_iso v.symm).right c)
    |>.of_iso (Bicategory.associatorNatIsoLeft c j i).symm)

variable {Y : NUpleSimplicialSpace.{0} 3} (hY : IsCompleteNFoldSegal Y)
  (T : MarkedBicat (isMarked_cells (n := 1) hX) ⥤ᵖ MarkedBicat (isMarked_cells (n := 1) hY))
  (hT : ∀ a b, PreservesAdjointCells hX hY (T.mapFunctor a b))

include hT in
/-- **Whiskering is invariant** along a pseudofunctor which is onto the objects, an equivalence on
1-morphisms and keeps and reflects cells of adjoint arrows. -/
theorem preservesAdjoint_map_iff (heq : ∀ a b, (T.mapFunctor a b).IsEquivalence)
    (hsurj : Function.Surjective T.obj) (i : a ⟶ b) :
    PreservesAdjoint hY (T.map i) ↔ PreservesAdjoint hX i := by
  refine ⟨fun h => ⟨fun c => ?_, fun c => ?_⟩, fun h => ⟨fun c' => ?_, fun c' => ?_⟩⟩
  · exact (hT a c).of_comp ((⟨fun φ ψ => ((h.left _).iff _ _).trans ((hT b c).iff φ ψ)⟩ :
      PreservesAdjointCells hX hY (T.mapFunctor b c ⋙ Bicategory.precomp _ (T.map i))).of_iso
        (nonempty_precomp_map_iso T i c).some)
  · exact (hT c b).of_comp ((⟨fun φ ψ => ((h.right _).iff _ _).trans ((hT c a).iff φ ψ)⟩ :
      PreservesAdjointCells hX hY (T.mapFunctor c a ⋙ Bicategory.postcomp _ (T.map i))).of_iso
        (nonempty_postcomp_map_iso T i c).some)
  · obtain ⟨c, rfl⟩ := hsurj c'
    have := heq b c
    exact (hT b c).of_equivalence ((⟨fun φ ψ => ((hT a c).iff _ _).trans ((h.left c).iff φ ψ)⟩ :
      PreservesAdjointCells hX hY (Bicategory.precomp c i ⋙ T.mapFunctor a c)).of_iso
        (nonempty_precomp_map_iso T i c).some.symm)
  · obtain ⟨c, rfl⟩ := hsurj c'
    have := heq c a
    exact (hT c a).of_equivalence ((⟨fun φ ψ => ((hT c b).iff _ _).trans ((h.right c).iff φ ψ)⟩ :
      PreservesAdjointCells hX hY (Bicategory.postcomp c i ⋙ T.mapFunctor c b)).of_iso
        (nonempty_postcomp_map_iso T i c).some.symm)

end Whisker

section Invertible

/-- The map of marked spaces of a levelwise weak equivalence keeps and reflects cells of adjoint
arrows. -/
theorem preservesAdjointCells_cellsMarkMap (F : X ⟶ X') (hF : ∀ K, IsWeakEquivalence (F.app K))
    (a b : MarkedBicat (isMarked_cells (n := 1) hX)) :
    PreservesAdjointCells hX hX'
      ((Boundary.cellsMarkMap (n := 1) hX hX' F).pseudofunctor.mapFunctor a b) :=
  ⟨fun {f g} φ ψ => by
    have e : ∀ {f g : a ⟶ b} (φ : f ⟶ g),
        ((Boundary.cellsMarkMap (n := 1) hX hX' F).pseudofunctor.mapFunctor a b).map φ =
          (cellsImage hX hX' F).map (show f.point ⟶ g.point from φ) := fun φ =>
      homFunctor_map_eq (Boundary.cellsMarkMap (n := 1) hX hX' F) φ
    rw [e φ, e ψ]
    exact areAdjointCells_map_iff F hF φ ψ⟩

include hX in
/-- Preservation is invariant at the ends of paths. -/
theorem preservesAdjoint_pathEnd_iff (k : Fin 2)
    {a b : MarkedBicat (isMarked_cells (n := 1) (isCompleteNFoldSegal_pathUple (n := 1) hX))}
    (i : a ⟶ b) :
    PreservesAdjoint hX ((pathEnd (n := 1) hX k).mapHom i) ↔
      PreservesAdjoint (isCompleteNFoldSegal_pathUple (n := 1) hX) i := by
  let hP := isCompleteNFoldSegal_pathUple (n := 1) hX
  let T := (Boundary.cellsMarkMap (n := 1) hP hX (pathUple.ev X k)).pseudofunctor
  refine preservesAdjoint_map_iff hX T (preservesAdjointCells_cellsMarkMap _
    fun _ => isWeakEquivalence_pathSpace_ev _ k)
    (isEquivalence_homFunctor_of_isWeakEquivalence _ _ _ _
      fun _ _ => isWeakEquivalence_pathSpace_ev _ k) (fun c => ?_) i
  exact ⟨⟨mapPoint (Bridge.cellsMap 1 (pathUple.const X)) c.mark⟩,
    congrArg MarkedBicat.mk (mapPoint_pathEnd_const k c.mark)⟩

include hX in
/-- **Whiskering by an invertible 1-morphism keeps and reflects cells of adjoint arrows.** -/
theorem preservesAdjoint_of_isInvertible {a b : MarkedBicat (isMarked_cells (n := 1) hX)}
    {i : a ⟶ b} (hi : IsInvertible i) : PreservesAdjoint hX i :=
  RotationSphere.invertible_induction (n := 1) hX (motive := fun i => PreservesAdjoint hX i)
    (fun hi e => hi.of_iso e) preservesAdjoint_id (fun hi hj => hi.comp hj)
    (fun hi u v => hi.of_inverse u v)
    (fun e h => (preservesAdjoint_pathEnd_iff 1 e).2 ((preservesAdjoint_pathEnd_iff 0 e).1 h)) hi

/-- **Cells of adjoint arrows whiskered by invertible 1-morphisms are such**, at both ends. -/
theorem areAdjointCells_whisker_iff {a' a b b' : MarkedBicat (isMarked_cells (n := 1) hX)}
    {i : a' ⟶ a} {j : b ⟶ b'} (hi : IsInvertible i) (hj : IsInvertible j) {f g : a ⟶ b}
    (φ : f ⟶ g) (ψ : g ⟶ f) :
    AreAdjointCells hX (p := ((i ≫ f) ≫ j).point) (q := ((i ≫ g) ≫ j).point)
        ((i ◁ φ) ▷ j) ((i ◁ ψ) ▷ j) ↔
      AreAdjointCells hX (p := f.point) (q := g.point) φ ψ :=
  (((preservesAdjoint_of_isInvertible hj).right a').iff _ _).trans
    (((preservesAdjoint_of_isInvertible hi).left b).iff φ ψ)

end Invertible

end FusionFieldTheory.Colour
