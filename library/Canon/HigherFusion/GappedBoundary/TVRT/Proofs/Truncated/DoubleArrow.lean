/-
2-morphisms in one component have equivalent surroundings.
-/
import Canon.Bridge.Proofs.HigherCat.Looping.HomotopyIso
import Canon.Lemmas.HigherCat.SegalSpaceInvariance
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.LiftIndependence
import Canon.TensorCat.TC.Presentation

/-!
# 2-morphisms in one component

Two 2-morphisms of a complete 3-fold Segal space that lie in one component of the space of all
2-morphisms correspond under an equivalence of the categories of 2-morphisms between their ends.

* `FurtherProofs.TVRT.exists_equivalence_of_doubleArrow`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat.TCPresentation (doubleArrowMap homSpaceArrow)
open BraidedDualizability.FFT (exists_cospan_of_lifts isWeakEquivalence_objDegeneracy)

universe v

namespace FurtherProofs.TVRT

/-- Objects that two equivalences of categories take to isomorphic ones correspond. -/
theorem exists_equivalence_of_cospan {A B C : Type*} [Category* A] [Category* B] [Category* C]
    (F : A ⥤ C) (G : B ⥤ C) [F.IsEquivalence] [G.IsEquivalence] {a : A} {b : B}
    (i : F.obj a ≅ G.obj b) : ∃ H : A ⥤ B, H.IsEquivalence ∧ Nonempty (H.obj a ≅ b) :=
  ⟨F ⋙ G.inv, inferInstance, ⟨G.inv.mapIso i ≪≫ G.asEquivalence.unitIso.symm.app b⟩⟩

/-- 2-morphisms in one component of the space of all 2-morphisms: an equivalence of the categories
of 2-morphisms between their ends takes one to the other. -/
theorem exists_equivalence_of_doubleArrow {X : NUpleSimplicialSpace.{v} 3}
    (hX : IsCompleteNFoldSegal X) {a b a' b' : X.Obj} {f g : (X.homSpace a b).Obj}
    {f' g' : (X.homSpace a' b').Obj} (d : ((X.homSpace a b).homSpace f g).Obj)
    (d' : ((X.homSpace a' b').homSpace f' g').Obj)
    (h : SSet.π₀.mk (objMap (doubleArrowMap X f g) d) =
      SSet.π₀.mk (objMap (doubleArrowMap X f' g') d')) :
    ∃ F : hoCat ((X.homSpace a b).homSpace f g) ⥤ hoCat ((X.homSpace a' b').homSpace f' g'),
      F.IsEquivalence ∧ Nonempty (F.obj (hoCat.mk d) ≅ hoCat.mk d') := by
  have hV := isCompleteNFoldSegal_homSpace hX a b
  have hV' := isCompleteNFoldSegal_homSpace hX a' b'
  have kV : ∀ L, SSet.KanComplex ((X.homSpace a b).obj L) := fun L => hV.2.1 L.unop
  have kV' : ∀ L, SSet.KanComplex ((X.homSpace a' b').obj L) := fun L => hV'.2.1 L.unop
  -- the two lifts to arrows with one pair of ends
  obtain ⟨W, u, u', kW, hu, hu', e⟩ := exists_cospan_of_lifts (fun L => hX.2.1 L.unop)
    (isWeakEquivalence_objDegeneracy hX) (K := op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))
    (objMap (homSpaceArrow (X.homSpace a b) f g) d)
    (objMap (homSpaceArrow (X.homSpace a' b') f' g') d') h
  have hW := (isCompleteNFoldSegal_iff_of_isWeakEquivalence u hu kV kW).1 hV
  -- the two lifts to 2-morphisms with one pair of ends
  have key : ∀ {V : NUpleSimplicialSpace.{v} 2} (t : V ⟶ W) {x y : V.Obj}
      (z : (V.homSpace x y).Obj), objMap (homSpaceArrow W _ _) (objMap (homSpaceMap t x y) z) =
        (t.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app (op ⦋0⦌)
          (objMap (homSpaceArrow V x y) z) := fun t x y z =>
    congrArg (fun r => objMap r z) (homSpaceMapOfEq_comp_fst t rfl rfl)
  obtain ⟨U, w, w', kU, hw, hw', e'⟩ := exists_cospan_of_lifts kW
    (isWeakEquivalence_objDegeneracy hW) (K := op (zeroIndex 1)) (objMap (homSpaceMap u f g) d)
    (objMap (homSpaceMap u' f' g') d')
    ((congrArg SSet.π₀.mk (key u d)).trans (e.trans (congrArg SSet.π₀.mk (key u' d')).symm))
  have k := kanComplex_homSpace_obj kV f g
  have k' := kanComplex_homSpace_obj kV' f' g'
  have hv : ∀ L, IsWeakEquivalence ((homSpaceMap u f g ≫ w).app L) := fun L =>
    (isWeakEquivalence_homSpaceMapOfEq_app u rfl rfl kV kW hu L).comp (hw L)
  have hv' : ∀ L, IsWeakEquivalence ((homSpaceMap u' f' g' ≫ w').app L) := fun L =>
    (isWeakEquivalence_homSpaceMapOfEq_app u' rfl rfl kV' kW hu' L).comp (hw' L)
  have q := isEquivalence_hoCat_map_of_levelwise (homSpaceMap u f g ≫ w) k kU hv
  have s := q.1.1 (isCompleteNFoldSegal_homSpace hV f g).1.isSegalSpace_zeroSlice
  have := q.2 s
  have := (isEquivalence_hoCat_map_of_levelwise (homSpaceMap u' f' g' ≫ w') k' kU hv').2 s
  have := kU (op (zeroIndex 1))
  obtain ⟨r⟩ := nonempty_edge_of_π₀_mk_eq (U.obj (op (zeroIndex 1))) e'
  obtain ⟨j⟩ := hoCat.nonempty_iso_of_edge r
  exact exists_equivalence_of_cospan (hoCat.map (homSpaceMap u f g ≫ w))
    (hoCat.map (homSpaceMap u' f' g' ≫ w')) j

end FurtherProofs.TVRT
