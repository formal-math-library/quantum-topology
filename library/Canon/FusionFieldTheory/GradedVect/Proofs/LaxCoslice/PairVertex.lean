/-
A simplex with two intervals over two boxes out of the unit.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.RealisedPair
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.TwoPiece

/-!
# The simplex of two boxes

Two boxes out of the unit with a common middle are the sides of two composable arrows of the
total simplicial space of the décalage, hence of a simplex with two intervals in the replacement.
Its intervals are, in the undercategory, the realised lax triangles of the boxes, and its pair
read along cells which are the shift up to a path has the images of the boxes as halves.

## Main results

* `FusionFieldTheory.Codiagonal.exists_pairVertex`: **the simplex of two boxes.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat hiding cellIndex
open HigherCat.Bridge
open CobordismLow
open CobordismLow.Local (Index IsTarget model)
open CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.CircleValue (decalageShift shiftedValue shiftedCell fromTotal)
open FusionFieldTheory.Extension

noncomputable section

namespace FusionFieldTheory.Codiagonal

open MarkedDecalage PinnedDecalage
open Dualizable (zeroFunctor)

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}
  (e : ((C.obj (0 : ℕ)).obj (op pointIndex)) _⦋0⦌) (hC : IsSymmetricMonoidalComplete C) (r : ℕ)
  {M : Index 2 ⥤ SSet.{0}} (q : Functor.uncurry.obj C ⟶ M)

/-- **The simplex of two boxes.** Its intervals are the realised lax triangles of the boxes, and
the pair read at it has the images of the boxes as halves. -/
theorem exists_pairVertex (hM : Canon.IsInjectivelyFibrant M)
    {ej : joinIndex ⋙ Canon.InjectiveReplacement.obj
      (Functor.uncurry.obj (Codiagonal.obj (decalage C))) ⟶ model (decalage C)}
    (hej : Functor.whiskerLeft joinIndex (Canon.InjectiveReplacement.unit _) ≫ ej =
      Functor.whiskerLeft joinIndex (fromTotal (decalage C)) ≫ joinRestrict (decalage C))
    {g : model (decalage C) ⟶ onLevels shiftLevels ⋙ M}
    (hg : SSet.π₀.mk (Canon.mapSpace.ofHom ((Canon.InjectiveReplacement.unit _ ≫ g) ≫
        Canon.InjectiveReplacement.unit (onLevels shiftLevels ⋙ M))) =
      SSet.π₀.mk (Canon.mapSpace.ofHom ((decalageShift C ≫
        Functor.whiskerLeft (onLevels shiftLevels) q) ≫
        Canon.InjectiveReplacement.unit (onLevels shiftLevels ⋙ M))))
    {a₀ a₁ a₂ : LabelBicat hC (r : SegalGamma)}
    {G₀ : (⟨unitPoint C e r⟩ : LabelBicat hC (r : SegalGamma)) ⟶ a₀} {g₁ : a₀ ⟶ a₁}
    {G₁ : (⟨unitPoint C e r⟩ : LabelBicat hC (r : SegalGamma)) ⟶ a₁} {g₂ : a₁ ⟶ a₂}
    {G₂ : (⟨unitPoint C e r⟩ : LabelBicat hC (r : SegalGamma)) ⟶ a₂}
    (t : Fin 2 → levelPoint (unitSpace r e) 1)
    (x : Fin 2 → ((unitSpace r e _⦋0⦌) _⦋1⦌) _⦋0⦌)
    (hx : ∀ j, edgeSource (unitSpace r e _⦋0⦌) (x j) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (t j))
    (hm : edgeTarget (unitSpace r e _⦋0⦌) (x 0) =
      levelMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (t 1))
    {θ : Fin 2 → levelPoint (pinned ((C.obj (r : SegalGamma)).cells 1)) 2}
    (hθ : ∀ j, (((forget (pinnedMark ((C.obj (r : SegalGamma)).cells 1)) (unitPoint C e r)).app
      (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) (t j) = θ j)
    {k : Fin 2 → ((pinned ((C.obj (r : SegalGamma)).cells 1) _⦋1⦌) _⦋1⦌) _⦋0⦌}
    (hk : ∀ j, (((forget (pinnedMark ((C.obj (r : SegalGamma)).cells 1)) (unitPoint C e r)).app
      (op ⦋0⦌)).app (op ⦋1⦌)).app (op ⦋0⦌) (x j) = k j)
    (e₀₀ : edgeOf _ (θ 0) 0 1 = G₀.edge) (e₀₁ : edgeOf _ (θ 0) 1 2 = g₁.edge)
    (hs₀ : edgeSource (pinned ((C.obj (r : SegalGamma)).cells 1) _⦋1⦌) (k 0) =
      edgeOf _ (θ 0) 0 2)
    (ht₀ : edgeTarget (pinned ((C.obj (r : SegalGamma)).cells 1) _⦋1⦌) (k 0) = G₁.edge)
    (e₁₀ : edgeOf _ (θ 1) 0 1 = G₁.edge) (e₁₁ : edgeOf _ (θ 1) 1 2 = g₂.edge)
    (hs₁ : edgeSource (pinned ((C.obj (r : SegalGamma)).cells 1) _⦋1⦌) (k 1) =
      edgeOf _ (θ 1) 0 2)
    (ht₁ : edgeTarget (pinned ((C.obj (r : SegalGamma)).cells 1) _⦋1⦌) (k 1) = G₂.edge) :
    ∃ (S : ((Canon.InjectiveReplacement.obj
          (Functor.uncurry.obj (Codiagonal.obj (decalage C)))).obj (lineIndex r ⦋2⦌)) _⦋0⦌)
      (E : Fin 2 → ((total (decalage C) r) _⦋1⦌) _⦋0⦌),
      (∀ j, ((Canon.InjectiveReplacement.obj
            (Functor.uncurry.obj (Codiagonal.obj (decalage C)))).map
              (EdgePairs.piece r j)).app (op ⦋0⦌) S =
          ((Canon.InjectiveReplacement.unit
            (Functor.uncurry.obj (Codiagonal.obj (decalage C)))).app
              (lineIndex r ⦋1⦌)).app (op ⦋0⦌) (E j)) ∧
      (∃ (p p' w : hoCat ((obj (decalage C)).obj (r : SegalGamma))) (f : p ⟶ p') (f' : p' ⟶ w)
        (i₀ : p ≅ (realiseUnder e hC r).obj ⟨a₀, G₀⟩)
        (m : p' ≅ (realiseUnder e hC r).obj ⟨a₁, G₁⟩)
        (i₁ : w ≅ (realiseUnder e hC r).obj ⟨a₂, G₂⟩),
        HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_under hC (r : SegalGamma))).map f) =
            HoArrow.ofEdge (((lineZero _).app (op ⦋1⦌)).app (op ⦋0⦌) (E 0)) ∧
          HoPoint.arrow ((zeroFunctor (isCompleteNFoldSegal_under hC (r : SegalGamma))).map f') =
            HoArrow.ofEdge (((lineZero _).app (op ⦋1⦌)).app (op ⦋0⦌) (E 1)) ∧
          f ≫ m.hom = i₀.hom ≫
            (realiseUnder e hC r).map (BicatCoslice.homMk (X := ⟨a₀, G₀⟩) (Y := ⟨a₁, G₁⟩) g₁
              (triangleValue (h := isMarked_label hC (r : SegalGamma)) (ω := θ 0) (i := 0)
                (j := 1) (k := 2) (by decide) (by decide) (eqToHom (congrArg HoPoint.mk e₀₀))
                (eqToHom (congrArg HoPoint.mk e₀₁))
                (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 0) hs₀ ht₀))) ∧
          f' ≫ i₁.hom = m.hom ≫
            (realiseUnder e hC r).map (BicatCoslice.homMk (X := ⟨a₁, G₁⟩) (Y := ⟨a₂, G₂⟩) g₂
              (triangleValue (h := isMarked_label hC (r : SegalGamma)) (ω := θ 1) (i := 0)
                (j := 1) (k := 2) (by decide) (by decide) (eqToHom (congrArg HoPoint.mk e₁₀))
                (eqToHom (congrArg HoPoint.mk e₁₁))
                (HoPoint.edgeHom (p := ⟨_⟩) (q := ⟨_⟩) (k 1) hs₁ ht₁)))) ∧
      ∃ y : (LaxSpan.pairs (labelCells M r)) _⦋0⦌,
        SSet.π₀.mk ((EdgePairs.read (ej ≫ g) r).app (op ⦋0⦌) S) = SSet.π₀.mk y ∧
          (∀ j, (LaxSpan.half (labelCells M r) j ≫ LaxSpan.triangle (labelCells M r)).app
              (op ⦋0⦌) y = (q.app (Index.mk r (cellIndex 2 0))).app (op ⦋0⦌)
                (mapPoint (pinnedι ((C.obj (r : SegalGamma)).cells 1)) (θ j))) ∧
          ∀ j, (LaxSpan.half (labelCells M r) j ≫ LaxSpan.square (labelCells M r)).app
              (op ⦋0⦌) y = (q.app (Index.mk r (cellIndex 1 1))).app (op ⦋0⦌)
                (imageAt (pinnedι ((C.obj (r : SegalGamma)).cells 1)) (k j)) := by
  obtain ⟨pt, E, T, he, hs, hh, hv, hT⟩ := exists_conePair r e t x (fun j ↦ (hx j).symm) hm
  obtain ⟨p, p', w, f, f', i₀, m, i₁, hf, hf', hmid, hsq, hsq'⟩ :=
    exists_realisedPair e hC r t x hx hm hθ hk e₀₀ e₀₁ hs₀ ht₀ e₁₀ e₁₁ hs₁ ht₁ T
      fun j ↦ ⟨(hT j).1, (hT j).2.1⟩
  rw [(hT 0).2.2] at hf hmid
  rw [(hT 1).2.2] at hf' hmid
  have hD := Local.isTarget_of_isSymmetricMonoidalComplete hC
  obtain ⟨S, hS⟩ := EdgePairs.exists_twoPiece (isTarget_decalage hD) (isCartesian_decalage hD) r
    E hmid
  let W := decalageShift C ≫ Functor.whiskerLeft (onLevels shiftLevels) q
  refine ⟨S, E, hS, ⟨p, p', w, f, f', i₀, m, i₁, hf, hf', hsq, hsq'⟩,
    (EdgePairs.toLax M r).app (op ⦋0⦌) ((EdgePairs.map r W).app (op ⦋0⦌) pt),
    EdgePairs.π₀_mk_read_eq hej r hM hg S E hS pt hh hv, fun j ↦ ?_, fun j ↦ ?_⟩
  · refine (EdgePairs.app_app_of_comp_eq (EdgePairs.toLax_triangle r j) _).trans ?_
    refine (EdgePairs.app_app_of_comp_eq (EdgePairs.map_edge_assoc W j _) pt).trans ?_
    refine (congrArg ((shiftedValue W r 1 0).app (op ⦋0⦌)) (he j)).trans ?_
    refine (EdgePairs.app_app_of_comp_eq (shiftedValue_cone r e q 1 0) (t j)).trans ?_
    exact congrArg (fun z ↦ (q.app (Index.mk r (cellIndex 2 0))).app (op ⦋0⦌)
      (mapPoint (pinnedι ((C.obj (r : SegalGamma)).cells 1)) z)) (hθ j)
  · refine (EdgePairs.app_app_of_comp_eq (EdgePairs.toLax_square r j) _).trans ?_
    refine (EdgePairs.app_app_of_comp_eq (EdgePairs.map_square_assoc W j _) pt).trans ?_
    refine (congrArg ((shiftedValue W r 0 1).app (op ⦋0⦌)) (hs j)).trans ?_
    refine (EdgePairs.app_app_of_comp_eq (shiftedValue_cone r e q 0 1) (x j)).trans ?_
    exact congrArg (fun z ↦ (q.app (Index.mk r (cellIndex 1 1))).app (op ⦋0⦌)
      (imageAt (pinnedι ((C.obj (r : SegalGamma)).cells 1)) z)) (hk j)

end FusionFieldTheory.Codiagonal
