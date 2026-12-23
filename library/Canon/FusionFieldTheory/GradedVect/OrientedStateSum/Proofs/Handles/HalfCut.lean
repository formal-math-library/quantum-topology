/-
The label of a cut half from the components of the cells of its two sides.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutHalfLabel
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutMorphism
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SquarePaths
import Canon.Lemmas.HigherCat.ClosedCellsStrict

/-!
# A cut half read by the squares of its sides

Let the 1-morphisms of vector spaces go by a weak equivalence to a space with cells, squares
going to their images by another one, as in the closed cells of a resolution.  A triangle there
with its middle vertex on the leg of the regular bimodule category, and the cells of whose two
sides are in the components of the images of the squares of `t` and `s`, has a long side labelled
by `t ≫ s`, up to the identifications of its outer vertices.

## Main results

* `FusionFieldTheory.Handles.π₀_mk_eq_arrow_of_cell`: a side from the component of its cell.
* `FusionFieldTheory.Handles.exists_legsLabel_iso_cutHalf`: **the label of a cut half.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

open HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open TensorCat.FinTensorCat (vect)
open TensorCat.FinBimodCat (regular)
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)

variable {k : Type} [Field k] [PerfectField k] [IsAlgClosed k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
  {W : NUpleSimplicialSpace.{0} 2}
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)) ⟶ W)
  (hΦ : ∀ K, IsWeakEquivalence (Φ.app K)) {S : SSet.{0}}
  (cell : W.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))) ⟶ S)
  (η : ((A.obj (1 : ℕ)).curry _⦋1⦌).obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))) ⟶ S)
  (hη : IsWeakEquivalence η)
  (hcell : Φ.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))) ≫ cell =
    (homSpaceArrow (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k))).app
      (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1))) ≫ η)

/-- The component of the image of the square of a 2-morphism. -/
abbrev squareComponentImage {M N : FinBimodCat k (vect k) (vect k)} (s : M ⟶ N) : SSet.π₀ S :=
  SSet.π₀.mk (η.app (op ⦋0⦌)
    (objMap (doubleArrowMap (A.obj (1 : ℕ)) (P.one M) (P.one N)) (P.two s)))

include hη hΦ hcell in
/-- An arrow whose cell has the component of the square of `s` has that of the arrow of `s`. -/
theorem π₀_mk_eq_arrow_of_cell {M N : FinBimodCat k (vect k) (vect k)} (s : M ⟶ N)
    (z : ((W.curry _⦋1⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (h : SSet.π₀.mk (cell.app (op ⦋0⦌) z) = squareComponentImage P η s) :
    SSet.π₀.mk z = SSet.π₀.mk ((((curryMap Φ).app (op ⦋1⦌)).app (op (zeroIndex 1))).app (op ⦋0⦌)
      (objMap (homSpaceArrow (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)))
        (P.one M) (P.one N)) (P.two s))) :=
  π₀_mk_eq_of_π₀_mk_square P Φ hΦ cell η hη hcell z _ h

variable {M Q : FinBimodCat k (vect k) (vect k)}
  {F G H : (Fin 1 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  {f : F ⟶ W.curry _⦋0⦌} {g : G ⟶ W.curry _⦋0⦌}
  {h : H ⟶ W.curry _⦋0⦌}
  {a : (Functor.const _).obj Δ[0] ⟶ F} {c : (Functor.const _).obj Δ[0] ⟶ G}
  {d : (Functor.const _).obj Δ[0] ⟶ H}
  (ha : a ≫ f = (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k))).objPoint (P.one M) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (hc : c ≫ g = (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k))).objPoint
    (P.one (regular (vect k))) ≫ (curryMap Φ).app (op ⦋0⦌))
  (hd : d ≫ h = (oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k))).objPoint (P.one Q) ≫
    (curryMap Φ).app (op ⦋0⦌))
  (kW : ∀ K, SSet.KanComplex (W.obj K))
  (kF : ∀ K, SSet.KanComplex (F.obj K)) (cF : ∀ K, IsWeakEquivalence (toUnit (F.obj K)))
  (kG : ∀ K, SSet.KanComplex (G.obj K)) (cG : ∀ K, IsWeakEquivalence (toUnit (G.obj K)))
  (kH : ∀ K, SSet.KanComplex (H.obj K)) (cH : ∀ K, IsWeakEquivalence (toUnit (H.obj K)))

include hη hΦ hcell ha hc hd kW kF cF kG cG kH cH in
/-- **The label of a cut half.** When the cells of the two sides of a triangle, whose middle
vertex is on the regular leg, have the components of the squares of `t` and `s`, the long side
with constant paths is labelled by `(u ≫ t) ≫ (s ≫ v)` for equivalences `u` and `v`. -/
theorem exists_legsLabel_iso_cutHalf (t : M ⟶ regular (vect k)) (s : regular (vect k) ⟶ Q)
    (T : ((W.curry _⦋2⦌).obj (op (zeroIndex 1))) _⦋0⦌)
    (v₀ : (F.obj (op (zeroIndex 1))) _⦋0⦌) (v₁ : (G.obj (op (zeroIndex 1))) _⦋0⦌)
    (v₂ : (H.obj (op (zeroIndex 1))) _⦋0⦌)
    (hT : ((triangleCorners W).app (op (zeroIndex 1))).app (op ⦋0⦌) T =
      ((f ⊗ₘ (g ⊗ₘ h)).app (op (zeroIndex 1))).app (op ⦋0⦌) (v₀, (v₁, v₂)))
    (ht : SSet.π₀.mk (cell.app (op ⦋0⦌)
          (((W.curry.δ 2).app (op (zeroIndex 1))).app (op ⦋0⦌) T)) = squareComponentImage P η t)
    (hs : SSet.π₀.mk (cell.app (op ⦋0⦌)
          (((W.curry.δ 0).app (op (zeroIndex 1))).app (op ⦋0⦌) T)) = squareComponentImage P η s)
    (h₁ : (W.ends.app (op (zeroIndex 1))).app (op ⦋0⦌)
        (((W.curry.δ 1).app (op (zeroIndex 1))).app (op ⦋0⦌) T) =
      ((f ⊗ₘ h).app (op (zeroIndex 1))).app (op ⦋0⦌) (v₀, v₂)) :
    ∃ (u : M ⟶ M) (v : Q ⟶ Q),
      (∃ u' : M ⟶ M, Nonempty (u ≫ u' ≅ 𝟙 M) ∧ Nonempty (u' ≫ u ≅ 𝟙 M)) ∧
      (∃ v' : Q ⟶ Q, Nonempty (v ≫ v' ≅ 𝟙 Q) ∧ Nonempty (v' ≫ v ≅ 𝟙 Q)) ∧
      Nonempty ((legsLabel P Φ ha hd).obj ((u ≫ t) ≫ (s ≫ v)) ≅
        hoCat.mk (hoPullback.vertex (f := W.ends.app (op (zeroIndex 1)))
          (g := (f ⊗ₘ h).app (op (zeroIndex 1)))
          (((W.curry.δ 1).app (op (zeroIndex 1))).app (op ⦋0⦌) T) (v₀, v₂) h₁)) := by
  have hv : ∀ (i : Fin 3) (j : Fin 2) (l : Fin 3),
      SimplexCategory.const ⦋0⦌ ⦋2⦌ l =
        SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.δ i →
      (((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app
        (op (zeroIndex 1))).app (op ⦋0⦌)
          (((W.curry.δ i).app (op (zeroIndex 1))).app (op ⦋0⦌) T)) =
        ((W.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ l).op).app
          (op (zeroIndex 1))).app (op ⦋0⦌) T := fun i j l e => (vertex_face T e).symm
  have h₂ : (W.ends.app (op (zeroIndex 1))).app (op ⦋0⦌)
        (((W.curry.δ 2).app (op (zeroIndex 1))).app (op ⦋0⦌) T) =
      ((f ⊗ₘ g).app (op (zeroIndex 1))).app (op ⦋0⦌) (v₀, v₁) :=
    Prod.ext ((hv 2 0 0 (by decide)).trans (congrArg Prod.fst hT :))
      ((hv 2 1 1 (by decide)).trans (congrArg (fun p => p.2.1) hT :))
  have h₀ : (W.ends.app (op (zeroIndex 1))).app (op ⦋0⦌)
        (((W.curry.δ 0).app (op (zeroIndex 1))).app (op ⦋0⦌) T) =
      ((g ⊗ₘ h).app (op (zeroIndex 1))).app (op ⦋0⦌) (v₁, v₂) :=
    Prod.ext ((hv 0 0 1 (by decide)).trans (congrArg (fun p => p.2.1) hT :))
      ((hv 0 1 2 (by decide)).trans (congrArg (fun p => p.2.2) hT :))
  let o : (legsComp f g h : NUpleSimplicialSpace.{0} 1).Obj :=
    hoPullback.vertex (f := (triangleCorners W).app (op (zeroIndex 1)))
      (g := (f ⊗ₘ (g ⊗ₘ h)).app (op (zeroIndex 1))) T (v₀, (v₁, v₂)) hT
  have e₂ := (congrArg ((hoPullback.fst _ _).app (op ⦋0⦌))
    (legsFirst_vertex f g h (zeroIndex 1) T v₀ v₁ v₂ hT h₂)).trans
      (hoPullback.fst_app_vertex _ _ h₂)
  have e₀ := (congrArg ((hoPullback.fst _ _).app (op ⦋0⦌))
    (legsSecond_vertex f g h (zeroIndex 1) T v₀ v₁ v₂ hT h₀)).trans
      (hoPullback.fst_app_vertex _ _ h₀)
  obtain ⟨u, v, hu, hv', ⟨i⟩⟩ := exists_legsLabel_iso_cut P Φ ha hc hd kW hΦ kF cF kG cG kH cH t s o
    ((congrArg SSet.π₀.mk e₂).trans (π₀_mk_eq_arrow_of_cell P Φ hΦ cell η hη hcell t _ ht))
    ((congrArg SSet.π₀.mk e₀).trans (π₀_mk_eq_arrow_of_cell P Φ hΦ cell η hη hcell s _ hs))
  exact ⟨u, v, hu, hv', ⟨i ≪≫ eqToIso (congrArg hoCat.mk
    (legsComposite_vertex f g h (zeroIndex 1) T v₀ v₁ v₂ hT h₁))⟩⟩

end FusionFieldTheory.Handles
