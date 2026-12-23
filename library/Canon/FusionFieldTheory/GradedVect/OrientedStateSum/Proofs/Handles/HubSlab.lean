/-
The readings of a slab with two circles at marks of its hub.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabReadings
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.PairImages

/-!
# A slab with two circles in its hub

At marks of a hub of labels of pairs whose projections are the label of a circle or the unit, the
functor of pairs takes the readings of the two projections of a 1-morphism to that of its fold.
So marks over the hub, as those of coloured slices, are read in pairs through
`FusionFieldTheory.Handles.exists_pairImages`.

* `FusionFieldTheory.Handles.exists_hubSlab`: **the readings at marks of the hub.**
-/

open CategoryTheory Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open TensorCat TensorCat.FinBimodCat
open FusionFieldTheory.Dualizable (pt isMarked_cells)
open FusionFieldTheory.Boundary (cellsMarkMap)
open TensorCat.FinTensorCat (vect)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {e : (A.obj (0 : ℕ)).Obj}
  (hobj : P.obj (vect k) = gammaBase A e (1 : ℕ))
  (L : FinBimodCat k (vect k) (vect k) →
    ((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
  (hL : ∀ M, L M ≍ P.one M) {Q Q₂ : FinBimodCat k (vect k) (vect k)} (c : Composite Q Q Q₂)
  {V' B' : NUpleSimplicialSpace.{0} 2} (hV' : IsCompleteNFoldSegal V')
  (hB' : IsCompleteNFoldSegal B')
  (Θ : (A.obj (2 : ℕ)).homSpace (gammaBase A e (2 : ℕ)) (gammaBase A e (2 : ℕ)) ⟶ V')
  (Θ' : (A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ)) ⟶ B')
  (hΘ : ∀ K, IsWeakEquivalence (Θ.app K)) (hΘ' : ∀ K, IsWeakEquivalence (Θ'.app K))
  {χ : Fin 2 → (V' ⟶ B')} {χm : V' ⟶ B'}
  (hχ : ∀ β, labelHubMap e (SegalGamma.segalMorphism 2 β) ≫ Θ' = Θ ≫ χ β)
  (hχm : labelHubMap e SegalGamma.fold ≫ Θ' = Θ ≫ χm)
  {ι : Type} (a : ι → MarkedBicat (isMarked_cells hV')) {f : ι → Bool}
  (hf : Function.Surjective f)

include hobj hL hΘ hΘ' hχ hχm hf in
/-- **The readings of a slab with two circles at marks of its hub.** -/
theorem exists_hubSlab
    (hM : ∀ i β, Nonempty (Bicategory.Equivalence
      ((cellsMarkMap (isCompleteNFoldSegal_homSpace P.complete _ _) hB' Θ').pseudofunctor.obj
        (pt (isCompleteNFoldSegal_homSpace P.complete _ _)
          (L (cond (f i) Q (regular (vect k))))))
      ((cellsMarkMap hV' hB' (χ β)).pseudofunctor.obj (a i)))) :
    ∃ (N : ∀ i j : Bool,
        (cond i Q (regular (vect k)) ⟶ cond j Q (regular (vect k))) ×
          (cond i Q (regular (vect k)) ⟶ cond j Q (regular (vect k))) ⥤
            (cond i Q₂ (regular (vect k)) ⟶ cond j Q₂ (regular (vect k))))
      (κ : ∀ (x : (Q ⟶ regular (vect k)) × (Q ⟶ regular (vect k)))
          (u : (regular (vect k) ⟶ regular (vect k)) × (regular (vect k) ⟶ regular (vect k))),
          (N true false).obj x ≫ (N false false).obj u ≅
            (N true false).obj (x.1 ≫ u.1, x.2 ≫ u.2)),
      (∀ {x x' : (Q ⟶ regular (vect k)) × (Q ⟶ regular (vect k))} (φ : x ⟶ x')
          {u u' : (regular (vect k) ⟶ regular (vect k)) × (regular (vect k) ⟶ regular (vect k))}
          (η : u ⟶ u'),
        ((N true false).map φ ▷ (N false false).obj u ≫
            (N true false).obj x' ◁ (N false false).map η) ≫ (κ x' u').hom =
          (κ x u).hom ≫ (N true false).map
            (Prod.mkHom (φ.1 ▷ u.1 ≫ x'.1 ◁ η.1) (φ.2 ▷ u.2 ≫ x'.2 ◁ η.2))) ∧
      (∀ x y R, c.IsInduced (Composite.leftUnit (regular (vect k))) x y R →
        Nonempty ((N true false).obj (x, y) ≅ R)) ∧
      (∀ φ : ((N false false).obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))) :
            regular (vect k) ⟶ regular (vect k)) ⟶
          (N false false).obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))),
        ∃ r : k, φ = r • 𝟙 ((N false false).obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))) :
            regular (vect k) ⟶ regular (vect k))) ∧
      ∃ (E : ∀ β, HomReading
          (fun i => (cellsMarkMap hV' hB' (χ β)).pseudofunctor.obj (a i))
          fun i => cond (f i) Q (regular (vect k)))
        (Em : HomReading (fun i => (cellsMarkMap hV' hB' χm).pseudofunctor.obj (a i))
          fun i => cond (f i) Q₂ (regular (vect k))),
        (∀ i j, Nonempty
          (((cellsMarkMap hV' hB' (χ 0)).pseudofunctor.toPrelaxFunctor.mapFunctor
              (a i) (a j) ⋙ (E 0).hom i j).prod'
            ((cellsMarkMap hV' hB' (χ 1)).pseudofunctor.toPrelaxFunctor.mapFunctor
              (a i) (a j) ⋙ (E 1).hom i j) ⋙ N (f i) (f j) ≅
          (cellsMarkMap hV' hB' χm).pseudofunctor.toPrelaxFunctor.mapFunctor
              (a i) (a j) ⋙ Em.hom i j)) ∧
        ∀ β i j (l : (cellsMarkMap hV' hB' (χ β)).pseudofunctor.obj (a i) ⟶
            (cellsMarkMap hV' hB' (χ β)).pseudofunctor.obj (a j))
          (s : cond (f i) Q (regular (vect k)) ⟶ cond (f j) Q (regular (vect k)))
          (w : (((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ))
              (gammaBase A e (1 : ℕ))).homSpace
            (L (cond (f i) Q (regular (vect k)))) (L (cond (f j) Q (regular (vect k))))).Obj)
          (z : (B'.obj (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))) _⦋0⦌), w ≍ P.two s →
          SSet.π₀.mk (mapPoint (pinnedι (B'.cells 1)) l.edge) = edgePlace z →
          SSet.π₀.mk z = SSet.π₀.mk ((Θ'.app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app
            (op ⦋0⦌) (((TCPresentation.homSpaceArrow
              ((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))) _ _).app
                (op (zeroIndex 1))).app (op ⦋0⦌) w)) →
          ∃ (u : cond (f i) Q (regular (vect k)) ⟶ cond (f i) Q (regular (vect k)))
            (v : cond (f j) Q (regular (vect k)) ⟶ cond (f j) Q (regular (vect k))),
            CobordismLow.DimensionTwo.DualPart.IsInvertible u ∧
              CobordismLow.DimensionTwo.DualPart.IsInvertible v ∧
              Nonempty (((E β).hom i j).obj l ≅ u ≫ s ≫ v) := by
  refine (exists_slabReadings P hobj L hL c hV' hB' Θ Θ' hΘ hΘ' hχ hχm (𝟙 (V'.cells 1))
    (𝟙 (B'.cells 1))
    (g := fun β => HigherCat.Bridge.cellsMap 1 (χ β)) (gm := HigherCat.Bridge.cellsMap 1 χm)
    (hr := fun a => hV'.1.1.isSegalSpace_cells_row (by omega) a)
    (hc := fun b => hV'.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (hr' := fun a => hB'.1.1.isSegalSpace_cells_row (by omega) a)
    (hc' := fun b => hB'.1.1.isSegalSpace_cells_column one_pos (by omega) b)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm) a hf
    ?_).imp fun N h => ?_
  exact hM
  obtain ⟨κ, h₁, h₂, h₃, E, Em, h₄, h₅, -⟩ := h
  exact ⟨κ, h₁, h₂, h₃, E, Em, h₄, h₅⟩

end FusionFieldTheory.Handles
