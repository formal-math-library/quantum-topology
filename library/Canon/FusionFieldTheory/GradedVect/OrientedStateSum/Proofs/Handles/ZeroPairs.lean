/-
Folds of pairs with a null part.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.NullHoms
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.SlabReadings
import Canon.Lemmas.TensorCat.Dual.CompositeExistence

/-!
# Folds of pairs with a null part

In a space over a hub of labels of two circles a cell from the pair of one circle with itself to
the unit is read by its two projections, and the reading of a pair with a zero object is a zero
object.  So when its first projection is null, so is its fold.

## Main results

* `FusionFieldTheory.Handles.isNullHom_fold`: **the fold of a pair with a null part is null.**
-/

open CategoryTheory CategoryTheory.Limits Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open TensorCat TensorCat.FinBimodCat
open FusionFieldTheory.Dualizable (pt)
open FusionFieldTheory.Boundary (cellsMarkMap)
open TensorCat.FinTensorCat (vect)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

variable {k : Type} [Field k] [PerfectField k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {e : (A.obj (0 : ℕ)).Obj}
  (hobj : P.obj (vect k) = gammaBase A e (1 : ℕ))
  (L : FinBimodCat k (vect k) (vect k) →
    ((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj)
  (hL : ∀ M, L M ≍ P.one M) {Q : FinBimodCat k (vect k) (vect k)}
  {V' B' : NUpleSimplicialSpace.{0} 2} (hV' : IsCompleteNFoldSegal V')
  (hB' : IsCompleteNFoldSegal B')
  (Θ : (A.obj (2 : ℕ)).homSpace (gammaBase A e (2 : ℕ)) (gammaBase A e (2 : ℕ)) ⟶ V')
  (Θ' : (A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ)) ⟶ B')
  (hΘ : ∀ K, IsWeakEquivalence (Θ.app K)) (hΘ' : ∀ K, IsWeakEquivalence (Θ'.app K))
  {χ : Fin 2 → (V' ⟶ B')} {χm : V' ⟶ B'}
  (hχ : ∀ β, labelHubMap e (SegalGamma.segalMorphism 2 β) ≫ Θ' = Θ ≫ χ β)
  (hχm : labelHubMap e SegalGamma.fold ≫ Θ' = Θ ≫ χm)
  {Y Y' : SimplicialObject (SimplicialObject SSet.{0})} {hr : ∀ a, IsSegalSpace (Y.obj a)}
  {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)} {hr' : ∀ a, IsSegalSpace (Y'.obj a)}
  {hc' : ∀ b, IsSegalSpace (Y' ⋙ (evaluation _ _).obj b)} (ψ : Y ⟶ V'.cells 1)
  (ψ' : Y' ⟶ B'.cells 1) (hψ' : IsCartesianOnEdges ψ')
  {g : Fin 2 → (Y ⟶ Y')} {gm : Y ⟶ Y'}
  (hg : ∀ β, g β ≫ ψ' = ψ ≫ HigherCat.Bridge.cellsMap 1 (χ β))
  (hgm : gm ≫ ψ' = ψ ≫ HigherCat.Bridge.cellsMap 1 χm)
  (a : Bool → MarkedBicat (isMarked_pinned hr hc))

include hobj hL hV' hΘ hΘ' hχ hχm hψ' hg hgm in
/-- **The fold of a pair with a null part is null**: a cell from the pair of a circle with itself
to the unit whose first projection is null has a null fold. -/
theorem isNullHom_fold
    (hM : ∀ (i : Bool) β, Nonempty (Bicategory.Equivalence
      ((cellsMarkMap (isCompleteNFoldSegal_homSpace P.complete _ _) hB' Θ').pseudofunctor.obj
        (pt (isCompleteNFoldSegal_homSpace P.complete _ _)
          (L (cond i Q (regular (vect k))))))
      ((markMapToHub hB' hr' hc' ψ').pseudofunctor.obj
        ((pinnedMarkMap (g β) hr hc hr' hc').pseudofunctor.obj (a i)))))
    {l l' : a true ⟶ a false} {θ : l ⟶ l'}
    (h : IsNullHom (((pinnedMarkMap (g 0) hr hc hr' hc').pseudofunctor.toPrelaxFunctor.mapFunctor
      (a true) (a false)).map θ)) :
    IsNullHom (((pinnedMarkMap gm hr hc hr' hc').pseudofunctor.toPrelaxFunctor.mapFunctor
      (a true) (a false)).map θ) := by
  obtain ⟨Q₂, ⟨c⟩⟩ := FinBimodCat.exists_composite Q Q
  obtain ⟨N, κ, hκ, hW, hW₀, E, Em, hE, -, heq⟩ := exists_slabReadings P hobj L hL c hV' hB' Θ Θ'
    hΘ hΘ' hχ hχm ψ ψ' hg hgm a (f := id) Function.surjective_id hM
  obtain ⟨hEβ, hEm⟩ := heq hψ' true false
  have := hEβ 0
  obtain ⟨η⟩ := hE true false
  let G := fun f => (pinnedMarkMap f hr hc hr' hc').pseudofunctor.toPrelaxFunctor.mapFunctor
    (a true) (a false)
  obtain ⟨Z, hZ, u, v, huv⟩ := (IsNullHom.map_iff ((E 0).hom true false)).2 h
  let y := ((E 1).hom true false).map ((G (g 1)).map θ)
  obtain ⟨R, hR⟩ : ∃ R : Q₂ ⟶ Q, c.IsInduced (Composite.rightUnit Q) (𝟙 Q)
      (((E 1).hom true false).obj ((G (g 1)).obj l')) R :=
    c.isRelativeDeligneProduct.exists_isInducedFunctor Q.isFiniteAbelian.abelian
      c.isBimoduleBalanced (Composite.rightUnit Q).isBimoduleBalanced Q₂.leftAction_bilinear.1
      Q₂.rightAction_bilinear.1 Q.leftAction_bilinear.1 Q.rightAction_bilinear.1 (𝟙 Q) _
  obtain ⟨i⟩ := hW _ _ _ (IsInducedFunctor.comp hR (isInducedFunctor_ofRightAction
    Q.rightAction_bilinear (regular (vect k)).rightAction_bilinear Z))
  have hpair : IsZero ((N true false).obj (Z, ((E 1).hom true false).obj ((G (g 1)).obj l'))) :=
    ((precomp (regular (vect k)) R).map_isZero hZ).of_iso
      ((N true false).mapIso (Iso.prod (λ_ Z).symm (ρ_ _).symm) ≪≫ i)
  refine (IsNullHom.map_iff (Em.hom true false)).1
    ((IsNullHom.iff_of_arrowIso (Arrow.isoMk (η.app l) (η.app l') (η.hom.naturality θ).symm)).1 ?_)
  exact ⟨_, hpair, (N true false).map (Prod.mkHom u y), (N true false).map (Prod.mkHom v (𝟙 _)),
    ((N true false).map_comp _ _).symm.trans
      (congrArg (N true false).map (Prod.ext huv (Category.comp_id y)))⟩

end FusionFieldTheory.Handles
