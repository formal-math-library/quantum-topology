/-
The reading of the point, the middle circle and the end of a sphere.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.DeadTarget
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedSides
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.JoinedValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutEdgeReading

/-!
# The reading of a sphere at its cut

The end of every surface of one circle lies in the hub at the regular bimodule category, for
values at the base of those following the changes of label, and so does the object of a point with
invertible circle.  So a middle circle at a bimodule category `Q`
is read, with the point and the end, in bimodule functors at `regular`, `Q`, `regular`, by
equivalences, and the circle of the point is read as the identity.

## Main results

* `FusionFieldTheory.CosliceTwo.exists_hubAt`: the hub at the point named by the presentation.
* `FusionFieldTheory.CosliceTwo.SquareValues.exists_cutReading`: **the reading at given ends.**
* `FusionFieldTheory.CosliceTwo.SquareValues.exists_sphereWitness`: **at the values of a presented
  target.**
-/

open CategoryTheory CategoryTheory.Bicategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open TensorCat TensorCat.FinBimodCat
open FusionFieldTheory.Dualizable (pt twoPt isMarked_cells)
open FusionFieldTheory.Boundary (cellsMarkMap)
open FusionFieldTheory.Handles (HomReading hubMap markMapToHub twoReading labelHubMap)
open TensorCat.FinTensorCat (vect)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A) {C : FinTensorCat.{0, 0, 1} k} {g : (A.obj (1 : ℕ)).Obj}
  (hobj : P.obj C = g) {H : NUpleSimplicialSpace.{0} 2} (hH : IsCompleteNFoldSegal H)
  (Θ : (A.obj (1 : ℕ)).homSpace g g ⟶ H) (hΘ : ∀ K, IsWeakEquivalence (Θ.app K))

include hobj hΘ in
/-- The hub of the arrows at a point named by the presentation, read at its name: the images of
the bimodule categories are those of their labels. -/
theorem exists_hubAt : ∃ Φ : oneHom (A.obj (1 : ℕ)) (P.obj C) (P.obj C) ⟶ H,
    (∀ K, IsWeakEquivalence (Φ.app K)) ∧
    (∀ {T : NUpleSimplicialSpace.{0} 2} (c : H ⟶ T) (ξ : (A.obj (1 : ℕ)).curry _⦋1⦌ ⟶ T),
      Θ ≫ c = TCPresentation.homSpaceArrow (A.obj (1 : ℕ)) g g ≫ ξ →
        Φ ≫ c = TCPresentation.homSpaceArrow (A.obj (1 : ℕ)) (P.obj C) (P.obj C) ≫ ξ) ∧
    ∀ (L : FinBimodCat k C C → ((A.obj (1 : ℕ)).homSpace g g).Obj), (∀ M, L M ≍ P.one M) →
      ∀ M, (cellsMarkMap (isCompleteNFoldSegal_homSpace P.complete g g) hH Θ).pseudofunctor.obj
          (pt (isCompleteNFoldSegal_homSpace P.complete g g) (L M)) =
        (hubMap P hH Φ).pseudofunctor.obj (twoPt P M) := by
  subst hobj
  refine ⟨Θ, hΘ, fun _ _ h ↦ h, fun L hL M ↦ ?_⟩
  rw [eq_of_heq (hL M)]
  rfl

omit P hobj hΘ in
/-- Readings take invertible 1-morphisms to invertible ones. -/
theorem isInvertible_homReading_obj {S T : Type*} [Bicategory S] [Bicategory T] {ι : Type*}
    {a : ι → S} {c : ι → T} (E : HomReading a c) {i j : ι} {f : a i ⟶ a j} (hf : IsInvertible f) :
    IsInvertible ((E.hom i j).obj f) := by
  obtain ⟨f', ⟨u⟩, ⟨v⟩⟩ := hf
  exact ⟨(E.hom j i).obj f', ⟨E.idIso i ≪≫ (E.hom i i).mapIso u ≪≫ (E.compIso f f').symm⟩,
    ⟨E.compIso f' f ≪≫ (E.hom j j).mapIso v ≪≫ (E.idIso j).symm⟩⟩

/-- An invertible 1-morphism gives an equivalence between the images of its ends. -/
theorem nonempty_equivalence_obj_of_isInvertible {S T : Type*} [Bicategory S] [Bicategory T]
    (G : Pseudofunctor S T) {a b : S} {f : a ⟶ b} (hf : IsInvertible f) :
    Nonempty (G.obj b ≌ G.obj a) := by
  obtain ⟨f', ⟨u⟩, ⟨v⟩⟩ := hf
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    ((G.mapId b).symm ≪≫ G.map₂Iso v.symm ≪≫ G.mapComp f' f)
    ((G.mapComp f f').symm ≪≫ G.map₂Iso u.symm ≪≫ G.mapId a)⟩

namespace SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)
  {hr : ∀ a, IsSegalSpace ((stepSpace Y).obj a)}
  {hc : ∀ b, IsSegalSpace (stepSpace Y ⋙ (evaluation _ _).obj b)}
  (p : ((surfaces Z m z).obj (op ⦋0⦌)) _⦋0⦌)
  {Φ : oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)) ⟶ H}
  (hΦ : ∀ K, IsWeakEquivalence (Φ.app K)) (ψ : stepSpace Y ⟶ H.cells 1)
  (hψ : IsCartesianOnEdges ψ)
  (hinv : IsInvertible (V.pointCircle (hW := isMarked_pinned hr hc) p))
  (hend : Nonempty ((hubMap P hH Φ).pseudofunctor.obj (twoPt P (regular (vect k))) ≌
    (markMapToHub hH hr hc ψ).pseudofunctor.obj (V.pointEnd p)))
  (b : MarkedBicat (isMarked_pinned hr hc)) (Q : FinBimodCat k (vect k) (vect k))
  (hQ : Nonempty ((hubMap P hH Φ).pseudofunctor.obj (twoPt P Q) ≌
    (markMapToHub hH hr hc ψ).pseudofunctor.obj b))

omit hobj hΘ Θ C g in
include hΦ hψ hinv hend hQ in
/-- **The reading at the point, a circle and the end**: by equivalences, in bimodule functors at
`regular`, `Q`, `regular`, with the circle of the point read as the identity; carried to the hub
it is the map of the space conjugated along the equivalences of the marks. -/
theorem exists_cutReading :
    ∃ (e : ∀ i : Fin 3, Bicategory.Equivalence
        ((hubMap P hH Φ).pseudofunctor.obj (twoPt P (![regular (vect k), Q, regular (vect k)] i)))
        ((markMapToHub hH hr hc ψ).pseudofunctor.obj (![V.pointObj p, b, V.pointEnd p] i)))
      (E : HomReading ![V.pointObj (hW := isMarked_pinned hr hc) p, b, V.pointEnd p]
        ![regular (vect k), Q, regular (vect k)]),
      (∀ i j, Nonempty (E.hom i j ⋙
          (twoReading P ![regular (vect k), Q, regular (vect k)]).hom i j ⋙
            (hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ≅
        (markMapToHub hH hr hc ψ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
          HomReading.conjFunctor (e i) (e j))) ∧
      (∀ i j, (E.hom i j).IsEquivalence) ∧
      Nonempty ((E.hom 0 2).obj (V.pointCircle p) ≅ 𝟙 (regular (vect k))) := by
  obtain ⟨eT⟩ := hend
  obtain ⟨eS⟩ := nonempty_equivalence_obj_of_isInvertible
    (markMapToHub hH hr hc ψ).pseudofunctor hinv
  have hne : ∀ i : Fin 3, Nonempty (Bicategory.Equivalence
      ((hubMap P hH Φ).pseudofunctor.obj (twoPt P (![regular (vect k), Q, regular (vect k)] i)))
      ((markMapToHub hH hr hc ψ).pseudofunctor.obj (![V.pointObj p, b, V.pointEnd p] i))) := by
    intro i
    fin_cases i
    exacts [⟨Canon.AdjointEquivalence.trans eT eS⟩, hQ, ⟨eT⟩]
  let e := fun i ↦ (hne i).some
  obtain ⟨E, hE⟩ := Handles.exists_bimoduleReading P hH Φ hΦ ψ _ _ e
  have hEq : ∀ i j, (E.hom i j).IsEquivalence := fun i j ↦ by
    obtain ⟨t⟩ := hE i j
    have h₁ := Handles.isEquivalence_hubMap P hH Φ hΦ
      (twoPt P (![regular (vect k), Q, regular (vect k)] i))
      (twoPt P (![regular (vect k), Q, regular (vect k)] j))
    have h₂ : ((markMapToHub hH hr hc ψ).pseudofunctor.toPrelaxFunctor.mapFunctor
        (![V.pointObj p, b, V.pointEnd p] i) (![V.pointObj p, b, V.pointEnd p] j)).IsEquivalence :=
      isEquivalence_homFunctor_of_isCartesianOnEdges hr hc
        (fun a ↦ hH.1.1.isSegalSpace_cells_row (by omega) a)
        (fun b ↦ hH.1.1.isSegalSpace_cells_column one_pos (by omega) b) hψ _ _
    have h₃ := HomReading.isEquivalence_conjFunctor (e i) (e j)
    have := Functor.isEquivalence_of_iso t.symm
    exact Functor.isEquivalence_of_comp_right (E.hom i j)
      ((twoReading P _).hom i j ⋙
        (hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _)
  exact ⟨e, E, hE, hEq, Handles.nonempty_iso_id_of_isInvertible_vect
    (isInvertible_homReading_obj E (i := 0) (j := 2) hinv)⟩

end SquareValues

end FusionFieldTheory.CosliceTwo

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
  {z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {y : ((stepCells Z 0 ⦋1⦌).obj (op (zeroIndex 2))) _⦋0⦌}
  {V : ∀ m : ℕ, SquareValues (endsDomain Z m (totalPoint Z m (unitPointAt z₀ m)))
    (closedSteps (Z := Z) m (unitStep y m))}
  (hV : ∀ {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ)),
    IsCarried (V m) (V m')
      (endsLabel f (levelsFamily_map_totalPoint f (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)))
      (closedLabel f y))
  {k : Type} [Field k] [PerfectField k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
  {e : (A.obj (0 : ℕ)).Obj} (hobj : P.obj (vect k) = gammaBase A e (1 : ℕ))
  {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (hC : ∀ m : SegalGamma, IsCompleteNFoldSegal (relHom (F.map (SegalGamma.unitHom m))))
  {Θ : ∀ m : SegalGamma, (A.obj m).homSpace (gammaBase A e m) (gammaBase A e m) ⟶
    relHom (F.map (SegalGamma.unitHom m))}
  (hΘ : ∀ m K, IsWeakEquivalence ((Θ m).app K))
  (hΘn : ∀ {m m' : SegalGamma} (f : m ⟶ m'), labelHubMap e f ≫ Θ m' =
    Θ m ≫ relHomMap (𝟙 _) (F.map f) (Handles.map_unitHom_comp F f))
  (ω : HigherCat.Bridge.ofGammaSpace Z ⟶ F)
  (hω : IsCartesianOnEdges (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
    (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _))))
  {U : SquareValues (endsDomain Z 1 (totalPoint Z 1 (unitPointAt z₀ 1)))
    (closedSteps (Z := Z) 1 (unitStep y 1))}
  (hU : U.base = (V 1).base)

include hV hobj hC hΘ hΘn hω hU in
/-- **The reading of a sphere at the values of a presented target.** In one hub, at a point with
invertible circle and a middle circle at `Q`, the point, the circle and the end are read by
equivalences at `regular`, `Q`, `regular`, the circle of the point as the identity, for values
with the base of those following the changes of label. -/
theorem exists_sphereWitness :
    let hs := isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ
    let G := markMapToHub (hC (1 : ℕ)) hs.1 hs.2 (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
      (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _)))
    ∃ Φ : oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)) ⟶
        relHom (F.map (SegalGamma.unitHom ((1 : ℕ) : SegalGamma))),
      (∀ K, IsWeakEquivalence (Φ.app K)) ∧
      (∀ {T : NUpleSimplicialSpace.{0} 2}
          (c : relHom (F.map (SegalGamma.unitHom ((1 : ℕ) : SegalGamma))) ⟶ T)
          (ξ : (A.obj (1 : ℕ)).curry _⦋1⦌ ⟶ T),
        Θ (1 : ℕ) ≫ c = TCPresentation.homSpaceArrow (A.obj (1 : ℕ))
            (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ)) ≫ ξ →
          Φ ≫ c =
            TCPresentation.homSpaceArrow (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)) ≫ ξ) ∧
      (∀ (L : FinBimodCat k (vect k) (vect k) →
          ((A.obj (1 : ℕ)).homSpace (gammaBase A e (1 : ℕ)) (gammaBase A e (1 : ℕ))).Obj),
        (∀ M, L M ≍ P.one M) → ∀ M,
          (cellsMarkMap (isCompleteNFoldSegal_homSpace P.complete _ _) (hC (1 : ℕ))
              (Θ (1 : ℕ))).pseudofunctor.obj
            (pt (isCompleteNFoldSegal_homSpace P.complete _ _) (L M)) =
          (hubMap P (hC (1 : ℕ)) Φ).pseudofunctor.obj (twoPt P M)) ∧
      ∀ (p : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋0⦌)) _⦋0⦌),
        IsInvertible (U.pointCircle (hW := isMarked_pinned hs.1 hs.2) p) →
        ∀ (b : MarkedBicat (isMarked_pinned hs.1 hs.2)) (Q : FinBimodCat k (vect k) (vect k)),
        Nonempty ((hubMap P (hC (1 : ℕ)) Φ).pseudofunctor.obj (twoPt P Q) ≌
          G.pseudofunctor.obj b) →
        ∃ (eT : ∀ i : Fin 3, Bicategory.Equivalence
            ((hubMap P (hC (1 : ℕ)) Φ).pseudofunctor.obj
              (twoPt P (![regular (vect k), Q, regular (vect k)] i)))
            (G.pseudofunctor.obj (![U.pointObj p, b, U.pointEnd p] i)))
          (E : HomReading ![U.pointObj (hW := isMarked_pinned hs.1 hs.2) p, b,
              U.pointEnd p] ![regular (vect k), Q, regular (vect k)]),
          (∀ i j, Nonempty (E.hom i j ⋙
              (twoReading P ![regular (vect k), Q, regular (vect k)]).hom i j ⋙
                (hubMap P (hC (1 : ℕ)) Φ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ≅
            G.pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ⋙
              HomReading.conjFunctor (eT i) (eT j))) ∧
          (∀ i j, (E.hom i j).IsEquivalence) ∧
          Nonempty ((E.hom 0 2).obj (U.pointCircle p) ≅ 𝟙 (regular (vect k))) := by
  intro hs G
  obtain ⟨Φ, hΦ, hc₀, hL₀⟩ := exists_hubAt P hobj (hC (1 : ℕ)) (Θ (1 : ℕ)) (hΘ _)
  refine ⟨Φ, hΦ, hc₀, hL₀, fun p hp b Q hQ ↦ ?_⟩
  obtain ⟨L, hL⟩ := exists_labels P hobj
  have hend := nonempty_lastObj_equivalence hZ hV P hobj L hL hC hΘ hΘn ω (surfaceData p)
  rw [hL₀ L hL, ← lastObj_eq_of_base_eq hU (surfaceData p)] at hend
  exact exists_cutReading P (hC (1 : ℕ)) U p hΦ _ hω hp hend b Q hQ

end FusionFieldTheory.CosliceTwo.SquareValues
