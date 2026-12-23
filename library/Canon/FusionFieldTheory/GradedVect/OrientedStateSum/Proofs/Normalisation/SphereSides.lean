/-
The reading of a cut sphere whose sides have the cells of two squares of bimodule functors.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.HubSquares
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SideScalars
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereWitnesses

/-!
# The reading of a cut sphere from the cells of its sides

In the hub of the circle an edge whose cell is, up to paths, the image of the square of a bimodule
functor lies at the arrow of that functor, so its marks are those of the ends of the functor.
When the sides of a cut sphere are so over functors with only scalar transformations, the cut is
read with only scalar transformations of both sides.

## Main results

* `FusionFieldTheory.Handles.nonempty_equivalence_end_of_square`: the mark at the end.
* `FusionFieldTheory.Handles.exists_eq_smul_id_of_square`: scalar transformations of the reading.
* `FusionFieldTheory.CosliceTwo.SquareValues.exists_sideSquaresReading`: **the reading of the
  cut.**
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge TensorCat TensorCat.FinBimodCat
open HigherCat.NUpleSimplicialSpace CobordismLow.DimensionTwo.DualPart
open TensorCat (FinTensorCat FinBimodCat TCPresentation oneHom)
open TensorCat.TCPresentation (homSpaceArrow doubleArrowMap)
open TensorCat.FinTensorCat (vect)
open FusionFieldTheory.Handles (HomReading twoReading)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

variable {k : Type} [Field k] [PerfectField k] {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (P : TCPresentation k A)

/-- The component of the image of the square of a bimodule functor of vector spaces at the place
of an edge. -/
abbrev squareComponent {X : NUpleSimplicialSpace.{0} 3} (η : A.obj (1 : ℕ) ⟶ X)
    {M N : FinBimodCat k (vect k) (vect k)} (s : M ⟶ N) :
    SSet.π₀ ((X.curry _⦋1⦌).obj (op ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)))) :=
  SSet.π₀.mk (((X.curry _⦋1⦌).map ((cellPlaceIso (n := 0) ⦋1⦌ ⦋0⦌).inv ≫ (consFunctor 1).map
      ((𝟙 ⦋1⦌, toZero ((onePlace 0).obj ⦋0⦌)) :
        (⦋1⦌, (onePlace 0).obj ⦋0⦌) ⟶ (⦋1⦌, zeroIndex 1))).op).app (op ⦋0⦌)
    ((((curryMap η).app (op ⦋1⦌)).app (op ((consFunctor 1).obj (⦋1⦌, zeroIndex 1)))).app
      (op ⦋0⦌) (objMap (doubleArrowMap (A.obj (1 : ℕ)) (P.one M) (P.one N)) (P.two s))))

variable [IsAlgClosed k] {U X : NUpleSimplicialSpace.{0} 3} {u : U ⟶ X}
  (hH : IsCompleteNFoldSegal (relHom u))
  (Φ : oneHom (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)) ⟶ relHom u)
  (hΦ : ∀ K, IsWeakEquivalence (Φ.app K)) (η : A.obj (1 : ℕ) ⟶ X)
  (hη : ∀ K, IsWeakEquivalence (η.app K))
  (hcell : Φ ≫ hoPullbackFunctor.fst _ _ =
    homSpaceArrow (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)) ≫
      (curryMap η).app (op ⦋1⦌))
  {Y : SimplicialObject (SimplicialObject SSet.{0})}
  {hr : ∀ a, IsSegalSpace (Y.obj a)} {hc : ∀ b, IsSegalSpace (Y ⋙ (evaluation _ _).obj b)}
  (ψ : Y ⟶ (relHom u).cells 1)

include hΦ hη hcell in
/-- **The mark at the end of an edge over the square of a functor** is that of its target. -/
theorem nonempty_equivalence_end_of_square {a b : MarkedBicat (isMarked_pinned hr hc)}
    (f : a ⟶ b) {M N : FinBimodCat k (vect k) (vect k)} (s : M ⟶ N)
    (h : SSet.π₀.mk (((hoPullbackFunctor.fst _ _ : relHom u ⟶ X.curry _⦋1⦌).app
        (op ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌)
          (mapPoint ψ (mapPoint (pinnedι Y) f.edge))) = squareComponent P η s) :
    Nonempty ((hubMap P hH Φ).pseudofunctor.obj (Dualizable.twoPt P N) ≌
      (markMapToHub hH hr hc ψ).pseudofunctor.obj b) := by
  obtain ⟨z, hf, hz⟩ := π₀_mk_edge_eq_edgePlace P Φ hΦ η hη hcell s _ h
  let a' : Fin 2 → MarkedBicat (isMarked_pinned hr hc) := ![a, b]
  let M' : Fin 2 → FinBimodCat k (vect k) (vect k) := ![M, N]
  let f' : a' (0 : Fin 2) ⟶ a' (1 : Fin 2) := f
  let s' : M' (0 : Fin 2) ⟶ M' (1 : Fin 2) := s
  obtain ⟨p, q, -, hq, -⟩ := exists_conj_of_arrowComponent P hH Φ ψ f' s' z hf hz
  obtain ⟨q', ⟨e₁⟩, ⟨e₂⟩⟩ := hq
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e₁ e₂⟩

variable {ι : Type} {a : ι → MarkedBicat (isMarked_pinned hr hc)}
  {M : ι → FinBimodCat k (vect k) (vect k)}
  {e : ∀ i, Bicategory.Equivalence ((hubMap P hH Φ).pseudofunctor.obj (Dualizable.twoPt P (M i)))
    ((markMapToHub hH hr hc ψ).pseudofunctor.obj (a i))}
  (E : HomReading a M)
  (hE : ∀ i j, Nonempty (E.hom i j ⋙ (twoReading P M).hom i j ⋙
      (hubMap P hH Φ).pseudofunctor.toPrelaxFunctor.mapFunctor _ _ ≅
    (markMapToHub hH hr hc ψ).pseudofunctor.toPrelaxFunctor.mapFunctor (a i) (a j) ⋙
      HomReading.conjFunctor (e i) (e j)))

include hΦ hη hcell hE in
/-- **An edge over the square of a functor with only scalar transformations is read with only
scalar ones.** -/
theorem exists_eq_smul_id_of_square {i j : ι} (f : a i ⟶ a j) (s : M i ⟶ M j)
    (hs : ∀ x : s ⟶ s, ∃ r : k, x = r • 𝟙 s)
    (h : SSet.π₀.mk (((hoPullbackFunctor.fst _ _ : relHom u ⟶ X.curry _⦋1⦌).app
        (op ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌)
          (mapPoint ψ (mapPoint (pinnedι Y) f.edge))) = squareComponent P η s)
    (x : (E.hom i j).obj f ⟶ (E.hom i j).obj f) : ∃ r : k, x = r • 𝟙 _ := by
  obtain ⟨z, hf, hz⟩ := π₀_mk_edge_eq_edgePlace P Φ hΦ η hη hcell s _ h
  exact exists_eq_smul_id_of_arrowComponent P hH Φ ψ E hΦ hE f s hs z hf hz x

end FusionFieldTheory.Handles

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
  {k : Type} [Field k] [IsAlgClosed k]
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (P : TCPresentation k A)
  {e : (A.obj (0 : ℕ)).Obj} (hobj : P.obj (vect k) = gammaBase A e (1 : ℕ))
  {F : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} (kF : ∀ m K, SSet.KanComplex ((F.obj m).obj K))
  (α : symmMonoidalFun.resolution A ⟶ F)
  (hα : ∀ m K, IsWeakEquivalence ((α.app m).app K))
  (ω : HigherCat.Bridge.ofGammaSpace Z ⟶ F)
  (hω : IsCartesianOnEdges (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1
    (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ)) (ω.naturality _))))
  (U : SquareValues (endsDomain Z 1 (totalPoint Z 1 (unitPointAt z₀ 1)))
    (closedSteps (Z := Z) 1 (unitStep y 1)))
  (hU : U.base = (V 1).base)

/-- The component in the hub of the circle of the side of a surface between two vertices. -/
abbrev sideComponent {hW : IsMarked (pinnedMark (stepSpace
      (closedSteps (Z := Z) 1 (unitStep y 1))))} {N : ℕ}
    (φ : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋N⦌)) _⦋0⦌) (f i j : Fin (N + 1))
    (hij : i ≤ j) (hj : j ≤ f) :
    SSet.π₀ (((F.obj ((1 : ℕ) : SegalGamma)).curry _⦋1⦌).obj
      (op ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)))) :=
  SSet.π₀.mk (((hoPullbackFunctor.fst _ _ :
        relHom (F.map (SegalGamma.unitHom ((1 : ℕ) : SegalGamma))) ⟶
          (F.obj ((1 : ℕ) : SegalGamma)).curry _⦋1⦌).app
        (op ((cellIndexFunctor 1 2).obj (⦋1⦌, ⦋0⦌)))).app (op ⦋0⦌)
      (mapPoint (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1 (relHomMap (ω.app (0 : ℕ))
          (ω.app (1 : ℕ)) (ω.naturality _)))
        (mapPoint (pinnedι _) (U.sideArr (hW := hW) (surfaceData φ) f i j hij hj).edge)))

include hZ hV hobj kF hα hω hU in
/-- **The reading of a cut sphere at the squares of its sides**: when the two sides have the cells
of the squares of `s` and `t`, which have only scalar transformations, the point, the middle circle
and the end are read by equivalences at `regular`, `Q`, `regular`, with the circle of the point as
the identity and only scalar transformations of the two sides. -/
theorem exists_sideSquaresReading {Q : FinBimodCat k (vect k) (vect k)}
    {s : regular (vect k) ⟶ Q} {t : Q ⟶ regular (vect k)}
    (hs : ∀ x : s ⟶ s, ∃ r : k, x = r • 𝟙 s) (ht : ∀ x : t ⟶ t, ∃ r : k, x = r • 𝟙 t)
    (p : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋0⦌)) _⦋0⦌)
    (hp : IsInvertible (U.pointCircle (hW := isMarked_pinned
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).1
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).2) p))
    (φ : ((surfaces Z 1 (unitPointAt z₀ 1)).obj (op ⦋2⦌)) _⦋0⦌)
    (ha : U.circleObj (surfaceData φ) 0 = U.pointObj p)
    (he : U.circleObj (surfaceData φ) 2 = U.pointObj p)
    (h₁ : sideComponent (hW := isMarked_pinned
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).1
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).2)
        ω U φ 1 0 1 (by decide) le_rfl = Handles.squareComponent P
      ((symmMonoidalFun.resolutionUnit A ≫ α).app (1 : ℕ)) s)
    (h₂ : sideComponent (hW := isMarked_pinned
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).1
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).2)
        ω U φ 2 1 2 (by decide) le_rfl = Handles.squareComponent P
      ((symmMonoidalFun.resolutionUnit A ≫ α).app (1 : ℕ)) t) :
    let hW := isMarked_pinned
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).1
      (isSegalSpace_stepSpace_closedSteps (Z := Z) 1 (unitStep y 1) hZ).2
    ∃ E : HomReading ![U.pointObj (hW := hW) p, U.circleObj (surfaceData φ) 1,
        U.pointEnd p] ![regular (vect k), Q, regular (vect k)],
      (∀ i j, (E.hom i j).IsEquivalence) ∧
      Nonempty ((E.hom 0 2).obj (U.pointCircle p) ≅ 𝟙 (regular (vect k))) ∧
      (∀ x : (E.hom 0 1).obj (U.sideHomAt (surfaceData φ) 0 1 (by decide) ha rfl) ⟶
          (E.hom 0 1).obj (U.sideHomAt (surfaceData φ) 0 1 (by decide) ha rfl),
        ∃ r : k, x = r • 𝟙 ((E.hom 0 1).obj
          (U.sideHomAt (surfaceData φ) 0 1 (by decide) ha rfl))) ∧
      ∀ x : (E.hom 1 0).obj (U.sideHomAt (surfaceData φ) 1 2 (by decide) rfl he) ⟶
          (E.hom 1 0).obj (U.sideHomAt (surfaceData φ) 1 2 (by decide) rfl he),
        ∃ r : k, x = r • 𝟙 ((E.hom 1 0).obj
          (U.sideHomAt (surfaceData φ) 1 2 (by decide) rfl he)) := by
  intro hW
  obtain ⟨hC, Θ, hΘdef, hΘ, hΘn⟩ :=
    Handles.exists_circleHubs P.monoidal.1 P.monoidal.2 e kF α hα
  obtain ⟨Φ, hΦ, hc₀, -, hread⟩ := exists_sphereWitness hZ hV P hobj hC hΘ hΘn ω hω hU
  let η := (symmMonoidalFun.resolutionUnit A ≫ α).app ((1 : ℕ) : SegalGamma)
  have hη : ∀ K, IsWeakEquivalence (η.app K) := fun K =>
    (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app A _ K).comp (hα _ K)
  have hcell : Φ ≫ hoPullbackFunctor.fst _ _ =
      homSpaceArrow (A.obj (1 : ℕ)) (P.obj (vect k)) (P.obj (vect k)) ≫
        (curryMap η).app (op ⦋1⦌) := by
    refine hc₀ _ _ ?_
    rw [hΘdef]
    exact Handles.homSpaceToRelHom_relHomMap_fst _ e e _ _ _
  obtain ⟨eT, E, hE, hEq, hu⟩ := hread p hp _ Q
    (Handles.nonempty_equivalence_end_of_square P (hC (1 : ℕ)) Φ hΦ η hη hcell _
      (U.sideHomAt (surfaceData φ) 0 1 (by decide) ha rfl) s h₁)
  have key₁ := Handles.exists_eq_smul_id_of_square P (hC (1 : ℕ)) Φ hΦ η hη hcell
    (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1 (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ))
      (ω.naturality (SegalGamma.unitHom ((1 : ℕ) : SegalGamma))))) E hE
    (i := 0) (j := 1) (U.sideHomAt (surfaceData φ) 0 1 (by decide) ha rfl) s hs h₁
  have key₂ := Handles.exists_eq_smul_id_of_square P (hC (1 : ℕ)) Φ hΦ η hη hcell
    (hubLabel 1 y ≫ HigherCat.Bridge.cellsMap 1 (relHomMap (ω.app (0 : ℕ)) (ω.app (1 : ℕ))
      (ω.naturality (SegalGamma.unitHom ((1 : ℕ) : SegalGamma))))) E hE
    (i := 1) (j := 0) (U.sideHomAt (surfaceData φ) 1 2 (by decide) rfl he) t ht h₂
  exact ⟨E, hEq, hu, key₁, key₂⟩

end FusionFieldTheory.CosliceTwo.SquareValues
