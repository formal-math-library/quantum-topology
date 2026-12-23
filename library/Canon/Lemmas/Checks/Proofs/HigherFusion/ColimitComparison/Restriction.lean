import Canon.HigherFusion.GappedBoundary.Proofs.SplitColimits.ColimitLegs
import Canon.Lemmas.Checks.FunctorSpace.Diagrams

/-!
# Colimit cocones along composite maps of shapes

A diagram of shape `S` in a complete n-fold Segal space is universal relative to its restriction
along `i : S' ⟶ S` when restriction of transformations to constant diagrams is an equivalence. For
two maps of shapes these equivalences compose, so universality relative to the composite and to one
of the two maps gives it relative to the other.

## Main definitions

* `Checks.ColimitComparison.pull i c`: restriction of a diagram.

## Main results

* `Checks.ColimitComparison.isColimitCocone_comp_iff_of_left`
* `Checks.ColimitComparison.isColimitCocone_comp_iff_of_right`
-/

noncomputable section

open CategoryTheory Simplicial Opposite HigherCat HigherFusion HigherFusion.SplitColimits
open HigherCat.NUpleSimplicialSpace (objMap homSpaceMap)

namespace Checks.ColimitComparison

variable {n : ℕ} {Y S S' S'' : NUpleSimplicialSpace.{0} (n + 1)}

/-- Restriction of a diagram along a map of shapes. -/
abbrev pull (i : S' ⟶ S) (c : CoherentMap S Y) : CoherentMap S' Y :=
  (coherentNat.precomp i Y).app (op ⦋0⦌) c

/-- Restrictions compose. -/
theorem pull_pull (i : S' ⟶ S) (j : S'' ⟶ S') (c : CoherentMap S Y) :
    pull j (pull i c) = pull (j ≫ i) c :=
  (congrArg (fun t => t.app (op ⦋0⦌) c) (coherentNat.precomp_comp j i Y)).symm

/-- Restrictions of homotopic diagrams are homotopic. -/
theorem π₀_pull_congr (i : S' ⟶ S) {c c' : CoherentMap S Y} (h : SSet.π₀.mk c = SSet.π₀.mk c') :
    SSet.π₀.mk (pull i c) = SSet.π₀.mk (pull i c') :=
  congrArg (SSet.mapπ₀ (coherentNat.precomp i Y)) h

/-- Restriction of the objects of the space of diagrams is restriction of diagrams. -/
theorem objMap_restrictDiagrams (i : S' ⟶ S) (c : CoherentMap S Y) :
    objMap (restrictDiagrams i Y) (functorObj c) = functorObj (pull i c) :=
  (objMap_coherentHom_map i (𝟙 Y) c).trans (by rw [coherentNat.postcomp_id]; rfl)

/-- Restrictions of constant diagrams are constant. -/
theorem pull_constDiagram (i : S' ⟶ S) (y : Y.Obj) :
    pull i (constDiagram S Y y) = constDiagram S' Y y := by
  rw [pull, constDiagram, coherentNat.precomp_ofNatTrans]
  rfl

variable (hY : IsCompleteNFoldSegal Y)
include hY

/-- In a complete n-fold Segal space a diagram is universal when restriction of its transformations
to constant diagrams is a weak equivalence at every level. -/
theorem isColimitCocone_iff_levels (i : S' ⟶ S) (c : CoherentMap S Y) :
    IsColimitCocone i c ↔ ∀ q K, IsWeakEquivalence ((homSpaceMap (restrictDiagrams i Y)
      (functorObj c) (functorObj (constDiagram S Y q))).app K) := by
  refine forall_congr' fun q => ?_
  have h := isCompleteNFoldSegal_homSpace (FunctorSpace.isCompleteNFoldSegal_diagrams hY S)
    (functorObj c) (functorObj (constDiagram S Y q))
  have h' := fun x y =>
    isCompleteNFoldSegal_homSpace (FunctorSpace.isCompleteNFoldSegal_diagrams hY S') x y
  exact ⟨fun e => e.isWeakEquivalence_app_of_isCompleteNFoldSegal h (h' _ _),
    isDwyerKanEquivalence_of_levels _ (fun K => h.2.1 K.unop) fun K => (h' _ _).2.1 K.unop⟩

/-- Universality relative to a composite, read from the two restrictions. -/
theorem isColimitCocone_comp_iff_levels (i : S' ⟶ S) (j : S'' ⟶ S') (c : CoherentMap S Y) :
    IsColimitCocone (j ≫ i) c ↔ ∀ q K, IsWeakEquivalence ((homSpaceMap (restrictDiagrams i Y)
      (functorObj c) (functorObj (constDiagram S Y q))).app K ≫
        (homSpaceMap (restrictDiagrams j Y) (objMap (restrictDiagrams i Y) (functorObj c))
          (objMap (restrictDiagrams i Y) (functorObj (constDiagram S Y q)))).app K) := by
  rw [isColimitCocone_iff_levels hY]
  refine forall_congr' fun q => forall_congr' fun K => ?_
  have e : ∀ f : coherentHom (𝟭 _) S Y ⟶ coherentHom (𝟭 _) S'' Y,
      f = restrictDiagrams i Y ≫ restrictDiagrams j Y →
      (IsWeakEquivalence ((homSpaceMap f (functorObj c) (functorObj (constDiagram S Y q))).app K) ↔
        IsWeakEquivalence ((homSpaceMap (restrictDiagrams i Y)
          (functorObj c) (functorObj (constDiagram S Y q))).app K ≫
          (homSpaceMap (restrictDiagrams j Y) (objMap (restrictDiagrams i Y) (functorObj c))
            (objMap (restrictDiagrams i Y) (functorObj (constDiagram S Y q)))).app K)) := by
    rintro _ rfl
    rw [NUpleSimplicialSpace.homSpaceMap_comp]
    rfl
  exact e _ (restrictDiagrams_comp i j).symm

/-- Universality of a restriction, read from the second of two restrictions. -/
theorem isColimitCocone_pull_iff_levels (i : S' ⟶ S) (j : S'' ⟶ S') (c : CoherentMap S Y) :
    IsColimitCocone j (pull i c) ↔ ∀ q K, IsWeakEquivalence
      ((homSpaceMap (restrictDiagrams j Y) (objMap (restrictDiagrams i Y) (functorObj c))
          (objMap (restrictDiagrams i Y) (functorObj (constDiagram S Y q)))).app K) := by
  rw [isColimitCocone_iff_levels hY]
  refine forall_congr' fun q => forall_congr' fun K => ?_
  have e : ∀ {x x' y y' : (coherentHom (𝟭 _) S' Y).Obj}, x = x' → y = y' →
      (IsWeakEquivalence ((homSpaceMap (restrictDiagrams j Y) x y).app K) ↔
        IsWeakEquivalence ((homSpaceMap (restrictDiagrams j Y) x' y').app K)) := by
    rintro _ _ _ _ rfl rfl
    rfl
  exact e (objMap_restrictDiagrams i c).symm
    ((congrArg functorObj (pull_constDiagram i q)).symm.trans (objMap_restrictDiagrams i _).symm)

/-- A diagram that is universal relative to its restriction along `i` is universal relative to a
further restriction exactly when its restriction is. -/
theorem isColimitCocone_comp_iff_of_left {i : S' ⟶ S} {c : CoherentMap S Y}
    (hi : IsColimitCocone i c) (j : S'' ⟶ S') :
    IsColimitCocone (j ≫ i) c ↔ IsColimitCocone j (pull i c) := by
  rw [isColimitCocone_comp_iff_levels hY, isColimitCocone_pull_iff_levels hY]
  have hi' := (isColimitCocone_iff_levels hY i c).1 hi
  exact forall_congr' fun q => forall_congr' fun K =>
    ⟨(hi' q K).of_comp_left, (hi' q K).comp⟩

/-- A diagram whose restriction along `i` is universal relative to a further restriction is
universal relative to both exactly when it is relative to the first. -/
theorem isColimitCocone_comp_iff_of_right {i : S' ⟶ S} {c : CoherentMap S Y} {j : S'' ⟶ S'}
    (hj : IsColimitCocone j (pull i c)) :
    IsColimitCocone (j ≫ i) c ↔ IsColimitCocone i c := by
  rw [isColimitCocone_comp_iff_levels hY, isColimitCocone_iff_levels hY]
  have hj' := (isColimitCocone_pull_iff_levels hY i j c).1 hj
  exact forall_congr' fun q => forall_congr' fun K =>
    ⟨(hj' q K).of_comp_right, fun h => h.comp (hj' q K)⟩

end Checks.ColimitComparison
