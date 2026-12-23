/-
The compositions of arrows of a complete fold Segal space.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.ThreeCells.UnitWitness
import Canon.HigherFusion.GappedBoundary.Proofs.Transposition.Whiskering
import Canon.Lemmas.HigherCat.TripleFirst

/-!
# Composition of arrows as compositions of spaces

For objects of a complete fold Segal space the witnesses of composition are compositions of the
spaces of arrows, associative through the composable triples and unital at the degenerate
witnesses.

* `HigherFusion.arrowSpan`, `HigherFusion.tripleAssoc`: composition and associativity.
* `HigherFusion.leftUnitPoint`, `HigherFusion.rightUnitPoint`, with
  `exists_whiskerFst_leftUnitPoint`, `exists_whiskerFst_rightUnitPoint`: units.
-/

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace BraidedDualizability.Reading BraidedDualizability.ThreeCells

noncomputable section

namespace HigherFusion

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 3)}

/-- Composition of arrows between three objects. -/
@[simps apex first second third]
def arrowSpan (hX : IsCompleteNFoldSegal X) (x y z : X.Obj) :
    CompSpan (X.homSpace x y) (X.homSpace y z) (X.homSpace x z) :=
  ⟨X.compSpace x y z, X.compFirst x y z, X.compSecond x y z, X.compComposite x y z,
    isPairSpan_comp (n := n + 1) hX x y z⟩

variable (hX : IsCompleteNFoldSegal X)

include hX in
/-- The spaces of composable triples satisfy the Segal conditions. -/
theorem isNFoldSegal_tripleSpace (x y z w : X.Obj) : IsNFoldSegal (X.tripleSpace x y z w) :=
  isNFoldSegal_hoPullbackFunctor _ _ (hX.1.curry_obj ⦋3⦌)
    (isNFoldSegal_tensor (hX.1.curry_obj ⦋0⦌) (isNFoldSegal_tensor (hX.1.curry_obj ⦋0⦌)
      (isNFoldSegal_tensor (hX.1.curry_obj ⦋0⦌) (hX.1.curry_obj ⦋0⦌))))
    isNFoldSegal_const_point

/-- Associativity of composition, by the composable triples. -/
def tripleAssoc (x y z w : X.Obj) :
    CompSpan.Assoc (arrowSpan hX x y z) (arrowSpan hX x y w) (arrowSpan hX x z w)
      (arrowSpan hX y z w) where
  apex := X.tripleSpace x y z w
  face₃ := X.tripleFace₃ x y z w
  face₂ := X.tripleFace₂ x y z w
  face₁ := X.tripleFace₁ x y z w
  face₀ := X.tripleFace₀ x y z w
  isPairSpan := ⟨isNFoldSegal_tripleSpace hX x y z w, isCompleteNFoldSegal_homSpace hX x y,
    isCompleteNFoldSegal_apex (arrowSpan hX y z w).isPairSpan,
    Condensation.isWeakEquivalence_face₀_first_app hX.1 x y z w⟩
  first_eq := X.tripleFace_first x y z w
  right_eq := X.tripleFace_right x y z w
  second_eq := (X.tripleFace_second x y z w).symm
  left_eq := X.tripleFace_left x y z w
  last_eq := (X.tripleFace_third x y z w).symm
  total_eq := X.tripleFace_total x y z w

/-- The paths to an object are levelwise contractible. -/
theorem isWeakEquivalence_toPoint_pathsTo (y : X.Obj)
    (K : (Fin (n + 2) → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((toPoint (pathsTo X y)).app K) := by
  have : IsIso ((𝟙 (X.curry _⦋0⦌) : _ ⟶ _).app K) := inferInstance
  have h : IsWeakEquivalence (hoPullback.snd ((𝟙 (X.curry _⦋0⦌) : _ ⟶ _).app K)
      ((X.objPoint y).app K)) :=
    isWeakEquivalence_hoPullback_snd_of_isIso _ _
  exact (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _ :
    hoPullback.snd ((𝟙 (X.curry _⦋0⦌) : _ ⟶ _).app K) ((X.objPoint y).app K) =
      (toPoint (pathsTo X y)).app K) ▸ h

variable (x y : X.Obj)

/-- The degenerate witness with an arrow second. -/
def leftUnitPoint (c : (X.homSpace x y).Obj) :
    (arrowSpan hX x x y).Point (objMap (pathArrow X x) (objMap (startPath X x y) c)) c c where
  pt := objMap (leftUnitWitness X x y) c
  fst_eq := congrArg (fun h => objMap h c) (leftUnitWitness_first X x y)
  snd_eq := congrArg (fun h => objMap h c) (leftUnitWitness_second X x y)
  third_eq := congrArg (fun h => objMap h c) (leftUnitWitness_composite X x y)

/-- The degenerate witness with an arrow first. -/
def rightUnitPoint (c : (X.homSpace x y).Obj) :
    (arrowSpan hX x y y).swap.Point (objMap (pathArrow X y) (objMap (endPath X x y) c)) c c where
  pt := objMap (rightUnitWitness X x y) c
  fst_eq := congrArg (fun h => objMap h c) (rightUnitWitness_second X x y)
  snd_eq := congrArg (fun h => objMap h c) (rightUnitWitness_first X x y)
  third_eq := congrArg (fun h => objMap h c) (rightUnitWitness_composite X x y)

/-- Some invertible arrow whiskers the degenerate witnesses with arrows second to the identity. -/
theorem exists_whiskerFst_leftUnitPoint (c c' : (X.homSpace x y).Obj) :
    ∃ e, IsIso (hoCat.homMk e.as) ∧ Nonempty ((arrowSpan hX x x y).whiskerFst
      (leftUnitPoint hX x y c) (leftUnitPoint hX x y c') e ≅ 𝟭 _) := by
  obtain ⟨k, hk, hi⟩ := exists_arrowComp_unit (n := n) (arrowSpan hX x x y).isPairSpan
    (leftUnitWitness X x y) (startPath X x y) (pathArrow X x) (isNFoldSegal_pathsTo hX.1 x)
    (isWeakEquivalence_toPoint_pathsTo x) (leftUnitWitness_first X x y)
    (leftUnitWitness_second X x y) (leftUnitWitness_composite X x y) (leftUnitPoint hX x y c)
    (leftUnitPoint hX x y c') rfl rfl
  exact ⟨hoCat.mk k, hk, hi⟩

/-- Some invertible arrow whiskers the degenerate witnesses with arrows first to the identity. -/
theorem exists_whiskerFst_rightUnitPoint (c c' : (X.homSpace x y).Obj) :
    ∃ e, IsIso (hoCat.homMk e.as) ∧ Nonempty ((arrowSpan hX x y y).swap.whiskerFst
      (rightUnitPoint hX x y c) (rightUnitPoint hX x y c') e ≅ 𝟭 _) := by
  obtain ⟨k, hk, hi⟩ := exists_arrowComp_unit (n := n) (arrowSpan hX x y y).swap.isPairSpan
    (rightUnitWitness X x y) (endPath X x y) (pathArrow X y) (isNFoldSegal_pathsTo hX.1 y)
    (isWeakEquivalence_toPoint_pathsTo y) (rightUnitWitness_second X x y)
    (rightUnitWitness_first X x y) (rightUnitWitness_composite X x y) (rightUnitPoint hX x y c)
    (rightUnitPoint hX x y c') rfl rfl
  exact ⟨hoCat.mk k, hk, hi⟩

end HigherFusion

end
