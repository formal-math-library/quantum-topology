import Canon.FiniteTypeFoundations.BottomTopTangle.Basic
import Canon.FiniteTypeFoundations.LMOFunctor.Gaussian
import Canon.FiniteTypeFoundations.LMOFunctor.Symmetrized
import Canon.FiniteTypeFoundations.QTangleIntegral
import Canon.Lemmas.FiniteTypeFoundations.Diagrams.SmallPairings
import Canon.Lemmas.FiniteTypeFoundations.QTangle.Examples
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.SymmetrizationLegCount
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.FiniteTypeFoundations.JacobiCategory.TopSubstantial

/-!
# Small links for the Kontsevich–LMO invariant

The empty tangle, the round circle as a link without a tangle, the empty series, and the values
of the invariant's ingredients on them.

## Main definitions

* `LMOExamples.noStrands`, `LMOExamples.circleLink`: the two diagrams.
* `LMOExamples.emptySeries`: the series of the empty open diagram.
-/

noncomputable section

namespace FiniteTypeFoundations.LMOExamples

open StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (pull glue)

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The diagram without points, for the empty tangle and the empty link. -/
def noStrands : QTangleDecomposition (ArcIndex 0 0 ⊕ Fin 0) where
  levels := []
  top := 1
  bottom := 1
  joins := rfl
  closed := fun _ => false
  walk := fun _ => []
  walk_nodup := fun x => isEmptyElim x
  covers := fun s hs => absurd hs (by simp [QTangle.points, QTangle.dirs, Kontsevich.Level.cutPoints, Kontsevich.Level.signList])
  walk_ne_nil := fun x => isEmptyElim x
  walk_arc := fun x => isEmptyElim x
  walk_circle := fun x => isEmptyElim x
  walk_start := fun x => isEmptyElim x

/-- The link of one circle with no tangle. -/
def circleLink : QTangleDecomposition (ArcIndex 0 0 ⊕ Fin 1) where
  levels := QTangleExamples.circle.levels
  top := 1
  bottom := 1
  joins := rfl
  closed := fun _ => true
  walk := fun _ => [(1, 0), (1, 1)]
  walk_nodup := by decide
  covers := by unfold ExistsUnique; decide
  walk_ne_nil := by decide
  walk_arc := fun _ h => absurd h (by decide)
  walk_circle := fun _ _ => by decide
  walk_start := fun _ _ => by decide

/-- The series of the empty open diagram. -/
def emptySeries (X : Type) :
    GradedCompletion.space (TangleSpace.degreePart ℚ fun _ : X => SiteKind.asterisk) :=
  ⟨fun d => if d = 0 then TangleSpace.of ℚ _ (TangleDiagram.empty X) else 0, fun d => by
    beta_reduce
    split_ifs with hd
    · subst hd
      exact TangleSpace.of_empty_mem_degreePart ℚ _
    · exact Submodule.zero_mem _⟩

/-- A diagram with at most one leg of every colour goes to itself. -/
theorem symmetrizeClose_of {X : Type} [Fintype X] [DecidableEq X] (closed : X → Bool)
    (D : TangleDiagram X) (h : ∀ x, D.numLegs x ≤ 1) :
    symmetrizeClose closed (TangleSpace.of ℚ _ D) = TangleSpace.of ℚ (skeletonKinds closed) D := by
  rw [symmetrizeClose, LinearMap.comp_apply,
    symmetrization_of_of_numLegs_le_one (k := ℚ) (D := D) (h1 := fun x _ => h x), TangleSpace.closeStrands_of]

/-- The empty open diagram lifts the empty diagram on a skeleton. -/
theorem isSymmetrizedLift_emptySeries {X : Type} [Fintype X] [DecidableEq X] (closed : X → Bool) :
    IsSymmetrizedLift closed (completedChordsToJacobi ℚ closed 1) (emptySeries X) := by
  intro d
  rw [completedChordsToJacobi_apply, GradedCompletion.component_one]
  rcases d with _ | d
  · rw [show (emptySeries X).1 0 = TangleSpace.of ℚ _ (TangleDiagram.empty X) from rfl, if_pos rfl,
      symmetrizeClose_of closed _ fun _ => Nat.zero_le _,
      ← map_one (ChordAlgebra.of ℚ X), chordsToJacobi_of]
    have : IsEmpty (chordTangle (1 : StrandChord.Diagram X)).L :=
      ⟨fun z => by simpa [StrandChord.Raw.points] using z.2⟩
    have : IsEmpty (TangleDiagram.empty X).L := inferInstanceAs (IsEmpty Empty)
    refine (TangleSpace.of_iso ⟨Equiv.equivOfIsEmpty Empty (Fin 0),
      Equiv.equivOfIsEmpty _ _, Jacobi.Diagram.ext fun a => ?_, fun x => ?_⟩).symm
    · rcases a with ⟨v, -⟩ | l
      · exact Fin.elim0 v
      · exact isEmptyElim l
    · have hnil : (chordTangle (1 : StrandChord.Diagram X)).legs x = [] :=
        List.eq_nil_iff_forall_not_mem.2 fun l _ => isEmptyElim l
      rw [hnil, show (TangleDiagram.empty X).legs x = [] from rfl, List.map_nil]
      rcases skeletonKinds_interval_or_circle closed x with h | h <;> rw [h]
      · exact rfl
      · exact List.IsRotated.refl _
  · rw [show (emptySeries X).1 (d + 1) = 0 from rfl, if_neg (Nat.succ_ne_zero d), map_zero,
      map_zero]

/-- It is the unit series of coloured diagrams. -/
theorem ofOpenSeries_emptySeries (X : Type) : ofOpenSeries X (emptySeries X) = 1 := by
  refine GradedCompletion.ext fun d => ?_
  rw [component_ofOpenSeries, GradedCompletion.component_one]
  rcases d with _ | d
  · rw [show (emptySeries X).1 0 = TangleSpace.of ℚ _ (TangleDiagram.empty X) from rfl, if_pos rfl,
      ofOpenSpace_of]
    have : IsEmpty (TangleDiagram.empty X).V := inferInstanceAs (IsEmpty Empty)
    have : IsEmpty (TangleDiagram.empty X).L := inferInstanceAs (IsEmpty Empty)
    exact SmallPairings.of_eq_one _ _
  · rw [show (emptySeries X).1 (d + 1) = 0 from rfl, if_neg (Nat.succ_ne_zero d), map_zero]

/-- The exponential of no struts is the empty diagram. -/
theorem expStruts_zero (C : Type) [Fintype C] :
    JacobiSeries.expStruts ℚ (0 : Matrix C C ℚ) = 1 := by
  rw [JacobiSeries.expStruts, show (⟨_, DiagramSpace.strutsOfMatrix_mem_degreePart _⟩ :
      DiagramSpace.degreePart ℚ C 1) = 0 from Subtype.ext (by simp [DiagramSpace.strutsOfMatrix]),
    map_zero, GradedCompletion.exp_zero]

/-- The empty diagram is Gaussian with the matrix zero. -/
theorem isGaussianAlong_one (C S : Type) [Fintype S] [DecidableEq S] :
    IsGaussianAlong (0 : Matrix S S ℚ) (1 : JacobiSeries ℚ (C ⊕ S)) := by
  refine ⟨Matrix.isSymm_zero, ?_⟩
  rw [gaussianRemainder, show ((-1 / 2 : ℚ) • (0 : Matrix S S ℚ)) = 0 from smul_zero _,
    expStruts_zero, map_one, one_mul]
  exact JacobiSeries.one_mem_substantial _

/-- The composite of a diagram all of whose levels have value `1` is `1`. -/
theorem compositeValue_eq_one {X : Type} [DecidableEq X] (D : QTangleDecomposition X)
    (Φ : CompletedChordAlgebra R (Fin 3))
    (h : ∀ j : Fin D.levels.length, Kontsevich.Level.Shape.value Φ D.levels[j].shape = 1) :
    D.compositeValue Φ = 1 := by
  unfold QTangleDecomposition.compositeValue
  rw [show (List.ofFn (D.levelValue Φ)).prod = 1 from List.prod_eq_one (by
    intro y hy
    obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).mp hy
    unfold QTangleDecomposition.levelValue
    rw [h j, map_one])]
  exact CompletedChordAlgebra.glue_one (QTangleDecomposition.piece_injective D) _

/-- A constant `Φ` gives the inverse constant as `ν`: the strand with a minimum and a maximum
passes one move. -/
theorem nu_algebraMap {c c' : R} (hc : c * c' = 1) :
    nu (algebraMap R (CompletedChordAlgebra R (Fin 3)) c) =
      algebraMap R (CompletedChordAlgebra R (Fin 1)) c' := by
  have hraw : QTangleDecomposition.zigzag.compositeValue
      (algebraMap R (CompletedChordAlgebra R (Fin 3)) c) =
        algebraMap R (CompletedChordAlgebra R (Fin 1)) c := by
    unfold QTangleDecomposition.compositeValue
    have hp : (List.ofFn (QTangleDecomposition.zigzag.levelValue
        (algebraMap R (CompletedChordAlgebra R (Fin 3)) c))).prod =
        algebraMap R (CompletedChordAlgebra R QTangleDecomposition.zigzag.Strand) c := by
      refine (show _ = QTangleDecomposition.zigzag.levelValue _ ⟨0, by decide⟩ *
        (QTangleDecomposition.zigzag.levelValue _ ⟨1, by decide⟩ *
          (QTangleDecomposition.zigzag.levelValue _ ⟨2, by decide⟩ * 1)) from rfl).trans ?_
      have h0 : ∀ j, Kontsevich.Level.Shape.value
          (algebraMap R (CompletedChordAlgebra R (Fin 3)) c)
          (QTangleDecomposition.zigzag.levels[j]).shape = 1 →
            QTangleDecomposition.zigzag.levelValue (algebraMap R _ c) j = 1 := fun j h => by
        unfold QTangleDecomposition.levelValue; rw [h, map_one]
      have h1 : QTangleDecomposition.zigzag.levelValue
          (algebraMap R (CompletedChordAlgebra R (Fin 3)) c) ⟨1, by decide⟩ =
            algebraMap R _ c := by
        refine (congrArg (pull R _) (AlgHom.commutes (pull R
          (Kontsevich.Level.Shape.cabling 0 1 1 1)) c)).trans ?_
        exact AlgHom.commutes _ c
      rw [h0 ⟨0, by decide⟩ rfl, h0 ⟨2, by decide⟩ rfl, h1, one_mul, mul_one, mul_one]
    rw [hp, Algebra.algebraMap_eq_smul_one, map_smul,
      CompletedChordAlgebra.glue_one (QTangleDecomposition.piece_injective _),
      ← Algebra.algebraMap_eq_smul_one]
  have hu : IsUnit (algebraMap R (CompletedChordAlgebra R (Fin 1)) c) :=
    (IsUnit.of_mul_eq_one c' hc).map _
  refine hu.mul_left_cancel ?_
  rw [← map_mul, hc, map_one, nu, hraw, Ring.mul_inverse_cancel _ hu]

omit [Algebra ℚ R] in
/-- On one component, `ν` on that component is `ν`. -/
theorem onComponent_zero (a : CompletedChordAlgebra R (Fin 1)) :
    QTangleDecomposition.onComponent (0 : Fin 1) a = a := by
  unfold QTangleDecomposition.onComponent
  rw [show (fun y : Fin 1 => if y = 0 then some (0 : Fin 1) else none) = some from
    funext fun y => by rw [if_pos (Subsingleton.elim y 0), Subsingleton.elim y 0]]
  exact CompletedChordAlgebra.pull_some R a

/-- On one component, `n` copies of `ν` and the composite. -/
theorem withNu_one (D : QTangleDecomposition (Fin 1)) (Φ : CompletedChordAlgebra R (Fin 3))
    (n : Fin 1 → ℕ) : D.withNu Φ n = nu Φ ^ n 0 * D.compositeValue Φ := by
  unfold QTangleDecomposition.withNu
  rw [Finset.univ_unique, Finset.toList_singleton, List.map_singleton, List.prod_singleton,
    Fin.default_eq_zero, onComponent_zero]

/-- A Gaussian integral begins with the empty diagram when the Gaussian does. -/
theorem component_zero_gaussianIntegralAlong {C S : Type} [Fintype S] [DecidableEq S]
    (L : Matrix S S ℚ) (G : JacobiSeries ℚ (C ⊕ S))
    (h : GradedCompletion.component _ 0 G = 1) :
    GradedCompletion.component _ 0 (gaussianIntegralAlong L G) = 1 := by
  have hE : ∀ A : Matrix S S ℚ, ∀ u : S → C ⊕ S,
      GradedCompletion.component _ 0 (JacobiSeries.recolour ℚ u (JacobiSeries.expStruts ℚ A)) =
        1 := fun A u => by
    rw [JacobiSeries.recolour, GradedCompletion.component_map, JacobiSeries.expStruts,
      GradedCompletion.component_zero_exp, map_one (DiagramSpace.recolour ℚ u)]
  have hE' : ∀ A : Matrix S S ℚ,
      GradedCompletion.component _ 0
        (JacobiSeries.recolour ℚ (Sum.inr (α := Empty)) (JacobiSeries.expStruts ℚ A)) = 1 :=
    fun A => by
    rw [JacobiSeries.recolour, GradedCompletion.component_map, JacobiSeries.expStruts,
      GradedCompletion.component_zero_exp, map_one (DiagramSpace.recolour ℚ _)]
  rw [gaussianIntegralAlong, JacobiSeries.recolour, GradedCompletion.component_map,
    JacobiSeries.component_pairing]
  simp only [Nat.mul_zero, Nat.zero_add, Finset.sum_range_one, gaussianRemainder,
    GradedCompletion.component_zero_mul, hE, hE', h, mul_one, SmallPairings.pairing_one_one]
  rw [DiagramSpace.one_def, DiagramSpace.degreeProj_of, if_pos (by simp), ← DiagramSpace.one_def,
    map_one]

/-- The inverse of symmetrisation of a series that begins with the empty diagram begins with it. -/
theorem component_zero_openSeries {X : Type} [Fintype X] [DecidableEq X]
    (Z : GradedCompletion.space (TangleSpace.degreePart ℚ (skeletonKinds fun _ : X => false)))
    (h : Z.1 0 = chordsToJacobi ℚ (fun _ : X => false) 1) :
    GradedCompletion.component _ 0 (openSeries Z) = 1 := by
  rw [openSeries, component_ofOpenSeries]
  change ofOpenSpace X (intervalEquiv.symm (Z.1 0)) = 1
  have he : intervalEquiv (TangleSpace.of ℚ _ (TangleDiagram.empty X)) = Z.1 0 := by
    have h1 := isSymmetrizedLift_emptySeries (fun _ : X => false) 0
    rw [completedChordsToJacobi_apply, GradedCompletion.component_zero_one,
      show (emptySeries X).1 0 = TangleSpace.of ℚ _ (TangleDiagram.empty X) from rfl,
      symmetrizeClose_of _ _ fun _ => Nat.zero_le _] at h1
    rw [h, ← h1]
    exact symmetrization_of_of_numLegs_le_one ℚ (Finset.univ : Finset X).toList _ _
      (Finset.nodup_toList _) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (Finset.mem_toList.2 (Finset.mem_univ t)) ht)
      (TangleDiagram.empty X) fun _ _ => Nat.zero_le _
  rw [← he, LinearEquiv.symm_apply_apply, ofOpenSpace_of]
  have : IsEmpty (TangleDiagram.empty X).V := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (TangleDiagram.empty X).L := inferInstanceAs (IsEmpty Empty)
  exact SmallPairings.of_eq_one _ _

end FiniteTypeFoundations.LMOExamples

end
