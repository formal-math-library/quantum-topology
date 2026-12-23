import Canon.FiniteTypeFoundations.LMOFunctor.BCH
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.SmallLinks
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.UnknotSign
import Canon.Lemmas.Jacobi.StackLaws
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree

/-!
# The terms of degree zero of the ingredients of the LMO invariant

For a series on three strands that begins with `1` the composite of a q-tangle diagram with copies
of `ν` and the integrals of the framed unknots begin with `1`, and so does `λ(x, y; r)`.
-/

noncomputable section

namespace FiniteTypeFoundations.LMOExamples

open StrandChord Jacobi
open StrandChord.CompletedChordAlgebra (pull glue)

variable {X : Type} [DecidableEq X]

/-- The composite with copies of `ν` on the components begins with `1`. -/
theorem component_zero_withNu {R : Type*} [CommRing R] [Algebra ℚ R] [Fintype X]
    (D : QTangleDecomposition X) (Φ : CompletedChordAlgebra R (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) (n : X → ℕ) :
    GradedCompletion.component (ChordAlgebra.degreePart R X) 0 (D.withNu Φ n) = 1 := by
  rw [QTangleDecomposition.withNu, GradedCompletion.component_zero_mul,
    D.component_zero_compositeValue Φ h0, mul_one]
  refine GradedCompletion.component_zero_list_prod fun Z hZ => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hZ
  have h := GradedCompletion.component_zero_list_prod (l := List.replicate (n x) (nu Φ)) fun y hy =>
    List.eq_of_mem_replicate hy ▸ QTangleDecomposition.component_zero_nu Φ h0
  rw [List.prod_replicate] at h
  rw [QTangleDecomposition.onComponent, CompletedChordAlgebra.component_pull, h, map_one]

/-- The integral of a framed unknot begins with the empty diagram. -/
theorem component_zero_unknotIntegral (Φ : CompletedChordAlgebra ℚ (Fin 3))
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 3)) 0 Φ = 1) (ε : ℤ) :
    GradedCompletion.component _ 0 (unknotIntegral Φ ε) = 1 := by
  refine component_zero_gaussianIntegralAlong _ _ ?_
  rw [JacobiSeries.recolour, GradedCompletion.component_map]
  erw [component_zero_openSeries]
  · exact map_one _
  rw [completedChordsToJacobi_apply, GradedCompletion.component_zero_mul,
    GradedCompletion.component_zero_mul, QTangleDecomposition.component_zero_nu Φ h0, one_mul, one_mul,
    GradedCompletion.component_zero_exp]

/-- The series `λ(x, y; r)` begins with the empty diagram. -/
theorem component_zero_bchSeries :
    GradedCompletion.component _ 0 bchSeries =
      TangleSpace.of ℚ (colourKinds 3) (TangleDiagram.empty _) := by
  rw [bchSeries, GradedCompletion.component_mk]
  refine (LinearEquiv.symm_apply_eq _).2 ?_
  rw [show lineExponential 0 = TangleSpace.of ℚ lineKinds (TangleDiagram.empty _) by
    simp only [lineExponential, chordPower, Nat.zero_add, Finset.sum_range_one,
      Function.iterate_zero_apply, TangleSpace.stack_empty_left, Nat.factorial_zero, Nat.sub_self,
      mul_one, Nat.cast_one, inv_one, one_smul]]
  exact (symmetrization_of_of_numLegs_le_one ℚ [(2 : Colour 3)] _ _ (List.nodup_singleton _)
    (fun s hs => by
      obtain rfl := List.mem_singleton.1 hs
      exact ⟨rfl, Function.update_self _ _ _⟩)
    (fun t ht => Function.update_of_ne (fun e => ht (by simp [e])) _ _)
    (TangleDiagram.empty _) fun _ _ => Nat.zero_le _).symm

/-- The weight of a level for a constant series `c`. -/
abbrev levelWeight (c : ℚ) : Kontsevich.Level.Shape → ℚ
  | .move rev _ _ _ _ _ => if rev then c⁻¹ else c
  | _ => 1

/-- For a constant series the clasp begins with `1`: its moves cancel in pairs. -/
theorem component_zero_compositeValue_tangleT {c : ℚ} (hc : c ≠ 0) :
    GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin 2)) 0
      (QTangleDecomposition.tangleT.compositeValue (algebraMap ℚ _ c)) = 1 := by
  have hinv : Ring.inverse (algebraMap ℚ (CompletedChordAlgebra ℚ (Fin 3)) c) =
      algebraMap ℚ _ c⁻¹ := by
    have hu : IsUnit (algebraMap ℚ (CompletedChordAlgebra ℚ (Fin 3)) c) := (Ne.isUnit hc).map _
    refine hu.mul_left_cancel ?_
    rw [Ring.mul_inverse_cancel _ hu, ← map_mul, mul_inv_cancel₀ hc, map_one]
  have hj : ∀ j, GradedCompletion.component (ChordAlgebra.degreePart ℚ _) 0
      (QTangleDecomposition.tangleT.levelValue (algebraMap ℚ _ c) j) =
        algebraMap ℚ _ (levelWeight c (QTangleDecomposition.tangleT.levels[j]).shape) := by
    intro j
    have key : ∀ l : Kontsevich.Level.Shape,
        GradedCompletion.component (ChordAlgebra.degreePart ℚ (Fin l.width)) 0
          (Kontsevich.Level.Shape.value (algebraMap ℚ _ c) l) =
            algebraMap ℚ _ (levelWeight c l) := ?_
    · unfold QTangleDecomposition.levelValue
      rw [CompletedChordAlgebra.component_pull, key]
      exact AlgHom.commutes _ _
    intro l
    cases l with
    | crossing pos t i =>
      simp only [Kontsevich.Level.Shape.value]
      refine Eq.trans ?_ (map_one _).symm
      split_ifs
      · exact CompletedChordAlgebra.component_zero_rMatrix ℚ _ _
      · exact GradedCompletion.component_zero_exp _
      · exact GradedCompletion.component_zero_one
    | cap t i => exact GradedCompletion.component_zero_one.trans (map_one _).symm
    | cup t i => exact GradedCompletion.component_zero_one.trans (map_one _).symm
    | move rev t i A B C =>
      simp only [Kontsevich.Level.Shape.value]
      cases rev
      · simp only [Bool.false_eq_true, if_false, AlgHom.commutes,
          GradedCompletion.component_algebraMap, if_pos]
        rfl
      · simp only [hinv, AlgHom.commutes, GradedCompletion.component_algebraMap, if_pos]
  have hprod : ∀ L : List (CompletedChordAlgebra ℚ QTangleDecomposition.tangleT.Strand),
      GradedCompletion.component (ChordAlgebra.degreePart ℚ _) 0 L.prod =
        (L.map (GradedCompletion.component (ChordAlgebra.degreePart ℚ _) 0)).prod := by
    intro L
    induction L with
    | nil => exact GradedCompletion.component_zero_one
    | cons y L ih =>
      rw [List.prod_cons, GradedCompletion.component_zero_mul, ih, List.map_cons, List.prod_cons]
  unfold QTangleDecomposition.compositeValue
  rw [CompletedChordAlgebra.component_glue, hprod, List.map_ofFn,
    show GradedCompletion.component (ChordAlgebra.degreePart ℚ _) 0 ∘
        QTangleDecomposition.tangleT.levelValue (algebraMap ℚ _ c) =
      algebraMap ℚ _ ∘ fun j : Fin QTangleDecomposition.tangleT.levels.length =>
        levelWeight c (QTangleDecomposition.tangleT.levels[j]).shape from
        funext hj, ← List.map_ofFn, ← map_list_prod]
  rw [show (List.ofFn fun j : Fin QTangleDecomposition.tangleT.levels.length =>
      levelWeight c (QTangleDecomposition.tangleT.levels[j]).shape).prod =
      1 * (c⁻¹ * (c * (1 * (1 * (c⁻¹ * (c * (1 * 1))))))) from rfl]
  simp only [mul_one, inv_mul_cancel₀ hc, map_one]
  exact ChordAlgebra.glue_one (QTangleDecomposition.piece_injective _) _

end FiniteTypeFoundations.LMOExamples

end
