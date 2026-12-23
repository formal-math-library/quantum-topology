/-
Flags on the special ribbon graphs: the eye and the self-folded triangle.
-/
import Canon.Skein.Teichmuller.Higher.Coordinates
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

/-!
# Special ribbon graphs

The eye is a once-punctured disc with two marked points, cut into two triangles.  Two corners of the
quadrilateral of each of its edges are glued.  The flags at these corners differ by the monodromy
about the puncture, and so the four flags of a framed local system for `PGL_2` are general.  A
self-folded triangle has two of its own sides glued.

## Main results

* `AdditionalLemmas.SpecialGraphs.eval_eq_zero`: a polynomial in the entries of four invertible matrices is
  zero if it is so whenever their flags are those of a local system on the eye.
-/

open Matrix HigherTeichmuller TrivalentRibbonGraph

noncomputable section

namespace AdditionalLemmas.SpecialGraphs

variable {K : Type*} [Field K]

/-- The eye: a once-punctured disc with two marked points, cut into two triangles by the two edges
from the puncture. -/
abbrev eye : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair p := ![(p.1 + 1, 1), (p.1 + 1, 0), (p.1, 2)] p.2
  pair_involutive := by unfold Function.Involutive; decide

/-- A self-folded triangle: two of the sides of the only triangle are glued. -/
abbrev foldedTriangle : TrivalentRibbonGraph where
  Vertex := Unit
  pair p := ((), ![1, 0, 2] p.2)
  pair_involutive := fun ⟨_, i⟩ => by fin_cases i <;> rfl

/-- The area of the parallelogram of two vectors. -/
def area (v w : Fin 2 → K) : K :=
  v 0 * w 1 - v 1 * w 0

/-- Invertible matrices with the same first column have the same flag. -/
theorem flag_eq {a b : GeneralLinearGroup (Fin 2) K}
    (h : (a : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0] = (b : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0]) :
    (ProjGenLinGroup.mk a : ProjGenLinGroup (Fin 2) K ⧸ (borelUpper 2 K).map ProjGenLinGroup.mk) =
      ProjGenLinGroup.mk b := by
  refine QuotientGroup.eq.2 ⟨a⁻¹ * b, ?_, map_mul _ _ _⟩
  have h1 : ((a⁻¹ * b : GeneralLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0] =
      ![1, 0] := by
    rw [Units.val_mul, ← mulVec_mulVec, ← h, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mulVec]
  intro i j hij
  obtain ⟨rfl, rfl⟩ : i = 1 ∧ j = 0 := by
    have : j < i := hij
    omega
  simpa [mulVec, dotProduct] using congrFun h1 1

/-- If `x`, `y` and `x`, `t` are two bases of the plane, an invertible matrix fixes `x` and takes `y`
to `t`. -/
theorem exists_mulVec_eq {x y t : Fin 2 → K} (h1 : area x y ≠ 0) (h3 : area x t ≠ 0) :
    ∃ M : GeneralLinearGroup (Fin 2) K, (M : Matrix (Fin 2) (Fin 2) K) *ᵥ x = x ∧
      (M : Matrix (Fin 2) (Fin 2) K) *ᵥ y = t := by
  have key {v : Fin 2 → K} (hv : area x v ≠ 0) : ∃ N : GeneralLinearGroup (Fin 2) K,
      (N : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0] = x ∧
        (N : Matrix (Fin 2) (Fin 2) K) *ᵥ ![0, 1] = v := by
    refine ⟨GeneralLinearGroup.mkOfDetNeZero !![x 0, v 0; x 1, v 1] ?_, ?_, ?_⟩
    · rw [det_fin_two_of, mul_comm (v 0)]
      exact hv
    · funext i
      fin_cases i <;> simp [GeneralLinearGroup.mkOfDetNeZero]
    · funext i
      fin_cases i <;> simp [GeneralLinearGroup.mkOfDetNeZero]
  obtain ⟨N, hN0, hN1⟩ := key h1
  obtain ⟨N', hN0', hN1'⟩ := key h3
  have hN (v : Fin 2 → K) : (N⁻¹ : GeneralLinearGroup (Fin 2) K).1 *ᵥ (N.1 *ᵥ v) = v := by
    rw [mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]
  refine ⟨N' * N⁻¹, ?_, ?_⟩
  · rw [Units.val_mul, ← mulVec_mulVec]
    nth_rw 1 [← hN0]
    rw [hN, hN0']
  · rw [Units.val_mul, ← mulVec_mulVec, ← hN1, hN, hN1']

/-- The local system on the eye with the monodromy `M` and the flags `X`, `Y`, `Z`. -/
def eyeSystem {G : Type*} [Group G] {P : Subgroup G} (M : G) {X : G ⧸ P} (hX : M • X = X)
    (Y Z : G ⧸ P) : eye.FlaggedLocalSystem G P 1 where
  conn := ⟨fun p => ![![M⁻¹, 1, 1], ![1, M, 1]] p.1 p.2,
    fun ⟨v, i⟩ hp => by
      fin_cases v <;> fin_cases i <;> first | exact absurd rfl hp | simp,
    fun ⟨v, i⟩ hp => by
      fin_cases v <;> fin_cases i <;> first | rfl | exact absurd hp (by decide)⟩
  flag c := ![![X, Y, Z], ![X, M⁻¹ • Z, Y]] c.1 c.2
  flag_flat := fun ⟨v, i⟩ hp => by
    fin_cases v <;> fin_cases i <;> first | exact absurd rfl hp | simp [faceSucc, hX]

theorem quadFlags_eyeSystem {G : Type*} [Group G] {P : Subgroup G} (M : G) {X : G ⧸ P}
    (hX : M • X = X) (Y Z : G ⧸ P) :
    (eyeSystem M hX Y Z).quadFlags ((0 : Fin 2), 0) = ![X, Y, Z, M • Y] := by
  funext i
  fin_cases i <;> simp [eyeSystem, FlaggedLocalSystem.quadFlags]

/-- **The framed flags at an edge of the eye** are general: a polynomial in the entries of four
invertible matrices is zero if it is zero whenever their flags are those of a local system. -/
theorem eval_eq_zero [Infinite K] {f : MvPolynomial (Fin 4 × Fin 2 × Fin 2) K}
    (hf : ∀ (g : Fin 4 → GeneralLinearGroup (Fin 2) K)
      (L : eye.FlaggedLocalSystem (ProjGenLinGroup (Fin 2) K)
        ((borelUpper 2 K).map ProjGenLinGroup.mk) 1),
      (L.quadFlags ((0 : Fin 2), 0) = fun i => (ProjGenLinGroup.mk (g i) :
        ProjGenLinGroup (Fin 2) K ⧸ (borelUpper 2 K).map ProjGenLinGroup.mk)) →
      f.eval (fun p => (g p.1 : Matrix (Fin 2) (Fin 2) K) p.2.1 p.2.2) = 0)
    (g : Fin 4 → GeneralLinearGroup (Fin 2) K) :
    f.eval (fun p => (g p.1 : Matrix (Fin 2) (Fin 2) K) p.2.1 p.2.2) = 0 := by
  -- the flags occur if `x`, `y` and `x`, `t` are independent
  have key (g : Fin 4 → GeneralLinearGroup (Fin 2) K)
      (h1 : area ((g 0 : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0])
        ((g 1 : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0]) ≠ 0)
      (h3 : area ((g 0 : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0])
        ((g 3 : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0]) ≠ 0) :
      f.eval (fun p => (g p.1 : Matrix (Fin 2) (Fin 2) K) p.2.1 p.2.2) = 0 := by
    obtain ⟨M, hM0, hM1⟩ := exists_mulVec_eq h1 h3
    have hX : ProjGenLinGroup.mk M • (ProjGenLinGroup.mk (g 0) :
        ProjGenLinGroup (Fin 2) K ⧸ (borelUpper 2 K).map ProjGenLinGroup.mk) =
        ProjGenLinGroup.mk (g 0) :=
      flag_eq (a := M * g 0) (by rw [Units.val_mul, ← mulVec_mulVec, hM0])
    refine hf g (eyeSystem (ProjGenLinGroup.mk M) hX (ProjGenLinGroup.mk (g 1))
      (ProjGenLinGroup.mk (g 2))) ((quadFlags_eyeSystem _ hX _ _).trans (funext fun i => ?_))
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact flag_eq (a := M * g 1) (b := g 3) (by rw [Units.val_mul, ← mulVec_mulVec, hM1])
  -- these conditions, and that the matrices are invertible, hold off the zeros of a polynomial
  let A (i : Fin 4) : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 4 × Fin 2 × Fin 2) K) :=
    Matrix.of fun r c => MvPolynomial.X (i, r, c)
  let B (i : Fin 4) : MvPolynomial (Fin 4 × Fin 2 × Fin 2) K :=
    MvPolynomial.X (0, 0, 0) * MvPolynomial.X (i, 1, 0) -
      MvPolynomial.X (0, 1, 0) * MvPolynomial.X (i, 0, 0)
  have hfq : f * (B 1 * B 3 * ∏ i, (A i).det) = 0 := by
    refine MvPolynomial.funext fun a => ?_
    rw [map_mul, map_zero, mul_eq_zero, or_iff_not_imp_right]
    intro hq
    simp only [map_mul, map_prod, mul_eq_zero, Finset.prod_eq_zero_iff, not_or, not_exists,
      not_and, Finset.mem_univ, true_implies] at hq
    have hdet (i : Fin 4) : (Matrix.of fun r c => a (i, r, c)).det ≠ 0 := by
      simpa [A, det_fin_two] using hq.2 i
    exact key (fun i => GeneralLinearGroup.mkOfDetNeZero _ (hdet i))
      (by simpa [B, area, mulVec, dotProduct, GeneralLinearGroup.mkOfDetNeZero] using hq.1.1)
      (by simpa [B, area, mulVec, dotProduct, GeneralLinearGroup.mkOfDetNeZero] using hq.1.2)
  have hq : B 1 * B 3 * ∏ i, (A i).det ≠ 0 := fun h => by
    have := congrArg (MvPolynomial.eval fun p : Fin 4 × Fin 2 × Fin 2 =>
      (![!![1, 0; 0, 1], !![1, 0; 1, 1], !![1, 0; 0, 1], !![1, 0; 1, 1]] :
        Fin 4 → Matrix (Fin 2) (Fin 2) K) p.1 p.2.1 p.2.2) h
    simp [A, B, det_fin_two, Fin.prod_univ_succ] at this
  rw [(mul_eq_zero.1 hfq).resolve_right hq, map_zero]

end AdditionalLemmas.SpecialGraphs
