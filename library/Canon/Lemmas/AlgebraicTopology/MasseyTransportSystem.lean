/-
Complete defining systems and path transports in unitriangular matrices.
-/
import Canon.Lemmas.AlgebraicTopology.MasseyTransport
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.Covering.TransportLoops

/-!
# Complete systems as path transports

A complete system of one-cochains gives a path transport with values in the unitriangular
matrices, whose value on a loop at a given point is the matrix of the system on it, and every such
transport is that of a complete system, given by the transports along the edges.

## Main results

* `AlgebraicTopology.Massey.exists_pathTransport`
* `AlgebraicTopology.Massey.exists_isSystem_of_pathTransport`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace AlgebraicTopology.Massey

variable {X : Type u} [TopologicalSpace X] {n : ℕ} {a : ℕ → ℕ → singularCochain X ℤ 1}

/-- The path transport of a complete system. -/
theorem exists_pathTransport [PathConnectedSpace X] (ha : IsSystem n n a) (x : X) :
    ∃ σ : PathTransport X ↥(level n 0), ∀ γ : Path x x,
      ((σ.toFun γ : ↥(level n 0)) : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ).val =
        matrix n a (Hurewicz.pathSimplex γ) := by
  obtain ⟨θ₀, hmem, hval⟩ := exists_transport ha x
  let θ := θ₀.codRestrict (level n 0) hmem
  let u := θ (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x)))
  refine ⟨{ toFun := fun p => u * (θ (Hurewicz.conjLoopClass x p))⁻¹ * u⁻¹
            map_trans := fun p q => by
              rw [Hurewicz.conjLoopClass_trans, map_mul]
              group
            map_homotopic := fun h => by
              unfold Hurewicz.conjLoopClass
              rw [Hurewicz.mk_conjPath, Hurewicz.mk_conjPath,
                (FundamentalGroupoid.fromPath_eq_iff_homotopic _ _).2 h] }, fun γ => ?_⟩
  have h1 : u * (θ (Hurewicz.conjLoopClass x γ))⁻¹ * u⁻¹ =
      (θ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)))⁻¹ := by
    rw [Hurewicz.conjLoopClass_loop, map_mul, map_mul, map_inv]
    simp only [u]
    group
  change ((u * (θ (Hurewicz.conjLoopClass x γ))⁻¹ * u⁻¹ : ↥(level n 0)) :
    (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ).val = _
  rw [h1]
  exact hval γ

/-- The complete system of a path transport in unitriangular matrices. -/
theorem exists_isSystem_of_pathTransport (τ : PathTransport X ↥(level n 0)) :
    ∃ a : ℕ → ℕ → singularCochain X ℤ 1, IsSystem n n a ∧
      ∀ {x y : X} (γ : Path x y) (i j : ℕ) (hij : i < j) (hj : j ≤ n),
        a i j (Hurewicz.pathSimplex γ) =
          -((τ.toFun γ : ↥(level n 0)) : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ).val
            ⟨i, by omega⟩ ⟨j, by omega⟩ := by
  let T : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
    fun σ => ((τ.edgeValue σ 0 1 : ↥(level n 0)) : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ).val
  let a : ℕ → ℕ → singularCochain X ℤ 1 := fun i j σ =>
    if h : i ≤ n ∧ j ≤ n then -T σ ⟨i, by omega⟩ ⟨j, by omega⟩ else 0
  have hT : ∀ σ, matrix n a σ = T σ := fun σ => by
    ext i j
    by_cases hij : i < j
    · rw [matrix_apply_of_lt hij]
      simp only [a, dif_pos (And.intro (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)),
        neg_neg]
    · refine Eq.trans ?_ (((τ.edgeValue σ 0 1).2 i j
        (by have := not_lt.1 hij; have := Fin.le_def.1 this; omega)).1).symm
      rcases (not_lt.1 hij).lt_or_eq with h | rfl
      · rw [matrix_apply_of_gt h, Matrix.one_apply_ne h.ne']
      · rw [matrix_apply_self, Matrix.one_apply_eq]
  refine ⟨a, fun i j hij hj hji => funext fun s => ?_, fun {x y} γ i j hij hj => ?_⟩
  · have h := matrix_triangle_apply (n := n) (a := a) s
      (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) hij
    have hmul : T ((TopCat.toSSet.obj (TopCat.of X)).δ 2 s) *
        T ((TopCat.toSSet.obj (TopCat.of X)).δ 0 s) =
        T ((TopCat.toSSet.obj (TopCat.of X)).δ 1 s) := by
      simp only [T, PathTransport.edgeValue_δ]
      rw [← Units.val_mul, ← Subgroup.coe_mul]
      exact congrArg (fun g : ↥(level n 0) => Units.val g.1) (τ.edgeValue_mul s 0 1 2)
    rw [hT, hT, hT, hmul, left_eq_add, sub_eq_zero] at h
    exact h.symm
  · simp only [a, dif_pos (show i ≤ n ∧ j ≤ n from ⟨by omega, hj⟩), T, PathTransport.edgeValue]
    have h0 : (![0, 1] : Fin 2 → Fin 2) = id := by
      funext k
      fin_cases k <;> rfl
    rw [τ.toFun_congr (SingularSimplex.vertexPath (Hurewicz.pathSimplex γ) 0 1) γ fun t => ?_]
    refine Eq.trans ?_ (Hurewicz.simplexPath_pathSimplex_apply γ t)
    change SingularSimplex.toMap (Hurewicz.pathSimplex γ)
      (stdSimplex.map ![0, 1] (stdSimplexHomeomorphUnitInterval.symm t)) = _
    rw [h0, stdSimplex.map_id_apply]
    rfl

end AlgebraicTopology.Massey
