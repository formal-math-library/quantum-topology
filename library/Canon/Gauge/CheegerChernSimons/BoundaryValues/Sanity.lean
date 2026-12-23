/-
Tests for the boundary values of a connection.
-/
import Canon.Gauge.CheegerChernSimons.BoundaryValues
import Canon.Lemmas.FurtherTheory.BoundaryValues.HalfSpace
import Canon.Lemmas.FurtherTheory.BoundaryValues.Unitriangular
import Canon.Lemmas.Manifold.PointsInto
import Canon.OblomkovRozansky.KnorrerSlice

/-!
# Tests for `FurtherTheory.HasBoundaryValuesIn` and `FurtherTheory.strictlyUpperTriangular`

* The condition does not depend on the charts: it asks that the form takes the velocities of the
  paths in the boundary into the set, or the tangent vectors of the boundary.
* For the Lie algebra of a closed group `H` it says that parallel transport along the paths in the
  boundary lies in `H`, so that the part `∂M × H` of the bundle is preserved; for the strictly upper
  triangular matrices this is the group of upper unitriangular matrices.
* On the half-space the forms `X dx₀` and `x₀ X dx₁` have boundary values zero and are not zero,
  and `X dx₁` has boundary values in `S` exactly when `S` contains the line of `X`.
* The values of a connection for `G` lie in the Lie algebra of `G`; only a manifold without boundary
  has connections with boundary values in the empty set.
* The strictly upper triangular matrices are the Lie algebra of the group of upper unitriangular
  matrices, and the space `FurtherTheory.strictUpper` of the Knörrer reduction. They are nilpotent;
  of the matrices `e`, `h`, `f` of `sl(2)` only `e` is among them.
-/

namespace FurtherTheory.BoundaryValuesSanity

open Set BoundaryValues
open scoped Manifold ContDiff Matrix.Norms.L2Operator

section General

variable {m : ℕ} [NeZero m] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace m) M] [IsManifold (𝓡∂ m) ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  (A : Gauge.Connection (𝓡∂ m) M G) (S : Set 𝔸)

/-- The connection takes the tangent vectors of the boundary into the set. -/
theorem hasBoundaryValuesIn_iff_boundaryTangentSpace :
    HasBoundaryValuesIn A S ↔ ∀ x ∈ (𝓡∂ m).boundary M,
      ∀ v ∈ Manifold.boundaryTangentSpace (𝓡∂ m) x, A x ![v] ∈ S :=
  forall₂_congr fun _ hx => forall_congr' fun v =>
    imp_congr_left (Manifold.mem_boundaryTangentSpace_iff hx v).symm

/-- The connection takes the velocities of the smooth paths in the boundary into the set: a
formulation without charts. -/
theorem hasBoundaryValuesIn_iff_velocity :
    HasBoundaryValuesIn A S ↔ ∀ ε > (0 : ℝ), ∀ p : ℝ → M,
      ContMDiffOn 𝓘(ℝ) (𝓡∂ m) ∞ p (Ioo (-ε) ε) →
        (∀ t ∈ Ioo (-ε) ε, p t ∈ (𝓡∂ m).boundary M) →
          A (p 0) ![mfderiv 𝓘(ℝ) (𝓡∂ m) p 0 (1 : ℝ)] ∈ S := by
  constructor
  · intro h ε hε p hp hb
    have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_neg_of_pos hε, hε⟩
    exact h _ (hb 0 h0) _ (Manifold.mfderiv_apply_zero_eq_zero
      ((hp.contMDiffAt (isOpen_Ioo.mem_nhds h0)).mdifferentiableAt (by simp))
      BoundarylessManifold.isInteriorPoint (hb 0 h0) (1 : ℝ))
  · intro h x hx v hv
    obtain ⟨ε, hε, p, hp, hb, rfl, rfl⟩ := Manifold.exists_boundary_path hx hv
    exact h ε hε p hp hb

/-- The values of a connection for the group `G` lie in the Lie algebra of `G`. -/
theorem hasBoundaryValuesIn_lieAlgebra : HasBoundaryValuesIn A (Gauge.lieAlgebra G) :=
  fun x _ _ _ => A.mem_lieAlgebra' x _

/-- Boundary values in the empty set occur only on manifolds without boundary. -/
theorem hasBoundaryValuesIn_empty_iff :
    HasBoundaryValuesIn A ∅ ↔ (𝓡∂ m).boundary M = ∅ :=
  ⟨fun h => eq_empty_of_forall_notMem fun x hx => h x hx 0 rfl,
    fun h x hx => by simp [h] at hx⟩

/-- Boundary values in the Lie algebra of a closed group `H`: the parallel transports along the
smooth paths in the boundary lie in `H`, so that `∂M × H` is preserved. -/
theorem hasBoundaryValuesIn_lieAlgebra_iff_holonomy [FiniteDimensional ℝ 𝔸] {H : Submonoid 𝔸}
    (hH : IsClosed (H : Set 𝔸)) :
    HasBoundaryValuesIn A (Gauge.lieAlgebra H) ↔
      ∀ Γ : ℝ → M, (∀ t ∈ Icc (0 : ℝ) 1, Γ t ∈ (𝓡∂ m).boundary M) →
        ∀ g, A.HasHolonomyAlong Γ g → g ∈ H :=
  hasBoundaryValuesIn_lieAlgebra_iff hH A

/-- Strictly upper triangular boundary values: the parallel transports along the smooth paths in
the boundary are upper unitriangular. -/
theorem hasBoundaryValuesIn_strictlyUpper_iff_holonomy {n : ℕ}
    {G : Submonoid (Matrix (Fin n) (Fin n) ℂ)} (A : Gauge.Connection (𝓡∂ m) M G) :
    HasBoundaryValuesIn A (strictlyUpperTriangular n) ↔
      ∀ Γ : ℝ → M, (∀ t ∈ Icc (0 : ℝ) 1, Γ t ∈ (𝓡∂ m).boundary M) →
        ∀ g, A.HasHolonomyAlong Γ g →
          ∀ i j, j ≤ i → g i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j :=
  hasBoundaryValuesIn_strictlyUpper_iff A

end General

section HalfSpace

variable {m : ℕ} [NeZero m] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- The boundary values of the form `∑ Λᵢ(x) dxᵢ` on the half-space are the values of
`Λ₁, …, Λₘ₋₁` on the hyperplane `x₀ = 0`. -/
theorem hasBoundaryValuesIn_halfSpace_iff
    (Λ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] 𝔸) (hΛ : ContDiff ℝ ∞ Λ)
    (S : Set 𝔸) :
    HasBoundaryValuesIn (halfSpaceConnection Λ hΛ) S ↔
      ∀ x, x 0 = 0 → ∀ v, v 0 = 0 → Λ x v ∈ S :=
  ⟨fun h x hx => h ⟨x, hx.ge⟩ ((mem_boundary_halfSpace_iff _).2 hx),
    fun h x hx => h x.1 ((mem_boundary_halfSpace_iff x).1 hx)⟩

/-- Forms on the half-plane: `dx₀` and `x₀ dx₁` have boundary values zero, since only the tangential
part at the boundary counts; `dx₁` has not, nor has `x₁ dx₁`, which vanishes at one boundary
point. -/
theorem hasBoundaryValuesIn_halfPlane :
    HasBoundaryValuesIn (m := 2)
        (halfSpaceConnection (fun _ => EuclideanSpace.proj 0) contDiff_const) ({0} : Set ℝ) ∧
      HasBoundaryValuesIn (m := 2) (halfSpaceConnection (fun x => x 0 • EuclideanSpace.proj 1)
        (by fun_prop)) ({0} : Set ℝ) ∧
      ¬ HasBoundaryValuesIn (m := 2)
        (halfSpaceConnection (fun _ => EuclideanSpace.proj 1) contDiff_const) ({0} : Set ℝ) ∧
      ¬ HasBoundaryValuesIn (m := 2) (halfSpaceConnection (fun x => x 1 • EuclideanSpace.proj 1)
        (by fun_prop)) ({0} : Set ℝ) := by
  simp only [hasBoundaryValuesIn_halfSpace_iff, mem_singleton_iff]
  refine ⟨fun x _ v hv => hv, fun x hx v _ => by simp [hx], fun h => ?_, fun h => ?_⟩
  · simpa using h 0 rfl (EuclideanSpace.single 1 1) (by simp)
  · simpa using h (EuclideanSpace.single 1 1) (by simp) (EuclideanSpace.single 1 1) (by simp)

/-- The form `X dx₁` on the half-space has boundary values in `S` exactly when `S` contains the
line of `X`. -/
theorem hasBoundaryValuesIn_dx_one_iff (X : 𝔸) (S : Set 𝔸) :
    HasBoundaryValuesIn (m := 3) (halfSpaceConnection
        (fun _ => (EuclideanSpace.proj (1 : Fin 3)).smulRight X) contDiff_const) S ↔
      ∀ t : ℝ, t • X ∈ S := by
  rw [hasBoundaryValuesIn_halfSpace_iff]
  refine ⟨fun h t => ?_, fun h x _ v _ => h (v 1)⟩
  simpa using h 0 rfl (EuclideanSpace.single 1 t) (by simp)

end HalfSpace

section StrictlyUpperTriangular

variable {n : ℕ}

/-- The space `𝔫` of the Knörrer reduction is the set of the strictly upper triangular matrices. -/
theorem coe_strictUpper :
    (strictUpper n : Set (Matrix (Fin n) (Fin n) ℂ)) = strictlyUpperTriangular n := rfl

/-- The strictly upper triangular matrices are the matrices `X` for which every `exp (t X)` is upper
unitriangular. -/
theorem mem_strictlyUpperTriangular_iff_exp (X : Matrix (Fin n) (Fin n) ℂ) :
    X ∈ strictlyUpperTriangular n ↔
      ∀ t : ℝ, ∃ g ∈ Ptolemy.unipotentSubgroup n,
        (g : Matrix (Fin n) (Fin n) ℂ) = NormedSpace.exp (t • X) := by
  rw [← lieAlgebra_unitriangularMatrices]
  rfl

/-- Of the matrices `e`, `h` and `f` of `sl(2)` only `e` is strictly upper triangular. -/
theorem strictlyUpperTriangular_two :
    !![0, 1; 0, 0] ∈ strictlyUpperTriangular 2 ∧ !![1, 0; 0, -1] ∉ strictlyUpperTriangular 2 ∧
      !![0, 0; 1, 0] ∉ strictlyUpperTriangular 2 := by
  refine ⟨fun i j hij => ?_, fun h => ?_, fun h => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · simpa using h 0 0 le_rfl
  · simpa using h 1 0 (Fin.zero_le 1)

/-- A strictly upper triangular matrix of size `n` has `n`-th power zero. -/
theorem pow_eq_zero_of_mem_strictlyUpperTriangular {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ strictlyUpperTriangular n) : X ^ n = 0 := by
  have key : ∀ k : ℕ, ∀ i j : Fin n, (j : ℕ) < i + k → (X ^ k) i j = 0 := by
    intro k
    induction k with
    | zero =>
      intro i j hij
      exact Matrix.one_apply_ne fun h => by simp [h] at hij
    | succ k ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rcases le_or_gt j l with h | h
      · rw [hX l j h, mul_zero]
      · rw [ih i l (by have : (l : ℕ) < j := h; omega), zero_mul]
  ext i j
  exact key n i j (by omega)

end StrictlyUpperTriangular

end FurtherTheory.BoundaryValuesSanity
