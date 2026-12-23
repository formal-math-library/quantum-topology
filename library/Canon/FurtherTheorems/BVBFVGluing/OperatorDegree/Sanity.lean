/-
Tests of the degree of an operator on functionals.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.Lemmas.FieldTheory.BVBFV.BoundaryDerivative
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Degree
import Canon.Lemmas.FurtherNotions.BVBFV.Laplacian
import Canon.FurtherTheorems.BVBFVGluing.OperatorDegree

/-!
# Tests of the degree of an operator

* The boundary operator of abelian BF theory and the BV Laplacian have degree one, a derivative has
  the opposite of the degree of its coordinate, and multiplication has the degree of the factor.
  Multiplication by a coordinate of ghost number one has degree one.
* The degrees of a composition add.
* Two operators that agree on the formal functionals have the same degrees.
* The identity is not of degree one.
-/

noncomputable section

namespace FurtherTheorems.BVBFVGluing.OperatorDegreeTest

open BVBFV

variable {W : GradedSpace.{0}} {R : Type} [CommRing R] [Algebra ℝ R]

/-- **The boundary operator of abelian BF theory** has degree one. -/
theorem isOfDegree_abelianBoundaryOperator {n : ℕ} (P : PolarisedManifold n) (ħ : ℝ)
    (V : ℤ → Type) [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)] :
    IsOfDegree 1 (abelianBoundaryOperator (V := V) P ħ) := fun k f hmem hf => by
  have h := hasDegree_derivation (boundaryDerivative (V := V) P) hf
  rw [sub_neg_eq_add] at h
  rw [abelianBoundaryOperator_eq P ħ hmem]
  exact h.smul _

/-- **The BV Laplacian** has degree one. -/
theorem isOfDegree_laplacian {V : ℤ → Type} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
    (b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ) (B : GradedSpace.{0}) :
    IsOfDegree 1 (laplacian b : (List ((GradedSpace.ofDegrees V).prod B).Point → R) → _) :=
  fun _ _ _ hf => FurtherNotions.OddSymplectic.hasDegree_laplacian hf

/-- The derivative by a vector lowers the degree by that of its coordinate. -/
theorem isOfDegree_derivative (x : W.Point) :
    IsOfDegree (-W.degree x.1) fun (f : List W.Point → R) l => f (x :: l) := fun k f _ hf l hl =>
  hf _ fun h => hl (by
    rw [GradedSpace.listDegree, List.map_cons, List.sum_cons] at h
    rw [GradedSpace.listDegree]
    omega)

/-- Multiplication by a functional of degree `m` has degree `m`. -/
theorem isOfDegree_mul {m : ℤ} {g : List W.Point → R} (hg : HasDegree m g) :
    IsOfDegree m (BVBFV.mul g) := fun k f _ hf => by
  rw [add_comm]
  exact hg.mul hf

/-- Multiplication by a linear coordinate on the part `i`, that is by a functional that vanishes but
on single vectors of this part, raises the degree by the ghost number of that coordinate. -/
theorem isOfDegree_mul_coordinate (i : W.Index) {g : List W.Point → R}
    (hg : ∀ l, (∀ v, l ≠ [⟨i, v⟩]) → g l = 0) : IsOfDegree (W.degree i) (BVBFV.mul g) :=
  isOfDegree_mul fun l hl => hg l fun v h => hl (by simp [h, GradedSpace.listDegree])

/-- The degrees of a composition add. -/
theorem isOfDegree_comp {m m' : ℤ} {S T : (List W.Point → R) → List W.Point → R}
    (hS : IsOfDegree m S) (hT : IsOfDegree m' T)
    (h : ∀ f ∈ formalFunctions W R, T f ∈ formalFunctions W R) :
    IsOfDegree (m' + m) (S ∘ T) := fun k f hf hk => by
  rw [← add_assoc]
  exact hS _ _ (h f hf) (hT k f hf hk)

/-- Two operators that agree on the formal functionals have the same degrees. -/
theorem isOfDegree_congr {m : ℤ} {S T : (List W.Point → R) → List W.Point → R}
    (h : ∀ f ∈ formalFunctions W R, S f = T f) : IsOfDegree m S ↔ IsOfDegree m T :=
  ⟨fun hS k f hf hk => h f hf ▸ hS k f hf hk, fun hT k f hf hk => (h f hf).symm ▸ hT k f hf hk⟩

/-- The identity is not of degree one. -/
theorem not_isOfDegree_id [Nontrivial R] :
    ¬ IsOfDegree 1 (id : (List W.Point → R) → List W.Point → R) := fun h => by
  have h1 := h 0 one ⟨by simp [one], by simp [one], by simp [one]⟩ hasDegree_one [] (by
    simp [GradedSpace.listDegree])
  simp [one] at h1

end FurtherTheorems.BVBFVGluing.OperatorDegreeTest

end
