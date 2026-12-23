import Mathlib.Geometry.Manifold.GroupLieAlgebra
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic

open scoped Manifold ContDiff

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (G : Type*) [TopologicalSpace G] [ChartedSpace H G] [Group G]

instance connectedComponentOfOne_normal [IsTopologicalGroup G] :
    (Subgroup.connectedComponentOfOne G).Normal where
  conj_mem n hn g := by
    have h := (continuous_const.mul continuous_id).mul continuous_const
      |>.image_connectedComponent_subset (f := fun x : G => g * x * g⁻¹) (1 : G)
    simp only [mul_one, mul_inv_cancel] at h
    exact h ⟨n, hn, rfl⟩

abbrev componentGroup [IsTopologicalGroup G] : Type _ :=
  G ⧸ Subgroup.connectedComponentOfOne G

/-- The adjoint action `Ad g` of an element `g` of a Lie group on its Lie algebra: the derivative
at `1` of the conjugation `h ↦ g * h * g⁻¹`. -/
def adjoint [LieGroup I ∞ G] (g : G) : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G :=
  mfderiv I I (fun h : G => g * h * g⁻¹) 1

/-- The real vector space of the symmetric `k`-linear forms on the Lie algebra of a Lie group `G`
that are unchanged when `Ad g` is applied to all arguments, for every `g` in `G`. Such a form
`P` carries the invariant polynomial `x ↦ P (x, …, x)`, homogeneous of degree `k`. -/
def invariantForms [LieGroup I ∞ G] (k : ℕ) :
    Submodule ℝ (MultilinearMap ℝ (fun _ : Fin k => GroupLieAlgebra I G) ℝ) where
  carrier := {P | (∀ (σ : Equiv.Perm (Fin k)) (x : Fin k → GroupLieAlgebra I G),
      P (x ∘ σ) = P x) ∧
    ∀ (g : G) (x : Fin k → GroupLieAlgebra I G), P (fun i => adjoint I G g (x i)) = P x}
  add_mem' := fun ⟨h₁, h₂⟩ ⟨h₃, h₄⟩ =>
    ⟨fun σ x => by simp only [add_apply, h₁ σ x, h₃ σ x],
      fun g x => by simp only [add_apply, h₂ g x, h₄ g x]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  smul_mem' c _ := fun ⟨h₁, h₂⟩ =>
    ⟨fun σ x => by simp only [smul_apply, h₁ σ x],
      fun g x => by simp only [smul_apply, h₂ g x]⟩




/-- An invariant quadratic form on the Lie algebra of a Lie group `G`: a homogeneous polynomial
of degree `2` on `Lie(G)` that is unchanged under the adjoint action of `G`. It is carried by
its symmetric bilinear form `P`, which is invariant under `Ad g` in both arguments at once; the
polynomial is `x ↦ P (x, x)`.

See more: standard textbooks
Convention: a quadratic form `Q` is given by the symmetric bilinear form `P` with
`Q x = P (x, x)`; over `ℝ` the two determine each other. -/
abbrev InvariantQuadraticForm [LieGroup I ∞ G] : Type _ := invariantForms I G 2

variable {I G} in
/-- The value `Tr(x y)` of an invariant quadratic form on two elements `x`, `y` of the Lie
algebra: the value of its symmetric bilinear form. The quadratic form itself is `x ↦ Tr(x x)`.

See more: standard textbooks -/
def InvariantQuadraticForm.tr [LieGroup I ∞ G] (P : InvariantQuadraticForm I G)
    (x y : GroupLieAlgebra I G) : ℝ :=
  (P : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra I G) ℝ) ![x, y]

end LieGroup

namespace CartanMatrix

open MvPolynomial

/-- The least positive integers `dᵢ` that make `dᵢ Aᵢⱼ` symmetric in `i` and `j`, or `0` if there
are none. For the Cartan matrix `Aᵢⱼ = ⟨αᵢ, αⱼ^∨⟩` of a simple compact group, `dᵢ` is half the
squared length of the coroot `αᵢ^∨` when the shortest coroots have squared length `2`. -/
def corootWeights {ι : Type*} (A : Matrix ι ι ℤ) : ι → ℕ :=
  sInf {d | (∀ i, 0 < d i) ∧ ∀ i j, (d i : ℤ) * A i j = d j * A j i}

/-- The image `½ Σᵢⱼ dᵢ Aᵢⱼ xᵢ xⱼ` in `H⁴(BT; ℚ)` of the generator of `H⁴(BG̃; ℤ)`, for the Cartan
matrix `A` of a connected, simply connected, simple compact group `G̃` and `d = corootWeights A`.
When all roots have one length, `d = 1`, and this is the printed sum `½ Σᵢⱼ Aᵢⱼ xᵢ xⱼ`. For other
groups the unweighted sum `½ Σᵢⱼ Aᵢⱼ xᵢ xⱼ`, read literally, is not invariant under the Weyl group, and this one departs from it. -/
def torusClassOfGenerator {ι : Type*} [Fintype ι] (A : Matrix ι ι ℤ) : MvPolynomial ι ℚ :=
  ∑ i, ∑ j, C ((corootWeights A i * A i j : ℚ) / 2) * X i * X j

end CartanMatrix
