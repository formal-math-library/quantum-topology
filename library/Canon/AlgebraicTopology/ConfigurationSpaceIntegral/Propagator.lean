import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Defs

open Matrix

namespace MorseComplex

/-- The dual `A* = -Aᵀ` of an endomorphism `A` of the Morse complex `C_*(ξ₀)`, given by its matrix
in the basis of critical points: `∂* = -∂ᵀ` is the boundary operator of `C_*(-ξ₀)` and `g* = -gᵀ`
the dual combinatorial propagator.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.7.4, unnumbered (p. 27).
Catalogue: ht-con-the-chains-theta-z-xi-eta-and-theta-z-xi-eta. -/
def dualMatrix {P : Type*} (A : Matrix P P ℤ) : Matrix P P ℤ := -Aᵀ

end MorseComplex

namespace ConfigurationSpaceIntegral

section Theta

variable {P X Y C : Type*} [Fintype P] [AddCommGroup C]

/-- The chain `Θ^Z(ξ,η) = M(ξ,η) - Σ_{p,q} g_{qp} H_pq(ξ,η)` of `EC_2(π)`, for a combinatorial
propagator `g` of `C_*(ξ₀)`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.7.4, unnumbered (p. 27).
Catalogue: ht-con-the-chains-theta-z-xi-eta-and-theta-z-xi-eta. -/
def thetaZ (M : X → Y → C) (H : P → P → X → Y → C) (g : Matrix P P ℤ) (ξ : X) (η : Y) : C :=
  M ξ η - ∑ p, ∑ q, g q p • H p q ξ η

/-- The chain `Θ^{Z*}(ξ,η) = M(-ξ,η) - Σ_{p,q} g*_{qp} H_pq(-ξ,η)`, with `g* = -gᵀ`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.7.4, unnumbered (p. 27).
Catalogue: ht-con-the-chains-theta-z-xi-eta-and-theta-z-xi-eta. -/
def thetaZStar [Neg X] (M : X → Y → C) (H : P → P → X → Y → C) (g : Matrix P P ℤ) (ξ : X)
    (η : Y) : C :=
  thetaZ M H (MorseComplex.dualMatrix g) (-ξ) η

/-- The chain `Θ̂^Z(ξ,η) = Θ^Z(ξ,η) + Θ^{Z*}(ξ,η)`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
§3.7.4, unnumbered (p. 27).
Catalogue: ht-con-the-chains-theta-z-xi-eta-and-theta-z-xi-eta. -/
def thetaHat [Neg X] (M : X → Y → C) (H : P → P → X → Y → C) (g : Matrix P P ℤ) (ξ : X)
    (η : Y) : C :=
  thetaZ M H g ξ η + thetaZStar M H g ξ η

end Theta

/-- The space `E_ℓ(ξ) ⊆ (F_0 × F_0) × O` attached to an edge of a C-graph: for a separated edge
with `p` at its input and `q` at its output white vertex, the fiber product
`A_q(ξ) ×_O D_p(ξ) = {((x, y), s) | (x, s) ∈ A_q(ξ), (y, s) ∈ D_p(ξ)}`; for a compact edge,
`M_2(ξ)`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
p. 71, unnumbered.
Catalogue: ht-con-the-space-e-ell-xi-ell-attached-to-an-edge-of-a-c-graph. -/
def edgeSpace {P F O : Type*} (A D : P → Set (F × O)) (M₂ : Set ((F × F) × O)) :
    Option (P × P) → Set ((F × F) × O)
  | none => M₂
  | some (p, q) => {z | (z.1.1, z.2) ∈ A q ∧ (z.1.2, z.2) ∈ D p}

section Evaluation

variable {E F O : Type*} {Ξ : E → Type*}

/-- The domain of `Φ`: the union, over tuples `(ξ^(ℓ))_ℓ ∈ Π_ℓ Ũ^(ℓ)`, of the fiber products
`E_1(ξ^(1)) ×_O ⋯ ×_O E_{3k}(ξ^(3k))`, as triples `((ξ^(ℓ))_ℓ, ((x_ℓ, y_ℓ))_ℓ, s)`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
p. 71, unnumbered.
Catalogue: ht-con-the-evaluation-map-phi-into-f-0-6k. -/
def evaluationDomain (U : ∀ ℓ, Set (Ξ ℓ)) (edge : ∀ ℓ, Ξ ℓ → Set ((F × F) × O)) :
    Set ((∀ ℓ, Ξ ℓ) × (E → F × F) × O) :=
  {w | ∀ ℓ, w.1 ℓ ∈ U ℓ ∧ (w.2.1 ℓ, w.2.2) ∈ edge ℓ (w.1 ℓ)}

variable [∀ ℓ, TopologicalSpace (Ξ ℓ)] [TopologicalSpace F] [TopologicalSpace O]

/-- The evaluation map `Φ` into `F_0^{6k}`: it sends a point of the fiber product to its fiber
components `((x_ℓ, y_ℓ))_ℓ`, forgetting the tuple of v-gradients and the parameter `s ∈ O`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
p. 71, unnumbered.
Catalogue: ht-con-the-evaluation-map-phi-into-f-0-6k. -/
def evaluationMap (U : ∀ ℓ, Set (Ξ ℓ)) (edge : ∀ ℓ, Ξ ℓ → Set ((F × F) × O)) :
    C(evaluationDomain U edge, E → F × F) :=
  ⟨fun w ↦ w.1.2.1, by fun_prop⟩

end Evaluation

/-- The main diagonal `Δ(3) = {(x, x, x) | x ∈ F_0} ⊆ F_0³`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
p. 71, unnumbered.
Catalogue: ht-def-diagonal. -/
def tripleDiagonal (F : Type*) : Set (F × F × F) :=
  Set.range fun x ↦ (x, x, x)

/-- The diagonal `Δ ⊆ F_0^{6k}` of an oriented graph with edges `E` and vertices `V`: the
configurations `((x_ℓ, y_ℓ))_ℓ` in which all endpoints at a common vertex agree, that is, the
image of `F_0^V` under `w ↦ ((w(src ℓ), w(tgt ℓ)))_ℓ`. For a C-graph it is `Δ(3) × ⋯ × Δ(3)` after
regrouping the endpoints by trivalent vertices.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
p. 71, unnumbered.
Catalogue: ht-def-diagonal. -/
def graphDiagonal (F : Type*) {E V : Type*} (src tgt : E → V) : Set (E → F × F) :=
  Set.range fun (w : V → F) (ℓ : E) ↦ (w (src ℓ), w (tgt ℓ))

/-- The space attached to a compact edge is `M_2(ξ)`.
See more: Watanabe, Some exotic nontrivial elements of the rational homotopy groups of Diff(S⁴),
p. 71, unnumbered.
Catalogue: ht-con-the-space-e-ell-xi-ell-attached-to-an-edge-of-a-c-graph. -/
@[simp] theorem edgeSpace_none {P F O : Type*} (A D : P → Set (F × O)) (M₂ : Set ((F × F) × O)) :
    edgeSpace A D M₂ none = M₂ := rfl

end ConfigurationSpaceIntegral
