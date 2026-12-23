/-
The prism cochains of two successive gauge transformations of a path transport add up on
cycles, in every degree.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Covering.TransportPrismDegree
import Canon.Lemmas.GroupCohomology.TupleDoublePrism

/-!
# Composition of the prism cochains

Let `τ` be a path transport on a space `X` with values in a group `G`, let `h`, `k : X → G` be
gauge transformations and let `ω` be a group cocycle with values in a commutative group `A` and
constant coefficients.  The prism cochain of `ω` for `τ` and the product `h * k` is the sum of
the prism cochain for `τ` and `h` and of the prism cochain for the gauge transform `τ.gauge h`
and `k`, up to the coboundary of an explicit cochain, the double prism cochain.  Hence the three
prism cochains add up on cycles: the homotopies of classifying maps compose, and the prism
cochain of the trivial gauge transformation vanishes on cycles.

## Main definitions

* `PathTransport.doublePrism τ ω h k`: the double prism cochain.

## Main results

* `PathTransport.prism_mul`: the prism cochains of two successive gauge transformations and of
  their product differ by the coboundary of the double prism cochain.
* `PathTransport.linearCombination_prism_mul`: they add up on cycles, in every degree.
* `PathTransport.linearCombination_prism_one`: the prism cochain of the trivial gauge
  transformation vanishes on cycles.
* `PathTransport.prism_zero_apply`: the prism cochain in degree zero.
-/

open CategoryTheory Simplicial Opposite

universe u v w

namespace PathTransport

open SingularSimplex AlgebraicTopology groupCohomology

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] (τ : PathTransport X G)
  {A : Type w} [CommGroup A]

/-- The double prism cochain of a path transport `τ`, a group cochain `ω` of degree `n + 2` and
two gauge transformations `h` and `k`: the singular `n`-cochain whose value on a singular
simplex with vertex labels `a₀, …, a_n` for `τ` and values `h₀, …, h_n` of `h` and `k₀, …, k_n`
of `k` at its vertices is the double prism of the function of `ω` on tuples between the tuples
`(a_i)`, `(a_i h_i)` and `(a_i h_i k_i)`. -/
noncomputable def doublePrism {n : ℕ} (ω : (Fin (n + 2) → G) → A) (h k : X → G) :
    singularCochain X (Additive A) n :=
  fun s => tupleDoublePrism (homogeneous ω) (τ.vertexLabel s)
    (fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i)))
    fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i)) *
      k (toMap s (stdSimplex.vertex i))

/-- The value of the double prism cochain on a face of a singular simplex: the double prism
between the vertex labels of the simplex at the vertices of the face. -/
theorem doublePrism_δ {n : ℕ} (ω : (Fin (n + 2) → G) → A) (h k : X → G)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (j : Fin (n + 2)) :
    τ.doublePrism ω h k ((TopCat.toSSet.obj (TopCat.of X)).δ j s) =
      tupleDoublePrism (homogeneous ω) (τ.vertexLabel s ∘ j.succAbove)
        ((fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i))) ∘ j.succAbove)
        ((fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i)) *
          k (toMap s (stdSimplex.vertex i))) ∘ j.succAbove) := by
  rw [doublePrism, vertexLabel_δ]
  have hy : (fun i => ((τ.edgeValue s (j.succAbove 0) 0 * ·) ∘
        (τ.vertexLabel s ∘ j.succAbove)) i *
        h (toMap ((TopCat.toSSet.obj (TopCat.of X)).δ j s) (stdSimplex.vertex i))) =
      (τ.edgeValue s (j.succAbove 0) 0 * ·) ∘
        ((fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i))) ∘ j.succAbove) := by
    funext i
    simp only [Function.comp_apply, toMap_δ_vertex, mul_assoc]
  have hz : (fun i => ((τ.edgeValue s (j.succAbove 0) 0 * ·) ∘
        (τ.vertexLabel s ∘ j.succAbove)) i *
        h (toMap ((TopCat.toSSet.obj (TopCat.of X)).δ j s) (stdSimplex.vertex i)) *
        k (toMap ((TopCat.toSSet.obj (TopCat.of X)).δ j s) (stdSimplex.vertex i))) =
      (τ.edgeValue s (j.succAbove 0) 0 * ·) ∘
        ((fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i)) *
          k (toMap s (stdSimplex.vertex i))) ∘ j.succAbove) := by
    funext i
    simp only [Function.comp_apply, toMap_δ_vertex, mul_assoc]
  rw [hy, hz]
  exact tupleDoublePrism_comp _ (fun z => homogeneous_mul_left ω _ z) _ _ _

/-- The value on a singular simplex of the prism cochain of the gauge transform `τ.gauge h` and
a second gauge transformation `k`: the prism of the function of the group cochain on tuples
between the tuples `(a_i h_i)` and `(a_i h_i k_i)`, where the `a_i` are the vertex labels of the
simplex for `τ`. -/
theorem gauge_prism_apply_eq_tuplePrism {n : ℕ} (ω : (Fin (n + 1) → G) → A) (h k : X → G)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (τ.gauge h).prism ω k s =
      tuplePrism (homogeneous ω)
        (fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i)))
        fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i)) *
          k (toMap s (stdSimplex.vertex i)) := by
  rw [prism_apply_eq_tuplePrism, vertexLabel_gauge]
  have hz : (fun i => (((h (toMap s (stdSimplex.vertex 0)))⁻¹ * ·) ∘
        fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i))) i *
        k (toMap s (stdSimplex.vertex i))) =
      ((h (toMap s (stdSimplex.vertex 0)))⁻¹ * ·) ∘
        fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i)) *
          k (toMap s (stdSimplex.vertex i)) := by
    funext i
    simp only [Function.comp_apply, mul_assoc]
  rw [hz]
  exact tuplePrism_comp _ (fun z => homogeneous_mul_left ω _ z) _ _

/-- The value on a singular simplex of the prism cochain of the product of two gauge
transformations. -/
theorem prism_mul_apply_eq_tuplePrism {n : ℕ} (ω : (Fin (n + 1) → G) → A) (h k : X → G)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    τ.prism ω (fun x => h x * k x) s =
      tuplePrism (homogeneous ω) (τ.vertexLabel s)
        fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i)) *
          k (toMap s (stdSimplex.vertex i)) := by
  rw [prism_apply_eq_tuplePrism]
  simp only [mul_assoc]

/-- **Composition of the prism cochains in degree zero.**  For a group cocycle of degree `1`,
a homomorphism, the prism cochain of the product of two gauge transformations is the sum of the
prism cochains of the two. -/
theorem prism_mul_zero {ω : (Fin 1 → G) → A} (hω : IsMulCocycleOf (1 : G →* MulAut A) ω)
    (h k : X → G) :
    τ.prism ω (fun x => h x * k x) = τ.prism ω h + (τ.gauge h).prism ω k := by
  funext s
  have key := tuplePrism_add_sub_eq_neg_sum (fun w => hω.tupleCoboundary_homogeneous w)
    (τ.vertexLabel s) (fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i)))
    fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i)) *
      k (toMap s (stdSimplex.vertex i))
  rw [Fin.sum_univ_one, tupleDoublePrism_zero, smul_zero, neg_zero, sub_eq_zero] at key
  rw [Pi.add_apply, prism_mul_apply_eq_tuplePrism, prism_apply_eq_tuplePrism,
    gauge_prism_apply_eq_tuplePrism]
  exact key.symm

/-- **Composition of the prism cochains.**  For a group cocycle `ω` of degree `n + 2` with
constant coefficients, the prism cochain of a path transport `τ` and the product of two gauge
transformations `h` and `k` is the sum of the prism cochain of `τ` and `h`, of the prism cochain
of the gauge transform `τ.gauge h` and `k`, and of the coboundary of the double prism cochain. -/
theorem prism_mul {n : ℕ} {ω : (Fin (n + 2) → G) → A}
    (hω : IsMulCocycleOf (1 : G →* MulAut A) ω) (h k : X → G) :
    τ.prism ω (fun x => h x * k x) =
      τ.prism ω h + (τ.gauge h).prism ω k +
        singularCoboundary ℤ X (Additive A) n (τ.doublePrism ω h k) := by
  funext s
  have key := tuplePrism_add_sub_eq_neg_sum (fun w => hω.tupleCoboundary_homogeneous w)
    (τ.vertexLabel s) (fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i)))
    fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i)) *
      k (toMap s (stdSimplex.vertex i))
  rw [Pi.add_apply, Pi.add_apply, singularCoboundary_apply_eq_sum, prism_mul_apply_eq_tuplePrism,
    prism_apply_eq_tuplePrism, gauge_prism_apply_eq_tuplePrism]
  simp only [doublePrism_δ]
  linear_combination (norm := abel) -key

/-- **The prism cochains add up on cycles.**  For a group cocycle `ω` of degree `n + 1` with
constant coefficients, the values on a singular `n`-cycle `y` of the prism cochains of two
successive gauge transformations `h` and `k` of a path transport add up to the value of the
prism cochain of the product of `h` and `k`. -/
theorem linearCombination_prism_mul {n : ℕ} {ω : (Fin (n + 1) → G) → A}
    (hω : IsMulCocycleOf (1 : G →* MulAut A) ω) (h k : X → G) {y : singularChain X n}
    (hy : singularChainBoundary X n y = 0) :
    Finsupp.linearCombination ℤ (τ.prism ω fun x => h x * k x) y =
      Finsupp.linearCombination ℤ (τ.prism ω h) y +
        Finsupp.linearCombination ℤ ((τ.gauge h).prism ω k) y := by
  cases n with
  | zero =>
    rw [τ.prism_mul_zero hω h k]
    simp only [Finsupp.linearCombination_apply, Pi.add_apply, smul_add, Finsupp.sum_add]
  | succ n =>
    have key := congrArg (fun φ : singularCochain X (Additive A) (n + 1) =>
      Finsupp.linearCombination ℤ φ y) (τ.prism_mul hω h k)
    simp only [Finsupp.linearCombination_apply, Pi.add_apply, smul_add, Finsupp.sum_add] at key
    simp only [← Finsupp.linearCombination_apply] at key
    rw [linearCombination_singularCoboundary_eq, hy, map_zero, add_zero] at key
    exact key

/-- **The prism cochain of the trivial gauge transformation vanishes on cycles**, for a group
cocycle with constant coefficients: the constant homotopy of a classifying map has no phase. -/
theorem linearCombination_prism_one {n : ℕ} {ω : (Fin (n + 1) → G) → A}
    (hω : IsMulCocycleOf (1 : G →* MulAut A) ω) {y : singularChain X n}
    (hy : singularChainBoundary X n y = 0) :
    Finsupp.linearCombination ℤ (τ.prism ω fun _ => 1) y = 0 := by
  have key := τ.linearCombination_prism_mul hω (fun _ => 1) (fun _ => 1) hy
  simp only [mul_one, τ.gauge_one] at key
  exact left_eq_add.1 key

/-- In degree zero the prism cochain of a function `χ` of one group element has on a singular
`0`-simplex the value of `χ` at the value of the gauge transformation at the point. -/
theorem prism_zero_apply (χ : (Fin 1 → G) → A) (h : X → G)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌) :
    τ.prism χ h s = Additive.ofMul (χ fun _ => h (toMap s (stdSimplex.vertex 0))) := by
  rw [prism, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
  congr 2
  funext k
  rw [Fin.fin_one_eq_zero k]
  rfl

end PathTransport
