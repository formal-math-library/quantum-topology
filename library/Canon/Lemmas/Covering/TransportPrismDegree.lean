/-
The prism cochain of a gauge transformation of a path transport, in every degree.
-/
import Canon.Lemmas.Covering.TransportCochainDegree
import Canon.Lemmas.GroupCohomology.TuplePrism

/-!
# The prism cochain of a gauge transformation

Let `τ` be a path transport on a space `X` with values in a group `G`, let `h : X → G` be a gauge
transformation and let `ω` be a group cochain of degree `n + 1` with values in a commutative
group `A` and constant coefficients.  The singular cochains of `ω` for `τ` and for the gauge
transform `τ.gauge h` differ by the coboundary of an explicit singular `n`-cochain, the prism
cochain, and by the prism cochain of the coboundary of `ω`; for a cocycle `ω` the difference is
the coboundary of the prism cochain.

On a singular `n`-simplex with transports `g₁, …, g_n` along its consecutive edges and values
`h₀, …, h_n` of `h` at its vertices, the prism cochain is the alternating sum over `i ≤ n` of
the values `ω (g₁, …, g_i, h_i, h_i⁻¹ g_{i+1} h_{i+1}, …, h_{n-1}⁻¹ g_n h_n)`.

The proof passes to the vertex labels `a_i = τ (e₀ᵢ)` of the simplex, the transports along its
edges from the vertex `0` to the vertex `i`: the value of the cochain of `ω` on the simplex is
the function of `ω` on tuples at `(a₀, …, a_n)`, the value for the gauge transform is its value
at `(a₀ h₀, …, a_n h_n)`, and the prism cochain is the prism of this function between the two
tuples.

## Main definitions

* `PathTransport.prismLabel τ h s i`: the argument of `ω` in the `i`-th term of the prism
  cochain.
* `PathTransport.prism τ ω h`: the prism cochain.
* `PathTransport.vertexLabel τ s`: the vertex labels of a singular simplex.

## Main results

* `PathTransport.cochain_gauge_eq`: the cochains of `ω` for `τ.gauge h` and for `τ` differ by
  the coboundary of the prism cochain of `ω` and the prism cochain of the coboundary of `ω`.
* `PathTransport.cochain_gauge`: for a cocycle they differ by the coboundary of the prism
  cochain.
* `PathTransport.prism_two`: in degree two the prism cochain is `PathTransport.prism₃`.
-/

open CategoryTheory Simplicial Opposite

universe u v w

namespace PathTransport

open SingularSimplex AlgebraicTopology groupCohomology

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] (τ : PathTransport X G)
  {A : Type w}

/-- The labels of the `i`-th simplex of the prism over a singular `n`-simplex `s`, for a path
transport `τ` and a gauge transformation `h`: the transports `g₁, …, g_i` of `τ` along the first
`i` consecutive edges of `s`, then the value `h_i` of `h` at the vertex `i` of `s`, then the
gauge transforms `h_i⁻¹ g_{i+1} h_{i+1}, …, h_{n-1}⁻¹ g_n h_n` of the transports along the
remaining consecutive edges. -/
noncomputable def prismLabel {n : ℕ} (h : X → G) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (i : Fin (n + 1)) (k : Fin (n + 1)) : G :=
  if k.castSucc ≤ i.castSucc then
    if k.succ ≤ i.castSucc then τ.edgeValue s (i.predAbove k.castSucc) (i.predAbove k.succ)
    else h (toMap s (stdSimplex.vertex i))
  else (h (toMap s (stdSimplex.vertex (i.predAbove k.castSucc))))⁻¹ *
    τ.edgeValue s (i.predAbove k.castSucc) (i.predAbove k.succ) *
      h (toMap s (stdSimplex.vertex (i.predAbove k.succ)))

/-- The prism cochain of a path transport `τ`, a group cochain `ω` of degree `n + 1` and a gauge
transformation `h`: the singular `n`-cochain whose value on a singular simplex with transports
`g₁, …, g_n` along its consecutive edges and values `h₀, …, h_n` of `h` at its vertices is the
alternating sum over `i ≤ n` of the values
`ω (g₁, …, g_i, h_i, h_i⁻¹ g_{i+1} h_{i+1}, …, h_{n-1}⁻¹ g_n h_n)`, written additively. -/
noncomputable def prism [CommGroup A] {n : ℕ} (ω : (Fin (n + 1) → G) → A) (h : X → G) :
    singularCochain X (Additive A) n :=
  fun s => ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • Additive.ofMul (ω (τ.prismLabel h s i))

/-- The vertex labels of a singular simplex for a path transport: the transports along the edges
of the simplex from its vertex `0` to its vertex `i`. -/
noncomputable def vertexLabel {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    Fin (n + 1) → G :=
  fun i => τ.edgeValue s 0 i

/-- The transport along an edge of a singular simplex is the quotient of the vertex labels of
its ends. -/
theorem inv_vertexLabel_mul_vertexLabel {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (i j : Fin (n + 1)) : (τ.vertexLabel s i)⁻¹ * τ.vertexLabel s j = τ.edgeValue s i j := by
  rw [vertexLabel, vertexLabel, ← τ.edgeValue_mul s 0 i j, inv_mul_cancel_left]

/-- The value of the cochain of a path transport and a group cochain `ω` on a singular simplex
is the function of `ω` on tuples at the vertex labels of the simplex. -/
theorem cochain_eq_homogeneous {n : ℕ} (ω : (Fin n → G) → A)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    τ.cochain ω s = homogeneous ω (τ.vertexLabel s) := by
  rw [cochain_apply, homogeneous]
  simp only [inv_vertexLabel_mul_vertexLabel]

/-- The vertex labels of a face of a singular simplex are the vertex labels of the simplex at
the vertices of the face, translated on the left. -/
theorem vertexLabel_δ {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌)
    (k : Fin (n + 2)) :
    τ.vertexLabel ((TopCat.toSSet.obj (TopCat.of X)).δ k s) =
      (τ.edgeValue s (k.succAbove 0) 0 * ·) ∘ (τ.vertexLabel s ∘ k.succAbove) := by
  funext i
  simp only [vertexLabel, Function.comp_apply, edgeValue_δ, edgeValue_mul]

/-- The vertex labels of a singular simplex for the gauge transform of a path transport. -/
theorem vertexLabel_gauge (h : X → G) {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (τ.gauge h).vertexLabel s =
      ((h (toMap s (stdSimplex.vertex 0)))⁻¹ * ·) ∘
        fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i)) := by
  funext i
  simp only [vertexLabel, Function.comp_apply, edgeValue_gauge, mul_assoc]

/-- The cochain of a group cochain for the gauge transform of a path transport: its value on a
singular simplex is the function of the cochain on tuples at the vertex labels multiplied on
the right by the values of the gauge transformation at the vertices. -/
theorem cochain_gauge_eq_homogeneous {n : ℕ} (ω : (Fin n → G) → A) (h : X → G)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    (τ.gauge h).cochain ω s =
      homogeneous ω fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i)) := by
  rw [cochain_eq_homogeneous, vertexLabel_gauge, homogeneous_mul_left]

/-- The labels of the `i`-th simplex of the prism over a singular simplex are the quotients of
the consecutive entries of the `i`-th tuple of the prism between the vertex labels `a` of the
simplex and the tuple `(a₀ h₀, …, a_n h_n)`. -/
theorem prismLabel_eq_inv_mul (h : X → G) {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (i k : Fin (n + 1)) :
    τ.prismLabel h s i k =
      (prismTuple (τ.vertexLabel s)
          (fun j => τ.vertexLabel s j * h (toMap s (stdSimplex.vertex j))) i k.castSucc)⁻¹ *
        prismTuple (τ.vertexLabel s)
          (fun j => τ.vertexLabel s j * h (toMap s (stdSimplex.vertex j))) i k.succ := by
  unfold prismLabel prismTuple
  split_ifs with h1 h2 h2
  · exact (τ.inv_vertexLabel_mul_vertexLabel s _ _).symm
  · have hk : k = i := by
      rw [Fin.le_def] at h1 h2
      simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
      exact Fin.ext (by omega)
    subst hk
    rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self, inv_mul_cancel_left]
  · rw [Fin.le_def] at h1 h2
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    omega
  · rw [← τ.inv_vertexLabel_mul_vertexLabel s, mul_inv_rev]
    simp only [mul_assoc]

variable [CommGroup A]

/-- The value of the prism cochain on a singular simplex is the prism of the function of the
group cochain on tuples, between the vertex labels `a` of the simplex and the tuple
`(a₀ h₀, …, a_n h_n)`. -/
theorem prism_apply_eq_tuplePrism {n : ℕ} (ω : (Fin (n + 1) → G) → A) (h : X → G)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    τ.prism ω h s = tuplePrism (homogeneous ω) (τ.vertexLabel s)
      fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i)) := by
  unfold prism tuplePrism homogeneous
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 3
  funext k
  exact τ.prismLabel_eq_inv_mul h s i k

/-- The value of the prism cochain on a face of a singular simplex: the prism between the vertex
labels of the simplex at the vertices of the face. -/
theorem prism_δ {n : ℕ} (ω : (Fin (n + 1) → G) → A) (h : X → G)
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (k : Fin (n + 2)) :
    τ.prism ω h ((TopCat.toSSet.obj (TopCat.of X)).δ k s) =
      tuplePrism (homogeneous ω) (τ.vertexLabel s ∘ k.succAbove)
        ((fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i))) ∘ k.succAbove) := by
  rw [prism_apply_eq_tuplePrism, vertexLabel_δ]
  have hy : (fun i => ((τ.edgeValue s (k.succAbove 0) 0 * ·) ∘
        (τ.vertexLabel s ∘ k.succAbove)) i *
        h (toMap ((TopCat.toSSet.obj (TopCat.of X)).δ k s) (stdSimplex.vertex i))) =
      (τ.edgeValue s (k.succAbove 0) 0 * ·) ∘
        ((fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i))) ∘ k.succAbove) := by
    funext i
    simp only [Function.comp_apply, toMap_δ_vertex, mul_assoc]
  rw [hy]
  exact tuplePrism_comp _ (fun z => homogeneous_mul_left ω _ z) _ _

/-- **The prism identity for path transports.**  A gauge transformation `h` changes the cochain
of a path transport and a group cochain `ω` of degree `n + 1` by the coboundary of the prism
cochain of `ω` and by the prism cochain of the coboundary of `ω`. -/
theorem cochain_gauge_eq {n : ℕ} (ω : (Fin (n + 1) → G) → A) (h : X → G) :
    (τ.gauge h).cochain ω =
      τ.cochain ω + singularCoboundary ℤ X (Additive A) n (τ.prism ω h) +
        τ.prism (mulCoboundaryOf (1 : G →* MulAut A) ω) h := by
  funext s
  rw [Pi.add_apply, Pi.add_apply, singularCoboundary_apply_eq_sum, cochain_gauge_eq_homogeneous,
    cochain_eq_homogeneous, prism_apply_eq_tuplePrism]
  simp only [prism_δ]
  have key := tuplePrism_tupleCoboundary_add_sum (n + 1) (homogeneous ω) (τ.vertexLabel s)
    fun i => τ.vertexLabel s i * h (toMap s (stdSimplex.vertex i))
  have hd : tupleCoboundary (homogeneous ω) =
      homogeneous (mulCoboundaryOf (1 : G →* MulAut A) ω) :=
    funext fun a => tupleCoboundary_homogeneous ω a
  rw [hd] at key
  linear_combination (norm := abel) -key

/-- A gauge transformation `h` changes the cochain of a path transport and a group cocycle `ω`
of degree `n + 1`, for constant coefficients, by the coboundary of the prism cochain. -/
theorem cochain_gauge {n : ℕ} {ω : (Fin (n + 1) → G) → A}
    (hω : IsMulCocycleOf (1 : G →* MulAut A) ω) (h : X → G) :
    (τ.gauge h).cochain ω =
      τ.cochain ω + singularCoboundary ℤ X (Additive A) n (τ.prism ω h) := by
  rw [cochain_gauge_eq]
  have h0 : τ.prism (mulCoboundaryOf (1 : G →* MulAut A) ω) h = 0 := by
    funext s
    unfold prism
    simp only [hω _, ofMul_one, smul_zero, Finset.sum_const_zero]
    rfl
  rw [h0, add_zero]

/-- The prism cochain of the trivial group cochain vanishes. -/
theorem prism_one {n : ℕ} (h : X → G) : τ.prism (1 : (Fin (n + 1) → G) → A) h = 0 := by
  funext s
  unfold prism
  simp only [Pi.one_apply, ofMul_one, smul_zero, Finset.sum_const_zero]
  rfl

/-- In degree two the prism cochain is the `2`-cochain of the prism for a function of three
group elements. -/
theorem prism_two (ω : G → G → G → A) (h : X → G) :
    τ.prism (fun g : Fin 3 → G => ω (g 0) (g 1) (g 2)) h = τ.prism₃ ω h := by
  funext s
  have e00 : τ.prismLabel h s 0 0 = h (toMap s (stdSimplex.vertex 0)) := rfl
  have e01 : τ.prismLabel h s 0 1 = (h (toMap s (stdSimplex.vertex 0)))⁻¹ * τ.edgeValue s 0 1 *
      h (toMap s (stdSimplex.vertex 1)) := rfl
  have e02 : τ.prismLabel h s 0 2 = (h (toMap s (stdSimplex.vertex 1)))⁻¹ * τ.edgeValue s 1 2 *
      h (toMap s (stdSimplex.vertex 2)) := rfl
  have e10 : τ.prismLabel h s 1 0 = τ.edgeValue s 0 1 := rfl
  have e11 : τ.prismLabel h s 1 1 = h (toMap s (stdSimplex.vertex 1)) := rfl
  have e12 : τ.prismLabel h s 1 2 = (h (toMap s (stdSimplex.vertex 1)))⁻¹ * τ.edgeValue s 1 2 *
      h (toMap s (stdSimplex.vertex 2)) := rfl
  have e20 : τ.prismLabel h s 2 0 = τ.edgeValue s 0 1 := rfl
  have e21 : τ.prismLabel h s 2 1 = τ.edgeValue s 1 2 := rfl
  have e22 : τ.prismLabel h s 2 2 = h (toMap s (stdSimplex.vertex 2)) := rfl
  rw [prism, Fin.sum_univ_three, prism₃, prismTerm, e00, e01, e02, e10, e11, e12, e20, e21, e22]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    even_two, Even.neg_pow, one_pow]
  abel

/-- The prism cochain is natural for pull-backs along a continuous map `f`: the prism cochain of
the pull-back of a path transport and a gauge transformation that agrees at the vertices of a
singular simplex with the pull-back of a gauge transformation `g` of the target, takes on the
simplex the value of the prism cochain of the transport and `g` on the image simplex. -/
theorem prism_comap {Y : Type u} [TopologicalSpace Y] (f : C(Y, X)) {n : ℕ}
    (ω : (Fin (n + 1) → G) → A) (h : Y → G) (g : X → G)
    (σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌)
    (hk : ∀ k : Fin (n + 1), h (toMap σ (stdSimplex.vertex k)) =
      g (f (toMap σ (stdSimplex.vertex k)))) :
    (τ.comap f).prism ω h σ =
      τ.prism ω g ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) σ) := by
  unfold prism
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 3
  funext k
  unfold prismLabel
  simp only [hk, toMap_map, edgeValue_comap]

end PathTransport
