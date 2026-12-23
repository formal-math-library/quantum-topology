/-
The equivariant invariants as sums over graphs of products over their edges and vertices.
-/
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.ToricInvariant.FixedIntegral
import Canon.Lemmas.AlgebraicGeometry.GromovWitten.ToricInvariant.TorusWeight
import Canon.Lemmas.FurtherNotions.FixedLocus.Line
import Canon.Lemmas.TopologicalVertex.Gluing.Geometry
import Mathlib.Data.Fin.VecNotation

/-!
# The invariants as sums over graphs

The integral over the locus of the fixed maps with one graph is a product over the edges and the
vertices of the graph, a rational function of the equivariant parameters.  So the invariants are sums
of such functions.

## Main definitions

* `GromovWitten.ToricTriangulation.LocalizationGraph.term`: the product for one graph.
* `GromovWitten.ToricTriangulation.constantMapTerm`: the sum for the constant maps.

## Main results

* `GromovWitten.ToricTriangulation.map_descendantInvariant`,
  `GromovWitten.ToricTriangulation.descendantInvariant_eq_iff`: the values of an invariant.
* `GromovWitten.ToricTriangulation.descendantInvariant_eq`: the invariants as sums over graphs.
* `GromovWitten.ToricTriangulation.gwInvariant_of_ne_zero`: `N_(g,β)` is the sum of the terms of
  the graphs.
* `GromovWitten.ToricTriangulation.gwInvariant_class_zero`: `N_(g,0)` is the sum of the vertex
  contributions without nodes.
-/

noncomputable section

open Finset FurtherNotions

namespace GromovWitten

/-- Without marked points the marked vertex contribution is the vertex contribution, times the
weights of the nodes if there are any. -/
theorem markedVertexContribution_zero {K : Type*} [Field K] [Algebra ℚ K] (g : ℕ) (w : Fin 3 → K)
    {m : ℕ} (z : Fin m → K) : markedVertexContribution g w z 0 =
      match m, z with
      | 0, _ => vertexContribution g w fun j : Fin 0 => j.elim0
      | _ + 1, z => (∏ j, z j) * vertexContribution g w fun j => (z j, 1) := by
  cases m
  · rw [markedVertexContribution, if_pos rfl, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    exact congrArg _ (Subsingleton.elim _ _)
  · exact if_pos rfl

namespace ToricTriangulation

variable {X : ToricTriangulation}

namespace LocalizationGraph

variable (Γ : X.LocalizationGraph)

/-- The factor of one edge. -/
def edgeFactor (e : Fin Γ.numEdges) : EquivariantField :=
  edgeContribution (X.tangentWeight (Γ.side e).source.1 (Γ.side e).source.2)
    (X.tangentWeight (Γ.side e).source.1 ((Γ.side e).source.2 + 1))
    (X.tangentWeight (Γ.side e).source.1 ((Γ.side e).source.2 + 2))
    (Γ.side e).normalDegree.1 (Γ.side e).normalDegree.2 (Γ.degree e)

/-- The factor of one vertex, the marked points on it having the exponents `a`. -/
def vertexFactor (v : Fin Γ.numVertices) (a : Multiset ℕ := 0) : EquivariantField :=
  markedVertexContribution (Γ.genus v) (X.tangentWeight (Γ.place v))
    (fun j : Fin (Γ.flags v).length =>
      X.tangentWeight (Γ.place v) (Γ.endAxis ((Γ.flags v).get j).1 ((Γ.flags v).get j).2) /
        (Γ.degree ((Γ.flags v).get j).1 : EquivariantField)) a

/-- The term of a numbered graph with the exponents `a` of the marked points on each vertex: the
factors of its vertices and edges over `V! E! 2^E`. -/
def term (a : Fin Γ.numVertices → Multiset ℕ := fun _ => 0) : EquivariantField :=
  (∏ e, Γ.edgeFactor e) * (∏ v, Γ.vertexFactor v (a v)) /
    ((Γ.numVertices.factorial * Γ.numEdges.factorial * 2 ^ Γ.numEdges : ℕ) : EquivariantField)

/-- The term of a numbered graph with the marked points put on its vertices in every way, each
insertion restricted to the fixed point of the vertex of its marked point. -/
def markedTerm {n : ℕ} (a : Fin n → ℕ) (γ : Fin n → Fin X.numTriangles → EquivariantField) :
    EquivariantField :=
  ∑ p : Fin n → Fin Γ.numVertices,
    (∏ j, γ j (Γ.place (p j))) * Γ.term fun v => (univ.filter fun j => p j = v).val.map a

/-- A field homomorphism carries the term of a graph to that for the images of the weights. -/
theorem map_graphTerm {K L : Type*} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L] (φ : K →+* L)
    (w : Fin X.numTriangles → Fin 3 → K) (a : Fin Γ.numVertices → Multiset ℕ) :
    φ (Γ.graphTerm w a) = Γ.graphTerm (fun σ i => φ (w σ i)) a := by
  simp only [graphTerm, map_div₀, map_mul, map_prod, FixedLocus.map_edgeContribution,
    FixedLocus.map_markedVertexContribution, map_natCast]

/-- **The value of the term of a graph** is the integral over the locus of the fixed maps. -/
theorem map_term (φ : EquivariantField →+* ℂ) (a : Fin Γ.numVertices → List ℕ) :
    φ (Γ.term fun v => a v) = Γ.fixedIntegral (fun σ i => φ (X.tangentWeight σ i)) a := by
  have h0 : ∀ σ i, φ (X.tangentWeight σ i) ≠ 0 := fun σ i =>
    (map_ne_zero φ).2 (X.tangentWeight_ne_zero σ i)
  rw [Γ.fixedIntegral_eq_graphTerm (fun e b => h0 _ _) (fun e i hi k _ h => ?_),
    ← map_graphTerm]
  · rfl
  · have hs : (Γ.side e).source.2 ≠ (Γ.side e).source.2 + i := by simpa using hi
    refine X.tangentWeight_div_ne_ratCast (Γ.side e).source.1 hs (k / Γ.degree e) (φ.injective ?_)
    rw [map_div₀, div_eq_iff (h0 _ _), map_ratCast, sub_eq_zero.1 h]
    push_cast
    ring

end LocalizationGraph

variable (X)

/-- The term of the constant maps of genus `g`: their fixed loci are the moduli of curves at the
fixed points, and each gives the vertex contribution without nodes, times the insertions
restricted there; it is zero where there is no stable curve. -/
def constantMapTerm (g : ℕ) {n : ℕ} (a : Fin n → ℕ)
    (γ : Fin n → Fin X.numTriangles → EquivariantField) : EquivariantField :=
  ∑ σ, (∏ j, γ j σ) *
    markedVertexContribution g (X.tangentWeight σ) (fun j : Fin 0 => j.elim0) (univ.val.map a)

/-- **The values of an invariant** are the integrals over the locus of the fixed maps. -/
theorem map_descendantInvariant (φ : EquivariantField →+* ℂ) (g : ℕ) (β : ℤ × ℤ →₀ ℤ) {n : ℕ}
    (a : Fin n → ℕ) (γ : Fin n → Fin X.numTriangles → EquivariantField) :
    φ (X.descendantInvariant g β a γ) =
      X.fixedIntegral (φ ∘ ![equivariantParameter 0, equivariantParameter 1, 0]) g β a
        fun j => φ ∘ γ j :=
  (X.existsUnique_map_eq_fixedIntegral _ g β a γ).choose_spec.1 φ

variable {X} in
/-- **An invariant is the function of the parameters** that has the integrals over the locus of the
fixed maps as its values. -/
theorem descendantInvariant_eq_iff {g : ℕ} {β : ℤ × ℤ →₀ ℤ} {n : ℕ} {a : Fin n → ℕ}
    {γ : Fin n → Fin X.numTriangles → EquivariantField} {x : EquivariantField} :
    X.descendantInvariant g β a γ = x ↔ ∀ φ : EquivariantField →+* ℂ, φ x =
      X.fixedIntegral (φ ∘ ![equivariantParameter 0, equivariantParameter 1, 0]) g β a
        fun j => φ ∘ γ j := by
  refine ⟨?_, (X.existsUnique_map_eq_fixedIntegral _ g β a γ).unique
    (X.existsUnique_map_eq_fixedIntegral _ g β a γ).choose_spec.1⟩
  rintro rfl φ
  exact X.map_descendantInvariant φ g β a γ

/-- **The invariants as sums over graphs.** -/
theorem descendantInvariant_eq (g : ℕ) (β : ℤ × ℤ →₀ ℤ) {n : ℕ} (a : Fin n → ℕ)
    (γ : Fin n → Fin X.numTriangles → EquivariantField) : X.descendantInvariant g β a γ =
      if β = 0 then X.constantMapTerm g a γ
      else ∑ᶠ Γ : {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β},
        Γ.1.markedTerm a γ := by
  refine descendantInvariant_eq_iff.2 fun φ => ?_
  have hw : X.torusWeight (φ ∘ ![equivariantParameter 0, equivariantParameter 1, 0]) =
      fun σ i => φ (X.tangentWeight σ i) :=
    funext₂ fun σ i => (X.map_tangentWeight φ σ i).symm
  rw [fixedIntegral, hw]
  split_ifs
  · rw [constantMapTerm, map_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [map_mul, map_prod, FixedLocus.map_markedVertexContribution, FixedLocus.integral_constant,
      Fin.univ_val_map]
    exact congrArg (fun z : Fin 0 → ℂ => _ * markedVertexContribution g _ z _)
      (Subsingleton.elim _ _)
  · refine (φ.toAddMonoidHom.map_finsum_of_injective φ.injective _).trans
      (finsum_congr fun Γ => (map_sum φ _ _).trans (sum_congr rfl fun p _ => ?_))
    rw [map_mul, map_prod, ← Γ.1.map_term]
    rfl

/-- For a class other than zero the invariant is the sum of the terms of the graphs. -/
theorem gwInvariant_of_ne_zero (g : ℕ) {β : ℤ × ℤ →₀ ℤ} (hβ : β ≠ 0) :
    X.gwInvariant g β =
      ∑ᶠ Γ : {Γ : X.LocalizationGraph // Γ.totalGenus = g ∧ Γ.curveClass = β}, Γ.1.term := by
  rw [gwInvariant, descendantInvariant_eq, if_neg hβ]
  refine finsum_congr fun Γ => ?_
  simp [LocalizationGraph.markedTerm]

/-- In class zero the invariant is the sum over the fixed points of the vertex contributions. -/
theorem gwInvariant_class_zero (g : ℕ) :
    X.gwInvariant g 0 =
      ∑ σ, vertexContribution g (X.tangentWeight σ) (fun j : Fin 0 => j.elim0) := by
  simp [gwInvariant, descendantInvariant_eq, constantMapTerm, markedVertexContribution_zero]

end ToricTriangulation

end GromovWitten
