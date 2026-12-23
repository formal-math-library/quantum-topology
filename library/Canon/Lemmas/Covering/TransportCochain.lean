/-
The singular cochain of a path transport and a group 3-cocycle.
-/
import Canon.Lemmas.Covering.Transport
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.Simplex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# The singular cochain of a path transport and a group `3`-cocycle

A path transport `τ` on a space `X` with values in a group `G` (for instance the transport of
a principal bundle relative to a choice of a point in every fibre) assigns to every singular
simplex of `X` the transports along its edges.  Together with a function `ω` of three group
elements with values in a commutative group `A` it gives the singular `3`-cochain
`s ↦ ω (τ e₀₁, τ e₁₂, τ e₂₃)` with coefficients in `A`, the pull-back of `ω` along the map from
the singular simplices of `X` to the nerve of `G` that `τ` defines.

## Main definitions

* `SingularSimplex.vertexPath s i j`: the path traced by the singular simplex `s` along the
  straight edge from its vertex `i` to its vertex `j`.
* `PathTransport.edgeValue τ s i j`: the transport along that path.
* `PathTransport.cochain₃ τ ω`: the singular `3`-cochain above.
* `PathTransport.gauge τ h`: the gauge transform `γ ↦ (h x)⁻¹ * τ γ * h y` of a transport.
* `PathTransport.prism₃ τ ω h`: the `2`-cochain of the prism between `τ` and `τ.gauge h`.
* `PathTransport.comap`, `PathTransport.map`: pull-back along a continuous map, image under a
  group homomorphism.

## Main results

* `PathTransport.edgeValue_mul`, `PathTransport.edgeValue_δ`: the edge values multiply along
  triangles and are compatible with faces.
* `PathTransport.cochain₃_mem_singularCocycles`: for a group `3`-cocycle `ω` the cochain is a
  singular cocycle.
* `PathTransport.cochain₃_gauge`: a gauge transformation changes it by the coboundary of the
  prism cochain.
* `PathTransport.singularCoboundary_cochain₂`: the cochain of a group coboundary is a singular
  coboundary.
* `IsQuotientCoveringMap.pathTransport_eq_gauge`: another choice of points in the fibres of a
  quotient covering map changes its path transport by a gauge transformation.
* `IsQuotientCoveringMap.pathTransport_toFun_smul_of_continuous`: the transport relative to a
  continuous section moved by a function `k` to the group is `k x * (k y)⁻¹`.
* `IsQuotientCoveringMap.pathTransport_comp_eq`: an equivariant map over the base preserves
  path transports.
-/

open CategoryTheory Simplicial Opposite

universe u v w

namespace SingularSimplex

/-- The straight path in the standard `n`-simplex from the vertex `i` to the vertex `j`. -/
noncomputable def stdVertexPath {n : ℕ} (i j : Fin (n + 1)) :
    Path (stdSimplex.vertex (S := ℝ) i) (stdSimplex.vertex (S := ℝ) j) where
  toFun t := stdSimplex.map ![i, j] (stdSimplexHomeomorphUnitInterval.symm t)
  continuous_toFun :=
    (stdSimplex.continuous_map _).comp stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := by
    rw [← stdSimplexHomeomorphUnitInterval_zero, Homeomorph.symm_apply_apply]
    exact stdSimplex.map_vertex ![i, j] 0
  target' := by
    rw [← stdSimplexHomeomorphUnitInterval_one, Homeomorph.symm_apply_apply]
    exact stdSimplex.map_vertex ![i, j] 1

/-- A map of standard simplices induced by a map of vertices carries straight paths between
vertices to straight paths between vertices. -/
theorem map_stdVertexPath {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (i j : Fin (m + 1))
    (t : unitInterval) :
    stdSimplex.map f (stdVertexPath i j t) = stdVertexPath (f i) (f j) t := by
  change stdSimplex.map f (stdSimplex.map ![i, j] _) = stdSimplex.map ![f i, f j] _
  rw [stdSimplex.map_comp_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

/-- In the standard simplex, the straight path from the vertex `i` to the vertex `j` followed
by the straight path from `j` to `k` is homotopic to the straight path from `i` to `k`: the
simplex is convex. -/
theorem stdVertexPath_trans_homotopic {n : ℕ} (i j k : Fin (n + 1)) :
    ((stdVertexPath i j).trans (stdVertexPath j k)).Homotopic (stdVertexPath i k) := by
  have : ContractibleSpace (stdSimplex ℝ (Fin (n + 1))) :=
    Convex.contractibleSpace (convex_stdSimplex ℝ (Fin (n + 1)))
      ⟨_, single_mem_stdSimplex ℝ 0⟩
  exact SimplyConnectedSpace.paths_homotopic _ _

variable {X : Type u} [TopologicalSpace X]

/-- The map underlying the `k`-th face of a singular simplex. -/
theorem toMap_δ {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (k : Fin (n + 2))
    (z : stdSimplex ℝ (Fin (n + 1))) :
    toMap ((TopCat.toSSet.obj (TopCat.of X)).δ k s) z = toMap s (stdSimplex.map k.succAbove z) := by
  conv_lhs => rw [← ofMap_toMap s, δ_ofMap, toMap_ofMap]
  rfl

/-- The vertices of the `k`-th face of a singular simplex. -/
theorem toMap_δ_vertex {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌)
    (k : Fin (n + 2)) (i : Fin (n + 1)) :
    toMap ((TopCat.toSSet.obj (TopCat.of X)).δ k s) (stdSimplex.vertex i) =
      toMap s (stdSimplex.vertex (k.succAbove i)) := by
  rw [toMap_δ, stdSimplex.map_vertex]

/-- The path traced in `X` by a singular simplex along the straight edge of the standard simplex
from the vertex `i` to the vertex `j`. -/
noncomputable def vertexPath {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (i j : Fin (n + 1)) :
    Path (toMap s (stdSimplex.vertex i)) (toMap s (stdSimplex.vertex j)) :=
  (stdVertexPath i j).map (toMap s).continuous

/-- The edge paths of a face of a singular simplex are edge paths of the simplex. -/
theorem vertexPath_δ {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (k : Fin (n + 2))
    (i j : Fin (n + 1)) :
    vertexPath ((TopCat.toSSet.obj (TopCat.of X)).δ k s) i j =
      (vertexPath s (k.succAbove i) (k.succAbove j)).cast (toMap_δ_vertex s k i)
        (toMap_δ_vertex s k j) := by
  ext t
  change toMap ((TopCat.toSSet.obj (TopCat.of X)).δ k s) (stdVertexPath i j t) =
    toMap s (stdVertexPath (k.succAbove i) (k.succAbove j) t)
  rw [toMap_δ, map_stdVertexPath]

/-- The map underlying the image of a singular simplex under a continuous map. -/
theorem toMap_map {Y : Type u} [TopologicalSpace Y] (f : C(Y, X)) {n : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) (z : stdSimplex ℝ (Fin (n + 1))) :
    toMap ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) s) z = f (toMap s z) :=
  rfl

end SingularSimplex

namespace PathTransport

open SingularSimplex AlgebraicTopology

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G] (τ : PathTransport X G)

/-- Two path transports with the same values on all paths are equal. -/
theorem ext' {τ τ' : PathTransport X G}
    (h : ∀ {x y : X} (γ : Path x y), τ.toFun γ = τ'.toFun γ) : τ = τ' := by
  obtain ⟨f, _, _⟩ := τ
  obtain ⟨f', _, _⟩ := τ'
  have hf : @f = @f' := by
    funext x y γ
    exact h γ
  subst hf
  rfl

/-- The transport along the edge of a singular simplex from its vertex `i` to its vertex `j`. -/
noncomputable def edgeValue {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (i j : Fin (n + 1)) : G :=
  τ.toFun (vertexPath s i j)

/-- The transports along the edges of a singular simplex multiply along its triangles. -/
theorem edgeValue_mul {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i j k : Fin (n + 1)) :
    τ.edgeValue s i j * τ.edgeValue s j k = τ.edgeValue s i k := by
  rw [edgeValue, edgeValue, ← τ.map_trans]
  refine τ.map_homotopic ?_
  rw [vertexPath, vertexPath, ← Path.map_trans]
  exact (stdVertexPath_trans_homotopic i j k).map (toMap s)

/-- The transport along the degenerate edge at a vertex is trivial. -/
@[simp]
theorem edgeValue_self {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i : Fin (n + 1)) :
    τ.edgeValue s i i = 1 :=
  mul_eq_left.mp (τ.edgeValue_mul s i i i)

/-- The edges of a face of a singular simplex are edges of the simplex. -/
theorem edgeValue_δ {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n + 1⦌) (k : Fin (n + 2))
    (i j : Fin (n + 1)) :
    τ.edgeValue ((TopCat.toSSet.obj (TopCat.of X)).δ k s) i j =
      τ.edgeValue s (k.succAbove i) (k.succAbove j) := by
  rw [edgeValue, vertexPath_δ, map_cast, edgeValue]

section Algebra

variable {H : Type*} [Group H] {A : Type w} [CommGroup A]

/-- The `2`-cochain value of the prism between a triangle with edge labels `a`, `b` and its
gauge transform by the vertex labels `h₀`, `h₁`, `h₂`, for a function `ω` of three group
elements with values in a commutative group, written additively. -/
def prismTerm (ω : H → H → H → A) (a b h₀ h₁ h₂ : H) : Additive A :=
  Additive.ofMul (ω h₀ (h₀⁻¹ * a * h₁) (h₁⁻¹ * b * h₂)) -
    Additive.ofMul (ω a h₁ (h₁⁻¹ * b * h₂)) + Additive.ofMul (ω a b h₂)

/-- The additive form of the `3`-cocycle identity. -/
theorem ofMul_cocycle {ω : H → H → H → A}
    (hω : ∀ g₁ g₂ g₃ g₄ : H,
      ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    (g₁ g₂ g₃ g₄ : H) :
    Additive.ofMul (ω g₂ g₃ g₄) - Additive.ofMul (ω (g₁ * g₂) g₃ g₄) +
      Additive.ofMul (ω g₁ (g₂ * g₃) g₄) - Additive.ofMul (ω g₁ g₂ (g₃ * g₄)) +
        Additive.ofMul (ω g₁ g₂ g₃) = 0 := by
  have h := congrArg Additive.ofMul (hω g₁ g₂ g₃ g₄)
  simp only [ofMul_mul] at h
  have key : Additive.ofMul (ω g₂ g₃ g₄) - Additive.ofMul (ω (g₁ * g₂) g₃ g₄) +
      Additive.ofMul (ω g₁ (g₂ * g₃) g₄) - Additive.ofMul (ω g₁ g₂ (g₃ * g₄)) +
        Additive.ofMul (ω g₁ g₂ g₃) =
      (Additive.ofMul (ω g₁ g₂ g₃) + Additive.ofMul (ω g₁ (g₂ * g₃) g₄) +
        Additive.ofMul (ω g₂ g₃ g₄)) -
      (Additive.ofMul (ω (g₁ * g₂) g₃ g₄) + Additive.ofMul (ω g₁ g₂ (g₃ * g₄))) := by abel
  rw [key, ← h, sub_self]

/-- The prism identity for a `3`-cocycle `ω`: the value of `ω` on the gauge transform of a
tetrahedron with edge labels `a`, `b`, `c` by the vertex labels `h₀`, `h₁`, `h₂`, `h₃` differs
from its value on the tetrahedron by the alternating sum of the prism terms of the four
faces. -/
theorem prism_identity {ω : H → H → H → A}
    (hω : ∀ g₁ g₂ g₃ g₄ : H,
      ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    (a b c h₀ h₁ h₂ h₃ : H) :
    Additive.ofMul (ω (h₀⁻¹ * a * h₁) (h₁⁻¹ * b * h₂) (h₂⁻¹ * c * h₃)) =
      Additive.ofMul (ω a b c) +
        (prismTerm ω b c h₁ h₂ h₃ - prismTerm ω (a * b) c h₀ h₂ h₃ +
          prismTerm ω a (b * c) h₀ h₁ h₃ - prismTerm ω a b h₀ h₁ h₂) := by
  have T0 := ofMul_cocycle hω h₀ (h₀⁻¹ * a * h₁) (h₁⁻¹ * b * h₂) (h₂⁻¹ * c * h₃)
  have T1 := ofMul_cocycle hω a h₁ (h₁⁻¹ * b * h₂) (h₂⁻¹ * c * h₃)
  have T2 := ofMul_cocycle hω a b h₂ (h₂⁻¹ * c * h₃)
  have T3 := ofMul_cocycle hω a b c h₃
  have e1 : h₀ * (h₀⁻¹ * a * h₁) = a * h₁ := by group
  have e2 : h₀⁻¹ * a * h₁ * (h₁⁻¹ * b * h₂) = h₀⁻¹ * (a * b) * h₂ := by group
  have e3 : h₁⁻¹ * b * h₂ * (h₂⁻¹ * c * h₃) = h₁⁻¹ * (b * c) * h₃ := by group
  have e4 : h₁ * (h₁⁻¹ * b * h₂) = b * h₂ := by group
  have e5 : h₂ * (h₂⁻¹ * c * h₃) = c * h₃ := by group
  rw [e1, e2, e3] at T0
  rw [e4, e3] at T1
  rw [e5] at T2
  unfold prismTerm
  linear_combination (norm := abel) T0 - T1 + T2 - T3

end Algebra

section Cochain

variable {A : Type w}

/-- The singular `3`-cochain of a path transport `τ` and a function `ω` of three group elements
with values in a commutative group `A`, written additively: its value on a singular `3`-simplex
is `ω` of the transports along the edges `01`, `12` and `23` of the simplex. -/
noncomputable def cochain₃ (ω : G → G → G → A) : singularCochain X (Additive A) 3 :=
  fun s => Additive.ofMul (ω (τ.edgeValue s 0 1) (τ.edgeValue s 1 2) (τ.edgeValue s 2 3))

/-- The value of the cochain of a path transport on a singular `3`-simplex. -/
theorem cochain₃_apply (ω : G → G → G → A) (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋3⦌) :
    τ.cochain₃ ω s =
      Additive.ofMul (ω (τ.edgeValue s 0 1) (τ.edgeValue s 1 2) (τ.edgeValue s 2 3)) :=
  rfl

variable [CommGroup A]

/-- The cochain of a path transport and a group `3`-cocycle is a singular cocycle. -/
theorem cochain₃_mem_singularCocycles {ω : G → G → G → A}
    (hω : ∀ g₁ g₂ g₃ g₄ : G,
      ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄) :
    τ.cochain₃ ω ∈ singularCocyclesB ℤ X (Additive A) 3 := by
  rw [mem_singularCocycles_iff]
  funext s
  rw [singularCoboundary_apply_eq_sum]
  simp only [cochain₃_apply, edgeValue_δ]
  refine (Fin.sum_univ_five _).trans ?_
  have h01 : ((0 : Fin 5).succAbove (0 : Fin 4)) = 1 := rfl
  have h02 : ((0 : Fin 5).succAbove (1 : Fin 4)) = 2 := rfl
  have h03 : ((0 : Fin 5).succAbove (2 : Fin 4)) = 3 := rfl
  have h04 : ((0 : Fin 5).succAbove (3 : Fin 4)) = 4 := rfl
  have h11 : ((1 : Fin 5).succAbove (0 : Fin 4)) = 0 := rfl
  have h12 : ((1 : Fin 5).succAbove (1 : Fin 4)) = 2 := rfl
  have h13 : ((1 : Fin 5).succAbove (2 : Fin 4)) = 3 := rfl
  have h14 : ((1 : Fin 5).succAbove (3 : Fin 4)) = 4 := rfl
  have h21 : ((2 : Fin 5).succAbove (0 : Fin 4)) = 0 := rfl
  have h22 : ((2 : Fin 5).succAbove (1 : Fin 4)) = 1 := rfl
  have h23 : ((2 : Fin 5).succAbove (2 : Fin 4)) = 3 := rfl
  have h24 : ((2 : Fin 5).succAbove (3 : Fin 4)) = 4 := rfl
  have h31 : ((3 : Fin 5).succAbove (0 : Fin 4)) = 0 := rfl
  have h32 : ((3 : Fin 5).succAbove (1 : Fin 4)) = 1 := rfl
  have h33 : ((3 : Fin 5).succAbove (2 : Fin 4)) = 2 := rfl
  have h34 : ((3 : Fin 5).succAbove (3 : Fin 4)) = 4 := rfl
  have h41 : ((4 : Fin 5).succAbove (0 : Fin 4)) = 0 := rfl
  have h42 : ((4 : Fin 5).succAbove (1 : Fin 4)) = 1 := rfl
  have h43 : ((4 : Fin 5).succAbove (2 : Fin 4)) = 2 := rfl
  have h44 : ((4 : Fin 5).succAbove (3 : Fin 4)) = 3 := rfl
  rw [h01, h02, h03, h04, h11, h12, h13, h14, h21, h22, h23, h24, h31, h32, h33, h34, h41, h42,
    h43, h44]
  rw [← τ.edgeValue_mul s 0 1 2, ← τ.edgeValue_mul s 1 2 3, ← τ.edgeValue_mul s 2 3 4]
  have key := ofMul_cocycle hω (τ.edgeValue s 0 1) (τ.edgeValue s 1 2) (τ.edgeValue s 2 3)
    (τ.edgeValue s 3 4)
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul, Pi.zero_apply]
  have e2 : ((2 : Fin 5) : ℕ) = 2 := rfl
  have e3 : ((3 : Fin 5) : ℕ) = 3 := rfl
  have e4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  have p2 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have p3 : (-1 : ℤ) ^ 3 = -1 := by norm_num
  have p4 : (-1 : ℤ) ^ 4 = 1 := by norm_num
  rw [e2, e3, e4, p2, p3, p4, one_smul, one_smul, neg_smul, one_smul, ← key]
  abel

/-- The singular `2`-cochain of a path transport `τ` and a function `ψ` of two group elements:
its value on a singular `2`-simplex is `ψ` of the transports along the edges `01` and `12`. -/
noncomputable def cochain₂ (ψ : G → G → A) : singularCochain X (Additive A) 2 :=
  fun s => Additive.ofMul (ψ (τ.edgeValue s 0 1) (τ.edgeValue s 1 2))

/-- The coboundary of the `2`-cochain of a path transport and a function `ψ` of two group
elements is the `3`-cochain of the transport and the group coboundary of `ψ`. -/
theorem singularCoboundary_cochain₂ (ψ : G → G → A) :
    singularCoboundary ℤ X (Additive A) 2 (τ.cochain₂ ψ) =
      τ.cochain₃ fun a b c => ψ b c * (ψ (a * b) c)⁻¹ * ψ a (b * c) * (ψ a b)⁻¹ := by
  funext s
  rw [singularCoboundary_apply_eq_sum]
  refine (Fin.sum_univ_four _).trans ?_
  simp only [cochain₂, cochain₃_apply, edgeValue_δ]
  have h00 : ((0 : Fin 4).succAbove (0 : Fin 3)) = 1 := rfl
  have h01 : ((0 : Fin 4).succAbove (1 : Fin 3)) = 2 := rfl
  have h02 : ((0 : Fin 4).succAbove (2 : Fin 3)) = 3 := rfl
  have h10 : ((1 : Fin 4).succAbove (0 : Fin 3)) = 0 := rfl
  have h11 : ((1 : Fin 4).succAbove (1 : Fin 3)) = 2 := rfl
  have h12 : ((1 : Fin 4).succAbove (2 : Fin 3)) = 3 := rfl
  have h20 : ((2 : Fin 4).succAbove (0 : Fin 3)) = 0 := rfl
  have h21 : ((2 : Fin 4).succAbove (1 : Fin 3)) = 1 := rfl
  have h22 : ((2 : Fin 4).succAbove (2 : Fin 3)) = 3 := rfl
  have h30 : ((3 : Fin 4).succAbove (0 : Fin 3)) = 0 := rfl
  have h31 : ((3 : Fin 4).succAbove (1 : Fin 3)) = 1 := rfl
  have h32 : ((3 : Fin 4).succAbove (2 : Fin 3)) = 2 := rfl
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  rw [← τ.edgeValue_mul s 0 1 2, ← τ.edgeValue_mul s 1 2 3]
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have p2 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have p3 : (-1 : ℤ) ^ 3 = -1 := by norm_num
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  rw [e2, e3, p2, p3, one_smul, neg_smul, one_smul]
  simp only [ofMul_mul, ofMul_inv]

/-- The gauge transform of a path transport by a function `h` from the space to the group: the
transport of a path `γ` from `x` to `y` becomes `(h x)⁻¹ * τ γ * h y`. -/
def gauge (h : X → G) : PathTransport X G where
  toFun {x y} γ := (h x)⁻¹ * τ.toFun γ * h y
  map_trans {x y z} γ γ' := by
    rw [τ.map_trans]
    group
  map_homotopic {x y γ γ'} hγ := by rw [τ.map_homotopic hγ]

/-- The gauge transform of a path transport, on a path. -/
theorem gauge_toFun (h : X → G) {x y : X} (γ : Path x y) :
    (τ.gauge h).toFun γ = (h x)⁻¹ * τ.toFun γ * h y :=
  rfl

/-- The gauge transform of a path transport, on an edge of a singular simplex. -/
theorem edgeValue_gauge (h : X → G) {n : ℕ} (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    (i j : Fin (n + 1)) :
    (τ.gauge h).edgeValue s i j =
      (h (toMap s (stdSimplex.vertex i)))⁻¹ * τ.edgeValue s i j *
        h (toMap s (stdSimplex.vertex j)) :=
  rfl

/-- The singular `2`-cochain of the prism between a path transport and its gauge transform by
`h`: on a singular `2`-simplex with edge transports `a`, `b` and values `h₀`, `h₁`, `h₂` of `h`
at the vertices it is `ω (h₀, h₀⁻¹ a h₁, h₁⁻¹ b h₂) - ω (a, h₁, h₁⁻¹ b h₂) + ω (a, b, h₂)`. -/
noncomputable def prism₃ (ω : G → G → G → A) (h : X → G) : singularCochain X (Additive A) 2 :=
  fun s => prismTerm ω (τ.edgeValue s 0 1) (τ.edgeValue s 1 2)
    (h (toMap s (stdSimplex.vertex 0))) (h (toMap s (stdSimplex.vertex 1)))
    (h (toMap s (stdSimplex.vertex 2)))

/-- A gauge transformation changes the cochain of a path transport and a group `3`-cocycle by
the coboundary of the prism cochain. -/
theorem cochain₃_gauge {ω : G → G → G → A}
    (hω : ∀ g₁ g₂ g₃ g₄ : G,
      ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    (h : X → G) :
    (τ.gauge h).cochain₃ ω =
      τ.cochain₃ ω + singularCoboundary ℤ X (Additive A) 2 (τ.prism₃ ω h) := by
  funext s
  rw [Pi.add_apply, singularCoboundary_apply_eq_sum]
  refine Eq.trans ?_ (congrArg _ (Fin.sum_univ_four _).symm)
  simp only [cochain₃_apply, edgeValue_gauge, prism₃, edgeValue_δ, toMap_δ_vertex]
  have h00 : ((0 : Fin 4).succAbove (0 : Fin 3)) = 1 := rfl
  have h01 : ((0 : Fin 4).succAbove (1 : Fin 3)) = 2 := rfl
  have h02 : ((0 : Fin 4).succAbove (2 : Fin 3)) = 3 := rfl
  have h10 : ((1 : Fin 4).succAbove (0 : Fin 3)) = 0 := rfl
  have h11 : ((1 : Fin 4).succAbove (1 : Fin 3)) = 2 := rfl
  have h12 : ((1 : Fin 4).succAbove (2 : Fin 3)) = 3 := rfl
  have h20 : ((2 : Fin 4).succAbove (0 : Fin 3)) = 0 := rfl
  have h21 : ((2 : Fin 4).succAbove (1 : Fin 3)) = 1 := rfl
  have h22 : ((2 : Fin 4).succAbove (2 : Fin 3)) = 3 := rfl
  have h30 : ((3 : Fin 4).succAbove (0 : Fin 3)) = 0 := rfl
  have h31 : ((3 : Fin 4).succAbove (1 : Fin 3)) = 1 := rfl
  have h32 : ((3 : Fin 4).succAbove (2 : Fin 3)) = 2 := rfl
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
  rw [← τ.edgeValue_mul s 0 1 2, ← τ.edgeValue_mul s 1 2 3, prism_identity hω]
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  have p2 : (-1 : ℤ) ^ 2 = 1 := by norm_num
  have p3 : (-1 : ℤ) ^ 3 = -1 := by norm_num
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_smul]
  rw [e2, e3, p2, p3, one_smul, neg_smul, one_smul]
  abel

/-- The cochains of a path transport and of its gauge transform, for a group `3`-cocycle,
differ by a singular coboundary. -/
theorem cochain₃_gauge_sub_mem_singularCoboundaries {ω : G → G → G → A}
    (hω : ∀ g₁ g₂ g₃ g₄ : G,
      ω (g₁ * g₂) g₃ g₄ * ω g₁ g₂ (g₃ * g₄) = ω g₁ g₂ g₃ * ω g₁ (g₂ * g₃) g₄ * ω g₂ g₃ g₄)
    (h : X → G) :
    (τ.gauge h).cochain₃ ω - τ.cochain₃ ω ∈ singularCoboundariesB ℤ X (Additive A) 3 := by
  rw [τ.cochain₃_gauge hω h, add_sub_cancel_left]
  exact mem_singularCoboundaries_succ_iff.2 ⟨_, rfl⟩

end Cochain

section Functoriality

variable {A : Type w}

/-- The pull-back of a path transport along a continuous map `f`: the transport of a path is
the transport of its image under `f`. -/
def comap {Y : Type u} [TopologicalSpace Y] (f : C(Y, X)) : PathTransport Y G where
  toFun γ := τ.toFun (γ.map f.continuous)
  map_trans γ γ' := by rw [Path.map_trans, τ.map_trans]
  map_homotopic hγ := τ.map_homotopic (hγ.map f)

/-- The image of a path transport under a group homomorphism. -/
def map {H : Type*} [Group H] (φ : G →* H) : PathTransport X H where
  toFun γ := φ (τ.toFun γ)
  map_trans γ γ' := by rw [τ.map_trans, map_mul]
  map_homotopic hγ := by rw [τ.map_homotopic hγ]

/-- Gauge transformations commute with group homomorphisms. -/
theorem gauge_map {H : Type*} [Group H] (φ : G →* H) (h : X → G) :
    (τ.gauge h).map φ = (τ.map φ).gauge fun x => φ (h x) :=
  ext' fun γ => by
    change φ ((h _)⁻¹ * τ.toFun γ * h _) = (φ (h _))⁻¹ * φ (τ.toFun γ) * φ (h _)
    rw [map_mul, map_mul, map_inv]

/-- The edge values of the image of a path transport under a group homomorphism. -/
theorem edgeValue_map {H : Type*} [Group H] (φ : G →* H) {n : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (i j : Fin (n + 1)) :
    (τ.map φ).edgeValue s i j = φ (τ.edgeValue s i j) :=
  rfl

/-- The cochain of the image of a path transport under a group homomorphism `φ` is the cochain
of the transport for the pull-back of the function along `φ`. -/
theorem cochain₃_map {H : Type*} [Group H] (φ : G →* H) (ω : H → H → H → A) :
    (τ.map φ).cochain₃ ω = τ.cochain₃ fun a b c => ω (φ a) (φ b) (φ c) :=
  rfl

/-- The edge values of the pull-back of a path transport along a continuous map `f` are the
edge values of the transport on the image simplices. -/
theorem edgeValue_comap {Y : Type u} [TopologicalSpace Y] (f : C(Y, X)) {n : ℕ}
    (s : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌) (i j : Fin (n + 1)) :
    (τ.comap f).edgeValue s i j =
      τ.edgeValue ((TopCat.toSSet.map (TopCat.ofHom f)).app (op ⦋n⦌) s) i j :=
  rfl

/-- The cochain of the pull-back of a path transport along a continuous map `f` is the
pull-back of the cochain of the transport. -/
theorem cochain₃_comap {Y : Type u} [TopologicalSpace Y] [CommGroup A] (f : C(Y, X))
    (ω : G → G → G → A) :
    (τ.comap f).cochain₃ ω = singularCochainMap ℤ (Additive A) 3 f (τ.cochain₃ ω) :=
  rfl

end Functoriality

end PathTransport

namespace IsQuotientCoveringMap

variable {E E' X : Type*} [TopologicalSpace E] [TopologicalSpace E'] [TopologicalSpace X]
  {p : E → X} {p' : E' → X} {G : Type*} [Group G] [MulAction G E] [MulAction G E']

/-- Changing the chosen points in the fibres of a quotient covering map changes its path
transport by a gauge transformation: if the new point over `x` is `k x • S x`, the new transport
is the gauge transform of the old one by `x ↦ (k x)⁻¹`. -/
theorem pathTransport_eq_gauge (hp : IsQuotientCoveringMap p G) (S S' : ∀ x, p ⁻¹' {x}) :
    hp.pathTransport S' =
      (hp.pathTransport S).gauge fun x => (hp.fiberEquivGroup (S x) (S' x))⁻¹ := by
  obtain ⟨k, hk⟩ : ∃ k : X → G, ∀ x, (S' x : E) = k x • (S x : E) :=
    ⟨fun x => hp.fiberEquivGroup (S x) (S' x), fun x =>
      (hp.fiberEquivGroup_smul_self (S x)).symm⟩
  have hk' : ∀ x, hp.fiberEquivGroup (S x) (S' x) = k x := fun x =>
    (hp.fiberEquivGroup_eq_iff _ _ _).2 (hk x)
  simp only [hk']
  refine PathTransport.ext' fun {x y} γ => ?_
  rw [PathTransport.gauge_toFun, inv_inv]
  change hp.fiberEquivGroup (S' y) _ = _
  rw [hp.fiberEquivGroup_eq_iff]
  have hmem : k x • (S x : E) ∈ p ⁻¹' {x} := (hp.map_smul _).trans (S x).2
  have e1 : S' x = ⟨k x • (S x : E), hmem⟩ := Subtype.ext (hk x)
  rw [e1, monodromy_smul_eq_pathTransport hp S γ _ hmem, hk y, ← mul_smul]
  congr 1
  group

/-- A continuous map over the base between the total spaces of two quotient covering maps that
commutes with the group carries a choice of points in the fibres to a choice of points with the
same path transport. -/
theorem pathTransport_comp_eq (hp : IsQuotientCoveringMap p G) (hp' : IsQuotientCoveringMap p' G)
    {φ : E → E'} (hφ : Continuous φ) (hφp : ∀ a, p' (φ a) = p a)
    (hφG : ∀ (g : G) (a : E), φ (g • a) = g • φ a) (S : ∀ x, p ⁻¹' {x}) :
    hp'.pathTransport (fun x => ⟨φ (S x), (hφp _).trans (S x).2⟩) = hp.pathTransport S := by
  refine PathTransport.ext' fun {x y} γ => ?_
  change hp'.fiberEquivGroup _ _ = _
  rw [hp'.fiberEquivGroup_eq_iff]
  change (hp'.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk γ) ⟨φ (S x), _⟩ : E') =
    (hp.pathTransport S).toFun γ • φ (S y)
  rw [← hp.isCoveringMap.map_monodromy hp'.isCoveringMap hφ hφp, ← hφG, pathTransport_smul]

/-- The path transport of a quotient covering map relative to the points of a continuous section
is trivial. -/
theorem pathTransport_toFun_eq_one_of_continuous (hp : IsQuotientCoveringMap p G)
    (S : ∀ x, p ⁻¹' {x}) (hS : Continuous fun x => (S x : E)) {x y : X} (γ : Path x y) :
    (hp.pathTransport S).toFun γ = 1 := by
  change hp.fiberEquivGroup (S y) _ = 1
  rw [hp.fiberEquivGroup_eq_iff, one_smul]
  rw [hp.isCoveringMap.monodromy_mk_eq_of_lift γ (S x) (Γ := fun t => (S (γ t) : E))
    (hS.comp γ.continuous) (fun t => (S (γ t)).2)
    (congrArg (fun z => (S z : E)) γ.source)]
  exact congrArg (fun z => (S z : E)) γ.target

/-- The path transport of a quotient covering map relative to the points of a continuous section
moved by a function `k` to the group: along a path from `x` to `y` it is `k x * (k y)⁻¹`. -/
theorem pathTransport_toFun_smul_of_continuous (hp : IsQuotientCoveringMap p G)
    (S : ∀ x, p ⁻¹' {x}) (hS : Continuous fun x => (S x : E)) (k : X → G) {x y : X}
    (γ : Path x y) :
    (hp.pathTransport fun x => ⟨k x • (S x : E), (hp.map_smul _).trans (S x).2⟩).toFun γ =
      k x * (k y)⁻¹ := by
  rw [hp.pathTransport_eq_gauge S, PathTransport.gauge_toFun,
    hp.pathTransport_toFun_eq_one_of_continuous S hS γ, mul_one, inv_inv]
  have h : ∀ z, hp.fiberEquivGroup (S z)
      ⟨k z • (S z : E), (hp.map_smul _).trans (S z).2⟩ = k z := fun z =>
    (hp.fiberEquivGroup_eq_iff _ _ _).2 rfl
  rw [h, h]

end IsQuotientCoveringMap
