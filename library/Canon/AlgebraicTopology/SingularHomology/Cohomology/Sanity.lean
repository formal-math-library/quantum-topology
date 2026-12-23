/-
Tests for singular cochains: the cup product, the coboundary operator, the cochain complex, and
the cochains, cocycles, coboundaries and cohomology relative to a family of subsets.
-/
import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.AlgebraicTopology.CochainCup
import Canon.AlgebraicTopology.SingularChain
import Canon.AlgebraicTopology.SingularCohomology
import Canon.AlgebraicTopology.SingularHomology.Cohomology.Relative.Widening.FurtherChecks
import Canon.Lemmas.AlgebraicTopology.CochainCup
import Canon.Lemmas.AlgebraicTopology.Prism
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Models.SingularCupTriad
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue

/-!
# Tests for singular cochains

## The cup product of singular cochains

* Link: `AlgebraicTopology.singularCupProduct` is the cup product `AlgebraicTopology.cochainCup`
  of cochains on the singular simplicial set, for the multiplication of the ring.
* Values: the product of two `1`-cochains on a singular `2`-simplex; products with constant
  cochains; on the affine triangle of the real line with vertices `0`, `1`, `2` the products of
  the end point cochain with the constant cochain `1` are `1` and `2` in the two orders, so the
  product is neither commutative nor graded commutative; the order of the factors in a
  non-commutative ring.
* Properties: associativity; the product of two cocycles is a cocycle.

## The coboundary operator and the cochain complex

* The sign: `δ` is `(-1)^n` times the transpose of the boundary in degree `n`
  (`singularCochainCoboundary_apply`).  On a path from `a` to `b` the coboundary of a function
  `c` on the points is `c(b) - c(a)`; on the segment of the real line from `2` to `5` the
  coordinate function has coboundary `3`; on the triangle with vertices `0`, `1`, `2` the end
  point cochain has coboundary `-1`.
* `δδ = 0`; constants are closed, the coordinate function is not; a function on the points is
  closed exactly when it is constant along paths; `δ` commutes with pull-backs.
* Links: with integer coefficients `δ` is the map `α ↦ (-1)^k α ∘ ∂` on homomorphisms on
  chains, read on simplices (`signed_transpose_single`), and it is
  `(-1)^n` times the coboundary `AlgebraicTopology.singularCoboundary` without sign.
* The complex: its terms are the modules of functions on simplices, its differential is `δ`,
  with the same two computed values, and in degree zero of a path-connected space the
  differential kills exactly the constants.

## Cochains, cocycles, coboundaries and cohomology relative to a family of subsets

* Cochains: one subset `Y` gives the cochains vanishing on the simplices in `Y`; two subsets
  give the intersection `C*(X, A) ∩ C*(X, B)`, which contains `C*(X, A ∪ B)`; the empty subset
  gives all cochains and the whole space none; they form a subcomplex.  On the real line the
  coordinate function is relative to the point `0` and not to the points `0` and `1`.
* Cocycles: in degree zero, the functions vanishing on the subset and constant along paths; none
  but zero for a nonempty subset of a path-connected space; the coordinate function is a
  relative cochain that is not a cocycle.
* Coboundaries: none in degree zero; they are cocycles; the coboundary of the coordinate
  function of the real line is a cocycle relative to the two points `0`, `1`, not a coboundary
  relative to them, and a coboundary relative to the empty subset.
* Cohomology: classes agree exactly when the cocycles differ by a relative coboundary; degree
  zero of a path-connected space is the coefficient module; the groups relative to the whole
  space vanish; the groups of a point vanish in degrees one and two; a class that is not zero in
  degree one; the link with the cohomology of pairs `TopPair.singularCohomology`; for two open
  subsets the inclusion of `C*(X, A ∪ B)` into `C*(X, A) ∩ C*(X, B)` induces a bijection in
  cohomology.
-/

namespace AlgebraicTopology.SingularCupProductSanity

universe u

open CategoryTheory Simplicial Opposite

section Link

/-- The inclusion of the first `p + 1` vertices is the front face. -/
theorem subinterval_zero_eq_frontFace (p q : ℕ) :
    SimplexCategory.subinterval 0 p (by omega : 0 + p ≤ p + q) = frontFace p (p + q) :=
  simplexHom_ext_val _ _ fun i => by
    rw [frontFace_val]
    have := i.isLt
    show i.val + 0 = min i.val (p + q)
    omega

/-- The inclusion of the last `q + 1` vertices is the back face. -/
theorem subinterval_eq_backFace (p q : ℕ) :
    SimplexCategory.subinterval p q (le_refl (p + q)) = backFace q (p + q) :=
  simplexHom_ext_val _ _ fun i => by
    rw [backFace_val]
    have := i.isLt
    show i.val + p = p + q - (q - i.val)
    omega

/-- Link with the cup product `cochainCup` of cochains on a simplicial set: the cup product of
singular cochains with values in a ring is the cup product of cochains on the singular simplicial
set for the multiplication of the ring. -/
theorem singularCupProduct_eq_cochainCup (X : TopCat.{u}) {A : Type u} [Ring A] {p q : ℕ}
    (a : (TopCat.toSSet.obj X) _⦋p⦌ → A) (b : (TopCat.toSSet.obj X) _⦋q⦌ → A) :
    singularCupProduct X a b = cochainCup (LinearMap.mul ℤ A) p q a b := by
  funext σ
  rw [cochainCup_apply, singularCupProduct, subinterval_zero_eq_frontFace, subinterval_eq_backFace]
  rfl

end Link

section Values

variable (X : TopCat.{u}) {A : Type u} [Ring A]

/-- The product of two `1`-cochains on a singular `2`-simplex `σ`: the first on the edge of `σ`
from its first to its second vertex (the face opposite to the last vertex) times the second on
the edge from its second to its third vertex (the face opposite to the first vertex). -/
theorem singularCupProduct_one_one (a b : (TopCat.toSSet.obj X) _⦋1⦌ → A)
    (σ : (TopCat.toSSet.obj X) _⦋1 + 1⦌) :
    singularCupProduct X a b σ =
      a ((TopCat.toSSet.obj X).δ 2 σ) * b ((TopCat.toSSet.obj X).δ 0 σ) := by
  have h1 : SimplexCategory.subinterval 0 1 (by omega : 0 + 1 ≤ 1 + 1) = SimplexCategory.δ 2 :=
    simplexHom_ext_val _ _ fun i => by fin_cases i <;> rfl
  have h2 : SimplexCategory.subinterval 1 1 (le_refl (1 + 1)) = SimplexCategory.δ 0 :=
    simplexHom_ext_val _ _ fun i => by fin_cases i <;> rfl
  rw [singularCupProduct, h1, h2]
  rfl

/-- The product of two constant cochains is constant, with value the product of the two values in
this order. -/
theorem singularCupProduct_const {p q : ℕ} (x y : A) (σ : (TopCat.toSSet.obj X) _⦋p + q⦌) :
    singularCupProduct X (fun _ : (TopCat.toSSet.obj X) _⦋p⦌ => x)
      (fun _ : (TopCat.toSSet.obj X) _⦋q⦌ => y) σ = x * y :=
  rfl

/-- A constant `0`-cochain is a right unit up to its value: the product of a `p`-cochain `a` with
the constant `0`-cochain `y` is `σ ↦ a σ * y`. -/
theorem singularCupProduct_const_right {p : ℕ} (a : (TopCat.toSSet.obj X) _⦋p⦌ → A) (y : A)
    (σ : (TopCat.toSSet.obj X) _⦋p + 0⦌) :
    singularCupProduct X a (fun _ : (TopCat.toSSet.obj X) _⦋0⦌ => y) σ = a σ * y := by
  rw [singularCupProduct_eq_cochainCup, cochainCup_const_right]
  rfl

end Values

section RealLine

/-- The singular `1`-cochain of the real line which sends a singular `1`-simplex to its end
point, the image of the vertex `1`. -/
noncomputable def endPoint : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋1⦌ → ℝ :=
  fun e => SingularSimplex.toMap e (stdSimplex.vertex 1)

/-- The affine singular `2`-simplex of the real line with vertices `0`, `1`, `2`. -/
noncomputable def realTriangle : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋2⦌ :=
  SingularSimplex.tri (ContinuousMap.id ℝ) 0 1 2

/-- The constant singular `1`-cochain of the real line with value `1`. -/
def oneCochain : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋1⦌ → ℝ :=
  fun _ => 1

/-- The end point of an affine segment of the real line. -/
theorem endPoint_seg (P Q : ℝ) :
    endPoint (SingularSimplex.seg (ContinuousMap.id ℝ) P Q) = Q := by
  rw [endPoint, SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  show SingularSimplex.affine ![P, Q] (stdSimplex.vertex 1) = Q
  rw [SingularSimplex.affine_pair]
  simp

/-- A computed value: on the triangle with vertices `0`, `1`, `2` the product of `endPoint` with
the constant cochain `1` is `1`, the end point of the front edge from `0` to `1`. -/
theorem endPoint_cup_one :
    singularCupProduct (TopCat.of ℝ) endPoint oneCochain realTriangle = 1 := by
  rw [singularCupProduct_one_one, realTriangle, SingularSimplex.δ_two_tri, endPoint_seg, oneCochain, mul_one]

/-- A computed value: in the other order the product is `2`, the end point of the back edge from
`1` to `2`. -/
theorem one_cup_endPoint :
    singularCupProduct (TopCat.of ℝ) oneCochain endPoint realTriangle = 2 := by
  rw [singularCupProduct_one_one, realTriangle, SingularSimplex.δ_zero_tri, endPoint_seg, oneCochain, one_mul]

/-- A computed value with both factors non-constant: the end point `1` of the front edge times
the end point `2` of the back edge. -/
theorem endPoint_cup_endPoint :
    singularCupProduct (TopCat.of ℝ) endPoint endPoint realTriangle = 2 := by
  rw [singularCupProduct_one_one, realTriangle, SingularSimplex.δ_two_tri,
    SingularSimplex.δ_zero_tri, endPoint_seg, endPoint_seg, one_mul]

/-- The cup product of cochains is not commutative, even for a commutative ring of
coefficients. -/
theorem not_commutative :
    singularCupProduct (TopCat.of ℝ) endPoint oneCochain ≠
      singularCupProduct (TopCat.of ℝ) oneCochain endPoint := fun h => by
  have h' := congrFun h realTriangle
  rw [endPoint_cup_one, one_cup_endPoint] at h'
  norm_num at h'

/-- The cup product of cochains is not graded commutative either: for these two `1`-cochains
`a ∪ b ≠ -(b ∪ a)`. -/
theorem not_graded_commutative :
    singularCupProduct (TopCat.of ℝ) endPoint oneCochain ≠
      -singularCupProduct (TopCat.of ℝ) oneCochain endPoint := fun h => by
  have h' := congrFun h realTriangle
  rw [Pi.neg_apply, endPoint_cup_one, one_cup_endPoint] at h'
  norm_num at h'

end RealLine

section Order

/-- The order of the two factors in the ring matters: on a vertex of the real line, the product
of the constant `0`-cochains with values the matrix units `E₁₂` and `E₂₁` is `E₁₂ E₂₁ = E₁₁`. -/
theorem const_cup_const_matrix :
    singularCupProduct (TopCat.of ℝ)
      (fun _ : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋0⦌ => (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ))
      (fun _ : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋0⦌ => (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ))
      (SingularSimplex.vertexAt (0 : ℝ)) = !![1, 0; 0, 0] := by
  rw [singularCupProduct_const]
  decide

end Order

section Properties

variable (X : TopCat.{u})

/-- Associativity: `(a ∪ b) ∪ c = a ∪ (b ∪ c)` on every simplex, a `(p + q + r)`-simplex being
read as a `(p + (q + r))`-simplex. -/
theorem singularCupProduct_assoc {A : Type u} [Ring A] {p q r : ℕ}
    (a : (TopCat.toSSet.obj X) _⦋p⦌ → A) (b : (TopCat.toSSet.obj X) _⦋q⦌ → A)
    (c : (TopCat.toSSet.obj X) _⦋r⦌ → A) (σ : (TopCat.toSSet.obj X) _⦋p + q + r⦌) :
    singularCupProduct X (singularCupProduct X a b) c σ =
      singularCupProduct X a (singularCupProduct X b c)
        (cast (congrArg (fun k => (TopCat.toSSet.obj X) _⦋k⦌) (Nat.add_assoc p q r)) σ) := by
  rw [singularCupProduct_eq_cochainCup, singularCupProduct_eq_cochainCup,
    singularCupProduct_eq_cochainCup, singularCupProduct_eq_cochainCup]
  exact cochainCup_assoc _ _ _ _ (fun x y z => mul_assoc x y z) p q r a b c σ

/-- A cochain is a cocycle exactly when its alternating sum over the faces of every simplex
vanishes. -/
theorem mem_singularCocycles_iff {R : Type u} [CommRing R] {n : ℕ}
    (c : (TopCat.toSSet.obj X) _⦋n⦌ → R) :
    c ∈ singularCocycles R R X n ↔
      ∀ σ : (TopCat.toSSet.obj X) _⦋n + 1⦌,
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • c ((TopCat.toSSet.obj X).δ i σ) = 0 := by
  have hu : IsUnit ((-1 : ℤ) ^ n) := (isUnit_neg_one (α := ℤ)).pow _
  rw [singularCocycles, LinearMap.mem_ker, singularCochainCoboundary, LinearMap.smul_apply,
    hu.smul_eq_zero, funext_iff]
  refine forall_congr' fun σ => ?_
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    LinearMap.funLeft_apply, Pi.zero_apply]
  rfl

/-- The cup product of two singular cocycles is a cocycle. -/
theorem singularCupProduct_mem_singularCocycles {R : Type u} [CommRing R] {p q : ℕ}
    {a : (TopCat.toSSet.obj X) _⦋p⦌ → R} {b : (TopCat.toSSet.obj X) _⦋q⦌ → R}
    (ha : a ∈ singularCocycles R R X p) (hb : b ∈ singularCocycles R R X q) :
    singularCupProduct X a b ∈ singularCocycles R R X (p + q) := by
  rw [mem_singularCocycles_iff] at ha hb ⊢
  intro σ
  rw [singularCupProduct_eq_cochainCup, cochainCup_leibniz, funext ha, funext hb]
  simp [cochainCup_apply]

end Properties

end AlgebraicTopology.SingularCupProductSanity

namespace AlgebraicTopology.SingularCochainSanity

universe u

open CategoryTheory Simplicial Opposite

section Coboundary

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (X : TopCat.{u})

/-- The coboundary on a simplex: the value of `δc` on an `(n + 1)`-simplex `σ` is `(-1)^n` times
the alternating sum of the values of `c` on the faces of `σ`, that is `(-1)^n ⟨c, ∂σ⟩`. -/
theorem singularCochainCoboundary_apply (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ → M)
    (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    singularCochainCoboundary R M X n c σ =
      (-1 : ℤ) ^ n • ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • c ((TopCat.toSSet.obj X).δ i σ) := by
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.funLeft_apply, Pi.smul_apply]
  rfl

/-- Degree zero: on a singular `1`-simplex `σ` the coboundary of a `0`-cochain `c` is the value
of `c` at the end point of `σ`, its face opposite the vertex `0`, minus the value at the starting
point. -/
theorem singularCochainCoboundary_zero_apply (c : (TopCat.toSSet.obj X) _⦋0⦌ → M)
    (σ : (TopCat.toSSet.obj X) _⦋0 + 1⦌) :
    singularCochainCoboundary R M X 0 c σ =
      c ((TopCat.toSSet.obj X).δ 0 σ) - c ((TopCat.toSSet.obj X).δ 1 σ) := by
  rw [singularCochainCoboundary_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

/-- Degree one: on a singular `2`-simplex the coboundary of a `1`-cochain is minus the
alternating sum of its values on the three edges, the sign `(-1)^1` of the degree. -/
theorem singularCochainCoboundary_one_apply (c : (TopCat.toSSet.obj X) _⦋1⦌ → M)
    (σ : (TopCat.toSSet.obj X) _⦋1 + 1⦌) :
    singularCochainCoboundary R M X 1 c σ =
      -(c ((TopCat.toSSet.obj X).δ 0 σ) - c ((TopCat.toSSet.obj X).δ 1 σ) +
        c ((TopCat.toSSet.obj X).δ 2 σ)) := by
  rw [singularCochainCoboundary_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    even_two, Even.neg_pow, one_pow]
  abel

/-- The coboundary of a coboundary vanishes. -/
theorem singularCochainCoboundary_singularCochainCoboundary (n : ℕ)
    (c : (TopCat.toSSet.obj X) _⦋n⦌ → M) :
    singularCochainCoboundary R M X (n + 1) (singularCochainCoboundary R M X n c) = 0 := by
  have hd : ∀ k, (singularCochainComplex R M X).d k (k + 1) =
      ModuleCat.ofHom (singularCochainCoboundary R M X k) := fun k =>
    CochainComplex.of_d (fun n => (singularCochainObject R M X).obj ⦋n⦌)
      (fun n => ModuleCat.ofHom (singularCochainCoboundary R M X n)) k
  have h := (singularCochainComplex R M X).d_comp_d n (n + 1) (n + 1 + 1)
  rw [hd, hd] at h
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) c

/-- The coboundary commutes with the pull-back of cochains along a continuous map. -/
theorem singularCochainCoboundary_funLeft {Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (c : (TopCat.toSSet.obj Y) _⦋n⦌ → M) :
    singularCochainCoboundary R M X n
        (LinearMap.funLeft R M ((TopCat.toSSet.map f).app (op ⦋n⦌)) c) =
      LinearMap.funLeft R M ((TopCat.toSSet.map f).app (op ⦋n + 1⦌))
        (singularCochainCoboundary R M Y n c) := by
  ext σ
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, LinearMap.funLeft_apply, Pi.smul_apply, NatTrans.naturality_apply]

/-- Degree zero, on a path: the coboundary of a `0`-cochain `c` on the singular `1`-simplex of a
path from `a` to `b` is `c(b) - c(a)`. -/
theorem singularCochainCoboundary_zero_ofPath {T : Type u} [TopologicalSpace T]
    (c : (TopCat.toSSet.obj (TopCat.of T)) _⦋0⦌ → M) {a b : T} (γ : Path a b) :
    singularCochainCoboundary R M (TopCat.of T) 0 c (SingularSimplex.ofPath γ) =
      c (SingularSimplex.vertexAt b) - c (SingularSimplex.vertexAt a) := by
  rw [singularCochainCoboundary_zero_apply, SingularSimplex.δ_zero_ofPath,
    SingularSimplex.δ_one_ofPath]

/-- A constant `0`-cochain is closed. -/
theorem singularCochainCoboundary_zero_const (m : M) :
    singularCochainCoboundary R M X 0 (fun _ => m) = 0 := by
  funext σ
  rw [singularCochainCoboundary_zero_apply, sub_self]
  rfl

/-- A `0`-cochain is closed exactly when it takes the same value at any two points joined by a
path. -/
theorem singularCochainCoboundary_zero_eq_zero_iff {T : Type u} [TopologicalSpace T]
    (c : (TopCat.toSSet.obj (TopCat.of T)) _⦋0⦌ → M) :
    singularCochainCoboundary R M (TopCat.of T) 0 c = 0 ↔
      ∀ a b : T, Joined a b → c (SingularSimplex.vertexAt a) = c (SingularSimplex.vertexAt b) := by
  constructor
  · rintro h a b ⟨γ⟩
    have h1 := congrFun h (SingularSimplex.ofPath γ)
    rw [singularCochainCoboundary_zero_ofPath, Pi.zero_apply, sub_eq_zero] at h1
    exact h1.symm
  · intro h
    funext e
    rw [← SingularSimplex.ofPath_edgePath e, singularCochainCoboundary_zero_ofPath,
      Pi.zero_apply, sub_eq_zero]
    exact (h _ _ ⟨SingularSimplex.edgePath e⟩).symm

end Coboundary

section RealLine

/-- The singular `0`-cochain of the real line which sends a point to its coordinate. -/
noncomputable def pointValue : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋0⦌ → ℝ :=
  fun v => SingularSimplex.toMap v default

/-- The coordinate of the singular `0`-simplex at a point of the real line. -/
theorem pointValue_point (P : ℝ) :
    pointValue (SingularSimplex.point (ContinuousMap.id ℝ) P) = P := by
  rw [pointValue, SingularSimplex.point, SingularSimplex.affineSimplex,
    SingularSimplex.toMap_ofMap]
  show SingularSimplex.affine ![P] default = P
  rw [SingularSimplex.affine_apply, Fin.sum_univ_one]
  have h : (default : stdSimplex ℝ (Fin 1)) 0 = 1 := by
    have := stdSimplex.sum_eq_one (default : stdSimplex ℝ (Fin 1))
    rwa [Fin.sum_univ_one] at this
  rw [h, one_smul]
  rfl

/-- A computed value in degree zero, which fixes the sign: on the segment of the real line from
`2` to `5` the coboundary of the coordinate cochain is `5 - 2 = 3`, the value at the end point
minus the value at the starting point. -/
theorem singularCochainCoboundary_pointValue_seg :
    singularCochainCoboundary ℝ ℝ (TopCat.of ℝ) 0 pointValue
      (SingularSimplex.seg (ContinuousMap.id ℝ) 2 5) = 3 := by
  rw [singularCochainCoboundary_zero_apply, SingularSimplex.δ_zero_seg,
    SingularSimplex.δ_one_seg, pointValue_point, pointValue_point]
  norm_num

/-- The coordinate cochain of the real line is not closed. -/
theorem singularCochainCoboundary_pointValue_ne_zero :
    singularCochainCoboundary ℝ ℝ (TopCat.of ℝ) 0 pointValue ≠ 0 := fun h => by
  have h1 := congrFun h (SingularSimplex.seg (ContinuousMap.id ℝ) 2 5)
  rw [singularCochainCoboundary_pointValue_seg] at h1
  norm_num at h1

/-- A computed value in degree one: on the triangle of the real line with vertices `0`, `1`, `2`
the coboundary of the end point cochain is `-(2 - 2 + 1) = -1`, minus the alternating sum of the
end points of the edges `[1, 2]`, `[0, 2]`, `[0, 1]`. -/
theorem singularCochainCoboundary_endPoint_triangle :
    singularCochainCoboundary ℝ ℝ (TopCat.of ℝ) 1 SingularCupProductSanity.endPoint
      SingularCupProductSanity.realTriangle = -1 := by
  rw [singularCochainCoboundary_one_apply, SingularCupProductSanity.realTriangle,
    SingularSimplex.δ_zero_tri, SingularSimplex.δ_one_tri, SingularSimplex.δ_two_tri,
    SingularCupProductSanity.endPoint_seg, SingularCupProductSanity.endPoint_seg,
    SingularCupProductSanity.endPoint_seg]
  norm_num

end RealLine

section Link

/-- **The link with integral cochains as homomorphisms.**  An integral cochain `α`, a
homomorphism from the singular chains to `ℤ`, is given by the function `σ ↦ ⟨α, σ⟩` on singular
simplices.  The function of `C ↦ (-1)^k ⟨α, ∂C⟩` is the coboundary of the function of `α`. -/
theorem signed_transpose_single (T : Type) [TopologicalSpace T] (k : ℕ)
    (α : singularChain T k →+ ℤ) (σ : (TopCat.toSSet.obj (TopCat.of T)) _⦋k + 1⦌) :
    (-1 : ℤ) ^ k * α (singularChainBoundary T (k + 1) (Finsupp.single σ 1)) =
      singularCochainCoboundary ℤ ℤ (TopCat.of T) k (fun τ => α (Finsupp.single τ 1)) σ := by
  rw [singularCochainCoboundary_apply, singularChainBoundary_single_succ, map_sum, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => map_zsmul _ _ _

/-- Every function on the singular `k`-simplices is the function of one integral cochain, so the
link `signed_transpose_single` determines the coboundary of every cochain with integer
values. -/
theorem exists_unique_integral_cochain (T : Type) [TopologicalSpace T] (k : ℕ)
    (c : (TopCat.toSSet.obj (TopCat.of T)) _⦋k⦌ → ℤ) :
    ∃! α : singularChain T k →+ ℤ, ∀ τ, α (Finsupp.single τ 1) = c τ := by
  refine ⟨(Finsupp.lift ℤ ℤ _ c).toAddMonoidHom, fun τ => ?_, fun β hβ => ?_⟩
  · simp
  · refine Finsupp.addHom_ext fun τ n => ?_
    have h1 : (Finsupp.single τ n : singularChain T k) = n • Finsupp.single τ 1 := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, map_zsmul, map_zsmul, hβ]
    simp

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (X : TopCat.{u})

/-- The link with the coboundary `AlgebraicTopology.singularCoboundary` of singular cochains,
which is the transpose of the boundary without a sign: the two differ by the sign `(-1)^n` in
degree `n`. -/
theorem singularCochainCoboundary_eq_zsmul_singularCoboundary (n : ℕ)
    (c : (TopCat.toSSet.obj X) _⦋n⦌ → M) :
    singularCochainCoboundary R M X n c = (-1 : ℤ) ^ n • singularCoboundary R X M n c := by
  funext σ
  rw [singularCochainCoboundary_apply]
  rfl

/-- The cocycles of the module are the cocycles `AlgebraicTopology.singularCocyclesB` for the
coboundary without sign: the sign does not change the kernel. -/
theorem singularCocycles_eq_singularCocyclesB (n : ℕ) :
    singularCocycles R M X n = singularCocyclesB R X M n := by
  ext c
  rw [singularCocycles, singularCocyclesB, LinearMap.mem_ker, LinearMap.mem_ker,
    singularCochainCoboundary_eq_zsmul_singularCoboundary,
    ((isUnit_neg_one (α := ℤ)).pow n).smul_eq_zero]

end Link

section Complex

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (X : TopCat.{u})

/-- The term of degree `n` of the singular cochain complex is the module of the functions on the
singular `n`-simplices with values in the coefficient module. -/
theorem singularCochainComplex_X (n : ℕ) :
    (singularCochainComplex R M X).X n = ModuleCat.of R ((TopCat.toSSet.obj X) _⦋n⦌ → M) :=
  rfl

/-- The differential of the singular cochain complex from degree `n` to degree `n + 1` is the
coboundary operator. -/
theorem singularCochainComplex_d (n : ℕ) :
    (singularCochainComplex R M X).d n (n + 1) =
      ModuleCat.ofHom (singularCochainCoboundary R M X n) :=
  CochainComplex.of_d (fun n => (singularCochainObject R M X).obj ⦋n⦌)
    (fun n => ModuleCat.ofHom (singularCochainCoboundary R M X n)) n

/-- A computed value of the differential in degree zero: on the segment of the real line from
`2` to `5` the coordinate cochain goes to `5 - 2 = 3`. -/
theorem singularCochainComplex_d_pointValue_seg :
    ((singularCochainComplex ℝ ℝ (TopCat.of ℝ)).d 0 1).hom pointValue
      (SingularSimplex.seg (ContinuousMap.id ℝ) 2 5) = 3 := by
  rw [singularCochainComplex_d]
  exact singularCochainCoboundary_pointValue_seg

/-- A computed value of the differential in degree one: on the triangle of the real line with
vertices `0`, `1`, `2` the end point cochain goes to `-1`. -/
theorem singularCochainComplex_d_endPoint_triangle :
    ((singularCochainComplex ℝ ℝ (TopCat.of ℝ)).d 1 2).hom SingularCupProductSanity.endPoint
      SingularCupProductSanity.realTriangle = -1 := by
  rw [singularCochainComplex_d]
  exact singularCochainCoboundary_endPoint_triangle

/-- The differential of a constant `0`-cochain is zero. -/
theorem singularCochainComplex_d_const (m : M) :
    ((singularCochainComplex R M X).d 0 1).hom (fun _ => m) = 0 := by
  rw [singularCochainComplex_d]
  exact singularCochainCoboundary_zero_const R M X m

/-- Degree zero of a path-connected space: the cochains killed by the differential are the
constant ones, so the cohomology of the complex in degree zero is the coefficient module. -/
theorem singularCochainComplex_d_zero_eq_zero_iff {T : Type u} [TopologicalSpace T]
    [PathConnectedSpace T] (c : (TopCat.toSSet.obj (TopCat.of T)) _⦋0⦌ → M) :
    ((singularCochainComplex R M (TopCat.of T)).d 0 1).hom c = 0 ↔ ∃ m : M, c = fun _ => m := by
  rw [singularCochainComplex_d]
  constructor
  · intro h
    obtain ⟨t⟩ := (inferInstance : Nonempty T)
    refine ⟨c (SingularSimplex.vertexAt t), funext fun v => ?_⟩
    obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt v
    exact (singularCochainCoboundary_zero_eq_zero_iff R M c).1 h a t
      (PathConnectedSpace.joined a t)
  · rintro ⟨m, rfl⟩
    exact singularCochainCoboundary_zero_const R M (TopCat.of T) m

end Complex

section RelativeCochains

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (X : TopCat.{u})

/-- A cochain is relative to a family `𝒜` of subsets exactly when it vanishes on every singular
simplex whose image lies in some member of the family. -/
theorem mem_relativeSingularCochains_iff (𝒜 : Set (Set X)) (n : ℕ)
    (c : (TopCat.toSSet.obj X) _⦋n⦌ → M) :
    c ∈ relativeSingularCochains R M X 𝒜 n ↔
      ∀ σ, (∃ A ∈ 𝒜, Set.range (X.toSSetObjEquiv _ σ) ⊆ A) → c σ = 0 := by
  simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.proj_apply]

/-- One subset `Y`: the cochains relative to `{Y}` are the cochains `C*(X, Y)` that vanish on
every singular simplex with image in `Y`. -/
theorem mem_relativeSingularCochains_singleton_iff (Y : Set X) (n : ℕ)
    (c : (TopCat.toSSet.obj X) _⦋n⦌ → M) :
    c ∈ relativeSingularCochains R M X {Y} n ↔
      ∀ σ, Set.range (X.toSSetObjEquiv _ σ) ⊆ Y → c σ = 0 := by
  simp only [mem_relativeSingularCochains_iff, Set.mem_singleton_iff, exists_eq_left]

/-- Two subsets: the cochains relative to `{A, B}` are `C̃*(X; A, B) = C*(X, A) ∩ C*(X, B)`. -/
theorem relativeSingularCochains_pair (A B : Set X) (n : ℕ) :
    relativeSingularCochains R M X {A, B} n =
      relativeSingularCochains R M X {A} n ⊓ relativeSingularCochains R M X {B} n := by
  ext c
  simp only [Submodule.mem_inf, mem_relativeSingularCochains_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  exact ⟨fun h => ⟨fun σ hσ => h σ (Or.inl hσ), fun σ hσ => h σ (Or.inr hσ)⟩,
    fun h σ hσ => hσ.elim (h.1 σ) (h.2 σ)⟩

/-- The empty subset: every cochain is relative to `{∅}`, so `C*(X, ∅) = C*X`. -/
theorem relativeSingularCochains_empty (n : ℕ) : relativeSingularCochains R M X {∅} n = ⊤ := by
  refine eq_top_iff.2 fun c _ => (mem_relativeSingularCochains_singleton_iff R M X ∅ n c).2
    fun σ hσ => ?_
  exact (hσ (Set.mem_range_self (stdSimplex.vertex (0 : Fin (n + 1))))).elim

/-- The whole space: the only cochain relative to `{X}` is zero. -/
theorem relativeSingularCochains_univ (n : ℕ) :
    relativeSingularCochains R M X {Set.univ} n = ⊥ := by
  refine eq_bot_iff.2 fun c hc => (Submodule.mem_bot R).2 (funext fun σ => ?_)
  exact (mem_relativeSingularCochains_singleton_iff R M X Set.univ n c).1 hc σ
    (Set.subset_univ _)

/-- A larger subset has fewer relative cochains. -/
theorem relativeSingularCochains_anti {Y Z : Set X} (h : Y ⊆ Z) (n : ℕ) :
    relativeSingularCochains R M X {Z} n ≤ relativeSingularCochains R M X {Y} n := fun c hc =>
  (mem_relativeSingularCochains_singleton_iff R M X Y n c).2 fun σ hσ =>
    (mem_relativeSingularCochains_singleton_iff R M X Z n c).1 hc σ (hσ.trans h)

/-- The inclusion `C*(X, A ∪ B) ⊆ C̃*(X; A, B)`. -/
theorem relativeSingularCochains_union_le (A B : Set X) (n : ℕ) :
    relativeSingularCochains R M X {A ∪ B} n ≤ relativeSingularCochains R M X {A, B} n := by
  rw [relativeSingularCochains_pair]
  exact le_inf (relativeSingularCochains_anti R M X Set.subset_union_left n)
    (relativeSingularCochains_anti R M X Set.subset_union_right n)

/-- The relative cochains form a subcomplex: the coboundary of a cochain relative to a family is
relative to the family. -/
theorem singularCochainCoboundary_mem_relativeSingularCochains (𝒜 : Set (Set X)) (n : ℕ)
    {c : (TopCat.toSSet.obj X) _⦋n⦌ → M} (hc : c ∈ relativeSingularCochains R M X 𝒜 n) :
    singularCochainCoboundary R M X n c ∈ relativeSingularCochains R M X 𝒜 (n + 1) := by
  rw [mem_relativeSingularCochains_iff] at hc ⊢
  rintro σ ⟨A, hA, hσ⟩
  rw [singularCochainCoboundary_apply]
  refine (congrArg _ (Finset.sum_eq_zero fun i _ => ?_)).trans (smul_zero _)
  rw [hc _ ⟨A, hA, ?_⟩, smul_zero]
  rintro _ ⟨z, rfl⟩
  exact hσ ⟨_, rfl⟩

/-- Degree zero: a cochain on the points of a space is relative to `{A}` exactly when it
vanishes at the points of `A`. -/
theorem mem_relativeSingularCochains_zero_iff {T : Type u} [TopologicalSpace T] (A : Set T)
    (c : (TopCat.toSSet.obj (TopCat.of T)) _⦋0⦌ → M) :
    c ∈ relativeSingularCochains R M (TopCat.of T) {A} 0 ↔
      ∀ a ∈ A, c (SingularSimplex.vertexAt a) = 0 := by
  rw [mem_relativeSingularCochains_singleton_iff]
  constructor
  · intro h a ha
    refine h _ ?_
    rintro _ ⟨z, rfl⟩
    exact ha
  · intro h σ hσ
    obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt σ
    exact h a (hσ ⟨default, rfl⟩)

end RelativeCochains

section RelativeCocycles

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (X : TopCat.{u})

/-- A relative cocycle is a relative cochain whose coboundary vanishes. -/
theorem mem_relativeSingularCocycles_iff (𝒜 : Set (Set X)) (n : ℕ)
    (c : (TopCat.toSSet.obj X) _⦋n⦌ → M) :
    c ∈ relativeSingularCocycles R M X 𝒜 n ↔
      c ∈ relativeSingularCochains R M X 𝒜 n ∧ singularCochainCoboundary R M X n c = 0 :=
  Iff.rfl

/-- Degree zero: the cocycles relative to `{A}` are the functions on the points that vanish on
`A` and take the same value at any two points joined by a path. -/
theorem mem_relativeSingularCocycles_zero_iff {T : Type u} [TopologicalSpace T] (A : Set T)
    (c : (TopCat.toSSet.obj (TopCat.of T)) _⦋0⦌ → M) :
    c ∈ relativeSingularCocycles R M (TopCat.of T) {A} 0 ↔
      (∀ a ∈ A, c (SingularSimplex.vertexAt a) = 0) ∧
        ∀ a b : T, Joined a b →
          c (SingularSimplex.vertexAt a) = c (SingularSimplex.vertexAt b) := by
  rw [mem_relativeSingularCocycles_iff, mem_relativeSingularCochains_zero_iff,
    singularCochainCoboundary_zero_eq_zero_iff]

/-- A constant function on the points is a `0`-cocycle relative to the empty subset. -/
theorem const_mem_relativeSingularCocycles (m : M) :
    (fun _ => m) ∈ relativeSingularCocycles R M X {∅} 0 :=
  (mem_relativeSingularCocycles_iff R M X _ 0 _).2
    ⟨(relativeSingularCochains_empty R M X 0).symm ▸ Submodule.mem_top,
      singularCochainCoboundary_zero_const R M X m⟩

/-- In a path-connected space the only `0`-cocycle relative to a nonempty subset is zero. -/
theorem relativeSingularCocycles_zero_eq_bot {T : Type u} [TopologicalSpace T]
    [PathConnectedSpace T] {A : Set T} (hA : A.Nonempty) :
    relativeSingularCocycles R M (TopCat.of T) {A} 0 = ⊥ := by
  obtain ⟨a, ha⟩ := hA
  refine eq_bot_iff.2 fun c hc => (Submodule.mem_bot R).2 (funext fun v => ?_)
  obtain ⟨h0, h1⟩ := (mem_relativeSingularCocycles_zero_iff R M A c).1 hc
  obtain ⟨b, rfl⟩ := SingularSimplex.exists_vertexAt v
  exact (h1 b a (PathConnectedSpace.joined b a)).trans (h0 a ha)

/-- The coordinate of the singular `0`-simplex at a point of the real line. -/
theorem pointValue_vertexAt (x : ℝ) : pointValue (SingularSimplex.vertexAt x) = x := by
  rw [pointValue, SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap]
  rfl

/-- The coordinate cochain of the real line is relative to the point `0`. -/
theorem pointValue_mem_relativeSingularCochains :
    pointValue ∈ relativeSingularCochains ℝ ℝ (TopCat.of ℝ) {{0}} 0 :=
  (mem_relativeSingularCochains_zero_iff ℝ ℝ ({0} : Set ℝ) pointValue).2 fun a ha => by
    rw [pointValue_vertexAt, Set.mem_singleton_iff.1 ha]

/-- The coordinate cochain is not relative to the two points `0` and `1` taken one at a time:
it does not vanish at `1`. -/
theorem pointValue_notMem_relativeSingularCochains_pair :
    pointValue ∉ relativeSingularCochains ℝ ℝ (TopCat.of ℝ) {{0}, {1}} 0 := fun h => by
  rw [relativeSingularCochains_pair] at h
  have h1 := (mem_relativeSingularCochains_zero_iff ℝ ℝ ({1} : Set ℝ) pointValue).1 h.2 1 rfl
  rw [pointValue_vertexAt] at h1
  exact one_ne_zero h1

/-- A relative cochain that is not a relative cocycle: the coordinate cochain of the real line
vanishes at `0` and is not closed. -/
theorem pointValue_notMem_relativeSingularCocycles :
    pointValue ∉ relativeSingularCocycles ℝ ℝ (TopCat.of ℝ) {{0}} 0 := fun h =>
  singularCochainCoboundary_pointValue_ne_zero h.2

end RelativeCocycles

section RelativeCoboundaries

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (X : TopCat.{u})

/-- There are no coboundaries in degree zero. -/
theorem relativeSingularCoboundaries_zero (𝒜 : Set (Set X)) :
    relativeSingularCoboundaries R M X 𝒜 0 = ⊥ :=
  rfl

/-- In positive degree the relative coboundaries are the coboundaries of the relative cochains
of the degree below. -/
theorem mem_relativeSingularCoboundaries_succ_iff (𝒜 : Set (Set X)) (n : ℕ)
    (c : (TopCat.toSSet.obj X) _⦋n + 1⦌ → M) :
    c ∈ relativeSingularCoboundaries R M X 𝒜 (n + 1) ↔
      ∃ b ∈ relativeSingularCochains R M X 𝒜 n, singularCochainCoboundary R M X n b = c :=
  Iff.rfl

/-- Every relative coboundary is a relative cocycle. -/
theorem relativeSingularCoboundaries_le_relativeSingularCocycles (𝒜 : Set (Set X)) (n : ℕ) :
    relativeSingularCoboundaries R M X 𝒜 n ≤ relativeSingularCocycles R M X 𝒜 n := by
  cases n with
  | zero => exact bot_le
  | succ m =>
    rintro _ ⟨b, hb, rfl⟩
    exact ⟨singularCochainCoboundary_mem_relativeSingularCochains R M X 𝒜 m hb,
      singularCochainCoboundary_singularCochainCoboundary R M X m b⟩

/-- A singular `1`-simplex of the real line with image in the two points `0`, `1` has equal end
points, so the coboundary of the coordinate cochain vanishes on it: this coboundary is a
`1`-cocycle relative to the two points. -/
theorem coboundary_pointValue_mem_relativeSingularCocycles :
    singularCochainCoboundary ℝ ℝ (TopCat.of ℝ) 0 pointValue ∈
      relativeSingularCocycles ℝ ℝ (TopCat.of ℝ) {{0, 1}} 1 := by
  refine ⟨(mem_relativeSingularCochains_singleton_iff ℝ ℝ (TopCat.of ℝ) _ 1 _).2 fun σ hσ => ?_,
    singularCochainCoboundary_singularCochainCoboundary ℝ ℝ (TopCat.of ℝ) 0 pointValue⟩
  rw [singularCochainCoboundary_zero_apply, sub_eq_zero]
  have hp : ∀ i : Fin 2, pointValue ((TopCat.toSSet.obj (TopCat.of ℝ)).δ i σ) ∈
      Set.range ((TopCat.of ℝ).toSSetObjEquiv _ σ) := fun i => ⟨_, rfl⟩
  by_contra hne
  have h01 : (0 : ℝ) ∈ Set.range ((TopCat.of ℝ).toSSetObjEquiv _ σ) ∧
      (1 : ℝ) ∈ Set.range ((TopCat.of ℝ).toSSetObjEquiv _ σ) := by
    rcases hσ (hp 0) with h0 | h0 <;> rcases hσ (hp 1) with h1 | h1
    · exact absurd (h0.trans h1.symm) hne
    · exact ⟨h0 ▸ hp 0, h1 ▸ hp 1⟩
    · exact ⟨h1 ▸ hp 1, h0 ▸ hp 0⟩
    · exact absurd (h0.trans h1.symm) hne
  have hhalf := hσ ((isPreconnected_range (ContinuousMap.continuous _)).Icc_subset h01.1 h01.2
    (show (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by constructor <;> norm_num))
  rcases hhalf with h | h
  · norm_num at h
  · norm_num [Set.mem_singleton_iff] at h

/-- A relative cocycle that is not a relative coboundary: the coboundary of the coordinate
cochain of the real line is not the coboundary of a cochain that vanishes at `0` and at `1`. -/
theorem coboundary_pointValue_notMem_relativeSingularCoboundaries :
    singularCochainCoboundary ℝ ℝ (TopCat.of ℝ) 0 pointValue ∉
      relativeSingularCoboundaries ℝ ℝ (TopCat.of ℝ) {{0, 1}} 1 := by
  rintro ⟨g, hg, hgp⟩
  have hg' := (mem_relativeSingularCochains_zero_iff ℝ ℝ ({0, 1} : Set ℝ) g).1 hg
  have hcl : singularCochainCoboundary ℝ ℝ (TopCat.of ℝ) 0 (pointValue - g) = 0 := by
    rw [map_sub, hgp, sub_self]
  have h := (singularCochainCoboundary_zero_eq_zero_iff ℝ ℝ (pointValue - g)).1 hcl 0 1
    (PathConnectedSpace.joined 0 1)
  rw [Pi.sub_apply, Pi.sub_apply, pointValue_vertexAt, pointValue_vertexAt,
    hg' 0 (Set.mem_insert _ _), hg' 1 (Set.mem_insert_of_mem _ rfl)] at h
  norm_num at h

/-- The same cocycle is a coboundary relative to the empty subset. -/
theorem coboundary_pointValue_mem_relativeSingularCoboundaries_empty :
    singularCochainCoboundary ℝ ℝ (TopCat.of ℝ) 0 pointValue ∈
      relativeSingularCoboundaries ℝ ℝ (TopCat.of ℝ) {∅} 1 :=
  ⟨pointValue, (relativeSingularCochains_empty ℝ ℝ (TopCat.of ℝ) 0).symm ▸ Submodule.mem_top,
    rfl⟩

end RelativeCoboundaries

section RelativeCohomology

variable (R : Type u) [CommRing R] (M : Type u) [AddCommGroup M] [Module R M] (X : TopCat.{u})

/-- Two relative cocycles have the same class exactly when they differ by a relative
coboundary. -/
theorem relativeSingularCohomology_mk_eq_mk_iff (𝒜 : Set (Set X)) (n : ℕ)
    (z w : relativeSingularCocycles R M X 𝒜 n) :
    (Submodule.Quotient.mk z : relativeSingularCohomology R M X 𝒜 n) = Submodule.Quotient.mk w ↔
      (z : (TopCat.toSSet.obj X) _⦋n⦌ → M) - w ∈ relativeSingularCoboundaries R M X 𝒜 n := by
  rw [Submodule.Quotient.eq]
  rfl

/-- Every class is the class of a relative cocycle. -/
theorem relativeSingularCohomology_exists_mk (𝒜 : Set (Set X)) (n : ℕ)
    (x : relativeSingularCohomology R M X 𝒜 n) :
    ∃ z : relativeSingularCocycles R M X 𝒜 n, Submodule.Quotient.mk z = x :=
  Submodule.Quotient.mk_surjective _ x

/-- In degree zero a cocycle with zero class is zero: the group is the group of cocycles. -/
theorem relativeSingularCohomology_zero_mk_eq_zero_iff (𝒜 : Set (Set X))
    (z : relativeSingularCocycles R M X 𝒜 0) :
    (Submodule.Quotient.mk z : relativeSingularCohomology R M X 𝒜 0) = 0 ↔ z = 0 := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, relativeSingularCoboundaries_zero,
    Submodule.mem_bot]
  exact ⟨fun h => Subtype.ext h, fun h => h ▸ rfl⟩

/-- The group in degree zero of a path-connected space, relative to the empty subset, is the
coefficient module: a class goes to the value of its cocycle at a point. -/
theorem nonempty_relativeSingularCohomology_zero_equiv {T : Type u} [TopologicalSpace T]
    [PathConnectedSpace T] :
    Nonempty (relativeSingularCohomology R M (TopCat.of T) {∅} 0 ≃ₗ[R] M) := by
  obtain ⟨t⟩ := (inferInstance : Nonempty T)
  let Z := relativeSingularCocycles R M (TopCat.of T) {∅} 0
  let E : Z →ₗ[R] M := LinearMap.proj (SingularSimplex.vertexAt t) ∘ₗ Z.subtype
  have hE : Function.Bijective E := by
    constructor
    · intro z w hzw
      refine Subtype.ext (funext fun v => ?_)
      obtain ⟨a, rfl⟩ := SingularSimplex.exists_vertexAt v
      exact (((mem_relativeSingularCocycles_zero_iff R M (∅ : Set T) z.1).1 z.2).2 a t
        (PathConnectedSpace.joined a t)).trans (hzw.trans
          (((mem_relativeSingularCocycles_zero_iff R M (∅ : Set T) w.1).1 w.2).2 a t
            (PathConnectedSpace.joined a t)).symm)
    · intro m
      exact ⟨⟨_, const_mem_relativeSingularCocycles R M (TopCat.of T) m⟩, rfl⟩
  have hB : (relativeSingularCoboundaries R M (TopCat.of T) {∅} 0).comap Z.subtype = ⊥ := by
    rw [relativeSingularCoboundaries_zero]
    exact Submodule.ker_subtype Z
  exact ⟨Submodule.quotEquivOfEqBot _ hB ≪≫ₗ LinearEquiv.ofBijective E hE⟩

/-- The groups relative to the whole space vanish. -/
theorem subsingleton_relativeSingularCohomology_univ (n : ℕ) :
    Subsingleton (relativeSingularCohomology R M X {Set.univ} n) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨z, rfl⟩ := relativeSingularCohomology_exists_mk R M X _ n x
  obtain ⟨w, rfl⟩ := relativeSingularCohomology_exists_mk R M X _ n y
  have h : ∀ v : relativeSingularCocycles R M X {Set.univ} n, v = 0 := fun v =>
    Subtype.ext ((Submodule.mem_bot R).1 (relativeSingularCochains_univ R M X n ▸ v.2.1))
  rw [h z, h w]

/-- A point has only one singular simplex in each dimension. -/
theorem subsingleton_simplex_punit (n : ℕ) :
    Subsingleton ((TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋n⦌) :=
  ⟨fun _ _ => ((TopCat.of PUnit.{u + 1}).toSSetObjEquiv _).injective
    (ContinuousMap.ext fun _ => Subsingleton.elim _ _)⟩

/-- On a point the coboundary of a `1`-cochain `b` is `-b`: the three edges of the only
`2`-simplex are the only `1`-simplex, and `-(b - b + b) = -b`. -/
theorem singularCochainCoboundary_one_punit
    (b : (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋1⦌ → M)
    (τ : (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋1 + 1⦌)
    (σ : (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋1⦌) :
    singularCochainCoboundary R M (TopCat.of PUnit.{u + 1}) 1 b τ = -b σ := by
  have := subsingleton_simplex_punit.{u} 1
  rw [singularCochainCoboundary_one_apply, Subsingleton.elim ((TopCat.toSSet.obj _).δ 0 τ) σ,
    Subsingleton.elim ((TopCat.toSSet.obj _).δ 1 τ) σ,
    Subsingleton.elim ((TopCat.toSSet.obj _).δ 2 τ) σ, sub_self, zero_add]

/-- The cohomology of a point vanishes in degree one: a `1`-cocycle `z` of a point has
`0 = δz = -z`. -/
theorem subsingleton_relativeSingularCohomology_punit_one :
    Subsingleton (relativeSingularCohomology R M (TopCat.of PUnit.{u + 1}) {∅} 1) := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨z, rfl⟩ := relativeSingularCohomology_exists_mk R M _ _ 1 x
  obtain ⟨w, rfl⟩ := relativeSingularCohomology_exists_mk R M _ _ 1 y
  have h : ∀ v : relativeSingularCocycles R M (TopCat.of PUnit.{u + 1}) {∅} 1, v = 0 := fun v => by
    refine Subtype.ext (funext fun σ => ?_)
    have h1 := congrFun ((mem_relativeSingularCocycles_iff R M _ _ 1 _).1 v.2).2
      (SingularSimplex.ofMap (ContinuousMap.const _ PUnit.unit))
    rw [singularCochainCoboundary_one_punit R M _ _ σ, Pi.zero_apply, neg_eq_zero] at h1
    exact h1
  rw [h z, h w]

/-- The cohomology of a point vanishes in degree two: every `2`-cochain `c` of a point is the
coboundary of the `1`-cochain with the constant value `-c`. -/
theorem subsingleton_relativeSingularCohomology_punit_two :
    Subsingleton (relativeSingularCohomology R M (TopCat.of PUnit.{u + 1}) {∅} 2) := by
  have := subsingleton_simplex_punit.{u} 2
  refine ⟨fun x y => ?_⟩
  obtain ⟨z, rfl⟩ := relativeSingularCohomology_exists_mk R M _ _ 2 x
  obtain ⟨w, rfl⟩ := relativeSingularCohomology_exists_mk R M _ _ 2 y
  rw [relativeSingularCohomology_mk_eq_mk_iff, mem_relativeSingularCoboundaries_succ_iff]
  refine ⟨fun _ => -((z : (TopCat.toSSet.obj (TopCat.of PUnit.{u + 1})) _⦋2⦌ → M) - w)
    (SingularSimplex.ofMap (ContinuousMap.const _ PUnit.unit)),
    (relativeSingularCochains_empty R M _ 1).symm ▸ Submodule.mem_top, funext fun τ => ?_⟩
  rw [singularCochainCoboundary_one_punit R M _ τ
    (SingularSimplex.ofMap (ContinuousMap.const _ PUnit.unit)), neg_neg, Subsingleton.elim τ _]

/-- A class that is not zero, in degree one: in the group of the real line relative to the two
points `0`, `1` the class of the coboundary of the coordinate cochain is not zero. -/
theorem mk_coboundary_pointValue_ne_zero :
    (Submodule.Quotient.mk ⟨_, coboundary_pointValue_mem_relativeSingularCocycles⟩ :
      relativeSingularCohomology ℝ ℝ (TopCat.of ℝ) {{0, 1}} 1) ≠ 0 := fun h =>
  coboundary_pointValue_notMem_relativeSingularCoboundaries
    ((Submodule.Quotient.mk_eq_zero
      ((relativeSingularCoboundaries ℝ ℝ (TopCat.of ℝ) {{0, 1}} 1).comap
        (relativeSingularCocycles ℝ ℝ (TopCat.of ℝ) {{0, 1}} 1).subtype)).1 h)

/-- The same cochain has zero class relative to the empty subset, whatever proof of closedness
is used: it is a coboundary there. -/
theorem mk_coboundary_pointValue_eq_zero
    (h : singularCochainCoboundary ℝ ℝ (TopCat.of ℝ) 0 pointValue ∈
      relativeSingularCocycles ℝ ℝ (TopCat.of ℝ) {∅} 1) :
    (Submodule.Quotient.mk ⟨_, h⟩ : relativeSingularCohomology ℝ ℝ (TopCat.of ℝ) {∅} 1) = 0 :=
  (Submodule.Quotient.mk_eq_zero
    ((relativeSingularCoboundaries ℝ ℝ (TopCat.of ℝ) {∅} 1).comap
      (relativeSingularCocycles ℝ ℝ (TopCat.of ℝ) {∅} 1).subtype)).2
    coboundary_pointValue_mem_relativeSingularCoboundaries_empty

/-- The class of the constant function `1` on the points of the real line is not zero, whatever
proof of closedness is used. -/
theorem mk_const_one_ne_zero
    (h : (fun _ => (1 : ℝ)) ∈ relativeSingularCocycles ℝ ℝ (TopCat.of ℝ) {∅} 0) :
    (Submodule.Quotient.mk ⟨_, h⟩ : relativeSingularCohomology ℝ ℝ (TopCat.of ℝ) {∅} 0) ≠ 0 :=
  fun h0 => by
    have h1 := congrFun (congrArg Subtype.val
      ((relativeSingularCohomology_zero_mk_eq_zero_iff ℝ ℝ (TopCat.of ℝ) _ _).1 h0))
      (SingularSimplex.vertexAt (0 : ℝ))
    exact one_ne_zero h1

/-- **The link with the cohomology of pairs.**  For a subset `A` of `X` the group relative to
`{A}` is the relative singular cohomology group `TopPair.singularCohomology` of the pair
`(X, A)`, the cohomology of the cochains on the relative singular chain complex. -/
theorem nonempty_singularCohomology_ofSubset_equiv (A : Set X) (n : ℕ) :
    Nonempty (TopPair.singularCohomology R (ModuleCat.of R M) (TopPair.ofSubset A) n ≃ₗ[R]
      relativeSingularCohomology R M X {A} n) :=
  ⟨TopPair.RelativeCohomologyFurtherChecks.singularCohomologyEquivRelative R M A n⟩

/-- **Small simplices.**  For open subsets `A` and `B` of `X`, the inclusion of `C*(X, A ∪ B)`
into `C̃*(X; A, B) = C*(X, A) ∩ C*(X, B)` induces a bijection in cohomology: the map which sends
the class of a cocycle relative to `{A ∪ B}` to the class of the same cocycle relative to
`{A, B}` is bijective. -/
theorem bijective_mk_union_pair {A B : Set X} (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    ∃ f : relativeSingularCohomology R R X {A ∪ B} n →ₗ[R]
        relativeSingularCohomology R R X {A, B} n,
      Function.Bijective f ∧ ∀ (z : relativeSingularCocycles R R X {A ∪ B} n)
        (h : (z : (TopCat.toSSet.obj X) _⦋n⦌ → R) ∈ relativeSingularCocycles R R X {A, B} n),
        f (Submodule.Quotient.mk z) = Submodule.Quotient.mk ⟨z.1, h⟩ := by
  have hg : SingularCup.IsGood ({A, B} : Set (Set X)) (A ∪ B) :=
    ⟨by rw [Set.sUnion_insert, Set.sUnion_singleton],
      Or.inl (by rintro S (rfl | rfl) <;> assumption)⟩
  exact ⟨SingularCup.famRestrict R X hg.subset n, hg.bijective_famRestrict n, fun z h => rfl⟩

end RelativeCohomology

end AlgebraicTopology.SingularCochainSanity
