import Canon.Jacobi.VogelRing
import Canon.Jacobi.Truncation
import Canon.Lemmas.Jacobi.VogelRing
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.TriangleSquare
import Canon.Lemmas.Jacobi.VogelClosure
import Canon.Lemmas.Jacobi.VogelDegree
import Mathlib.Algebra.Algebra.Bilinear

/-!
# Tests of the ring structure of Vogel's `Λ`

The product and the unit of `Λ` are read here from its structure of algebra over the rationals:
the product as the bilinear map `LinearMap.mul ℚ Λ`, the unit as the image of the rational
number `1`.

The unit is the class of the tripod, and the rational numbers embed in `Λ` as the multiples of
the tripod. The product of `x` and `y` is `x` inserted at any trivalent vertex of a connected
graph representing `y`, or `y` inserted at any trivalent vertex of a connected graph representing
`x`; inserted against the cyclic order, with two of its legs exchanged, `x` gives minus the
product. The vertex action of a product is the composite of the actions and the unit acts as the
identity, with no sign: it fixes the class of the theta graph, which is not zero.

A product of elements that are not units: the triangle, three vertices joined in a cycle with one
leg each, is an element of `Λ`, and its square is the class of the graph with five vertices that
is the triangle with a triangle in place of a vertex; this square is not zero.

Closing the three legs by a new vertex, with a sign, is a linear isomorphism from `Λ` onto the
span of the connected graphs without legs that carries the product to the vertex product of
Chmutov, Duzhin and Mostovoy, and the product is the only bilinear one that it carries so. In
Vogel's generators `t` and `x_k`: `x_1 = 2 t`, `x_2 = t ^ 2`, the product of `t` and `x_k` is the
ladder with a triangle at its top vertex, and the powers of `t` are linearly independent.
-/

namespace Jacobi

namespace VogelRingSanity

open Diagram Lambda

/-- The rational number `c` is the element `c` times the tripod of `Λ`. -/
theorem val_algebraMap (c : ℚ) : val (algebraMap ℚ Lambda c) = c • tripod.cls ℚ := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul]
  rfl

/-- The unit of the ring `Λ` is the class of the tripod. -/
theorem val_algebraMap_one : val (algebraMap ℚ Lambda 1) = tripod.cls ℚ := by
  rw [val_algebraMap, one_smul]

/-- The rational numbers embed in `Λ`: it is not the zero ring. -/
theorem algebraMap_injective : Function.Injective (algebraMap ℚ Lambda) := by
  refine (injective_iff_map_eq_zero _).mpr fun c hc => ?_
  have h : c • tripod.cls ℚ = 0 := by rw [← val_algebraMap, hc, map_zero]
  exact (smul_eq_zero.mp h).resolve_right (cls_tripod_ne_zero ℚ)

/-- The product of `x` and `y` is `x` inserted at a trivalent vertex of a connected graph
representing `y`, whichever vertex is taken. -/
theorem val_mul_eq_insertAt (x y : Lambda) {V : Type} [Fintype V] [DecidableEq V]
    (E : Diagram V (Fin 3)) (hE : E.Connected) (hy : val y = E.cls ℚ) (v : V) :
    val (LinearMap.mul ℚ Lambda x y) = E.insertAt ℚ v (val x) := by
  rw [LinearMap.mul_apply', ← act_cls x E hE v, ← hy]
  rfl

/-- The product of `x` and `y` is also `y` inserted at a trivalent vertex of a connected graph
representing `x`: the product is commutative. -/
theorem val_mul_eq_insertAt_left (x y : Lambda) {V : Type} [Fintype V] [DecidableEq V]
    (E : Diagram V (Fin 3)) (hE : E.Connected) (hx : val x = E.cls ℚ) (v : V) :
    val (LinearMap.mul ℚ Lambda x y) = E.insertAt ℚ v (val y) := by
  rw [LinearMap.mul_apply', ← act_cls y E hE v, ← hx, ← act_comm]
  rfl

/-- Inserted against the cyclic order at the vertex, that is with two of its legs exchanged, `x`
gives minus the product of `x` and `y`: the product follows the cyclic order. -/
theorem insertAt_swap_eq_neg_val_mul (x y : Lambda) {V : Type} [Fintype V] [DecidableEq V]
    (E : Diagram V (Fin 3)) (hE : E.Connected) (hy : val y = E.cls ℚ) (v : V) :
    E.insertAt ℚ v (Space.relabelLegs ℚ (Equiv.swap 0 1) (val x)) =
      -val (LinearMap.mul ℚ Lambda x y) := by
  rw [relabelLegs_val, Equiv.Perm.sign_swap (by decide), Units.neg_smul, one_smul, map_neg,
    val_mul_eq_insertAt x y E hE hy v]

/-- The square of `x` is `x` inserted at a trivalent vertex of a connected graph representing
`x`. -/
theorem val_sq_eq_insertAt (x : Lambda) {V : Type} [Fintype V] [DecidableEq V]
    (E : Diagram V (Fin 3)) (hE : E.Connected) (hx : val x = E.cls ℚ) (v : V) :
    val (x ^ 2) = E.insertAt ℚ v (val x) := by
  rw [sq, ← act_cls x E hE v, ← hx]
  rfl

/-- The vertex action of a product on the graphs without univalent vertices is the composite of
the vertex actions. -/
theorem act_mul_apply (x y : Lambda) (z : Space ℚ Empty) :
    act Empty (LinearMap.mul ℚ Lambda x y) z = act Empty x (act Empty y z) :=
  act_mul x y z

/-- The unit of the ring `Λ` fixes the class of the theta graph: no sign comes with the
insertion. -/
theorem act_algebraMap_one_theta :
    act Empty (algebraMap ℚ Lambda 1) (theta.cls ℚ) = theta.cls ℚ := by
  rw [map_one]
  exact act_one_cls theta theta_connected

/-- The class of the theta graph, which the unit fixes, is not zero. -/
theorem act_algebraMap_one_theta_ne_zero :
    act Empty (algebraMap ℚ Lambda 1) (theta.cls ℚ) ≠ 0 := by
  rw [act_algebraMap_one_theta]
  exact cls_theta_ne_zero ℚ

/-- The rational number `c` acts on the class of the theta graph as the multiplication
by `c`. -/
theorem act_algebraMap_theta (c : ℚ) :
    act Empty (algebraMap ℚ Lambda c) (theta.cls ℚ) = c • theta.cls ℚ := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply]
  exact congrArg (c • ·) (act_one_cls theta theta_connected)

/-- The triangle, written out: the vertex `w` carries the leg `w` on its half-edge `0`, and its
half-edge `1` is joined to the half-edge `2` of the vertex `w + 1`. Its class is an element
of `Λ` that is not zero. -/
theorem exists_val_eq_triangle (T : Diagram (Fin 3) (Fin 3))
    (hT : T.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) *
      Equiv.swap (Sum.inl (1, 0)) (Sum.inr 1) * Equiv.swap (Sum.inl (2, 0)) (Sum.inr 2) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (1, 1)) (Sum.inl (2, 2)) *
      Equiv.swap (Sum.inl (2, 1)) (Sum.inl (0, 2))) :
    ∃ x : Lambda, val x = T.cls ℚ ∧ x ≠ 0 := by
  have hT' : T = triangle := Diagram.ext fun x => by
    rw [hT]
    revert x
    decide
  refine ⟨⟨triangle.cls ℚ, triangle_cls_mem_lambda⟩, congrArg (Diagram.cls ℚ) hT'.symm,
    fun h => cls_triangle_ne_zero ℚ ?_⟩
  exact (congrArg val h).trans (map_zero val)

/-- The square of the triangle, with both graphs written out. If `T` is the triangle and `B` is
the graph with five vertices in which the vertices `0`, `1`, `2` form a triangle whose first
half-edges go to the leg `0`, to the vertex `3` and to the vertex `4`, while the vertices `3`
and `4` are joined by an edge and carry the legs `1` and `2`, then the square of an element of
`Λ` with the class of `T` as underlying element has the class of `B` as underlying element. -/
theorem val_sq_triangle_explicit (T : Diagram (Fin 3) (Fin 3)) (B : Diagram (Fin 5) (Fin 3))
    (hT : T.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) *
      Equiv.swap (Sum.inl (1, 0)) (Sum.inr 1) * Equiv.swap (Sum.inl (2, 0)) (Sum.inr 2) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (1, 1)) (Sum.inl (2, 2)) *
      Equiv.swap (Sum.inl (2, 1)) (Sum.inl (0, 2)))
    (hB : B.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) *
      Equiv.swap (Sum.inl (3, 0)) (Sum.inr 1) * Equiv.swap (Sum.inl (4, 0)) (Sum.inr 2) *
      Equiv.swap (Sum.inl (1, 0)) (Sum.inl (3, 2)) * Equiv.swap (Sum.inl (2, 0)) (Sum.inl (4, 1)) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (1, 1)) (Sum.inl (2, 2)) *
      Equiv.swap (Sum.inl (2, 1)) (Sum.inl (0, 2)) * Equiv.swap (Sum.inl (3, 1)) (Sum.inl (4, 2)))
    (x : Lambda) (hx : val x = T.cls ℚ) : val (x ^ 2) = B.cls ℚ := by
  have hT' : T = triangle := Diagram.ext fun x => by
    rw [hT]
    revert x
    decide
  have hB' : B = triangleSquare := Diagram.ext fun x => by
    rw [hB]
    revert x
    decide
  rw [hT'] at hx
  rw [val_sq_eq_insertAt x triangle triangle_connected hx 0, hx, hB', insertAt_cls,
    insertCls_of_legsOnVertices _ _ triangle_legsOnVertices, ← triangle_replaceVertex_triangle,
    cls_relabel]

/-- The square of the triangle is not zero: the product of `Λ` is not zero on the elements
other than the multiples of the unit. -/
theorem sq_triangle_ne_zero (T : Diagram (Fin 3) (Fin 3))
    (hT : T.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) *
      Equiv.swap (Sum.inl (1, 0)) (Sum.inr 1) * Equiv.swap (Sum.inl (2, 0)) (Sum.inr 2) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (1, 1)) (Sum.inl (2, 2)) *
      Equiv.swap (Sum.inl (2, 1)) (Sum.inl (0, 2)))
    (x : Lambda) (hx : val x = T.cls ℚ) : x ^ 2 ≠ 0 := by
  intro h
  have hB : triangleSquare.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) *
      Equiv.swap (Sum.inl (3, 0)) (Sum.inr 1) * Equiv.swap (Sum.inl (4, 0)) (Sum.inr 2) *
      Equiv.swap (Sum.inl (1, 0)) (Sum.inl (3, 2)) * Equiv.swap (Sum.inl (2, 0)) (Sum.inl (4, 1)) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (1, 1)) (Sum.inl (2, 2)) *
      Equiv.swap (Sum.inl (2, 1)) (Sum.inl (0, 2)) * Equiv.swap (Sum.inl (3, 1)) (Sum.inl (4, 2)) :=
    Equiv.ext fun y => by
      revert y
      decide
  have h1 := val_sq_triangle_explicit T triangleSquare hT hB x hx
  rw [h, map_zero] at h1
  exact cls_triangleSquare_ne_zero ℚ h1.symm

/-- The triangle, the graph named in the tests below, written out: the vertex `w` carries the leg
`w` on its half-edge `0`, and its half-edge `1` is joined to the half-edge `2` of the vertex
`w + 1`. -/
theorem triangle_pair :
    triangle.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) *
      Equiv.swap (Sum.inl (1, 0)) (Sum.inr 1) * Equiv.swap (Sum.inl (2, 0)) (Sum.inr 2) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (1, 1)) (Sum.inl (2, 2)) *
      Equiv.swap (Sum.inl (2, 1)) (Sum.inl (0, 2)) :=
  Equiv.ext fun x => by
    revert x
    decide

/-- The triangle with a triangle in place of its vertex `0`, the graph `triangleSquare` of the
tests below, written out: the vertices `0`, `1`, `2` form a triangle whose first half-edges go to
the leg `0`, to the vertex `3` and to the vertex `4`, while the vertices `3` and `4` are joined by
an edge and carry the legs `1` and `2`. -/
theorem triangleSquare_pair :
    triangleSquare.pair = Equiv.swap (Sum.inl (0, 0)) (Sum.inr 0) *
      Equiv.swap (Sum.inl (3, 0)) (Sum.inr 1) * Equiv.swap (Sum.inl (4, 0)) (Sum.inr 2) *
      Equiv.swap (Sum.inl (1, 0)) (Sum.inl (3, 2)) * Equiv.swap (Sum.inl (2, 0)) (Sum.inl (4, 1)) *
      Equiv.swap (Sum.inl (0, 1)) (Sum.inl (1, 2)) * Equiv.swap (Sum.inl (1, 1)) (Sum.inl (2, 2)) *
      Equiv.swap (Sum.inl (2, 1)) (Sum.inl (0, 2)) * Equiv.swap (Sum.inl (3, 1)) (Sum.inl (4, 2)) :=
  Equiv.ext fun x => by
    revert x
    decide

/-- A product of two elements that are not multiples of the unit, with nothing assumed: the class
of the triangle is the underlying class of an element of `Λ`, and the square of that element has
the class of the triangle with a triangle in place of a vertex as underlying class and is not
zero. -/
theorem exists_val_sq_triangle :
    ∃ x : Lambda, val x = triangle.cls ℚ ∧ val (x ^ 2) = triangleSquare.cls ℚ ∧ x ^ 2 ≠ 0 := by
  obtain ⟨x, hx, -⟩ := exists_val_eq_triangle triangle triangle_pair
  exact ⟨x, hx, val_sq_triangle_explicit triangle triangleSquare triangle_pair triangleSquare_pair
    x hx, sq_triangle_ne_zero triangle triangle_pair x hx⟩

/-- The product of `Λ` is bilinear over the rationals: scalars move out of both factors. -/
theorem smul_mul_smul_eq (a b : ℚ) (x y : Lambda) : (a • x) * (b • y) = (a * b) • (x * y) :=
  smul_mul_smul_comm a x b y

/-- The isomorphism with the vertex algebra of the trivalent graphs: minus the closing of the legs
by a new vertex is a linear bijection from `Λ` to the span of the connected graphs without legs,
and if `x` and `y` go to the graphs `D` and `E` then their product goes to the vertex product of
`D` and `E`: whatever vertices `v` and `w` are deleted, the average over the six ways of joining
the free ends, a way that keeps the cyclic order counting with `-1`. -/
theorem exists_linearEquiv_vertexProduct :
    ∃ e : Lambda ≃ₗ[ℚ] ↥(connSubmodule ℚ Empty),
      (∀ x, (e x : Space ℚ Empty) = -closeMap ℚ (val x)) ∧
      ∀ (x y : Lambda) {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
        (D : Diagram V Empty) (E : Diagram W Empty), D.Connected → E.Connected →
        (e x : Space ℚ Empty) = D.cls ℚ → (e y : Space ℚ Empty) = E.cls ℚ → ∀ (v : V) (w : W),
        (e (LinearMap.mul ℚ Lambda x y) : Space ℚ Empty) =
          (6⁻¹ : ℚ) • ∑ σ : Equiv.Perm (Fin 3), (-Equiv.Perm.sign σ : ℤˣ) •
            D.insertAt ℚ v (Space.relabelLegs ℚ σ ((E.openAt w).cls ℚ)) := by
  let f : Lambda →ₗ[ℚ] ↥(connSubmodule ℚ Empty) :=
    LinearMap.codRestrict _ (-((closeMap ℚ).comp val))
      fun x => Submodule.neg_mem _ (closeMap_val_mem x)
  have hf : ∀ x, (f x : Space ℚ Empty) = -closeMap ℚ (val x) := fun _ => rfl
  have hb : Function.Bijective f := by
    refine ⟨fun x y h => closeMap_injective ?_, fun z => ?_⟩
    · have h1 := congrArg (fun z : ↥(connSubmodule ℚ Empty) => (z : Space ℚ Empty)) h
      simp only [hf, neg_inj] at h1
      exact h1
    · obtain ⟨x, hx⟩ := exists_closeMap_eq z.2
      exact ⟨-x, Subtype.ext (by rw [hf, map_neg, map_neg, hx, neg_neg])⟩
  refine ⟨LinearEquiv.ofBijective f hb, hf, ?_⟩
  intro x y V W _ _ _ _ D E hD hE hx hy v w
  exact closeMap_act_eq_sum x y D E hD hE hx hy v w

/-- The product is determined by the vertex product of the trivalent graphs: a bilinear product on
`Λ` that minus the closing carries to the vertex product at some pair of vertices of every pair
of connected graphs is the product of the ring `Λ`. -/
theorem eq_mul_of_closeMap_eq_vertexProduct (m : Lambda →ₗ[ℚ] Lambda →ₗ[ℚ] Lambda)
    (hm : ∀ (n k : ℕ) (D : Diagram (Fin n) Empty) (E : Diagram (Fin k) Empty),
      D.Connected → E.Connected → ∀ x y : Lambda, -closeMap ℚ (val x) = D.cls ℚ →
      -closeMap ℚ (val y) = E.cls ℚ → ∃ (v : Fin n) (w : Fin k),
        -closeMap ℚ (val (m x y)) =
          (6⁻¹ : ℚ) • ∑ σ : Equiv.Perm (Fin 3), (-Equiv.Perm.sign σ : ℤˣ) •
            D.insertAt ℚ v (Space.relabelLegs ℚ σ ((E.openAt w).cls ℚ))) :
    m = LinearMap.mul ℚ Lambda := by
  obtain ⟨e, he, -⟩ := exists_linearEquiv_vertexProduct
  have hspan : Submodule.span ℚ {x : Lambda | ∃ (n : ℕ) (D : Diagram (Fin n) Empty),
      D.Connected ∧ -closeMap ℚ (val x) = D.cls ℚ} = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun x => ?_
    suffices h : ∀ (z : Space ℚ Empty) (hz : z ∈ connSubmodule ℚ Empty), e.symm ⟨z, hz⟩ ∈
        Submodule.span ℚ {x : Lambda | ∃ (n : ℕ) (D : Diagram (Fin n) Empty),
          D.Connected ∧ -closeMap ℚ (val x) = D.cls ℚ} by
      simpa using h _ (e x).2
    intro z hz
    refine Submodule.span_induction (p := fun z hz => e.symm ⟨z, hz⟩ ∈
      Submodule.span ℚ {x : Lambda | ∃ (n : ℕ) (D : Diagram (Fin n) Empty),
        D.Connected ∧ -closeMap ℚ (val x) = D.cls ℚ}) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨n, D, hD, rfl⟩
      refine Submodule.subset_span ⟨n, D, hD, ?_⟩
      rw [← he, LinearEquiv.apply_symm_apply, Diagram.cls_fin]
    · exact (map_zero e.symm).symm ▸ Submodule.zero_mem _
    · intro a b ha hb h1 h2
      have h3 := Submodule.add_mem _ h1 h2
      rwa [← map_add] at h3
    · intro r a ha h1
      have h3 := Submodule.smul_mem _ r h1
      rwa [← map_smul] at h3
  refine LinearMap.ext_on hspan fun x hx => LinearMap.ext_on hspan fun y hy => ?_
  obtain ⟨n, D, hD, hxD⟩ := hx
  obtain ⟨k, E, hE, hyE⟩ := hy
  obtain ⟨v, w, h⟩ := hm n k D E hD hE x y hxD hyE
  refine closeMap_injective (neg_inj.mp (h.trans ?_))
  exact (closeMap_act_eq_sum x y D E hD hE hxD hyE v w).symm

/-- Vogel's identities in the ring `Λ`: `x_1 = 2 t` and `x_2 = t ^ 2`. -/
theorem X_one_and_X_two : X 1 = 2 • T ∧ X 2 = T ^ 2 := by
  refine ⟨val_injective ?_, val_injective ?_⟩
  · rw [map_nsmul, val_X, val_T]
    exact cls_vogelLadder_one
  · rw [sq, val_X]
    exact cls_vogelLadder_two.trans Diagram.val_triangle_mul_triangle.symm

/-- For `k` at least one, the product of `t` and `x_k` is the class of the ladder with `k` rungs
in which a triangle replaces the top vertex. -/
theorem val_T_mul_X {k : ℕ} (hk : 0 < k) :
    val (LinearMap.mul ℚ Lambda T (X k)) =
      ((vogelLadder k).replaceVertex .apex triangle triangle_legsOnVertices).cls ℚ := by
  rw [val_mul_eq_insertAt T (X k) (vogelLadder k) (vogelLadder_connected hk) (val_X k) .apex,
    val_T, insertAt_cls, insertCls_of_legsOnVertices]

/-- The weight system of the alternating tensor on three colours takes the value `4` on the
product of `t` and `x_3`, which hence is not zero. -/
theorem epsilonWeight_T_mul_X_three :
    Space.epsilonWeight ℚ (fun l : Fin 3 => l) (val (LinearMap.mul ℚ Lambda T (X 3))) = 4 ∧
      T * X 3 ≠ 0 := by
  have h : Space.epsilonWeight ℚ (fun l : Fin 3 => l) (val (LinearMap.mul ℚ Lambda T (X 3))) =
      4 := by
    rw [LinearMap.mul_apply', epsilonWeight_T_mul, val_X]
    change -Space.epsilonWeight ℚ (fun l : Fin 3 => l) ((vogelLadder 3).cls ℚ) = 4
    rw [Space.epsilonWeight_cls, stateSum_epsilonInt_vogelLadder_three]
    norm_num
  refine ⟨h, fun h0 => ?_⟩
  rw [LinearMap.mul_apply', h0, map_zero, map_zero] at h
  norm_num at h

/-- The weight system of the alternating tensor takes the value `(-1) ^ n` on `t ^ n`. -/
theorem epsilonWeight_pow_T (n : ℕ) :
    Space.epsilonWeight ℚ (fun l : Fin 3 => l) (val (T ^ n)) = (-1) ^ n :=
  epsilonWeight_T_pow n

/-- The powers of `t` are linearly independent over the rationals: `t ^ n` has `2 n + 1` trivalent
vertices and is not zero. So `Λ` is not finite-dimensional. -/
theorem linearIndependent_pow_T : LinearIndependent ℚ fun n : ℕ => T ^ n := by
  have hp : ∀ (d e : ℕ) (z : Space ℚ (Fin 3)), z ∈ Space.connTrivalentPart ℚ (Fin 3) e →
      Space.vertexProj ℚ (Fin 3) d z = if e = d then z else 0 := by
    intro d e z hz
    refine Submodule.span_induction
      (p := fun z _ => Space.vertexProj ℚ (Fin 3) d z = if e = d then z else 0) ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨D, -, rfl⟩
      exact Space.vertexProj_of _ d e D
    · simp
    · intro a b _ _ ha hb
      rw [map_add, ha, hb]
      split_ifs <;> simp
    · intro r a _ ha
      rw [map_smul, ha]
      split_ifs <;> simp
  rw [linearIndependent_iff']
  intro s g hs i hi
  have h1 := congrArg (fun u => Space.vertexProj ℚ (Fin 3) (2 * i + 1) (val u)) hs
  simp only [map_sum, map_smul, map_zero] at h1
  rw [Finset.sum_eq_single i (fun j _ hj => by
    rw [hp _ (2 * j + 1) _ (pow_mem_degreePart T_mem_degreePart j (Nat.mul_one j)),
      if_neg (by omega), smul_zero]) (fun h => absurd hi h),
    hp _ (2 * i + 1) _ (pow_mem_degreePart T_mem_degreePart i (Nat.mul_one i)), if_pos rfl] at h1
  refine (smul_eq_zero.mp h1).resolve_right fun h2 => ?_
  have h3 := epsilonWeight_pow_T i
  rw [h2, map_zero] at h3
  exact (pow_ne_zero i (by norm_num : (-1 : ℚ) ≠ 0)) h3.symm

end VogelRingSanity

end Jacobi
