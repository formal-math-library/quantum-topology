import Canon.AlgebraicTopology.CupProduct
import Canon.Lemmas.AlgebraicTopology.TorusCupValue
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.AlgebraicTopology.TorusCup

/-!
# Tests for the cup product in singular cohomology

* the class of a product of cocycles: `[α] ∪ [β] = [α ∪ β]`;
* the unit: the class of the constant cocycle `1` is a unit on both sides;
* associativity;
* naturality under continuous maps;
* anticommutativity of classes of degree one;
* the constants in degree zero multiply as in the ring;
* the torus: two classes of degree one whose product has infinite order, so that the product is
  not commutative;
* the sign: the product of the classes of the two winding numbers of the torus, in this order, is
  `1` on the unit square with its usual orientation.
-/

namespace AlgebraicTopology.CupProductSanity

universe u v v' v'' w

open CategoryTheory Simplicial Opposite

section General

variable {R : Type w} [CommRing R] {X : Type u} [TopologicalSpace X]
  {A : Type v} [AddCommGroup A] [Module R A]
  {B : Type v'} [AddCommGroup B] [Module R B]
  {C : Type v''} [AddCommGroup C] [Module R C]

/-- The cup product of the classes of two cocycles `φ` and `ψ` is the class of every cocycle `χ`
equal to the cochain `φ ∪ ψ`, whose value on a simplex is the pairing of the value of `φ` on the
front face with the value of `ψ` on the back face. -/
theorem mk_cup_mk (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ} (φ : singularCocyclesB R X A p)
    (ψ : singularCocyclesB R X B q) (χ : singularCocyclesB R X C (p + q))
    (hχ : (χ : singularCochain X C (p + q)) = cochainCup m p q φ.1 ψ.1) :
    cupProductB m (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk χ := by
  have h : χ = ⟨cochainCup m p q φ.1 ψ.1, cochainCup_mem_singularCocycles _ φ.2 ψ.2⟩ :=
    Subtype.ext hχ
  rw [h]
  rfl

/-- Two cocycles of degrees that are equal, with the same values, have the same class: the
statement that lets classes of degree `0 + q` or `(p + q) + r` be compared with classes of degree
`q` or `p + (q + r)`. -/
theorem mk_heq_mk {n n' : ℕ} (h : n = n') (χ : singularCocyclesB R X A n)
    (ψ : singularCocyclesB R X A n')
    (hχ : ∀ s, (χ : singularCochain X A n) s =
      (ψ : singularCochain X A n') (cast (congrArg (fun k =>
        (TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌) h) s)) :
    HEq (Submodule.Quotient.mk χ : singularCohomologyB R X A n)
      (Submodule.Quotient.mk ψ : singularCohomologyB R X A n') := by
  subst h
  have : χ = ψ := Subtype.ext (funext fun s => hχ s)
  rw [this]

/-- The unit on the right: if `u` is the `0`-cocycle with the value `1` on every singular
`0`-simplex, then `x ∪ [u] = x` for every class `x`. -/
theorem cup_one_right {p : ℕ} (x : singularCohomologyB R X R p) (u : singularCocyclesB R X R 0)
    (hu : ∀ v, (u : singularCochain X R 0) v = 1) :
    cupProductB (LinearMap.mul R R) x (Submodule.Quotient.mk u) = x := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  refine mk_cup_mk (LinearMap.mul R R) φ u φ ?_
  funext s
  have hu' : (u : singularCochain X R 0) = fun _ => 1 := funext hu
  rw [hu', cochainCup_const_right]
  simp

/-- The unit on the left: if `u` is the `0`-cocycle with the value `1` on every singular
`0`-simplex, then `[u] ∪ x` is `x`, as classes of degrees `0 + q` and `q`. -/
theorem one_cup_left {q : ℕ} (x : singularCohomologyB R X R q) (u : singularCocyclesB R X R 0)
    (hu : ∀ v, (u : singularCochain X R 0) v = 1) :
    HEq (cupProductB (LinearMap.mul R R) (Submodule.Quotient.mk u) x) x := by
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  refine mk_heq_mk (Nat.zero_add q) _ ψ fun s => ?_
  have hu' : (u : singularCochain X R 0) = fun _ => 1 := funext hu
  show cochainCup (LinearMap.mul R R) 0 q (u : singularCochain X R 0) ψ.1 s = _
  rw [hu', cochainCup_const_left]
  simp

/-- Associativity: `(x ∪ y) ∪ z` is `x ∪ (y ∪ z)`, as classes of degrees `(p + q) + r` and
`p + (q + r)`. -/
theorem cup_assoc {p q r : ℕ} (x : singularCohomologyB R X R p) (y : singularCohomologyB R X R q)
    (z : singularCohomologyB R X R r) :
    HEq (cupProductB (LinearMap.mul R R) (cupProductB (LinearMap.mul R R) x y) z)
      (cupProductB (LinearMap.mul R R) x (cupProductB (LinearMap.mul R R) y z)) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq y
  obtain ⟨χ, rfl⟩ := singularCohomologyB.exists_mk_eq z
  refine mk_heq_mk (Nat.add_assoc p q r) _ _ fun s => ?_
  exact cochainCup_assoc (LinearMap.mul R R) (LinearMap.mul R R) (LinearMap.mul R R)
    (LinearMap.mul R R) (fun a b c => mul_assoc a b c) p q r φ.1 ψ.1 χ.1 s

/-- Naturality: the pull-back along a continuous map `f` of a cup product is the cup product of
the pull-backs. -/
theorem map_cup {Y : Type u} [TopologicalSpace Y] (m : A →ₗ[R] B →ₗ[R] C) {p q : ℕ}
    (f : C(X, Y)) (x : singularCohomologyB R Y A p) (y : singularCohomologyB R Y B q) :
    singularCohomologyB.map R C (p + q) f (cupProductB m x y) =
      cupProductB m (singularCohomologyB.map R A p f x) (singularCohomologyB.map R B q f y) := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq y
  rfl

/-- The constants multiply as in the ring: if `ua`, `ub` and `uab` are the `0`-cocycles with the
constant values `a`, `b` and `a * b`, then `[ua] ∪ [ub] = [uab]`. -/
theorem const_cup_const (a b : R) (ua ub uab : singularCocyclesB R X R 0)
    (ha : ∀ v, (ua : singularCochain X R 0) v = a) (hb : ∀ v, (ub : singularCochain X R 0) v = b)
    (hab : ∀ v, (uab : singularCochain X R 0) v = a * b) :
    cupProductB (LinearMap.mul R R) (Submodule.Quotient.mk ua) (Submodule.Quotient.mk ub) =
      Submodule.Quotient.mk uab := by
  refine mk_cup_mk (LinearMap.mul R R) ua ub uab ?_
  funext s
  have hb' : (ub : singularCochain X R 0) = fun _ => b := funext hb
  rw [hb', cochainCup_const_right, hab, ha]
  simp

/-- Classes of degree one anticommute: `x ∪ y = -(y ∪ x)`. -/
theorem cup_anticomm_one (x y : singularCohomologyB R X R 1) :
    cupProductB (LinearMap.mul R R) x y = -cupProductB (LinearMap.mul R R) y x := by
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq x
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq y
  rw [eq_neg_iff_add_eq_zero]
  have h1 : cupProductB (LinearMap.mul R R) (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
      Submodule.Quotient.mk
        ⟨cochainCup (LinearMap.mul R R) 1 1 φ.1 ψ.1, cochainCup_mem_singularCocycles _ φ.2 ψ.2⟩ :=
    rfl
  have h2 : cupProductB (LinearMap.mul R R) (Submodule.Quotient.mk ψ) (Submodule.Quotient.mk φ) =
      Submodule.Quotient.mk
        ⟨cochainCup (LinearMap.mul R R) 1 1 ψ.1 φ.1, cochainCup_mem_singularCocycles _ ψ.2 φ.2⟩ :=
    rfl
  rw [h1, h2, ← singularCohomologyB.mk_add, singularCohomologyB.mk_eq_zero_iff]
  refine mem_singularCoboundaries_succ.2 ⟨fun e => -(φ.1 e * ψ.1 e), ?_⟩
  funext σ
  have hφ := congrFun (mem_singularCocycles.1 φ.2) σ
  have hψ := congrFun (mem_singularCocycles.1 ψ.2) σ
  rw [singularCoboundary_apply, Fin.sum_univ_three] at hφ hψ
  rw [singularCoboundary_apply, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    even_two, Even.neg_pow, one_pow, Pi.zero_apply] at hφ hψ
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul,
    even_two, Even.neg_pow, one_pow, Submodule.coe_add, Pi.add_apply,
    TorusCup.cochainCup_one_one_apply, LinearMap.mul_apply']
  linear_combination (-(ψ.1 ((TopCat.toSSet.obj (TopCat.of X)).δ 1 σ))) * hφ -
    ((φ.1 ((TopCat.toSSet.obj (TopCat.of X)).δ 0 σ)) +
      (φ.1 ((TopCat.toSSet.obj (TopCat.of X)).δ 2 σ))) * hψ

end General

section Torus

/-- On the torus `ℝ/ℤ × ℝ/ℤ` there are two integral classes of degree one whose cup product has
infinite order in `H²`: no non-zero multiple of it vanishes. -/
theorem exists_cup_torus_infinite_order :
    ∃ a b : singularCohomologyB ℤ (UnitAddCircle × UnitAddCircle) ℤ 1,
      ∀ k : ℤ, k ≠ 0 → k • cupProductB (LinearMap.mul ℤ ℤ) a b ≠ 0 := by
  refine ⟨Submodule.Quotient.mk ⟨TorusCup.windCochainOne, TorusCup.windCochainOne_mem⟩,
    Submodule.Quotient.mk ⟨TorusCup.windCochainTwo, TorusCup.windCochainTwo_mem⟩, fun k hk h => ?_⟩
  have h1 : cupProductB (LinearMap.mul ℤ ℤ)
      (Submodule.Quotient.mk ⟨TorusCup.windCochainOne, TorusCup.windCochainOne_mem⟩ :
        singularCohomologyB ℤ (UnitAddCircle × UnitAddCircle) ℤ 1)
      (Submodule.Quotient.mk ⟨TorusCup.windCochainTwo, TorusCup.windCochainTwo_mem⟩ :
        singularCohomologyB ℤ (UnitAddCircle × UnitAddCircle) ℤ 1) =
      Submodule.Quotient.mk
        ⟨cochainCup (LinearMap.mul ℤ ℤ) 1 1 TorusCup.windCochainOne TorusCup.windCochainTwo,
          cochainCup_mem_singularCocycles _ TorusCup.windCochainOne_mem
            TorusCup.windCochainTwo_mem⟩ :=
    rfl
  rw [h1, ← singularCohomologyB.mk_zsmul, singularCohomologyB.mk_eq_zero_iff] at h
  exact TorusCup.smul_cup_notMem_singularCoboundaries k hk h

/-- The sign of the cup product: let `a` and `b` be the classes on the torus that count the turns
in the first and in the second direction.  Every cocycle in the class `a ∪ b` takes the value `1` on
the unit square, that is, on its triangle below the diagonal minus the one above. -/
theorem cup_torus_unitSquare (χ : singularCocyclesB ℤ TorusCup.Torus ℤ (1 + 1))
    (h : cupProductB (LinearMap.mul ℤ ℤ)
      (Submodule.Quotient.mk ⟨TorusCup.windCochainOne, TorusCup.windCochainOne_mem⟩ :
        singularCohomologyB ℤ TorusCup.Torus ℤ 1)
      (Submodule.Quotient.mk ⟨TorusCup.windCochainTwo, TorusCup.windCochainTwo_mem⟩ :
        singularCohomologyB ℤ TorusCup.Torus ℤ 1) = Submodule.Quotient.mk χ) :
    χ.1 (SingularSimplex.tri TorusCup.cover (0, 0) (1, 0) (1, 1)) -
      χ.1 (SingularSimplex.tri TorusCup.cover (0, 0) (0, 1) (1, 1)) = 1 :=
  ComplementaryLemmas.TorusCupValue.sub_eq_one_of_mk_eq h.symm

/-- The cup product is not commutative: on the torus there are two integral classes `a`, `b` of
degree one with `a ∪ b ≠ b ∪ a`. -/
theorem exists_cup_torus_ne_comm :
    ∃ a b : singularCohomologyB ℤ (UnitAddCircle × UnitAddCircle) ℤ 1,
      cupProductB (LinearMap.mul ℤ ℤ) a b ≠ cupProductB (LinearMap.mul ℤ ℤ) b a := by
  obtain ⟨a, b, hab⟩ := exists_cup_torus_infinite_order
  refine ⟨a, b, fun h => hab 2 (by norm_num) ?_⟩
  have h2 := cup_anticomm_one a b
  rw [← h] at h2
  rw [two_zsmul]
  exact eq_neg_iff_add_eq_zero.1 h2

open SingularSimplex TorusCup in
/-- The value of a product, with its sign.  Let `a` and `b` be the classes of the winding numbers
of the torus in the first and in the second direction.  The unit square with its usual orientation
is the lower triangle `(0, 0), (1, 0), (1, 1)` minus the upper one `(0, 0), (0, 1), (1, 1)`, and
every cocycle in the class `a ∪ b` takes the value `1` on it. -/
theorem cup_torus_square (χ : singularCocyclesB ℤ Torus ℤ (1 + 1))
    (hχ : cupProductB (LinearMap.mul ℤ ℤ)
        (Submodule.Quotient.mk ⟨windCochainOne, windCochainOne_mem⟩ :
          singularCohomologyB ℤ Torus ℤ 1)
        (Submodule.Quotient.mk ⟨windCochainTwo, windCochainTwo_mem⟩ :
          singularCohomologyB ℤ Torus ℤ 1) =
      Submodule.Quotient.mk χ) :
    χ.1 (tri cover (0, 0) (1, 0) (1, 1)) - χ.1 (tri cover (0, 0) (0, 1) (1, 1)) = 1 :=
  cup_torus_unitSquare χ hχ

end Torus

end AlgebraicTopology.CupProductSanity
