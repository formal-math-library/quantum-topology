/-
Unipotent symplectic changes of the residual fields.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.Degree
import Canon.Lemmas.FieldTheory.BVBFV.GaugeChange
import Canon.Lemmas.FieldTheory.BVBFV.LinearFunctions
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Unipotent symplectic changes are exact

Let `U = 1 + N`, `N ∘ N = 0`, preserve the odd symplectic form of the residual fields.  The
derivation `D` by `N` is the commutator of the Laplacian with the product by a quadratic function
`h` of degree `-1`, as the trace of `N` is zero.  Substituting `U` is `exp D`, and `D` commutes
with the master operator `Q = c₁ Δ + c₂ L` when the vector field `L` of the boundary fields does
not touch residual fields.  So for `Q G = 0` the difference `c₁ (G ∘ U - G)` is `Q` of
`∑ Dᵏ (h G) / (k + 1)!`.

## Main results

* `BVBFV.exists_master_eq_comap_sub`: the difference is exact.
-/

open Module

universe u w

noncomputable section

namespace BVBFV

variable {V : ℤ → Type u} [∀ g, AddCommGroup (V g)] [∀ g, Module ℝ (V g)]
  {b : ∀ g h, V g →ₗ[ℝ] V h →ₗ[ℝ] ℝ} {B : GradedSpace.{u}} {R : Type w} [CommRing R] [Algebra ℝ R]

/-- The substitution of linear maps in the residual fields, the identity on the parameters. -/
def residualSubst (B : GradedSpace.{u}) {V' : ℤ → Type u} [∀ g, AddCommGroup (V' g)]
    [∀ g, Module ℝ (V' g)] (F : ∀ g, V g →ₗ[ℝ] V' g) :
    GradedMap ((GradedSpace.ofDegrees V).prod B) ((GradedSpace.ofDegrees V').prod B) 0 where
  components
    | Sum.inl g => [⟨Sum.inl g, F g.down⟩]
    | Sum.inr i => [⟨Sum.inr i, LinearMap.id (R := ℝ) (M := B.space i)⟩]
  degree_eq
    | Sum.inl _, _, hc => by obtain rfl := List.mem_singleton.1 hc; exact (add_zero _).symm
    | Sum.inr _, _, hc => by obtain rfl := List.mem_singleton.1 hc; exact (add_zero _).symm

/-- The linear vector field `N` of degree zero of the residual fields. -/
def residualField (B : GradedSpace.{u}) (N : ∀ g, V g →ₗ[ℝ] V g) :
    GradedMap ((GradedSpace.ofDegrees V).prod B) ((GradedSpace.ofDegrees V).prod B) 0 where
  components
    | Sum.inl g => [⟨Sum.inl g, N g.down⟩]
    | Sum.inr _ => []
  degree_eq
    | Sum.inl _, _, hc => by obtain rfl := List.mem_singleton.1 hc; exact (add_zero _).symm
    | Sum.inr _, _, hc => by simp at hc

/-- A derivation as a linear map. -/
def derivationHom {W : GradedSpace.{u}} {s : ℤ} (M : GradedMap W W s) :
    (List W.Point → R) →ₗ[R] (List W.Point → R) where
  toFun := derivation M
  map_add' := derivation_add M
  map_smul' c f := derivation_smul M c f

variable {N : ∀ g, V g →ₗ[ℝ] V g}

omit [Algebra ℝ R] in
/-- The derivative along a residual vector of the derivation by `N`. -/
theorem insertion_derivation_residualField {g : ℤ} (v : V g)
    (f : List ((GradedSpace.ofDegrees V).prod B).Point → R) :
    insertion (leftPoint B v) (derivation (residualField B N) f) =
      insertion (leftPoint B (N g v)) f +
        derivation (residualField B N) (insertion (leftPoint B v) f) := by
  funext l
  show derivation (residualField B N) f (leftPoint B v :: l) = _
  rw [derivation_cons, koszulSign_zero_left, one_mul]
  rw [show (residualField B N).apply (leftPoint B v) = [leftPoint B (N g v)] from rfl,
    List.map_singleton, List.sum_singleton]
  rfl

/-- The vector field `N` does not move parameters. -/
theorem apply_residualField_right (x : ((GradedSpace.ofDegrees V).prod B).Point) (i : B.Index)
    (hx : x.1 = Sum.inr i) : (residualField B N).apply x = [] := by
  obtain ⟨j, v⟩ := x
  obtain rfl : j = Sum.inr i := hx
  rfl

omit [Algebra ℝ R] in
/-- The derivative along an entry which `N` does not move commutes with the derivation by `N`. -/
theorem insertion_derivation_of_apply_eq_nil {x : ((GradedSpace.ofDegrees V).prod B).Point}
    (hx : (residualField B N).apply x = [])
    (f : List ((GradedSpace.ofDegrees V).prod B).Point → R) :
    insertion x (derivation (residualField B N) f) =
      derivation (residualField B N) (insertion x f) := by
  funext l
  show derivation (residualField B N) f (x :: l) = _
  rw [derivation_cons, koszulSign_zero_left, one_mul, hx]
  simp

omit [Algebra ℝ R] in
/-- The same for the powers of the derivation by `N`. -/
theorem insertion_iterate_derivation_of_apply_eq_nil
    {x : ((GradedSpace.ofDegrees V).prod B).Point} (hx : (residualField B N).apply x = [])
    (f : List ((GradedSpace.ofDegrees V).prod B).Point → R) (m : ℕ) :
    insertion x ((derivationHom (residualField B N))^[m] f) =
      (derivationHom (residualField B N))^[m] (insertion x f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact insertion_derivation_of_apply_eq_nil hx _

/-- A formal functional vanishes on a list starting with a zero vector. -/
theorem insertion_leftPoint_zero {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) (g : ℤ) :
    insertion (leftPoint B (0 : V g)) f = 0 :=
  (isLinearMap_insertion hf g).map_zero

/-- Powers of the derivation by `N` keep formal functionals. -/
theorem iterate_derivation_mem {W : GradedSpace.{u}} {s : ℤ} (M : GradedMap W W s) (k : ℕ)
    {f : List W.Point → R} (hf : f ∈ formalFunctionals W R) :
    (derivationHom M)^[k] f ∈ formalFunctionals W R := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact ih (derivation_mem M hf)

/-- The derivative of a power of the derivation by a square-zero `N`. -/
theorem insertion_iterate_derivation (hN : ∀ g v, N g (N g v) = 0) {g : ℤ} (v : V g)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) (k : ℕ) :
    insertion (leftPoint B v) ((derivationHom (residualField B N))^[k + 1] f) =
      (derivationHom (residualField B N))^[k + 1] (insertion (leftPoint B v) f) +
        (k + 1 : R) • (derivationHom (residualField B N))^[k]
          (insertion (leftPoint B (N g v)) f) := by
  set T := derivationHom (R := R) (residualField B N)
  have hswap : ∀ (w : V g) (p : List ((GradedSpace.ofDegrees V).prod B).Point → R),
      insertion (leftPoint B w) (T p) = insertion (leftPoint B (N g w)) p +
        T (insertion (leftPoint B w) p) :=
    fun w p => insertion_derivation_residualField w p
  have hN' : ∀ m, insertion (leftPoint B (N g v)) (T^[m] f) =
      T^[m] (insertion (leftPoint B (N g v)) f) := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', hswap, hN,
        insertion_leftPoint_zero (iterate_derivation_mem _ m hf), zero_add, ih,
        ← Function.iterate_succ_apply' T]
  induction k with
  | zero =>
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id, Nat.cast_zero, one_smul]
    rw [hswap, add_comm]
  | succ k ih =>
    rw [Function.iterate_succ_apply' T, hswap, hN', ih, map_add, map_smul,
      ← Function.iterate_succ_apply' T, ← Function.iterate_succ_apply' T]
    push_cast
    module

/-- Powers of the derivation by a square-zero `N` higher than the length of a list vanish on
it. -/
theorem iterate_derivation_apply_of_lt (hN : ∀ g v, N g (N g v) = 0)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R)
    (l : List ((GradedSpace.ofDegrees V).prod B).Point) {k : ℕ} (hk : l.length < k) :
    (derivationHom (residualField B N))^[k] f l = 0 := by
  induction l generalizing f k with
  | nil =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    rw [Function.iterate_succ_apply']
    rfl
  | cons x l ih =>
    simp only [List.length_cons] at hk
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
    obtain ⟨i | i, v⟩ := x
    · obtain ⟨g⟩ : ULift.{u} ℤ := i
      change V g at v
      show insertion (leftPoint B v) ((derivationHom (residualField B N))^[k + 1] f) l = 0
      rw [insertion_iterate_derivation hN v hf]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ih (insertion_mem hf _) (show l.length < k + 1 by omega),
        ih (insertion_mem hf _) (show l.length < k by omega), mul_zero, add_zero]
    · exact (congrFun (insertion_iterate_derivation_of_apply_eq_nil
        (apply_residualField_right _ i rfl) f (k + 1)) l).trans
        (ih (insertion_mem hf _) (by omega))

/-- **The substitution of `1 + N` is the exponential of the derivation by `N`.** -/
theorem comap_residualSubst_apply (hN : ∀ g v, N g (N g v) = 0)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R)
    (l : List ((GradedSpace.ofDegrees V).prod B).Point) {M : ℕ} (hM : l.length < M) :
    comap (residualSubst B fun g => LinearMap.id + N g) f l = ∑ k ∈ Finset.range M,
      algebraMap ℝ R (k.factorial : ℝ)⁻¹ * (derivationHom (residualField B N))^[k] f l := by
  induction l generalizing f M with
  | nil =>
    rw [comap_nil, Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hM) fun k _ hk => by
      rw [iterate_derivation_apply_of_lt hN hf [] (Nat.pos_of_ne_zero hk), mul_zero]]
    simp
  | cons x l ih =>
    simp only [List.length_cons] at hM
    obtain ⟨M, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    obtain ⟨i | i, v⟩ := x
    · obtain ⟨g⟩ : ULift.{u} ℤ := i
      change V g at v
      have hins : ∀ y : V g, insertion (leftPoint B y) f ∈
          formalFunctionals ((GradedSpace.ofDegrees V).prod B) R := fun y => insertion_mem hf _
      have hC : comap (residualSubst B fun g => LinearMap.id + N g) f (leftPoint B v :: l) =
          comap (residualSubst B fun g => LinearMap.id + N g) (insertion (leftPoint B v) f) l +
            comap (residualSubst B fun g => LinearMap.id + N g)
              (insertion (leftPoint B (N g v)) f) l := by
        rw [comap_cons, show (residualSubst B fun g => LinearMap.id + N g).apply (leftPoint B v) =
          [leftPoint B (v + N g v)] from rfl, List.map_singleton, List.sum_singleton,
          (isLinearMap_insertion hf g).map_add, comap_add, Pi.add_apply]
      refine hC.trans ?_
      rw [ih (hins v) (show l.length < M + 1 by omega), ih (hins (N g v)) (show l.length < M by
          omega), Finset.sum_range_succ' _ M, Finset.sum_range_succ' _ M]
      have hk : ∀ k : ℕ, algebraMap ℝ R ((k + 1).factorial : ℝ)⁻¹ *
          (derivationHom (residualField B N))^[k + 1] f (leftPoint B v :: l) =
            algebraMap ℝ R ((k + 1).factorial : ℝ)⁻¹ *
                (derivationHom (residualField B N))^[k + 1] (insertion (leftPoint B v) f) l +
              algebraMap ℝ R (k.factorial : ℝ)⁻¹ *
                (derivationHom (residualField B N))^[k] (insertion (leftPoint B (N g v)) f) l := by
        intro k
        have h := congrFun (insertion_iterate_derivation (R := R) hN v hf k) l
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
        rw [show (derivationHom (residualField B N))^[k + 1] f (leftPoint B v :: l) = _ from h,
          mul_add, ← mul_assoc (algebraMap ℝ R _) (k + 1 : R),
          show (k + 1 : R) = algebraMap ℝ R (k + 1 : ℝ) by simp, ← map_mul]
        congr 3
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      show _ = (∑ k ∈ Finset.range M, algebraMap ℝ R ((k + 1).factorial : ℝ)⁻¹ *
        (derivationHom (residualField B N))^[k + 1] f (leftPoint B v :: l)) + _
      rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_add_distrib]
      simp only [Function.iterate_zero, id, insertion, leftPoint]
      ring
    · rw [comap_cons]
      refine (add_zero _).trans ((ih (insertion_mem hf _) (show l.length < M + 1 by omega)).trans ?_)
      refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
      exact (congrFun (insertion_iterate_derivation_of_apply_eq_nil
        (apply_residualField_right _ i rfl) f k) l).symm

omit [Algebra ℝ R] in
/-- The derivation by `N` commutes with a vector field of the parameters. -/
theorem derivation_residualField_comm
    {L : GradedMap ((GradedSpace.ofDegrees V).prod B) ((GradedSpace.ofDegrees V).prod B) (-1)}
    (hL : ∀ y, ∀ z ∈ L.apply y, ∃ i, z.1 = Sum.inr i)
    (hL0 : ∀ g (v : V g), L.apply (leftPoint B v) = [])
    (f : List ((GradedSpace.ofDegrees V).prod B).Point → R) :
    derivation L (derivation (residualField B N) f) =
      derivation (residualField B N) (derivation L f) := by
  funext l
  induction l generalizing f with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨i | i, v⟩ := x
    · obtain ⟨g⟩ : ULift.{u} ℤ := i
      change V g at v
      have hins : ∀ (w : V g) (p : List ((GradedSpace.ofDegrees V).prod B).Point → R),
          insertion (leftPoint B w) (derivation L p) =
            koszulSign R (-1) g • derivation L (insertion (leftPoint B w) p) := fun w p =>
        funext fun m => by
          show derivation L p (leftPoint B w :: m) = _
          rw [derivation_cons, hL0]
          simp only [List.map_nil, List.sum_nil, zero_add]
          rfl
      show insertion (leftPoint B v) (derivation L (derivation (residualField B N) f)) l =
        insertion (leftPoint B v) (derivation (residualField B N) (derivation L f)) l
      rw [hins, insertion_derivation_residualField, insertion_derivation_residualField, hins, hins,
        derivation_add, derivation_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ih]
      ring
    · set x : ((GradedSpace.ofDegrees V).prod B).Point := ⟨Sum.inr i, v⟩
      have hx : (residualField B N).apply x = [] := apply_residualField_right x i rfl
      have hsum : ((L.apply x).map fun y => derivation (residualField B N) f (y :: l)).sum =
          derivation (residualField B N)
            (fun m => ((L.apply x).map fun y => f (y :: m)).sum) l := by
        refine (congrArg List.sum (List.map_congr_left fun y hy => ?_)).trans
          (derivation_sum_map_insertion (residualField B N) f (L.apply x) l).symm
        obtain ⟨j, hj⟩ := hL _ y hy
        exact congrFun (insertion_derivation_of_apply_eq_nil (apply_residualField_right y j hj) f) l
      have hins : insertion x (derivation L f) =
          (fun m => ((L.apply x).map fun y => f (y :: m)).sum) +
            koszulSign R (-1) (((GradedSpace.ofDegrees V).prod B).degree x.1) •
              derivation L (insertion x f) := funext fun m => derivation_cons L f x m
      show derivation L _ (x :: l) = insertion x (derivation _ (derivation L f)) l
      rw [derivation_cons, hsum, insertion_derivation_of_apply_eq_nil hx,
        insertion_derivation_of_apply_eq_nil hx, hins, ih, derivation_add, derivation_smul]
      rfl

/-! ### The Laplacian -/

/-- A square-zero map which with the identity preserves the form is skew. -/
theorem pairing_skew (hN : ∀ g v, N g (N g v) = 0)
    (hU : ∀ g h v w, b g h (v + N g v) (w + N h w) = b g h v w) (g h : ℤ) (v : V g) (w : V h) :
    b g h (N g v) w + b g h v (N h w) = 0 := by
  have h1 : ∀ w, b g h (N g v) w + b g h v (N h w) + b g h (N g v) (N h w) = 0 := fun w => by
    have := hU g h v w
    simp only [map_add, LinearMap.add_apply] at this
    linear_combination this
  have h2 := h1 (N h w)
  rw [hN, map_zero, map_zero, add_zero, add_zero] at h2
  simpa [h2] using h1 w

namespace IsOddSymplectic

/-- A vector of the conjugate degree in the dual vectors of a basis. -/
theorem sum_pairing_smul_dualVector (hb : IsOddSymplectic b) {g : ℤ} {ι : Type*} [Fintype ι]
    (e : Basis ι ℝ (V g)) (x : V (-1 - g)) :
    ∑ i, b g (-1 - g) (e i) x • dualVector b g (e.coord i) = x := by
  refine (hb.sum_coord_smul_dualVector e ((b g (-1 - g)).flip x)).trans ?_
  refine sub_eq_zero.1 (hb.eq_zero_of_pairing (g := g) (by ring) fun v => ?_)
  rw [map_sub, hb.pairing_dualVector, LinearMap.flip_apply, sub_self]

/-- A square-zero map has trace zero, in the dual bases. -/
theorem sum_pairing_eq_zero (hb : IsOddSymplectic b) (hN : ∀ g v, N g (N g v) = 0) {g : ℤ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (e : Basis ι ℝ (V g)) :
    ∑ i, b (-1 - g) g (dualVector b g (e.coord i)) (N g (e i)) = 0 := by
  have := hb.1 g
  have hnil : IsNilpotent (N g) := ⟨2, by rw [pow_two]; exact LinearMap.ext (hN g)⟩
  have h0 : LinearMap.trace ℝ (V g) (N g) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  rw [LinearMap.trace_eq_matrix_trace ℝ e] at h0
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h0
  rw [hb.2.2.2.1, hb.pairing_dualVector, Matrix.diag_apply, LinearMap.toMatrix_apply,
    Basis.coord_apply]

end IsOddSymplectic

/-- The derivation by a skew `N` commutes with the Laplacian. -/
theorem laplacian_derivation_residualField (hb : IsOddSymplectic b)
    (hs : ∀ g h v w, b g h (N g v) w + b g h v (N h w) = 0)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) :
    laplacian b (derivation (residualField B N) f) =
      derivation (residualField B N) (laplacian b f) := by
  classical
  have : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  set T := derivationHom (R := R) (residualField B N)
  set D2 : ∀ g, V g → V (-1 - g) → List ((GradedSpace.ofDegrees V).prod B).Point → R :=
    fun g v w => insertion (leftPoint B v) (insertion (leftPoint B w) f)
  rw [laplacian_eq_sum hb subset_rfl, laplacian_eq_sum hb subset_rfl]
  show _ = T _
  rw [map_smul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
  simp only [finsum_eq_sum_of_fintype, map_sum]
  set e := Basis.ofVectorSpace ℝ (V g)
  set d := fun i => dualVector b g (e.coord i)
  have hterm : ∀ i, insertion (leftPoint B (e i))
      (insertion (leftPoint B (d i)) (derivation (residualField B N) f)) =
      D2 g (e i) (N _ (d i)) + D2 g (N g (e i)) (d i) + T (D2 g (e i) (d i)) := fun i => by
    rw [insertion_derivation_residualField, show insertion (leftPoint B (e i))
      (insertion (leftPoint B (N _ (d i))) f + derivation (residualField B N)
        (insertion (leftPoint B (d i)) f)) = D2 g (e i) (N _ (d i)) +
      insertion (leftPoint B (e i)) (derivation (residualField B N)
        (insertion (leftPoint B (d i)) f)) from rfl,
      insertion_derivation_residualField, ← add_assoc]
    rfl
  have hexp1 : ∀ i, D2 g (N g (e i)) (d i) =
      ∑ j, algebraMap ℝ R (b g (-1 - g) (N g (e i)) (d j)) • D2 g (e j) (d i) := fun i => by
    conv_lhs => rw [← hb.sum_pairing_smul e (N g (e i))]
    exact insertion_leftPoint_sum (isLinearMap_insertion (insertion_mem hf _) g) _ _ _
  have hexp2 : ∀ i, D2 g (e i) (N _ (d i)) =
      ∑ j, algebraMap ℝ R (b g (-1 - g) (e j) (N _ (d i))) • D2 g (e i) (d j) := fun i => by
    have h := insertion_leftPoint_sum (B := B) (isLinearMap_insertion hf (-1 - g)) Finset.univ
      (fun j => b g (-1 - g) (e j) (N _ (d i))) d
    rw [hb.sum_pairing_smul_dualVector e] at h
    funext l
    show insertion (leftPoint B (N _ (d i))) f (leftPoint B (e i) :: l) = _
    rw [h, Finset.sum_apply, Finset.sum_apply]
    rfl
  rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_congr rfl fun i _ => hexp1 i, Finset.sum_congr rfl fun i _ => hexp2 i,
    Finset.sum_comm (f := fun i j => algebraMap ℝ R (b g (-1 - g) (e j) (N _ (d i))) •
      D2 g (e i) (d j)),
    ← Finset.sum_add_distrib, Finset.sum_eq_zero fun i _ => ?_, zero_add]
  rw [← Finset.sum_add_distrib, Finset.sum_eq_zero fun j _ => ?_]
  rw [← add_smul, ← map_add, add_comm, hs, map_zero, zero_smul]

/-- The Laplacian and the vector field commute with powers of the derivation by `N`. -/
theorem masterHom_iterate_derivation
    {L : GradedMap ((GradedSpace.ofDegrees V).prod B) ((GradedSpace.ofDegrees V).prod B) (-1)}
    (hb : IsOddSymplectic b) (hs : ∀ g h v w, b g h (N g v) w + b g h v (N h w) = 0)
    (hL : ∀ y, ∀ z ∈ L.apply y, ∃ i, z.1 = Sum.inr i)
    (hL0 : ∀ g (v : V g), L.apply (leftPoint B v) = []) (c₁ c₂ : R) (k : ℕ)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) :
    masterHom hb L c₁ c₂ ((derivationHom (residualField B N))^[k] f) =
      (derivationHom (residualField B N))^[k] (masterHom hb L c₁ c₂ f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    set p := (derivationHom (residualField B N))^[k] f
    show c₁ • laplacian b (derivation (residualField B N) p) +
        c₂ • derivation L (derivation (residualField B N) p) =
      derivation (residualField B N) (c₁ • laplacian b p + c₂ • derivation L p)
    rw [laplacian_derivation_residualField hb hs (iterate_derivation_mem _ k hf),
      derivation_residualField_comm hL hL0, derivation_add, derivation_smul, derivation_smul]

/-! ### The Hamiltonian of a change -/

/-- The quadratic function of degree `-1` whose vector field is `N`. -/
def changeHamiltonian (hb : IsOddSymplectic b) (B : GradedSpace.{u})
    (N : ∀ g, V g →ₗ[ℝ] V g) : List ((GradedSpace.ofDegrees V).prod B).Point → R :=
  ∑ g ∈ hb.2.1.toFinset, ∑ᶠ i : Basis.ofVectorSpaceIndex ℝ (V g),
    (algebraMap ℝ R 2⁻¹ * koszulSign R g g) •
      mul (pairingFunctional b B (N g (Basis.ofVectorSpace ℝ (V g) i)))
        (pairingFunctional b B (dualVector b g ((Basis.ofVectorSpace ℝ (V g)).coord i)))

/-- The Hamiltonian is a formal functional. -/
theorem changeHamiltonian_mem (hb : IsOddSymplectic b) :
    changeHamiltonian (R := R) hb B N ∈
      formalFunctionals ((GradedSpace.ofDegrees V).prod B) R := by
  have : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  refine Submodule.sum_mem _ fun g _ => ?_
  rw [finsum_eq_sum_of_fintype]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (mul_mem (pairingFunctional_mem _) (pairingFunctional_mem _))

/-- The derivation by `N` as a sum of products of linear functions and derivatives. -/
theorem derivation_residualField_eq_sum (hb : IsOddSymplectic b) (s : Finset ℤ) {κ : ℤ → Type u}
    [∀ g, Fintype (κ g)] (p q : ℤ → ℤ) (hpq : ∀ g, q g + p g = -1) (a : ∀ g, κ g → V (p g))
    (z : ∀ g, κ g → V (q g)) (t : R)
    (h : ∀ {f : List ((GradedSpace.ofDegrees V).prod B).Point → R},
      f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R → ∀ (k : ℤ) (y : V k),
        ∑ g ∈ s, ∑ j, algebraMap ℝ R (b (q g) k (z g j) y) • insertion (leftPoint B (a g j)) f =
          t • insertion (leftPoint B (N k y)) f)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) :
    ∑ g ∈ s, ∑ j, mul (pairingFunctional b B (z g j)) (insertion (leftPoint B (a g j)) f) =
      t • derivation (residualField B N) f := by
  funext l
  induction l generalizing f with
  | nil => simp [pairingFunctional]
  | cons x l ih =>
    have hstep : ∀ g j, insertion x
        (mul (pairingFunctional b B (z g j)) (insertion (leftPoint B (a g j)) f)) =
          mul (insertion x (pairingFunctional b B (z g j))) (insertion (leftPoint B (a g j)) f) +
            mul (pairingFunctional b B (z g j))
              (insertion (leftPoint B (a g j)) (insertion x f)) := fun g j => funext fun m => by
      show mul _ _ (x :: m) = _
      rw [mul_cons, twist_pairingFunctional hb, smul_mul',
        insertion_insertion_comm hf (leftPoint B (a g j)) x, mul_smul', smul_smul,
        show -1 - q g = p g by have := hpq g; omega,
        show ((GradedSpace.ofDegrees V).prod B).degree (leftPoint B (a g j)).1 = p g from rfl,
        koszulSign_comm (((GradedSpace.ofDegrees V).prod B).degree x.1),
        koszulSign_mul_self, one_smul]
      rfl
    show insertion x
        (∑ g ∈ s, ∑ j, mul (pairingFunctional b B (z g j)) (insertion (leftPoint B (a g j)) f)) l =
      insertion x (t • derivation (residualField B N) f) l
    have hsum : insertion x
        (∑ g ∈ s, ∑ j, mul (pairingFunctional b B (z g j)) (insertion (leftPoint B (a g j)) f)) =
        (∑ g ∈ s, ∑ j, mul (insertion x (pairingFunctional b B (z g j)))
          (insertion (leftPoint B (a g j)) f)) +
        ∑ g ∈ s, ∑ j, mul (pairingFunctional b B (z g j))
          (insertion (leftPoint B (a g j)) (insertion x f)) := by
      funext m
      simp only [Pi.add_apply, Finset.sum_apply, insertion, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ =>
        congrFun (hstep g j) m
    rw [hsum, Pi.add_apply, ih (insertion_mem hf x)]
    obtain ⟨i | i, v⟩ := x
    · obtain ⟨k⟩ : ULift.{u} ℤ := i
      change V k at v
      show _ = insertion (leftPoint B v) _ l
      have hz : (∑ g ∈ s, ∑ j, mul (insertion (leftPoint B v) (pairingFunctional b B (z g j)))
          (insertion (leftPoint B (a g j)) f)) = t • insertion (leftPoint B (N k v)) f := by
        refine Eq.trans ?_ (h hf k v)
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun j _ => ?_
        rw [insertion_pairingFunctional, smul_mul', one_mul']
      rw [show insertion (leftPoint B v) (t • derivation (residualField B N) f) =
        t • insertion (leftPoint B v) (derivation (residualField B N) f) from rfl,
        insertion_derivation_residualField, smul_add, Pi.add_apply]
      exact congrArg (· + _) (congrFun hz l)
    · have hz : ∀ g j, insertion  ⟨Sum.inr i, v⟩
          (pairingFunctional (R := R) b B (z g j)) = 0 := fun g j => by
        funext m
        rcases m with _ | ⟨y, m⟩ <;> rfl
      rw [show insertion  ⟨Sum.inr i, v⟩ (t • derivation (residualField B N) f) =
        t • insertion  ⟨Sum.inr i, v⟩ (derivation (residualField B N) f) from rfl,
        insertion_derivation_of_apply_eq_nil (apply_residualField_right _ i rfl)]
      simp [hz]

omit [Algebra ℝ R] in
/-- The sign of a linear function. -/
theorem koszulSign_one_neg_one_sub (g : ℤ) :
    koszulSign R 1 (-1 - g) = -koszulSign R g g := by
  have h : (1 * (-1 - g)).negOnePow = -(g * g).negOnePow := by
    rw [one_mul, ← Int.negOnePow_succ, Int.negOnePow_eq_iff,
      show -1 - g - (g * g + 1) = -(g * (g + 1) + 2) by ring]
    exact ((Int.even_mul_succ_self g).add even_two).neg
  rw [koszulSign, koszulSign, h]
  simp

/-- **The commutator of the Laplacian with the Hamiltonian is the derivation by `N`.** -/
theorem laplacian_changeHamiltonian_mul (hb : IsOddSymplectic b) (hN : ∀ g v, N g (N g v) = 0)
    (hs : ∀ g h v w, b g h (N g v) w + b g h v (N h w) = 0)
    {f : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hf : f ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) :
    laplacian b (mul (changeHamiltonian hb B N) f) +
      mul (changeHamiltonian hb B N) (laplacian b f) = derivation (residualField B N) f := by
  classical
  have : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  set S := hb.2.1.toFinset
  have hS : ∀ {g : ℤ}, g ∉ S → ∀ v : V g, v = 0 := fun {g} hg v => by
    have : Subsingleton (V g) := not_nontrivial_iff_subsingleton.1 fun hn =>
      hg (hb.2.1.mem_toFinset.2 hn)
    exact Subsingleton.elim _ _
  set e := fun g => Basis.ofVectorSpace ℝ (V g)
  set d := fun g i => dualVector b g ((e g).coord i)
  set Δ : (List ((GradedSpace.ofDegrees V).prod B).Point → R) →ₗ[R]
      (List ((GradedSpace.ofDegrees V).prod B).Point → R) :=
    { toFun := laplacian b, map_add' := laplacian_add hb, map_smul' := laplacian_smul hb }
  set Za := fun g i => pairingFunctional (R := R) b B (N g (e g i))
  set Zc := fun g i => pairingFunctional (R := R) b B (d g i)
  set Da := fun g i => insertion (leftPoint B (N g (e g i))) f
  set Dc := fun g i => insertion (leftPoint B (d g i)) f
  have hlin : ∀ {p}, p ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R →
      ∀ g, IsLinearMap ℝ fun v : V g => insertion (leftPoint B v) p :=
    fun hp g => isLinearMap_insertion hp g
  -- one pair of coordinates
  have hterm : ∀ g i, laplacian b (mul (mul (Za g i) (Zc g i)) f) +
      mul (mul (Za g i) (Zc g i)) (laplacian b f) =
        algebraMap ℝ R (b (-1 - g) g (d g i) (N g (e g i))) • f +
          koszulSign R g g • (mul (Zc g i) (Da g i) - mul (Za g i) (Dc g i)) := fun g i => by
    have h1 : insertion (leftPoint B (N g (e g i))) (mul (Zc g i) f) =
        algebraMap ℝ R (b (-1 - g) g (d g i) (N g (e g i))) • f +
          koszulSign R g g • mul (Zc g i) (Da g i) := funext fun m => by
      show mul (Zc g i) f (leftPoint B (N g (e g i)) :: m) = _
      rw [mul_cons, insertion_pairingFunctional, smul_mul', one_mul', twist_pairingFunctional hb,
        smul_mul', show -1 - (-1 - g) = g by ring]
      rfl
    have hσ : koszulSign R 1 (-1 - (-1 - g)) = koszulSign R g g := by
      rw [show -1 - (-1 - g) = g by ring, ← neg_neg (koszulSign R g g),
        ← koszulSign_one_neg_one_sub, show -1 - g = g + (-1 - 2 * g) by ring,
        koszulSign_add_right, show koszulSign R 1 (-1 - 2 * g) = -1 by
          rw [koszulSign, one_mul, Int.negOnePow_odd _ ⟨-1 - g, by ring⟩]; simp]
      ring
    rw [mul_assoc', mul_assoc',
      laplacian_pairingFunctional_mul hb _ (hlin (mul_mem (pairingFunctional_mem _) hf)), h1,
      laplacian_pairingFunctional_mul hb _ (hlin hf), koszulSign_one_neg_one_sub, hσ, mul_add',
      mul_smul', smul_add, smul_smul, neg_mul, koszulSign_mul_self, smul_sub]
    module
  have hh : changeHamiltonian hb B N = ∑ g ∈ S, ∑ i,
      (algebraMap ℝ R 2⁻¹ * koszulSign R g g) • mul (Za g i) (Zc g i) :=
    Finset.sum_congr rfl fun g _ => finsum_eq_sum_of_fintype _
  have hmul : ∀ p, mul (changeHamiltonian hb B N) p = ∑ g ∈ S, ∑ i,
      (algebraMap ℝ R 2⁻¹ * koszulSign R g g) • mul (mul (Za g i) (Zc g i)) p := fun p => by
    let ψ : (List ((GradedSpace.ofDegrees V).prod B).Point → R) →+
        (List ((GradedSpace.ofDegrees V).prod B).Point → R) :=
      { toFun := fun h => mul h p, map_zero' := zero_mul' p, map_add' := fun h k => add_mul' h k p }
    show ψ _ = _
    rw [hh, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => smul_mul' _ _ _
  -- the two expansions of the derivation
  have hC : ∑ g ∈ S, ∑ i, mul (Zc g i) (Da g i) =
      (1 : R) • derivation (residualField B N) f := by
    refine derivation_residualField_eq_sum hb S (fun g => g) (fun g => -1 - g)
      (fun g => by ring) (fun g i => N g (e g i)) d 1 (fun {p} hp k y => ?_) hf
    by_cases hk : k ∈ S
    · rw [Finset.sum_eq_single_of_mem k hk fun g _ hg => Finset.sum_eq_zero fun i _ => by
        rw [hb.2.2.1 _ _ (show -1 - g + k ≠ -1 by omega)]
        simp, one_smul]
      rw [Finset.sum_congr rfl fun i _ => by rw [hb.2.2.2.1 (-1 - k) k],
        ← insertion_leftPoint_sum (hlin hp k)]
      refine congrArg (fun w => insertion (leftPoint B w) p) ?_
      conv_rhs => rw [← hb.sum_pairing_smul (e k) y, map_sum]
      simp only [map_smul]
      rfl
    · simp [hS hk y, insertion_leftPoint_zero hp]
  have hA : ∑ g ∈ S, ∑ i, mul (Za g i) (Dc g i) =
      (-1 : R) • derivation (residualField B N) f := by
    refine derivation_residualField_eq_sum hb S (fun g => -1 - g) (fun g => g)
      (fun g => by ring) d (fun g i => N g (e g i)) (-1) (fun {p} hp k y => ?_) hf
    have key : ∀ g, g + k = -1 →
        ∑ i, algebraMap ℝ R (b g k (N g (e g i)) y) • insertion (leftPoint B (d g i)) p =
          (-1 : R) • insertion (leftPoint B (N k y)) p := fun g hg => by
      rw [← hb.leftPoint_dualVector_pairing B hg (N k y),
        ← hb.sum_coord_smul_dualVector (e g) (b k g (N k y)),
        insertion_leftPoint_sum (hlin hp _), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
      congr 1
      rw [neg_one_mul, ← map_neg, hb.2.2.2.1 k g]
      exact congrArg _ (eq_neg_of_add_eq_zero_left (hs g k (e g i) y))
    by_cases hk : -1 - k ∈ S
    · rw [Finset.sum_eq_single_of_mem (-1 - k) hk fun g _ hg => Finset.sum_eq_zero fun i _ => by
        rw [hb.2.2.1 _ _ (show g + k ≠ -1 by omega)]
        simp]
      exact key _ (by ring)
    · have hy : y = 0 := hb.eq_zero_of_pairing (g := -1 - k) (by ring) fun v => by simp [hS hk v]
      simp [hy, insertion_leftPoint_zero hp]
  have htr : ∀ g, ∑ i, algebraMap ℝ R (b (-1 - g) g (d g i) (N g (e g i))) = 0 := fun g => by
    rw [← map_sum, hb.sum_pairing_eq_zero hN, map_zero]
  show Δ (mul _ f) + _ = _
  rw [hmul, hmul]
  simp only [map_sum, map_smul, ← Finset.sum_add_distrib, ← smul_add,
    show ∀ g i, Δ (mul (mul (Za g i) (Zc g i)) f) = laplacian b (mul (mul (Za g i) (Zc g i)) f)
      from fun _ _ => rfl, hterm]
  simp only [smul_add, smul_smul, mul_assoc (algebraMap ℝ R 2⁻¹), koszulSign_mul_self, mul_one,
    Finset.sum_add_distrib]
  rw [Finset.sum_eq_zero fun g _ => by
    rw [← Finset.sum_smul, ← Finset.mul_sum, ← Finset.mul_sum, htr, mul_zero, mul_zero, zero_smul],
    zero_add]
  simp only [← Finset.smul_sum, Finset.sum_sub_distrib]
  rw [hC, hA, one_smul, neg_one_smul, sub_neg_eq_add, ← two_smul R, smul_smul,
    show algebraMap ℝ R 2⁻¹ * 2 = 1 by
      rw [show (2 : R) = algebraMap ℝ R 2 from (map_ofNat _ 2).symm, ← map_mul]
      norm_num, one_smul]

/-- The Hamiltonian has degree `-1`. -/
theorem hasDegree_changeHamiltonian (hb : IsOddSymplectic b) :
    HasDegree (-1) (changeHamiltonian (R := R) hb B N) := by
  have : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  have hZ : ∀ (g : ℤ) (x : V g), HasDegree (-1 - g) (pairingFunctional (R := R) b B x) :=
    fun g x => hasDegree_pairingFunctional hb x
  intro l hl
  rw [changeHamiltonian, Finset.sum_apply]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [finsum_eq_sum_of_fintype, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Pi.smul_apply, (hZ g _).mul (hZ (-1 - g) _) l (by omega), smul_zero]

/-- The sum of `Dᵏ (h G) / (k + 1)!` over all `k` up to the length of the list, where `D` is the
derivation by `N` and `h` its Hamiltonian. If `N ∘ N = 0`, the later terms vanish on the list, and
this is the whole series (`BVBFV.changeSeries_apply`); for other `N` it may break off too early. -/
def changeSeries (hb : IsOddSymplectic b) (N : ∀ g, V g →ₗ[ℝ] V g)
    (G : List ((GradedSpace.ofDegrees V).prod B).Point → R) :
    List ((GradedSpace.ofDegrees V).prod B).Point → R := fun l =>
  ∑ k ∈ Finset.range (l.length + 1), algebraMap ℝ R ((k + 1).factorial : ℝ)⁻¹ *
    (derivationHom (residualField B N))^[k] (mul (changeHamiltonian hb B N) G) l

/-- On bounded lists the series is a fixed finite sum. -/
theorem changeSeries_apply (hb : IsOddSymplectic b) (hN : ∀ g v, N g (N g v) = 0)
    {G : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hG : G ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R)
    (l : List ((GradedSpace.ofDegrees V).prod B).Point) {M : ℕ} (hM : l.length < M) :
    changeSeries hb N G l = (∑ k ∈ Finset.range M, algebraMap ℝ R ((k + 1).factorial : ℝ)⁻¹ •
      (derivationHom (residualField B N))^[k] (mul (changeHamiltonian hb B N) G)) l := by
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_subset (Finset.range_mono (show l.length + 1 ≤ M by omega)) fun k _ hk => by
    rw [iterate_derivation_apply_of_lt hN (mul_mem (changeHamiltonian_mem hb) hG) l
      (by simp only [Finset.mem_range] at hk; omega), mul_zero]

/-- The series is a formal functional. -/
theorem changeSeries_mem (hb : IsOddSymplectic b) (hN : ∀ g v, N g (N g v) = 0)
    {G : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hG : G ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R) :
    changeSeries hb N G ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R := by
  have hsum : ∀ M, (∑ k ∈ Finset.range M, algebraMap ℝ R ((k + 1).factorial : ℝ)⁻¹ •
      (derivationHom (residualField B N))^[k] (mul (changeHamiltonian hb B N) G)) ∈
      formalFunctionals ((GradedSpace.ofDegrees V).prod B) R := fun M =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (iterate_derivation_mem _ k (mul_mem (changeHamiltonian_mem hb) hG))
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · have e : ∀ a, changeSeries hb N G (pre ++ a :: post) = _ := fun a =>
      changeSeries_apply hb hN hG _ (M := pre.length + post.length + 2)
        (by simp only [List.length_append, List.length_cons]; omega)
    rw [e, e, e]
    exact (hsum _).1 pre post i v v'
  · have e : ∀ a, changeSeries hb N G (pre ++ a :: post) = _ := fun a =>
      changeSeries_apply hb hN hG _ (M := pre.length + post.length + 2)
        (by simp only [List.length_append, List.length_cons]; omega)
    rw [e, e]
    exact (hsum _).2.1 pre post i c v
  · have e : ∀ a a', changeSeries hb N G (pre ++ a :: a' :: post) = _ := fun a a' =>
      changeSeries_apply hb hN hG _ (M := pre.length + post.length + 3)
        (by simp only [List.length_append, List.length_cons]; omega)
    rw [e, e]
    exact (hsum _).2.2 pre post x y

/-- The series lowers the degree by one. -/
theorem hasDegree_changeSeries (hb : IsOddSymplectic b)
    {G : List ((GradedSpace.ofDegrees V).prod B).Point → R} {m : ℤ} (hG : HasDegree m G) :
    HasDegree (m - 1) (changeSeries hb N G) := fun l hl => by
  refine Finset.sum_eq_zero fun k _ => ?_
  have : ∀ j, HasDegree (m - 1)
      ((derivationHom (residualField B N))^[j] (mul (changeHamiltonian (R := R) hb B N) G)) := by
    intro j
    induction j with
    | zero =>
      simpa [sub_eq_neg_add] using (hasDegree_changeHamiltonian hb).mul hG
    | succ j ih =>
      rw [Function.iterate_succ_apply', ← sub_zero (m - 1)]
      exact hasDegree_derivation (residualField B N) ih
  rw [this k l hl, mul_zero]

/-- The vector field of the parameters kills the Hamiltonian. -/
theorem derivation_changeHamiltonian (hb : IsOddSymplectic b)
    {L : GradedMap ((GradedSpace.ofDegrees V).prod B) ((GradedSpace.ofDegrees V).prod B) (-1)}
    (hL : ∀ y, ∀ z ∈ L.apply y, ∃ i, z.1 = Sum.inr i) :
    derivation L (changeHamiltonian (R := R) hb B N) = 0 := by
  have : ∀ g, FiniteDimensional ℝ (V g) := hb.1
  show derivationHom L _ = 0
  rw [changeHamiltonian, map_sum]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [finsum_eq_sum_of_fintype, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul]
  show _ • derivation L _ = 0
  rw [derivation_mul, derivation_pairingFunctional hL, derivation_pairingFunctional hL,
    zero_mul', mul_zero', add_zero, smul_zero]

/-- **Unipotent symplectic changes are exact**: for a solution `G` of `Q G = 0` the difference
`c₁ (G ∘ (1 + N) - G)` is `Q` of the series of the change. -/
theorem master_changeSeries
    {L : GradedMap ((GradedSpace.ofDegrees V).prod B) ((GradedSpace.ofDegrees V).prod B) (-1)}
    {c₁ c₂ : R} (hb : IsOddSymplectic b) (hN : ∀ g v, N g (N g v) = 0)
    (hU : ∀ g h v w, b g h (v + N g v) (w + N h w) = b g h v w)
    (hL : ∀ y, ∀ z ∈ L.apply y, ∃ i, z.1 = Sum.inr i)
    (hL0 : ∀ g (v : V g), L.apply (leftPoint B v) = [])
    {G : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hG : G ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R)
    (hQ : c₁ • laplacian b G + c₂ • derivation L G = 0) :
    c₁ • laplacian b (changeSeries hb N G) + c₂ • derivation L (changeSeries hb N G) =
      c₁ • (comap (residualSubst B fun g => LinearMap.id + N g) G - G) := by
  have hs : ∀ g h v w, b g h (N g v) w + b g h v (N h w) = 0 := pairing_skew hN hU
  set h := changeHamiltonian (R := R) hb B N
  set T := derivationHom (R := R) (residualField B N)
  -- the first step
  have hQh : masterHom hb L c₁ c₂ (mul h G) = c₁ • T G := by
    have h1 := laplacian_changeHamiltonian_mul hb hN hs hG
    show c₁ • laplacian b (mul h G) + c₂ • derivation L (mul h G) = _
    rw [eq_sub_of_add_eq h1, derivation_mul, derivation_changeHamiltonian hb hL, zero_mul',
      zero_add, twist_of_hasDegree (hasDegree_changeHamiltonian hb), smul_mul',
      show koszulSign R (-1) (-1) = -1 by simp [koszulSign], neg_one_smul, smul_neg, smul_sub,
      ← sub_eq_add_neg, ← mul_smul', ← mul_smul', sub_sub, ← mul_add', hQ, mul_zero', sub_zero]
    rfl
  funext l
  set M := l.length + 3
  rw [master_congr l fun m hm => changeSeries_apply hb hN hG m (show m.length < M by omega)]
  show masterHom hb L c₁ c₂ _ l = _
  rw [map_sum, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply,
    comap_residualSubst_apply hN hG l (show l.length < M + 1 by omega), Finset.sum_range_succ' _ M]
  simp only [Function.iterate_zero, id, Nat.factorial_zero, Nat.cast_one, inv_one, map_one,
    one_mul, add_sub_cancel_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, masterHom_iterate_derivation hb hs hL hL0 c₁ c₂ k
    (mul_mem (changeHamiltonian_mem hb) hG), hQh,
    Function.iterate_succ_apply T k G]
  have hlin : ∀ (j : ℕ) (c : R) (p : List ((GradedSpace.ofDegrees V).prod B).Point → R),
      T^[j] (c • p) = c • T^[j] p := fun j c p => by
    induction j generalizing p with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply, map_smul, ih, Function.iterate_succ_apply]
  rw [hlin]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **Unipotent symplectic changes are exact**, with a primitive of one degree less. -/
theorem exists_master_eq_comap_sub
    {L : GradedMap ((GradedSpace.ofDegrees V).prod B) ((GradedSpace.ofDegrees V).prod B) (-1)}
    {c₁ c₂ : R} (hb : IsOddSymplectic b) (hN : ∀ g v, N g (N g v) = 0)
    (hU : ∀ g h v w, b g h (v + N g v) (w + N h w) = b g h v w)
    (hL : ∀ y, ∀ z ∈ L.apply y, ∃ i, z.1 = Sum.inr i)
    (hL0 : ∀ g (v : V g), L.apply (leftPoint B v) = [])
    {G : List ((GradedSpace.ofDegrees V).prod B).Point → R}
    (hG : G ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R)
    (hQ : c₁ • laplacian b G + c₂ • derivation L G = 0) :
    ∃ χ ∈ formalFunctionals ((GradedSpace.ofDegrees V).prod B) R,
      (∀ m, HasDegree m G → HasDegree (m - 1) χ) ∧
      c₁ • laplacian b χ + c₂ • derivation L χ =
        c₁ • (comap (residualSubst B fun g => LinearMap.id + N g) G - G) :=
  ⟨_, changeSeries_mem hb hN hG, fun _ hm => hasDegree_changeSeries hb hm,
    master_changeSeries hb hN hU hL hL0 hG hQ⟩

end BVBFV
