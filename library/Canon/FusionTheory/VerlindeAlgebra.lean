/-
The Verlinde algebra of a fusion theory with antiparticles.
-/
import Mathlib.Algebra.Star.Module
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# The Verlinde algebra

A fusion theory with antiparticles has a finite set `M` of particle labels with a vacuum label, a
dual label `ā` for each label `a`, fusion multiplicities `N^c_{ab}` and quantum dimensions `d_a`.
Its Verlinde algebra (or fusion algebra) is the complex vector space with basis `e_a`, `a ∈ M`,
with the product `e_a e_b = ∑_c N^c_{ab} e_c`, the unit `e_1` and the conjugate-linear involution
`(e_a)† = e_ā`.

## Main definitions

* `FusionRuleData M`: the labels' data of a fusion theory with antiparticles, with its laws.
* `BasedStarAlgebra M`: a complex `*`-algebra with a basis indexed by `M`.
* `FusionRuleData.verlindeAlgebra`: the Verlinde algebra, as a `*`-algebra with the basis `e_a`.
-/

noncomputable section

universe u

/-- The data of a fusion theory with antiparticles on the finite set `M` of particle labels: the
vacuum label `one`, the dual label `dual a` of each label `a`, the fusion multiplicities
`N a b c = N^c_{ab}`, which are natural numbers, and the quantum dimensions `d a > 0`. The laws
are the unit law `N^c_{1b} = N^c_{b1} = δ_{bc}`, the associativity of fusion
`∑_e N^e_{ab} N^u_{ec} = ∑_f N^f_{bc} N^u_{af}`, the duality laws `dual (dual a) = a`,
`N^c_{āb} = N^b_{ac}` and `N^c_{ab} = N^{c̄}_{b̄ā}`, and the dimension law
`d_a d_b = ∑_c N^c_{ab} d_c`. No braiding is assumed, so `N^c_{ab}` and `N^c_{ba}` may differ.

See more: kitaev-anyons p.84 ; entries p.12845 -/
structure FusionRuleData (M : Type u) [Fintype M] [DecidableEq M] where
  /-- The vacuum label. -/
  one : M
  /-- The label of the antiparticle. -/
  dual : M → M
  /-- The fusion multiplicities: `N a b c` is the multiplicity `N^c_{ab}` of `c` in the fusion
  of `a` and `b`. -/
  N : M → M → M → ℕ
  /-- The quantum dimensions. -/
  d : M → ℝ
  d_pos : ∀ a, 0 < d a
  N_one_left : ∀ b c, N one b c = if b = c then 1 else 0
  N_one_right : ∀ b c, N b one c = if b = c then 1 else 0
  N_assoc : ∀ a b c u, ∑ e, N a b e * N e c u = ∑ f, N b c f * N a f u
  dual_dual : ∀ a, dual (dual a) = a
  N_dual_left : ∀ a b c, N (dual a) b c = N a c b
  N_dual : ∀ a b c, N a b c = N (dual b) (dual a) (dual c)
  d_mul : ∀ a b, d a * d b = ∑ c, N a b c * d c

/-- A based `*`-algebra on the labels `M`, with complex coefficients: a complex `*`-algebra
`carrier` with a basis `basis a`, `a ∈ M`, of the vector space, a label `one` and a map `dual` on
the labels, such that the unit of the algebra is the basis vector of `one`, the involution sends
the vector of `a` to that of `dual a`, the products of basis vectors have natural numbers as
coordinates, and the vector of `one` occurs in the product of those of `a` and `b` exactly when
`b = dual a`, and then once.

See more: standard textbooks
Convention: the based rings of Lusztig with scalars extended to `ℂ`, the anti-involution of the basis extended conjugate-linearly. -/
structure BasedStarAlgebra (M : Type u) where
  /-- The underlying complex vector space. -/
  carrier : Type u
  [ring : Ring carrier]
  [algebra : Algebra ℂ carrier]
  [starRing : StarRing carrier]
  [starModule : StarModule ℂ carrier]
  /-- The basis. -/
  basis : Module.Basis M ℂ carrier
  /-- The label whose basis vector is the unit. -/
  one : M
  /-- The map of labels that gives the involution on the basis. -/
  dual : M → M
  /-- The unit of the algebra is a basis vector. -/
  basis_one : basis one = 1
  /-- The involution permutes the basis. -/
  star_basis : ∀ a, star (basis a) = basis (dual a)
  /-- The structure constants are natural numbers. -/
  exists_natCast_repr_mul : ∀ a b c, ∃ n : ℕ, basis.repr (basis a * basis b) c = n
  /-- The unit occurs in a product of two basis vectors only for dual labels, and then once. -/
  repr_mul_one : ∀ a b, basis.repr (basis a * basis b) one = Finsupp.single (dual a) (1 : ℂ) b

namespace BasedStarAlgebra

variable {M : Type u} (A : BasedStarAlgebra M)

instance : Ring A.carrier := A.ring

instance : Algebra ℂ A.carrier := A.algebra

instance : StarRing A.carrier := A.starRing

instance : StarModule ℂ A.carrier := A.starModule

end BasedStarAlgebra

namespace FusionRuleData

variable {M : Type u} [Fintype M] [DecidableEq M]

/-- The complex vector space of the formal combinations `∑_a x_a e_a` of the particle labels of
a fusion theory: the functions `x : M → ℂ` of their coefficients. -/
def VerlindeSpace (_T : FusionRuleData M) : Type u :=
  M → ℂ

variable (T : FusionRuleData M)

instance : AddCommGroup T.VerlindeSpace :=
  inferInstanceAs (AddCommGroup (M → ℂ))

instance : Module ℂ T.VerlindeSpace :=
  inferInstanceAs (Module ℂ (M → ℂ))

/-- The fusion product: the bilinear product with `e_a e_b = ∑_c N^c_{ab} e_c`. -/
instance VerlindeSpace.instMul : Mul T.VerlindeSpace :=
  ⟨fun x y c => ∑ a, ∑ b, x a * y b * (T.N a b c : ℂ)⟩

/-- The unit `e_1`, the basis vector of the vacuum label. -/
instance VerlindeSpace.instOne : One T.VerlindeSpace :=
  ⟨Pi.single T.one 1⟩

/-- The conjugate-linear involution with `(e_a)† = e_ā`. -/
instance VerlindeSpace.instStar : Star T.VerlindeSpace :=
  ⟨fun x a => starRingEnd ℂ (x (T.dual a))⟩

variable {T}

theorem VerlindeSpace.mul_apply (x y : T.VerlindeSpace) (c : M) :
    (x * y) c = ∑ a, ∑ b, x a * y b * (T.N a b c : ℂ) :=
  rfl

theorem VerlindeSpace.one_apply (c : M) :
    (1 : T.VerlindeSpace) c = if c = T.one then 1 else 0 := by
  change (Pi.single T.one (1 : ℂ) : M → ℂ) c = _
  rw [Pi.single_apply]

theorem VerlindeSpace.star_apply (x : T.VerlindeSpace) (a : M) :
    star x a = starRingEnd ℂ (x (T.dual a)) :=
  rfl

theorem VerlindeSpace.add_apply (x y : T.VerlindeSpace) (c : M) : (x + y) c = x c + y c :=
  rfl

theorem VerlindeSpace.zero_apply (c : M) : (0 : T.VerlindeSpace) c = 0 :=
  rfl

theorem VerlindeSpace.smul_apply (r : ℂ) (x : T.VerlindeSpace) (c : M) : (r • x) c = r * x c :=
  rfl

/-- The vacuum is a left unit of the fusion product. -/
theorem VerlindeSpace.one_mul' (x : T.VerlindeSpace) : 1 * x = x := by
  funext c
  rw [VerlindeSpace.mul_apply, Finset.sum_eq_single T.one]
  · rw [Finset.sum_eq_single c]
    · rw [VerlindeSpace.one_apply, if_pos rfl, T.N_one_left, if_pos rfl, Nat.cast_one, one_mul,
        mul_one]
    · intro b _ hb
      rw [T.N_one_left, if_neg hb, Nat.cast_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ c) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [VerlindeSpace.one_apply, if_neg ha, zero_mul, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The vacuum is a right unit of the fusion product. -/
theorem VerlindeSpace.mul_one' (x : T.VerlindeSpace) : x * 1 = x := by
  funext c
  rw [VerlindeSpace.mul_apply, Finset.sum_eq_single c]
  · rw [Finset.sum_eq_single T.one]
    · rw [VerlindeSpace.one_apply, if_pos rfl, T.N_one_right, if_pos rfl, Nat.cast_one, mul_one,
        mul_one]
    · intro b _ hb
      rw [VerlindeSpace.one_apply, if_neg hb, mul_zero, zero_mul]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = T.one
    · rw [hb, T.N_one_right, if_neg ha, Nat.cast_zero, mul_zero]
    · rw [VerlindeSpace.one_apply, if_neg hb, mul_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- The fusion product is associative, by the associativity of fusion. -/
theorem VerlindeSpace.mul_assoc' (x y z : T.VerlindeSpace) : x * y * z = x * (y * z) := by
  funext u
  have key : ∀ a b c, ∑ e, x a * y b * (T.N a b e : ℂ) * z c * (T.N e c u : ℂ) =
      ∑ f, x a * (y b * z c * (T.N b c f : ℂ)) * (T.N a f u : ℂ) := by
    intro a b c
    have h := congrArg (Nat.cast : ℕ → ℂ) (T.N_assoc a b c u)
    push_cast at h
    calc ∑ e, x a * y b * (T.N a b e : ℂ) * z c * (T.N e c u : ℂ)
        = x a * y b * z c * ∑ e, (T.N a b e : ℂ) * (T.N e c u : ℂ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun e _ => by ring
      _ = x a * y b * z c * ∑ f, (T.N b c f : ℂ) * (T.N a f u : ℂ) := by rw [h]
      _ = ∑ f, x a * (y b * z c * (T.N b c f : ℂ)) * (T.N a f u : ℂ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun f _ => by ring
  calc (x * y * z) u
      = ∑ e, ∑ c, ∑ a, ∑ b, x a * y b * (T.N a b e : ℂ) * z c * (T.N e c u : ℂ) := by
        simp only [VerlindeSpace.mul_apply, Finset.sum_mul]
    _ = ∑ a, ∑ b, ∑ c, ∑ e, x a * y b * (T.N a b e : ℂ) * z c * (T.N e c u : ℂ) := by
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans ?_
        exact Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ c, ∑ f, x a * (y b * z c * (T.N b c f : ℂ)) * (T.N a f u : ℂ) :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => key a b c
    _ = ∑ a, ∑ f, ∑ b, ∑ c, x a * (y b * z c * (T.N b c f : ℂ)) * (T.N a f u : ℂ) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        refine (Finset.sum_congr rfl fun b _ => Finset.sum_comm).trans ?_
        exact Finset.sum_comm
    _ = (x * (y * z)) u := by
        simp only [VerlindeSpace.mul_apply, Finset.mul_sum, Finset.sum_mul]

theorem VerlindeSpace.mul_add' (x y z : T.VerlindeSpace) : x * (y + z) = x * y + x * z := by
  funext c
  simp only [VerlindeSpace.mul_apply, VerlindeSpace.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]

theorem VerlindeSpace.add_mul' (x y z : T.VerlindeSpace) : (x + y) * z = x * z + y * z := by
  funext c
  simp only [VerlindeSpace.mul_apply, VerlindeSpace.add_apply, add_mul, Finset.sum_add_distrib]

theorem VerlindeSpace.zero_mul' (x : T.VerlindeSpace) : 0 * x = 0 := by
  funext c
  simp only [VerlindeSpace.mul_apply, VerlindeSpace.zero_apply, zero_mul, Finset.sum_const_zero]

theorem VerlindeSpace.mul_zero' (x : T.VerlindeSpace) : x * 0 = 0 := by
  funext c
  simp only [VerlindeSpace.mul_apply, VerlindeSpace.zero_apply, mul_zero, zero_mul,
    Finset.sum_const_zero]

theorem VerlindeSpace.smul_mul' (r : ℂ) (x y : T.VerlindeSpace) : r • x * y = r • (x * y) := by
  funext c
  simp only [VerlindeSpace.mul_apply, VerlindeSpace.smul_apply, Finset.mul_sum, mul_assoc]

theorem VerlindeSpace.mul_smul' (r : ℂ) (x y : T.VerlindeSpace) : x * r • y = r • (x * y) := by
  funext c
  simp only [VerlindeSpace.mul_apply, VerlindeSpace.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem VerlindeSpace.star_star' (x : T.VerlindeSpace) : star (star x) = x := by
  funext a
  rw [VerlindeSpace.star_apply, VerlindeSpace.star_apply, T.dual_dual, starRingEnd_self_apply]

/-- The involution reverses the fusion product, by the law `N^c_{ab} = N^{c̄}_{b̄ā}`. -/
theorem VerlindeSpace.star_mul' (x y : T.VerlindeSpace) : star (x * y) = star y * star x := by
  funext c
  have hd : Function.Involutive T.dual := T.dual_dual
  simp only [VerlindeSpace.star_apply, VerlindeSpace.mul_apply, map_sum, map_mul, map_natCast]
  rw [Finset.sum_comm]
  refine Fintype.sum_equiv hd.toPerm _ _ fun b => ?_
  refine Fintype.sum_equiv hd.toPerm _ _ fun a => ?_
  rw [Function.Involutive.coe_toPerm, T.dual_dual, T.dual_dual, T.N_dual a b (T.dual c),
    T.dual_dual]
  ring

theorem VerlindeSpace.star_add' (x y : T.VerlindeSpace) : star (x + y) = star x + star y := by
  funext a
  simp only [VerlindeSpace.star_apply, VerlindeSpace.add_apply, map_add]

theorem VerlindeSpace.star_smul' (r : ℂ) (x : T.VerlindeSpace) :
    star (r • x) = star r • star x := by
  funext a
  simp only [VerlindeSpace.star_apply, VerlindeSpace.smul_apply, map_mul]
  rfl

variable (T)

instance : Ring T.VerlindeSpace :=
  { (inferInstance : AddCommGroup T.VerlindeSpace), (inferInstance : Mul T.VerlindeSpace),
    (inferInstance : One T.VerlindeSpace) with
    left_distrib := VerlindeSpace.mul_add'
    right_distrib := VerlindeSpace.add_mul'
    zero_mul := VerlindeSpace.zero_mul'
    mul_zero := VerlindeSpace.mul_zero'
    mul_assoc := VerlindeSpace.mul_assoc'
    one_mul := VerlindeSpace.one_mul'
    mul_one := VerlindeSpace.mul_one' }

instance : Algebra ℂ T.VerlindeSpace :=
  Algebra.ofModule VerlindeSpace.smul_mul' VerlindeSpace.mul_smul'

instance : StarRing T.VerlindeSpace :=
  { (inferInstance : Star T.VerlindeSpace) with
    star_involutive := VerlindeSpace.star_star'
    star_mul := VerlindeSpace.star_mul'
    star_add := VerlindeSpace.star_add' }

instance : StarModule ℂ T.VerlindeSpace :=
  ⟨VerlindeSpace.star_smul'⟩

/-- The basis `e_a` of the Verlinde algebra. -/
def VerlindeSpace.basis : Module.Basis M ℂ T.VerlindeSpace :=
  Pi.basisFun ℂ M

/-- The basis vector `e_a` is `1` at `a` and `0` elsewhere. -/
theorem VerlindeSpace.basis_apply (a c : M) :
    VerlindeSpace.basis T a c = if c = a then 1 else 0 := by
  change (Pi.basisFun ℂ M a : M → ℂ) c = _
  rw [Pi.basisFun_apply, Pi.single_apply]

/-- The coordinates of `e_a e_b` are the fusion multiplicities. -/
theorem VerlindeSpace.repr_basis_mul (a b c : M) :
    (VerlindeSpace.basis T).repr (VerlindeSpace.basis T a * VerlindeSpace.basis T b) c =
      (T.N a b c : ℂ) := by
  change (VerlindeSpace.basis T a * VerlindeSpace.basis T b) c = _
  rw [VerlindeSpace.mul_apply, Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp [VerlindeSpace.basis_apply]
  · intro x _ hx
    simp [VerlindeSpace.basis_apply, hx]
  · simp
  · intro x _ hx
    simp [VerlindeSpace.basis_apply, hx]
  · simp

/-- The Verlinde algebra (fusion algebra) `Ver` of a fusion theory with antiparticles: the
complex vector space with basis `e_a`, `a ∈ M`, with the bilinear product
`e_a e_b = ∑_c N^c_{ab} e_c`, for which it is an associative algebra with unit `e_1`, and with
the conjugate-linear involution `(e_a)† = e_ā`, for which it is a `*`-algebra.

See more: kitaev-anyons p.84
Convention: the vector space with basis `e_a` is the space of the coefficient functions `x : M → ℂ` of the combinations `∑_a x_a e_a`, so `e_a` is the function that is `1` at `a` and `0` elsewhere; the algebra, its involution and this basis are given together. -/
def verlindeAlgebra : BasedStarAlgebra M where
  carrier := T.VerlindeSpace
  basis := VerlindeSpace.basis T
  one := T.one
  dual := T.dual
  basis_one := funext fun c => by
    rw [VerlindeSpace.basis_apply, VerlindeSpace.one_apply]
  star_basis a := funext fun c => by
    rw [VerlindeSpace.star_apply, VerlindeSpace.basis_apply, VerlindeSpace.basis_apply]
    by_cases h : c = T.dual a
    · simp [h, T.dual_dual]
    · have h' : T.dual c ≠ a := fun e => h (by rw [← e, T.dual_dual])
      simp [h, h']
  exists_natCast_repr_mul a b c := ⟨T.N a b c, VerlindeSpace.repr_basis_mul T a b c⟩
  repr_mul_one a b := by
    refine (VerlindeSpace.repr_basis_mul T a b T.one).trans ?_
    have h := T.N_dual_left (T.dual a) b T.one
    rw [T.dual_dual, T.N_one_right] at h
    rw [h]
    by_cases e : T.dual a = b
    · rw [if_pos e, e, Finsupp.single_eq_same, Nat.cast_one]
    · rw [if_neg e, Finsupp.single_eq_of_ne (Ne.symm e), Nat.cast_zero]

end FusionRuleData
