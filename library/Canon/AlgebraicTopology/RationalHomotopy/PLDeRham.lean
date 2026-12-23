import Canon.AlgebraicTopology.RationalHomotopy.WeightGrading
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Colimit.Module
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TwoSidedIdeal.Basic

open scoped TensorProduct

universe u v w

/-- A projective system `(Ω_n)_{n ∈ ℕ}` of bigraded dg `R[Ω]`-algebras: each `A n` is internally
graded by bidegrees `(i, p)` (`i` the exterior degree, `p` the `t`-degree), graded-commutative
in `i`, with a differential of bidegree `(1, 0)` obeying the signed Leibniz rule and a central
element `Ω` of bidegree `(0, 1)` with `dΩ = 0`; transition algebra maps `A (n+1) → A n` preserve
all of it.

See more: Deligne, La conjecture de Weil II, (5.2.1.4) (p. 237).
Catalogue: rt-con-projective-limit-pl-de-rham-algebra. -/
structure BigradedDGAlgebraTower (R : Type u) [CommRing R] (A : ℕ → Type v) [∀ n, Ring (A n)]
    [∀ n, Algebra R (A n)] where
  /-- The bihomogeneous piece `Ω_n^{i,p}`. -/
  deg : ∀ n, ℕ × ℕ → Submodule R (A n)
  isInternal : ∀ n, DirectSum.IsInternal (deg n)
  one_mem : ∀ n, (1 : A n) ∈ deg n (0, 0)
  mul_mem : ∀ n {a b : ℕ × ℕ} {x y : A n}, x ∈ deg n a → y ∈ deg n b → x * y ∈ deg n (a + b)
  mul_comm' : ∀ n {a b : ℕ × ℕ} {x y : A n}, x ∈ deg n a → y ∈ deg n b →
    x * y = (-1 : R) ^ (a.1 * b.1) • (y * x)
  /-- The differential. -/
  d : ∀ n, A n →ₗ[R] A n
  d_mem : ∀ n {a : ℕ × ℕ} {x : A n}, x ∈ deg n a → d n x ∈ deg n (a.1 + 1, a.2)
  d_comp_d : ∀ n, d n ∘ₗ d n = 0
  d_mul : ∀ n {a : ℕ × ℕ} {x : A n} (y : A n), x ∈ deg n a →
    d n (x * y) = d n x * y + (-1 : R) ^ a.1 • (x * d n y)
  /-- The element `Ω`. -/
  omega : ∀ n, A n
  omega_mem : ∀ n, omega n ∈ deg n (0, 1)
  d_omega : ∀ n, d n (omega n) = 0
  /-- The transition map `Ω_{n+1} → Ω_n`. -/
  transition : ∀ n, A (n + 1) →ₐ[R] A n
  transition_deg : ∀ n {a : ℕ × ℕ} {x : A (n + 1)}, x ∈ deg (n + 1) a → transition n x ∈ deg n a
  transition_d : ∀ n (x : A (n + 1)), transition n (d (n + 1) x) = d n (transition n x)
  transition_omega : ∀ n, transition n (omega (n + 1)) = omega n

namespace BigradedDGAlgebraTower

variable {R : Type u} [CommRing R] {A : ℕ → Type v} [∀ n, Ring (A n)] [∀ n, Algebra R (A n)]
  (T : BigradedDGAlgebraTower R A)

/-- The bidegree-`a` piece `lim_n Ω_n^a` of the projective limit: compatible sequences
`(x_n)_n ∈ ∏_n A n` with every `x_n` bihomogeneous of bidegree `a`.

See more: Deligne, La conjecture de Weil II, (5.2.1.4) (p. 237).
Catalogue: rt-con-projective-limit-pl-de-rham-algebra. -/
def limitDeg (a : ℕ × ℕ) : Submodule R (∀ n, A n) where
  carrier := {x | ∀ n, T.transition n (x (n + 1)) = x n ∧ x n ∈ T.deg n a}
  add_mem' hx hy n :=
    ⟨by simp only [Pi.add_apply, map_add, (hx n).1, (hy n).1], add_mem (hx n).2 (hy n).2⟩
  zero_mem' n := ⟨by simp only [Pi.zero_apply, map_zero], zero_mem _⟩
  smul_mem' c x hx n :=
    ⟨by simp only [Pi.smul_apply, map_smul, (hx n).1], Submodule.smul_mem _ c (hx n).2⟩

/-- The bigraded projective limit `Ω(X, ℤ_ℓ) = ⊕_{a} lim_n Ω_n^a`, the sum inside `∏_n A n` of
the pieces `limitDeg a`, a subalgebra (the limit is taken bidegree by bidegree, not of the total
algebras).

See more: Deligne, La conjecture de Weil II, (5.2.1.4) (p. 237).
Catalogue: rt-con-projective-limit-pl-de-rham-algebra. -/
def projLimit : Subalgebra R (∀ n, A n) :=
  (⨆ a, T.limitDeg a).toSubalgebra
    (Submodule.mem_iSup_of_mem (0, 0) fun n =>
      ⟨by simp only [Pi.one_apply, map_one], T.one_mem n⟩) fun x y hx hy => by
      have key : (⨆ a, T.limitDeg a) * (⨆ a, T.limitDeg a) ≤ ⨆ a, T.limitDeg a := by
        rw [Submodule.iSup_mul]
        refine iSup_le fun a => ?_
        rw [Submodule.mul_iSup]
        refine iSup_le fun b => Submodule.mul_le.2 fun u hu v hv => ?_
        exact Submodule.mem_iSup_of_mem (a + b) fun n =>
          ⟨by simp only [Pi.mul_apply, map_mul, (hu n).1, (hv n).1], T.mul_mem n (hu n).2 (hv n).2⟩
      exact key (Submodule.mul_mem_mul hx hy)

/-- The differential of `Ω(X, ℤ_ℓ)`, acting levelwise on `∏_n A n`.

See more: Deligne, La conjecture de Weil II, (5.2.1.4) (p. 237).
Catalogue: rt-con-projective-limit-pl-de-rham-algebra. -/
def limitD : (∀ n, A n) →ₗ[R] ∀ n, A n :=
  LinearMap.pi fun n => T.d n ∘ₗ LinearMap.proj n

/-- The differential of `Ω(X, ℤ_ℓ)` as an endomorphism of `Ω(X, ℤ_ℓ)`: `limitD` preserves the
bigraded limit, raising the bidegree by `(1, 0)`.

See more: Deligne, La conjecture de Weil II, (5.2.1.4) (p. 237).
Catalogue: rt-con-projective-limit-pl-de-rham-algebra. -/
def projLimitD : T.projLimit →ₗ[R] T.projLimit where
  toFun x := ⟨T.limitD x.1, Submodule.iSup_induction _
    (motive := fun y => T.limitD y ∈ ⨆ a, T.limitDeg a) (show (x : ∀ n, A n) ∈ ⨆ a, T.limitDeg a
      from x.2) (fun a y hy => Submodule.mem_iSup_of_mem (a.1 + 1, a.2) fun n =>
        ⟨by simp only [limitD, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply,
          T.transition_d, (hy n).1], T.d_mem n (hy n).2⟩)
    (by rw [map_zero]; exact zero_mem _) fun y z hy hz => by rw [map_add]; exact add_mem hy hz⟩
  map_add' x y := Subtype.ext (map_add T.limitD x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul T.limitD c x.1)

/-- The element `Ω = (Ω_n)_n` of `Ω(X, ℤ_ℓ)`, of bidegree `(0, 1)`.

See more: Deligne, La conjecture de Weil II, (5.2.1.4) (p. 237).
Catalogue: rt-con-projective-limit-pl-de-rham-algebra. -/
def omegaLim : T.projLimit :=
  ⟨T.omega, Submodule.mem_iSup_of_mem (0, 1) fun n => ⟨T.transition_omega n, T.omega_mem n⟩⟩

/-- The `t`-degree-`p` part `⊕_i lim_n Ω_n^{i,p}` of `Ω(X, ℤ_ℓ)`, the homogeneous component `M_p`
of `Ω(X, ℤ_ℓ)` as a graded `ℤ_ℓ[Ω]`-module.

See more: Deligne, La conjecture de Weil II, (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
def weightPiece (p : ℕ) : Submodule R T.projLimit :=
  (⨆ i, T.limitDeg (i, p)).comap T.projLimit.val.toLinearMap

/-- Multiplication by `Ω` on `Ω(X, ℤ_ℓ)`.

See more: Deligne, La conjecture de Weil II, (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
def omegaMul : T.projLimit →ₗ[R] T.projLimit :=
  LinearMap.mulLeft R T.omegaLim

/-- Multiplication by `Ω` as a map `M_p → M_{p+1}` of `t`-degree pieces.

See more: Deligne, La conjecture de Weil II, (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
def omegaMulPiece (p : ℕ) : T.weightPiece p →ₗ[R] T.weightPiece (p + 1) :=
  T.omegaMul.restrict fun z hz => by
    show T.omega * (z : ∀ n, A n) ∈ ⨆ i, T.limitDeg (i, p + 1)
    refine Submodule.iSup_induction _ (motive := fun u => T.omega * u ∈ ⨆ i, T.limitDeg (i, p + 1))
      hz (fun i u hu => Submodule.mem_iSup_of_mem i fun n => ⟨?_, ?_⟩)
      (by rw [mul_zero]; exact zero_mem _) ?_
    · simp only [Pi.mul_apply, map_mul, (hu n).1, T.transition_omega]
    · simpa only [Pi.mul_apply, Prod.mk_add_mk, zero_add, add_comm 1 p] using
        T.mul_mem n (T.omega_mem n) (hu n).2
    · intro u v hu hv
      rw [mul_add]
      exact add_mem hu hv

end BigradedDGAlgebraTower

namespace Submodule

variable {K : Type u} {M : Type v} [CommRing K] [AddCommGroup M] [Module K M]

/-- For a grading `(M_p)_{p ∈ ℕ}` and an endomorphism `Ω` with `Ω(M_p) ⊆ M_{p+1}`, the transition
map `Ω^{q-p} : M_p → M_q` (`p ≤ q`) of the system `M_0 → M_1 → ⋯`.

See more: Deligne, La conjecture de Weil II, (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
def shiftMap (P : ℕ → Submodule K M) (t : M →ₗ[K] M) (ht : ∀ p, ∀ x ∈ P p, t x ∈ P (p + 1))
    (p q : ℕ) (h : p ≤ q) : P p →ₗ[K] P q :=
  (t ^ (q - p)).restrict fun x hx => by
    have key : ∀ k, (t ^ k) x ∈ P (p + k) := fun k => by
      induction k with
      | zero => simpa only [pow_zero, Module.End.one_apply, add_zero] using hx
      | succ k ih => rw [pow_succ', Module.End.mul_apply]; exact ht _ _ ih
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    simpa only [Nat.add_sub_cancel_left] using key k

/-- The maps `Ω^{q-p}` form a directed system: `Ω^0 = 1` and `Ω^{r-q} Ω^{q-p} = Ω^{r-p}`.

See more: Deligne, La conjecture de Weil II, (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
instance shiftMap.directedSystem (P : ℕ → Submodule K M) (t : M →ₗ[K] M)
    (ht : ∀ p, ∀ x ∈ P p, t x ∈ P (p + 1)) :
    DirectedSystem (fun p => ↥(P p)) fun i j h => shiftMap P t ht i j h where
  map_self _ x := Subtype.ext <| by
    show (t ^ (_ - _)) (x : M) = x
    rw [Nat.sub_self, pow_zero, Module.End.one_apply]
  map_map _ _ _ hij hjk x := Subtype.ext <| by
    show (t ^ (_ - _)) ((t ^ (_ - _)) (x : M)) = (t ^ (_ - _)) (x : M)
    rw [← Module.End.mul_apply, ← pow_add, Nat.sub_add_sub_cancel hjk hij]

/-- `lim_→ M`: the inductive limit of the homogeneous components `M_p` along multiplication by `Ω`.

See more: Deligne, La conjecture de Weil II, (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
abbrev shiftColimit (P : ℕ → Submodule K M) (t : M →ₗ[K] M)
    (ht : ∀ p, ∀ x ∈ P p, t x ∈ P (p + 1)) : Type v :=
  Module.DirectLimit (fun p => ↥(P p)) (shiftMap P t ht)

end Submodule

namespace BigradedDGAlgebraTower

variable {R : Type u} [CommRing R] {A : ℕ → Type v} [∀ n, Ring (A n)] [∀ n, Algebra R (A n)]
  (T : BigradedDGAlgebraTower R A) (K : Type w) [CommRing K] [Algebra R K]

/-- The `t`-degree-`p` component `M_p ⊗ K` of `Ω(X, ℤ_ℓ) ⊗ K` (`K = ℚ_ℓ`), inside
`K ⊗ Ω(X, ℤ_ℓ)`.

See more: Deligne, La conjecture de Weil II, (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
def rationalisedPiece (p : ℕ) : Submodule K (K ⊗[R] T.projLimit) :=
  LinearMap.range ((T.weightPiece p).subtype.baseChange K)

/-- `lim_→ (Ω(X, ℤ_ℓ) ⊗ ℚ_ℓ)` (for `R → K` equal to `ℤ_ℓ → ℚ_ℓ`): the colimit of the `t`-degree
components of `K ⊗ Ω(X, ℤ_ℓ)` along multiplication by `Ω`, the `K`-module underlying `A(X)`.

See more: Deligne, La conjecture de Weil II, (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
abbrev rationalisedColimit : Type _ :=
  Submodule.shiftColimit (T.rationalisedPiece K) (T.omegaMul.baseChange K) fun p x hx => by
    obtain ⟨y, rfl⟩ := hx
    refine ⟨(T.omegaMulPiece p).baseChange K y, ?_⟩
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← LinearMap.baseChange_comp,
      ← LinearMap.baseChange_comp]
    rfl

/-- The additive group of `lim_→ (Ω(X, ℤ_ℓ) ⊗ ℚ_ℓ)`.

See more: Deligne, La conjecture de Weil II, (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
noncomputable instance instAddCommGroupRationalisedColimit :
    AddCommGroup (T.rationalisedColimit K) :=
  Module.DirectLimit.addCommGroup (R := K) (fun p => ↥(T.rationalisedPiece K p)) _

/-- The `K`-module structure of `lim_→ (Ω(X, ℤ_ℓ) ⊗ ℚ_ℓ)`.

See more: Deligne, La conjecture de Weil II, (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
noncomputable instance instModuleRationalisedColimit : Module K (T.rationalisedColimit K) :=
  Module.DirectLimit.module (R := K) (fun p => ↥(T.rationalisedPiece K p)) _

/-- The two-sided ideal `(Ω - 1)` of `K ⊗ Ω(X, ℤ_ℓ)` generated by `1 ⊗ Ω - 1`; as `Ω` is central it
is `(1 ⊗ Ω - 1) · (K ⊗ Ω(X, ℤ_ℓ))`.

See more: Deligne, La conjecture de Weil II, (5.1.7); (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
def rationalisedIdeal : TwoSidedIdeal (K ⊗[R] T.projLimit) :=
  have hΩ : ∀ m : T.projLimit, T.omegaLim * m = m * T.omegaLim := fun m =>
    Subtype.ext <| funext fun n => by
      have hn : ∀ x : A n, T.omega n * x = x * T.omega n := fun x =>
        Submodule.iSup_induction _ (motive := fun x => T.omega n * x = x * T.omega n)
          (show x ∈ ⨆ a, T.deg n a from (T.isInternal n).submodule_iSup_eq_top ▸ Submodule.mem_top)
          (fun a y hy => by
            rw [T.mul_comm' n (T.omega_mem n) hy, zero_mul, pow_zero, one_smul])
          (by rw [mul_zero, zero_mul]) fun y z hy hz => by rw [mul_add, add_mul, hy, hz]
      exact hn _
  have hc : ∀ z : K ⊗[R] T.projLimit,
      ((1 : K) ⊗ₜ T.omegaLim - 1) * z = z * ((1 : K) ⊗ₜ T.omegaLim - 1) := fun z => by
    rw [sub_mul, mul_sub, one_mul, mul_one]
    congr 1
    induction z using TensorProduct.induction_on with
    | zero => rw [mul_zero, zero_mul]
    | tmul k m =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, hΩ]
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  TwoSidedIdeal.mk' {x | ∃ y, x = ((1 : K) ⊗ₜ T.omegaLim - 1) * y} ⟨0, (mul_zero _).symm⟩
    (fun ⟨y, hy⟩ ⟨y', hy'⟩ => ⟨y + y', by rw [hy, hy', mul_add]⟩)
    (fun ⟨y, hy⟩ => ⟨-y, by rw [hy]; exact (mul_neg ((1 : K) ⊗ₜ[R] T.omegaLim - 1) y).symm⟩)
    (fun {x _} ⟨y, hy⟩ => ⟨x * y, by rw [hy, ← mul_assoc, ← hc, mul_assoc]⟩)
    (fun {_ x} ⟨y, hy⟩ => ⟨y * x, by rw [hy, mul_assoc]⟩)

/-- The rationalised PL-de Rham algebra `A(X) = lim_→ (Ω(X, ℤ_ℓ) ⊗ ℚ_ℓ)` (for `R → K` equal to
`ℤ_ℓ → ℚ_ℓ`), as a `K`-algebra: the quotient of `K ⊗ Ω(X, ℤ_ℓ)` by `(Ω - 1)`, i.e. the fibre
`t = 1` of (5.1.7). Product and unit (the class of `1`) are those of the quotient ring; as a
`K`-module it is the colimit `rationalisedColimit` of the `t`-degree components along `Ω`.

See more: Deligne, La conjecture de Weil II, (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
abbrev rationalised : Type _ :=
  (T.rationalisedIdeal K).ringCon.Quotient

/-- The ring structure of `A(X)`: product and unit (the class of `1`) of the quotient ring.

See more: Deligne, La conjecture de Weil II, (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
noncomputable instance instRingRationalised : Ring (T.rationalised K) :=
  RingCon.instRingQuotient _

/-- The `K`-algebra structure of `A(X)`.

See more: Deligne, La conjecture de Weil II, (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
noncomputable instance instAlgebraRationalised : Algebra K (T.rationalised K) :=
  RingCon.instAlgebraQuotient _

/-- The quotient map `K ⊗ Ω(X, ℤ_ℓ) → A(X)`, a `K`-algebra map.

See more: Deligne, La conjecture de Weil II, (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
noncomputable def rationalisedMk : K ⊗[R] T.projLimit →ₐ[K] T.rationalised K :=
  RingCon.mkₐ K _

/-- The differential of `A(X)`, induced by `d` on `K ⊗ Ω(X, ℤ_ℓ)`: it preserves `(Ω - 1)` since
`dΩ = 0` and `Ω` has exterior degree `0`.

See more: Deligne, La conjecture de Weil II, (5.2.1.6)–(5.2.1.8) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
noncomputable def rationalisedD : T.rationalised K →ₗ[K] T.rationalised K where
  toFun := Quotient.lift (fun x => T.rationalisedMk K (T.projLimitD.baseChange K x)) fun x y h => by
    have hD : ∀ m : T.projLimit, T.projLimitD (T.omegaLim * m) = T.omegaLim * T.projLimitD m :=
      fun m => Subtype.ext <| funext fun n => by
        have := T.d_mul n (m.1 n) (T.omega_mem n)
        rw [T.d_omega, zero_mul, zero_add, pow_zero, one_smul] at this
        exact this
    have hc : ∀ z : K ⊗[R] T.projLimit, T.projLimitD.baseChange K
        (((1 : K) ⊗ₜ T.omegaLim - 1) * z) =
          ((1 : K) ⊗ₜ T.omegaLim - 1) * T.projLimitD.baseChange K z := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rw [mul_zero, map_zero, mul_zero]
      | tmul k m =>
        rw [sub_mul, sub_mul, one_mul, one_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          map_sub, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
          Algebra.TensorProduct.tmul_mul_tmul, one_mul, hD]
      | add z z' hz hz' => rw [mul_add, map_add, hz, hz', map_add, mul_add]
    obtain ⟨z, hz⟩ := h
    rw [← sub_eq_zero, ← map_sub, ← map_sub, hz, hc]
    exact (RingCon.eq _).2 ⟨T.projLimitD.baseChange K z, by rw [sub_zero]⟩
  map_add' := by
    rintro ⟨x⟩ ⟨y⟩
    exact map_add ((T.rationalisedMk K).toLinearMap ∘ₗ T.projLimitD.baseChange K) x y
  map_smul' := by
    rintro k ⟨x⟩
    exact map_smul ((T.rationalisedMk K).toLinearMap ∘ₗ T.projLimitD.baseChange K) k x

/-- The exterior-degree-`i` part `⊕_p lim_n Ω_n^{i,p} ⊗ ℚ_ℓ` of `A(X)`: the image of the
exterior-degree-`i` part of `K ⊗ Ω(X, ℤ_ℓ)` (the grading descends, `Ω - 1` having degree `0`).

See more: Deligne, La conjecture de Weil II, (5.2.1.6), (5.2.1.7) (p. 238).
Catalogue: rt-con-rationalised-pl-de-rham-algebra. -/
noncomputable def rationalisedDeg (i : ℕ) : Submodule K (T.rationalised K) :=
  (LinearMap.range (((⨆ p, T.limitDeg (i, p)).comap
    T.projLimit.val.toLinearMap).subtype.baseChange K)).map (T.rationalisedMk K).toLinearMap

end BigradedDGAlgebraTower
