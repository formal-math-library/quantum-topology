/-
Every Lie superalgebra over a ring that contains the rational numbers is a subspace of its
universal enveloping superalgebra.
-/
import Canon.Lemmas.Coxeter.SymmetricGroup
import Canon.Lemmas.LieSuper.Enveloping
import Canon.Lemmas.LieSuper.GradedTensor
import Canon.Lemmas.LieSuper.ParityOperator
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Lie superalgebras inside their enveloping superalgebras

A Lie superalgebra `L` generates its universal enveloping superalgebra. This file proves the other
half of the statement that `L` is a subspace of it: no element of `L` but zero becomes zero.

## Main results

* `ι_injective`: the canonical map from a Lie superalgebra to its universal enveloping superalgebra
  is injective, over every commutative ring that contains the rational numbers.

## Proof

It suffices to find multilinear maps `φ n` in `n` arguments of `L` with values in `L`, one for each
`n`, with `φ 1` the identity and
`φ (… x y …) = ± φ (… y x …) + φ (… [x, y] …)` for any two consecutive arguments, as the products
`x₁ ⋯ xₙ` of the enveloping algebra satisfy (`sequences`, `translate`). For a given `φ (n + 1)`,
the right-hand side is an affine involution of the multilinear maps in `n + 2` arguments
(`act`, `act_act`). By the Jacobi identity and the relations of `φ (n + 1)` these involutions
satisfy the relations of the symmetric group (`Rel.act_comm`, `Rel.act_braid`), so an affine action
of this finite group arises, and the mean value of an orbit is fixed by all of it (`exists_rel`).
-/

namespace Checks.LieSuper.EnvelopingInjective

open _root_.LieSuper

universe u v

variable {R : Type v} {L : Type u} [CommRing R] [AddCommGroup L] [Module R L]
  (g : LieSuperalgebraB R L)

section Operators

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Two linear maps on a super vector space are equal if they agree on homogeneous elements. -/
theorem ext_of_mem {f f' : L →ₗ[R] M} (h : ∀ i, ∀ x ∈ g.part i, f x = f' x) : f = f' := by
  ext x
  obtain ⟨a, ha, b, hb, rfl⟩ := UniversalEnveloping.exists_add_of_mem (g := g) x
  rw [map_add, map_add, h 0 a ha, h 1 b hb]

/-- The exchange of the two arguments of a bilinear map, with the sign of the exchange. -/
noncomputable def exchange : (L →ₗ[R] L →ₗ[R] M) →ₗ[R] L →ₗ[R] L →ₗ[R] M where
  toFun f := f.flip ∘ₗ (g.part 0).projection (g.part 1) g.isCompl +
    (f ∘ₗ parityOperator g.part g.isCompl).flip ∘ₗ (g.part 1).projection (g.part 0) g.isCompl.symm
  map_add' f f' := by
    ext x y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.flip_apply]
    abel
  map_smul' c f := by
    ext x y
    simp

/-- The exchange on homogeneous elements. -/
theorem exchange_apply (f : L →ₗ[R] L →ₗ[R] M) {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i)
    (hy : y ∈ g.part j) : exchange g f x y = (-1 : R) ^ (i.val * j.val) • f y x := by
  have key : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  rcases key i with rfl | rfl
  · simp [exchange, Submodule.projection_apply_of_mem_left _ hx,
      Submodule.projection_apply_of_mem_right _ hx]
  · simp [exchange, Submodule.projection_apply_of_mem_left _ hx,
      Submodule.projection_apply_of_mem_right _ hx, parityOperator_apply_of_mem _ _ hy,
      ZMod.val_one]

/-- The bilinear map that sends `x`, `y` to the value of a linear map at `[x, y]`. -/
noncomputable def contract : (L →ₗ[R] M) →ₗ[R] L →ₗ[R] L →ₗ[R] M where
  toFun f := g.bracket.compr₂ f
  map_add' f f' := by ext; simp
  map_smul' c f := by ext; simp

end Operators

variable (R L) in
/-- The multilinear maps in `n` arguments of `L` with values in `L`, one argument at a time,
together with their structure of a module. -/
noncomputable def Forms : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R L
  | n + 1 => ModuleCat.of R (L →ₗ[R] Forms n)

/-- A multilinear map in `n + 1` arguments is a linear map to those in `n` arguments. -/
noncomputable def curry (n : ℕ) : Forms R L (n + 1) ≃ₗ[R] L →ₗ[R] Forms R L n :=
  LinearEquiv.refl R (L →ₗ[R] Forms R L n)

/-- The multilinear map `f` with the element `x` as its first argument. -/
noncomputable def ap {n : ℕ} (f : Forms R L (n + 1)) (x : L) : Forms R L n :=
  curry n f x

/-- Two multilinear maps are equal if they are equal after each homogeneous first argument. -/
theorem ext_ap {n : ℕ} {f f' : Forms R L (n + 1)} (h : ∀ i, ∀ x ∈ g.part i, ap f x = ap f' x) :
    f = f' :=
  (curry n).injective (ext_of_mem g h)

/-- The exchange of two consecutive arguments of a multilinear map, with its sign. -/
noncomputable def swapAt : (n : ℕ) → Fin (n + 1) → Forms R L (n + 2) →ₗ[R] Forms R L (n + 2)
  | 0, _ => exchange g (M := Forms R L 0)
  | n + 1, k => Fin.cases (exchange g (M := Forms R L (n + 1)))
      (fun k => (curry (n + 2)).symm.toLinearMap ∘ₗ
        (swapAt n k).compRight R ∘ₗ (curry (n + 2)).toLinearMap) k

/-- The insertion of the bracket of two consecutive arguments into a multilinear map. -/
noncomputable def contractAt : (n : ℕ) → Fin (n + 1) → Forms R L (n + 1) →ₗ[R] Forms R L (n + 2)
  | 0, _ => contract g (M := Forms R L 0)
  | n + 1, k => Fin.cases (contract g (M := Forms R L (n + 1)))
      (fun k => (curry (n + 2)).symm.toLinearMap ∘ₗ
        (contractAt n k).compRight R ∘ₗ (curry (n + 1)).toLinearMap) k

/-- The value at a first argument is additive in the multilinear map. -/
theorem ap_add {n : ℕ} (f f' : Forms R L (n + 1)) (x : L) : ap (f + f') x = ap f x + ap f' x :=
  rfl

/-- The value of `c • f` at a first argument. -/
theorem ap_smul {n : ℕ} (c : R) (f : Forms R L (n + 1)) (x : L) : ap (c • f) x = c • ap f x :=
  rfl

/-- A multilinear map is additive in its first argument. -/
theorem ap_apply_add {n : ℕ} (f : Forms R L (n + 1)) (x y : L) : ap f (x + y) = ap f x + ap f y :=
  map_add (curry n f) x y

/-- A multilinear map at the negative of a first argument. -/
theorem ap_apply_neg {n : ℕ} (f : Forms R L (n + 1)) (x : L) : ap f (-x) = -ap f x :=
  map_neg (curry n f) x

/-- A multilinear map is homogeneous in its first argument. -/
theorem ap_apply_smul {n : ℕ} (f : Forms R L (n + 1)) (c : R) (x : L) :
    ap f (c • x) = c • ap f x :=
  map_smul (curry n f) c x

/-- The exchange of the first two arguments. -/
theorem ap_swapAt_zero {n : ℕ} (f : Forms R L (n + 2)) {i j : ZMod 2} {x y : L}
    (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    ap (ap (swapAt g n 0 f) x) y = (-1 : R) ^ (i.val * j.val) • ap (ap f y) x := by
  cases n <;> exact exchange_apply g _ hx hy

/-- The bracket of the first two arguments. -/
theorem ap_contractAt_zero {n : ℕ} (c : Forms R L (n + 1)) (x y : L) :
    ap (ap (contractAt g n 0 c) x) y = ap c (g.bracket x y) := by
  cases n <;> rfl

/-- The sign of an exchange is additive in the second degree. -/
theorem sign_add (i j k : ZMod 2) :
    (-1 : R) ^ (i.val * (j + k).val) = (-1) ^ (i.val * j.val) * (-1) ^ (i.val * k.val) := by
  rw [mul_comm, pow_mul, neg_one_pow_val_add, mul_pow, ← pow_mul, ← pow_mul, mul_comm j.val,
    mul_comm k.val]

/-- The super Jacobi identity says that `[x, ·]` is a derivation. -/
theorem bracket_bracket {i j k : ZMod 2} {x y z : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j)
    (hz : z ∈ g.part k) : g.bracket x (g.bracket y z) = g.bracket (g.bracket x y) z +
      (-1 : R) ^ (i.val * j.val) • g.bracket y (g.bracket x z) := by
  have h := congrArg (fun v => (-1 : R) ^ (k.val * i.val) • v) (g.jacobi i j k x y z hx hy hz)
  have h1 := g.bracket_skew (i + j) k _ _ (g.bracket_mem i j x y hx hy) hz
  have h2 := congrArg (g.bracket y) (g.bracket_skew i k x z hx hz)
  rw [mul_comm, sign_add] at h1
  simp only [smul_add, smul_smul, neg_one_pow_mul_self, one_smul, smul_zero] at h
  rw [map_neg, map_smul] at h2
  rw [mul_comm k.val j.val] at h1
  rw [mul_comm i.val k.val] at h2
  rw [h1, h2]
  linear_combination (norm := module) h

/-- The affine operator on the multilinear maps in `n + 2` arguments that exchanges two consecutive
arguments and adds the value of `c` at their bracket. -/
noncomputable def act (n : ℕ) (c : Forms R L (n + 1)) (k : Fin (n + 1)) (f : Forms R L (n + 2)) :
    Forms R L (n + 2) :=
  swapAt g n k f + contractAt g n k c

/-- The operator at the first two arguments. -/
theorem ap_act_zero {n : ℕ} (c : Forms R L (n + 1)) (f : Forms R L (n + 2)) {i j : ZMod 2}
    {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
    ap (ap (act g n c 0 f) x) y =
      (-1 : R) ^ (i.val * j.val) • ap (ap f y) x + ap c (g.bracket x y) := by
  rw [act, ap_add, ap_add, ap_swapAt_zero g f hx hy, ap_contractAt_zero]

/-- The operator at two further arguments acts on the values at a first argument. -/
theorem ap_act_succ {n : ℕ} (c : Forms R L (n + 2)) (k : Fin (n + 1)) (f : Forms R L (n + 3))
    (x : L) : ap (act g (n + 1) c k.succ f) x = act g n (ap c x) k (ap f x) :=
  rfl

/-- The operators are involutions. -/
theorem act_act (n : ℕ) (c : Forms R L (n + 1)) (k : Fin (n + 1)) (f : Forms R L (n + 2)) :
    act g n c k (act g n c k f) = f := by
  have hzero (n : ℕ) (c : Forms R L (n + 1)) (f : Forms R L (n + 2)) :
      act g n c 0 (act g n c 0 f) = f := by
    refine ext_ap g fun i x hx => ext_ap g fun j y hy => ?_
    rw [ap_act_zero g _ _ hx hy, ap_act_zero g _ _ hy hx, g.bracket_skew i j x y hx hy,
      mul_comm j.val, smul_add, smul_smul, neg_one_pow_mul_self, one_smul, ap_apply_neg,
      ap_apply_smul, add_neg_cancel_right]
  induction n with
  | zero => rw [Fin.fin_one_eq_zero k, hzero]
  | succ n ih =>
    induction k using Fin.cases with
    | zero => exact hzero _ _ _
    | succ k => exact ext_ap g fun i x hx => by rw [ap_act_succ, ap_act_succ, ih]

/-- The operator at the second and the third argument. -/
theorem ap_act_one {n : ℕ} (c : Forms R L (n + 2)) (f : Forms R L (n + 3)) (x : L) {j k : ZMod 2}
    {y z : L} (hy : y ∈ g.part j) (hz : z ∈ g.part k) :
    ap (ap (ap (act g (n + 1) c (Fin.succ 0) f) x) y) z =
      (-1 : R) ^ (j.val * k.val) • ap (ap (ap f x) z) y + ap (ap c x) (g.bracket y z) := by
  rw [ap_act_succ, ap_act_zero g _ _ hy hz]

/-- The braid relation at the first three arguments. -/
theorem act_braid_zero {n : ℕ} {c : Forms R L (n + 2)} {d : Forms R L (n + 1)}
    (h : act g n d 0 c = c) (f : Forms R L (n + 3)) :
    act g (n + 1) c 0 (act g (n + 1) c (Fin.succ 0) (act g (n + 1) c 0 f)) =
      act g (n + 1) c (Fin.succ 0) (act g (n + 1) c 0 (act g (n + 1) c (Fin.succ 0) f)) := by
  have hc {i j : ZMod 2} {x y : L} (hx : x ∈ g.part i) (hy : y ∈ g.part j) : ap (ap c x) y =
      (-1 : R) ^ (i.val * j.val) • ap (ap c y) x + ap d (g.bracket x y) := by
    rw [← ap_act_zero g d c hx hy, h]
  refine ext_ap g fun i x hx => ext_ap g fun j y hy => ext_ap g fun k z hz => ?_
  have h1 := hc hx (g.bracket_mem j k y z hy hz)
  have h2 := hc hy (g.bracket_mem i k x z hx hz)
  have h3 := hc (g.bracket_mem i j x y hx hy) hz
  have h4 := congrArg (ap d) (bracket_bracket g hx hy hz)
  rw [sign_add] at h1 h2
  rw [mul_comm, sign_add] at h3
  rw [ap_apply_add, ap_apply_smul] at h4
  rw [ap_act_zero g _ _ hx hy, ap_add, ap_smul, ap_act_one g _ _ _ hx hz, ap_act_zero g _ _ hy hz,
    ap_add, ap_smul, ap_act_one g _ _ _ hy hz, ap_act_zero g _ _ hx hz, ap_add, ap_smul,
    ap_act_one g _ _ _ hx hy]
  rw [mul_comm j.val i.val] at h2
  rw [mul_comm k.val i.val, mul_comm k.val j.val] at h3
  have ha := neg_one_pow_mul_self (R := R) i j
  linear_combination (norm := module) (-1 : R) ^ (i.val * j.val) • h2 + h3 - h1 - h4 +
    ha • ((-1 : R) ^ (j.val * k.val) • ap (ap c (g.bracket x z)) y)

/-- The operator at the first two arguments commutes with those at the further arguments. -/
theorem act_comm_zero {n : ℕ} {c : Forms R L (n + 3)} {d : Forms R L (n + 2)} (l : Fin (n + 1))
    (h : act g (n + 1) d 0 c = c) (hl : act g (n + 1) d l.succ c = c) (f : Forms R L (n + 4)) :
    act g (n + 2) c 0 (act g (n + 2) c l.succ.succ f) =
      act g (n + 2) c l.succ.succ (act g (n + 2) c 0 f) := by
  refine ext_ap g fun i x hx => ext_ap g fun j y hy => ?_
  have h1 : ap (ap c x) y =
      (-1 : R) ^ (i.val * j.val) • ap (ap c y) x + ap d (g.bracket x y) := by
    rw [← ap_act_zero g d c hx hy, h]
  have h2 : act g n (ap d (g.bracket x y)) l (ap c (g.bracket x y)) = ap c (g.bracket x y) := by
    rw [← ap_act_succ, hl]
  rw [act] at h2
  rw [ap_act_zero g _ _ hx hy, ap_act_succ, ap_act_succ, ap_act_succ, ap_act_succ,
    ap_act_zero g _ _ hx hy, act, act, h1, map_add, map_add, map_smul, map_smul]
  linear_combination (norm := module) -h2

/-- The relations of a multilinear map `f` in `n + 2` arguments over one in `n + 1` arguments: the
exchange of two consecutive arguments changes `f`, up to sign, by `c` at their bracket. -/
def Rel (n : ℕ) (f : Forms R L (n + 2)) (c : Forms R L (n + 1)) : Prop :=
  ∀ k, act g n c k f = f

/-- The relations pass to the values at a first argument. -/
theorem Rel.ap {n : ℕ} {f : Forms R L (n + 3)} {c : Forms R L (n + 2)} (h : Rel g (n + 1) f c)
    (x : L) : Rel g n (ap f x) (ap c x) := fun k => by
  rw [← ap_act_succ, h]

/-- Operators at distant arguments commute. -/
theorem Rel.act_comm {n : ℕ} {c : Forms R L (n + 2)} {d : Forms R L (n + 1)} (h : Rel g n c d)
    (k l : Fin (n + 2)) (hkl : (k : ℕ) + 1 < l) (f : Forms R L (n + 3)) :
    act g (n + 1) c k (act g (n + 1) c l f) = act g (n + 1) c l (act g (n + 1) c k f) := by
  induction n with
  | zero => omega
  | succ n ih =>
    induction l using Fin.cases with
    | zero => simp at hkl
    | succ l =>
      induction k using Fin.cases with
      | zero =>
        induction l using Fin.cases with
        | zero => simp at hkl
        | succ l => exact act_comm_zero g l (h 0) (h l.succ) f
      | succ k =>
        refine ext_ap g fun i x hx => ?_
        simp only [ap_act_succ]
        exact ih (h.ap g x) k l (by simpa using hkl) _

/-- Operators at neighbouring arguments satisfy the braid relation. -/
theorem Rel.act_braid {n : ℕ} {c : Forms R L (n + 2)} {d : Forms R L (n + 1)} (h : Rel g n c d)
    (k l : Fin (n + 2)) (hkl : (k : ℕ) + 1 = l) (f : Forms R L (n + 3)) :
    act g (n + 1) c k (act g (n + 1) c l (act g (n + 1) c k f)) =
      act g (n + 1) c l (act g (n + 1) c k (act g (n + 1) c l f)) := by
  have h0 (m : ℕ) (c : Forms R L (m + 2)) (d : Forms R L (m + 1)) (h : Rel g m c d)
      (l : Fin (m + 2)) (hl : 1 = (l : ℕ)) (f : Forms R L (m + 3)) :
      act g (m + 1) c 0 (act g (m + 1) c l (act g (m + 1) c 0 f)) =
        act g (m + 1) c l (act g (m + 1) c 0 (act g (m + 1) c l f)) := by
    rw [show l = Fin.succ 0 from Fin.ext hl.symm]
    exact act_braid_zero g (h 0) f
  induction n with
  | zero =>
    obtain rfl : k = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    exact h0 _ _ _ h l (by simpa using hkl) f
  | succ n ih =>
    induction k using Fin.cases with
    | zero => exact h0 _ _ _ h l (by simpa using hkl) f
    | succ k =>
      induction l using Fin.cases with
      | zero => simp at hkl
      | succ l =>
        refine ext_ap g fun i x hx => ?_
        simp only [ap_act_succ]
        exact ih (h.ap g x) k l (by simpa using hkl) _

/-- If the operators satisfy the relations of the symmetric group, then they have a common fixed
point, the mean value of an orbit. -/
theorem exists_rel [Algebra ℚ R] {n : ℕ} (c : Forms R L (n + 1))
    (hcomm : ∀ k l : Fin (n + 1), (k : ℕ) + 1 < l → ∀ f,
      act g n c k (act g n c l f) = act g n c l (act g n c k f))
    (hbraid : ∀ k l : Fin (n + 1), (k : ℕ) + 1 = l → ∀ f,
      act g n c k (act g n c l (act g n c k f)) = act g n c l (act g n c k (act g n c l f))) :
    ∃ f, Rel g n f c := by
  let T (k : Fin (n + 1)) : Equiv.Perm (Forms R L (n + 2)) :=
    ⟨act g n c k, act g n c k, act_act g n c k, act_act g n c k⟩
  obtain ⟨φ, hφ⟩ := Equiv.Perm.exists_lift_of_coxeter_relations T
    (fun k => Equiv.ext (act_act g n c k)) (fun k l h => Equiv.ext (hcomm k l h))
    (fun k l h => Equiv.ext (hbraid k l h))
  have hr : algebraMap ℚ R (Fintype.card (Equiv.Perm (Fin (n + 2))) : ℚ)⁻¹ *
      (Fintype.card (Equiv.Perm (Fin (n + 2))) : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, inv_mul_cancel₀ (by simp), map_one]
  refine ⟨algebraMap ℚ R (Fintype.card (Equiv.Perm (Fin (n + 2))) : ℚ)⁻¹ • ∑ σ, φ σ 0,
    fun k => ?_⟩
  have h1 : ∑ σ, act g n c k (φ σ 0) = ∑ σ, φ σ 0 :=
    Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap k.castSucc k.succ)) _ _ fun σ => by
      rw [Equiv.coe_mulLeft, map_mul, hφ]
      rfl
  simp only [act, Finset.sum_add_distrib, ← map_sum, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul R] at h1
  rw [act, map_smul]
  conv_rhs => rw [← h1, smul_add, ← map_smul (contractAt g n k), smul_smul, hr, one_smul]

/-- There are multilinear maps in any number of arguments, the identity in one argument, that
satisfy the relations. -/
theorem exists_forms [Algebra ℚ R] : ∃ φ : ∀ n, Forms R L n,
    (∀ n, Rel g n (φ (n + 2)) (φ (n + 1))) ∧ ∀ x, ap (φ 1) x = x := by
  obtain ⟨f, hf⟩ := exists_rel g (n := 0) ((curry 0).symm LinearMap.id)
    (fun k l h => by omega) (fun k l h => by omega)
  have step (n : ℕ) (p : {p : Forms R L (n + 1) × Forms R L (n + 2) // Rel g n p.2 p.1}) :
      ∃ q : {q : Forms R L (n + 2) × Forms R L (n + 3) // Rel g (n + 1) q.2 q.1},
        q.1.1 = p.1.2 := by
    obtain ⟨f, hf⟩ := exists_rel g p.1.2 p.2.act_comm p.2.act_braid
    exact ⟨⟨(p.1.2, f), hf⟩, rfl⟩
  choose s hs using step
  let p (n : ℕ) : {p : Forms R L (n + 1) × Forms R L (n + 2) // Rel g n p.2 p.1} :=
    Nat.rec ⟨(_, f), hf⟩ s n
  refine ⟨fun n => Nat.casesOn n 0 fun n => (p n).1.1, fun n => ?_, fun x => rfl⟩
  have h := (p n).2
  rw [← hs] at h
  exact h

/-- The sequences of multilinear maps, one in each number of arguments, that satisfy the
relations. -/
noncomputable def sequences : Submodule R (∀ n, Forms R L n) where
  carrier := {φ | ∀ n, Rel g n (φ (n + 2)) (φ (n + 1))}
  zero_mem' n k := by simp [act]
  add_mem' {φ ψ} hφ hψ n k := by
    have h1 := hφ n k
    have h2 := hψ n k
    rw [act] at h1 h2
    rw [act, Pi.add_apply, Pi.add_apply, map_add, map_add, add_add_add_comm, h1, h2]
  smul_mem' r φ hφ n k := by
    have h1 := hφ n k
    rw [act] at h1
    rw [act, Pi.smul_apply, Pi.smul_apply, map_smul, map_smul, ← smul_add, h1]

/-- The operator on the sequences that puts `x` as the first argument. -/
noncomputable def translate : L →ₗ[R] Module.End R (sequences g) where
  toFun x :=
    { toFun φ := ⟨fun n => ap (φ.1 (n + 1)) x, fun n => (φ.2 (n + 1)).ap g x⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  map_add' x y := LinearMap.ext fun _ => Subtype.ext <| funext fun _ => ap_apply_add _ x y
  map_smul' r x := LinearMap.ext fun _ => Subtype.ext <| funext fun _ => ap_apply_smul _ r x

/-- **Every Lie superalgebra is a subspace of its universal enveloping superalgebra**, over every
commutative ring that contains the rational numbers. -/
theorem ι_injective [Algebra ℚ R] : Function.Injective (UniversalEnveloping.ι g) := by
  obtain ⟨φ, hφ, hφ1⟩ := exists_forms g
  let ρ : L →ₗ[R] (Module.End R (sequences g))ᵐᵒᵖ :=
    (MulOpposite.opLinearEquiv R).toLinearMap ∘ₗ translate g
  have hρ (i j : ZMod 2) (x y : L) (hx : x ∈ g.part i) (hy : y ∈ g.part j) :
      ρ x * ρ y = (-1 : R) ^ (i.val * j.val) • (ρ y * ρ x) + ρ (g.bracket x y) := by
    refine MulOpposite.unop_injective (LinearMap.ext fun ψ => Subtype.ext <| funext fun n => ?_)
    refine Eq.trans ?_ (ap_act_zero g (ψ.1 (n + 1)) (ψ.1 (n + 2)) hx hy)
    rw [ψ.2 n 0]
    rfl
  intro x y hxy
  have h := congrArg (UniversalEnveloping.lift ρ hρ) hxy
  rw [UniversalEnveloping.lift_ι, UniversalEnveloping.lift_ι] at h
  have h1 := congrFun (congrArg Subtype.val
    (LinearMap.congr_fun (MulOpposite.op_injective h) ⟨φ, hφ⟩)) 0
  exact (hφ1 x).symm.trans (h1.trans (hφ1 y))

end Checks.LieSuper.EnvelopingInjective
