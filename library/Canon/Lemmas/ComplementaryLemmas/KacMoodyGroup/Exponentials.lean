import Canon.Lemmas.ComplementaryLemmas.KacMoodyGroup.Levi
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Exponentials of Chevalley generators

The exponentials of the Chevalley generators of an integrable representation are unipotent and keep
the Lie algebra of operators.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open Finsupp LieSubalgebra

namespace ComplementaryLemmas.KacMoodyGroup

namespace DividedFamily

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] (d : DividedFamily R M)

/-- The exponentials `∑ a^n d_n`, as invertible endomorphisms. -/
noncomputable def expUnits : Multiplicative R →* (Module.End R M)ˣ :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv R M).symm.toMonoidHom.comp d.exp

/-- The values of the exponential. -/
lemma expUnits_apply (a : R) {v : M} {N : ℕ} (h : ∀ n, N ≤ n → d.op n v = 0) :
    (d.expUnits (.ofAdd a) : Module.End R M) v = ∑ n ∈ Finset.range N, a ^ n • d.op n v :=
  d.exp_apply a h

end DividedFamily

section Moves

variable {R B Y : Type*} [CommRing R] [AddCommGroup Y] {wt : B → Y}

/-- If the members of a family of divided powers add multiples of a vector to the weights, then the
exponentials are unipotent. -/
theorem expUnits_mem_unipotentGroup (d : DividedFamily R (B →₀ R)) {y : Y}
    (h : ∀ n, Moves wt (fun a b ↦ b = a + n • y) (d.op n)) (a : Multiplicative R) :
    d.expUnits a ∈ unipotentGroup R wt (Along y) := by
  have key (a : R) : Moves wt (Along y) ((d.expUnits (.ofAdd a) : Module.End R (B →₀ R)) - 1) := by
    intro b b' hb
    obtain ⟨N, hN⟩ := d.finite (single b 1)
    rw [LinearMap.sub_apply, d.expUnits_apply a fun n hn ↦ hN n ((Nat.le_succ N).trans hn),
      Finset.sum_range_succ', d.op_zero, pow_zero, one_smul, add_sub_cancel_right,
      Finsupp.finsetSum_apply] at hb
    obtain ⟨n, -, hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact ⟨n, h _ b b' (right_ne_zero_of_mul hn)⟩
  exact ⟨key a.toAdd, by rw [← map_inv]; exact key a⁻¹.toAdd⟩

/-- The divided powers of an operator that adds a vector to the weights. -/
lemma moves_dividedPower {F : Type*} [Field F] {x : Module.End F (B →₀ F)} {y : Y}
    (hx : Moves wt (fun a b ↦ b = a + y) x) (n : ℕ) :
    Moves wt (fun a b ↦ b = a + n • y) (dividedPower x n) := by
  refine Moves.smul ?_ _
  induction n with
  | zero => exact .one fun a ↦ by rw [zero_nsmul, add_zero]
  | succ n ih =>
    rw [pow_succ']
    exact hx.mul ih fun a b c h h' ↦ by rw [h', h, succ_nsmul, add_assoc]

end Moves

section Field

variable {F V : Type*} [Field F] [CharZero F] [AddCommGroup V] [Module F V] {x : Module.End F V}
  (hx : ∀ v, ∃ n, (x ^ n) v = 0)

/-- The exponentials `exp(a x)` of a locally nilpotent endomorphism. -/
noncomputable def endExp : Multiplicative F →* (Module.End F V)ˣ :=
  (DividedFamily.ofNilpotent x hx).expUnits

/-- The formula `exp(a x) y = (∑ a^n / n! ad(x)^n y) exp(a x)`. -/
lemma endExp_mul {y : Module.End F V} {N : ℕ}
    (hy : ((LieAlgebra.ad F (Module.End F V) x) ^ N) y = 0) (a : F) :
    (endExp hx (.ofAdd a) : Module.End F V) * y = (∑ n ∈ Finset.range N,
      a ^ n • dividedPower (LieAlgebra.ad F (Module.End F V) x) n y) * endExp hx (.ofAdd a) :=
  LinearMap.ext fun v ↦ exp_apply_apply hx hy a v

/-- The exponentials of `x` keep each Lie algebra that contains `x` and on which `ad x` is locally
nilpotent. -/
theorem endExp_mem_keepingGroup {L : LieSubalgebra F (Module.End F V)} (hxL : x ∈ L)
    (hL : ∀ y ∈ L, y ∈ engel F x) (a : Multiplicative F) : endExp hx a ∈ keepingGroup L := by
  have key (a : F) {y : Module.End F V} (hy : y ∈ L) : (endExp hx (.ofAdd a) : Module.End F V) * y *
      ((endExp hx (.ofAdd a))⁻¹ : (Module.End F V)ˣ) ∈ L := by
    obtain ⟨N, hN⟩ := (mem_engel_iff F _ _).1 (hL y hy)
    rw [endExp_mul hx hN, mul_assoc, Units.mul_inv, mul_one]
    refine sum_mem fun n hn ↦ SMulMemClass.smul_mem _ ?_
    clear hn
    rw [dividedPower, LinearMap.smul_apply]
    refine SMulMemClass.smul_mem _ ?_
    induction n with
    | zero => exact hy
    | succ n ih =>
      rw [pow_succ']
      exact lie_mem L hxL ih
  refine fun y hy ↦ ⟨key a.toAdd hy, ?_⟩
  have h := key (a⁻¹).toAdd hy
  rw [ofAdd_toAdd, map_inv, inv_inv] at h
  exact h

/-- The exponential and an endomorphism `y` such that `[x, y] = z` commutes with `x`. -/
lemma endExp_mul_of_lie {y z : Module.End F V} (h : ⁅x, y⁆ = z) (h' : ⁅x, z⁆ = 0) (a : F) :
    (endExp hx (.ofAdd a) : Module.End F V) * y = (y + a • z) * endExp hx (.ofAdd a) := by
  rw [endExp_mul hx (N := 2) (by rw [pow_two]; exact (congrArg _ h).trans h')]
  congr 1
  rw [Finset.sum_range_succ, Finset.sum_range_one, dividedPower, dividedPower, pow_zero, pow_zero,
    pow_one, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, one_smul,
    one_smul, one_smul]
  exact congrArg (y + a • ·) h

/-- The exponential and an endomorphism `y` such that `[x, y]` is a multiple of `x`. -/
lemma endExp_mul_of_lie_eq_smul {y : Module.End F V} {c : F} (h : ⁅x, y⁆ = c • x) (a : F) :
    (endExp hx (.ofAdd a) : Module.End F V) * y = (y + (a * c) • x) * endExp hx (.ofAdd a) := by
  rw [mul_smul]
  exact endExp_mul_of_lie hx h (by rw [lie_smul, lie_self, smul_zero]) a

end Field

/-- The bracket of an operator that adds a vector to the weights and a diagonal operator. -/
lemma lie_diag_right {F B Y : Type*} [Field F] [AddCommGroup Y] {wt : B → Y}
    {x : Module.End F (B →₀ F)} {y : Y} (hx : Moves wt (fun a b ↦ b = a + y) x) (φ : Y →+ F) :
    ⁅x, diag fun b ↦ φ (wt b)⁆ = -φ y • x :=
  (lie_skew _ _).symm.trans ((congrArg Neg.neg (lie_diag hx φ)).trans (neg_smul (φ y) x).symm)

namespace GradedRoots.IsRepresentation

variable {I : Type*} [DecidableEq I] {A : Matrix I I ℤ} {Y : Type*} [AddCommGroup Y]
  {F B : Type*} [Field F] [CharZero F] {G : GradedRoots A Y} {wt : B → Y}
  {e f : I → Module.End F (B →₀ F)} (M : G.IsRepresentation wt e f)

/-- The exponentials of `e_i`. -/
noncomputable def expE (i : I) : Multiplicative F →* (Module.End F (B →₀ F))ˣ :=
  endExp (M.nilpotent_e i)

/-- The exponentials of `f_i`. -/
noncomputable def expF (i : I) : Multiplicative F →* (Module.End F (B →₀ F))ˣ :=
  endExp (M.nilpotent_f i)

lemma expE_mem_keepingGroup (i : I) (a : Multiplicative F) :
    M.expE i a ∈ keepingGroup (operatorAlgebra wt e f) :=
  endExp_mem_keepingGroup _ (subset_lieSpan (.inl (.inl ⟨i, rfl⟩)))
    (fun _ h ↦ (M.mem_engel i h).1) a

lemma expF_mem_keepingGroup (i : I) (a : Multiplicative F) :
    M.expF i a ∈ keepingGroup (operatorAlgebra wt e f) :=
  endExp_mem_keepingGroup _ (subset_lieSpan (.inl (.inr ⟨i, rfl⟩)))
    (fun _ h ↦ (M.mem_engel i h).2) a

/-- For each simple root, the part of a unipotent operator that keeps the Lie algebra along the
multiples of this root is an exponential of `e_i`. -/
theorem exists_expE_mul_mem (i : I) {u : (Module.End F (B →₀ F))ˣ}
    (hu : u ∈ unipotentGroup F wt G.StrictlyBelow)
    (hL : u ∈ keepingGroup (operatorAlgebra wt e f)) :
    ∃ c : F, M.expE i (.ofAdd c) * u ∈ unipotentGroup F wt (G.Outside i) := by
  refine M.exists_mul_mem_outside i hu hL (X := fun c ↦ M.expE i (.ofAdd c)) (fun c ↦ ?_)
    (fun c ↦ M.expE_mem_keepingGroup i _) (fun c ↦ ?_) fun c ↦ ?_
  · exact expUnits_mem_unipotentGroup _ (moves_dividedPower (M.moves_e i)) _
  · have h := endExp_mul_of_lie (M.nilpotent_e i) (lie_self (e i)) (lie_zero (e i)) c
    rwa [smul_zero, add_zero] at h
  · have h := endExp_mul_of_lie_eq_smul (M.nilpotent_e i)
      (lie_diag_right (M.moves_e i) ((Int.castAddHom F).comp (G.coroot i))) c
    refine h.trans (congrArg (· * _) ?_)
    rw [AddMonoidHom.comp_apply, G.coroot_root, G.isGeneralizedCartan.diag,
      show c * -(Int.castAddHom F) 2 = -(2 * c) by rw [Int.coe_castAddHom]; push_cast; ring]
    exact (congrArg (_ + ·) (neg_smul (2 * c) (e i))).trans (sub_eq_add_neg _ _).symm

end GradedRoots.IsRepresentation

end ComplementaryLemmas.KacMoodyGroup
