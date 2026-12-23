import Canon.Lemmas.ComplementaryLemmas.FieldProducts
import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.Quotient

/-!
# Zero modes on highest weight vectors

A chiral algebra that its energy-momentum tensor generates is a vacuum representation of the
Virasoro algebra. The zero mode of a descendant of the vacuum acts on a highest weight vector of
weight `h` as a number, a polynomial in `h`. A relation between the descendants so restricts the
highest weights.
-/

open VertexOperator VertexOperator.Local

noncomputable section

namespace ComplementaryLemmas.VirasoroVacuum

section Representation

variable {V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  {A : ChiralAlgebra V} {YM : V →ₗ[ℂ] VertexOperator ℂ M} {x : M} {h : ℂ}

/-- The Virasoro relations in a representation. -/
theorem ncoeff_conformalVector_ncoeff (hM : A.IsRepresentation YM) (m n : ℤ) (v : M) :
    ncoeff (YM A.conformalVector) (m + 1) (ncoeff (YM A.conformalVector) (n + 1) v) =
      ncoeff (YM A.conformalVector) (n + 1) (ncoeff (YM A.conformalVector) (m + 1) v) +
        ((m - n : ℤ) : ℂ) • ncoeff (YM A.conformalVector) (m + n + 1) v +
          (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) * (A.centralCharge / 12) else 0) • v := by
  rw [ncoeff_ncoeff hM.2, add_assoc (ncoeff (YM A.conformalVector) (n + 1) _),
    finsum_eq_sum_range (L := 4) fun j hj => by
      rw [A.ncoeff_conformalVector_of_four_le _ (by omega), map_zero, map_zero, Pi.zero_apply,
        LinearMap.zero_apply, smul_zero] ]
  congr 1
  have h3 : Ring.choose ((m + 1 : ℤ) : ℂ) 3 = ((m ^ 3 - m : ℤ) : ℂ) / 6 := by
    rw [Ring.choose_eq_smul]
    simp only [descPochhammer_succ_right, descPochhammer_zero, Polynomial.smeval_mul,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, Polynomial.smeval_one,
      Nat.factorial, pow_one, pow_zero, nsmul_eq_mul, smul_eq_mul]
    push_cast
    ring
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat, Ring.choose_zero_right, Ring.choose_one_right, one_smul, h3,
    ncoeff_translation hM, A.ncoeff_one_conformalVector, A.ncoeff_two_conformalVector,
    A.ncoeff_three_conformalVector, map_smul, map_zero, Pi.smul_apply, Pi.zero_apply,
    LinearMap.smul_apply, LinearMap.zero_apply, smul_zero, add_zero, hM.1]
  rw [show m + 1 + (n + 1) - 0 - 1 = m + n + 1 by ring,
    show m + 1 + (n + 1) - 1 = m + n + 1 by ring, ← Int.cast_smul_eq_zsmul ℂ]
  by_cases h0 : m + n = 0
  · rw [if_pos h0, if_pos (by omega), Module.End.one_apply]
    push_cast
    module
  · rw [if_neg h0, if_neg (by omega), LinearMap.zero_apply]
    push_cast
    module

/-- The commutator of a mode with `L₋₁`. -/
theorem ncoeff_ncoeff_zero (hM : A.IsRepresentation YM) (a : V) (n : ℤ) (v : M) :
    ncoeff (YM a) n (ncoeff (YM A.conformalVector) 0 v) =
      ncoeff (YM A.conformalVector) 0 (ncoeff (YM a) n v) + n • ncoeff (YM a) (n - 1) v := by
  have h := ncoeff_ncoeff hM.2 A.conformalVector a 0 n v
  rw [finsum_eq_single _ 0 fun j hj => by
    rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), zero_smul], Int.cast_zero,
    Ring.choose_zero_right, one_smul, Nat.cast_zero, zero_add, sub_zero, ncoeff_translation hM,
    LinearMap.smul_apply, neg_smul] at h
  rw [h, neg_add_cancel_right]

/-- The zero mode of `L₋ₙ₋₁ a` acts on a highest weight vector as a multiple of the one of `a`. -/
theorem ncoeff_ncoeff_conformalVector (hM : A.IsRepresentation YM)
    (hx : A.IsHighestWeightVector YM x h) {a : V} {d : ℕ}
    (ha : ncoeff (A.field A.conformalVector) 1 a = (d : ℂ) • a) (n : ℕ) :
    ncoeff (YM (ncoeff (A.field A.conformalVector) (-n) a)) (d + n) x =
      ((-1) ^ (n + 1) * (n * h + d)) • ncoeff (YM a) (d - 1) x := by
  have hpos : ∀ k : ℤ, d ≤ k → ncoeff (YM a) k x = 0 := fun k hk => by
    have := hx.2.2 a d ha (k - d + 1) (by omega)
    rwa [show k - d + 1 + d - 1 = k by ring] at this
  have hω : ∀ k : ℤ, 2 ≤ k → ncoeff (YM A.conformalVector) k x = 0 := fun k hk => by
    have := hx.2.2 A.conformalVector 2 A.ncoeff_one_conformalVector (k - 1) (by omega)
    rwa [Nat.cast_ofNat, show k - 1 + 2 - 1 = k by ring] at this
  have h' := hM.2 A.conformalVector a x 0 (d + n) (-n)
  rw [finsum_eq_single _ 0 fun j hj => by
    rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), zero_smul],
    finsum_eq_sum_range (L := 2) fun j hj => by
      rw [hpos _ (by omega), hω _ (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero],
    Finset.sum_range_succ, Finset.sum_range_one] at h'
  simp only [Nat.cast_zero, Nat.cast_one, add_zero, zero_add, sub_zero, Int.cast_zero,
    Ring.choose_zero_right, Ring.choose_one_right, one_smul, pow_zero, pow_one, mul_one] at h'
  rw [h', hpos _ (by omega), hpos _ (by omega), map_zero, map_zero, hx.2.1,
    show (d : ℤ) + n + -n = d by ring, ncoeff_ncoeff_zero hM, hpos _ le_rfl, map_zero, map_smul,
    zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one, pow_succ, ← Int.cast_smul_eq_zsmul ℂ]
  push_cast
  module

end Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (A : ChiralAlgebra V)

/-- The modes `L n` of the energy-momentum tensor of a chiral algebra. -/
def energyMode (n : ℤ) : Module.End ℂ V := ncoeff (A.field A.conformalVector) (n + 1)

variable {A}

theorem ncoeff_conformalVector (n : ℤ) (v : V) :
    ncoeff (A.field A.conformalVector) n v = energyMode A (n - 1) v := by
  rw [energyMode, sub_add_cancel]

/-- A chiral algebra that its energy-momentum tensor generates is a vacuum representation of the
Virasoro algebra. -/
theorem isVacuum (h : ∀ N : Submodule ℂ V, A.vacuum ∈ N →
    (∀ n : ℤ, ∀ x ∈ N, ncoeff (A.field A.conformalVector) n x ∈ N) → N = ⊤) :
    IsVacuum (energyMode A) A.centralCharge A.vacuum where
  commutator := ncoeff_conformalVector_ncoeff ⟨A.ncoeff_field_vacuum, A.borcherds⟩
  apply_vacuum n hn := A.ncoeff_vacuum_of_nonneg _ _ (by omega)
  ne_zero := A.vacuum_ne_zero
  eq_top N hN hN' := h N hN fun n x hx => by
    rw [ncoeff_conformalVector]
    exact hN' _ x hx

/-- A subspace that the energy-momentum tensor keeps is kept by all fields. -/
theorem ncoeff_field_mem (H : IsVacuum (energyMode A) A.centralCharge A.vacuum)
    {W : Submodule ℂ V} (hW : ∀ n, ∀ x ∈ W, energyMode A n x ∈ W) (a : V) (n : ℤ) {x : V}
    (hx : x ∈ W) : ncoeff (A.field a) n x ∈ W := by
  let S : Submodule ℂ V :=
    { carrier := {a | ∀ n, ∀ x ∈ W, ncoeff (A.field a) n x ∈ W}
      add_mem' := fun ha hb n x hx => by
        rw [map_add, map_add]
        exact W.add_mem (ha n x hx) (hb n x hx)
      zero_mem' := fun n x _ => by
        rw [map_zero, map_zero]
        exact W.zero_mem
      smul_mem' := fun c a ha n x hx => by
        rw [map_smul, map_smul]
        exact W.smul_mem c (ha n x hx) }
  have hS : S = ⊤ := H.eq_top S (fun n x hx => by
    rw [A.ncoeff_field_vacuum]
    split_ifs
    exacts [hx, W.zero_mem]) fun r a ha n x hx => by
      rw [energyMode, field_ncoeff A.borcherds, ncoeff_product, commutatorExpansion_apply]
      have hω (p : ℤ) (x : V) (hx : x ∈ W) : ncoeff (A.field A.conformalVector) p x ∈ W := by
        rw [ncoeff_conformalVector]
        exact hW _ x hx
      exact W.sub_mem (expansion_mem (S := W.toAddSubgroup) (fun p q => hω p _ (ha q x hx)) _ _ _)
        (W.toAddSubgroup.zsmul_mem (expansion_mem (S := W.toAddSubgroup)
          (fun p q => ha p _ (hω q x hx)) _ _ _) _)
  have ha : a ∈ S := hS ▸ Submodule.mem_top
  exact ha n x hx

/-- The contravariant form of a simple chiral algebra is nondegenerate. -/
theorem eq_zero_of_form_eq_zero (H : IsVacuum (energyMode A) A.centralCharge A.vacuum)
    (hA : ChiralAlgebra.IsIrreducible A.field) {B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ}
    (hB : IsContravariant (energyMode A) A.vacuum B) {v : V} (hv : B v = 0) : v = 0 := by
  rcases hA.2 _ fun a n x hx => ncoeff_field_mem H (fun n => hB.ker_le_comap n) a n hx with h | h
  · exact (Submodule.mem_bot ℂ).1 (h ▸ LinearMap.mem_ker.2 hv)
  · have h' : A.vacuum ∈ LinearMap.ker B := h ▸ Submodule.mem_top
    have h1 := hB.apply_vacuum
    rw [LinearMap.mem_ker.1 h', LinearMap.zero_apply] at h1
    exact (zero_ne_one h1).elim

/-- The number by which the zero mode of the descendant of a list acts on a highest weight vector of
weight `h`. -/
def zeroMode (h : ℂ) : List ℕ → ℂ
  | [] => 1
  | n :: l => (-1) ^ (n + 1) * (n * h + weight l) * zeroMode h l

/-- The zero mode of a descendant acts on a highest weight vector as a number. -/
theorem ncoeff_descendant (H : IsVacuum (energyMode A) A.centralCharge A.vacuum) {M : Type*}
    [AddCommGroup M] [Module ℂ M] {YM : V →ₗ[ℂ] VertexOperator ℂ M} (hM : A.IsRepresentation YM)
    {x : M} {h : ℂ} (hx : A.IsHighestWeightVector YM x h) (l : List ℕ) :
    ncoeff (YM (descendant (energyMode A) A.vacuum l)) (weight l - 1) x = zeroMode h l • x := by
  induction l with
  | nil => rw [descendant_nil, zeroMode, one_smul, weight_nil, hM.1, if_pos (by simp),
      Module.End.one_apply]
  | cons n l ih =>
    have h' := ncoeff_ncoeff_conformalVector hM hx (a := descendant (energyMode A) A.vacuum l)
      (d := weight l) (by rw [ncoeff_conformalVector, sub_self, H.apply_zero_descendant]) n
    rw [ncoeff_conformalVector, ih, smul_smul] at h'
    rw [descendant_cons, zeroMode, ← h', weight_cons, Nat.cast_succ, Nat.cast_add,
      add_sub_cancel_right]

end ComplementaryLemmas.VirasoroVacuum
