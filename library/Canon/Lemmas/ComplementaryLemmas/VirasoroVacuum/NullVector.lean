import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.Algebra
import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.ZeroMode

/-!
# Null vectors of the Lee–Yang model and of the Ising model

In the irreducible vacuum representation of central charge `-22/5` the vector
`(L₋₂² - 3/5 L₋₄) Ω` is zero, in the one of central charge `1/2` the vector
`(64 L₋₂³ + 93 L₋₃² - 264 L₋₄ L₋₂ - 108 L₋₆) Ω`. So the simple Virasoro vertex algebras of these
central charges have only the highest weights `0`, `-1/5` and `0`, `1/2`, `1/16`.
-/

open VertexOperator

noncomputable section

namespace ComplementaryLemmas.VirasoroVacuum

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

section Vacuum

variable {L : ℤ → Module.End ℂ V} {c : ℂ} {Ω : V} (H : IsVacuum L c Ω) {B : V →ₗ[ℂ] V →ₗ[ℂ] ℂ}
  (hB : IsContravariant L Ω B) (hB' : ∀ v, B v = 0 → v = 0)

include H hB hB'

/-- The chiral algebra is simple if the form is nondegenerate. -/
theorem IsVacuum.isIrreducible_field : ChiralAlgebra.IsIrreducible H.chiralAlgebra.field := by
  refine ⟨⟨Ω, 0, H.ne_zero⟩, fun W hW => H.eq_bot_or_eq_top hB hB' fun n v hv => ?_⟩
  have h := hW (L (-2) Ω) (n + 1) v hv
  have h' := H.ncoeff_stateField_conformal (n + 1)
  rw [add_sub_cancel_right] at h'
  rwa [← h']

/-- A combination of proper descendants of the vacuum that `L 1` and `L 2` kill is zero. -/
theorem IsVacuum.eq_zero_of_singular {v : V} (h0 : B v Ω = 0) (h1 : L 1 v = 0) (h2 : L 2 v = 0) :
    v = 0 := by
  have h (n : ℕ) : L (n + 1) v = 0 := by
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      rcases n.eq_zero_or_pos with rfl | hn
      · simpa using h2
      · have h := H.commutator (n + 1) 1 v
        rw [h1, ih, map_zero, map_zero, zero_add, if_neg (by omega), zero_smul, add_zero, eq_comm,
          smul_eq_zero, Int.cast_eq_zero] at h
        push_cast
        exact h.resolve_left (by omega)
  refine hB' v (LinearMap.ext_on_range H.span_descendant fun l => ?_)
  cases l with
  | nil => exact h0
  | cons n l =>
    rw [descendant_cons, hB.symm, hB.adjoint, show -(-(n : ℤ) - 1) = n + 1 by ring, h, map_zero,
      LinearMap.zero_apply]

omit hB' in
theorem IsVacuum.form_descendant_vacuum (n : ℕ) (l : List ℕ) :
    B (descendant L Ω (n :: l)) Ω = 0 := by
  rw [descendant_cons, hB.adjoint, H.apply_vacuum _ (by omega), map_zero]

omit hB hB' in
/-- The commutator of two modes that are not adjoint. -/
theorem IsVacuum.commutator_of_ne (m n k : ℤ) (a : ℂ) (hk : m + n = k) (h0 : k ≠ 0)
    (ha : ((m - n : ℤ) : ℂ) = a) (v : V) : L m (L n v) = L n (L m v) + a • L k v := by
  subst hk ha
  rw [H.commutator, if_neg h0, zero_smul, add_zero]

omit hB hB' in
theorem IsVacuum.commutator_two (v : V) :
    L 2 (L (-2) v) = L (-2) (L 2 v) + (4 : ℂ) • L 0 v + (c / 2) • v := by
  rw [H.commutator, if_pos (by norm_num)]
  norm_num
  module

/-- The null vector of the Lee–Yang model. -/
theorem IsVacuum.leeYang (hc : c = -22 / 5) :
    descendant L Ω [1, 1] - (3 / 5 : ℂ) • descendant L Ω [3] = 0 := by
  have h (n : ℤ) (hn : -1 ≤ n) : L n Ω = 0 := H.apply_vacuum n hn
  refine H.eq_zero_of_singular hB hB' ?_ ?_ ?_
  · rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, H.form_descendant_vacuum hB,
      H.form_descendant_vacuum hB, smul_zero, sub_zero]
  all_goals
    simp only [descendant_cons, descendant_nil]
    norm_num
  · simp only [map_add, map_smul,
      H.commutator_of_ne 1 (-2) (-1) 3 (by norm_num) (by norm_num) (by norm_num),
      H.commutator_of_ne 1 (-4) (-3) 5 (by norm_num) (by norm_num) (by norm_num),
      H.commutator_of_ne (-1) (-2) (-3) 1 (by norm_num) (by norm_num) (by norm_num),
      h 1 (by norm_num), h (-1) le_rfl, map_zero]
    module
  · simp only [map_add, map_smul, H.commutator_two, hc,
      H.commutator_of_ne 2 (-4) (-2) 6 (by norm_num) (by norm_num) (by norm_num),
      H.commutator_of_ne 0 (-2) (-2) 2 (by norm_num) (by norm_num) (by norm_num),
      h 2 (by norm_num), h 0 (by norm_num), map_zero]
    module

/-- The null vector of the Ising model. -/
theorem IsVacuum.ising (hc : c = 1 / 2) :
    (64 : ℂ) • descendant L Ω [1, 1, 1] + (93 : ℂ) • descendant L Ω [2, 2] -
      (264 : ℂ) • descendant L Ω [3, 1] - (108 : ℂ) • descendant L Ω [5] = 0 := by
  have h (n : ℤ) (hn : -1 ≤ n) : L n Ω = 0 := H.apply_vacuum n hn
  refine H.eq_zero_of_singular hB hB' ?_ ?_ ?_
  · simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, H.form_descendant_vacuum hB, smul_zero, add_zero, sub_zero]
  all_goals
    simp only [descendant_cons, descendant_nil]
    norm_num
  · simp only [map_add, map_smul,
      H.commutator_of_ne 1 (-2) (-1) 3 (by norm_num) (by norm_num) (by norm_num),
      H.commutator_of_ne 1 (-3) (-2) 4 (by norm_num) (by norm_num) (by norm_num),
      H.commutator_of_ne 1 (-4) (-3) 5 (by norm_num) (by norm_num) (by norm_num),
      H.commutator_of_ne 1 (-6) (-5) 7 (by norm_num) (by norm_num) (by norm_num),
      H.commutator_of_ne (-1) (-2) (-3) 1 (by norm_num) (by norm_num) (by norm_num),
      H.commutator_of_ne (-2) (-3) (-5) 1 (by norm_num) (by norm_num) (by norm_num),
      h 1 (by norm_num), h (-1) le_rfl, map_zero]
    module
  · simp only [map_add, map_smul, H.commutator_two, hc,
      H.commutator_of_ne 2 (-3) (-1) 5 (by norm_num) (by norm_num) (by norm_num),
      H.commutator_of_ne 2 (-4) (-2) 6 (by norm_num) (by norm_num) (by norm_num),
      H.commutator_of_ne 2 (-6) (-4) 8 (by norm_num) (by norm_num) (by norm_num),
      H.commutator_of_ne 0 (-2) (-2) 2 (by norm_num) (by norm_num) (by norm_num),
      H.commutator_of_ne (-1) (-3) (-4) 2 (by norm_num) (by norm_num) (by norm_num),
      h 2 (by norm_num), h 0 (by norm_num), h (-1) le_rfl, map_zero]
    module

end Vacuum

section Weights

variable {A : ChiralAlgebra V} (h : ∀ N : Submodule ℂ V, A.vacuum ∈ N →
    (∀ n : ℤ, ∀ x ∈ N, ncoeff (A.field A.conformalVector) n x ∈ N) → N = ⊤)
  (hA : ChiralAlgebra.IsIrreducible A.field) {M : Type*} [AddCommGroup M] [Module ℂ M]
  {YM : V →ₗ[ℂ] VertexOperator ℂ M} (hM : A.IsRepresentation YM) {x : M} {μ : ℂ}
  (hx : A.IsHighestWeightVector YM x μ)

include h hA hM hx

/-- The highest weights of the Lee–Yang model. -/
theorem highestWeight_leeYang (hc : A.centralCharge = -22 / 5) : μ = 0 ∨ μ = -1 / 5 := by
  have H := isVacuum h
  obtain ⟨B, hB⟩ := H.exists_isContravariant
  have h0 := congrArg (fun a => ncoeff (YM a) 3 x)
    (H.leeYang hB (fun _ => eq_zero_of_form_eq_zero H hA hB) hc)
  have h1 := ncoeff_descendant H hM hx [1, 1]
  have h2 := ncoeff_descendant H hM hx [3]
  norm_num [weight] at h1 h2
  simp only [map_sub, map_smul, map_zero, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.zero_apply, h1, h2, ← smul_assoc,
    ← sub_smul] at h0
  have h3 := (smul_eq_zero.1 h0).resolve_right hx.1
  norm_num [zeroMode, weight] at h3
  have h4 : μ * (μ + 1 / 5) = 0 := by linear_combination h3
  exact (mul_eq_zero.1 h4).imp_right fun h4 => by linear_combination h4

/-- The highest weights of the Ising model. -/
theorem highestWeight_ising (hc : A.centralCharge = 1 / 2) : μ = 0 ∨ μ = 1 / 2 ∨ μ = 1 / 16 := by
  have H := isVacuum h
  obtain ⟨B, hB⟩ := H.exists_isContravariant
  have h0 := congrArg (fun a => ncoeff (YM a) 5 x)
    (H.ising hB (fun _ => eq_zero_of_form_eq_zero H hA hB) hc)
  have h1 := ncoeff_descendant H hM hx [1, 1, 1]
  have h2 := ncoeff_descendant H hM hx [2, 2]
  have h3 := ncoeff_descendant H hM hx [3, 1]
  have h4 := ncoeff_descendant H hM hx [5]
  norm_num [weight] at h1 h2 h3 h4
  simp only [map_add, map_sub, map_smul, map_zero, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.zero_apply, h1, h2, h3, h4, ← smul_assoc, ← add_smul, ← sub_smul] at h0
  have h5 := (smul_eq_zero.1 h0).resolve_right hx.1
  norm_num [zeroMode, weight] at h5
  have h6 : μ * ((μ - 1 / 2) * (μ - 1 / 16)) = 0 := by linear_combination h5 / 64
  exact (mul_eq_zero.1 h6).imp_right fun h6 =>
    (mul_eq_zero.1 h6).imp sub_eq_zero.1 sub_eq_zero.1

end Weights

end ComplementaryLemmas.VirasoroVacuum
