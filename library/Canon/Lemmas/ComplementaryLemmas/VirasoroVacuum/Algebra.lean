import Canon.Lemmas.ComplementaryLemmas.FieldProducts
import Canon.Lemmas.ComplementaryLemmas.VirasoroVacuum.Basic
import Canon.Lemmas.Vertex.BosonAlgebra

/-!
# The chiral algebra of a vacuum representation

On a vacuum representation of the Virasoro algebra the energy-momentum tensor generates one field
for every vector. These fields form a chiral algebra.
-/

open VertexOperator VertexOperator.Local

noncomputable section

namespace ComplementaryLemmas.VirasoroVacuum.IsVacuum

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {L : ℤ → Module.End ℂ V} {c : ℂ} {Ω : V}
  (H : IsVacuum L c Ω)

include H in
theorem bddBelow_support (v : V) : BddBelow (Function.support fun k => L (-k - 2) v) := by
  obtain ⟨K, hK⟩ := H.exists_eq_zero v
  refine ⟨-K - 1, fun k hk => ?_⟩
  by_contra h
  exact hk (hK _ (by omega))

/-- The energy-momentum tensor. -/
def stress : VertexOperator ℂ V := VertexOperator.of_coeff (fun k => L (-k - 2)) H.bddBelow_support

theorem ncoeff_stress (n : ℤ) : ncoeff H.stress n = L (n - 1) := by
  rw [stress, ncoeff_of_coeff]
  congr 1
  ring

/-- The energy-momentum tensor is local with itself. -/
theorem isLocal_stress : IsLocal H.stress H.stress := by
  have h0 (m n : ℤ) : commutatorExpansion H.stress H.stress 0 m n =
      ((m - n : ℤ) : ℂ) • L (m + n - 2) + (if m + n = 2 then
        (((m - 1) ^ 3 - (m - 1) : ℤ) : ℂ) * (c / 12) else 0) • (1 : Module.End ℂ V) := by
    refine LinearMap.ext fun v => ?_
    rw [commutatorExpansion_zero, ncoeff_stress, ncoeff_stress, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply, H.commutator, add_assoc, add_sub_cancel_left,
      LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, Module.End.one_apply,
      show m - 1 - (n - 1) = m - n by ring, show m - 1 + (n - 1) = m + n - 2 by ring]
    congr 2
    exact if_congr (by omega) rfl rfl
  have h1 (m n : ℤ) : commutatorExpansion H.stress H.stress 1 m n =
      (2 : ℂ) • L (m + n - 1) + (if m + n = 1 then
        ((3 * m ^ 2 - 3 * m : ℤ) : ℂ) * (c / 12) else 0) • (1 : Module.End ℂ V) := by
    rw [← zero_add (1 : ℤ), ← commutatorExpansion_sub, h0, h0,
      show m + 1 + n - 2 = m + n - 1 by ring, show m + (n + 1) - 2 = m + n - 1 by ring]
    by_cases h : m + n = 1
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      push_cast
      module
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      push_cast
      module
  have h2 (m n : ℤ) : commutatorExpansion H.stress H.stress 2 m n =
      (if m + n = 0 then ((6 * m : ℤ) : ℂ) * (c / 12) else 0) • (1 : Module.End ℂ V) := by
    rw [← one_add_one_eq_two, ← commutatorExpansion_sub, h1, h1,
      show m + 1 + n - 1 = m + n by ring, show m + (n + 1) - 1 = m + n by ring]
    by_cases h : m + n = 0
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      push_cast
      module
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      module
  have h3 (m n : ℤ) : commutatorExpansion H.stress H.stress 3 m n =
      (if m + n = -1 then 6 * (c / 12) else 0) • (1 : Module.End ℂ V) := by
    rw [← two_add_one_eq_three, ← commutatorExpansion_sub, h2, h2]
    by_cases h : m + n = -1
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      push_cast
      module
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      module
  refine isLocal_of_forall 4 fun m n => ?_
  rw [← three_add_one_eq_four, ← commutatorExpansion_sub, h3, h3, ← sub_smul, sub_eq_zero.2,
    zero_smul]
  exact if_congr (by omega) rfl rfl

theorem exists_stateField : ∃ Y : V →ₗ[ℂ] VertexOperator ℂ V, Y Ω = identity ℂ V ∧
    Y (L (-2) Ω) = H.stress ∧ (∀ a, ncoeff (Y a) (-1) Ω = a) ∧
      (∀ a, Y a ∈ localFields Ω (L (-1)) (Set.range Y)) ∧
      ∀ a b r, Y (ncoeff (Y a) r b) = product (Y a) (Y b) r := by
  have := IsAddTorsionFree.of_isTorsionFree ℂ V
  obtain ⟨Y, h₁, h₂, h₃⟩ := Local.exists_stateField (vac := Ω) (T := L (-1)) (S := {H.stress})
    (H.apply_vacuum _ le_rfl) (by
      rintro _ rfl
      refine ⟨fun n hn => ?_, fun n v => ?_, ?_⟩
      · rw [ncoeff_stress, H.apply_vacuum _ (by omega)]
      · rw [ncoeff_stress, ncoeff_stress, H.commutator, ← Int.cast_smul_eq_zsmul ℂ]
        by_cases h : n = 2
        · subst h
          norm_num
          module
        · rw [if_neg (by omega), show -1 + (n - 1) = n - 1 - 1 by ring]
          push_cast
          module
      · rintro _ rfl
        exact H.isLocal_stress)
    fun W hΩ hW => H.eq_top W hΩ fun n v hv => by
      have h := hW _ rfl (n + 1) v hv
      rwa [ncoeff_stress, add_sub_cancel_right] at h
  refine ⟨Y, h₁, ?_, h₃⟩
  have h := h₂ _ rfl
  rwa [ncoeff_stress] at h

/-- The field of a vector. -/
def stateField : V →ₗ[ℂ] VertexOperator ℂ V := H.exists_stateField.choose

theorem stateField_vacuum : H.stateField Ω = identity ℂ V := H.exists_stateField.choose_spec.1

theorem stateField_conformal : H.stateField (L (-2) Ω) = H.stress :=
  H.exists_stateField.choose_spec.2.1

theorem ncoeff_stateField_neg_one_vacuum (a : V) : ncoeff (H.stateField a) (-1) Ω = a :=
  H.exists_stateField.choose_spec.2.2.1 a

theorem stateField_mem_localFields (a : V) :
    H.stateField a ∈ localFields Ω (L (-1)) (Set.range H.stateField) :=
  H.exists_stateField.choose_spec.2.2.2.1 a

theorem stateField_ncoeff (a b : V) (n : ℤ) : H.stateField (ncoeff (H.stateField a) n b) =
    product (H.stateField a) (H.stateField b) n :=
  H.exists_stateField.choose_spec.2.2.2.2 a b n

theorem ncoeff_stateField_conformal (n : ℤ) : ncoeff (H.stateField (L (-2) Ω)) n = L (n - 1) := by
  rw [stateField_conformal, ncoeff_stress]

theorem ncoeff_stateField_translation (a : V) (n : ℤ) :
    ncoeff (H.stateField (L (-1) a)) n = -n • ncoeff (H.stateField a) (n - 1) := by
  have h := (H.stateField_mem_localFields a).2.1 (-1) Ω
  rw [ncoeff_stateField_neg_one_vacuum, H.apply_vacuum _ le_rfl, map_zero, zero_sub, neg_smul,
    one_smul, neg_neg] at h
  rw [h, stateField_ncoeff, stateField_vacuum]
  exact ncoeff_product_identity _ n

include H in
theorem apply_conformal {n : ℤ} (hn : -1 ≤ n) : L n (L (-2) Ω) =
    ((n + 2 : ℤ) : ℂ) • L (n - 2) Ω + (if n = 2 then c / 2 else 0) • Ω := by
  rw [H.commutator, H.apply_vacuum n hn, map_zero, zero_add, sub_neg_eq_add, ← sub_eq_add_neg]
  congr 2
  by_cases h : n = 2
  · subst h
    norm_num
    ring
  · rw [if_neg h, if_neg (by omega)]

/-- **The Virasoro chiral algebra.** -/
def chiralAlgebra : ChiralAlgebra V where
  vacuum := Ω
  field := H.stateField
  conformalVector := L (-2) Ω
  centralCharge := c
  vacuum_ne_zero := H.ne_zero
  ncoeff_field_vacuum n := by rw [stateField_vacuum, ncoeff_identity]
  ncoeff_neg_one_vacuum := H.ncoeff_stateField_neg_one_vacuum
  ncoeff_vacuum_of_nonneg a := (H.stateField_mem_localFields a).1
  borcherds := Local.borcherdsIdentity
    (fun a b => (H.stateField_mem_localFields a).2.2 _ ⟨b, rfl⟩) H.stateField_ncoeff
  ncoeff_one_conformalVector := by
    rw [ncoeff_stateField_conformal, H.apply_conformal (by norm_num), if_neg (by norm_num)]
    norm_num
  ncoeff_two_conformalVector := by
    rw [ncoeff_stateField_conformal, H.apply_conformal (by norm_num),
      H.apply_vacuum _ (by norm_num), if_neg (by norm_num), smul_zero, zero_smul, add_zero]
  ncoeff_three_conformalVector := by
    rw [ncoeff_stateField_conformal, H.apply_conformal (by norm_num),
      H.apply_vacuum _ (by norm_num), if_pos (by norm_num), smul_zero, zero_add]
  ncoeff_conformalVector_of_four_le n hn := by
    rw [ncoeff_stateField_conformal, H.apply_conformal (by omega), H.apply_vacuum _ (by omega),
      if_neg (by omega), smul_zero, zero_smul, add_zero]
  translation a n := by
    rw [ncoeff_stateField_conformal, zero_sub, ncoeff_stateField_translation,
      ← Int.cast_smul_eq_zsmul ℂ, Int.cast_neg]
  iSup_eigenspace := by
    rw [ncoeff_stateField_conformal, sub_self]
    exact H.iSup_eigenspace

end ComplementaryLemmas.VirasoroVacuum.IsVacuum
