import Canon.Lemmas.ComplementaryLemmas.LatticeBoson.Translation

/-!
# The fields of a lattice of rank one

Let `r² = c` with `c ≠ 0` even. The current and the vertex operators generate one field for every
vector of the sum of the Fock spaces. The summands `j` with `c ∣ j` form the chiral algebra of the
lattice `r ℤ`, and the others are modules over it whose fields have the product zero.
-/

open MvPolynomial VertexOperator VertexOperator.Local BosonFock

noncomputable section

namespace ComplementaryLemmas.LatticeBoson

variable {r : ℂ} {c : ℤ}

theorem isCovariant_currentField_vertexField (k m n : ℤ) (v : FockSum) :
    currentMode r m (vertexMode r c k n v) =
      vertexMode r c k n (currentMode r m v) + (k / r : ℂ) • vertexMode r c k (m + n) v := by
  rw [vertexMode_currentMode, add_comm n m, sub_add_cancel]

theorem isLocal_currentField_vertexField (k : ℤ) :
    IsLocal (currentField r) (vertexField r c k) := by
  refine isLocal_of_forall 1 fun m n => LinearMap.ext fun v => ?_
  rw [← zero_add (1 : ℤ), ← commutatorExpansion_sub, commutatorExpansion_zero,
    commutatorExpansion_zero]
  simp only [LinearMap.sub_apply, Module.End.mul_apply, ncoeff_currentField, ncoeff_vertexField,
    isCovariant_currentField_vertexField, LinearMap.zero_apply]
  rw [show m + 1 + n = m + (n + 1) by ring]
  abel

theorem isLocal_currentField : IsLocal (currentField r) (currentField r) := by
  have h₀ : ∀ m n : ℤ, commutatorExpansion (currentField r) (currentField r) 0 m n =
      if m + n = 0 then (m : ℂ) • 1 else 0 := fun m n => by
    refine LinearMap.ext fun f => ?_
    rw [commutatorExpansion_zero, ncoeff_currentField, ncoeff_currentField, LinearMap.sub_apply,
      Module.End.mul_apply, Module.End.mul_apply, currentMode_commutator, add_sub_cancel_left]
    split_ifs <;> rfl
  have h₁ : ∀ m n : ℤ, commutatorExpansion (currentField r) (currentField r) 1 m n =
      if m + n + 1 = 0 then 1 else 0 := fun m n => by
    rw [← zero_add (1 : ℤ), ← commutatorExpansion_sub, h₀, h₀]
    by_cases h : m + n + 1 = 0
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      push_cast
      module
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact sub_self (0 : Module.End ℂ FockSum)
  refine isLocal_of_forall 2 fun m n => ?_
  rw [← one_add_one_eq_two, ← commutatorExpansion_sub, h₁, h₁, show m + 1 + n = m + (n + 1) by ring]
  exact sub_self (_ : Module.End ℂ FockSum)

/-- The vacuum. -/
def vacuum : FockSum := Finsupp.single 0 1

theorem vertexMode_vacuum (k m : ℤ) : vertexMode r c k m vacuum =
    Finsupp.single k (expMode (k / r) (-m - 1) 1) := by
  have h : cocycle c k 0 = 1 := by
    rw [cocycle]
    split_ifs with h1 h2
    · rfl
    · rw [Int.zero_ediv, mul_zero, Int.negOnePow_zero, Units.val_one]
    · exact absurd (dvd_zero c) h2
  rw [vacuum, vertexMode_single, h, one_smul, zero_add, mul_zero, Int.zero_ediv, sub_zero]

theorem currentMode_vacuum (m : ℤ) :
    currentMode r m vacuum = Finsupp.single 0 (mode 0 m 1) := by
  rw [vacuum, currentMode_single, Int.cast_zero, zero_div]

variable (r c) in
/-- The generating fields. -/
def generators : Set (VertexOperator ℂ FockSum) :=
  insert (currentField r) (Set.range (vertexField r c))

theorem generators_subset (hr : r ^ 2 = c) (hc : Even c) (hc0 : c ≠ 0) : generators r c ⊆
    (localFields vacuum (translationSum r) (generators r c) : Set (VertexOperator ℂ FockSum)) := by
  rintro A (rfl | ⟨k, rfl⟩)
  · refine ⟨fun n hn => ?_, fun n v => ?_, ?_⟩
    · rw [ncoeff_currentField, currentMode_vacuum, mode_one_of_nonneg hn, Finsupp.single_zero]
    · rw [ncoeff_currentField, ncoeff_currentField]
      exact translationSum_currentMode r n v
    · rintro B (rfl | ⟨l, rfl⟩)
      · exact isLocal_currentField
      · exact isLocal_currentField_vertexField l
  · refine ⟨fun n hn => ?_, fun n v => ?_, ?_⟩
    · rw [ncoeff_vertexField, vertexMode_vacuum, expMode_one_of_neg _ (by omega),
        Finsupp.single_zero]
    · rw [ncoeff_vertexField, ncoeff_vertexField]
      exact translationSum_vertexMode r hr hc0 k n v
    · rintro B (rfl | ⟨l, rfl⟩)
      · exact (isLocal_currentField_vertexField k).symm
      · exact isLocal_vertexField hr hc hc0 k l

theorem exists_stateField (hr : r ^ 2 = c) (hc : Even c) (hc0 : c ≠ 0) :
    ∃ Y : FockSum →ₗ[ℂ] VertexOperator ℂ FockSum, Y vacuum = identity ℂ FockSum ∧
      Y (Finsupp.single 0 (X 0)) = currentField r ∧
      (∀ k, Y (Finsupp.single k 1) = vertexField r c k) ∧ (∀ a, ncoeff (Y a) (-1) vacuum = a) ∧
      (∀ a, Y a ∈ localFields vacuum (translationSum r) (Set.range Y)) ∧
      ∀ a b s, Y (ncoeff (Y a) s b) = product (Y a) (Y b) s := by
  obtain ⟨Y, h₁, h₂, h₃⟩ := Local.exists_stateField (vac := vacuum) (T := translationSum r)
    (by rw [vacuum, translationSum_single]; simp) (generators_subset hr hc hc0) fun W h1 hW =>
      eq_top_of_single_mem (r := r) (fun j => by
        have h := hW _ (Or.inr ⟨j, rfl⟩) (-1) _ h1
        rwa [ncoeff_vertexField, vertexMode_vacuum, neg_neg, sub_self, ← Nat.cast_zero, expMode_one,
          creation_zero] at h) fun n v hv => by
        have h := hW _ (Or.inl rfl) n v hv
        rwa [ncoeff_currentField] at h
  refine ⟨Y, h₁, ?_, fun k => ?_, h₃⟩
  · have h := h₂ _ (Or.inl rfl)
    rwa [ncoeff_currentField, currentMode_vacuum, mode_neg_one_one] at h
  · have h := h₂ _ (Or.inr ⟨k, rfl⟩)
    rwa [ncoeff_vertexField, vertexMode_vacuum, neg_neg, sub_self, ← Nat.cast_zero, expMode_one,
      creation_zero] at h

end ComplementaryLemmas.LatticeBoson
