import Canon.GroupTheory.Coxeter.LongestElement
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace CoxeterSystem.LongestElementSanity

open DihedralGroup

/-- The rank-two Coxeter matrix with off-diagonal entry `m` (`m = 0` is `∞`). -/
def dihedralMatrix (m : ℕ) (hm : m ≠ 1) : CoxeterMatrix (Fin 2) where
  M := Matrix.of fun i j => if i = j then 1 else m
  isSymm := by unfold Matrix.IsSymm; aesop
  diagonal := by simp
  off_diagonal := by
    intro i j h
    simp only [Matrix.of_apply, h, if_false]
    exact hm

/-- Its Coxeter system. -/
abbrev dcs (m : ℕ) (hm : m ≠ 1) := (dihedralMatrix m hm).toCoxeterSystem

/-- The realisation `s_i ↦ sr i` in `DihedralGroup m`. -/
def realise (m : ℕ) (hm : m ≠ 1) : (dihedralMatrix m hm).Group →* DihedralGroup m :=
  (dcs m hm).lift ⟨fun i => sr ((i : ℕ) : ZMod m), by
    intro i i'
    fin_cases i <;> fin_cases i' <;> simp [dihedralMatrix, sr_mul_sr, ← inv_r]⟩

theorem realise_simple (m : ℕ) (hm : m ≠ 1) (i : Fin 2) :
    realise m hm ((dcs m hm).simple i) = sr ((i : ℕ) : ZMod m) :=
  CoxeterSystem.lift_apply_simple _ _ i

theorem dcs_simple_inj (m : ℕ) (hm : m ≠ 1) (hsr : sr (0 : ZMod m) ≠ sr 1) {i j : Fin 2}
    (h : (dcs m hm).simple i = (dcs m hm).simple j) : i = j := by
  have h' := congrArg (realise m hm) h
  rw [realise_simple, realise_simple] at h'
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd (by simpa using h') hsr
  · exact absurd (by simpa using h'.symm) hsr
  · rfl

/-- The endomorphism exchanging the two simple reflections. -/
def swapHom (m : ℕ) (hm : m ≠ 1) : (dihedralMatrix m hm).Group →* (dihedralMatrix m hm).Group :=
  (dcs m hm).lift ⟨fun i => (dcs m hm).simple (Equiv.swap 0 1 i), by
    intro i i'
    have hM : dihedralMatrix m hm (Equiv.swap 0 1 i) (Equiv.swap 0 1 i') =
        dihedralMatrix m hm i i' := by
      simp [dihedralMatrix, (Equiv.swap (0 : Fin 2) 1).injective.eq_iff]
    have h := (dcs m hm).simple_mul_simple_pow (Equiv.swap 0 1 i) (Equiv.swap 0 1 i')
    rw [hM] at h
    exact h⟩

theorem swapHom_simple (m : ℕ) (hm : m ≠ 1) (i : Fin 2) :
    swapHom m hm ((dcs m hm).simple i) = (dcs m hm).simple (Equiv.swap 0 1 i) :=
  CoxeterSystem.lift_apply_simple _ _ i

theorem swapHom_comp (m : ℕ) (hm : m ≠ 1) :
    (swapHom m hm).comp (swapHom m hm) = MonoidHom.id _ :=
  (dcs m hm).ext_simple fun i => by
    rw [MonoidHom.comp_apply, swapHom_simple, swapHom_simple, Equiv.swap_apply_self,
      MonoidHom.id_apply]

/-- The diagram automorphism of a rank-two Coxeter group exchanging `s₀` and `s₁`. -/
def swapAut (m : ℕ) (hm : m ≠ 1) : MulAut (dihedralMatrix m hm).Group :=
  (swapHom m hm).toMulEquiv (swapHom m hm) (swapHom_comp m hm) (swapHom_comp m hm)

theorem swapAut_simple (m : ℕ) (hm : m ≠ 1) (i : Fin 2) :
    swapAut m hm ((dcs m hm).simple i) = (dcs m hm).simple (Equiv.swap 0 1 i) :=
  swapHom_simple m hm i

theorem orbit_swapAut (m : ℕ) (hm : m ≠ 1) (i : Fin 2) :
    {j | ∃ n : ℤ, (swapAut m hm ^ n) ((dcs m hm).simple i) = (dcs m hm).simple j} =
      Set.univ := by
  ext j
  simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_cases h : j = i
  · exact ⟨0, by rw [zpow_zero, MulAut.one_apply, h]⟩
  · refine ⟨1, ?_⟩
    rw [zpow_one, swapAut_simple]
    congr 1
    revert h
    fin_cases i <;> fin_cases j <;> decide

theorem orbit_one (m : ℕ) (hm : m ≠ 1) (hsr : sr (0 : ZMod m) ≠ sr 1) (i : Fin 2) :
    {j | ∃ n : ℤ, ((1 : MulAut (dihedralMatrix m hm).Group) ^ n) ((dcs m hm).simple i) =
      (dcs m hm).simple j} = {i} := by
  ext j
  simp only [one_zpow, MulAut.one_apply, Set.mem_ofPred_eq, exists_const, Set.mem_singleton_iff]
  exact ⟨fun h => (dcs_simple_inj m hm hsr h).symm, fun h => h ▸ rfl⟩

/-- The Coxeter system of type `Ã₁` (the infinite dihedral group). -/
abbrev affA1 := dcs 0 (by decide)

/-- The group of type `Ã₁`. -/
abbrev WA := (dihedralMatrix 0 (by decide)).Group

/-- The swap of `Ã₁`. -/
abbrev swapA : MulAut WA := swapAut 0 (by decide)

/-- The Coxeter system of type `A₁ × A₁` (the Klein four-group). -/
abbrev a1a1 := dcs 2 (by decide)

/-- The group of type `A₁ × A₁`. -/
abbrev WB := (dihedralMatrix 2 (by decide)).Group

/-- The Coxeter system of type `A₂` (the symmetric group `S₃`). -/
abbrev a2 := dcs 3 (by decide)

/-- The group of type `A₂`. -/
abbrev WC := (dihedralMatrix 3 (by decide)).Group

section General

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

theorem simple_mem_parabolicSubgroup {J : Set B} {i : B} (hi : i ∈ J) :
    cs.simple i ∈ cs.parabolicSubgroup J :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

theorem parabolicSubgroup_empty : cs.parabolicSubgroup ∅ = ⊥ := by
  rw [parabolicSubgroup, Set.image_empty, Subgroup.closure_empty]

theorem parabolicSubgroup_univ : cs.parabolicSubgroup Set.univ = ⊤ := by
  rw [parabolicSubgroup, Set.image_univ, cs.subgroup_closure_range_simple]

theorem mem_parabolicSubgroup_singleton {i : B} {u : W} :
    u ∈ cs.parabolicSubgroup {i} ↔ u = 1 ∨ u = cs.simple i := by
  rw [parabolicSubgroup, Set.image_singleton, Subgroup.mem_closure_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
    · left
      rw [zpow_mul, zpow_two, cs.simple_mul_simple_self, one_zpow]
    · right
      rw [zpow_add_one, zpow_mul, zpow_two, cs.simple_mul_simple_self, one_zpow, one_mul]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

theorem finite_parabolicSubgroup_singleton (i : B) : Finite (cs.parabolicSubgroup {i}) := by
  have h : (cs.parabolicSubgroup {i} : Set W) ⊆ {1, cs.simple i} := fun u hu =>
    (mem_parabolicSubgroup_singleton cs).mp hu
  exact ((Set.toFinite _).subset h).to_subtype

theorem parabolicLongestElement_spec (J : Set B) (hJ : Finite (cs.parabolicSubgroup J)) :
    cs.parabolicLongestElement J hJ ∈ cs.parabolicSubgroup J ∧
      ∀ v ∈ cs.parabolicSubgroup J, cs.length v ≤ cs.length (cs.parabolicLongestElement J hJ) :=
  (Set.exists_max_image (cs.parabolicSubgroup J : Set W) cs.length
    (Set.toFinite (cs.parabolicSubgroup J : Set W))
    ⟨1, (cs.parabolicSubgroup J).one_mem⟩).choose_spec

end General

theorem affA1_not_finite : ¬ Finite WA := by
  intro hfin
  have h := orderOf_map_dvd (realise 0 (by decide)) (affA1.simple 0 * affA1.simple 1)
  simp only [map_mul, realise_simple, sr_mul_sr] at h
  have h2 : orderOf (affA1.simple 0 * affA1.simple 1) = 0 := by simpa [orderOf_r_one] using h
  exact (orderOf_pos (affA1.simple 0 * affA1.simple 1)).ne' h2

theorem a1a1_comm : a1a1.simple 0 * a1a1.simple 1 = a1a1.simple 1 * a1a1.simple 0 := by
  have h : (a1a1.simple 0 * a1a1.simple 1) ^ 2 = 1 := by
    simpa [dihedralMatrix] using a1a1.simple_mul_simple_pow 0 1
  rw [pow_two, mul_eq_one_iff_eq_inv, mul_inv_rev, a1a1.inv_simple, a1a1.inv_simple] at h
  exact h

theorem a1a1_length_s0s1 : a1a1.length (a1a1.simple 0 * a1a1.simple 1) = 2 := by
  have hle := a1a1.length_mul_le (a1a1.simple 0) (a1a1.simple 1)
  have hpar := a1a1.length_mul_mod_two (a1a1.simple 0) (a1a1.simple 1)
  have hne : a1a1.length (a1a1.simple 0 * a1a1.simple 1) ≠ 0 := by
    rw [Ne, a1a1.length_eq_zero_iff]
    intro h
    have h' := congrArg (realise 2 (by decide)) h
    rw [map_mul, map_one, realise_simple, realise_simple, sr_mul_sr] at h'
    exact absurd h' (by decide)
  simp only [CoxeterSystem.length_simple] at hle hpar
  omega

theorem a2_braid :
    a2.simple 0 * a2.simple 1 * a2.simple 0 = a2.simple 1 * a2.simple 0 * a2.simple 1 := by
  have h : (a2.simple 0 * a2.simple 1) ^ 3 = 1 := by
    simpa [dihedralMatrix] using a2.simple_mul_simple_pow 0 1
  have h' : a2.simple 0 * a2.simple 1 * a2.simple 0 *
      (a2.simple 1 * a2.simple 0 * a2.simple 1) = 1 := by
    rw [← h, pow_succ, pow_succ, pow_one]
    simp only [mul_assoc]
  rw [mul_eq_one_iff_eq_inv, mul_inv_rev, mul_inv_rev, a2.inv_simple, a2.inv_simple,
    ← mul_assoc] at h'
  exact h'

theorem a2_cases (w : WC) :
    w = 1 ∨ w = a2.simple 0 ∨ w = a2.simple 1 ∨ w = a2.simple 0 * a2.simple 1 ∨
      w = a2.simple 1 * a2.simple 0 ∨ w = a2.simple 0 * a2.simple 1 * a2.simple 0 := by
  refine a2.simple_induction_left (p := fun w => w = 1 ∨ w = a2.simple 0 ∨ w = a2.simple 1 ∨
    w = a2.simple 0 * a2.simple 1 ∨ w = a2.simple 1 * a2.simple 0 ∨
    w = a2.simple 0 * a2.simple 1 * a2.simple 0) w (Or.inl rfl) ?_
  intro w i hw
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl (mul_one _))
  · exact Or.inl (a2.simple_mul_simple_self 0)
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inl (a2.simple_mul_simple_cancel_left 0)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mul_assoc _ _ _).symm))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      (by rw [mul_assoc, a2.simple_mul_simple_cancel_left])))))
  · exact Or.inr (Or.inr (Or.inl (mul_one _)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inl (a2.simple_mul_simple_self 1)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rw [a2_braid, mul_assoc])))))
  · exact Or.inr (Or.inl (a2.simple_mul_simple_cancel_left 1))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      (by rw [a2_braid, mul_assoc, a2.simple_mul_simple_cancel_left]))))

theorem a2_finite_univ : Finite (a2.parabolicSubgroup Set.univ) := by
  have h : (Set.univ : Set WC) ⊆ {1, a2.simple 0, a2.simple 1, a2.simple 0 * a2.simple 1,
      a2.simple 1 * a2.simple 0, a2.simple 0 * a2.simple 1 * a2.simple 0} :=
    fun w _ => a2_cases w
  have : Finite WC := Set.finite_univ_iff.mp ((Set.toFinite _).subset h)
  infer_instance

theorem a2_length_s0s1s0 : a2.length (a2.simple 0 * a2.simple 1 * a2.simple 0) = 3 := by
  have hle := a2.length_mul_le (a2.simple 0 * a2.simple 1) (a2.simple 0)
  have hle' := a2.length_mul_le (a2.simple 0) (a2.simple 1)
  have hpar := a2.length_mul_mod_two (a2.simple 0 * a2.simple 1) (a2.simple 0)
  have hpar' := a2.length_mul_mod_two (a2.simple 0) (a2.simple 1)
  have hne : a2.length (a2.simple 0 * a2.simple 1 * a2.simple 0) ≠ 1 := by
    rw [Ne, a2.length_eq_one_iff]
    rintro ⟨i, hi⟩
    have h' := congrArg (realise 3 (by decide)) hi
    simp only [map_mul, realise_simple] at h'
    revert h'
    fin_cases i <;> decide
  simp only [CoxeterSystem.length_simple] at hle hle' hpar hpar'
  omega

/-- In `S₃ = W(A₂)`, the longest element `w_I` for `I = S` is `w₀ = s₀ s₁ s₀`.
Catalogue: rt-def-longest-element-parabolic-subgroup-coxeter-group. -/
theorem parabolicLongestElement_univ_a2 :
    a2.parabolicLongestElement Set.univ a2_finite_univ =
      a2.simple 0 * a2.simple 1 * a2.simple 0 := by
  have hmem : ∀ x, x ∈ a2.parabolicSubgroup Set.univ := fun x => by
    rw [parabolicSubgroup_univ]; exact Subgroup.mem_top x
  have hle := (parabolicLongestElement_spec a2 Set.univ a2_finite_univ).2 _
    (hmem (a2.simple 0 * a2.simple 1 * a2.simple 0))
  rw [a2_length_s0s1s0] at hle
  generalize a2.parabolicLongestElement Set.univ a2_finite_univ = w₀ at hle ⊢
  have h2 : ∀ i j : Fin 2, a2.length (a2.simple i * a2.simple j) ≤ 2 := fun i j => by
    have := a2.length_mul_le (a2.simple i) (a2.simple j)
    simp only [CoxeterSystem.length_simple] at this
    omega
  rcases a2_cases w₀ with rfl | rfl | rfl | rfl | rfl | rfl
  · simp at hle
  · rw [a2.length_simple] at hle; omega
  · rw [a2.length_simple] at hle; omega
  · have := h2 0 1; omega
  · have := h2 1 0; omega
  · rfl

section General

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Degenerate case: `W_∅` has rank `0`.
Catalogue: rt-def-parabolic-subgroup. -/
theorem parabolicRank_empty : cs.parabolicRank ∅ = 0 := by
  rw [parabolicRank, Set.image_empty, ENat.card_eq_zero_iff_empty]
  infer_instance

/-- The parabolic subgroup `W_{s}` of a single vertex has rank `1` (it has order `2`).
Catalogue: rt-def-parabolic-subgroup. -/
theorem parabolicRank_singleton (i : B) : cs.parabolicRank {i} = 1 := by
  rw [parabolicRank, Set.image_singleton, ENat.card_eq_one_iff_unique]
  exact ⟨inferInstance⟩

/-- Degenerate case: `∅` is finitary (`W_∅ = {1}`).
Catalogue: rt-def-finitary-subset-s. -/
theorem isFinitary_empty : cs.IsFinitary ∅ := by
  have h : (cs.parabolicSubgroup ∅ : Set W) ⊆ {1} := fun u hu => by
    rw [parabolicSubgroup_empty] at hu
    exact Subgroup.mem_bot.mp hu
  exact ((Set.toFinite _).subset h).to_subtype

/-- A single vertex is finitary (`W_{s} = {1, s}`).
Catalogue: rt-def-finitary-subset-s. -/
theorem isFinitary_singleton (i : B) : cs.IsFinitary {i} :=
  finite_parabolicSubgroup_singleton cs i

/-- Degenerate case: for `J = ∅` every element lies in `𝒲`.
Catalogue: rt-def-normalizer-subgroup-finite-parabolic-subgroup. -/
theorem relativeNormalizer_empty : cs.relativeNormalizer ∅ = Set.univ := by
  refine Set.eq_univ_of_forall fun w => ⟨?_, ?_⟩
  · rw [Subgroup.mem_normalizer_iff, parabolicSubgroup_empty]
    intro h
    simp only [Subgroup.mem_bot]
    constructor
    · rintro rfl
      simp
    · intro h'
      simpa using h'
  · intro u hu
    rw [parabolicSubgroup_empty, Subgroup.mem_bot] at hu
    rw [hu, mul_one]

/-- Non-instance: `s_i` normalises `W_{i}` but is not minimal in `s_i W_{i} = {s_i, 1}`.
Catalogue: rt-def-normalizer-subgroup-finite-parabolic-subgroup. -/
theorem simple_notMem_relativeNormalizer_singleton (i : B) :
    cs.simple i ∉ cs.relativeNormalizer {i} := by
  rintro ⟨-, h⟩
  have := h (cs.simple i) (simple_mem_parabolicSubgroup cs (Set.mem_singleton i))
  rw [cs.simple_mul_simple_self, cs.length_one, cs.length_simple] at this
  omega

/-- Degenerate case: `1 ≤ x` for every sequence `x` (delete every letter).
Catalogue: rt-not-w-x-element-expressible-subsequence-sequence. -/
theorem isSubwordExpressible_one (x : List B) : cs.IsSubwordExpressible 1 x :=
  ⟨[], List.nil_sublist x, cs.wordProd_nil⟩

end General

/-- In `S₃ = W(A₂)` the full set `S = {s₀, s₁}` has rank `2`: the count of its simple
reflections, not the order `6` of `W_S`.
Catalogue: rt-def-parabolic-subgroup. -/
theorem parabolicRank_univ_a2 : a2.parabolicRank Set.univ = 2 := by
  have hinj : Function.Injective a2.simple := fun i j h =>
    dcs_simple_inj 3 (by decide) (by decide) h
  rw [parabolicRank, Set.image_univ, ← ENat.card_congr (Equiv.ofInjective _ hinj)]
  simp [ENat.card_eq_coe_fintype_card]

/-- In `S₃ = W(A₂)` the full set `S = {s₀, s₁}` (two vertices joined by an edge of label
`3`) is finitary: `W_S = S₃` is finite.
Catalogue: rt-def-finitary-subset-s. -/
theorem a2_isFinitary_univ : a2.IsFinitary Set.univ := a2_finite_univ

/-- In `S₃ = W(A₂)` with `J = S`, every `w` normalises `W_S = W`, but only `1` is minimal
in `w W_S = W`; so `𝒲 = {1}`.
Catalogue: rt-def-normalizer-subgroup-finite-parabolic-subgroup. -/
theorem a2_relativeNormalizer_univ : a2.relativeNormalizer Set.univ = {1} := by
  ext w
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    have := h w⁻¹ (by rw [parabolicSubgroup_univ]; exact Subgroup.mem_top _)
    rw [mul_inv_cancel, a2.length_one] at this
    exact a2.length_eq_zero_iff.mp (by omega)
  · rintro rfl
    refine ⟨Subgroup.one_mem _, fun u _ => ?_⟩
    rw [a2.length_one]
    exact Nat.zero_le _

/-- In `S₃`, `s₀ s₁ ≤ s₀ s₀ s₁`: keep the second and third letters (no prefix of
`s₀ s₀ s₁` has product `s₀ s₁`).
Catalogue: rt-not-w-x-element-expressible-subsequence-sequence. -/
theorem a2_s0s1_isSubwordExpressible :
    a2.IsSubwordExpressible (a2.simple 0 * a2.simple 1) [0, 0, 1] :=
  ⟨[0, 1], by decide, by simp [CoxeterSystem.wordProd]⟩

/-- Non-instance: in `Ã₁` the full set `S` (two vertices, a finite index set) is not finitary.
Catalogue: rt-def-finitary-subset-s. -/
theorem not_isFinitary_univ_affineA1 : ¬ affA1.IsFinitary Set.univ := by
  intro h
  rw [IsFinitary, parabolicSubgroup_univ] at h
  exact affA1_not_finite (Finite.of_equiv _ Subgroup.topEquiv.toEquiv)

/-- In `A₁ × A₁`, `s₁` commutes with `s₀` and is minimal in `s₁ W_{0}`, so `s₁ ∈ 𝒲`.
Catalogue: rt-def-normalizer-subgroup-finite-parabolic-subgroup. -/
theorem a1a1_simple_one_mem_relativeNormalizer :
    a1a1.simple 1 ∈ a1a1.relativeNormalizer {0} := by
  have hconj : ∀ h : WB,
      a1a1.simple 1 * (a1a1.simple 1 * h * a1a1.simple 1) * a1a1.simple 1 = h := by
    intro h
    simp only [mul_assoc, a1a1.simple_mul_simple_self, mul_one,
      a1a1.simple_mul_simple_cancel_left]
  have hs0 : a1a1.simple 1 * a1a1.simple 0 * a1a1.simple 1 = a1a1.simple 0 := by
    rw [← a1a1_comm, mul_assoc, a1a1.simple_mul_simple_self, mul_one]
  refine ⟨?_, ?_⟩
  · rw [Subgroup.mem_normalizer_iff]
    intro h
    rw [mem_parabolicSubgroup_singleton, mem_parabolicSubgroup_singleton, a1a1.inv_simple]
    constructor
    · rintro (rfl | rfl)
      · left
        rw [mul_one, a1a1.simple_mul_simple_self]
      · right
        exact hs0
    · rintro (h1 | h1)
      · left
        rw [← hconj h, h1, mul_one, a1a1.simple_mul_simple_self]
      · right
        rw [← hconj h, h1, hs0]
  · intro u hu
    rcases (mem_parabolicSubgroup_singleton a1a1).mp hu with rfl | rfl
    · simp
    · rw [← a1a1_comm, a1a1_length_s0s1, a1a1.length_simple]
      omega

/-- Non-instance: in `S₃ = W(A₂)`, `s₁` is minimal in `s₁ W_{0}` but does not normalise
`W_{0} = {1, s₀}` (`s₁ s₀ s₁ ∉ {1, s₀}`), so `s₁ ∉ 𝒲`.
Catalogue: rt-def-normalizer-subgroup-finite-parabolic-subgroup. -/
theorem a2_simple_one_notMem_relativeNormalizer :
    a2.simple 1 ∉ a2.relativeNormalizer {0} := by
  rintro ⟨hN, -⟩
  have h := (Subgroup.mem_normalizer_iff.mp hN (a2.simple 0)).mp
    (simple_mem_parabolicSubgroup a2 (Set.mem_singleton 0))
  rw [mem_parabolicSubgroup_singleton, a2.inv_simple] at h
  rcases h with h | h <;> have h' := congrArg (realise 3 (by decide)) h <;>
    simp only [map_mul, map_one, realise_simple] at h' <;> revert h' <;> decide

/-- Test (source: `W` infinite with two `u`-orbits on `S - J`): in `Ã₁` with `u = 1` and
`J = ∅`, `K` consists of both orbits `{s₀}` and `{s₁}`.
Catalogue: rt-def-index-set-k-u-orbits-extending-j-finite-parabolic. -/
theorem extendingOrbits_one_affineA1 :
    affA1.extendingOrbits 1 ∅ = {{0}, {1}} := by
  have hfin : ∀ i : Fin 2, Finite (affA1.parabolicSubgroup (∅ ∪ {i})) := fun i => by
    rw [Set.empty_union]
    exact finite_parabolicSubgroup_singleton affA1 i
  ext k
  constructor
  · rintro ⟨⟨i, -, rfl⟩, -⟩
    rw [orbit_one 0 (by decide) (by decide) i]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨⟨0, Set.notMem_empty 0, (orbit_one 0 (by decide) (by decide) 0).symm⟩,
        fun j _ => Set.notMem_empty j, hfin 0⟩
    · exact ⟨⟨1, Set.notMem_empty 1, (orbit_one 0 (by decide) (by decide) 1).symm⟩,
        fun j _ => Set.notMem_empty j, hfin 1⟩

/-- Test (source: `W` infinite with one `u`-orbit on `S - J` gives `K = ∅`): in `Ã₁` with `u`
the swap of `s₀, s₁` and `J = ∅`, `K` is empty.
Catalogue: rt-def-index-set-k-u-orbits-extending-j-finite-parabolic. -/
theorem extendingOrbits_swap_affineA1 : affA1.extendingOrbits swapA ∅ = ∅ := by
  ext k
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨i, -, rfl⟩, -, hfin⟩
  rw [orbit_swapAut 0 (by decide) i, Set.empty_union, parabolicSubgroup_univ] at hfin
  exact affA1_not_finite (Finite.of_equiv _ Subgroup.topEquiv.toEquiv)

/-- Test (source: `W` infinite with one `u`-orbit on `S - J` gives `K = ∅`): in `Ã₁` with
`u = 1` and `J = {s₀}`, the one orbit `{s₁}` on `S - J` gives `W_{J ∪ {s₁}} = W`, infinite, so
`K` is empty.
Catalogue: rt-def-index-set-k-u-orbits-extending-j-finite-parabolic. -/
theorem affA1_extendingOrbits_zero : affA1.extendingOrbits 1 {0} = ∅ := by
  ext k
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨i, hi, rfl⟩, -, hfin⟩
  rw [orbit_one 0 (by decide) (by decide) i] at hfin
  have hu : ({0} : Set (Fin 2)) ∪ {i} = Set.univ := by
    ext j
    fin_cases i <;> fin_cases j <;> simp_all
  rw [hu, parabolicSubgroup_univ] at hfin
  exact affA1_not_finite (Finite.of_equiv _ Subgroup.topEquiv.toEquiv)

/-- Test (source: an orbit `k` on `S - J` lies in `K` only if `W_{J ∪ k}` is finite): in the
infinite dihedral group `U₂` with `u = 1` and `J = {s₀}`, the one orbit `{s₁}` on `S - J` gives
`W_{J ∪ k} = U₂`, which is infinite, so `K` is empty.
Catalogue: rt-def-index-set-k-u-orbits-extending-j-finite-parabolic. -/
theorem extendingOrbits_one_singleton_infiniteDihedral :
    CoxeterMatrix.infiniteDihedral.toCoxeterSystem.extendingOrbits 1 {0} = ∅ := by
  have hinf : ¬ Finite CoxeterMatrix.infiniteDihedral.Group := by
    intro hfin
    let f : CoxeterMatrix.infiniteDihedral.Group →* DihedralGroup 0 :=
      CoxeterMatrix.infiniteDihedral.toCoxeterSystem.lift
        ⟨fun i => sr ((i : ℕ) : ZMod 0), by
          intro i i'
          fin_cases i <;> fin_cases i' <;>
            simp [CoxeterMatrix.infiniteDihedral, sr_mul_sr]⟩
    have hf : ∀ i, f (CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple i) =
        sr ((i : ℕ) : ZMod 0) := CoxeterSystem.lift_apply_simple _ _
    have h := orderOf_map_dvd f (CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple 0 *
      CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple 1)
    simp only [map_mul, hf, sr_mul_sr] at h
    have h2 : orderOf (CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple 0 *
        CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple 1) = 0 := by
      simpa [orderOf_r_one] using h
    exact (orderOf_pos _).ne' h2
  ext k
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨i, hi, rfl⟩, -, hfin⟩
  have hi1 : i = 1 := by
    fin_cases i
    · exact absurd rfl hi
    · rfl
  subst hi1
  have huniv : ({0} ∪ {j | ∃ n : ℤ, ((1 : MulAut CoxeterMatrix.infiniteDihedral.Group) ^ n)
      (CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple 1) =
        CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple j} : Set (Fin 2)) = Set.univ := by
    refine Set.eq_univ_of_forall fun j => ?_
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr ⟨0, rfl⟩
  rw [huniv, parabolicSubgroup_univ] at hfin
  exact hinf (Finite.of_equiv _ Subgroup.topEquiv.toEquiv)

/-- Non-instance: an orbit meeting `J` is not in `K`: in `A₁ × A₁` with `u = 1`, `J = {s₀}`,
`{s₀} ∉ K` (though `W_{J ∪ {s₀}}` is finite).
Catalogue: rt-def-index-set-k-u-orbits-extending-j-finite-parabolic. -/
theorem singleton_notMem_extendingOrbits_a1a1 :
    ({0} : Set (Fin 2)) ∉ a1a1.extendingOrbits 1 {0} := by
  rintro ⟨⟨i, hi, heq⟩, -⟩
  rw [orbit_one 2 (by decide) (by decide) i] at heq
  exact hi (Set.singleton_eq_singleton_iff.mp heq).symm

/-- Characterisation, easiest instance: in `S₃`, `s₁ ≤ s₀ s₁` (delete the first letter).
Catalogue: rt-not-w-x-element-expressible-subsequence-sequence. -/
theorem a2_simple_one_isSubwordExpressible : a2.IsSubwordExpressible (a2.simple 1) [0, 1] := by
  have hw : a2.wordProd [1] = a2.simple 1 := by simp [CoxeterSystem.wordProd]
  exact ⟨[1], by simp, hw⟩

/-- Non-instance: in `S₃`, `s₁ ≰ s₀`: the subsequences of `s₀` express only `1` and `s₀`.
Catalogue: rt-not-w-x-element-expressible-subsequence-sequence. -/
theorem a2_simple_one_not_isSubwordExpressible : ¬ a2.IsSubwordExpressible (a2.simple 1) [0] := by
  rintro ⟨y, hy, hw⟩
  rcases List.sublist_singleton.mp hy with rfl | rfl
  · rw [a2.wordProd_nil] at hw
    have h' := congrArg (realise 3 (by decide)) hw
    rw [map_one, realise_simple] at h'
    exact absurd h' (by decide)
  · simp only [CoxeterSystem.wordProd, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] at hw
    exact absurd (dcs_simple_inj 3 (by decide) (by decide) hw) (by decide)

/-- In `S₇` (`a = 2, n = 3, b = 2`), `A = {s₁}` (index `0`).
Catalogue: rt-con-decomposition-w-s-n-b-blocks-m-b-parabolic-subgroups-w-w-m-w. -/
theorem leftBlock_two_three_two :
    ∀ i : Fin (2 + 3 + 2 - 1), i ∈ WeylGroupA.leftBlock 2 3 2 ↔ (i : ℕ) = 0 := by
  simp only [WeylGroupA.leftBlock, Set.mem_ofPred_eq]
  decide

/-- In `S₇` (`a = 2, n = 3, b = 2`), `M = {s₃, s₄}` (indices `2, 3`).
Catalogue: rt-con-decomposition-w-s-n-b-blocks-m-b-parabolic-subgroups-w-w-m-w. -/
theorem middleBlock_two_three_two :
    ∀ i : Fin (2 + 3 + 2 - 1), i ∈ WeylGroupA.middleBlock 2 3 2 ↔ (i : ℕ) = 2 ∨ (i : ℕ) = 3 := by
  simp only [WeylGroupA.middleBlock, Set.mem_ofPred_eq]
  decide

/-- In `S₇` (`a = 2, n = 3, b = 2`), `B = {s₆}` (index `5`).
Catalogue: rt-con-decomposition-w-s-n-b-blocks-m-b-parabolic-subgroups-w-w-m-w. -/
theorem rightBlock_two_three_two :
    ∀ i : Fin (2 + 3 + 2 - 1), i ∈ WeylGroupA.rightBlock 2 3 2 ↔ (i : ℕ) = 5 := by
  simp only [WeylGroupA.rightBlock, Set.mem_ofPred_eq]
  decide

/-- Degenerate case: for `n = 1` the block `M` is empty (`S₁` is trivial).
Catalogue: rt-con-decomposition-w-s-n-b-blocks-m-b-parabolic-subgroups-w-w-m-w. -/
theorem middleBlock_one (a b : ℕ) : WeylGroupA.middleBlock a 1 b = ∅ := by
  ext i
  simp only [WeylGroupA.middleBlock, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
  omega

/-- In `S₅` (`a = 1, n = 2, b = 2`), `M = {s₂}` (index `1`), not `{s₂, s₃}`.
Catalogue: rt-con-decomposition-w-s-n-b-blocks-m-b-parabolic-subgroups-w-w-m-w. -/
theorem middleBlock_one_two_two :
    ∀ i : Fin (1 + 2 + 2 - 1), i ∈ WeylGroupA.middleBlock 1 2 2 ↔ (i : ℕ) = 1 := by
  simp only [WeylGroupA.middleBlock, Set.mem_ofPred_eq]
  decide

/-- Characterisation: the embedding `S_n → S_{a+n+b}` lands in `W_M`.
Catalogue: rt-con-decomposition-w-s-n-b-blocks-m-b-parabolic-subgroups-w-w-m-w. -/
theorem middleEmbedding_range_le (a n b : ℕ) :
    (WeylGroupA.middleEmbedding a n b).range ≤
      (CoxeterMatrix.A (a + n + b - 1)).toCoxeterSystem.parabolicSubgroup
        (WeylGroupA.middleBlock a n b) := by
  rintro _ ⟨w, rfl⟩
  refine (CoxeterMatrix.A (n - 1)).toCoxeterSystem.simple_induction_left
    (p := fun w => WeylGroupA.middleEmbedding a n b w ∈
      (CoxeterMatrix.A (a + n + b - 1)).toCoxeterSystem.parabolicSubgroup
        (WeylGroupA.middleBlock a n b)) w ?_ ?_
  · rw [map_one]
    exact Subgroup.one_mem _
  · intro w i hw
    have hi := i.isLt
    have hs : WeylGroupA.middleEmbedding a n b ((CoxeterMatrix.A (n - 1)).toCoxeterSystem.simple i) =
        (CoxeterMatrix.A (a + n + b - 1)).toCoxeterSystem.simple ⟨a + i, by omega⟩ :=
      CoxeterSystem.lift_apply_simple _ _ i
    rw [map_mul, hs]
    refine Subgroup.mul_mem _ (Subgroup.subset_closure ⟨⟨a + i, by omega⟩, ?_, rfl⟩) hw
    simp only [WeylGroupA.middleBlock, Set.mem_ofPred_eq]
    omega

/-- Degenerate case `m = 0`: Williamson's word is `w_M`.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem williamsonWord_nil (a n b : ℕ) (wM : List (Fin (a + n + b - 1))) :
    WeylGroupA.williamsonWord a n b wM [] = wM := by
  simp [WeylGroupA.williamsonWord]

/-- In `S₄` (`a = 1, n = 2, b = 1`), one block `(w_1, u_1, v_1) = (s₂, s₁, s₃)` before
`w_M = s₂` gives the word `s₂ s₁ s₃ s₂`: `w_1`, then `u_1`, then `v_1`, then `w_M`.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem williamsonWord_one_block :
    WeylGroupA.williamsonWord 1 2 1 [⟨1, by decide⟩]
        [([⟨1, by decide⟩], [⟨0, by decide⟩], [⟨2, by decide⟩])] =
      [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩] := by
  decide

/-- The blocks are read right to left, `w = w_2 u_2 v_2 w_1 u_1 v_1 w_M`: for
`(w_1, u_1, v_1) = (s₁, ∅, ∅)`, `(w_2, u_2, v_2) = (s₂, ∅, ∅)`, `w_M = ∅`, the word is `s₂ s₁`.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem williamsonWord_order :
    WeylGroupA.williamsonWord 1 1 1 [] [([⟨0, by decide⟩], [], []), ([⟨1, by decide⟩], [], [])] =
      [⟨1, by decide⟩, ⟨0, by decide⟩] := by
  decide

/-- Degenerate case: the empty block with `a_i = b_i = 0` satisfies the laws.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem isWilliamsonBlock_nil (a n b A B : ℕ) :
    WeylGroupA.IsWilliamsonBlock a n b ([], [], []) 0 0 A B :=
  ⟨Or.inl rfl, fun _ => ⟨0, Nat.zero_le _, rfl⟩, fun _ => ⟨0, Nat.zero_le _, rfl⟩, rfl, rfl⟩

/-- In `S₇` (`a = 2, n = 3, b = 2`), a block with `a_i = 0`, `b_i = 1` may be
`w_i = s₄` (of the second family `id, s₄, s₃ s₄`), `u_i = ∅`, `v_i = s₅`.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem isWilliamsonBlock_second_family :
    WeylGroupA.IsWilliamsonBlock 2 3 2 ([⟨3, by decide⟩], [], [⟨4, by decide⟩]) 0 1 0 0 :=
  ⟨Or.inl rfl, fun h => absurd h (by decide), fun _ => ⟨1, by decide, by decide⟩, by decide,
    by decide⟩

/-- In `S₇` (`a = 2, n = 3, b = 2`), the first block with `a_1 = 2`, `b_1 = 0` may be
`w_1 = s₄ s₃` (a minimal representative of `W_M / W_{M' ∪ {s₄}}`), `u_1 = (s₂ s₁)(s₂)`, `v_1 = ∅`.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem isWilliamsonBlock_example :
    WeylGroupA.IsWilliamsonBlock 2 3 2
      ([⟨3, by decide⟩, ⟨2, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], [])
      2 0 0 0 :=
  ⟨Or.inr rfl, fun _ => ⟨2, by decide, by decide⟩, fun h => absurd h (by decide), by decide,
    by decide⟩

/-- Non-instance: in `S₇` (`a = 2, n = 3, b = 2`), for `a_i = 0` the word `u_i` is empty, so
`u = s₃` is not allowed.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem not_isWilliamsonBlock_example :
    ¬ WeylGroupA.IsWilliamsonBlock 2 3 2 ([], [⟨2, by decide⟩], []) 0 0 0 0 :=
  fun h => absurd h.2.2.2.1 (by decide)

/-- Non-instance: no block has `a_i` and `b_i` both non-zero (after Williamson's simplification
one of them vanishes).
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem not_isWilliamsonBlock_both (a n b A B : ℕ)
    (p : List (Fin (a + n + b - 1)) × List (Fin (a + n + b - 1)) × List (Fin (a + n + b - 1))) :
    ¬ WeylGroupA.IsWilliamsonBlock a n b p 1 1 A B := by
  rintro ⟨h | h, -⟩ <;> exact absurd h one_ne_zero

/-- Non-instance: in `S₇` (`a = 2, n = 3, b = 2`) with `b_i = 0`, `w_i = s₃ s₄` is not one of
`id, s₃, s₄ s₃` (it is a representative of the other coset space).
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem not_isWilliamsonBlock_wrong_coset :
    ¬ WeylGroupA.IsWilliamsonBlock 2 3 2
      ([⟨2, by decide⟩, ⟨3, by decide⟩], [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], [])
      2 0 0 0 := by
  rintro ⟨-, h, -⟩
  obtain ⟨k, hk, he⟩ := h rfl
  revert he
  interval_cases k <;> decide

/-- Test (Williamson, Example 5.2: `a = 4`, `a_1 = 2`, `a_3 = a_5 = 1`, the other `a_i = 0`):
`u_1 = (s₄ s₃)(s₄)`, `u_3 = (s₄ s₃ s₂)`, `u_5 = (s₄ s₃ s₂ s₁)`.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem williamsonU_example :
    WeylGroupA.williamsonU 4 0 2 = [4, 3, 4] ∧ WeylGroupA.williamsonU 4 2 1 = [4, 3, 2] ∧
      WeylGroupA.williamsonU 4 3 1 = [4, 3, 2, 1] := by
  decide

/-- Test (Williamson, Example 5.2: `a = n = 4`, `b_2 = b_4 = b_6 = 2`, the other `b_i = 0`):
`v_2 = (s₈ s₉)(s₈)`, `v_4 = (s₈ ⋯ s₁₁)(s₈ ⋯ s₁₀)`, `v_6 = (s₈ ⋯ s₁₃)(s₈ ⋯ s₁₂)`.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem williamsonV_example :
    WeylGroupA.williamsonV 4 4 0 2 = [8, 9, 8] ∧
      WeylGroupA.williamsonV 4 4 2 2 = [8, 9, 10, 11, 8, 9, 10] ∧
      WeylGroupA.williamsonV 4 4 4 2 = [8, 9, 10, 11, 12, 13, 8, 9, 10, 11, 12] := by
  decide

/-- `M = {s₂}` in `S₄` (`a = 1, n = 2, b = 1`). -/
theorem middleBlock_one_two_one :
    WeylGroupA.middleBlock 1 2 1 = {⟨1, by decide⟩} := by
  ext i
  simp only [WeylGroupA.middleBlock, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]
  omega

/-- In `S₄` (`a = 1, n = 2, b = 1`), `w_M = s₂` with the blocks
`(w_1, u_1, v_1) = (s₂, s₁, ∅)`, `(w_2, u_2, v_2) = (s₂, ∅, s₃)` and exponents
`(a_1, b_1) = (1, 0)`, `(a_2, b_2) = (0, 1)` are Williamson data; the word is `s₂ s₃ s₂ s₁ s₂`.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem isWilliamsonData_example :
    WeylGroupA.IsWilliamsonData 1 2 1 [⟨1, by decide⟩]
      [([⟨1, by decide⟩], [⟨0, by decide⟩], []), ([⟨1, by decide⟩], [], [⟨2, by decide⟩])]
      [(1, 0), (0, 1)] ∧
    WeylGroupA.williamsonWord 1 2 1 [⟨1, by decide⟩]
      [([⟨1, by decide⟩], [⟨0, by decide⟩], []), ([⟨1, by decide⟩], [], [⟨2, by decide⟩])] =
      [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] := by
  set cs := (CoxeterMatrix.A (1 + 2 + 1 - 1)).toCoxeterSystem
  have hM : Finite (cs.parabolicSubgroup (WeylGroupA.middleBlock 1 2 1)) := by
    rw [middleBlock_one_two_one]
    exact finite_parabolicSubgroup_singleton cs _
  refine ⟨⟨?_, ⟨hM, ?_⟩, rfl, rfl, rfl, ?_⟩, by decide⟩
  · rw [CoxeterSystem.IsReduced, cs.wordProd_singleton, cs.length_simple]
    rfl
  · rw [cs.wordProd_singleton]
    obtain ⟨hmem, hmax⟩ := parabolicLongestElement_spec cs _ hM
    have hs := hmax (cs.simple ⟨1, by decide⟩)
      (simple_mem_parabolicSubgroup cs (by rw [middleBlock_one_two_one]; rfl))
    generalize cs.parabolicLongestElement (WeylGroupA.middleBlock 1 2 1) hM = w at hmem hs ⊢
    rw [middleBlock_one_two_one, mem_parabolicSubgroup_singleton] at hmem
    rcases hmem with rfl | rfl
    · rw [cs.length_simple, cs.length_one] at hs
      omega
    · rfl
  · intro i hb he
    simp only [List.length_cons, List.length_nil] at hb
    interval_cases i
    · exact ⟨Or.inr rfl, fun _ => ⟨1, le_rfl, rfl⟩, fun h => absurd h one_ne_zero, rfl, rfl⟩
    · exact ⟨Or.inl rfl, fun h => absurd h one_ne_zero, fun _ => ⟨1, le_rfl, rfl⟩, rfl, rfl⟩

/-- Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem not_isWilliamsonData_s1s1 :
    ¬ WeylGroupA.IsWilliamsonData 0 3 0 [⟨0, by decide⟩, ⟨0, by decide⟩] [] [] := by
  rintro ⟨h, -⟩
  rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_singleton,
    CoxeterSystem.simple_mul_simple_self, CoxeterSystem.length_one] at h
  exact absurd h (by decide)

/-- Non-instance: in `S₂` (`a = b = 0`, `n = 2`), `w_M = s₁ s₁ s₁` has product `s₁ = w_M` but is
not reduced, so it is not Williamson data.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem not_isWilliamsonData_not_reduced :
    ¬ WeylGroupA.IsWilliamsonData 0 2 0 [⟨0, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩] [] [] := by
  rintro ⟨h, -⟩
  rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_cons, CoxeterSystem.wordProd_cons,
    CoxeterSystem.wordProd_singleton, CoxeterSystem.simple_mul_simple_cancel_left,
    CoxeterSystem.length_simple] at h
  exact absurd h (by decide)

/-- Non-instance: in `S₂` (`a = b = 0`, `n = 2`), the empty word is reduced but its product `1` is
not the longest element `s₁` of `W_M = {1, s₁}`, so it is not Williamson data.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem not_isWilliamsonData_not_longest : ¬ WeylGroupA.IsWilliamsonData 0 2 0 [] [] [] := by
  rintro ⟨-, ⟨hM, h⟩, -⟩
  set cs := (CoxeterMatrix.A (0 + 2 + 0 - 1)).toCoxeterSystem
  have hs := (parabolicLongestElement_spec cs _ hM).2 (cs.simple ⟨0, by decide⟩)
    (simple_mem_parabolicSubgroup cs
      (by simp only [WeylGroupA.middleBlock, Set.mem_ofPred_eq]; decide))
  rw [← h, cs.wordProd_nil, cs.length_one, cs.length_simple] at hs
  omega

/-- Non-instance: in `S₄` (`a = 1, n = 2, b = 1`, `w_M = s₂`), two empty blocks with exponents
`(1, 0)`, `(0, 1)` meet every law but the block law: `u_1` must be `s₁`.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem not_isWilliamsonData_emptyBlocks :
    ¬ WeylGroupA.IsWilliamsonData 1 2 1 [⟨1, by omega⟩]
      [([], [], []), ([], [], [])] [(1, 0), (0, 1)] := by
  rintro ⟨-, -, -, -, -, h⟩
  exact absurd (h 0 (by decide) (by decide)).2.2.2.1 (by decide)

/-- Non-instance: in `S₄` (`a = 1, n = 2, b = 1`, `w_M = s₂`), one block `(∅, ∅, s₃)` with
exponents `(0, 1)` fails only `Σ a_i = a`, and one block `(∅, s₁, ∅)` with exponents `(1, 0)`
fails only `Σ b_i = b`.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem not_isWilliamsonData_sums :
    (¬ WeylGroupA.IsWilliamsonData 1 2 1 [⟨1, by omega⟩]
        [([], [], [⟨2, by omega⟩])] [(0, 1)]) ∧
    (¬ WeylGroupA.IsWilliamsonData 1 2 1 [⟨1, by omega⟩]
        [([], [⟨0, by omega⟩], [])] [(1, 0)]) := by
  constructor
  · rintro ⟨-, -, -, h, -⟩
    exact absurd h (by decide)
  · rintro ⟨-, -, -, -, h, -⟩
    exact absurd h (by decide)

/-- Non-instance: in `S₄` (`a = 1, n = 2, b = 1`, `w_M = s₂`), no blocks against the two
exponent pairs `(1, 0)`, `(0, 1)`: only the law of one pair per block fails.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem not_isWilliamsonData_length :
    ¬ WeylGroupA.IsWilliamsonData 1 2 1 [⟨1, by omega⟩] [] [(1, 0), (0, 1)] := by
  rintro ⟨-, -, h, -⟩
  exact absurd h (by decide)

/-- Non-instance: in `S₇` (`a = 2, n = 3, b = 2`) with `b_i = 0`, `w_i = s₅ s₄ s₃` would need
`k = 3` letters, beyond the bound `k ≤ n - 1 = 2`; every other law holds.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem not_isWilliamsonBlock_bound :
    ¬ WeylGroupA.IsWilliamsonBlock 2 3 2
      ([⟨4, by omega⟩, ⟨3, by omega⟩, ⟨2, by omega⟩],
       [⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩], []) 2 0 0 0 := by
  rintro ⟨-, h, -⟩
  obtain ⟨k, hk, he⟩ := h rfl
  revert he
  interval_cases k <;> decide

/-- In `S₄` (`a = 2, n = 2, b = 0`), `w_M = s₃` with the blocks `(∅, s₂, ∅)` and
`(∅, s₂ s₁, ∅)` and exponents `(1, 0)`, `(1, 0)` are Williamson data: the second `u` is `s₂ s₁`
because its partial sum is `A = a_1 = 1`.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem isWilliamsonData_twoLeft :
    WeylGroupA.IsWilliamsonData 2 2 0 [⟨2, by omega⟩]
      [([], [⟨1, by omega⟩], []), ([], [⟨1, by omega⟩, ⟨0, by omega⟩], [])]
      [(1, 0), (1, 0)] := by
  set cs := (CoxeterMatrix.A (2 + 2 + 0 - 1)).toCoxeterSystem
  have hMB : WeylGroupA.middleBlock 2 2 0 = {⟨2, by omega⟩} := by
    ext i
    simp only [WeylGroupA.middleBlock, Set.mem_ofPred_eq, Set.mem_singleton_iff, Fin.ext_iff]
    omega
  have hM : Finite (cs.parabolicSubgroup (WeylGroupA.middleBlock 2 2 0)) := by
    rw [hMB]
    exact finite_parabolicSubgroup_singleton cs _
  refine ⟨?_, ⟨hM, ?_⟩, rfl, rfl, rfl, ?_⟩
  · rw [CoxeterSystem.IsReduced, cs.wordProd_singleton, cs.length_simple]
    rfl
  · rw [cs.wordProd_singleton]
    obtain ⟨hmem, hmax⟩ := parabolicLongestElement_spec cs _ hM
    have hs := hmax (cs.simple ⟨2, by omega⟩)
      (simple_mem_parabolicSubgroup cs (by rw [hMB]; rfl))
    generalize cs.parabolicLongestElement (WeylGroupA.middleBlock 2 2 0) hM = w at hmem hs ⊢
    rw [hMB, mem_parabolicSubgroup_singleton] at hmem
    rcases hmem with rfl | rfl
    · rw [cs.length_simple, cs.length_one] at hs
      omega
    · rfl
  · intro i hb he
    simp only [List.length_cons, List.length_nil] at hb
    interval_cases i
    · exact ⟨Or.inr rfl, fun _ => ⟨0, Nat.zero_le _, rfl⟩, fun h => absurd h one_ne_zero, rfl,
        rfl⟩
    · exact ⟨Or.inr rfl, fun _ => ⟨0, Nat.zero_le _, rfl⟩, fun h => absurd h one_ne_zero, rfl,
        rfl⟩

/-- Non-instance: in `S₇` (`a = 2, n = 3, b = 2`) with `a_i = 0`, `b_i = 2`, `w_i = s₃` is not
one of `id, s₄, s₃ s₄`; `u_i = ∅` and `v_i = (s₅ s₆)(s₅)` are right.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem not_isWilliamsonBlock_rightFamily :
    ¬ WeylGroupA.IsWilliamsonBlock 2 3 2
      ([⟨2, by omega⟩], [],
       [⟨4, by omega⟩, ⟨5, by omega⟩, ⟨4, by omega⟩]) 0 2 0 0 := by
  rintro ⟨-, -, h, -⟩
  obtain ⟨k, hk, he⟩ := h rfl
  revert he
  interval_cases k <;> decide

/-- Non-instance: in `S₇` (`a = 2, n = 3, b = 2`) with `a_i = 2`, `b_i = 0`, the block
`(∅, (s₂ s₁)(s₂), s₅)` meets every law but the one on `v_i`, which must be empty.
Catalogue: rt-con-explicit-reduced-expression-w-built-w-1-w-m-i-b-i. -/
theorem not_isWilliamsonBlock_v :
    ¬ WeylGroupA.IsWilliamsonBlock 2 3 2
      ([], [⟨1, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩], [⟨4, by omega⟩]) 2 0 0 0 :=
  fun h => absurd h.2.2.2.2 (by decide)

/-- The swap of `A₂`. -/
abbrev swapC : MulAut WC := swapAut 3 (by decide)

/-- Non-instance, off the source's regime (`J = {s₀}` is not stable under the swap): in
`S₃ = W(A₂)` with `u` the swap of `s₀, s₁` and `J = {s₀}`, the orbit `S` of `s₁ ∉ J` has
`W_{J ∪ S} = W` finite but meets `J`, so `S ∉ K`: `K` holds orbits on `S - J` only.
Catalogue: rt-def-index-set-k-u-orbits-extending-j-finite-parabolic. -/
theorem univ_notMem_extendingOrbits_swap_a2 :
    (Set.univ : Set (Fin 2)) ∉ a2.extendingOrbits swapC {0} := by
  rintro ⟨-, hsub, -⟩
  exact hsub (Set.mem_univ 0) (Set.mem_singleton 0)

/-- Non-instance, the same over Mathlib's `A₂` (`CoxeterMatrix.A 2`) with `u` the inner
automorphism by `w₀ = s₀ s₁ s₀` and `J = {s₀}`: `S ∉ K`. (Without the clause `k ⊆ Jᶜ`, `S` is
in `K` here: the orbit of `s₁` is `S` and `W` is finite.)
Catalogue: rt-def-index-set-k-u-orbits-extending-j-finite-parabolic. -/
theorem univ_notMem_extendingOrbits_conj_a2 :
    (Set.univ : Set (Fin 2)) ∉ (CoxeterMatrix.A 2).toCoxeterSystem.extendingOrbits
      (MulAut.conj ((CoxeterMatrix.A 2).toCoxeterSystem.simple 0 *
        (CoxeterMatrix.A 2).toCoxeterSystem.simple 1 *
        (CoxeterMatrix.A 2).toCoxeterSystem.simple 0)) {0} := by
  rintro ⟨-, hsub, -⟩
  exact hsub (Set.mem_univ 0) (Set.mem_singleton 0)

/-- Test (source: `W` finite, `u ≠ 1`, one `u`-orbit on `S - J`): in `S₃ = W(A₂)` with `u`
the swap of `s₀, s₁` and `J = ∅`, `K` consists of the one orbit `S`.
Catalogue: rt-def-index-set-k-u-orbits-extending-j-finite-parabolic. -/
theorem extendingOrbits_swap_a2_empty : a2.extendingOrbits swapC ∅ = {Set.univ} := by
  ext k
  constructor
  · rintro ⟨⟨i, -, rfl⟩, -, -⟩
    exact orbit_swapAut 3 (by decide) i
  · rintro rfl
    refine ⟨⟨0, Set.notMem_empty 0, (orbit_swapAut 3 (by decide) 0).symm⟩,
      fun j _ => Set.notMem_empty j, ?_⟩
    rw [Set.empty_union]
    exact a2_finite_univ

section StableRegime

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Every member of `K` lies in `S - J`, for every automorphism `τ` and every `J`.
Catalogue: rt-def-index-set-k-u-orbits-extending-j-finite-parabolic. -/
theorem subset_compl_of_mem_extendingOrbits {τ : MulAut W} {J k : Set B}
    (hk : k ∈ cs.extendingOrbits τ J) : k ⊆ Jᶜ :=
  hk.2.1

/-- In the source's regime (`τ` carries simple reflections to simple reflections and `J` is
`τ`-stable) the clause `k ⊆ Jᶜ` follows from the others: `K` is the set of orbits of the
`i ∉ J` with `W_{J ∪ k}` finite.
Catalogue: rt-def-index-set-k-u-orbits-extending-j-finite-parabolic. -/
theorem extendingOrbits_eq_of_stable (τ : MulAut W) (J : Set B)
    (hτ : ∀ i, ∃ j, τ (cs.simple i) = cs.simple j)
    (hJ : ∀ i j, τ (cs.simple i) = cs.simple j → (i ∈ J ↔ j ∈ J)) :
    cs.extendingOrbits τ J =
      {k | (∃ i ∉ J, k = {j | ∃ n : ℤ, (τ ^ n) (cs.simple i) = cs.simple j}) ∧
        Finite (cs.parabolicSubgroup (J ∪ k))} := by
  have stab : ∀ n : ℤ, ∀ i j, (τ ^ n) (cs.simple i) = cs.simple j → (i ∈ J ↔ j ∈ J) := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      intro i j h
      rw [zpow_zero, MulAut.one_apply] at h
      obtain ⟨l, hl⟩ := hτ i
      have hl' : τ (cs.simple j) = cs.simple l := by rw [← h, hl]
      exact (hJ i l hl).trans (hJ j l hl').symm
    | succ m ih =>
      intro i j h
      obtain ⟨l, hl⟩ := hτ i
      rw [zpow_add_one, MulAut.mul_apply, hl] at h
      exact (hJ i l hl).trans (ih l j h)
    | pred m ih =>
      intro i j h
      obtain ⟨l, hl⟩ := hτ j
      have e : -(m : ℤ) = 1 + (-(m : ℤ) - 1) := by ring
      have h' : (τ ^ (-(m : ℤ))) (cs.simple i) = cs.simple l := by
        rw [e, zpow_one_add, MulAut.mul_apply, h, hl]
      exact (ih i l h').trans (hJ j l hl).symm
  ext k
  constructor
  · rintro ⟨hk, -, hfin⟩
    exact ⟨hk, hfin⟩
  · rintro ⟨⟨i, hi, rfl⟩, hfin⟩
    refine ⟨⟨i, hi, rfl⟩, fun j hj => ?_, hfin⟩
    obtain ⟨n, hn⟩ := hj
    exact fun hjJ => hi ((stab n i j hn).mpr hjJ)

end StableRegime

end CoxeterSystem.LongestElementSanity
