import Canon.GroupTheory.Coxeter.TypeB
import Mathlib.GroupTheory.Perm.Centralizer

open scoped Pointwise
open Equiv (Perm swap)
open Equiv.Perm

namespace HyperoctahedralSanity

/-- `W_n` has order `2ⁿ n!`.
Catalogue: rt-con-weyl-group-type-b-n-hyperoctahedral-group. -/
theorem card_hyperoctahedral (n : ℕ) :
    Nat.card (hyperoctahedral (Fin n)) = 2 ^ n * n.factorial := by
  classical
  set g : Perm (Fin n ⊕ Fin n) := Equiv.sumComm _ _ with hg
  have hsupp : g.support = Finset.univ := by
    ext x; rcases x with x | x <;> simp [g, Equiv.Perm.mem_support]
  have hsq : g ^ 2 = 1 := by
    ext x; rcases x with x | x <;> simp [g, sq]
  have hct : g.cycleType = Multiset.replicate n 2 := by
    have h := Equiv.Perm.cycleType_of_pow_prime_eq_one (p := 2) hsq
    have h2 := g.sum_cycleType
    rw [h, Multiset.sum_replicate, hsupp, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      smul_eq_mul] at h2
    rw [h]
    congr 1
    omega
  show Nat.card (Subgroup.centralizer {g}) = _
  rw [Equiv.Perm.nat_card_centralizer, hct]
  have h0 : Fintype.card (Fin n ⊕ Fin n) - (Multiset.replicate n 2).sum = 0 := by
    simp [Fintype.card_sum]; omega
  rw [h0, Nat.factorial_zero, one_mul, Multiset.prod_replicate, Multiset.toFinset_replicate]
  rcases n with _ | n
  · simp
  · rw [if_neg (Nat.succ_ne_zero n), Finset.prod_singleton, Multiset.count_replicate_self]

/-- Non-instance: the transposition `(1, 2)` of `S` (without `(1', 2')`) is not a signed
permutation.
Catalogue: rt-con-weyl-group-type-b-n-hyperoctahedral-group. -/
theorem swap_not_mem_hyperoctahedral :
    swap (Sum.inl (0 : Fin 2)) (Sum.inl 1) ∉ hyperoctahedral (Fin 2) := by
  rw [hyperoctahedral, Subgroup.mem_centralizer_singleton_iff]; decide

/-- The generators `s₁, s₂, s₃` of `W_3` are signed permutations.
Catalogue: rt-con-weyl-group-type-b-n-hyperoctahedral-group. -/
theorem hyperoctahedralGen_mem (i : Fin 3) : hyperoctahedralGen 3 i ∈ hyperoctahedral (Fin 3) := by
  rw [hyperoctahedral, Subgroup.mem_centralizer_singleton_iff]; revert i; decide

/-- The generators of `W_3` satisfy the type-`B₃` Coxeter relations with exact orders: `sᵢ sⱼ` has
order `m_{ij}` of Mathlib's `CoxeterMatrix.B 3` (`1`, `2`, `3`, and `4` for `s₂ s₃`).
Catalogue: rt-con-weyl-group-type-b-n-hyperoctahedral-group. -/
theorem hyperoctahedralGen_coxeter : ∀ i j : Fin 3,
    (hyperoctahedralGen 3 i * hyperoctahedralGen 3 j) ^ (CoxeterMatrix.B 3 i j) = 1 ∧
      ∀ m : Fin 4, 0 < (m : ℕ) → (m : ℕ) < CoxeterMatrix.B 3 i j →
        (hyperoctahedralGen 3 i * hyperoctahedralGen 3 j) ^ (m : ℕ) ≠ 1 := by
  decide

/-- Non-instance: the single sign change `1 ↦ 1'` is not in `S^D_{±2}` (`|(-l̲) ∩ σ(l̲)| = 1`).
Catalogue: rt-con-hyperoctahedral-group-weyl-subgroups-type-d-b. -/
theorem flip_not_mem_evenHyperoctahedral :
    swap (Sum.inl (0 : Fin 2)) (Sum.inr 0) ∉ evenHyperoctahedral (Fin 2) := by
  intro h
  unfold evenHyperoctahedral at h
  have h2 := (Subgroup.mem_inf.1 h).2
  rw [mem_alternatingGroup, sign_swap (by simp)] at h2
  exact absurd h2 (by decide)

/-- The double sign change `x ↦ x'` (`|(-l̲) ∩ σ(l̲)| = 2`) is in `S^D_{±2}`.
Catalogue: rt-con-hyperoctahedral-group-weyl-subgroups-type-d-b. -/
theorem sumComm_mem_evenHyperoctahedral :
    (Equiv.sumComm (Fin 2) (Fin 2) : Perm (Fin 2 ⊕ Fin 2)) ∈ evenHyperoctahedral (Fin 2) := by
  unfold evenHyperoctahedral
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 rfl, ?_⟩
  have : (Equiv.sumComm (Fin 2) (Fin 2) : Perm (Fin 2 ⊕ Fin 2)) =
      swap (Sum.inl 0) (Sum.inr 0) * swap (Sum.inl 1) (Sum.inr 1) := by decide
  rw [this, mem_alternatingGroup, sign_mul, sign_swap (by simp), sign_swap (by simp)]
  decide

/-- Degenerate case (the source's remark): `S^B_I` is trivial when `|I| = 1`.
Catalogue: rt-con-hyperoctahedral-group-weyl-subgroups-type-d-b. -/
theorem hyperoctahedralSymOn_singleton {α : Type*} (a : α) :
    hyperoctahedralSymOn ({a} : Set α) = ⊥ := by
  ext σ
  rw [Subgroup.mem_bot]
  constructor
  · intro h
    unfold hyperoctahedralSymOn at h
    obtain ⟨⟨hc, hfix⟩, hst⟩ := Subgroup.mem_inf.1 h |>.imp_left Subgroup.mem_inf.1
    rw [hyperoctahedral, Subgroup.mem_centralizer_singleton_iff] at hc
    rw [mem_fixingSubgroup_iff] at hfix
    simp only [MulAction.mem_stabilizer_iff, Set.image_singleton, Set.smul_set_singleton,
      Set.singleton_eq_singleton_iff, Equiv.Perm.smul_def] at hst
    have hl : ∀ x, σ (Sum.inl x) = Sum.inl x := fun x => by
      by_cases hx : x = a
      · subst hx; exact hst
      · simpa [Equiv.Perm.smul_def] using hfix _ ⟨x, hx, rfl⟩
    have hr : ∀ x, σ (Sum.inr x) = (σ (Sum.inl x)).swap := fun x => by
      simpa using congrArg (fun f : Perm (α ⊕ α) => f (Sum.inl x)) hc
    ext x
    rcases x with x | x <;> simp [hr, hl]
  · rintro rfl; exact Subgroup.one_mem _

/-- Non-instance: the sign change `x ↦ x'` is not in `S^B_{l̲}` (it does not stabilise `l̲`).
Catalogue: rt-con-hyperoctahedral-group-weyl-subgroups-type-d-b. -/
theorem sumComm_not_mem_hyperoctahedralSymOn_univ :
    (Equiv.sumComm (Fin 2) (Fin 2) : Perm (Fin 2 ⊕ Fin 2)) ∉
      hyperoctahedralSymOn (Set.univ : Set (Fin 2)) := by
  intro h
  unfold hyperoctahedralSymOn at h
  have h3 := (Subgroup.mem_inf.1 h).2
  rw [MulAction.mem_stabilizer_iff] at h3
  have : (Equiv.sumComm (Fin 2) (Fin 2) : Perm (Fin 2 ⊕ Fin 2)) • (Sum.inl 0 : Fin 2 ⊕ Fin 2) ∈
      Sum.inl '' (Set.univ : Set (Fin 2)) := by
    rw [← h3]; exact Set.smul_mem_smul_set ⟨0, Set.mem_univ _, rfl⟩
  simp [Equiv.Perm.smul_def] at this

/-- The diagonal transposition `(1, 2)(1', 2')` lies in `S^B_{{1, 2}}` inside `l̲ = {1, 2, 3}`.
Catalogue: rt-con-hyperoctahedral-group-weyl-subgroups-type-d-b. -/
theorem swap_mem_hyperoctahedralSymOn_pair :
    swap (Sum.inl (0 : Fin 3)) (Sum.inl 1) * swap (Sum.inr 0) (Sum.inr 1) ∈
      hyperoctahedralSymOn ({0, 1} : Set (Fin 3)) := by
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2
    (by decide), ?_⟩, ?_⟩
  · rw [mem_fixingSubgroup_iff]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    rw [Equiv.Perm.smul_def]; fin_cases x <;> simp_all
    decide
  · rw [MulAction.mem_stabilizer_iff]
    ext y
    simp only [Set.mem_smul_set, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
      Equiv.Perm.smul_def]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rcases hx with rfl | rfl
      · exact ⟨1, Or.inr rfl, by decide⟩
      · exact ⟨0, Or.inl rfl, by decide⟩
    · rintro ⟨x, hx, rfl⟩
      rcases hx with rfl | rfl
      · exact ⟨Sum.inl 1, ⟨1, Or.inr rfl, rfl⟩, by decide⟩
      · exact ⟨Sum.inl 0, ⟨0, Or.inl rfl, rfl⟩, by decide⟩

/-- The sign change `x ↦ x'` lies in `S_{±l̲}` (all sign changes are allowed on `I`).
Catalogue: rt-con-hyperoctahedral-group-weyl-subgroups-type-d-b. -/
theorem sumComm_mem_hyperoctahedralOn_univ :
    (Equiv.sumComm (Fin 2) (Fin 2) : Perm (Fin 2 ⊕ Fin 2)) ∈
      hyperoctahedralOn (Set.univ : Set (Fin 2)) := by
  unfold hyperoctahedralOn
  refine Subgroup.mem_inf.2 ⟨Subgroup.mem_inf.2 ⟨Subgroup.mem_centralizer_singleton_iff.2 rfl, ?_⟩,
    ?_⟩
  · rw [mem_fixingSubgroup_iff]; simp
  · rw [MulAction.mem_stabilizer_iff, Set.image_univ, Set.image_univ,
      Set.range_inl_union_range_inr, Set.smul_set_univ]

/-- Non-instance: the sign change `2 ↦ 2'` is not in `S_{±{1}}` (it moves `2 ∉ I`).
Catalogue: rt-con-hyperoctahedral-group-weyl-subgroups-type-d-b. -/
theorem flip_not_mem_hyperoctahedralOn :
    swap (Sum.inl (1 : Fin 2)) (Sum.inr 1) ∉ hyperoctahedralOn ({0} : Set (Fin 2)) := by
  intro h
  unfold hyperoctahedralOn at h
  have h2 := (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 h).1).2
  rw [mem_fixingSubgroup_iff] at h2
  have := h2 (Sum.inl 1) ⟨1, by simp, rfl⟩
  rw [Equiv.Perm.smul_def, Equiv.swap_apply_left] at this
  simp at this

/-- Non-instance: the single sign change `1 ↦ 1'` is in `S_{±l̲}` but not in `S^D_{±l̲}`.
Catalogue: rt-con-hyperoctahedral-group-weyl-subgroups-type-d-b. -/
theorem flip_not_mem_evenHyperoctahedralOn_univ :
    swap (Sum.inl (0 : Fin 2)) (Sum.inr 0) ∉ evenHyperoctahedralOn (Set.univ : Set (Fin 2)) := by
  intro h
  unfold evenHyperoctahedralOn at h
  exact flip_not_mem_evenHyperoctahedral (Subgroup.mem_inf.1 h).2

/-- The double sign change `x ↦ x'` lies in `S^D_{±l̲}`.
Catalogue: rt-con-hyperoctahedral-group-weyl-subgroups-type-d-b. -/
theorem sumComm_mem_evenHyperoctahedralOn_univ :
    (Equiv.sumComm (Fin 2) (Fin 2) : Perm (Fin 2 ⊕ Fin 2)) ∈
      evenHyperoctahedralOn (Set.univ : Set (Fin 2)) := by
  unfold evenHyperoctahedralOn
  exact Subgroup.mem_inf.2 ⟨sumComm_mem_hyperoctahedralOn_univ, sumComm_mem_evenHyperoctahedral⟩

/-- Degenerate case: the empty partition gives the trivial group `S^B_∅ = 1`.
Catalogue: rt-con-hyperoctahedral-group-weyl-subgroups-type-d-b. -/
theorem hyperoctahedralSymOnBlocks_empty :
    hyperoctahedralSymOnBlocks (∅ : Set (Set (Fin 2))) = ⊥ := by
  simp [hyperoctahedralSymOnBlocks]

/-- A one-block partition `{I}` gives `S^B_{{I}} = S^B_I`.
Catalogue: rt-con-hyperoctahedral-group-weyl-subgroups-type-d-b. -/
theorem hyperoctahedralSymOnBlocks_singleton (I : Set (Fin 2)) :
    hyperoctahedralSymOnBlocks {I} = hyperoctahedralSymOn I := by
  simp [hyperoctahedralSymOnBlocks]

/-- The partition `{{1}, {2}}` of `l̲ = {1, 2}` gives the trivial group.
Catalogue: rt-con-hyperoctahedral-group-weyl-subgroups-type-d-b. -/
theorem hyperoctahedralSymOnBlocks_singletons :
    hyperoctahedralSymOnBlocks ({{0}, {1}} : Set (Set (Fin 2))) = ⊥ := by
  simp only [hyperoctahedralSymOnBlocks, Set.mem_insert_iff, Set.mem_singleton_iff, iSup_eq_bot]
  rintro I (rfl | rfl) <;> exact hyperoctahedralSymOn_singleton _

/-- The diagonal transposition `(1, 2)(1', 2')` lies in `S^B_M` for the partition
`M = {{1, 2}, {3}}` of `l̲ = {1, 2, 3}`.
Catalogue: rt-con-hyperoctahedral-group-weyl-subgroups-type-d-b. -/
theorem swap_mem_hyperoctahedralSymOnBlocks_pair :
    swap (Sum.inl (0 : Fin 3)) (Sum.inl 1) * swap (Sum.inr 0) (Sum.inr 1) ∈
      hyperoctahedralSymOnBlocks ({{0, 1}, {2}} : Set (Set (Fin 3))) := by
  unfold hyperoctahedralSymOnBlocks
  exact (le_iSup₂ (f := fun (I : Set (Fin 3)) (_ : I ∈ ({{0, 1}, {2}} : Set (Set (Fin 3)))) =>
    hyperoctahedralSymOn I) {0, 1} (Set.mem_insert _ _)) swap_mem_hyperoctahedralSymOn_pair

end HyperoctahedralSanity

namespace FlagSignedPermSanity

open LinearMap.BilinForm

/-- `ℚ²`. -/
abbrev Q2 : Type := Fin 2 → ℚ

/-- The standard symplectic form `ω(x, y) = x₀y₁ - x₁y₀` on `ℚ²`. -/
def ω : LinearMap.BilinForm ℚ Q2 :=
  LinearMap.mk₂ ℚ (fun x y => x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

lemma ω_apply (x y : Q2) : ω x y = x 0 * y 1 - x 1 * y 0 := rfl

/-- The Lagrangian line `{x₁ = 0}`. -/
def lineX : Submodule ℚ Q2 := LinearMap.ker (LinearMap.proj 1)

/-- The Lagrangian line `{x₀ = 0}`. -/
def lineY : Submodule ℚ Q2 := LinearMap.ker (LinearMap.proj 0)

lemma mem_lineX {x : Q2} : x ∈ lineX ↔ x 1 = 0 := Iff.rfl

lemma mem_lineY {x : Q2} : x ∈ lineY ↔ x 0 = 0 := Iff.rfl

lemma lineX_ne_bot : lineX ≠ ⊥ := fun h => by
  have hm : (Pi.single 0 1 : Q2) ∈ lineX := by rw [mem_lineX]; simp
  rw [h, Submodule.mem_bot] at hm
  simpa using congrFun hm 0

lemma lineY_ne_bot : lineY ≠ ⊥ := fun h => by
  have hm : (Pi.single 1 1 : Q2) ∈ lineY := by rw [mem_lineY]; simp
  rw [h, Submodule.mem_bot] at hm
  simpa using congrFun hm 1

lemma lineX_le_orthogonal : lineX ≤ ω.orthogonal lineX := by
  intro m hm
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro n hn
  rw [mem_lineX] at hm hn
  rw [ω_apply, hm, hn]; ring

lemma lineX_inf_lineY : lineX ⊓ lineY = ⊥ := by
  rw [eq_bot_iff]
  intro m hm
  rw [Submodule.mem_inf, mem_lineX, mem_lineY] at hm
  rw [Submodule.mem_bot]
  funext i; fin_cases i <;> simp [hm.1, hm.2]

lemma orthogonal_lineX_inf_lineY : ω.orthogonal lineX ⊓ lineY = ⊥ := by
  rw [eq_bot_iff]
  intro m hm
  rw [Submodule.mem_inf, LinearMap.BilinForm.mem_orthogonal_iff, mem_lineY] at hm
  have h1 := hm.1 (Pi.single 0 1) (by rw [mem_lineX]; simp)
  rw [ω_apply] at h1
  simp at h1
  rw [Submodule.mem_bot]
  funext i; fin_cases i <;> simp [hm.2, h1]

/-- The isotropic flag `0 ⊂ lineX` (`r = 1`). -/
def flagX : Fin (1 + 1) → Submodule ℚ Q2 := ![⊥, lineX]

/-- The isotropic flag `0 ⊂ lineY` (`r = 1`). -/
def flagY : Fin (1 + 1) → Submodule ℚ Q2 := ![⊥, lineY]

lemma setOf_fin_one_true {P : Fin 1 → Prop} (h : P 0) : {x | P x} = Set.univ := by
  ext x; simp [Fin.fin_one_eq_zero x, h]

lemma setOf_fin_one_false {P : Fin 1 → Prop} (h : ¬ P 0) : {x | P x} = ∅ := by
  ext x; simp [Fin.fin_one_eq_zero x, h]

lemma range_inl_fin_one : Set.range (Sum.inl : Fin 1 → Fin 1 ⊕ Fin 1) = {Sum.inl 0} := by
  ext x; rcases x with x | x <;> simp [Fin.fin_one_eq_zero x]

lemma range_inr_fin_one : Set.range (Sum.inr : Fin 1 → Fin 1 ⊕ Fin 1) = {Sum.inr 0} := by
  ext x; rcases x with x | x <;> simp [Fin.fin_one_eq_zero x]

lemma Iic_fin_one : Set.Iic (0 : Fin 1) = {0} := by
  ext x; simp [Fin.fin_one_eq_zero x]

/-- The sign change `1 ↦ 1'`, the longest element of `W_1`. -/
def flip1 : hyperoctahedral (Fin 1) :=
  ⟨Equiv.sumComm (Fin 1) (Fin 1), Subgroup.mem_centralizer_singleton_iff.2 rfl⟩

/-- For the pair `(0 ⊂ L, 0 ⊂ L)`, `A_1 = {1}`.
Catalogue: rt-con-signed-permutation. -/
theorem setA_self : Submodule.flagSignedPermSetA flagX flagX 0 = {Sum.inl 0} := by
  rw [Submodule.flagSignedPermSetA, setOf_fin_one_true, Set.image_univ, range_inl_fin_one]
  show ⊥ ⊓ lineX ≠ lineX ⊓ lineX
  rw [bot_inf_eq, inf_idem]; exact lineX_ne_bot.symm

/-- For the transversal pair `(0 ⊂ L, 0 ⊂ L')`, `A_1 = ∅`.
Catalogue: rt-con-signed-permutation. -/
theorem setA_transversal : Submodule.flagSignedPermSetA flagX flagY 0 = ∅ := by
  rw [Submodule.flagSignedPermSetA, setOf_fin_one_false, Set.image_empty]
  show ¬ (⊥ ⊓ lineY ≠ lineX ⊓ lineY)
  rw [bot_inf_eq, lineX_inf_lineY]; exact fun h => h rfl

/-- For the pair `(0 ⊂ L, 0 ⊂ L)` with `L` Lagrangian, `B_1 = ∅`.
Catalogue: rt-con-signed-permutation. -/
theorem setB_self : ω.flagSignedPermSetB flagX flagX 0 = ∅ := by
  rw [flagSignedPermSetB, setOf_fin_one_false, Set.image_empty]
  show ¬ (ω.orthogonal ⊥ ⊓ lineX ≠ ω.orthogonal lineX ⊓ lineX)
  rw [orthogonal_bot, top_inf_eq, inf_eq_right.2 lineX_le_orthogonal]; exact fun h => h rfl

/-- For the transversal pair `(0 ⊂ L, 0 ⊂ L')`, `B_1 = {1'}`.
Catalogue: rt-con-signed-permutation. -/
theorem setB_transversal : ω.flagSignedPermSetB flagX flagY 0 = {Sum.inr 0} := by
  rw [flagSignedPermSetB, setOf_fin_one_true, Set.image_univ, range_inr_fin_one]
  show ω.orthogonal ⊥ ⊓ lineY ≠ ω.orthogonal lineX ⊓ lineY
  rw [orthogonal_bot, top_inf_eq, orthogonal_lineX_inf_lineY]; exact lineY_ne_bot

/-- The identity is attached to the pair `(0 ⊂ L, 0 ⊂ L)`.
Catalogue: rt-con-signed-permutation. -/
theorem isFlagSignedPerm_self : ω.IsFlagSignedPerm flagX flagX 1 := by
  intro j
  obtain rfl := Subsingleton.elim j 0
  rw [setA_self, setB_self, Set.union_empty, Iic_fin_one, Set.image_singleton, Set.image_singleton]
  rfl

/-- The sign change `1 ↦ 1'` is attached to the transversal pair `(0 ⊂ L, 0 ⊂ L')`.
Catalogue: rt-con-signed-permutation. -/
theorem isFlagSignedPerm_transversal : ω.IsFlagSignedPerm flagX flagY flip1 := by
  intro j
  obtain rfl := Subsingleton.elim j 0
  rw [setA_transversal, setB_transversal, Set.empty_union, Iic_fin_one, Set.image_singleton,
    Set.image_singleton]
  rfl

/-- Non-instance: the identity is not attached to the transversal pair.
Catalogue: rt-con-signed-permutation. -/
theorem not_isFlagSignedPerm_transversal_one : ¬ ω.IsFlagSignedPerm flagX flagY 1 := by
  intro h
  have h0 := h 0
  rw [setA_transversal, setB_transversal, Set.empty_union, Iic_fin_one, Set.image_singleton,
    Set.image_singleton, Set.singleton_eq_singleton_iff] at h0
  simp at h0

lemma eq_of_isFlagSignedPerm {V V' : Fin (1 + 1) → Submodule ℚ Q2} {σ τ : hyperoctahedral (Fin 1)}
    (hσ : ω.IsFlagSignedPerm V V' σ) (hτ : ω.IsFlagSignedPerm V V' τ) : σ = τ := by
  have h := (hσ 0).symm.trans (hτ 0)
  rw [Iic_fin_one, Set.image_singleton, Set.image_singleton, Set.image_singleton,
    Set.singleton_eq_singleton_iff] at h
  have hσc : (σ : Perm (Fin 1 ⊕ Fin 1)) *
      (Equiv.sumComm (Fin 1) (Fin 1) : Perm (Fin 1 ⊕ Fin 1)) =
      (Equiv.sumComm (Fin 1) (Fin 1) : Perm (Fin 1 ⊕ Fin 1)) * (σ : Perm (Fin 1 ⊕ Fin 1)) :=
    Subgroup.mem_centralizer_singleton_iff.1 σ.2
  have hτc : (τ : Perm (Fin 1 ⊕ Fin 1)) *
      (Equiv.sumComm (Fin 1) (Fin 1) : Perm (Fin 1 ⊕ Fin 1)) =
      (Equiv.sumComm (Fin 1) (Fin 1) : Perm (Fin 1 ⊕ Fin 1)) * (τ : Perm (Fin 1 ⊕ Fin 1)) :=
    Subgroup.mem_centralizer_singleton_iff.1 τ.2
  have e1 := congrArg (fun f : Perm (Fin 1 ⊕ Fin 1) => f (Sum.inl 0)) hσc
  have e2 := congrArg (fun f : Perm (Fin 1 ⊕ Fin 1) => f (Sum.inl 0)) hτc
  simp only [Equiv.Perm.mul_apply, Equiv.sumComm_apply, Sum.swap_inl] at e1 e2
  apply Subtype.ext
  ext x
  rcases x with x | x <;> obtain rfl := Subsingleton.elim x 0
  · exact h
  · rw [e1, e2, h]

/-- The element attached to `(0 ⊂ L, 0 ⊂ L)` is `1`.
Catalogue: rt-con-signed-permutation. -/
theorem flagSignedPerm_self : ω.flagSignedPerm flagX flagX = 1 :=
  eq_of_isFlagSignedPerm (Classical.epsilon_spec ⟨1, isFlagSignedPerm_self⟩) isFlagSignedPerm_self

/-- The element attached to the transversal pair `(0 ⊂ L, 0 ⊂ L')` is the sign change `1 ↦ 1'`.
Catalogue: rt-con-signed-permutation. -/
theorem flagSignedPerm_transversal : ω.flagSignedPerm flagX flagY = flip1 :=
  eq_of_isFlagSignedPerm (Classical.epsilon_spec ⟨flip1, isFlagSignedPerm_transversal⟩)
    isFlagSignedPerm_transversal

end FlagSignedPermSanity
