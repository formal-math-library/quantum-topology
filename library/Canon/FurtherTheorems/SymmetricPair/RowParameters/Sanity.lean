/-
Tests for Kolb's parameter sets of a quantum symmetric pair.
-/
import Canon.FurtherTheorems.SymmetricPair.RowParameters
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.SymmetricPair.AntiFixed
import Canon.QuantumGroup.SymmetricPair.Sanity
import Mathlib.Tactic.FinCases

/-!
# Tests for Kolb's parameter sets

* `c` lies in `C` if and only if it is admissible with `s = 0`.
* For the split pair of `B₂`, `S` consists of the `s` that vanish at the long root; with the column
  condition of Balagović and Kolb it consists of those that vanish at the short root.
* For a symmetric Cartan matrix the two conditions agree; so `S = 0` for the split pair of `A₂`.
* Only nodes that `τ` fixes and that are not joined to `X` carry a nonzero `s`, and only these nodes
  put a parity condition on the others.
* For an admissible pair `c` has to agree exactly at the exchanged nodes that are orthogonal to each
  other and to `X`, by Kolb's lemma on these nodes: it has to at the ends of `A₃` for `X = ∅`, and
  need not for the exchange in `A₂`, for `({1}, rev)` of `A₃` and for `(0 1)(2 3)` of `A₃⁽¹⁾`.
* For `A₁⁽¹⁾` with `X = ∅` and the identity, Kolb's Onsager algebra, every `s` is allowed.
-/

namespace FurtherTheorems.SymmetricPair.RowParametersSanity

open QuantumGroup QuantumGroup.CartanDatum

section General

variable {I k : Type*} [Field k] {C : CartanDatum I} {X : Set I} {τ : Equiv.Perm I}
  {c s : {i // i ∉ X} → k}

/-- With `s = 0` only the condition on `c` is left. -/
theorem isRowAdmissible_zero : IsRowAdmissible C X τ c 0 ↔ C.IsAdmissibleParameters X τ c 0 :=
  and_iff_left fun _ h ↦ absurd rfl h

/-- For a symmetric Cartan matrix the parity on the rows is the parity on the columns. -/
theorem isRowAdmissible_iff_of_symmetric (h : ∀ i j, C.cartan i j = C.cartan j i) :
    IsRowAdmissible C X τ c s ↔ C.IsAdmissibleParameters X τ c s :=
  ⟨fun hr ↦ ⟨hr.1.1, hr.1.2.1, fun i hi ↦ ⟨(hr.2 i hi).1, fun j hτ hX hj ↦
      h i j ▸ (hr.2 i hi).2 j hτ hX hj⟩⟩,
    fun ha ↦ ⟨⟨ha.1, ha.2.1, fun _ hi ↦ absurd rfl hi⟩, fun i hi ↦
      ⟨(ha.2.2 i hi).1, fun j hτ hX hj ↦ h j i ▸ (ha.2.2 i hi).2 j hτ hX hj⟩⟩⟩

end General

section Exchanged

open Finsupp

variable {I : Type*} {C : CartanDatum I} {X : Set I} {τ : Equiv.Perm I}

/-- The pairing with a simple root is a multiple of that with the simple coroot. -/
theorem pairing_eq_mul_simpleCoroot (i : I) (β : I →₀ ℤ) :
    (RootDatum.rootLattice C).pairing i β = C.d i * C.simpleCoroot i β := by
  induction β using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, hf, hg, mul_add]
  | single j n =>
    rw [simpleCoroot_single, ← Finsupp.smul_single_one, map_zsmul,
      show single j (1 : ℤ) = (RootDatum.rootLattice C).root j from rfl,
      (RootDatum.rootLattice C).pairing_root, C.symm j i]
    simp; ring

/-- The value of a coroot on a sum of simple roots. -/
theorem simpleCoroot_nonpos {l : I} {v : I →₀ ℤ} (hv : 0 ≤ v) (hl : v l = 0) :
    C.simpleCoroot l v ≤ 0 ∧ (C.simpleCoroot l v = 0 → ∀ m, v m ≠ 0 → C.cartan l m = 0) := by
  have hsum : C.simpleCoroot l v = ∑ m ∈ v.support, v m * C.cartan l m := by
    conv_lhs => rw [← v.sum_single]
    rw [Finsupp.sum, map_sum]
    simp [simpleCoroot_single]
  have hle : ∀ m ∈ v.support, v m * C.cartan l m ≤ 0 := fun m hm =>
    mul_nonpos_of_nonneg_of_nonpos (hv m) (C.cartan_nonpos l m fun hlm =>
      Finsupp.mem_support_iff.mp hm (hlm ▸ hl))
  refine ⟨hsum ▸ Finset.sum_nonpos hle, fun h m hm ↦ ?_⟩
  rw [hsum, Finset.sum_eq_zero_iff_of_nonpos hle] at h
  exact (mul_eq_zero.mp (h m (Finsupp.mem_support_iff.mpr hm))).resolve_left hm

/-- Kolb's lemma on the nodes that `τ` exchanges: if `(α_i, Θ α_i) = 0`, then `α_i` is orthogonal
to `α_(τ i)` and to `X`, and `Θ α_i = -α_(τ i)`. -/
theorem satakeTheta_of_pairing_eq_zero [Fintype I] (h : C.IsAdmissiblePair X τ) {i : I} (hi : i ∉ X)
    (hτ : τ i ≠ i)
    (h0 : (RootDatum.rootLattice C).pairing i (C.satakeTheta X τ (single i 1)) = 0) :
    C.cartan i (τ i) = 0 ∧ (∀ l ∈ X, C.cartan i l = 0) ∧
      C.satakeTheta X τ (single i 1) = -single (τ i) 1 := by
  have hw := C.isLongestWordIn_longestWordOf h.exists_isLongestWordIn
  have hj : τ i ∉ X := fun hj ↦ hi ((h.apply_mem_iff i).1 hj)
  have hθ : ∀ m, C.satakeTheta X τ (single m 1) =
      -C.wordProd (C.longestWordOf X) (single (τ m) 1) := fun m ↦ by
    rw [satakeTheta, thetaWord_apply, mapDomain_single]
  have hout : ∀ m l, l ∉ X → C.wordProd (C.longestWordOf X) (single m 1) l = single m 1 l :=
    fun m l hl ↦ C.wordProd_apply_of_not_mem (fun h' ↦ hl (hw.1 l h')) _
  obtain ⟨b, hb⟩ : ∃ b, C.wordProd (C.longestWordOf X) (single (τ i) 1) = b := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := hb ▸ (C.wordProd_single_nonneg_or_nonpos _ (τ i)).resolve_right fun h' ↦ by
    have h1 := Finsupp.le_def.1 h' (τ i)
    rw [hout _ _ hj, single_eq_same] at h1
    exact absurd h1 (by simp)
  have hbj : b (τ i) = 1 := by rw [← hb, hout _ _ hj, single_eq_same]
  have hbi : b i = 0 := by rw [← hb, hout _ _ hi, single_eq_of_ne hτ.symm]
  have hterm := (simpleCoroot_nonpos (C := C) hb0 hbi).2 (by
    rw [hθ, hb, map_neg, neg_eq_zero, pairing_eq_mul_simpleCoroot] at h0
    exact (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast (C.d_pos i).ne'))
  have hwi : C.wordProd (C.longestWordOf X) (single i 1) = b - single (τ i) 1 + single i 1 := by
    have h1 := SymmetricPairSanity.satakeTheta_sub_single h i
    rw [hθ, hθ, h.involutive i, hb] at h1
    ext m
    have h2 := DFunLike.congr_fun h1 m
    simp only [coe_sub, coe_neg, coe_add, Pi.sub_apply, Pi.neg_apply, Pi.add_apply] at h2 ⊢
    omega
  have hX : ∀ l ∈ X, C.cartan l i = 0 := fun l hl ↦ by
    by_contra hne
    have hbl : b l = 0 := by_contra fun h' ↦ hne (C.cartan_eq_zero_symm (hterm l h'))
    have hlj : l ≠ τ i := by rintro rfl; exact hj hl
    have hv := (simpleCoroot_nonpos (C := C) (l := l) (v := b - single (τ i) 1) (fun m ↦ by
      rcases eq_or_ne m (τ i) with rfl | hm
      · simp [hbj]
      · simpa [single_eq_of_ne hm] using hb0 m)
      (by rw [coe_sub, Pi.sub_apply, hbl, single_eq_of_ne hlj, sub_zero])).1
    have hform := C.latticeForm_wordProd (C.longestWordOf X) (single (τ l) 1) (single i 1)
    rw [h.wordProd_single _ hw _ ((h.apply_mem_iff l).2 hl), h.involutive l, hwi, map_neg,
      AddMonoidHom.neg_apply, latticeForm_single_left, latticeForm_single_left, one_mul, one_mul,
      map_add, simpleCoroot_single, simpleCoroot_single, one_mul, one_mul] at hform
    have h1 := C.cartan_nonpos l i fun h' ↦ hi (h' ▸ hl)
    have h2 := C.cartan_nonpos (τ l) i fun h' ↦ hi (h' ▸ (h.apply_mem_iff l).2 hl)
    have h3 : C.cartan l i < 0 := lt_of_le_of_ne h1 hne
    have h4 : (0 : ℤ) < C.d l := by exact_mod_cast C.d_pos l
    have h5 : (0 : ℤ) < C.d (τ l) := by exact_mod_cast C.d_pos (τ l)
    nlinarith
  refine ⟨hterm _ (by simp [hbj]), fun l hl ↦ C.cartan_eq_zero_symm (hX l hl), ?_⟩
  rw [hθ, C.wordProd_single_of_orthogonal fun a ha ↦ ?_]
  rw [← h.isDiagramAutomorphism.cartan_apply, h.involutive i]
  exact hX _ ((h.apply_mem_iff a).2 (hw.1 a ha))

/-- For an admissible pair `c` has to agree exactly at the exchanged nodes that are orthogonal to
each other and to `X`. -/
theorem isRowAdmissible_zero_iff [Fintype I] {k : Type*} [Field k] (h : C.IsAdmissiblePair X τ)
    (c : {i // i ∉ X} → k) :
    IsRowAdmissible C X τ c 0 ↔ (∀ i, c i ≠ 0) ∧ ∀ i j : {i // i ∉ X}, τ i = j →
      C.cartan i j = 0 → (∀ l ∈ X, C.cartan i l = 0) → c i = c j := by
  have hw := C.isLongestWordIn_longestWordOf h.exists_isLongestWordIn
  refine ⟨fun hc ↦ ⟨hc.1.1, fun i j hij h0 hX ↦ ?_⟩, fun hc ↦ ⟨⟨hc.1, fun i j hij hne h0 ↦ ?_,
    fun _ hi ↦ absurd rfl hi⟩, fun _ hi ↦ absurd rfl hi⟩⟩
  · refine hc.1.2.1 i j hij (fun h' ↦ by rw [h', C.cartan_diag] at h0; exact absurd h0 (by simp)) ?_
    rw [satakeTheta, thetaWord_apply, mapDomain_single, hij,
      C.wordProd_single_of_orthogonal fun a ha ↦ ?_, map_neg, pairing_eq_mul_simpleCoroot,
      simpleCoroot_single, h0]
    · simp
    · rw [← hij, ← h.isDiagramAutomorphism.cartan_apply, h.involutive i]
      exact C.cartan_eq_zero_symm (hX _ ((h.apply_mem_iff a).2 (hw.1 a ha)))
  · have h1 := satakeTheta_of_pairing_eq_zero h i.2 (hij ▸ hne) h0
    exact hc.2 i j hij (hij ▸ h1.1) h1.2.1

end Exchanged

variable {k : Type*} [Field k]

/-- For the split pair of `B₂` exactly the `s` that vanish at the long root are allowed. -/
theorem typeB2_iff (s : {i : Fin 2 // i ∉ (∅ : Set (Fin 2))} → k) :
    IsRowAdmissible typeB2 ∅ 1 (fun _ ↦ 1) s ↔ s ⟨1, Set.notMem_empty _⟩ = 0 := by
  refine ⟨fun h ↦ by_contra fun hs ↦ ?_, fun h ↦ ⟨⟨fun _ ↦ one_ne_zero, fun _ _ _ _ _ ↦ rfl,
    fun _ hi ↦ absurd rfl hi⟩, fun i hi ↦ ⟨⟨rfl, fun _ hl ↦ absurd hl (Set.notMem_empty _)⟩,
      fun j _ _ hj ↦ ?_⟩⟩⟩
  · exact absurd ((h.2 _ hs).2 ⟨0, Set.notMem_empty _⟩ rfl
      (fun _ hl ↦ absurd hl (Set.notMem_empty _)) (by simp))
      (show ¬ Even (typeB2.cartan 1 0) by decide)
  · obtain ⟨i, hi'⟩ := i
    obtain ⟨j, hj'⟩ := j
    fin_cases i
    · fin_cases j
      · exact absurd rfl hj
      · exact show Even (typeB2.cartan 0 1) by decide
    · exact absurd h hi

/-- With the column condition exactly the `s` that vanish at the short root are allowed. -/
theorem typeB2_column_iff (s : {i : Fin 2 // i ∉ (∅ : Set (Fin 2))} → k) :
    typeB2.IsAdmissibleParameters ∅ 1 (fun _ ↦ 1) s ↔ s ⟨0, Set.notMem_empty _⟩ = 0 := by
  refine ⟨fun h ↦ by_contra fun hs ↦ ?_, fun h ↦ ⟨fun _ ↦ one_ne_zero, fun _ _ _ _ _ ↦ rfl,
    fun i hi ↦ ⟨⟨rfl, fun _ hl ↦ absurd hl (Set.notMem_empty _)⟩, fun j _ _ hj ↦ ?_⟩⟩⟩
  · exact absurd ((h.2.2 _ hs).2 ⟨1, Set.notMem_empty _⟩ rfl
      (fun _ hl ↦ absurd hl (Set.notMem_empty _)) (by simp))
      (show ¬ Even (typeB2.cartan 1 0) by decide)
  · obtain ⟨i, hi'⟩ := i
    obtain ⟨j, hj'⟩ := j
    fin_cases i
    · exact absurd h hi
    · fin_cases j
      · exact show Even (typeB2.cartan 0 1) by decide
      · exact absurd rfl hj

/-- For the split pair of `A₂` no `s_i` may be nonzero. -/
theorem typeA_two_parameters_s (c s : {i : Fin 2 // i ∉ (∅ : Set (Fin 2))} → k)
    (h : IsRowAdmissible (typeA 2) ∅ 1 c s) : s = 0 := by
  funext i
  by_contra hi
  obtain ⟨i, hi'⟩ := i
  have key := (h.2 _ hi).2
  fin_cases i
  · exact absurd (key ⟨1, Set.notMem_empty _⟩ rfl (fun _ hl ↦ absurd hl (Set.notMem_empty _))
      (by simp)) (show ¬ Even ((typeA 2).cartan 0 1) by decide)
  · exact absurd (key ⟨0, Set.notMem_empty _⟩ rfl (fun _ hl ↦ absurd hl (Set.notMem_empty _))
      (by simp)) (show ¬ Even ((typeA 2).cartan 1 0) by decide)

/-- For `X = {0}` in `A₃` the parameter at the node joined to `X` must vanish, and this node puts no
condition on the last one. -/
theorem typeA_three_parameters_s (s : k) (hs : s ≠ 0) :
    IsRowAdmissible (typeA 3) ({0} : Set (Fin 3)) 1 (fun _ ↦ (1 : k))
        (fun i ↦ if i.1 = 2 then s else 0) ∧
      ¬ IsRowAdmissible (typeA 3) ({0} : Set (Fin 3)) 1 (fun _ ↦ (1 : k))
        (fun i ↦ if i.1 = 1 then s else 0) := by
  refine ⟨⟨⟨fun _ ↦ one_ne_zero, fun _ _ _ _ _ ↦ rfl, fun _ hi ↦ absurd rfl hi⟩, fun i hi ↦ ?_⟩,
    fun h ↦ ?_⟩
  · obtain ⟨i, hi'⟩ := i
    obtain rfl : i = 2 := by by_contra hne; exact hi (if_neg hne)
    refine ⟨⟨rfl, fun l hl ↦ ?_⟩, fun j _ hns hne ↦ ?_⟩
    · obtain rfl : l = 0 := hl
      exact show (typeA 3).cartan 2 0 = 0 by decide
    · obtain ⟨j, hj'⟩ := j
      have h0 := hns 0 rfl
      fin_cases j
      · exact absurd rfl hj'
      · exact absurd h0 (show (typeA 3).cartan 1 0 ≠ 0 by decide)
      · exact absurd rfl hne
  · exact absurd ((h.2 ⟨1, by simp⟩ (by simpa using hs)).1.2 0 rfl)
      (show (typeA 3).cartan 1 0 ≠ 0 by decide)

/-- For `X = ∅` and the reversal of `A₃` only the middle node may carry a nonzero `s`, and the ends,
which are exchanged, put no condition on it. -/
theorem typeA_three_parameters_s_rev (s : k) (hs : s ≠ 0) :
    IsRowAdmissible (typeA 3) (∅ : Set (Fin 3)) (Equiv.swap 0 2) (fun _ ↦ (1 : k))
        (fun i ↦ if i.1 = 1 then s else 0) ∧
      ¬ IsRowAdmissible (typeA 3) (∅ : Set (Fin 3)) (Equiv.swap 0 2) (fun _ ↦ (1 : k))
        (fun i ↦ if i.1 = 0 then s else 0) := by
  refine ⟨⟨⟨fun _ ↦ one_ne_zero, fun _ _ _ _ _ ↦ rfl, fun _ hi ↦ absurd rfl hi⟩, fun i hi ↦ ?_⟩,
    fun h ↦ ?_⟩
  · obtain ⟨i, hi'⟩ := i
    obtain rfl : i = 1 := by by_contra hne; exact hi (if_neg hne)
    refine ⟨⟨rfl, fun l hl ↦ absurd hl (Set.notMem_empty _)⟩, fun j hfix _ hne ↦ ?_⟩
    obtain ⟨j, hj'⟩ := j
    fin_cases j
    · exact absurd hfix (show Equiv.swap (0 : Fin 3) 2 0 ≠ 0 by decide)
    · exact absurd rfl hne
    · exact absurd hfix (show Equiv.swap (0 : Fin 3) 2 2 ≠ 2 by decide)
  · exact absurd (h.2 ⟨0, Set.notMem_empty _⟩ (by simpa using hs)).1.1
      (show Equiv.swap (0 : Fin 3) 2 0 ≠ 0 by decide)

/-- For `X = {0, 2}` in `A₃` no `s_i` may be nonzero: the middle node is joined to `X`. -/
theorem typeA_three_inner_parameters_s (c s : {i : Fin 3 // i ∉ ({0, 2} : Set (Fin 3))} → k)
    (h : IsRowAdmissible (typeA 3) {0, 2} 1 c s) : s = 0 := by
  funext i
  by_contra hi
  have h1 := (h.2 _ hi).1.2 0 (by simp)
  obtain ⟨i, hi'⟩ := i
  fin_cases i
  · exact hi' (by simp)
  · exact absurd h1 (show (typeA 3).cartan 1 0 ≠ 0 by decide)
  · exact hi' (by simp)

/-- For `X = ∅` and the reversal of `A₂` no `s_i` may be nonzero, as no node is fixed. -/
theorem typeA_two_parameters_s_rev (c s : {i : Fin 2 // i ∉ (∅ : Set (Fin 2))} → k)
    (h : IsRowAdmissible (typeA 2) ∅ (Equiv.swap 0 1) c s) : s = 0 := by
  funext i
  by_contra hi
  have h1 := (h.2 _ hi).1.1
  obtain ⟨i, hi'⟩ := i
  fin_cases i
  · exact absurd h1 (show Equiv.swap (0 : Fin 2) 1 0 ≠ 0 by decide)
  · exact absurd h1 (show Equiv.swap (0 : Fin 2) 1 1 ≠ 1 by decide)

/-- For `X = ∅` and the reversal of `A₃` the parameters `c` at the ends agree, and none is zero. -/
theorem typeA_three_parameters_c (c s : {i : Fin 3 // i ∉ (∅ : Set (Fin 3))} → k)
    (h : IsRowAdmissible (typeA 3) ∅ (Equiv.swap 0 2) c s) :
    c ⟨0, Set.notMem_empty _⟩ = c ⟨2, Set.notMem_empty _⟩ ∧ ∀ i, c i ≠ 0 :=
  ⟨SymmetricPairSanity.typeA_three_parameters_c c h.1, h.1.1⟩

/-- For `X = ∅` and the exchange in `A₂` every nonzero `c` is allowed: the nodes are joined. -/
theorem typeA_two_parameters_c (c : {i : Fin 2 // i ∉ (∅ : Set (Fin 2))} → k) :
    IsRowAdmissible (typeA 2) ∅ (Equiv.swap 0 1) c 0 ↔ ∀ i, c i ≠ 0 := by
  rw [isRowAdmissible_zero_iff (SymmetricPairSanity.isAdmissiblePair_empty
    SymmetricPairSanity.typeA_two_swap (by unfold Function.Involutive; decide))]
  have h2 : ∀ a : Fin 2, (typeA 2).cartan a (Equiv.swap 0 1 a) ≠ 0 := by decide
  exact and_iff_left fun i j hij h0 _ ↦ absurd (hij ▸ h0) (h2 i)

/-- For `({1}, rev)` of `A₃` the parameters at the exchanged ends may differ: these are joined to
`X`. -/
theorem typeA_three_parameters_c_inner (a b : k) (ha : a ≠ 0) (hb : b ≠ 0) :
    IsRowAdmissible (typeA 3) ({1} : Set (Fin 3)) (Equiv.swap 0 2)
      (fun i ↦ if i.1 = 0 then a else b) 0 :=
  isRowAdmissible_zero.2 (SymmetricPairSanity.typeA_three_parameters_free a b ha hb)

/-- Kolb's example of affine type with two free pairs: `X = ∅` and `(0 1)(2 3)` for `A₃⁽¹⁾`. For
`(0 2)(1 3)` the parameters agree at opposite nodes. -/
theorem affineA3_parameters_c (c : {i : Fin 4 // i ∉ (∅ : Set (Fin 4))} → k) :
    (IsRowAdmissible SymmetricPairSanity.affineA3 ∅ (Equiv.swap 0 1 * Equiv.swap 2 3) c 0 ↔
        ∀ i, c i ≠ 0) ∧
      (IsRowAdmissible SymmetricPairSanity.affineA3 ∅ (Equiv.swap 0 2 * Equiv.swap 1 3) c 0 ↔
        (∀ i, c i ≠ 0) ∧ c ⟨0, Set.notMem_empty _⟩ = c ⟨2, Set.notMem_empty _⟩ ∧
          c ⟨1, Set.notMem_empty _⟩ = c ⟨3, Set.notMem_empty _⟩) := by
  constructor
  · rw [isRowAdmissible_zero_iff (SymmetricPairSanity.isAdmissiblePair_empty
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩ fun i ↦ by fin_cases i <;> decide)]
    have h2 : ∀ a : Fin 4, SymmetricPairSanity.affineA3.cartan a
        ((Equiv.swap 0 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) a) ≠ 0 := by decide
    exact and_iff_left fun i j hij h0 _ ↦ absurd (hij ▸ h0) (h2 i)
  · rw [isRowAdmissible_zero_iff (SymmetricPairSanity.isAdmissiblePair_empty
      ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> decide⟩ fun i ↦ by fin_cases i <;> decide)]
    refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h _ _ (by decide) (by decide) fun _ hl ↦ absurd hl
      (Set.notMem_empty _), h _ _ (by decide) (by decide) fun _ hl ↦ absurd hl
      (Set.notMem_empty _)⟩, fun ⟨h0, h1⟩ i j hij _ _ ↦ ?_⟩
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    obtain rfl : (Equiv.swap 0 2 * Equiv.swap 1 3 : Equiv.Perm (Fin 4)) i = j := hij
    fin_cases i
    · exact h0
    · exact h1
    · exact h0.symm
    · exact h1.symm

/-- Kolb's example of the Onsager algebra: for `X = ∅` and the identity of `A₁⁽¹⁾` every nonzero `c`
and every `s` are allowed. -/
theorem affineA1_parameters (c s : {i : Fin 2 // i ∉ (∅ : Set (Fin 2))} → k) :
    IsRowAdmissible affineA1 ∅ 1 c s ↔ ∀ i, c i ≠ 0 := by
  refine ⟨fun h ↦ h.1.1, fun h ↦ ⟨⟨h, fun _ _ hij hne ↦ absurd hij.symm hne,
    fun _ hi ↦ absurd rfl hi⟩, fun i _ ↦ ⟨⟨rfl, fun _ hl ↦ absurd hl (Set.notMem_empty _)⟩,
      fun j _ _ _ ↦ ?_⟩⟩⟩
  have h2 (a b : Fin 2) : Even (affineA1.cartan a b) := by
    fin_cases a <;> fin_cases b <;> decide
  exact h2 i j

end FurtherTheorems.SymmetricPair.RowParametersSanity
