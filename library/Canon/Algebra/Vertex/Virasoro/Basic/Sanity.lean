import Canon.Algebra.Vertex.Virasoro.Basic
import Canon.Lemmas.Virasoro.DensityField
import Canon.Lemmas.Virasoro.Model
import Canon.Lemmas.Virasoro.Oscillator
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

open scoped TensorProduct DirectSum Topology
open Complex

noncomputable section

namespace VirasoroAlgebra

lemma mk_eq_zero_of_mem {x : FreeLieAlgebra ℂ (Option ℤ)} (hx : x ∈ relations) :
    mk x = 0 :=
  (LieSubmodule.Quotient.mk_eq_zero' (N := LieSubmodule.lieSpan ℂ _ relations)).mpr
    (LieSubmodule.subset_lieSpan hx)

theorem lie_L_one_L_neg_one : ⁅L 1, L (-1)⁆ = (2 : ℂ) • L 0 := by
  have h := mk_eq_zero_of_mem (Set.mem_union_left _ (Set.mem_range_self ((1 : ℤ), (-1 : ℤ))))
  simp only [map_sub, LieHom.map_lie, sub_sub, sub_eq_zero] at h
  norm_num at h
  simpa [L, C] using h

theorem lie_L_two_L_neg_two : ⁅L 2, L (-2)⁆ = (4 : ℂ) • L 0 + (1 / 2 : ℂ) • C := by
  have h := mk_eq_zero_of_mem (Set.mem_union_left _ (Set.mem_range_self ((2 : ℤ), (-2 : ℤ))))
  simp only [map_sub, LieHom.map_lie, sub_sub, sub_eq_zero] at h
  norm_num at h
  simpa [L, C] using h

theorem lie_C_L (n : ℤ) : ⁅C, L n⁆ = 0 := by
  have h := mk_eq_zero_of_mem (Set.mem_union_right _ (Set.mem_range_self n))
  simp only [LieHom.map_lie] at h
  exact h

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule VirasoroAlgebra V]
  [LieModule ℂ VirasoroAlgebra V]

theorem lie_L_two_lie_L_neg_two {v : V} {h c : ℂ} (hv : IsHighestWeightVector v h)
    (hc : HasCentralCharge V c) : ⁅L 2, ⁅L (-2), v⁆⁆ = (4 * h + c / 2) • v := by
  rw [leibniz_lie, hv.2.2 2 (by norm_num), lie_zero, add_zero, lie_L_two_L_neg_two, add_lie,
    smul_lie, smul_lie, hv.2.1, hc v, smul_smul, smul_smul, ← add_smul]
  congr 1
  ring

omit [LieModule ℂ VirasoroAlgebra V] in
theorem not_isHighestWeightVector_zero (h : ℂ) : ¬ IsHighestWeightVector (0 : V) h :=
  fun hv => hv.1 rfl

omit [LieModule ℂ VirasoroAlgebra V] in
theorem IsHighestWeightVector.weight_unique {v : V} {h h' : ℂ} (hv : IsHighestWeightVector v h)
    (hv' : IsHighestWeightVector v h') : h = h' :=
  smul_left_injective ℂ hv.1 (hv.2.1.symm.trans hv'.2.1)

theorem lie_L_one_lie_L_neg_one {v : V} {h : ℂ} (hv : IsHighestWeightVector v h) :
    ⁅L 1, ⁅L (-1), v⁆⁆ = (2 * h) • v := by
  rw [leibniz_lie, hv.2.2 1 (by norm_num), lie_zero, add_zero, lie_L_one_L_neg_one, smul_lie,
    hv.2.1, smul_smul]

theorem coeff_zero_eq_descendant {T : VertexOperator ℂ V}
    (hT : ∀ n, T.stressCoeff n = LieModule.toEnd ℂ VirasoroAlgebra V (L n)) (Ω : V) :
    HVertexOperator.coeff T 0 Ω = descendant Ω [1] := by
  have h := LinearMap.congr_fun (hT (-2)) Ω
  simp only [VertexOperator.stressCoeff, LieModule.toEnd_apply_apply] at h
  rw [VertexOperator.coeff_eq_ncoeff]
  simp only [descendant, List.foldr_cons, List.foldr_nil]
  norm_num at h ⊢
  exact h

theorem lie_L_zero_descendant_singleton {v : V} {h : ℂ} (hv : IsHighestWeightVector v h)
    (n : ℕ) : ⁅L 0, descendant v [n]⁆ = (h + n + 1) • descendant v [n] := by
  have hr := mk_eq_zero_of_mem
    (Set.mem_union_left _ (Set.mem_range_self ((0 : ℤ), -((n : ℤ) + 1))))
  have hn : (0 : ℤ) + -((n : ℤ) + 1) ≠ 0 := by omega
  simp only [map_sub, map_smul, LieHom.map_lie, sub_sub, sub_eq_zero, if_neg hn, zero_smul,
    add_zero] at hr
  simp only [descendant, List.foldr_cons, List.foldr_nil]
  rw [leibniz_lie, hv.2.1, lie_smul, show ⁅L 0, L (-((n : ℤ) + 1))⁆ =
    ((0 - -((n : ℤ) + 1) : ℤ) : ℂ) • L (0 + -((n : ℤ) + 1)) from hr, zero_add, smul_lie,
    ← add_smul]
  congr 1
  push_cast
  ring

lemma lie_L_zero_L_neg (n : ℕ) :
    ⁅L 0, L (-((n : ℤ) + 1))⁆ = ((n : ℂ) + 1) • L (-((n : ℤ) + 1)) := by
  have hr := mk_eq_zero_of_mem
    (Set.mem_union_left _ (Set.mem_range_self ((0 : ℤ), -((n : ℤ) + 1))))
  have hn : (0 : ℤ) + -((n : ℤ) + 1) ≠ 0 := by omega
  simp only [map_sub, map_smul, LieHom.map_lie, sub_sub, sub_eq_zero, if_neg hn, zero_smul,
    add_zero] at hr
  rw [show ⁅L 0, L (-((n : ℤ) + 1))⁆ =
    ((0 - -((n : ℤ) + 1) : ℤ) : ℂ) • L (0 + -((n : ℤ) + 1)) from hr, zero_add]
  congr 1
  push_cast
  ring

lemma lie_L_zero_descendant {v : V} {h : ℂ} (hv : IsHighestWeightVector v h) :
    ∀ l : List ℕ, ⁅L 0, descendant v l⁆ =
      (h + (((l.map (· + 1)).sum : ℕ) : ℂ)) • descendant v l
  | [] => by simpa [descendant] using hv.2.1
  | n :: l => by
    have ih := lie_L_zero_descendant hv l
    simp only [descendant, List.foldr_cons] at ih ⊢
    rw [leibniz_lie, ih, lie_smul, lie_L_zero_L_neg, smul_lie, ← add_smul]
    congr 1
    simp only [List.map_cons, List.sum_cons]
    push_cast
    ring

theorem IsHighestWeightVector.not_isDescendant_self {v : V} {h : ℂ}
    (hv : IsHighestWeightVector v h) : ¬ IsDescendant v v := by
  rintro ⟨l, hl, hvl⟩
  have hw := lie_L_zero_descendant hv l
  rw [← hvl, hv.2.1] at hw
  have hs : (((l.map (· + 1)).sum : ℕ) : ℂ) • v = 0 := by
    rw [add_smul] at hw
    simpa using hw.symm
  have hpos : 0 < (l.map (· + 1)).sum := by
    obtain ⟨n, l', rfl⟩ := List.exists_cons_of_ne_nil hl
    simp
  rcases smul_eq_zero.mp hs with h0 | h0
  · exact hpos.ne' (by exact_mod_cast h0)
  · exact hv.1 h0

theorem isHighestWeightVector_iff_hasEigenvector {v : V} {h : ℂ} :
    IsHighestWeightVector v h ↔
      Module.End.HasEigenvector (LieModule.toEnd ℂ VirasoroAlgebra V (L 0)) h v ∧
        ∀ n : ℤ, 0 < n → ⁅L n, v⁆ = 0 := by
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply]
  exact ⟨fun hv => ⟨⟨hv.2.1, hv.1⟩, hv.2.2⟩, fun hv => ⟨hv.1.2, hv.1.1, hv.2⟩⟩

theorem IsHighestWeightVector.smul {v : V} {h : ℂ} (hv : IsHighestWeightVector v h) {a : ℂ}
    (ha : a ≠ 0) : IsHighestWeightVector (a • v) h :=
  ⟨smul_ne_zero ha hv.1, by rw [lie_smul, hv.2.1, smul_comm], fun n hn => by
    rw [lie_smul, hv.2.2 n hn, smul_zero]⟩

theorem lie_L_L_one {n : ℤ} (hn : n + 1 ≠ 0) : ⁅L n, L 1⁆ = ((n - 1 : ℤ) : ℂ) • L (n + 1) := by
  have h := mk_eq_zero_of_mem (Set.mem_union_left _ (Set.mem_range_self ((n : ℤ), (1 : ℤ))))
  simp only [map_sub, LieHom.map_lie, if_neg hn, zero_smul, sub_zero, sub_eq_zero, map_smul] at h
  exact h

theorem isHighestWeightVector_iff_one_two {v : V} {h : ℂ} :
    IsHighestWeightVector v h ↔ v ≠ 0 ∧ ⁅L 0, v⁆ = h • v ∧ ⁅L 1, v⁆ = 0 ∧ ⁅L 2, v⁆ = 0 := by
  refine ⟨fun hv => ⟨hv.1, hv.2.1, hv.2.2 1 one_pos, hv.2.2 2 two_pos⟩,
    fun hv => ⟨hv.1, hv.2.1, ?_⟩⟩
  have key : ∀ k : ℕ, ⁅L ((k : ℤ) + 1), v⁆ = 0 := by
    intro k
    induction k with
    | zero => simpa using hv.2.2.1
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using hv.2.2.2
      · have h1 := lie_L_L_one (n := (k : ℤ) + 1) (by omega)
        have h2 : ⁅⁅L ((k : ℤ) + 1), L 1⁆, v⁆ = 0 := by
          rw [lie_lie, hv.2.2.1, lie_zero, ih, lie_zero, sub_zero]
        rw [h1, smul_lie] at h2
        have h3 : (((k : ℤ) + 1 - 1 : ℤ) : ℂ) ≠ 0 := by
          simpa using hk.ne'
        push_cast
        exact (smul_eq_zero.1 h2).resolve_left h3
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = (k : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
  exact key k

section Oscillator

open Virasoro.Oscillator

/-- The Fock space of one free boson carries, for every momentum `μ`, a `Vir`-module structure of
central charge `1` in which `L_n` acts by the oscillator operator `Virasoro.Oscillator.L μ n`. -/
theorem exists_lieModule_oscillator (μ : ℂ) :
    ∃ (_ : LieRingModule VirasoroAlgebra Fock) (_ : LieModule ℂ VirasoroAlgebra Fock),
      (∀ (n : ℤ) (f : Fock), ⁅L n, f⁆ = Virasoro.Oscillator.L μ n f) ∧ HasCentralCharge Fock 1 :=
  ⟨lieRingModule μ relations (freeRep_eq_zero_of_mem μ),
    lieModule μ relations (freeRep_eq_zero_of_mem μ),
    fun n f => by
      rw [← freeRep_some]
      rfl,
    fun f => by
      rw [one_smul]
      exact LinearMap.congr_fun (freeRep_none μ) f⟩

variable (μ : ℂ) [LieRingModule VirasoroAlgebra Fock] [LieModule ℂ VirasoroAlgebra Fock]
  (hL : ∀ (n : ℤ) (f : Fock), ⁅L n, f⁆ = Virasoro.Oscillator.L μ n f)

include hL

omit [LieModule ℂ VirasoroAlgebra Fock] in
/-- The vacuum `1` of the Fock space with momentum `μ` is a highest weight vector of weight
`μ² / 2`. -/
theorem isHighestWeightVector_one_of_oscillator : IsHighestWeightVector (1 : Fock) (μ ^ 2 / 2) :=
  ⟨one_ne_zero, by rw [hL, L_zero_apply_one], fun n hn => by rw [hL, L_apply_one_of_pos μ hn]⟩

omit [LieModule ℂ VirasoroAlgebra Fock] in
/-- For nonzero momentum the first excited state `x₁` is not a highest weight vector, of any
weight: `L_1 x₁ = μ`. -/
theorem not_isHighestWeightVector_X_of_oscillator (hμ : μ ≠ 0) (h : ℂ) :
    ¬ IsHighestWeightVector (MvPolynomial.X 0 : Fock) h := by
  intro hv
  have h1 := hv.2.2 1 one_pos
  rw [hL, L_one_apply_X_zero] at h1
  exact hμ (smul_one_injective (h1.trans (zero_smul ℂ (1 : Fock)).symm))

omit [LieModule ℂ VirasoroAlgebra Fock] in
/-- For momentum `0` the state `x₁` is a highest weight vector of weight `1`. -/
theorem isHighestWeightVector_X_of_oscillator_zero (hμ : μ = 0) :
    IsHighestWeightVector (MvPolynomial.X 0 : Fock) 1 := by
  subst hμ
  refine ⟨MvPolynomial.X_ne_zero 0, ?_, fun n hn => ?_⟩
  · rw [hL, L_zero_apply_X_zero]
    simp
  · rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | h1
    · rw [hL, L_one_apply_X_zero, zero_smul]
    · rw [hL, L_apply_X_zero_of_one_lt 0 h1]

end Oscillator

omit [LieModule ℂ VirasoroAlgebra V] in
theorem self_mem_vacuumModule (Ω : V) : Ω ∈ vacuumModule Ω :=
  Submodule.subset_span (Set.mem_range_self [])

omit [LieModule ℂ VirasoroAlgebra V] in
theorem lie_L_neg_two_mem_vacuumModule (Ω : V) : ⁅L (-2), Ω⁆ ∈ vacuumModule Ω := by
  have h := Submodule.subset_span (R := ℂ) (Set.mem_range_self (f := descendant Ω) [1])
  norm_num [descendant] at h
  exact h

variable {H : Type*} [AddCommGroup H] [Module ℂ H]
  [LieRingModule (VirasoroAlgebra × VirasoroAlgebra) H]
  [LieModule ℂ (VirasoroAlgebra × VirasoroAlgebra) H]

def idField : ℝ → ℝ → Module.End ℂ H := fun a b => if a = 0 ∧ b = 0 then 1 else 0

def stressField : ℝ → ℝ → Module.End ℂ H := fun a b =>
  if b = 0 ∧ ((⌊a⌋ : ℤ) : ℝ) = a then
    LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (L (-⌊a⌋ - 2), 0)
  else 0

lemma stressField_intCast (n : ℤ) : stressField (H := H) (n : ℝ) 0 =
    LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (L (-n - 2), 0) := by
  simp [stressField]

lemma pair_lie (x y : VirasoroAlgebra) :
    ⁅((x, 0) : VirasoroAlgebra × VirasoroAlgebra), ((y, 0) : VirasoroAlgebra × VirasoroAlgebra)⁆ =
      ((⁅x, y⁆, 0) : VirasoroAlgebra × VirasoroAlgebra) :=
  Prod.ext rfl (lie_self 0)

lemma pair_smul_lie (c : ℂ) (x : VirasoroAlgebra) (v : H) :
    ⁅((c • x, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ =
      c • ⁅((x, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ := by
  have h : ((c • x, 0) : VirasoroAlgebra × VirasoroAlgebra) =
      c • ((x, 0) : VirasoroAlgebra × VirasoroAlgebra) := by ext <;> simp
  rw [h]
  exact smul_lie c _ v

theorem isPrimaryField_idField : IsPrimaryField (idField (H := H)) 0 0 := by
  intro m a b Lm Lbm
  refine ⟨?_, ?_⟩ <;>
  · simp only [idField]
    split_ifs <;> simp_all

theorem weights_eq_zero_of_isPrimaryField_idField [Nontrivial H] {h hbar : ℝ}
    (hφ : IsPrimaryField (idField (H := H)) h hbar) : h = 0 ∧ hbar = 0 := by
  have e1 := (hφ 0 0 0).1
  have e2 := (hφ 0 0 0).2
  simp only [idField] at e1 e2
  exact ⟨by simpa using e1.symm, by simpa using e2.symm⟩

theorem central_lie_eq_zero_of_isPrimaryField_stressField
    (hT : IsPrimaryField (stressField (H := H)) 2 0) (v : H) :
    ⁅((C, 0) : VirasoroAlgebra × VirasoroAlgebra), v⁆ = 0 := by
  have e := (hT 2 0 0).1
  have h0 : stressField (H := H) 0 0 =
      LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (L (-2), 0) := by
    simpa using stressField_intCast (H := H) 0
  have h2 : stressField (H := H) (0 - ((2 : ℤ) : ℝ)) 0 =
      LieModule.toEnd ℂ (VirasoroAlgebra × VirasoroAlgebra) H (L 0, 0) := by
    have := stressField_intCast (H := H) (-2)
    norm_num at this ⊢
    exact this
  rw [h0, h2] at e
  have ev := LinearMap.congr_fun e v
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
    LieModule.toEnd_apply_apply, ← lie_lie, pair_lie, lie_L_two_L_neg_two] at ev
  rw [show (((4 : ℂ) • L 0 + (1 / 2 : ℂ) • C, 0) : VirasoroAlgebra × VirasoroAlgebra) =
      (((4 : ℂ) • L 0, 0) : VirasoroAlgebra × VirasoroAlgebra) + ((1 / 2 : ℂ) • C, 0) by
      ext <;> simp, add_lie, pair_smul_lie, pair_smul_lie] at ev
  norm_num at ev
  exact ev

/-- The weights of a nonzero primary field are determined by the field. -/
theorem IsPrimaryField.weight_unique {φ : ℝ → ℝ → Module.End ℂ H} {h hbar h' hbar' : ℝ}
    (hφ : IsPrimaryField φ h hbar) (hφ' : IsPrimaryField φ h' hbar') {a b : ℝ}
    (hne : φ a b ≠ 0) : h = h' ∧ hbar = hbar' := by
  have e1 := (hφ 0 a b).1.symm.trans (hφ' 0 a b).1
  have e2 := (hφ 0 a b).2.symm.trans (hφ' 0 a b).2
  simp only [Int.cast_zero, sub_zero, zero_add, mul_one] at e1 e2
  have key : ∀ x y : ℝ, ((a + x : ℝ) : ℂ) • φ a b = ((a + y : ℝ) : ℂ) • φ a b → x = y := by
    intro x y e
    rw [← sub_eq_zero, ← sub_smul] at e
    rcases smul_eq_zero.mp e with h0 | h0
    · have h1 : ((a + x : ℝ) : ℂ) = ((a + y : ℝ) : ℂ) := sub_eq_zero.mp h0
      have h2 : a + x = a + y := by exact_mod_cast h1
      linarith
    · exact absurd h0 hne
  have key' : ∀ x y : ℝ, ((b + x : ℝ) : ℂ) • φ a b = ((b + y : ℝ) : ℂ) • φ a b → x = y := by
    intro x y e
    rw [← sub_eq_zero, ← sub_smul] at e
    rcases smul_eq_zero.mp e with h0 | h0
    · have h1 : ((b + x : ℝ) : ℂ) = ((b + y : ℝ) : ℂ) := sub_eq_zero.mp h0
      have h2 : b + x = b + y := by exact_mod_cast h1
      linarith
    · exact absurd h0 hne
  exact ⟨key h h' e1, key' hbar hbar' e2⟩

/-- A primary field of weights `(h, h̄)` creates a highest weight state out of the vacuum: if
`L_n Ω = L̄_n Ω = 0` for `n ≥ 0` and `φ(z, z̄) Ω` is regular at `z = 0` (no negative powers), then
`v = lim_{z → 0} φ(z, z̄) Ω = φ_{0,0} Ω` satisfies `L_0 v = h v`, `L̄_0 v = h̄ v` and
`L_n v = L̄_n v = 0` for `n > 0`. -/
theorem IsPrimaryField.lie_apply_vacuum {φ : ℝ → ℝ → Module.End ℂ H} {h hbar : ℝ}
    (hφ : IsPrimaryField φ h hbar) {Ω : H}
    (hΩ : ∀ n : ℤ, 0 ≤ n → ⁅((L n, 0) : VirasoroAlgebra × VirasoroAlgebra), Ω⁆ = 0 ∧
      ⁅((0, L n) : VirasoroAlgebra × VirasoroAlgebra), Ω⁆ = 0)
    (hreg : ∀ a b : ℝ, a < 0 ∨ b < 0 → φ a b Ω = 0) :
    ⁅((L 0, 0) : VirasoroAlgebra × VirasoroAlgebra), φ 0 0 Ω⁆ = (h : ℂ) • φ 0 0 Ω ∧
    ⁅((0, L 0) : VirasoroAlgebra × VirasoroAlgebra), φ 0 0 Ω⁆ = (hbar : ℂ) • φ 0 0 Ω ∧
    ∀ n : ℤ, 0 < n → ⁅((L n, 0) : VirasoroAlgebra × VirasoroAlgebra), φ 0 0 Ω⁆ = 0 ∧
      ⁅((0, L n) : VirasoroAlgebra × VirasoroAlgebra), φ 0 0 Ω⁆ = 0 := by
  have k1 : ∀ n : ℤ, 0 ≤ n → ⁅((L n, 0) : VirasoroAlgebra × VirasoroAlgebra), φ 0 0 Ω⁆ =
      ((0 - n + h * (n + 1) : ℝ) : ℂ) • φ (0 - n) 0 Ω := by
    intro n hn
    have e := LinearMap.congr_fun (hφ n 0 0).1 Ω
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LieModule.toEnd_apply_apply, (hΩ n hn).1, map_zero, sub_zero] at e
    exact e
  have k2 : ∀ n : ℤ, 0 ≤ n → ⁅((0, L n) : VirasoroAlgebra × VirasoroAlgebra), φ 0 0 Ω⁆ =
      ((0 - n + hbar * (n + 1) : ℝ) : ℂ) • φ 0 (0 - n) Ω := by
    intro n hn
    have e := LinearMap.congr_fun (hφ n 0 0).2 Ω
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LieModule.toEnd_apply_apply, (hΩ n hn).2, map_zero, sub_zero] at e
    exact e
  refine ⟨?_, ?_, fun n hn => ⟨?_, ?_⟩⟩
  · have e := k1 0 le_rfl
    norm_num at e
    exact e
  · have e := k2 0 le_rfl
    norm_num at e
    exact e
  · rw [k1 n hn.le, hreg (0 - (n : ℝ)) 0 (Or.inl (by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      linarith)), smul_zero]
  · rw [k2 n hn.le, hreg 0 (0 - (n : ℝ)) (Or.inr (by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      linarith)), smul_zero]

section DensityField

attribute [local instance 100] LieRing.ofAssociativeRing

/-- There is a representation of `Vir × Vir` on the space of densities `WittDensity.Space` (basis
`e_{k,l,n}`) in which `L_m e_{k,l,n} = -(k + n(1-h)m) e_{k+m,l,n}`,
`L̄_m e_{k,l,n} = -(l + n(1-h̄)m) e_{k,l+m,n}` and the central elements act as zero. -/
theorem exists_densityRep (h hbar : ℝ) :
    ∃ ρ : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ WittDensity.Space,
      (∀ m : ℤ, ρ (L m, 0) = WittDensity.vectorField h m) ∧
      (∀ m : ℤ, ρ (0, L m) = WittDensity.vectorFieldBar hbar m) ∧
      ρ (C, 0) = 0 ∧ ρ (0, C) = 0 :=
  WittDensity.exists_rep relations (by
    rintro r (⟨⟨m, n⟩, rfl⟩ | ⟨n, rfl⟩)
    · exact Or.inl ⟨m, n, _, rfl⟩
    · exact Or.inr ⟨n, rfl⟩) h hbar

/-- For all real `h`, `h̄` the field `ψ(z, z̄) = ∑_{j,j'} s_{j,j'} z^{-j-h} z̄^{-j'-h̄}` of shifts
`s_{j,j'} e_{k,l,n} = e_{k+j,l+j',n+1}` on the densities is primary of weights `(h, h̄)`: the spin
`h - h̄` is not restricted. -/
theorem isPrimaryField_densityField (h hbar : ℝ)
    (ρ : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ WittDensity.Space)
    (hρ : ∀ m : ℤ, ρ (L m, 0) = WittDensity.vectorField h m)
    (hρ' : ∀ m : ℤ, ρ (0, L m) = WittDensity.vectorFieldBar hbar m) :
    letI := LieRingModule.compLieHom WittDensity.Space ρ
    haveI := LieModule.compLieHom WittDensity.Space ρ
    IsPrimaryField (WittDensity.field h hbar) h hbar := by
  intro m a b
  refine ⟨?_, ?_⟩
  · rw [LieModule.toEnd_compLieHom, hρ]
    exact WittDensity.vectorField_field_comm h hbar m a b
  · rw [LieModule.toEnd_compLieHom, hρ']
    exact WittDensity.vectorFieldBar_field_comm h hbar m a b

/-- The field of densities of weights `(h, h̄)` is not primary of any other weights. -/
theorem not_isPrimaryField_densityField {h hbar h' hbar' : ℝ} (hne : h' ≠ h ∨ hbar' ≠ hbar)
    (ρ : VirasoroAlgebra × VirasoroAlgebra →ₗ⁅ℂ⁆ Module.End ℂ WittDensity.Space)
    (hρ : ∀ m : ℤ, ρ (L m, 0) = WittDensity.vectorField h m)
    (hρ' : ∀ m : ℤ, ρ (0, L m) = WittDensity.vectorFieldBar hbar m) :
    letI := LieRingModule.compLieHom WittDensity.Space ρ
    haveI := LieModule.compLieHom WittDensity.Space ρ
    ¬ IsPrimaryField (WittDensity.field h hbar) h' hbar' := by
  intro hφ
  have h0 : WittDensity.field h hbar (-((0 : ℤ) : ℝ) - h) (-((0 : ℤ) : ℝ) - hbar) ≠ 0 := by
    rw [WittDensity.field_of_int]
    exact WittDensity.shift_ne_zero 0 0
  have hu := @IsPrimaryField.weight_unique _ _ _ (LieRingModule.compLieHom WittDensity.Space ρ)
    (LieModule.compLieHom WittDensity.Space ρ) _ _ _ _ _ hφ
    (isPrimaryField_densityField h hbar ρ hρ hρ') _ _ h0
  rcases hne with hne | hne
  · exact hne hu.1
  · exact hne hu.2

end DensityField

end VirasoroAlgebra

namespace VertexOperator

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem virasoroMode_of_coeff (f : ℤ → Module.End ℂ V)
    (hf : ∀ x, BddBelow (Function.support fun y => f y x)) (n : ℤ) :
    (of_coeff f hf).stressCoeff n = f (-n - 2) := by
  rw [stressCoeff, ncoeff_of_coeff]
  congr 1
  ring

theorem virasoroChargeSeries_single (T Tbar : VertexOperator ℂ V) (k : ℤ) (a : ℂ) :
    T.virasoroChargeSeries Tbar (HahnSeries.single k a) =
      a • T.stressCoeff (k - 1) + starRingEnd ℂ a • Tbar.stressCoeff (k - 1) := by
  ext v
  have hk : (-1 : ℤ) = k +ᵥ (-1 - k) := by simp [vadd_eq_add]
  have hm : (HahnSeries.single k a).map (starRingEnd ℂ) =
      HahnSeries.single k (starRingEnd ℂ a) := by
    ext n
    by_cases h : n = k <;> simp [h]
  simp only [virasoroChargeSeries, LinearMap.coe_mk, AddHom.coe_mk, hm]
  rw [hk, HahnModule.coeff_single_smul_vadd, HahnModule.coeff_single_smul_vadd]
  have e : -(k - 1 + 1) - 1 = -1 - k := by ring
  simp only [LinearMap.add_apply, LinearMap.smul_apply, stressCoeff, ncoeff_apply,
    HVertexOperator.coeff_apply_apply, e]

theorem virasoroChargeSeries_single_I (T Tbar : VertexOperator ℂ V) :
    T.virasoroChargeSeries Tbar (HahnSeries.single 1 I) =
      I • T.stressCoeff 0 + (-I) • Tbar.stressCoeff 0 := by
  rw [virasoroChargeSeries_single]
  simp

theorem virasoroChargeSeries_add (T Tbar : VertexOperator ℂ V) (ξ η : HahnSeries ℤ ℂ) :
    T.virasoroChargeSeries Tbar (ξ + η) =
      T.virasoroChargeSeries Tbar ξ + T.virasoroChargeSeries Tbar η := by
  ext v
  have hm : (ξ + η).map (starRingEnd ℂ) = ξ.map (starRingEnd ℂ) + η.map (starRingEnd ℂ) := by
    ext n
    simp
  simp only [virasoroChargeSeries, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hm]
  rw [HahnModule.add_smul (fun r s u => add_smul r s u),
    HahnModule.add_smul (fun r s u => add_smul r s u)]
  simp only [HahnModule.of_symm_add, HahnSeries.coeff_add]
  abel

theorem virasoroChargeSeries_zero (T Tbar : VertexOperator ℂ V) :
    T.virasoroChargeSeries Tbar 0 = 0 := by
  ext v
  have hm : (0 : HahnSeries ℤ ℂ).map (starRingEnd ℂ) = 0 := by
    ext n
    simp
  simp [virasoroChargeSeries, hm]

/-- On a Laurent polynomial `ξ = ∑ ξ_k z^k` the charge is the finite sum
`∑ ξ_k L_{k-1} + ∑ conj(ξ_k) L̄_{k-1}` of (2.18). -/
theorem virasoroChargeSeries_sum_single (T Tbar : VertexOperator ℂ V) (ξ : ℤ →₀ ℂ) :
    T.virasoroChargeSeries Tbar (ξ.sum fun k a => HahnSeries.single k a) =
      ξ.sum fun k a => a • T.stressCoeff (k - 1) + starRingEnd ℂ a • Tbar.stressCoeff (k - 1) := by
  induction ξ using Finsupp.induction with
  | zero => simp [virasoroChargeSeries_zero]
  | single_add k a f hk ha ih =>
    rw [Finsupp.sum_add_index' (h := fun k a => HahnSeries.single k a) (fun _ => by simp)
        (fun _ _ _ => by simp [HahnSeries.single_add]),
      virasoroChargeSeries_add, ih,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_smul]; abel),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      virasoroChargeSeries_single]

theorem virasoroChargeSeries_of_modes (T : VertexOperator ℂ V)
    (hT : ∀ n, T.stressCoeff n = if n = -1 then 1 else 0) (ξ : HahnSeries ℤ ℂ) :
    T.virasoroChargeSeries 0 ξ = ξ.coeff 0 • 1 := by
  ext v
  have hc : ∀ n : ℤ, ((HahnModule.of ℂ).symm (T v)).coeff n = if n = -1 then v else 0 := by
    intro n
    have h := LinearMap.congr_fun (hT (-n - 2)) v
    simp only [stressCoeff, ncoeff_apply, HVertexOperator.coeff_apply_apply] at h
    have e : -(-n - 2 + 1) - 1 = n := by ring
    rw [e] at h
    rw [h]
    by_cases hn : n = -1
    · subst hn
      simp
    · have hn' : ¬ (-n - 2 = -1) := by omega
      simp [hn, hn']
  have hs : ((HahnModule.of ℂ).symm (T v)).support ⊆ {-1} := by
    intro n hn
    rw [HahnSeries.mem_support, hc] at hn
    by_contra h
    exact hn (if_neg h)
  simp only [virasoroChargeSeries, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
    smul_zero, HahnModule.of_symm_zero, HahnSeries.coeff_zero, add_zero,
    LinearMap.smul_apply, Module.End.one_apply]
  rw [HahnModule.coeff_smul_right (Set.finite_singleton _).isPWO hs,
    Finset.sum_eq_single ((0 : ℤ), (-1 : ℤ))]
  · rw [hc]
    simp
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_vaddAntidiagonal] at hij
    obtain ⟨-, hj, hsum⟩ := hij
    rw [Set.mem_singleton_iff] at hj
    subst hj
    exfalso
    apply hne
    simp only [vadd_eq_add] at hsum
    exact Prod.ext (show i = 0 by omega) rfl
  · intro h
    by_cases h0 : ξ.coeff 0 = 0
    · simp [h0]
    · exfalso
      apply h
      rw [Finset.mem_vaddAntidiagonal]
      exact ⟨h0, rfl, by simp⟩

theorem exists_virasoroMode_eq_ite :
    ∃ T : VertexOperator ℂ ℂ, ∀ n, T.stressCoeff n = if n = -1 then 1 else 0 := by
  have hb : ∀ x : ℂ, BddBelow (Function.support fun m : ℤ =>
      (if m = -1 then (1 : Module.End ℂ ℂ) else 0) x) := by
    intro x
    refine ⟨-1, ?_⟩
    intro m hm
    by_contra h
    have hm' : m ≠ -1 := by omega
    exact (Function.mem_support.mp hm) (by simp [hm'])
  refine ⟨of_coeff (fun m => if m = -1 then 1 else 0) hb, fun n => ?_⟩
  · rw [stressCoeff, ncoeff_of_coeff]
    by_cases hn : n = -1
    · subst hn
      simp
    · have hn' : ¬ (-1 + -n = 0) := by omega
      simp [hn, hn']

end VertexOperator

namespace CFT

def scalarQuantization (l : ℂ) : RadialQuantization Unit ℂ where
  vacuum := 1
  norm_vacuum := by simp
  op _ _ := l • LinearMap.id
  corr m := inner ℂ (1 : ℂ)
    (((m.mergeSort fun p q => decide (radialTime q.2 ≤ radialTime p.2)).map
      fun _ => l • (LinearMap.id : Module.End ℂ ℂ)).prod 1)
  corr_eq _ _ _ := rfl

lemma state_scalarQuantization (l : ℂ) : (scalarQuantization l).state () = l := by
  show Filter.limUnder _ (fun _ => (l • (LinearMap.id : Module.End ℂ ℂ)) 1) = l
  rw [tendsto_const_nhds.limUnder_eq]
  simp

variable {Λ : Type*}

theorem topologicalStructureConst_const (C₀ : Λ → Λ → Λ → ℂ) (i j k : Λ) :
    topologicalStructureConst (fun _ => C₀) i j k = C₀ i j k :=
  tendsto_const_nhds.limUnder_eq

theorem topologicalStructureConst_add_smul (C₀ C₁ : Λ → Λ → Λ → ℂ) (i j k : Λ) :
    topologicalStructureConst (fun a => C₀ + (a : ℂ) • C₁) i j k = C₀ i j k := by
  unfold topologicalStructureConst
  apply Filter.Tendsto.limUnder_eq
  have hc : Continuous fun a : ℝ => C₀ i j k + (a : ℂ) * C₁ i j k :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

end CFT

namespace VirasoroAlgebra

/-- The bracket of two generators of `Vir`, for all integers `m` and `n`. -/
theorem lie_L_L (m n : ℤ) :
    ⁅L m, L n⁆ = ((m - n : ℤ) : ℂ) • L (m + n) +
      (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) / 12 else 0) • C := by
  have h := mk_eq_zero_of_mem (Set.mem_union_left _ (Set.mem_range_self (m, n)))
  simp only [map_sub, LieHom.map_lie, sub_sub, sub_eq_zero] at h
  exact h

/-- The central term is absent from the brackets of `L_{-1}`, `L_0`, `L_1`: with
`lie_L_one_L_neg_one` these are the relations of `sl₂`. -/
theorem lie_L_zero_L_one : ⁅L 0, L 1⁆ = -L 1 := by
  have h := lie_L_L 0 1
  norm_num at h
  exact h

theorem lie_L_zero_L_neg_one : ⁅L 0, L (-1)⁆ = L (-1) := by
  have h := lie_L_L 0 (-1)
  norm_num at h
  exact h

/-- The central term of `[L_m, L_{-m}]` is `(m³ - m)/12 · C`: it vanishes for `m = -1, 0, 1`
only. -/
theorem lie_L_L_neg (m : ℤ) :
    ⁅L m, L (-m)⁆ = ((2 * m : ℤ) : ℂ) • L 0 + (((m ^ 3 - m : ℤ) : ℂ) / 12) • C := by
  have h := lie_L_L m (-m)
  rw [add_neg_cancel, if_pos rfl] at h
  rw [h]
  congr 3
  ring

/-- The span of the generators `L_n`, `C` is closed under the bracket. -/
theorem lie_mem_span_L_C {x y : VirasoroAlgebra}
    (hx : x ∈ Submodule.span ℂ (Set.range L ∪ {C}))
    (hy : y ∈ Submodule.span ℂ (Set.range L ∪ {C})) :
    ⁅x, y⁆ ∈ Submodule.span ℂ (Set.range L ∪ {C}) := by
  induction hx, hy using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    have hL : ∀ n, L n ∈ Submodule.span ℂ (Set.range L ∪ {C}) := fun n =>
      Submodule.subset_span (Or.inl ⟨n, rfl⟩)
    have hC : C ∈ Submodule.span ℂ (Set.range L ∪ {C}) := Submodule.subset_span (Or.inr rfl)
    rcases hx with ⟨m, rfl⟩ | rfl <;> rcases hy with ⟨n, rfl⟩ | rfl
    · rw [lie_L_L]
      exact add_mem (Submodule.smul_mem _ _ (hL _)) (Submodule.smul_mem _ _ hC)
    · rw [← lie_skew, lie_C_L, neg_zero]
      exact zero_mem _
    · rw [lie_C_L]
      exact zero_mem _
    · rw [lie_self]
      exact zero_mem _
  | zero_left y hy => rw [zero_lie]; exact zero_mem _
  | zero_right x hx => rw [show ⁅x, (0 : VirasoroAlgebra)⁆ = 0 from lie_zero x]; exact zero_mem _
  | add_left x y z hx hy hz h₁ h₂ => rw [add_lie]; exact add_mem h₁ h₂
  | add_right x y z hx hy hz h₁ h₂ =>
    rw [show ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ from lie_add x y z]
    exact add_mem h₁ h₂
  | smul_left r x y hx hy h => rw [smul_lie]; exact Submodule.smul_mem _ _ h
  | smul_right r x y hx hy h =>
    rw [show ⁅x, r • y⁆ = r • ⁅x, y⁆ from lie_smul r x y]
    exact Submodule.smul_mem _ _ h

/-- The elements `L_n` and `C` span `Vir`. -/
theorem span_L_C : Submodule.span ℂ (Set.range L ∪ {C}) = ⊤ := by
  let K : LieSubalgebra ℂ VirasoroAlgebra :=
    { Submodule.span ℂ (Set.range L ∪ {C}) with
      lie_mem' := fun hx hy => lie_mem_span_L_C hx hy }
  let g : FreeLieAlgebra ℂ (Option ℤ) →ₗ⁅ℂ⁆ K :=
    FreeLieAlgebra.lift ℂ fun i : Option ℤ =>
      (⟨i.elim C L, by
        cases i with
        | none => exact Submodule.subset_span (Or.inr rfl)
        | some n => exact Submodule.subset_span (Or.inl ⟨n, rfl⟩)⟩ : K)
  have hg : K.incl.comp g = mk := by
    apply FreeLieAlgebra.hom_ext
    intro i
    cases i <;> simp [g, L, C]
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := LieSubmodule.Quotient.surjective_mk' _ x
  have : mk y = K.incl (g y) := by rw [← hg]; rfl
  exact this ▸ (g y).2

/-- The Lie algebra map from `Vir` to the Lie algebra with basis `L_n` (`n ∈ ℤ`), `C` and the
brackets `[L_m, L_n] = (m - n) L_{m+n} + (m³ - m)/12 δ_{m+n,0} C`, `[C, ·] = 0`, which sends
generators to basis vectors. -/
def toModel : VirasoroAlgebra →ₗ⁅ℂ⁆ VirasoroModel (1 / 12) (-1 / 12) :=
  Virasoro.Oscillator.quotLieSpanLift relations (VirasoroModel.ofFree (1 / 12) (-1 / 12)) (by
    rintro x (⟨⟨m, n⟩, rfl⟩ | ⟨n, rfl⟩)
    · refine VirasoroModel.ofFree_relator _ _ m n _ ?_
      split_ifs
      · push_cast
        ring
      · rfl
    · exact VirasoroModel.ofFree_central _ _ n)

theorem toModel_L (n : ℤ) : toModel (L n) = VirasoroModel.L (1 / 12) (-1 / 12) n :=
  VirasoroModel.ofFree_some _ _ n

theorem toModel_C : toModel C = VirasoroModel.C (1 / 12) (-1 / 12) :=
  VirasoroModel.ofFree_none _ _

/-- The elements `L_n` (`n ∈ ℤ`) and `C` of `Vir` are linearly independent. -/
theorem linearIndependent_L_C :
    LinearIndependent ℂ (Sum.elim L fun _ : Unit => C) := by
  have h : (toModel : VirasoroAlgebra →ₗ[ℂ] VirasoroModel (1 / 12) (-1 / 12)) ∘
      (Sum.elim L fun _ : Unit => C) = VirasoroModel.basis (1 / 12) (-1 / 12) := by
    funext i
    cases i with
    | inl n => simp [toModel_L]
    | inr u => simp [toModel_C]
  exact LinearIndependent.of_comp _ (h ▸ (VirasoroModel.basis (1 / 12) (-1 / 12)).linearIndependent)

/-- The elements `L_n` (`n ∈ ℤ`) and `C` form a basis of `Vir`. -/
def basis : Module.Basis (ℤ ⊕ Unit) ℂ VirasoroAlgebra :=
  Module.Basis.mk linearIndependent_L_C (by
    rw [Set.Sum.elim_range, Set.range_const, span_L_C])

theorem basis_inl (n : ℤ) : basis (Sum.inl n) = L n := by
  simp [basis]

theorem basis_inr : basis (Sum.inr ()) = C := by
  simp [basis]

/-- The central element is not zero. -/
theorem C_ne_zero : C ≠ 0 := basis_inr ▸ basis.ne_zero _

/-- The generators `L_n` are pairwise distinct and different from `0`. -/
theorem L_injective : Function.Injective L := fun m n h =>
  Sum.inl_injective (basis.injective (by rw [basis_inl, basis_inl, h]))

theorem L_ne_zero (n : ℤ) : L n ≠ 0 := basis_inl n ▸ basis.ne_zero _

/-- The central term is really there: `[L_2, L_{-2}]` is not `4 L_0`. -/
theorem lie_L_two_L_neg_two_ne : ⁅L 2, L (-2)⁆ ≠ (4 : ℂ) • L 0 := by
  rw [lie_L_two_L_neg_two]
  intro h
  have h2 : (1 / 2 : ℂ) • C = 0 := by simpa using h
  exact C_ne_zero ((smul_eq_zero.1 h2).resolve_left (by norm_num))

/-- The element `C` is central. -/
theorem lie_C (x : VirasoroAlgebra) : ⁅C, x⁆ = 0 := by
  have hx : x ∈ Submodule.span ℂ (Set.range L ∪ {C}) := span_L_C ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨n, rfl⟩ | rfl
    · exact lie_C_L n
    · exact lie_self C
  | zero => exact lie_zero C
  | add x y _ _ hx hy =>
    rw [show ⁅C, x + y⁆ = ⁅C, x⁆ + ⁅C, y⁆ from lie_add C x y, hx, hy, add_zero]
  | smul a x _ hx => rw [show ⁅C, a • x⁆ = a • ⁅C, x⁆ from lie_smul a C x, hx, smul_zero]

/-- Modulo the line `ℂ C` the generators satisfy the relations of the Witt algebra:
`[L_m, L_n] - (m - n) L_{m+n}` lies in the span of `C`. -/
theorem lie_L_L_mem_span_C (m n : ℤ) :
    ⁅L m, L n⁆ - ((m - n : ℤ) : ℂ) • L (m + n) ∈ Submodule.span ℂ {C} := by
  rw [lie_L_L, add_sub_cancel_left]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self C)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule VirasoroAlgebra V]
  [LieModule ℂ VirasoroAlgebra V]

/-- The adjoint module has central charge `0`. -/
theorem hasCentralCharge_self : HasCentralCharge VirasoroAlgebra 0 := fun x => by
  rw [zero_smul]
  exact lie_C x

omit [LieModule ℂ VirasoroAlgebra V] in
/-- A module other than `0` has at most one central charge. -/
theorem HasCentralCharge.unique [Nontrivial V] {c c' : ℂ} (h : HasCentralCharge V c)
    (h' : HasCentralCharge V c') : c = c' := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  exact smul_left_injective ℂ hv ((h v).symm.trans (h' v))

/-- The adjoint module has no central charge other than `0`. -/
theorem hasCentralCharge_self_iff {c : ℂ} : HasCentralCharge VirasoroAlgebra c ↔ c = 0 :=
  haveI : Nontrivial VirasoroAlgebra := ⟨⟨C, 0, C_ne_zero⟩⟩
  ⟨fun h => h.unique hasCentralCharge_self, fun h => h ▸ hasCentralCharge_self⟩

omit [LieModule ℂ VirasoroAlgebra V] in
/-- The module `0` has every central charge. -/
theorem hasCentralCharge_of_subsingleton [Subsingleton V] (c : ℂ) : HasCentralCharge V c :=
  fun _ => Subsingleton.elim _ _

/-- In a module of central charge `c` the operators of the `L_n` obey the Virasoro relations
with `C` replaced by the number `c`. -/
theorem HasCentralCharge.lie_L_lie_L {c : ℂ} (hc : HasCentralCharge V c) (m n : ℤ) (v : V) :
    ⁅L m, ⁅L n, v⁆⁆ - ⁅L n, ⁅L m, v⁆⁆ = ((m - n : ℤ) : ℂ) • ⁅L (m + n), v⁆ +
      (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) / 12 * c else 0) • v := by
  rw [← lie_lie, lie_L_L, add_lie, smul_lie, smul_lie, hc v, smul_smul]
  split_ifs <;> simp

section Oscillator

open Virasoro.Oscillator

variable (μ : ℂ) [LieRingModule VirasoroAlgebra Fock] [LieModule ℂ VirasoroAlgebra Fock]
  (hL : ∀ (n : ℤ) (f : Fock), ⁅L n, f⁆ = Virasoro.Oscillator.L μ n f)

include hL

/-- On the Fock space of one free boson, with `L_n` acting by the oscillator operators, the
central element acts as the identity, however the module structure was obtained. -/
theorem lie_C_of_oscillator (f : Fock) : ⁅C, f⁆ = f := by
  have h1 : ⁅⁅L 2, L (-2)⁆, f⁆ = (4 : ℂ) • ⁅L 0, f⁆ + (1 / 2 : ℂ) • ⁅C, f⁆ := by
    rw [lie_L_two_L_neg_two, add_lie, smul_lie, smul_lie]
  have h2 := LinearMap.congr_fun (Virasoro.Oscillator.lie_L μ 2 (-2)) f
  simp only [lie_lie, hL] at h1
  rw [Ring.lie_def] at h2
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.one_apply] at h2
  norm_num at h2
  rw [h2] at h1
  have h3 : (1 / 2 : ℂ) • f = (1 / 2 : ℂ) • ⁅C, f⁆ := by
    have h4 := add_left_cancel h1
    simpa using h4
  exact (smul_right_injective Fock (by norm_num : (1 / 2 : ℂ) ≠ 0) h3).symm

/-- The Fock space of one free boson has central charge `1` and no other. -/
theorem hasCentralCharge_oscillator_iff {c : ℂ} : HasCentralCharge Fock c ↔ c = 1 := by
  have h1 : HasCentralCharge Fock 1 := fun f => by rw [one_smul, lie_C_of_oscillator μ hL]
  exact ⟨fun h => h.unique h1, fun h => h ▸ h1⟩

end Oscillator

end VirasoroAlgebra
