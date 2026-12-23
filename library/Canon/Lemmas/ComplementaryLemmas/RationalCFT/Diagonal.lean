import Canon.Algebra.Vertex.Orbifold.Basic
import Canon.Lemmas.ComplementaryLemmas.RationalCFT.Energy
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Diagonal rational conformal field theories

Representations `M_i` of a chiral algebra with their fusion rules give the diagonal theory, whose
states are `⊕_i M_i ⊗ M̄_i`. Two such families have a product.
-/

open TensorProduct

noncomputable section

namespace ComplementaryLemmas.RationalCFT

/-- Representations of a chiral algebra with Virasoro modes of the same central charge, fusion rules,
and a vacuum: up to factors the only state of energy zero, while no energy is below zero. -/
structure Chiral (ι : Type*) (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] where
  /-- The label of the basic representation. -/
  vacuum : ι
  /-- The label of the conjugate representation. -/
  conj : ι → ι
  conj_vacuum : conj vacuum = vacuum
  /-- The fusion coefficients. -/
  fusion : ι → ι → ι → ℕ
  fusion_comm : ∀ i j l, fusion i j l = fusion j i l
  fusion_rotate : ∀ i j l, fusion i j l = fusion j l i
  fusion_vacuum_conj : ∀ i, fusion vacuum i (conj i) = 1
  fusion_vacuum_of_ne : ∀ i j, j ≠ conj i → fusion vacuum i j = 0
  fusion_assoc : ∀ i j l m, ∑ᶠ n, fusion i j (conj n) * fusion n l m =
    ∑ᶠ n, fusion j l (conj n) * fusion i n m
  /-- The central charge. -/
  c : ℂ
  /-- The Virasoro modes of the representations. -/
  L : ∀ i, ℤ → Module.End ℂ (M i)
  mul_sub : ∀ i m n, L i m * L i n - L i n * L i m = ((m - n : ℤ) : ℂ) • L i (m + n) +
    (if m + n = 0 then c / 12 * (m ^ 3 - m : ℤ) else 0) • 1
  nontrivial : ∀ i, Nontrivial (M i)
  isNonneg : ∀ i, IsNonneg (L i 0)
  /-- The vacuum. -/
  state : M vacuum
  state_ne_zero : state ≠ 0
  L_state : ∀ n, -1 ≤ n → L vacuum n state = 0
  eq_smul_state : ∀ x, L vacuum 0 x = 0 → ∃ a : ℂ, x = a • state
  eq_zero : ∀ i, i ≠ vacuum → ∀ x, L i 0 x = 0 → x = 0

namespace Chiral

variable {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
  (S : Chiral ι M)

/-- The left (`false`) and right (`true`) modes on `M_i ⊗ M̄_i`. -/
def mode (b : Bool) (n : ℤ) (i : ι) : Module.End ℂ (M i ⊗[ℂ] M i) :=
  if b then (S.L i n).lTensor (M i) else (S.L i n).rTensor (M i)

/-- The left and the right modes obey the Virasoro relations. -/
theorem mode_mul_sub (b : Bool) (m n : ℤ) (i : ι) :
    S.mode b m i * S.mode b n i - S.mode b n i * S.mode b m i =
      ((m - n : ℤ) : ℂ) • S.mode b (m + n) i +
        (if m + n = 0 then S.c / 12 * (m ^ 3 - m : ℤ) else 0) • 1 := by
  cases b
  · simp only [mode, Bool.false_eq_true, if_false, ← LinearMap.rTensor_mul, ← LinearMap.rTensor_sub,
      S.mul_sub, LinearMap.rTensor_add, LinearMap.rTensor_smul]
    rw [Module.End.one_eq_id, Module.End.one_eq_id, LinearMap.rTensor_id]
  · simp only [mode, if_true, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_sub,
      S.mul_sub, LinearMap.lTensor_add, LinearMap.lTensor_smul]
    rw [Module.End.one_eq_id, Module.End.one_eq_id, LinearMap.lTensor_id]

/-- The states with components only in `M_i ⊗ M̄_j`, which is there only for `i = j`. -/
def sector (p : ι × ι) : Submodule ℂ (∀ i, M i ⊗[ℂ] M i) where
  carrier := {f | ∀ i, (i, i) ≠ p → f i = 0}
  add_mem' hf hg i hi := by rw [Pi.add_apply, hf i hi, hg i hi, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' a _ hf i hi := by rw [Pi.smul_apply, hf i hi, smul_zero]

/-- The sectors are independent. -/
theorem iSupIndep_sector : iSupIndep (sector (M := M)) := by
  intro p
  rw [Submodule.disjoint_def]
  intro f hf hf'
  have h (i : ι) (hi : (i, i) = p) :
      ⨆ (q) (_ : q ≠ p), sector (M := M) q ≤ LinearMap.ker (LinearMap.proj i) :=
    iSup₂_le fun q hq g hg => hg i fun h => hq (h.symm.trans hi)
  refine funext fun i => ?_
  by_cases hi : (i, i) = p
  exacts [h i hi hf', hf i hi]

/-- The sectors span the states. -/
theorem iSup_sector [Finite ι] : ⨆ p, sector (M := M) p = ⊤ := by
  classical
  refine eq_top_iff.2 ((LinearMap.iSup_range_single ℂ fun i => M i ⊗[ℂ] M i).symm.trans_le
    (iSup_le fun i => le_iSup_of_le (i, i) ?_))
  rintro _ ⟨x, rfl⟩ j hj
  rw [LinearMap.single_apply, Pi.single_eq_of_ne fun h => hj (by rw [h])]

open Classical in
/-- The vector `x` of `M_i ⊗ M̄_i` as a state. -/
def inSector (i : ι) : M i ⊗[ℂ] M i →ₗ[ℂ] ∀ i, M i ⊗[ℂ] M i :=
  LinearMap.single ℂ (fun i => M i ⊗[ℂ] M i) i

/-- The component in `M_i ⊗ M̄_i` of the vector `x` of this space is `x`. -/
theorem inSector_same (i : ι) (x : M i ⊗[ℂ] M i) : inSector i x i = x := by
  classical rw [inSector, LinearMap.single_apply, Pi.single_eq_same]

/-- The vector `x` of `M_i ⊗ M̄_i` lies in this sector. -/
theorem inSector_mem (i : ι) (x : M i ⊗[ℂ] M i) : inSector i x ∈ sector (i, i) := fun j hj => by
  classical rw [inSector, LinearMap.single_apply, Pi.single_eq_of_ne fun h => hj (by rw [h])]

/-- The diagonal theory. -/
def theory [Finite ι] : RationalCFT ℂ ι (∀ i, M i ⊗[ℂ] M i) where
  vacuum := S.vacuum
  conj := S.conj
  conj_vacuum := S.conj_vacuum
  fusion := S.fusion
  fusion_comm := S.fusion_comm
  fusion_rotate := S.fusion_rotate
  fusion_vacuum_conj := S.fusion_vacuum_conj
  fusion_vacuum_of_ne := S.fusion_vacuum_of_ne
  fusion_assoc := S.fusion_assoc
  centralCharge _ := S.c
  virasoro b n := LinearMap.pi fun i => S.mode b n i ∘ₗ LinearMap.proj i
  virasoro_mul_sub b m n := LinearMap.ext fun f => funext fun i =>
    LinearMap.congr_fun (S.mode_mul_sub b m n i) (f i)
  commute_virasoro m n := LinearMap.ext fun f => funext fun i => by
    have h : S.mode false m i ∘ₗ S.mode true n i = S.mode true n i ∘ₗ S.mode false m i := by
      simp only [mode, Bool.false_eq_true, if_false, if_true, LinearMap.rTensor_comp_lTensor,
        LinearMap.lTensor_comp_rTensor]
    exact LinearMap.congr_fun h (f i)
  sector := sector
  iSupIndep_sector := iSupIndep_sector
  iSup_sector := iSup_sector
  virasoro_mem b n p f hf i hi := (congrArg (S.mode b n i) (hf i hi)).trans (map_zero _)
  exists_sector_ne_bot i := by
    have := S.nontrivial i
    obtain ⟨x, hx⟩ := exists_ne (0 : M i)
    have h : sector (M := M) (i, i) ≠ ⊥ := (Submodule.ne_bot_iff _).2
      ⟨_, inSector_mem i (x ⊗ₜ x), fun h => tmul_ne_zero hx hx
        ((inSector_same i _).symm.trans (congrFun h i))⟩
    exact ⟨⟨i, h⟩, ⟨i, h⟩⟩
  vacuumState := inSector S.vacuum (S.state ⊗ₜ S.state)
  vacuumState_ne_zero h := tmul_ne_zero S.state_ne_zero S.state_ne_zero
    ((inSector_same _ _).symm.trans (congrFun h S.vacuum))
  vacuumState_mem := inSector_mem _ _
  virasoro_vacuumState b n hn := funext fun i => by
    change S.mode b n i (inSector S.vacuum (S.state ⊗ₜ S.state) i) = 0
    by_cases hi : i = S.vacuum
    · subst hi
      rw [inSector_same, mode]
      split_ifs
      · rw [LinearMap.lTensor_tmul, S.L_state n hn, tmul_zero]
      · rw [LinearMap.rTensor_tmul, S.L_state n hn, zero_tmul]
    · rw [inSector_mem S.vacuum (S.state ⊗ₜ S.state) i fun h => hi (congrArg Prod.fst h), map_zero]
  eq_smul_vacuumState f hf := by
    have h0 (i : ι) : (S.L i 0).rTensor (M i) (f i) = 0 := congrFun (hf false 0 (by norm_num)) i
    have h1 (i : ι) : (S.L i 0).lTensor (M i) (f i) = 0 := congrFun (hf true 0 (by norm_num)) i
    obtain ⟨a, ha⟩ := eq_smul_tmul S.eq_smul_state S.eq_smul_state (h0 _) (h1 _)
    refine ⟨a, funext fun i => ?_⟩
    change f i = a • inSector S.vacuum (S.state ⊗ₜ S.state) i
    by_cases hi : i = S.vacuum
    · subst hi
      rw [inSector_same, ha]
    · have h2 (x : M i) (hx : S.L i 0 x = 0) : ∃ a : ℂ, x = a • (0 : M i) :=
        ⟨0, (S.eq_zero i hi x hx).trans (smul_zero _).symm⟩
      obtain ⟨b, hb⟩ := eq_smul_tmul h2 h2 (h0 i) (h1 i)
      rw [hb, inSector_mem S.vacuum (S.state ⊗ₜ S.state) i fun h => hi (congrArg Prod.fst h),
        zero_tmul, smul_zero, smul_zero]

/-- A sum over pairs of products is a product of sums. -/
theorem finsum_prod_mul {κ : Type*} [Finite ι] [Finite κ] (f : ι → ℕ) (g : κ → ℕ) :
    ∑ᶠ p : ι × κ, f p.1 * g p.2 = (∑ᶠ i, f i) * ∑ᶠ j, g j := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_prod_type, Finset.sum_mul_sum]

variable {κ : Type*} {N : κ → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module ℂ (N i)]

/-- The product of two families of representations. -/
def prod [Finite ι] [Finite κ] (T : Chiral κ N) :
    Chiral (ι × κ) fun p => M p.1 ⊗[ℂ] N p.2 where
  vacuum := (S.vacuum, T.vacuum)
  conj p := (S.conj p.1, T.conj p.2)
  conj_vacuum := Prod.ext S.conj_vacuum T.conj_vacuum
  fusion p q r := S.fusion p.1 q.1 r.1 * T.fusion p.2 q.2 r.2
  fusion_comm p q r := by rw [S.fusion_comm, T.fusion_comm]
  fusion_rotate p q r := by rw [S.fusion_rotate, T.fusion_rotate]
  fusion_vacuum_conj p := by rw [S.fusion_vacuum_conj, T.fusion_vacuum_conj]
  fusion_vacuum_of_ne p q h := by
    by_cases h1 : q.1 = S.conj p.1
    · rw [T.fusion_vacuum_of_ne _ _ fun h2 => h (Prod.ext h1 h2), mul_zero]
    · rw [S.fusion_vacuum_of_ne _ _ h1, zero_mul]
  fusion_assoc p q r s := by
    simp only [mul_mul_mul_comm]
    rw [finsum_prod_mul (fun n => S.fusion p.1 q.1 (S.conj n) * S.fusion n r.1 s.1)
      fun n => T.fusion p.2 q.2 (T.conj n) * T.fusion n r.2 s.2,
      finsum_prod_mul (fun n => S.fusion q.1 r.1 (S.conj n) * S.fusion p.1 n s.1)
      fun n => T.fusion q.2 r.2 (T.conj n) * T.fusion p.2 n s.2, S.fusion_assoc, T.fusion_assoc]
  c := S.c + T.c
  L p n := (S.L p.1 n).rTensor (N p.2) + (T.L p.2 n).lTensor (M p.1)
  mul_sub p m n := by
    have h1 := congrArg (LinearMap.rTensor (N p.2)) (S.mul_sub p.1 m n)
    have h2 := congrArg (LinearMap.lTensor (M p.1)) (T.mul_sub p.2 m n)
    have h3 (m n : ℤ) : (S.L p.1 m).rTensor (N p.2) * (T.L p.2 n).lTensor (M p.1) =
        (T.L p.2 n).lTensor (M p.1) * (S.L p.1 m).rTensor (N p.2) := by
      rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.rTensor_comp_lTensor,
        LinearMap.lTensor_comp_rTensor]
    rw [LinearMap.rTensor_sub, LinearMap.rTensor_add, LinearMap.rTensor_smul, LinearMap.rTensor_smul,
      LinearMap.rTensor_mul, LinearMap.rTensor_mul, Module.End.one_eq_id, LinearMap.rTensor_id] at h1
    rw [LinearMap.lTensor_sub, LinearMap.lTensor_add, LinearMap.lTensor_smul, LinearMap.lTensor_smul,
      LinearMap.lTensor_mul, LinearMap.lTensor_mul, Module.End.one_eq_id, LinearMap.lTensor_id] at h2
    have h4 : (if m + n = 0 then (S.c + T.c) / 12 * (m ^ 3 - m : ℤ) else 0 : ℂ) =
        (if m + n = 0 then S.c / 12 * (m ^ 3 - m : ℤ) else 0) +
          if m + n = 0 then T.c / 12 * (m ^ 3 - m : ℤ) else 0 := by
      split_ifs <;> ring
    rw [h4, Module.End.one_eq_id]
    simp only [add_mul, mul_add, h3 m n, h3 n m]
    linear_combination (norm := module) h1 + h2
  nontrivial p := by
    have := S.nontrivial p.1
    have := T.nontrivial p.2
    obtain ⟨x, hx⟩ := exists_ne (0 : M p.1)
    obtain ⟨y, hy⟩ := exists_ne (0 : N p.2)
    exact ⟨_, _, tmul_ne_zero hx hy⟩
  isNonneg p := ((S.isNonneg p.1).tensor (T.isNonneg p.2)).1
  state := S.state ⊗ₜ T.state
  state_ne_zero := tmul_ne_zero S.state_ne_zero T.state_ne_zero
  L_state n hn := by
    rw [LinearMap.add_apply, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, S.L_state n hn,
      T.L_state n hn, zero_tmul, tmul_zero, add_zero]
  eq_smul_state x hx := by
    obtain ⟨h1, h2⟩ := ((S.isNonneg S.vacuum).tensor (T.isNonneg T.vacuum)).2 x hx
    exact eq_smul_tmul S.eq_smul_state T.eq_smul_state h1 h2
  eq_zero p hp x hx := by
    obtain ⟨h1, h2⟩ := ((S.isNonneg p.1).tensor (T.isNonneg p.2)).2 x hx
    by_cases hp1 : p.1 = S.vacuum
    · have h3 := Module.Flat.lTensor_preserves_injective_linearMap (M := M p.1) (T.L p.2 0)
        ((injective_iff_map_eq_zero _).2 (T.eq_zero p.2 fun hp2 => hp (Prod.ext hp1 hp2)))
      exact h3 (h2.trans (map_zero _).symm)
    · have h3 := Module.Flat.rTensor_preserves_injective_linearMap (M := N p.2) (S.L p.1 0)
        ((injective_iff_map_eq_zero _).2 (S.eq_zero p.1 hp1))
      exact h3 (h1.trans (map_zero _).symm)

end Chiral

end ComplementaryLemmas.RationalCFT
