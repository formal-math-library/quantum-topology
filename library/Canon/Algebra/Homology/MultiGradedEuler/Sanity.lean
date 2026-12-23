import Canon.Algebra.Homology.MultiGradedEuler
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Localization.FractionRing

open AddMonoidAlgebra (single)

universe u v w

namespace MultiGraded

section Plumbing

variable {k : Type u} [Ring k] {M N : Type v} [AddCommGroup M] [Module k M]
  [AddCommGroup N] [Module k N]

/-- A basis element `single s (±n)` vanishes exactly when `n = 0`. -/
theorem single_negOnePow_mul_eq_zero_iff {Γ : Type w} (i : ℤ) (s : Γ) (n : ℕ) :
    single s ((i.negOnePow : ℤ) * (n : ℤ)) = 0 ↔ n = 0 := by
  rw [AddMonoidAlgebra.single_eq_zero, mul_eq_zero, Nat.cast_eq_zero,
    or_iff_right (Units.ne_zero _)]

/-- The finrank lemma: `ℤ^n` has finrank `n` over `ℤ`. -/
theorem finrank_int_fin_fun (n : ℕ) : Module.finrank ℤ (Fin n → ℤ) = n := by
  simp

/-- An empty slot has finrank `0` (over a nontrivial ring; over the trivial ring it is `1`). -/
theorem finrank_ite_neg [Nontrivial k] {c : Prop} [Decidable c] (hc : ¬c) (n : ℕ) :
    Module.finrank k (Fin (if c then n else 0) → M) = 0 := by
  rw [if_neg hc]
  exact Module.finrank_zero_of_subsingleton

/-- A slot holding one copy of `M` has the finrank of `M`. -/
theorem finrank_ite_pos_one {c : Prop} [Decidable c] (hc : c) :
    Module.finrank k (Fin (if c then 1 else 0) → M) = Module.finrank k M := by
  rw [if_pos hc]
  exact (LinearEquiv.funUnique (Fin 1) k M).finrank_eq

/-- A slot holding `n` copies of `k` has finrank `n`. -/
theorem finrank_ite_pos_self [StrongRankCondition k] {c : Prop} [Decidable c] (hc : c) (n : ℕ) :
    Module.finrank k (Fin (if c then n else 0) → k) = n := by
  rw [if_pos hc]
  simp

/-- Two empty slots: finrank `0` (over a nontrivial ring). -/
theorem finrank_prod_ite_neg_neg [Nontrivial k] {c d : Prop} [Decidable c] [Decidable d] (hc : ¬c) (hd : ¬d) :
    Module.finrank k ((Fin (if c then 1 else 0) → M) × (Fin (if d then 1 else 0) → N)) = 0 := by
  rw [if_neg hc, if_neg hd]
  exact Module.finrank_zero_of_subsingleton

/-- First slot full, second empty: the finrank of `M`. -/
theorem finrank_prod_ite_pos_neg {c d : Prop} [Decidable c] [Decidable d] (hc : c) (hd : ¬d) :
    Module.finrank k ((Fin (if c then 1 else 0) → M) × (Fin (if d then 1 else 0) → N)) =
      Module.finrank k M := by
  rw [if_pos hc, if_neg hd]
  exact ((LinearEquiv.prodUnique (R := k)).trans (LinearEquiv.funUnique (Fin 1) k M)).finrank_eq

/-- First slot empty, second full: the finrank of `N`. -/
theorem finrank_prod_ite_neg_pos {c d : Prop} [Decidable c] [Decidable d] (hc : ¬c) (hd : d) :
    Module.finrank k ((Fin (if c then 1 else 0) → M) × (Fin (if d then 1 else 0) → N)) =
      Module.finrank k N := by
  rw [if_neg hc, if_pos hd]
  exact ((LinearEquiv.uniqueProd (R := k)).trans (LinearEquiv.funUnique (Fin 1) k N)).finrank_eq

/-- `ℚ` has finrank `1` over `ℤ` (it is not a finite `ℤ`-module). -/
theorem finrank_int_rat : Module.finrank ℤ ℚ = 1 := by
  rw [← IsFractionRing.finrank_right_eq (R := ℤ) (S := ℚ) (N := ℚ), Module.finrank_self]

/-- The torsion group `ZMod 2` has finrank `0` over `ℤ`. -/
theorem finrank_int_zmod_two : Module.finrank ℤ (ZMod 2) = 0 := by
  apply Module.finrank_eq_of_rank_eq
  rw [Nat.cast_zero, rank_eq_zero_iff]
  intro x
  refine ⟨2, two_ne_zero, ?_⟩
  rw [zsmul_eq_mul, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul]

/-- The free group `ℕ →₀ ℤ` of infinite rank has finrank `0` over `ℤ`. -/
theorem finrank_int_finsupp_nat : Module.finrank ℤ (ℕ →₀ ℤ) = 0 := by
  rw [Module.finrank, rank_finsupp_self', Cardinal.mk_nat, Cardinal.aleph0_toNat]

/-- `ℤ × ℤ` has finrank `2` over `ℤ`. -/
theorem finrank_int_prod_int : Module.finrank ℤ (ℤ × ℤ) = 2 := by
  simp

/-- The product of two basis elements: `t^{(1/2, 0)} · t^{(0, −1)} = t^{(1/2, −1)}`. -/
theorem single_mul_single_fin_two :
    (single ![1 / 2, 0] 1 * single ![0, -1] 1 : AddMonoidAlgebra ℤ (Fin 2 → ℚ)) =
      single ![1 / 2, -1] 1 := by
  rw [AddMonoidAlgebra.single_mul_single, mul_one]
  congr 1
  ext j
  fin_cases j <;> simp

end Plumbing

section General

variable {Γ : Type w} [AddCommMonoid Γ] {k : Type u} [Ring k] (C : ℤ → Γ → Type v)
  [∀ i s, AddCommGroup (C i s)] [∀ i s, Module k (C i s)]

/-- If infinitely many of the groups have finrank other than `0`, the value is `0`. -/
theorem eulerChar_eq_zero_of_infinite
    (h : {p : ℤ × Γ | Module.finrank k (C p.1 p.2) ≠ 0}.Infinite) : eulerChar k C = 0 := by
  have hsub : {p : ℤ × Γ | Module.finrank k (C p.1 p.2) ≠ 0} ⊆ Function.support fun p : ℤ × Γ =>
      single p.2 ((p.1.negOnePow : ℤ) * (Module.finrank k (C p.1 p.2) : ℤ)) :=
    fun p hp => Function.mem_support.mpr fun h0 => hp ((single_negOnePow_mul_eq_zero_iff _ _ _).mp h0)
  rw [eulerChar]
  exact finsum_of_infinite_support (h.mono hsub)

/-- The same, through an injective sequence of gradings of non-zero finrank. -/
theorem eulerChar_eq_zero_of_injective {α : Type*} [Infinite α] (f : α → ℤ × Γ)
    (hf : Function.Injective f) (h : ∀ a, Module.finrank k (C (f a).1 (f a).2) ≠ 0) :
    eulerChar k C = 0 :=
  eulerChar_eq_zero_of_infinite C (Set.infinite_of_injective_forall_mem hf h)

/-- On a family supported in a finite set `S`, the value is the finite sum over `S`. -/
theorem eulerChar_eq_sum (S : Finset (ℤ × Γ))
    (h : ∀ p ∉ S, Module.finrank k (C p.1 p.2) = 0) :
    eulerChar k C =
      ∑ p ∈ S, single p.2 ((p.1.negOnePow : ℤ) * (Module.finrank k (C p.1 p.2) : ℤ)) := by
  rw [eulerChar]
  refine finsum_eq_sum_of_support_subset _ fun p hp => ?_
  by_contra hS
  exact (Function.mem_support.mp hp) ((single_negOnePow_mul_eq_zero_iff _ _ _).mpr (h p hS))

/-- On a family supported at one grading `p₀`, the value is `(−1)^i t^s rank` at `p₀`. -/
theorem eulerChar_eq_single_of_support (p₀ : ℤ × Γ)
    (h : ∀ p ≠ p₀, Module.finrank k (C p.1 p.2) = 0) :
    eulerChar k C =
      single p₀.2 ((p₀.1.negOnePow : ℤ) * (Module.finrank k (C p₀.1 p₀.2) : ℤ)) := by
  rw [eulerChar]
  exact finsum_eq_single _ p₀ fun p hp => (single_negOnePow_mul_eq_zero_iff _ _ _).mpr (h p hp)

/-- Shifting the Maslov grading by one, `C' i s = C (i − 1) s`, changes the sign. -/
theorem eulerChar_maslov_shift :
    eulerChar k (fun i s => C (i - 1) s) = -eulerChar k C := by
  rw [eulerChar, eulerChar, ← finsum_neg_distrib]
  conv_rhs => rw [← finsum_comp_equiv (Equiv.prodCongr (Equiv.subRight (1 : ℤ)) (Equiv.refl Γ))]
  refine finsum_congr fun p => ?_
  change _ = -single p.2 (((p.1 - 1).negOnePow : ℤ) * (Module.finrank k (C (p.1 - 1) p.2) : ℤ))
  rw [Int.negOnePow_sub, Int.negOnePow_one, Units.val_mul, Units.val_neg, Units.val_one,
    mul_neg_one, neg_mul, AddMonoidAlgebra.single_neg, neg_neg]

/-- Over the trivial ring every finrank is `1`, so the value is `0`. -/
theorem eulerChar_of_subsingleton [Subsingleton k] : eulerChar k C = 0 := by
  rcases isEmpty_or_nonempty Γ with hΓ | hΓ
  · rw [eulerChar]
    exact finsum_of_isEmpty _
  · obtain ⟨s₀⟩ := hΓ
    exact eulerChar_eq_zero_of_injective C (fun i : ℤ => (i, s₀))
      (fun i j h => congrArg Prod.fst h) fun i => by simp

end General

section Shift

variable {k : Type u} [Ring k]

/-- Shifting the Alexander grading by `a`, `C' i s = C i (s − a)`, multiplies on the right by
`t^a = single a 1`. -/
theorem eulerChar_alexander_shift {G : Type w} [AddCommGroup G] (C : ℤ → G → Type v)
    [∀ i s, AddCommGroup (C i s)] [∀ i s, Module k (C i s)] (a : G) :
    eulerChar k (fun i s => C i (s - a)) = eulerChar k C * single a 1 := by
  let u : (AddMonoidAlgebra ℤ G)ˣ :=
    ⟨single a 1, single (-a) 1,
      by rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def],
      by rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one, AddMonoidAlgebra.one_def]⟩
  have hu : ∀ x, x * single a 1 = AddEquiv.mk' (Units.mulRight u) (fun x y => add_mul x y _) x :=
    fun x => rfl
  rw [hu, eulerChar, eulerChar, AddEquiv.map_finsum]
  conv_rhs => rw [← finsum_comp_equiv (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.subRight a))]
  refine finsum_congr fun p => ?_
  change _ = single (p.2 - a) ((p.1.negOnePow : ℤ) * (Module.finrank k (C p.1 (p.2 - a)) : ℤ)) *
    single a 1
  rw [AddMonoidAlgebra.single_mul_single, sub_add_cancel, mul_one]

/-- `ℓ = 0`, a one-point `Γ`: on a family of finite support the value is `single ()` of the
alternating sum of the finranks. -/
theorem eulerChar_unit (C : ℤ → Unit → Type v) [∀ i s, AddCommGroup (C i s)]
    [∀ i s, Module k (C i s)] (S : Finset ℤ) (h : ∀ i ∉ S, Module.finrank k (C i ()) = 0) :
    eulerChar k C =
      single () (∑ i ∈ S, (i.negOnePow : ℤ) * (Module.finrank k (C i ()) : ℤ)) := by
  rw [eulerChar_eq_sum C (S ×ˢ Finset.univ) fun p hp =>
      h p.1 fun hi => hp (Finset.mem_product.mpr ⟨hi, Finset.mem_univ _⟩),
    Finset.sum_product]
  simp only [Finset.univ_unique, Finset.sum_singleton]
  exact (map_sum (AddMonoidAlgebra.singleAddHom (R := ℤ) ())
    (fun i => (i.negOnePow : ℤ) * (Module.finrank k (C i ()) : ℤ)) S).symm

end Shift

section Tables

variable {Γ : Type w} [AddCommMonoid Γ]

/-- A table `r` read through `C i s := Fin (r i s) → ℤ`: the one finsum of `(−1)^i t^s r i s`. -/
theorem eulerChar_table (r : ℤ → Γ → ℕ) :
    eulerChar ℤ (fun i s => Fin (r i s) → ℤ) =
      ∑ᶠ p : ℤ × Γ, single p.2 ((p.1.negOnePow : ℤ) * (r p.1 p.2 : ℤ)) := by
  rw [eulerChar]
  exact finsum_congr fun p => by simp only [finrank_int_fin_fun]

/-- The table that is `1` on a finite set `S` of gradings: `∑_{(i, s) ∈ S} (−1)^i t^s`. -/
theorem eulerChar_indicator [DecidableEq Γ] (S : Finset (ℤ × Γ)) :
    eulerChar ℤ (fun i s => Fin (if (i, s) ∈ S then 1 else 0) → ℤ) =
      ∑ p ∈ S, single p.2 (p.1.negOnePow : ℤ) := by
  rw [eulerChar_eq_sum _ S]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hp' : (p.1, p.2) ∈ S := hp
    rw [finrank_ite_pos_self hp', Nat.cast_one, mul_one]
  · intro p hp
    have hp' : (p.1, p.2) ∉ S := hp
    exact finrank_ite_neg hp' 1

/-- `1` at `(i₀, s₀)` and `0` elsewhere gives `(−1)^{i₀} t^{s₀}`. -/
theorem eulerChar_single_table [DecidableEq Γ] (i₀ : ℤ) (s₀ : Γ) :
    eulerChar ℤ (fun i s => Fin (if (i, s) ∈ ({(i₀, s₀)} : Finset (ℤ × Γ)) then 1 else 0) → ℤ) =
      single s₀ (i₀.negOnePow : ℤ) := by
  rw [eulerChar_indicator, Finset.sum_singleton]

/-- Additive on tables of finite support. -/
theorem eulerChar_table_add (r r' : ℤ → Γ → ℕ)
    (hr : (Function.support fun p : ℤ × Γ => r p.1 p.2).Finite)
    (hr' : (Function.support fun p : ℤ × Γ => r' p.1 p.2).Finite) :
    eulerChar ℤ (fun i s => Fin (r i s + r' i s) → ℤ) =
      eulerChar ℤ (fun i s => Fin (r i s) → ℤ) + eulerChar ℤ (fun i s => Fin (r' i s) → ℤ) := by
  rw [eulerChar_table, eulerChar_table, eulerChar_table, ← finsum_add_distrib]
  · exact finsum_congr fun p => by rw [Nat.cast_add, mul_add, AddMonoidAlgebra.single_add]
  · exact hr.subset fun p hp h0 => hp (by simp [h0])
  · exact hr'.subset fun p hp h0 => hp (by simp [h0])

/-- The zero table gives `0`. -/
theorem eulerChar_zero_table : eulerChar ℤ (fun (_ : ℤ) (_ : Γ) => Fin 0 → ℤ) = 0 := by
  rw [eulerChar_eq_sum _ ∅, Finset.sum_empty]
  intro p _
  exact Module.finrank_zero_of_subsingleton

end Tables

/-- Example `V`: a `1` at `(0, 0)` and at `(−1, −1)` gives Euler characteristic `1 − t⁻¹`. -/
theorem eulerChar_table_V :
    eulerChar ℤ (fun (i : ℤ) (s : ℚ) =>
      Fin (if (i, s) ∈ ({(0, 0), (-1, -1)} : Finset (ℤ × ℚ)) then 1 else 0) → ℤ) =
        single 0 1 - single (-1) 1 := by
  rw [eulerChar_indicator, Finset.sum_pair (show ((0 : ℤ), (0 : ℚ)) ≠ (-1, -1) by norm_num)]
  simp only [Int.negOnePow_zero, Int.negOnePow_neg, Int.negOnePow_one, Units.val_one,
    Units.val_neg, AddMonoidAlgebra.single_neg, sub_eq_add_neg]

/-- `1` at `(0, 0)` and at `(1, 0)` gives `0`. -/
theorem eulerChar_table_cancel :
    eulerChar ℤ (fun (i : ℤ) (s : ℚ) =>
      Fin (if (i, s) ∈ ({(0, 0), (1, 0)} : Finset (ℤ × ℚ)) then 1 else 0) → ℤ) = 0 := by
  rw [eulerChar_indicator, Finset.sum_pair (show ((0 : ℤ), (0 : ℚ)) ≠ (1, 0) by norm_num)]
  simp only [Int.negOnePow_zero, Int.negOnePow_one, Units.val_one, Units.val_neg,
    AddMonoidAlgebra.single_neg, add_neg_cancel]

/-- `1` at `(0, 1)` gives `t = single 1 1`. -/
theorem eulerChar_table_t :
    eulerChar ℤ (fun (i : ℤ) (s : ℚ) =>
      Fin (if (i, s) ∈ ({(0, 1)} : Finset (ℤ × ℚ)) then 1 else 0) → ℤ) = single 1 1 := by
  rw [eulerChar_single_table]
  simp only [Int.negOnePow_zero, Units.val_one]

/-- Over `Γ = Fin 2 → ℚ`: `1` at `(1, (1/2, −1))` gives `−t_1^{1/2} t_2^{−1}`. -/
theorem eulerChar_table_fin_two :
    eulerChar ℤ (fun (i : ℤ) (s : Fin 2 → ℚ) =>
      Fin (if (i, s) ∈ ({(1, ![1 / 2, -1])} : Finset (ℤ × (Fin 2 → ℚ))) then 1 else 0) → ℤ) =
        -single ![1 / 2, -1] 1 := by
  rw [eulerChar_single_table]
  simp only [Int.negOnePow_one, Units.val_neg, Units.val_one, AddMonoidAlgebra.single_neg]

/-- Additivity fails without finite support. -/
theorem not_eulerChar_table_add :
    ¬ ∀ r r' : ℤ → ℚ → ℕ, eulerChar ℤ (fun i s => Fin (r i s + r' i s) → ℤ) =
      eulerChar ℤ (fun i s => Fin (r i s) → ℤ) + eulerChar ℤ (fun i s => Fin (r' i s) → ℤ) := by
  intro h
  have h1 := h (fun _ s => if s = 0 then 1 else 0)
    (fun i s => if (i, s) ∈ ({(0, 1)} : Finset (ℤ × ℚ)) then 1 else 0)
  rw [eulerChar_single_table,
    eulerChar_eq_zero_of_injective _ (fun i : ℤ => (i, (0 : ℚ))) (fun i j h => congrArg Prod.fst h),
    eulerChar_eq_zero_of_injective _ (fun i : ℤ => (i, (0 : ℚ))) (fun i j h => congrArg Prod.fst h),
    zero_add] at h1
  · exact absurd h1.symm (by simp [AddMonoidAlgebra.single_eq_zero])
  all_goals intro i; rw [finrank_int_fin_fun]; simp

open Classical in
/-- `1` at `(0, s)` for every integer `s` and at `(1, 0)`: the value is `0`. -/
theorem eulerChar_infinite_row :
    eulerChar ℤ (fun (i : ℤ) (s : ℚ) =>
      Fin (if (i = 0 ∧ ∃ n : ℤ, (n : ℚ) = s) ∨ (i = 1 ∧ s = 0) then 1 else 0) → ℤ) = 0 :=
  eulerChar_eq_zero_of_injective _ (fun n : ℤ => ((0 : ℤ), (n : ℚ)))
    (fun m n h => by simpa using congrArg Prod.snd h) fun n => by
      rw [finrank_int_fin_fun]; simp

/-- `1` at `(i, 0)` for every `i` and at `(0, 1)`: the value is `0`. -/
theorem eulerChar_infinite_column :
    eulerChar ℤ (fun (i : ℤ) (s : ℚ) => Fin (if s = 0 ∨ (i = 0 ∧ s = 1) then 1 else 0) → ℤ) = 0 :=
  eulerChar_eq_zero_of_injective _ (fun i : ℤ => (i, (0 : ℚ)))
    (fun i j h => congrArg Prod.fst h) fun i => by
      rw [finrank_int_fin_fun]; simp

open Classical in
/-- One ray, `1` at `(−2a, −a)` for `a ≥ 0` (`F_2[U]` on one generator): the value is `0`. -/
theorem eulerChar_ray :
    eulerChar ℤ (fun (i : ℤ) (s : ℚ) =>
      Fin (if i ≤ 0 ∧ (2 * s : ℚ) = i ∧ ∃ n : ℤ, (n : ℚ) = s then 1 else 0) → ℤ) = 0 :=
  eulerChar_eq_zero_of_injective _ (fun a : ℕ => (-2 * (a : ℤ), -(a : ℚ)))
    (fun a b h => by simpa using congrArg Prod.snd h) fun a => by
      dsimp only
      rw [finrank_int_fin_fun, if_pos]
      · exact one_ne_zero
      · exact ⟨by omega, by push_cast; ring, -(a : ℤ), by simp⟩

/-- `ℤ × ℤ` at `(0, 0)`, over `ℤ`: `single 0 2`. -/
theorem eulerChar_int_prod :
    eulerChar ℤ (fun (i : ℤ) (s : ℚ) => Fin (if i = 0 ∧ s = 0 then 1 else 0) → ℤ × ℤ) =
      single 0 2 := by
  rw [eulerChar_eq_single_of_support _ (0, 0)]
  · have h0 : (0 : ℤ) = 0 ∧ (0 : ℚ) = 0 := ⟨rfl, rfl⟩
    rw [finrank_ite_pos_one h0, finrank_int_prod_int]
    simp
  · intro p hp
    exact finrank_ite_neg (fun h => hp (Prod.ext h.1 h.2)) 1

/-- `ZMod 2` at `(0, 0)`, over `ℤ`: `0`. -/
theorem eulerChar_zmod_two_int :
    eulerChar ℤ (fun (i : ℤ) (s : ℚ) => Fin (if i = 0 ∧ s = 0 then 1 else 0) → ZMod 2) = 0 := by
  rw [eulerChar_eq_single_of_support _ (0, 0)]
  · have h0 : (0 : ℤ) = 0 ∧ (0 : ℚ) = 0 := ⟨rfl, rfl⟩
    rw [finrank_ite_pos_one h0, finrank_int_zmod_two]
    simp
  · intro p hp
    exact finrank_ite_neg (fun h => hp (Prod.ext h.1 h.2)) 1

/-- `ZMod 2` at `(0, 0)`, over `ZMod 2`: `single 0 1`. -/
theorem eulerChar_zmod_two_zmod_two :
    eulerChar (ZMod 2) (fun (i : ℤ) (s : ℚ) => Fin (if i = 0 ∧ s = 0 then 1 else 0) → ZMod 2) =
      single 0 1 := by
  rw [eulerChar_eq_single_of_support _ (0, 0)]
  · have h0 : (0 : ℤ) = 0 ∧ (0 : ℚ) = 0 := ⟨rfl, rfl⟩
    rw [finrank_ite_pos_self h0]
    simp
  · intro p hp
    exact finrank_ite_neg (fun h => hp (Prod.ext h.1 h.2)) 1

/-- `(ZMod 2)²` at `(0, 0)`, over `ZMod 2`: `single 0 2`, with integer coefficients. -/
theorem eulerChar_zmod_two_two :
    (eulerChar (ZMod 2) (fun (i : ℤ) (s : ℚ) => Fin (if i = 0 ∧ s = 0 then 2 else 0) → ZMod 2) :
      AddMonoidAlgebra ℤ ℚ) = single 0 2 := by
  rw [eulerChar_eq_single_of_support _ (0, 0)]
  · have h0 : (0 : ℤ) = 0 ∧ (0 : ℚ) = 0 := ⟨rfl, rfl⟩
    rw [finrank_ite_pos_self h0]
    simp
  · intro p hp
    exact finrank_ite_neg (fun h => hp (Prod.ext h.1 h.2)) 2

/-- The same value is not `0` (it would be, were the coefficients taken in `ZMod 2`). -/
theorem eulerChar_zmod_two_two_ne_zero :
    eulerChar (ZMod 2) (fun (i : ℤ) (s : ℚ) => Fin (if i = 0 ∧ s = 0 then 2 else 0) → ZMod 2) ≠
      0 := by
  rw [eulerChar_zmod_two_two]
  exact AddMonoidAlgebra.single_ne_zero.mpr two_ne_zero

/-- `ℚ` at `(0, 0)`, over `ℤ`: `single 0 1` (`ℚ` is not a finite `ℤ`-module). -/
theorem eulerChar_rat :
    eulerChar ℤ (fun (i : ℤ) (s : ℚ) => Fin (if i = 0 ∧ s = 0 then 1 else 0) → ℚ) =
      single 0 1 := by
  rw [eulerChar_eq_single_of_support _ (0, 0)]
  · have h0 : (0 : ℤ) = 0 ∧ (0 : ℚ) = 0 := ⟨rfl, rfl⟩
    rw [finrank_ite_pos_one h0, finrank_int_rat]
    simp
  · intro p hp
    exact finrank_ite_neg (fun h => hp (Prod.ext h.1 h.2)) 1

/-- `ℕ →₀ ℤ` (infinite rank) at `(0, 0)`, over `ℤ`: `0`. -/
theorem eulerChar_finsupp :
    eulerChar ℤ (fun (i : ℤ) (s : ℚ) => Fin (if i = 0 ∧ s = 0 then 1 else 0) → (ℕ →₀ ℤ)) = 0 := by
  rw [eulerChar_eq_single_of_support _ (0, 0)]
  · have h0 : (0 : ℤ) = 0 ∧ (0 : ℚ) = 0 := ⟨rfl, rfl⟩
    rw [finrank_ite_pos_one h0, finrank_int_finsupp_nat]
    simp
  · intro p hp
    exact finrank_ite_neg (fun h => hp (Prod.ext h.1 h.2)) 1

/-- `ℕ →₀ ℤ` at `(0, 0)` and `ℤ` at `(0, 1)`, over `ℤ`: `single 1 1`. -/
theorem eulerChar_finsupp_int :
    eulerChar ℤ (fun (i : ℤ) (s : ℚ) =>
      (Fin (if i = 0 ∧ s = 0 then 1 else 0) → (ℕ →₀ ℤ)) ×
        (Fin (if i = 0 ∧ s = 1 then 1 else 0) → ℤ)) = single 1 1 := by
  rw [eulerChar_eq_single_of_support _ (0, 1)]
  · have hc : ¬((0 : ℤ) = 0 ∧ (1 : ℚ) = 0) := by norm_num
    have hd : (0 : ℤ) = 0 ∧ (1 : ℚ) = 1 := ⟨rfl, rfl⟩
    rw [finrank_prod_ite_neg_pos hc hd, Module.finrank_self]
    simp
  · intro p hp
    have hd : ¬(p.1 = 0 ∧ p.2 = 1) := fun h => hp (Prod.ext h.1 h.2)
    by_cases hc : p.1 = 0 ∧ p.2 = 0
    · rw [finrank_prod_ite_pos_neg hc hd, finrank_int_finsupp_nat]
    · rw [finrank_prod_ite_neg_neg hc hd]

/-- `ZMod 2` at every `(i, 0)` with `i ≠ 0` and `ℤ` at `(0, 0)`, over `ℤ`: `single 0 1`. -/
theorem eulerChar_zmod_two_row_int :
    eulerChar ℤ (fun (i : ℤ) (s : ℚ) =>
      (Fin (if s = 0 ∧ i ≠ 0 then 1 else 0) → ZMod 2) ×
        (Fin (if i = 0 ∧ s = 0 then 1 else 0) → ℤ)) = single 0 1 := by
  rw [eulerChar_eq_single_of_support _ (0, 0)]
  · have hc : ¬((0 : ℚ) = 0 ∧ (0 : ℤ) ≠ 0) := fun h => h.2 rfl
    have hd : (0 : ℤ) = 0 ∧ (0 : ℚ) = 0 := ⟨rfl, rfl⟩
    rw [finrank_prod_ite_neg_pos hc hd, Module.finrank_self]
    simp
  · intro p hp
    have hd : ¬(p.1 = 0 ∧ p.2 = 0) := fun h => hp (Prod.ext h.1 h.2)
    by_cases hc : p.2 = 0 ∧ p.1 ≠ 0
    · rw [finrank_prod_ite_pos_neg hc hd, finrank_int_zmod_two]
    · rw [finrank_prod_ite_neg_neg hc hd]

/-- `ℕ →₀ ℤ` at every `(i, 0)` with `i ≠ 0` and `ℤ` at `(0, 0)`, over `ℤ`: `single 0 1`. -/
theorem eulerChar_finsupp_row_int :
    eulerChar ℤ (fun (i : ℤ) (s : ℚ) =>
      (Fin (if s = 0 ∧ i ≠ 0 then 1 else 0) → (ℕ →₀ ℤ)) ×
        (Fin (if i = 0 ∧ s = 0 then 1 else 0) → ℤ)) = single 0 1 := by
  rw [eulerChar_eq_single_of_support _ (0, 0)]
  · have hc : ¬((0 : ℚ) = 0 ∧ (0 : ℤ) ≠ 0) := fun h => h.2 rfl
    have hd : (0 : ℤ) = 0 ∧ (0 : ℚ) = 0 := ⟨rfl, rfl⟩
    rw [finrank_prod_ite_neg_pos hc hd, Module.finrank_self]
    simp
  · intro p hp
    have hd : ¬(p.1 = 0 ∧ p.2 = 0) := fun h => hp (Prod.ext h.1 h.2)
    by_cases hc : p.2 = 0 ∧ p.1 ≠ 0
    · rw [finrank_prod_ite_pos_neg hc hd, finrank_int_finsupp_nat]
    · rw [finrank_prod_ite_neg_neg hc hd]

section Coeff

variable {Γ : Type w} {k : Type u} [Ring k] (C : ℤ → Γ → Type v)
  [∀ i s, AddCommGroup (C i s)] [∀ i s, Module k (C i s)]

/-- If infinitely many Maslov gradings `i` have finrank of `C i s` other than `0` at one `s`, the
coefficient at `s` is `0`. -/
theorem eulerCoeff_eq_zero_of_infinite (s : Γ)
    (h : {i : ℤ | Module.finrank k (C i s) ≠ 0}.Infinite) : eulerCoeff k C s = 0 := by
  have hsub : {i : ℤ | Module.finrank k (C i s) ≠ 0} ⊆ Function.support fun i : ℤ =>
      (i.negOnePow : ℤ) * (Module.finrank k (C i s) : ℤ) := fun i hi h0 => hi (by
    rwa [mul_eq_zero, or_iff_right (Units.ne_zero _), Nat.cast_eq_zero] at h0)
  rw [eulerCoeff]
  exact finsum_of_infinite_support (h.mono hsub)

/-- On a family whose groups at `s` lie in finitely many Maslov gradings `S`, the coefficient at
`s` is the finite sum over `S`. -/
theorem eulerCoeff_eq_sum (s : Γ) (S : Finset ℤ) (h : ∀ i ∉ S, Module.finrank k (C i s) = 0) :
    eulerCoeff k C s = ∑ i ∈ S, (i.negOnePow : ℤ) * (Module.finrank k (C i s) : ℤ) := by
  rw [eulerCoeff]
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  by_contra hS
  exact (Function.mem_support.mp hi) (by rw [h i hS, Nat.cast_zero, mul_zero])

/-- The lemma of agreement: where finitely many pairs `(i, s)` have finrank other than `0`, the
coefficient of `t^s` in `eulerChar k C` is `eulerCoeff k C s`. -/
theorem coeff_eulerChar_eq_eulerCoeff [AddCommMonoid Γ]
    (h : {p : ℤ × Γ | Module.finrank k (C p.1 p.2) ≠ 0}.Finite) (s : Γ) :
    (eulerChar k C).coeff s = eulerCoeff k C s := by
  have hsupp : (Function.support fun p : ℤ × Γ => single p.2
      ((p.1.negOnePow : ℤ) * (Module.finrank k (C p.1 p.2) : ℤ))).Finite := by
    refine h.subset fun p hp h0 => hp ?_
    dsimp only
    rw [h0, Nat.cast_zero, mul_zero, AddMonoidAlgebra.single_zero]
  have hsupp' : (Function.support fun p : ℤ × Γ => Finsupp.single p.2
      ((p.1.negOnePow : ℤ) * (Module.finrank k (C p.1 p.2) : ℤ)) s).Finite := by
    refine h.subset fun p hp h0 => hp ?_
    dsimp only
    rw [h0, Nat.cast_zero, mul_zero, Finsupp.single_zero, Finsupp.zero_apply]
  rw [eulerChar, eulerCoeff,
    show ∀ x : AddMonoidAlgebra ℤ Γ, x.coeff s =
      ((Finsupp.applyAddHom s).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom) x
      from fun _ => rfl,
    AddMonoidHom.map_finsum _ hsupp]
  change ∑ᶠ p : ℤ × Γ, Finsupp.single p.2
      ((p.1.negOnePow : ℤ) * (Module.finrank k (C p.1 p.2) : ℤ)) s = _
  rw [finsum_curry _ hsupp']
  refine finsum_congr fun i => ?_
  rw [finsum_eq_single _ s fun t ht => Finsupp.single_eq_of_ne' ht, Finsupp.single_eq_same]

end Coeff

/-- Example `V`: a `1` at `(0, 0)` and at `(−1, −1)`; the coefficient of `t⁻¹` is `−1`. -/
theorem eulerCoeff_table_V :
    eulerCoeff ℤ (fun (i : ℤ) (s : ℚ) =>
      Fin (if (i, s) ∈ ({(0, 0), (-1, -1)} : Finset (ℤ × ℚ)) then 1 else 0) → ℤ) (-1) = -1 := by
  have hV : ((-1 : ℤ), (-1 : ℚ)) ∈ ({(0, 0), (-1, -1)} : Finset (ℤ × ℚ)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [eulerCoeff, finsum_eq_single _ (-1) fun i hi => ?_]
  · rw [finrank_int_fin_fun, if_pos hV, Int.negOnePow_neg, Int.negOnePow_one, Units.val_neg,
      Units.val_one, Nat.cast_one, mul_one]
  · rw [finrank_int_fin_fun, if_neg, Nat.cast_zero, mul_zero]
    intro hm
    rcases Finset.mem_insert.mp hm with h0 | h1
    · exact absurd (congrArg Prod.snd h0) (by norm_num)
    · exact hi (congrArg Prod.fst (Finset.mem_singleton.mp h1))

/-- The telling row: `1` at `(0, s)` for every `s : ℚ`. Infinitely many groups are non-zero, so
`eulerChar` is the conventional `0`; the coefficient at `s = 0` is `1`. -/
theorem eulerCoeff_infinite_row :
    eulerChar ℤ (fun (i : ℤ) (_ : ℚ) => Fin (if i = 0 then 1 else 0) → ℤ) = 0 ∧
      eulerCoeff ℤ (fun (i : ℤ) (_ : ℚ) => Fin (if i = 0 then 1 else 0) → ℤ) 0 = 1 := by
  refine ⟨eulerChar_eq_zero_of_injective _ (fun n : ℤ => ((0 : ℤ), (n : ℚ)))
    (fun m n h => Int.cast_injective (congrArg Prod.snd h)) fun n => ?_, ?_⟩
  · rw [finrank_int_fin_fun, if_pos rfl]
    exact one_ne_zero
  · rw [eulerCoeff, finsum_eq_single _ (0 : ℤ) fun i hi => by
      rw [finrank_int_fin_fun, if_neg hi, Nat.cast_zero, mul_zero]]
    rw [finrank_int_fin_fun, if_pos rfl, Int.negOnePow_zero, Units.val_one, Nat.cast_one, mul_one]

/-- The declared convention: `1` at `(i, 0)` for every `i`; the coefficient at `s = 0` is the
conventional `0`. -/
theorem eulerCoeff_infinite_column :
    eulerCoeff ℤ (fun (_ : ℤ) (s : ℚ) => Fin (if s = 0 then 1 else 0) → ℤ) 0 = 0 :=
  eulerCoeff_eq_zero_of_infinite _ 0 (Set.infinite_of_injective_forall_mem (f := fun i : ℤ => i)
    (fun _ _ h => h) fun _ => by
      show Module.finrank ℤ (Fin (if (0 : ℚ) = 0 then 1 else 0) → ℤ) ≠ 0
      rw [finrank_int_fin_fun, if_pos rfl]
      exact one_ne_zero)

end MultiGraded
