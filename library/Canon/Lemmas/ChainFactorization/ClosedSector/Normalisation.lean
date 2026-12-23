/-
Units of the cyclic bar differential.
-/
import Canon.Lemmas.ChainFactorization.ClosedSector.CyclicBar
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Normalisation of the cyclic bar differential

A unit of a cyclic bar datum inserts a letter at a place of a word; it is neutral for the
operations on two letters and is killed by the higher ones.

* `ChainFactorization.CyclicBar.Units.isHomologyIso_mkQ_degenerate`: dividing by the words with
  a unit off the first place is a quasi-isomorphism.
* `ChainFactorization.CyclicBar.shorter`: the filtration by the lengths of the words, on whose
  graded pieces the differential is the internal one (`boundary_sub_d`).
-/

universe w v v'

namespace ChainFactorization

namespace CyclicBar

variable {K : Type w} [CommRing K] {M : Type v} [AddCommGroup M] [Module K M] (B : CyclicBar K M)

/-- The linear map that is `f n` on the words of length `n`. -/
noncomputable def byLength (f : ℕ → Module.End K M) : Module.End K M :=
  DirectSum.toModule K ℕ M (fun n => (f n).comp (B.V n).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap B.V) B.isInternal).symm.toLinearMap

theorem byLength_apply (f : ℕ → Module.End K M) {n : ℕ} {x : M} (hx : x ∈ B.V n) :
    B.byLength f x = f n x := by
  classical
  have h : (LinearEquiv.ofBijective (DirectSum.coeLinearMap B.V) B.isInternal).symm x =
      DirectSum.lof K ℕ (fun n => B.V n) n ⟨x, hx⟩ := by
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    erw [LinearEquiv.ofBijective_apply, DirectSum.lof_eq_of, DirectSum.coeLinearMap_of]
  rw [byLength, LinearMap.comp_apply, LinearEquiv.coe_coe, h, DirectSum.toModule_lof]
  rfl

/-- Two linear maps are equal if they agree on the words of each length. -/
theorem ext_length {N : Type v'} [AddCommGroup N] [Module K N] {f g : M →ₗ[K] N}
    (h : ∀ n, ∀ x ∈ B.V n, f x = g x) : f = g := by
  refine LinearMap.ext fun x => ?_
  have hx : x ∈ ⨆ n, B.V n := B.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top
  exact Submodule.iSup_induction B.V (motive := fun y => f y = g y) hx h (by simp)
    fun y z hy hz => by rw [map_add, map_add, hy, hz]

/-- A linear map lands in a submodule if it does on the words of each length. -/
theorem mem_of_length {N : Type v'} [AddCommGroup N] [Module K N] {f : M →ₗ[K] N}
    {S : Submodule K N} (h : ∀ n, ∀ x ∈ B.V n, f x ∈ S) (x : M) : f x ∈ S := by
  have e : S.mkQ ∘ₗ f = 0 := B.ext_length fun n y hy => by
    rw [LinearMap.comp_apply, LinearMap.zero_apply, Submodule.mkQ_apply]
    exact (Submodule.Quotient.mk_eq_zero S).2 (h n y hy)
  exact (Submodule.Quotient.mk_eq_zero S).1 (LinearMap.congr_fun e x)

/-- Units, with the signs built in: `unit p` puts the unit at place `p`. -/
structure Units where
  /-- Putting the unit at a place. -/
  unit : ℕ → Module.End K M
  unit_mem : ∀ {p n x}, p ≤ n → x ∈ B.V n → unit p x ∈ B.V (n + 1)
  d_unit : ∀ {p n x}, p ≤ n → x ∈ B.V n → B.d (unit p x) = -unit p (B.d x)
  rot_unit : ∀ {p n x}, p < n → x ∈ B.V n → B.rot (unit p x) = unit (p + 1) (B.rot x)
  rot_unit_last : ∀ {n x}, x ∈ B.V n → B.rot (unit n x) = unit 0 x
  unit_unit : ∀ {i j n x}, i ≤ j → j ≤ n → x ∈ B.V n →
    unit i (unit j x) + unit (j + 1) (unit i x) = 0
  op_unit_after : ∀ {i s p n x}, 2 ≤ s → i + s ≤ p → p ≤ n → x ∈ B.V n →
    B.op i s (unit p x) = -unit (p + 1 - s) (B.op i s x)
  op_unit_before : ∀ {i s p n x}, 2 ≤ s → p ≤ i → i + s ≤ n → x ∈ B.V n →
    B.op (i + 1) s (unit p x) = -unit p (B.op i s x)
  op_unit_higher : ∀ {i s p n x}, 3 ≤ s → i ≤ p → p < i + s → i + s ≤ n + 1 → x ∈ B.V n →
    B.op i s (unit p x) = 0
  op_unit_right : ∀ {i n x}, i + 1 ≤ n → x ∈ B.V n → B.op i 2 (unit i x) = x
  op_unit_left : ∀ {i n x}, i + 1 ≤ n → x ∈ B.V n → B.op i 2 (unit (i + 1) x) = -x

namespace Units

variable {B}
variable (U : B.Units)

/-- The unit at place `p`, on the words that reach this place. -/
noncomputable def unitFrom (p : ℕ) : Module.End K M :=
  B.byLength fun n => if p ≤ n then U.unit p else 0

theorem unitFrom_apply {p n : ℕ} {x : M} (hx : x ∈ B.V n) (h : p ≤ n) :
    U.unitFrom p x = U.unit p x := by
  rw [unitFrom, B.byLength_apply _ hx, if_pos h]

theorem unitFrom_eq_zero {p n : ℕ} {x : M} (hx : x ∈ B.V n) (h : ¬p ≤ n) :
    U.unitFrom p x = 0 := by
  rw [unitFrom, B.byLength_apply _ hx, if_neg h, LinearMap.zero_apply]

/-- The words with a unit at one of the places `1, …, p`. -/
noncomputable def filtered (p : ℕ) : Submodule K M :=
  ⨆ j ∈ Finset.Icc 1 p, LinearMap.range (U.unitFrom j)

/-- The words with a unit off the first place. -/
noncomputable def degenerate : Submodule K M :=
  ⨆ p, U.filtered p

theorem mem_filtered {j p n : ℕ} {x : M} (hj : 1 ≤ j) (hjp : j ≤ p) (hjn : j ≤ n)
    (hx : x ∈ B.V n) : U.unit j x ∈ U.filtered p := by
  rw [← U.unitFrom_apply hx hjn]
  exact Submodule.mem_iSup_of_mem j
    (Submodule.mem_iSup_of_mem (Finset.mem_Icc.2 ⟨hj, hjp⟩) (LinearMap.mem_range_self _ x))

theorem filtered_mono {p q : ℕ} (h : p ≤ q) : U.filtered p ≤ U.filtered q :=
  iSup₂_le fun j hj => le_iSup₂_of_le j
    (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hj).1, (Finset.mem_Icc.1 hj).2.trans h⟩) le_rfl

theorem filtered_zero : U.filtered 0 = ⊥ := by
  simp [filtered]

theorem filtered_succ (p : ℕ) :
    U.filtered (p + 1) ≤ U.filtered p ⊔ LinearMap.range (U.unitFrom (p + 1)) :=
  iSup₂_le fun j hj => by
    rw [Finset.mem_Icc] at hj
    by_cases h : j = p + 1
    · exact h ▸ le_sup_right
    · exact le_sup_of_le_left (le_iSup₂_of_le j (Finset.mem_Icc.2 ⟨hj.1, by omega⟩) le_rfl)

/-- A unit moves with the rotations until it comes to the front. -/
theorem rot_pow_unit {p n : ℕ} {x : M} (hx : x ∈ B.V n) :
    ∀ j : ℕ, (p + j ≤ n → (B.rot ^ j) (U.unit p x) = U.unit (p + j) ((B.rot ^ j) x)) ∧
      (p ≤ n → n < p + j → j ≤ n + 1 →
        (B.rot ^ j) (U.unit p x) = U.unit (p + j - (n + 1)) ((B.rot ^ (j - 1)) x))
  | 0 => ⟨fun _ => rfl, fun h h' _ => absurd h' (by omega)⟩
  | j + 1 => by
    obtain ⟨ih₁, ih₂⟩ := rot_pow_unit hx j
    have hy := fun j' => B.rot_pow_mem hx j'
    refine ⟨fun h => ?_, fun hp h h' => ?_⟩
    · rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih₁ (by omega),
        U.rot_unit (n := n) (by omega) (hy j)]
      rfl
    · rw [pow_succ', Module.End.mul_apply]
      by_cases e : p + j = n
      · rw [ih₁ (by omega), e, U.rot_unit_last (hy j), show p + (j + 1) - (n + 1) = 0 by omega]
        rfl
      · rw [ih₂ hp (by omega) (by omega), U.rot_unit (n := n) (by omega) (hy (j - 1)),
          show p + j - (n + 1) + 1 = p + (j + 1) - (n + 1) by omega,
          show j + 1 - 1 = j - 1 + 1 by omega, pow_succ', Module.End.mul_apply]

/-- The blocks that leave a unit at place `p` where it is. -/
def upperTerm (B : CyclicBar K M) (p n s : ℕ) : Module.End K M :=
  (if p + s ≤ n + 1 then B.op 0 s * B.rot ^ (s - 1) else 0) +
    ∑ i ∈ Finset.range (n + 1), if p ≤ i ∧ i + s ≤ n then B.op i s else 0

/-- The part of the differential that commutes with the unit at place `p`. -/
noncomputable def upper (B : CyclicBar K M) (p : ℕ) : Module.End K M :=
  B.byLength fun n => if p ≤ n then B.d + ∑ s ∈ Finset.Icc 2 n, upperTerm B p n s else 0

theorem upperTerm_apply (B : CyclicBar K M) (p n s : ℕ) (x : M) : upperTerm B p n s x =
    (if p + s ≤ n + 1 then B.op 0 s ((B.rot ^ (s - 1)) x) else 0) +
      ∑ i ∈ Finset.range (n + 1), if p ≤ i ∧ i + s ≤ n then B.op i s x else 0 := by
  simp only [upperTerm, LinearMap.add_apply, LinearMap.sum_apply]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_) <;> split_ifs <;> rfl

theorem upper_apply (B : CyclicBar K M) {p n : ℕ} {x : M} (hx : x ∈ B.V n) (h : p ≤ n) :
    upper B p x = B.d x + ∑ s ∈ Finset.Icc 2 n, upperTerm B p n s x := by
  rw [upper, B.byLength_apply _ hx, if_pos h, LinearMap.add_apply, LinearMap.sum_apply]

/-- The blocks that carry the first letter, or avoid it. -/
theorem slotSum_zero_eq (B : CyclicBar K M) {n s : ℕ} (hs : s ≤ n) (x : M) :
    B.slotSum n s 0 x = (∑ j ∈ Finset.range s, B.op 0 s ((B.rot ^ j) x)) +
      ∑ i ∈ Finset.range (n + 1), if 1 ≤ i ∧ i + s ≤ n then B.op i s x else 0 := by
  rw [slotSum_apply, ← Finset.sum_filter_add_sum_filter_not _ fun q => q.1 = 0,
    ← Finset.sum_filter (s := Finset.range (n + 1))]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_nbij' (fun q => q.2) (fun j => (0, j)) ?_ ?_ ?_ ?_ ?_
    all_goals intro q hq
    all_goals simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
    · obtain ⟨⟨-, -, hc⟩, hq₀⟩ := hq
      simp only [collapse, hq₀] at hc
      split_ifs at hc <;> omega
    · refine ⟨⟨⟨by omega, by omega⟩, by omega, ?_⟩, trivial⟩
      simp [collapse, hq]
    · obtain ⟨q₁, q₂⟩ := q
      simp only at hq ⊢
      rw [hq.2]
    · rw [hq.2]
  · refine Finset.sum_nbij' (fun q => q.1) (fun i => (i, 0)) ?_ ?_ ?_ ?_ ?_
    all_goals intro q hq
    all_goals simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
    · omega
    · refine ⟨⟨⟨hq.1, by omega⟩, hq.2.2, ?_⟩, by omega⟩
      simp [collapse, show 0 < q by omega]
    · obtain ⟨q₁, q₂⟩ := q
      obtain ⟨⟨-, -, hc⟩, hq₀⟩ := hq
      simp only [collapse] at hc
      simp only [Prod.mk.injEq, true_and]
      split_ifs at hc <;> omega
    · obtain ⟨q₁, q₂⟩ := q
      obtain ⟨⟨-, -, hc⟩, hq₀⟩ := hq
      simp only [collapse] at hc
      have : q₂ = 0 := by split_ifs at hc <;> omega
      subst this
      rfl

/-- Blocks of more than two letters: those away from the unit at place `p` commute with it, up to
words with a unit further left. -/
theorem slotSum_unit {p n s : ℕ} {x : M} (hp : 1 ≤ p) (hpn : p ≤ n) (hs : 3 ≤ s)
    (hsn : s ≤ n + 1) (hx : x ∈ B.V n) :
    B.slotSum (n + 1) s 0 (U.unit p x) + U.unit p (upperTerm B p n s x) ∈ U.filtered (p - 1) := by
  rw [slotSum_zero_eq B hsn, upperTerm_apply, map_add, add_add_add_comm, map_sum]
  have hr := U.rot_pow_unit (p := p) hx
  refine add_mem ?_ ?_
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_range.2 (show s - 1 < s by omega)), add_assoc]
    refine add_mem (sum_mem fun j hj => ?_) ?_
    · simp only [Finset.mem_erase, Finset.mem_range] at hj
      by_cases h : p + j ≤ n
      · rw [(hr j).1 h]
        by_cases h' : s ≤ p + j
        · rw [U.op_unit_after (by omega) (by omega) h (B.rot_pow_mem hx j)]
          exact neg_mem (U.mem_filtered (by omega) (by omega) (by omega)
            (B.op_mem (by omega) (by omega) (B.rot_pow_mem hx j)))
        · rw [U.op_unit_higher hs (Nat.zero_le _) (by omega) (by omega) (B.rot_pow_mem hx j)]
          exact zero_mem _
      · rw [(hr j).2 hpn (by omega) (by omega),
          U.op_unit_higher hs (Nat.zero_le _) (by omega) (by omega) (B.rot_pow_mem hx _)]
        exact zero_mem _
    · by_cases h : p + (s - 1) ≤ n
      · rw [(hr (s - 1)).1 h, if_pos (by omega),
          U.op_unit_after (by omega) (by omega) h (B.rot_pow_mem hx _),
          show p + (s - 1) + 1 - s = p by omega, neg_add_cancel]
        exact zero_mem _
      · rw [(hr (s - 1)).2 hpn (by omega) (by omega), if_neg (by omega), map_zero, add_zero,
          U.op_unit_higher hs (Nat.zero_le _) (by omega) (by omega) (B.rot_pow_mem hx _)]
        exact zero_mem _
  · rw [Finset.sum_range_succ' _ (n + 1), if_neg (by omega), add_zero, ← Finset.sum_add_distrib]
    refine sum_mem fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_cases h : i + 1 + s ≤ n + 1
    · rw [if_pos ⟨by omega, h⟩]
      by_cases h' : p ≤ i
      · rw [if_pos ⟨h', by omega⟩, U.op_unit_before (by omega) h' (by omega) hx, neg_add_cancel]
        exact zero_mem _
      · rw [if_neg (by omega), map_zero, add_zero]
        by_cases h'' : i + 1 + s ≤ p
        · rw [U.op_unit_after (by omega) h'' hpn hx]
          exact neg_mem (U.mem_filtered (by omega) (by omega) (by omega)
            (B.op_mem (by omega) (by omega) hx))
        · rw [U.op_unit_higher hs (by omega) (by omega) h hx]
          exact zero_mem _
    · rw [if_neg (by omega), if_neg (by omega), map_zero, add_zero]
      exact zero_mem _

/-- Blocks of two letters: the two that contain the unit cancel. -/
theorem slotSum_two_unit {p n : ℕ} {x : M} (hp : 1 ≤ p) (hpn : p ≤ n) (hx : x ∈ B.V n) :
    B.slotSum (n + 1) 2 0 (U.unit p x) + U.unit p (upperTerm B p n 2 x) ∈
      U.filtered (p - 1) := by
  have hr := (U.rot_pow_unit (p := p) hx 1)
  have key : ∀ i ∈ Finset.range (n + 1),
      (if 1 ≤ i + 1 ∧ i + 1 + 2 ≤ n + 1 then B.op (i + 1) 2 (U.unit p x) else 0) +
        U.unit p (if p ≤ i ∧ i + 2 ≤ n then B.op i 2 x else 0) -
        ((if i + 1 = p ∧ p < n then x else 0) - (if i + 2 = p then x else 0)) ∈
          U.filtered (p - 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    by_cases h₁ : i + 2 ≤ n
    · rw [if_pos ⟨by omega, by omega⟩]
      by_cases h₂ : p ≤ i
      · rw [if_pos ⟨h₂, h₁⟩, U.op_unit_before le_rfl h₂ h₁ hx, if_neg (by omega),
          if_neg (by omega)]
        simp
      · rw [if_neg (c := p ≤ i ∧ i + 2 ≤ n) (by omega), map_zero, add_zero]
        by_cases h₃ : i + 3 ≤ p
        · rw [U.op_unit_after le_rfl (by omega) hpn hx, if_neg (by omega), if_neg (by omega)]
          simpa using U.mem_filtered (j := p + 1 - 2) (p := p - 1) (by omega) (by omega)
            (by omega) (B.op_mem le_rfl (by omega) hx)
        · by_cases h₄ : i + 1 = p
          · rw [← h₄, U.op_unit_right (by omega) hx, if_pos ⟨rfl, by omega⟩, if_neg (by omega)]
            simp
          · have h₅ : i + 2 = p := by omega
            rw [← h₅, show i + 2 = i + 1 + 1 from rfl, U.op_unit_left (by omega) hx,
              if_neg (by omega), if_pos rfl]
            simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
  have hsum : (∑ i ∈ Finset.range (n + 1),
      ((if i + 1 = p ∧ p < n then x else 0) - (if i + 2 = p then x else 0))) =
      (if p < n then x else 0) - (if 2 ≤ p then x else 0) := by
    rw [Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single (p - 1) (fun b _ hb => if_neg (by omega))
        (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
      by_cases h : p < n
      · rw [if_pos ⟨by omega, h⟩, if_pos h]
      · rw [if_neg (by omega), if_neg h]
    · rw [Finset.sum_eq_single (p - 2) (fun b _ hb => if_neg (by omega))
        (fun h => absurd (Finset.mem_range.2 (by omega)) h)]
      by_cases h : 2 ≤ p
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h]
  have h0 : B.op 0 2 (U.unit p x) + (if 2 ≤ p then 0 else x) ∈ U.filtered (p - 1) := by
    by_cases h : 2 ≤ p
    · rw [if_pos h, add_zero, U.op_unit_after le_rfl (by omega) hpn hx]
      exact neg_mem (U.mem_filtered (by omega) (by omega) (by omega)
        (B.op_mem le_rfl (by omega) hx))
    · obtain rfl : p = 0 + 1 := by omega
      rw [if_neg h, U.op_unit_left (by omega) hx, neg_add_cancel]
      exact zero_mem _
  have h1 : B.op 0 2 ((B.rot ^ 1) (U.unit p x)) +
      U.unit p (if p + 2 ≤ n + 1 then B.op 0 2 ((B.rot ^ (2 - 1)) x) else 0) =
        if p < n then 0 else x := by
    by_cases h : p < n
    · rw [if_pos h, if_pos (by omega), hr.1 (by omega),
        U.op_unit_after le_rfl (by omega) (by omega) (B.rot_pow_mem hx 1),
        show p + 1 + 1 - 2 = p by omega]
      exact neg_add_cancel _
    · rw [if_neg h, if_neg (by omega), map_zero, add_zero, hr.2 hpn (by omega) (by omega),
        show p + 1 - (n + 1) = 0 by omega, show (B.rot ^ (1 - 1)) x = x from rfl]
      exact U.op_unit_right (by omega) hx
  have e := Submodule.sum_mem _ key
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_add_distrib] at e
  have e' := add_mem h0 e
  rw [slotSum_zero_eq B (by omega), upperTerm_apply, map_add, Finset.sum_range_succ _ 1,
    Finset.sum_range_one, pow_zero, Module.End.one_apply, Finset.sum_range_succ' _ (n + 1),
    if_neg (c := 1 ≤ 0 ∧ 0 + 2 ≤ n + 1) (by omega), add_zero, map_sum]
  convert e' using 1
  have h₂ : (if p < n then 0 else x) = x - if p < n then x else 0 := by split_ifs <;> simp
  have h₃ : (if 2 ≤ p then 0 else x) = x - if 2 ≤ p then x else 0 := by split_ifs <;> simp
  rw [eq_sub_of_add_eq h1, h₂, h₃]
  abel

/-- Up to words with a unit further left, the differential commutes with the unit at place `p`. -/
theorem boundary_unit {p : ℕ} (hp : 1 ≤ p) (x : M) :
    B.boundary (U.unitFrom p x) + U.unitFrom p (upper B p x) ∈ U.filtered (p - 1) := by
  refine B.mem_of_length
    (f := B.boundary ∘ₗ U.unitFrom p + U.unitFrom p ∘ₗ upper B p) (fun n y hy => ?_) x
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  by_cases h : p ≤ n
  · rw [upper_apply B hy h, map_add, map_sum, U.unitFrom_apply hy h,
      U.unitFrom_apply (B.d_mem hy) h, B.boundary_apply (U.unit_mem h hy), boundaryTerm,
      LinearMap.add_apply, LinearMap.sum_apply, U.d_unit h hy, add_add_add_comm, neg_add_cancel,
      zero_add]
    have hu : ∀ s ∈ Finset.Icc 2 n, U.unitFrom p (upperTerm B p n s y) =
        U.unit p (upperTerm B p n s y) := by
      intro s hs
      rw [Finset.mem_Icc] at hs
      rw [upperTerm_apply, map_add, map_add, map_sum, map_sum]
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
      · split_ifs with h'
        · exact U.unitFrom_apply (B.op_mem hs.1 (by omega) (B.rot_pow_mem hy _)) (by omega)
        · simp
      · split_ifs with h'
        · exact U.unitFrom_apply (B.op_mem hs.1 h'.2 hy) (by omega)
        · simp
    rw [Finset.sum_congr rfl hu, Finset.sum_Icc_succ_top (show 2 ≤ n + 1 by omega), add_right_comm,
      ← Finset.sum_add_distrib]
    refine add_mem (sum_mem fun s hs => ?_) ?_
    · rw [Finset.mem_Icc] at hs
      rcases hs.1.eq_or_lt with rfl | hs'
      · exact U.slotSum_two_unit hp h hy
      · exact U.slotSum_unit hp h hs' (by omega) hy
    · have e : upperTerm B p n (n + 1) y = 0 := by
        rw [upperTerm_apply, if_neg (by omega), zero_add]
        exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
      rcases (show 2 ≤ n + 1 by omega).eq_or_lt with h' | h'
      · have := U.slotSum_two_unit hp h hy
        rw [show upperTerm B p n 2 y = 0 by rw [h']; exact e, map_zero, add_zero] at this
        obtain rfl : n = 1 := by omega
        exact this
      · have := U.slotSum_unit hp h h' le_rfl hy
        rwa [e, map_zero, add_zero] at this
  · rw [U.unitFrom_eq_zero hy h, upper, B.byLength_apply _ hy, if_neg h, LinearMap.zero_apply,
      map_zero, map_zero, add_zero]
    exact zero_mem _

/-- On a word with a unit at place `p` the commuting part gives the word back. -/
theorem upper_unit {p : ℕ} (hp : 1 ≤ p) (x : M) :
    U.unitFrom p (upper B p (U.unitFrom p x)) +
      U.unitFrom p (U.unitFrom p (upper B p x)) = U.unitFrom p x := by
  suffices h : U.unitFrom p ∘ₗ upper B p ∘ₗ U.unitFrom p +
      U.unitFrom p ∘ₗ U.unitFrom p ∘ₗ upper B p = U.unitFrom p from LinearMap.congr_fun h x
  refine B.ext_length fun n y hy => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply]
  by_cases h : p ≤ n
  · rw [← map_add, U.unitFrom_apply hy h]
    refine (congrArg (U.unitFrom p) ?_).trans (U.unitFrom_apply hy h)
    rw [upper_apply B (U.unit_mem h hy) (by omega), U.d_unit h hy, upper_apply B hy h, map_add,
      U.unitFrom_apply (B.d_mem hy) h, map_sum,
      Finset.sum_Icc_succ_top (show 2 ≤ n + 1 by omega), add_add_add_comm, neg_add_cancel,
      zero_add, add_right_comm, ← Finset.sum_add_distrib]
    have hterm : ∀ s, 2 ≤ s → s ≤ n + 1 → upperTerm B p (n + 1) s (U.unit p y) +
        U.unitFrom p (upperTerm B p n s y) = if s = 2 then y else 0 := by
      intro s hs hsn
      have hr := U.rot_pow_unit (p := p) hy (s - 1)
      rw [upperTerm_apply, upperTerm_apply, map_add, map_sum, add_add_add_comm,
        Finset.sum_range_succ' _ (n + 1),
        if_neg (c := p ≤ 0 ∧ 0 + s ≤ n + 1) (by omega), add_zero, ← Finset.sum_add_distrib,
        Finset.sum_congr rfl (g := fun i => if i + 1 = p ∧ s = 2 ∧ p < n then y else 0)
          fun i hi => ?_, Finset.sum_eq_single (p - 1) (fun b _ hb => if_neg (by omega))
            (fun h' => absurd (Finset.mem_range.2 (by omega)) h')]
      · by_cases h₁ : p + (s - 1) ≤ n
        · rw [if_pos (by omega), if_pos (by omega), hr.1 h₁,
            U.op_unit_after hs (by omega) h₁ (B.rot_pow_mem hy _),
            show p + (s - 1) + 1 - s = p by omega,
            U.unitFrom_apply (B.op_mem hs (by omega) (B.rot_pow_mem hy _)) (by omega),
            neg_add_cancel, zero_add]
          by_cases h₂ : s = 2
          · rw [if_pos ⟨by omega, h₂, by omega⟩, if_pos h₂]
          · rw [if_neg (by omega), if_neg h₂]
        · rw [if_neg (c := p + s ≤ n + 1) (by omega), map_zero, add_zero,
            if_neg (c := p - 1 + 1 = p ∧ s = 2 ∧ p < n) (by omega), add_zero]
          by_cases h₂ : p + s ≤ n + 2
          · rw [if_pos (by omega), hr.2 h (by omega) (by omega),
              show p + (s - 1) - (n + 1) = 0 by omega]
            by_cases h₃ : s = 2
            · subst h₃
              rw [if_pos rfl]
              exact U.op_unit_right (by omega) hy
            · rw [if_neg h₃]
              exact U.op_unit_higher (by omega) le_rfl (by omega) (by omega)
                (B.rot_pow_mem hy _)
          · rw [if_neg (by omega), if_neg (by omega)]
      · rw [Finset.mem_range] at hi
        by_cases h₁ : p ≤ i + 1 ∧ i + 1 + s ≤ n + 1
        · rw [if_pos h₁]
          by_cases h₂ : p ≤ i
          · rw [if_pos ⟨h₂, by omega⟩, U.op_unit_before hs h₂ (by omega) hy,
              U.unitFrom_apply (B.op_mem hs (by omega) hy) (by omega), neg_add_cancel,
              if_neg (by omega)]
          · rw [if_neg (c := p ≤ i ∧ i + s ≤ n) (by omega), map_zero, add_zero,
              show i + 1 = p by omega]
            by_cases h₃ : s = 2
            · subst h₃
              rw [if_pos ⟨rfl, rfl, by omega⟩, U.op_unit_right (by omega) hy]
            · rw [if_neg (by omega)]
              exact U.op_unit_higher (by omega) le_rfl (by omega) (by omega) hy
        · rw [if_neg h₁, if_neg (by omega), if_neg (by omega), map_zero, add_zero]
    have e : upperTerm B p n (n + 1) y = 0 := by
      rw [upperTerm_apply, if_neg (by omega), zero_add]
      exact Finset.sum_eq_zero fun i _ => if_neg (by omega)
    have htop := hterm (n + 1) (by omega) le_rfl
    rw [e, map_zero, add_zero] at htop
    rw [htop, Finset.sum_congr rfl fun s hs =>
      hterm s (Finset.mem_Icc.1 hs).1 (by have := (Finset.mem_Icc.1 hs).2; omega),
      Finset.sum_ite_eq']
    by_cases hn : n = 1
    · subst hn; simp
    · rw [if_pos (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩), if_neg (by omega), add_zero]
  · rw [U.unitFrom_eq_zero hy h, upper, B.byLength_apply _ hy, if_neg h, LinearMap.zero_apply]
    simp

theorem unitFrom_filtered {p : ℕ} (hp : 1 ≤ p) {x : M} (hx : x ∈ U.filtered (p - 1)) :
    U.unitFrom p x ∈ U.filtered (p - 1) := by
  refine (iSup₂_le fun j hj => ?_ : U.filtered (p - 1) ≤
    (U.filtered (p - 1)).comap (U.unitFrom p)) hx
  rintro _ ⟨y, rfl⟩
  rw [Submodule.mem_comap]
  refine B.mem_of_length (f := U.unitFrom p ∘ₗ U.unitFrom j) (fun n z hz => ?_) y
  rw [Finset.mem_Icc] at hj
  rw [LinearMap.comp_apply]
  by_cases h : j ≤ n
  · rw [U.unitFrom_apply hz h]
    by_cases h' : p ≤ n + 1
    · rw [U.unitFrom_apply (U.unit_mem h hz) h']
      have e := U.unit_unit (i := j) (j := p - 1) (by omega) (by omega) hz
      rw [show p - 1 + 1 = p by omega] at e
      rw [eq_neg_of_add_eq_zero_right e]
      exact neg_mem (U.mem_filtered hj.1 hj.2 (by omega) (U.unit_mem (by omega) hz))
    · rw [U.unitFrom_eq_zero (U.unit_mem h hz) h']
      exact zero_mem _
  · rw [U.unitFrom_eq_zero hz h, map_zero]
    exact zero_mem _

theorem unitFrom_mem_filtered {p : ℕ} (hp : 1 ≤ p) (x : M) :
    U.unitFrom p x ∈ U.filtered p :=
  Submodule.mem_iSup_of_mem p
    (Submodule.mem_iSup_of_mem (Finset.mem_Icc.2 ⟨hp, le_rfl⟩) (LinearMap.mem_range_self _ x))

/-- The differential keeps each filtered piece. -/
theorem boundary_filtered : ∀ p, ∀ z ∈ U.filtered p, B.boundary z ∈ U.filtered p
  | 0, z, hz => by
    rw [U.filtered_zero, Submodule.mem_bot] at hz ⊢
    rw [hz, map_zero]
  | p + 1, z, hz => by
    obtain ⟨a, ha, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (U.filtered_succ p hz)
    have e := U.boundary_unit (p := p + 1) (by omega) x
    rw [map_add]
    refine add_mem (U.filtered_mono p.le_succ (boundary_filtered p a ha)) ?_
    have h := sub_mem (U.filtered_mono p.le_succ e)
      (U.unitFrom_mem_filtered (p := p + 1) (by omega) (upper B (p + 1) x))
    rwa [add_sub_cancel_right] at h

/-- Words with a unit off the first place carry no homology. -/
theorem exists_boundary_eq : ∀ p, ∀ z ∈ U.filtered p, B.boundary z = 0 →
    ∃ a ∈ U.filtered p, B.boundary a = z
  | 0, z, hz, _ => ⟨0, zero_mem _, by
      rw [U.filtered_zero, Submodule.mem_bot] at hz
      rw [hz, map_zero]⟩
  | p + 1, z, hz, hbz => by
    obtain ⟨a, ha, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (U.filtered_succ p hz)
    have hp : 1 ≤ p + 1 := by omega
    have e := U.boundary_unit hp x
    simp only [Nat.add_sub_cancel] at e
    have h₁ : U.unitFrom (p + 1) (upper B (p + 1) x) ∈ U.filtered p := by
      rw [map_add, add_eq_zero_iff_eq_neg'] at hbz
      rw [hbz] at e
      simpa using add_mem e (boundary_filtered U p a ha)
    have h₂ : U.unitFrom (p + 1) (U.unitFrom (p + 1) (upper B (p + 1) x)) ∈ U.filtered p :=
      U.unitFrom_filtered hp h₁
    have h₃ := U.boundary_unit hp (U.unitFrom (p + 1) x)
    rw [Nat.add_sub_cancel, show U.unitFrom (p + 1) (upper B (p + 1) (U.unitFrom (p + 1) x)) =
      U.unitFrom (p + 1) x - U.unitFrom (p + 1) (U.unitFrom (p + 1) (upper B (p + 1) x)) from
        eq_sub_of_add_eq (U.upper_unit hp x)] at h₃
    let c := U.unitFrom (p + 1) (U.unitFrom (p + 1) x)
    have hb : B.boundary c + U.unitFrom (p + 1) x ∈ U.filtered p := by
      have h := add_mem h₃ h₂
      convert h using 1
      abel
    obtain ⟨b, hb', hbb⟩ := exists_boundary_eq p (a + U.unitFrom (p + 1) x + B.boundary c)
      (by rw [add_assoc, add_comm (U.unitFrom (p + 1) x)]; exact add_mem ha hb)
      (by rw [map_add, hbz, ← LinearMap.comp_apply, B.boundary_boundary, LinearMap.zero_apply,
            add_zero])
    refine ⟨b - c, sub_mem (U.filtered_mono p.le_succ hb') (U.unitFrom_mem_filtered hp _), ?_⟩
    rw [map_sub, hbb, add_sub_cancel_right]

theorem mem_degenerate {z : M} : z ∈ U.degenerate ↔ ∃ p, z ∈ U.filtered p :=
  Submodule.mem_iSup_of_directed _ (Monotone.directed_le fun _ _ h => U.filtered_mono h)

theorem degenerate_le_comap : U.degenerate ≤ U.degenerate.comap B.boundary := fun z hz => by
  obtain ⟨p, hp⟩ := U.mem_degenerate.1 hz
  exact U.mem_degenerate.2 ⟨p, U.boundary_filtered p z hp⟩

/-- **Normalisation.** Dividing by the words with a unit off the first place is a
quasi-isomorphism. -/
theorem isHomologyIso_mkQ_degenerate :
    IsHomologyIso B.boundary
      (U.degenerate.mapQ U.degenerate B.boundary U.degenerate_le_comap) U.degenerate.mkQ :=
  isHomologyIso_mkQ B.boundary_boundary U.degenerate_le_comap fun z hz hbz => by
    obtain ⟨p, hp⟩ := U.mem_degenerate.1 hz
    obtain ⟨a, ha, e⟩ := U.exists_boundary_eq p z hp hbz
    exact ⟨a, U.mem_degenerate.2 ⟨p, ha⟩, e⟩

end Units

section Shorter

variable {B}

/-- The words of length less than `n`. -/
def shorter (B : CyclicBar K M) (n : ℕ) : Submodule K M := ⨆ m ∈ Finset.range n, B.V m

theorem le_shorter {m n : ℕ} (h : m < n) : B.V m ≤ shorter B n :=
  le_iSup₂_of_le m (Finset.mem_range.2 h) le_rfl

theorem shorter_mono {m n : ℕ} (h : m ≤ n) : shorter B m ≤ shorter B n :=
  iSup₂_le fun _ hk => le_shorter (lt_of_lt_of_le (Finset.mem_range.1 hk) h)

theorem shorter_succ (n : ℕ) : shorter B (n + 1) ≤ B.V n ⊔ shorter B n :=
  iSup₂_le fun k hk => by
    by_cases h : k = n
    · exact h ▸ le_sup_left
    · exact le_sup_of_le_right (le_shorter (by have := Finset.mem_range.1 hk; omega))

theorem eq_zero_of_mem_shorter {n : ℕ} {x : M} (hx : x ∈ B.V n) (hx' : x ∈ shorter B n) :
    x = 0 :=
  Submodule.disjoint_def.1 (B.isInternal.submodule_iSupIndep n) x hx
    ((iSup₂_le fun k hk => le_iSup₂_of_le k (Nat.ne_of_lt (Finset.mem_range.1 hk)) le_rfl :
      shorter B n ≤ ⨆ (k) (_ : k ≠ n), B.V k) hx')

/-- The cyclic bar differential is the internal one up to shorter words. -/
theorem boundary_sub_d {n : ℕ} {x : M} (hx : x ∈ B.V n) :
    B.boundary x - B.d x ∈ shorter B n := by
  rw [B.boundary_apply hx, boundaryTerm, LinearMap.add_apply, LinearMap.sum_apply,
    add_sub_cancel_left]
  refine sum_mem fun s hs => le_shorter (m := n + 1 - s) ?_ (B.slotSum_mem ?_ hx) <;>
    · rw [Finset.mem_Icc] at hs
      omega

theorem boundary_mem_shorter {n : ℕ} {x : M} (hx : x ∈ shorter B n) :
    B.boundary x ∈ shorter B n := by
  refine (iSup₂_le fun m hm y hy => ?_ : shorter B n ≤ (shorter B n).comap B.boundary) hx
  have hmn := Finset.mem_range.1 hm
  have h := add_mem (shorter_mono (Nat.le_of_lt hmn) (boundary_sub_d hy))
    (le_shorter hmn (B.d_mem hy))
  rwa [sub_add_cancel] at h

theorem exists_mem_shorter (x : M) : ∃ n, x ∈ shorter B n := by
  refine (Submodule.mem_iSup_of_directed _
    (Monotone.directed_le fun _ _ h => shorter_mono h)).1 ?_
  refine (?_ : (⊤ : Submodule K M) ≤ ⨆ n, shorter B n) Submodule.mem_top
  rw [← B.isInternal.submodule_iSup_eq_top]
  exact iSup_le fun n => le_iSup_of_le (n + 1) (le_shorter n.lt_succ_self)

end Shorter

end CyclicBar

end ChainFactorization
