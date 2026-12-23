/-
The exact triangles of the flavours of a complex with levels.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour
import Canon.Lemmas.FloerAnalysis.Flavours.HomologyExact
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# The homology of the flavours: exact triangles and the reduced group

For counts `c x y n` of finitely many generators that vanish for negative `n`, the sets of levels
of the flavours give complexes related by two short exact sequences, and so by exact triangles.
When the ring is Noetherian, the maps to and from the flavour `∞` are detected by a uniform power
of the variable, and the kernel of this power on `-` is the cokernel of it on `+`.

## Main results

* `FloerAnalysis.FlavourLevels.exists_exact_hat_plus`: the triangle of hat, `+` and `U`.
* `FloerAnalysis.FlavourLevels.exists_exact_infinity`: the triangle of `-`, `∞` and `+`.
* `FloerAnalysis.FlavourLevels.exists_reduced`: the kernel and image of a large power of `U`.
* `FloerAnalysis.FlavourLevels.finite_of_pow_smul_eq_zero`: such a kernel is finite.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {G : Type*} {L L' : Set ℤ} {c : G → G → ℤ → R}

variable (R G) in
open Classical in
/-- The shift of the levels by `e`, from the levels in `L` to those in `L'`: the basis element
`[x, i]` goes to `[x, i + e]` when `i + e` is in `L'`, and to zero otherwise. -/
private noncomputable def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- The coordinates of the shift of a chain. -/
private theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hL : (if h : (k : ℤ) - e ∈ L then Finsupp.single (u, i) r (x, ⟨(k : ℤ) - e, h⟩)
          else 0) = 0 := by
        split_ifs with h
        · refine Finsupp.single_eq_of_ne fun h' => he ?_
          have : (k : ℤ) - e = i := congrArg (fun p : G × L => (p.2 : ℤ)) h'
          omega
        · rfl
      rw [hL]
      split_ifs with h
      · rw [Finsupp.smul_single, Finsupp.single_eq_of_ne]
        exact fun h' => he (congrArg (fun p : G × L' => (p.2 : ℤ)) h').symm
      · simp

/-- Multiplication by `U` is the shift of the levels by `-1`. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- The coefficients of the differential of a basis element, when the sum that defines it is
finite. -/
private theorem levelDifferential_single_apply [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

/-- Counts with finite support meet every level in finitely many levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- Counts that vanish in negative degrees meet every level in finitely many levels of a set that
is bounded below. -/
private theorem finite_of_bddBelow (hneg : ∀ x y n, n < 0 → c x y n = 0) (hL : BddBelow L)
    (x y : G) (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite := by
  obtain ⟨m, hm⟩ := hL
  refine (Set.finite_Icc m i).subset fun k hk => ⟨hm hk.1, ?_⟩
  by_contra h
  exact hk.2 (hneg x y _ (by omega))

/-- A shift of the levels commutes with the differentials, when the terms that one of the two sides
drops have negative degree. -/
private theorem levelShift_levelDifferential [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite)
    (hfin' : ∀ x y, ∀ i ∈ L', {k | k ∈ L' ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (e : ℤ)
    (hL : ∀ i ∈ L, ∀ k ∈ L', (k - e ∈ L ↔ i + e ∈ L') ∨ i + e < k) (v : G × L →₀ R) :
    levelShift R G e L L' (levelDifferential c L v) =
      levelDifferential c L' (levelShift R G e L L' v) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    have hR : levelDifferential c L' (levelShift R G e L L' (Finsupp.single (x, i) r)) (y, k) =
        if (i : ℤ) + e ∈ L' then r * c x y ((i : ℤ) + e - k) else 0 := by
      simp only [levelShift, Finsupp.linearCombination_single]
      split_ifs with h
      · rw [Finsupp.smul_single, smul_eq_mul, mul_one, levelDifferential_single_apply hfin']
      · simp
    rw [hR, levelShift_apply]
    by_cases hk : (k : ℤ) - e ∈ L
    · rw [dif_pos hk, levelDifferential_single_apply hfin]
      simp only [show (i : ℤ) - ((k : ℤ) - e) = i + e - k by ring]
      split_ifs with h
      · rfl
      · rcases hL i i.2 k k.2 with h' | h'
        · exact absurd (h'.1 hk) h
        · rw [hneg _ _ _ (by omega), mul_zero]
    · rw [dif_neg hk]
      split_ifs with h
      · rcases hL i i.2 k k.2 with h' | h'
        · exact absurd (h'.2 h) hk
        · rw [hneg _ _ _ (by omega), mul_zero]
      · rfl

/-- Multiplication by `U` commutes with the differential of every flavour. -/
private theorem commute_lowerLevel [Finite G] (f : Flavour)
    (hfin : ∀ x y, ∀ i ∈ f.levels, {k | k ∈ f.levels ∧ c x y (i - k) ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G f.levels) (levelDifferential c f.levels) := by
  refine LinearMap.ext fun v => ?_
  simp only [Module.End.mul_apply, lowerLevel_eq]
  refine levelShift_levelDifferential hfin hfin hneg (-1) (fun i hi k hk => ?_) v
  rcases f.levels_eq with h | h | h | h <;> rw [h] at hi hk ⊢ <;>
    simp only [Set.mem_singleton_iff, Set.mem_Ici, Set.mem_Iio, Set.mem_univ] at hi hk ⊢ <;>
    first
      | exact Or.inl trivial
      | omega

/-- The levels of the hat flavour and of the flavour `+` are bounded below. -/
private theorem bddBelow_levels :
    BddBelow Flavour.hat.levels ∧ BddBelow Flavour.plus.levels :=
  ⟨bddBelow_singleton, bddBelow_Ici⟩

/-- Multiplication by `U` commutes with the differentials of the hat flavour and of the flavour
`+`, for counts that vanish in negative degrees. -/
private theorem commute_hat_plus [Finite G] (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels) ∧
      Commute (lowerLevel R G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels) :=
  ⟨commute_lowerLevel _ (fun x y i _ => finite_of_bddBelow hneg bddBelow_levels.1 x y i) hneg,
    commute_lowerLevel _ (fun x y i _ => finite_of_bddBelow hneg bddBelow_levels.2 x y i) hneg⟩

open Classical in
/-- The composite of two shifts, read on a coordinate. -/
theorem levelShift_levelShift_apply {L'' : Set ℤ} (e e' : ℤ) (v : G × L →₀ R) (x : G)
    (k : L'') :
    levelShift R G e' L' L'' (levelShift R G e L L' v) (x, k) =
      if (k : ℤ) - e' ∈ L' then
        if h : (k : ℤ) - e' - e ∈ L then v (x, ⟨(k : ℤ) - e' - e, h⟩) else 0
      else 0 := by
  rw [levelShift_apply]
  split_ifs with h h' <;> first | rfl | (rw [levelShift_apply]; simp_all)

/-- **The triangle `ĤF → HF⁺ → HF⁺ → ĤF`**: when the differential of `+` squares to zero, the
inclusion of the level zero and the variable are the first two maps of an exact triangle. -/
theorem exists_exact_hat_plus [Finite G] (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0) :
    ∃ (i : levelHomology c Flavour.hat.levels →ₗ[R[X]] levelHomology c Flavour.plus.levels)
      (k : levelHomology c Flavour.plus.levels →ₗ[R[X]] levelHomology c Flavour.hat.levels),
      Function.Exact i (fun v => (X : R[X]) • v) ∧ Function.Exact (fun v => (X : R[X]) • v) k ∧
        Function.Exact k i := by
  obtain ⟨hH, hP⟩ := commute_hat_plus (c := c) hneg
  have hfH := fun x y i (_ : i ∈ Flavour.hat.levels) =>
    finite_of_bddBelow (c := c) hneg bddBelow_levels.1 x y i
  have hfP := fun x y i (_ : i ∈ Flavour.plus.levels) =>
    finite_of_bddBelow (c := c) hneg bddBelow_levels.2 x y i
  have mH : ∀ i : ℤ, i ∈ Flavour.hat.levels ↔ i = 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  refine Exists.elim (PolynomialHomology.exists_exact hH hP hP
    (levelShift R G 0 Flavour.hat.levels Flavour.plus.levels)
    (lowerLevel R G Flavour.plus.levels)
    (levelShift R G 1 Flavour.plus.levels Flavour.plus.levels)
    (levelShift R G 0 Flavour.plus.levels Flavour.hat.levels)
    (fun v => LinearMap.congr_fun hsq v)
    (fun v => levelShift_levelDifferential hfH hfP hneg 0
      (fun i hi k hk => by simp only [mH, mP] at hi hk ⊢; omega) v)
    (fun v => by rw [← Module.End.mul_apply, hP.eq, Module.End.mul_apply])
    ?_ (fun v => rfl) ?_ ?_ ?_ ?_) fun i ⟨p, k, h₁, h₂, h₃, _, hp⟩ => ?main
  case main =>
    refine ⟨i, k, ?_, ?_, h₃⟩ <;>
    · have hX : ⇑p = fun v => (X : R[X]) • v := funext fun v => by
        obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq hP v
        rw [hp, PolynomialHomology.X_smul_cycleClass]
      rw [hX] at h₁ h₂
      first | exact h₁ | exact h₂
  all_goals
    intro v
    refine Finsupp.ext fun ⟨x, j⟩ => ?_
    have hj := j.2
    simp only [mH, mP] at hj
    simp only [lowerLevel_eq, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply,
      levelShift_levelShift_apply, mH, mP]
    split_ifs
    all_goals first | (exfalso; omega) | skip
    all_goals first | simp only [add_zero, zero_add] | skip
    all_goals first | rfl | (congr; omega)

/-- The variable acts bijectively on the homology of `∞`. -/
theorem X_smul_bijective_infinity [Finite G] (hf : ∀ x y, {n | c x y n ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Function.Bijective fun v : levelHomology c Flavour.infinity.levels => (X : R[X]) • v := by
  have hfI := fun x y i (_ : i ∈ Flavour.infinity.levels) =>
    finite_of_finite (c := c) hf Flavour.infinity.levels x y i
  have h := commute_lowerLevel (R := R) Flavour.infinity hfI hneg
  let T := levelShift R G 1 Flavour.infinity.levels Flavour.infinity.levels
  have hUT : ∀ v, lowerLevel R G Flavour.infinity.levels (T v) = v ∧
      T (lowerLevel R G Flavour.infinity.levels v) = v := fun v => by
    constructor <;>
    · refine Finsupp.ext fun ⟨x, j⟩ => ?_
      simp only [T, lowerLevel_eq, levelShift_levelShift_apply]
      rw [if_pos (show _ ∈ Flavour.infinity.levels from trivial),
        dif_pos (show _ ∈ Flavour.infinity.levels from trivial)]
      congr 2
      exact Subtype.ext (by simp)
  have hT : ∀ v, T (levelDifferential c _ v) = levelDifferential c _ (T v) :=
    levelShift_levelDifferential hfI hfI hneg 1 fun i _ k _ => Or.inl ⟨fun _ => trivial,
      fun _ => trivial⟩
  constructor
  · intro a b hab
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h a
    obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq h b
    replace hab : (X : R[X]) • cycleClass h v hv = (X : R[X]) • cycleClass h w hw := hab
    rw [PolynomialHomology.X_smul_cycleClass h, PolynomialHomology.X_smul_cycleClass h] at hab
    obtain ⟨e, he⟩ := PolynomialHomology.sub_mem_range h hab
    exact cycleClass_eq h ⟨T e, by rw [← hT, he, map_sub, (hUT v).2, (hUT w).2]⟩
  · intro a
    obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h a
    refine ⟨cycleClass h (T v) (by rw [← hT, hv, map_zero]), ?_⟩
    change (X : R[X]) • cycleClass h (T v) _ = _
    rw [PolynomialHomology.X_smul_cycleClass h]
    exact cycleClass_eq h (by rw [(hUT v).1, sub_self]; exact zero_mem _)

/-- **The triangle `HF⁻ → HF^∞ → HF⁺ → HF⁻`**, when the differential of `∞` squares to zero. -/
theorem exists_exact_infinity [Finite G] (hf : ∀ x y, {n | c x y n ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.infinity.levels ∘ₗ
      levelDifferential c Flavour.infinity.levels = 0) :
    ∃ (i : levelHomology c Flavour.minus.levels →ₗ[R[X]] levelHomology c Flavour.infinity.levels)
      (p : levelHomology c Flavour.infinity.levels →ₗ[R[X]] levelHomology c Flavour.plus.levels)
      (k : levelHomology c Flavour.plus.levels →ₗ[R[X]] levelHomology c Flavour.minus.levels),
      Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i := by
  have hfL := fun (f : Flavour) x y i (_ : i ∈ f.levels) =>
    finite_of_finite (c := c) hf f.levels x y i
  have mM : ∀ i : ℤ, i ∈ Flavour.minus.levels ↔ i < 0 := fun i => Iff.rfl
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have mI : ∀ i : ℤ, i ∈ Flavour.infinity.levels ↔ True := fun i => Iff.rfl
  refine Exists.elim (PolynomialHomology.exists_exact
    (commute_lowerLevel Flavour.minus (hfL _) hneg)
    (commute_lowerLevel Flavour.infinity (hfL _) hneg)
    (commute_lowerLevel Flavour.plus (hfL _) hneg)
    (levelShift R G 0 Flavour.minus.levels Flavour.infinity.levels)
    (levelShift R G 0 Flavour.infinity.levels Flavour.plus.levels)
    (levelShift R G 0 Flavour.plus.levels Flavour.infinity.levels)
    (levelShift R G 0 Flavour.infinity.levels Flavour.minus.levels)
    (fun v => LinearMap.congr_fun hsq v)
    (fun v => levelShift_levelDifferential (hfL _) (hfL _) hneg 0
      (fun i hi k hk => by simp only [mM, mI, iff_true] at hi hk ⊢; omega) v)
    (fun v => levelShift_levelDifferential (hfL _) (hfL _) hneg 0
      (fun i hi k hk => by simp only [mP, mI, true_iff] at hi hk ⊢; omega) v)
    ?_ ?_ ?_ ?_ ?_ ?_) fun i ⟨p, k, h₁, h₂, h₃, _⟩ => ?main
  case main => exact ⟨i, p, k, h₁, h₂, h₃⟩
  all_goals
    intro v
    refine Finsupp.ext fun ⟨x, j⟩ => ?_
    have hj := j.2
    simp only [mM, mP, mI] at hj
    simp only [lowerLevel_eq, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply,
      levelShift_levelShift_apply, mM, mP, mI]
    split_ifs
    all_goals first | (exfalso; omega) | skip
    all_goals first | simp only [add_zero, zero_add] | skip
    all_goals first | rfl | (congr; omega) | (congr 2; exact Subtype.ext (by simp only; omega))

/-- A power of `U`, read on a coordinate of levels bounded below, moves the level up. -/
theorem exists_pow_lowerLevel_eq_zero (hL : BddBelow L) (v : G × L →₀ R) :
    ∃ n, (lowerLevel R G L ^ n) v = 0 := by
  classical
  obtain ⟨m, hm⟩ := hL
  have key : ∀ (n : ℕ) (p : G × L) (r : R), (p.2 : ℤ) < m + n →
      (lowerLevel R G L ^ n) (Finsupp.single p r) = 0 := by
    intro n
    induction n with
    | zero =>
      intro p r hp
      have := hm p.2.2
      omega
    | succ n ih =>
      rintro ⟨x, i⟩ r hi
      rw [pow_succ, Module.End.mul_apply]
      simp only [lowerLevel, Finsupp.linearCombination_single]
      split_ifs with h
      · rw [Finsupp.smul_single]
        exact ih _ _ (by simp only at hi ⊢; omega)
      · simp
  refine ⟨v.support.sup fun p => ((p.2 : ℤ) - m).toNat + 1, ?_⟩
  conv_lhs => arg 2; rw [← Finsupp.sum_single v]
  rw [map_finsuppSum]
  refine Finset.sum_eq_zero fun p hp => key _ p _ ?_
  have := Finset.le_sup (f := fun p : G × L => ((p.2 : ℤ) - m).toNat + 1) hp
  omega

/-- On levels bounded below every class is killed by a power of the variable, whatever the
differential. -/
theorem exists_pow_smul_eq_zero (hL : BddBelow L) (v : levelHomology c L) :
    ∃ n : ℕ, (X : R[X]) ^ n • v = 0 := by
  obtain ⟨⟨a, ha⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective a
  obtain ⟨n, hn⟩ := exists_pow_lowerLevel_eq_zero hL w
  refine ⟨n, ?_⟩
  change Submodule.Quotient.mk ((X : R[X]) ^ n • (⟨_, ha⟩ : stableCycles _ _)) = 0
  rw [show ((X : R[X]) ^ n • (⟨Module.AEval'.of _ w, ha⟩ : stableCycles _ _)) = 0 from
    Subtype.ext ((Module.AEval'.X_pow_smul_of _ _ n).trans (by rw [Module.End.smul_def, hn, map_zero]; rfl))]
  exact (Submodule.Quotient.mk_eq_zero _).2 (zero_mem _)

/-- Over a Noetherian ring the homology of `-` is finitely generated over the polynomials. -/
theorem finite_levelHomology_minus [Finite G] [IsNoetherianRing R] :
    Module.Finite R[X] (levelHomology c Flavour.minus.levels) := by
  classical
  let U := lowerLevel R G Flavour.minus.levels
  let top : Flavour.minus.levels := ⟨-1, show (-1 : ℤ) < 0 by norm_num⟩
  let S : Set (Module.AEval' U) :=
    Set.range fun x : G => Module.AEval'.of U (Finsupp.single (x, top) 1)
  have hmem : ∀ (n : ℕ) (x : G) (i : Flavour.minus.levels), (i : ℤ) = -1 - n →
      Module.AEval'.of U (Finsupp.single (x, i) 1) ∈ Submodule.span R[X] S := by
    intro n
    induction n with
    | zero =>
      intro x i hi
      obtain rfl : i = top := Subtype.ext (show (i : ℤ) = -1 by omega)
      exact Submodule.subset_span ⟨x, rfl⟩
    | succ n ih =>
      intro x i hi
      let j : Flavour.minus.levels :=
        ⟨(i : ℤ) + 1, show (i : ℤ) + 1 < 0 by omega⟩
      have hU : U (Finsupp.single (x, j) 1) = Finsupp.single (x, i) 1 := by
        have hj : (j : ℤ) - 1 ∈ Flavour.minus.levels := show (i : ℤ) + 1 - 1 < 0 by omega
        simp only [U, lowerLevel, Finsupp.linearCombination_single, one_smul, dif_pos hj]
        congr 2
        exact Subtype.ext (by simp [j])
      rw [← hU, ← Module.AEval'.X_smul_of]
      exact Submodule.smul_mem _ _ (ih x j (show (i : ℤ) + 1 = -1 - n by omega))
  have htop : Submodule.span R[X] S = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    obtain ⟨v, rfl⟩ := (Module.AEval'.of U).surjective a
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add]
      exact add_mem (ha trivial) (hb trivial)
    | single p r =>
      obtain ⟨x, i⟩ := p
      have hi : (i : ℤ) < 0 := i.2
      rw [show Finsupp.single (x, i) r = r • Finsupp.single (x, i) (1 : R) by simp, map_smul,
        ← Module.AEval.C_smul]
      exact Submodule.smul_mem _ _ (hmem (-1 - (i : ℤ)).toNat x i (by omega))
  have : Module.Finite R[X] (Module.AEval' U) :=
    ⟨⟨(Set.finite_range _).toFinset, by rw [Set.Finite.coe_toFinset]; exact htop⟩⟩
  have : Module.Finite R[X] (stableCycles U (levelDifferential c Flavour.minus.levels)) :=
    Module.Finite.of_fg (IsNoetherian.noetherian _)
  exact Module.Finite.quotient R[X] _

/-- Multiplication by a power of the variable, read through a map. -/
theorem map_pow_smul {A B : Type*} [AddCommGroup A] [Module R[X] A] [AddCommGroup B]
    [Module R[X] B] (f : A →ₗ[R[X]] B) (n : ℕ) (a : A) :
    f ((X : R[X]) ^ n • a) = (X : R[X]) ^ n • f a :=
  map_smul f _ a

/-- A large power of the variable: its kernel on `-` is the kernel of the map to `∞`, its image
on `+` that of the map from `∞`, and the connecting map identifies the cokernel on `+` with the
kernel on `-`. -/
theorem exists_reduced [Finite G] [IsNoetherianRing R] (hf : ∀ x y, {n | c x y n ≠ 0}.Finite)
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.infinity.levels ∘ₗ
      levelDifferential c Flavour.infinity.levels = 0) :
    ∃ (i : levelHomology c Flavour.minus.levels →ₗ[R[X]] levelHomology c Flavour.infinity.levels)
      (p : levelHomology c Flavour.infinity.levels →ₗ[R[X]] levelHomology c Flavour.plus.levels)
      (k : levelHomology c Flavour.plus.levels →ₗ[R[X]] levelHomology c Flavour.minus.levels)
      (N : ℕ), Function.Exact i p ∧ Function.Exact p k ∧ Function.Exact k i ∧
      ∀ n ≥ N, (∀ v, (X : R[X]) ^ n • v = 0 ↔ i v = 0) ∧
        (∀ w, (∃ v, (X : R[X]) ^ n • v = w) ↔ ∃ u, p u = w) := by
  obtain ⟨i, p, k, h₁, h₂, h₃⟩ := exists_exact_infinity hf hneg hsq
  have := finite_levelHomology_minus (c := c)
  have hbij : ∀ n : ℕ, Function.Bijective fun v : levelHomology c Flavour.infinity.levels =>
      (X : R[X]) ^ n • v := by
    intro n
    induction n with
    | zero => simp only [pow_zero, one_smul]; exact Function.bijective_id
    | succ n ih =>
      simp only [pow_succ, mul_smul]
      exact ih.comp (X_smul_bijective_infinity hf hneg)
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (LinearMap.ker i)
  have hkill : ∀ a ∈ LinearMap.ker i, ∃ n : ℕ, (X : R[X]) ^ n • a = 0 := fun a ha => by
    obtain ⟨b, rfl⟩ := (h₃ a).1 ha
    obtain ⟨n, hn⟩ := exists_pow_smul_eq_zero (c := c) bddBelow_levels.2 b
    exact ⟨n, by rw [← map_pow_smul, hn, map_zero]⟩
  choose ν hν using hkill
  classical
  let N := S.attach.sup fun a => ν a.1 (hS ▸ Submodule.subset_span a.2)
  refine ⟨i, p, k, N, h₁, h₂, h₃, fun n hn => ?_⟩
  have hker : ∀ v, (X : R[X]) ^ n • v = 0 ↔ i v = 0 := fun v => by
    refine ⟨fun hv => (hbij n).1 ?_, fun hv => ?_⟩
    · simp only [smul_zero, ← map_pow_smul, hv, map_zero]
    · rw [← LinearMap.mem_ker, ← hS] at hv
      induction hv using Submodule.span_induction with
      | mem a ha =>
        have := Finset.le_sup (f := fun a : S => ν a.1 (hS ▸ Submodule.subset_span a.2))
          (Finset.mem_attach S ⟨a, ha⟩)
        obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (this.trans hn)
        rw [pow_add, mul_comm, mul_smul, hν, smul_zero]
      | zero => simp
      | add a b _ _ ha hb => rw [smul_add, ha, hb, add_zero]
      | smul Q a _ ha => rw [smul_comm, ha, smul_zero]
  refine ⟨hker, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨v, rfl⟩
    exact (h₂ _).1 (by rw [map_pow_smul, (hker _).2 ((h₃ _).2 ⟨v, rfl⟩)])
  · rintro ⟨u, rfl⟩
    obtain ⟨u', rfl⟩ := (hbij n).2 u
    exact ⟨p u', (map_pow_smul p n u').symm⟩

/-- Over a finite ring a finitely generated module over the polynomials that is killed by a power
of the variable has finitely many elements. -/
theorem finite_of_pow_smul_eq_zero [Finite R] {A : Type*} [AddCommGroup A] [Module R[X] A]
    [Module.Finite R[X] A] (n : ℕ) (h : ∀ a : A, (X : R[X]) ^ n • a = 0) : Finite A := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have : Subsingleton A := Module.subsingleton R[X] A
    infer_instance
  obtain ⟨m, g, hg⟩ := Module.Finite.exists_fin' R[X] A
  have : Finite (degreeLT R n) := Finite.of_equiv _ (degreeLTEquiv R n).toEquiv.symm
  refine Finite.of_surjective (fun q : Fin m → degreeLT R n => g fun j => (q j : R[X])) fun a => ?_
  obtain ⟨f, rfl⟩ := hg a
  refine ⟨fun j => ⟨f j %ₘ X ^ n, mem_degreeLT.2 ?_⟩, ?_⟩
  · exact (degree_modByMonic_lt _ (monic_X_pow n)).trans_eq (degree_X_pow n)
  · have hf : f = (fun j => f j %ₘ X ^ n) + (X : R[X]) ^ n • fun j => f j /ₘ X ^ n :=
      funext fun j => (modByMonic_add_div (f j) (X ^ n)).symm
    conv_rhs => rw [hf, map_add, map_smul, h, add_zero]

end FloerAnalysis.FlavourLevels
