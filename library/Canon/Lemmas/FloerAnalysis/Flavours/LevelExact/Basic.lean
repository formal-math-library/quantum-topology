/-
The exact triangles of the flavours of a complex with levels.
-/
import Canon.HeegaardFloer.Holomorphic.Flavour
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# The homology of the flavours: exact triangles and the reduced group

For counts `c x y n` of finitely many generators that vanish for negative `n`, the sets of levels
of the flavours give complexes related by two short exact sequences, and so by exact triangles.
When the ring is Noetherian, the maps to and from the flavour `∞` are detected by a uniform power
of the variable, and the kernel of this power on `-` is the cokernel of it on `+`.

## Main definitions and results

* `FloerAnalysis.FlavourLevels.levelShift`: `[x, i] ↦ [x, i + e]` between two sets of levels.
-/

open scoped Polynomial
open Polynomial HeegaardFloer

namespace FloerAnalysis.FlavourLevels

variable {R : Type*} [CommRing R] {G : Type*} {L L' : Set ℤ} {c : G → G → ℤ → R}

variable (R G) in
open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
noncomputable def levelShift (e : ℤ) (L L' : Set ℤ) : (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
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

/-- `U` is the shift by minus one. -/
theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- A coordinate of the differential on a generator. -/
theorem levelDifferential_single_apply [Finite G]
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

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G) (i : ℤ) :
    {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- On levels bounded below the sums of the differential are finite. -/
theorem finite_of_bddBelow (hneg : ∀ x y n, n < 0 → c x y n = 0) (hL : BddBelow L) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite := by
  obtain ⟨m, hm⟩ := hL
  refine (Set.finite_Icc m i).subset fun k hk => ⟨hm hk.1, ?_⟩
  by_contra h
  exact hk.2 (hneg x y _ (by omega))

/-- A shift is a chain map when no arrow runs from a discarded level to a kept one. -/
theorem levelShift_levelDifferential [Finite G]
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

/-- On the levels of a flavour `U` commutes with the differential. -/
theorem commute_lowerLevel [Finite G] (f : Flavour)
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

/-- The levels of hat and of `+` are bounded below. -/
theorem bddBelow_levels :
    BddBelow Flavour.hat.levels ∧ BddBelow Flavour.plus.levels :=
  ⟨bddBelow_singleton, bddBelow_Ici⟩

/-- On hat and on `+` the variable commutes with the differential, with no bound on the
multiplicities. -/
theorem commute_hat_plus [Finite G] (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G Flavour.hat.levels) (levelDifferential c Flavour.hat.levels) ∧
      Commute (lowerLevel R G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels) :=
  ⟨commute_lowerLevel _ (fun x y i _ => finite_of_bddBelow hneg bddBelow_levels.1 x y i) hneg,
    commute_lowerLevel _ (fun x y i _ => finite_of_bddBelow hneg bddBelow_levels.2 x y i) hneg⟩

end FloerAnalysis.FlavourLevels
