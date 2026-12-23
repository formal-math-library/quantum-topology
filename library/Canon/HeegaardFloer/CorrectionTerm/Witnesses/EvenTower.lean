/-
The bottom of a tower over the integers from an even tower modulo two.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.ReductionModTwo
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# An even tower modulo two fixes the bottom over the integers

Let the homology of `+` modulo two be zero except in the degrees `e + 2 j`, `j ≥ 0`, with a class
in the image of `π` in degree `e`, as for the three-sphere.  The classes over the integers of a
degree where it is zero form a finitely generated group equal to its double, so an odd number kills
them all; and next to such a degree none has order two.  So cycles of high even degree lift, the
lift moved down by `U` is a class in degree `e` that is no double, so of infinite order, and no
class of infinite order lies lower: the bottom over the integers is `e`.

## Main results

* `FloerAnalysis.EvenTower.exists_odd_smul_eq_zero`: an odd number kills the degree.
* `FloerAnalysis.EvenTower.isLevelTowerBottom_of_even`: the bottom over the integers.
-/

open scoped Polynomial
open Polynomial Set HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
open FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels FloerAnalysis.PolynomialHomology
open FloerTheory.CorrectionTerm

noncomputable section

namespace FloerAnalysis.EvenTower

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (R : Type*) [CommRing R] (G : Type*) (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply {R : Type*} [CommRing R] {G : Type*} {L L' : Set ℤ} (e : ℤ)
    (v : G × L →₀ R) (x : G) (k : L') :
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
      have hi : (i : ℤ) + e ∈ L' := by rw [he]; exact k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · have hR : ∀ h : (k : ℤ) - e ∈ L,
          (Finsupp.single (u, i) r : G × L →₀ R) (x, ⟨(k : ℤ) - e, h⟩) = 0 := fun h => by
        rw [Finsupp.single_apply, if_neg]
        intro h'
        have h₂ : (i : ℤ) = (k : ℤ) - e := congrArg (fun q : G × L => (q.2 : ℤ)) h'
        omega
      have hL : ∀ h : (i : ℤ) + e ∈ L',
          (Finsupp.single (u, ⟨(i : ℤ) + e, h⟩) 1 : G × L' →₀ R) (x, k) = 0 := fun h => by
        rw [Finsupp.single_apply, if_neg]
        intro h'
        have h₂ : (i : ℤ) + e = (k : ℤ) := congrArg (fun q : G × L' => (q.2 : ℤ)) h'
        exact he h₂
      split_ifs <;> simp only [Finsupp.smul_apply, hL, hR, smul_zero, Finsupp.zero_apply]

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq {R : Type*} [CommRing R] {G : Type*} {L : Set ℤ} :
    lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

variable {G : Type*} [Finite G] {c : G → G → ℤ → ℤ} {M : G → ℤ} (H : IsGradedBy c M)
  (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
    (levelDifferential c Flavour.infinity.levels v) = 0)

omit [Finite G] in
/-- A scalar polynomial acts as the integer. -/
theorem C_smul_eq_zsmul {N : Type*} [AddCommGroup N] [Module ℤ[X] N] (r : ℤ) (g : N) :
    (C r : ℤ[X]) • g = r • g := by
  rw [eq_intCast C r, Int.cast_smul_eq_zsmul]

omit [Finite G] in
/-- Reduction modulo two commutes with the powers of `U`. -/
theorem reduceTwo_pow_lowerLevel (n : ℕ) (v : G × Flavour.plus.levels →₀ ℤ) :
    reduceTwo _ ((lowerLevel ℤ G Flavour.plus.levels ^ n) v) =
      (lowerLevel (ZMod 2) G Flavour.plus.levels ^ n) (reduceTwo _ v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
    refine Finsupp.ext fun ⟨x, i⟩ => ?_
    have hi : (0 : ℤ) ≤ i := i.2
    have h : (i : ℤ) - -1 ∈ Flavour.plus.levels := show (0 : ℤ) ≤ _ by omega
    rw [reduceTwo_apply, lowerLevel_eq, lowerLevel_eq, levelShift_apply, levelShift_apply,
      dif_pos h, dif_pos h, reduceTwo_apply]

include H hsq in
/-- **An odd number kills a degree** in which the homology modulo two is zero. -/
theorem exists_odd_smul_eq_zero {k : ℤ}
    (h2 : ∀ g ∈ piece (castTwo c) M .plus k, g = 0) :
    ∃ r : ℤ, Odd r ∧ ∀ g ∈ piece c M .plus k, (C r : ℤ[X]) • g = 0 := by
  classical
  set δ := levelDifferential c Flavour.plus.levels
  set S : Set (G × Flavour.plus.levels) := {p | levelDegree M p = k}
  have hS : S.Finite := by
    refine Finite.of_finite_image (Set.toFinite (Prod.fst '' S)) fun p hp q hq e => ?_
    simp only [S, levelDegree, mem_ofPred_eq] at hp hq
    exact Prod.ext e (Subtype.ext (by rw [e] at hp; omega))
  let N : Submodule ℤ (G × Flavour.plus.levels →₀ ℤ) :=
    Finsupp.supported ℤ ℤ S ⊓ LinearMap.ker δ
  have hN : N.FG := by
    refine Submodule.FG.of_le ?_ inf_le_left
    rw [Finsupp.supported_eq_span_single]
    exact Submodule.fg_span (hS.image _)
  let ψ : N →ₗ[ℤ] levelHomology c Flavour.plus.levels := AddMonoidHom.toIntLinearMap
    (AddMonoidHom.mk' (fun v => cycleClass (H.commute .plus) v.1 (LinearMap.mem_ker.1 v.2.2))
      fun v w => congrArg Submodule.Quotient.mk (Subtype.ext (map_add _ _ _)))
  have hψ : ∀ g ∈ piece c M .plus k, g ∈ LinearMap.range ψ := fun g hg => by
    obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute .plus) hg
    exact ⟨⟨v, hs, LinearMap.mem_ker.2 hv⟩, rfl⟩
  have : Module.Finite ℤ N := Module.Finite.iff_fg.2 hN
  have hle : LinearMap.range ψ ≤ Ideal.span {(2 : ℤ)} • LinearMap.range ψ := by
    rintro _ ⟨⟨v, hs, hv⟩, rfl⟩
    have hv' : δ v = 0 := LinearMap.mem_ker.1 hv
    have hv₂ : levelDifferential (castTwo c) Flavour.plus.levels (reduceTwo _ v) = 0 := by
      rw [← reduceTwo_levelDifferential H, hv', map_zero]
    have hb : reduceTwo _ v ∈ LinearMap.range (levelDifferential (castTwo c) Flavour.plus.levels) :=
      (cycleClass_eq_zero ((isGradedBy_castTwo H).commute .plus)).1 (h2 _
        (cycleClass_mem_piece (hv := hv₂) ((isGradedBy_castTwo H).commute .plus)
          ((Finsupp.mem_supported' (ZMod 2) _).2 fun p hp => by
            rw [reduceTwo_apply, (Finsupp.mem_supported' ℤ v).1 hs p hp, Int.cast_zero])))
    obtain ⟨y, hy⟩ := (exists_two_smul_iff H hsq v hv').2 hb
    have key : ∀ x ∈ piece c M .plus k, (C (2 : ℤ) : ℤ[X]) • y = x →
        x ∈ Ideal.span {(2 : ℤ)} • LinearMap.range ψ := by
      intro x hx hxy
      have hy' := component_monomial_smul H .plus 2 0 k y
      rw [pow_zero, mul_one, hxy, component_of_mem H .plus hx, if_pos rfl] at hy'
      rw [hy', C_smul_eq_zsmul]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self 2)
        (hψ _ (by simpa using component_mem H .plus (k + 2 * ((0 : ℕ) : ℤ)) y))
    exact key _ (cycleClass_mem_piece (hv := hv') (H.commute .plus) hs) hy
  obtain ⟨r, hr, hkill⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ _
    (Module.Finite.iff_fg.1 (Module.Finite.range ψ)) hle
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.1 hr
  exact ⟨r, ⟨s, by linarith⟩, fun g hg => by rw [C_smul_eq_zsmul]; exact hkill g (hψ g hg)⟩

include H hsq in
/-- **No class has order two** just below a degree in which the homology modulo two is zero. -/
theorem eq_zero_of_two_smul {k : ℤ} (h2 : ∀ g ∈ piece (castTwo c) M .plus (k + 1), g = 0)
    {g : levelHomology c Flavour.plus.levels} (hg : g ∈ piece c M .plus k)
    (h : (C (2 : ℤ) : ℤ[X]) • g = 0) : g = 0 := by
  classical
  obtain ⟨w, hw, hs, rfl⟩ := exists_of_mem_piece (H.commute .plus) hg
  obtain ⟨u, hu⟩ := (cycleClass_eq_zero (H.commute .plus)).1
    ((C_smul_cycleClass (H.commute .plus) 2 w hw).symm.trans h)
  set u' := u.filter fun p => levelDegree M p = k + 1
  have hu' : levelDifferential c Flavour.plus.levels u' = (2 : ℤ) • w := by
    rw [(H.lowersByOne Flavour.plus.levels).map_filter, hu, add_sub_cancel_right]
    refine Finsupp.filter_eq_self_iff _ _ |>.2 fun p hp => ?_
    by_contra hne
    exact hp (by rw [Finsupp.smul_apply, (Finsupp.mem_supported' ℤ w).1 hs p hne, smul_zero])
  have h2' : (2 : ZMod 2) = 0 := by decide
  have hred : levelDifferential (castTwo c) Flavour.plus.levels (reduceTwo _ u') = 0 := by
    rw [← reduceTwo_levelDifferential H, hu']
    exact Finsupp.ext fun p => by simp [h2']
  obtain ⟨z₂, hz₂⟩ := (cycleClass_eq_zero ((isGradedBy_castTwo H).commute .plus)).1 (h2 _
    (cycleClass_mem_piece (hv := hred) ((isGradedBy_castTwo H).commute .plus)
      ((Finsupp.mem_supported' (ZMod 2) _).2 fun p hp => by
        rw [reduceTwo_apply, (Finsupp.mem_supported' ℤ u').1 (filter_mem_supported u (k + 1)) p hp,
          Int.cast_zero])))
  obtain ⟨z, -, rfl⟩ := exists_reduceTwo_eq Set.univ z₂
    ((Finsupp.mem_supported' _ _).2 fun p hp => absurd trivial hp)
  rw [← reduceTwo_levelDifferential H] at hz₂
  obtain ⟨v, hv⟩ := exists_eq_two_smul (v := u' - levelDifferential c _ z)
    (by rw [map_sub, hz₂, sub_self])
  refine (cycleClass_eq_zero (H.commute .plus)).2 ⟨v, ?_⟩
  have e : (2 : ℤ) • levelDifferential c Flavour.plus.levels v = (2 : ℤ) • w := by
    rw [← map_smul, ← hv, map_sub, plus_comp_self H hsq, sub_zero, hu']
  exact sub_eq_zero.1 ((smul_eq_zero.1 ((smul_sub _ _ _).trans (sub_eq_zero.2 e))).resolve_left
    two_ne_zero)

include H hsq in
/-- **An even tower modulo two fixes the bottom over the integers.**  If the homology of `+`
modulo two lives in the degrees `e + 2 j`, `j ≥ 0`, and has its bottom at `e`, the bottom over the
integers is `e` too. -/
theorem isLevelTowerBottom_of_even {a e : ℚ} (h₂ : IsLevelTowerBottom (castTwo c) M a e)
    (heven : ∀ (k : ℤ) (g : levelHomology (castTwo c) Flavour.plus.levels),
      g ∈ piece (castTwo c) M .plus k → g ≠ 0 → ∃ j : ℕ, (k : ℚ) + a = e + 2 * j) :
    IsLevelTowerBottom c M a e := by
  classical
  have H₂ := isGradedBy_castTwo H
  obtain ⟨⟨k₀, g₀, hg₀, hi₀, hne₀, he⟩, -⟩ := h₂
  have htriv : ∀ k : ℤ, (∀ j : ℕ, k ≠ k₀ + 2 * j) → ∀ g ∈ piece (castTwo c) M .plus k, g = 0 := by
    intro k hk g hg
    by_contra hne
    obtain ⟨j, hj⟩ := heven k g hg hne
    have : (k : ℚ) = ((k₀ + 2 * (j : ℤ) : ℤ) : ℚ) := by push_cast; linarith
    exact hk j (by exact_mod_cast this)
  obtain ⟨k₁, hk₁⟩ := exists_bijective_high H
  set n := (k₁ - k₀).toNat with hn
  obtain ⟨g', hg'⟩ := (mem_infinityImage_iff_forall_pow_smul H₂ hg₀).1 hi₀ n
  have hcomp : (X ^ n : (ZMod 2)[X]) • component H₂ .plus (k₀ + 2 * n) g' = g₀ := by
    rw [← component_pow_smul, hg', component_of_mem H₂ .plus hg₀, if_pos rfl]
  obtain ⟨v₂, hv₂, hs₂, hu⟩ := exists_of_mem_piece (H₂.commute .plus)
    (component_mem H₂ .plus (k₀ + 2 * n) g')
  rw [← hu] at hcomp
  obtain ⟨v, hs, rfl⟩ := exists_reduceTwo_eq _ v₂ hs₂
  -- a lift of the cycle of high degree
  rw [← reduceTwo_levelDifferential H] at hv₂
  obtain ⟨w, hw⟩ := exists_eq_two_smul hv₂
  have hw0 : levelDifferential c Flavour.plus.levels w = 0 :=
    (smul_eq_zero.1 (show (2 : ℤ) • levelDifferential c Flavour.plus.levels w = 0 by
      rw [← map_smul, ← hw, plus_comp_self H hsq])).resolve_left two_ne_zero
  have hws : w ∈ Finsupp.supported ℤ ℤ {p | levelDegree M p = k₀ + 2 * n - 1} := by
    refine (Finsupp.mem_supported' ℤ _).2 fun p hp => ?_
    have he : v.filter (fun p => levelDegree M p = k₀ + 2 * n) = v :=
      Finsupp.filter_eq_self_iff _ _ |>.2 fun q hq => by
        by_contra hne
        exact hq ((Finsupp.mem_supported' ℤ _).1 hs q hne)
    have h0 := DFunLike.congr_fun hw p
    rw [← he, (H.lowersByOne Flavour.plus.levels).map_filter,
      Finsupp.filter_apply_neg (fun q => levelDegree M q = k₀ + 2 * n - 1) _ hp,
      Finsupp.smul_apply, smul_eq_mul] at h0
    omega
  obtain ⟨r, ⟨s, rfl⟩, hr⟩ := exists_odd_smul_eq_zero H hsq
    (htriv (k₀ + 2 * n - 1) fun j => by omega)
  have hclass : cycleClass (H.commute .plus) w hw0 = 0 := by
    have key : ∀ x : levelHomology c Flavour.plus.levels, (C (2 : ℤ) : ℤ[X]) • x = 0 →
        (C (2 * s + 1) : ℤ[X]) • x = 0 → x = 0 := fun x h₀ h₁ => by
      rw [C_smul_eq_zsmul] at h₀ h₁
      rwa [add_smul, one_smul, mul_comm, mul_smul, h₀, smul_zero, zero_add] at h₁
    exact key _ ((C_smul_cycleClass (H.commute .plus) 2 w hw0).trans
      ((cycleClass_eq_zero _).2 ⟨v, hw⟩))
      (hr _ (cycleClass_mem_piece (H.commute .plus) (hv := hw0) hws))
  obtain ⟨u, hu'⟩ := (cycleClass_eq_zero (H.commute .plus)).1 hclass
  set u' := u.filter fun p => levelDegree M p = k₀ + 2 * n
  have hu'' : levelDifferential c Flavour.plus.levels u' = w := by
    rw [(H.lowersByOne Flavour.plus.levels).map_filter, hu']
    refine Finsupp.filter_eq_self_iff _ _ |>.2 fun p hp => ?_
    by_contra hne
    exact hp ((Finsupp.mem_supported' ℤ w).1 hws p hne)
  have hcyc : levelDifferential c Flavour.plus.levels (v - (2 : ℤ) • u') = 0 := by
    rw [map_sub, map_smul, hu'', hw, sub_self]
  have hmem : cycleClass (H.commute .plus) _ hcyc ∈ piece c M .plus (k₀ + 2 * n) :=
    cycleClass_mem_piece (H.commute .plus)
      (sub_mem hs (Submodule.smul_mem _ _ (filter_mem_supported u _)))
  obtain ⟨h, -, hh⟩ := (hk₁ (k₀ + 2 * n) (by omega)).1 _ hmem
  -- moved down it is in the image and no double
  obtain ⟨g, hgX⟩ : ∃ g : levelHomology c Flavour.plus.levels,
      g = (X ^ n : ℤ[X]) • cycleClass (H.commute .plus) _ hcyc := ⟨_, rfl⟩
  have hgimg : g ∈ levelInfinityImage c :=
    hgX ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, hh⟩)
  have hgmem : g ∈ piece c M .plus k₀ := by
    have := pow_smul_mem_piece H .plus hmem n
    rw [add_sub_cancel_right] at this
    exact hgX ▸ this
  have hg0 : g₀ ≠ 0 := fun e => hne₀ 1 one_ne_zero (by rw [e, smul_zero])
  have hodd : ∀ y : levelHomology c Flavour.plus.levels, (C (2 : ℤ) : ℤ[X]) • y ≠ g := by
    intro y hy
    have hb := (exists_two_smul_iff H hsq _ (pow_apply_cycle (H.commute .plus) hcyc n)).1
      ⟨y, hy.trans (hgX.trans (pow_smul_cycleClass (H.commute .plus) _ hcyc n))⟩
    refine hg0 (hcomp.symm.trans ((pow_smul_cycleClass (H₂.commute .plus) _ _ n).trans
      ((cycleClass_eq_zero _).2 ?_)))
    rwa [reduceTwo_pow_lowerLevel, show reduceTwo _ (v - (2 : ℤ) • u') = reduceTwo _ v from
      Finsupp.ext fun p => by simp [show (2 : ZMod 2) = 0 by decide]] at hb
  have hfree : ∀ r : ℤ, r ≠ 0 → (C r : ℤ[X]) • g ≠ 0 := by
    intro r
    induction hm : r.natAbs using Nat.strong_induction_on generalizing r with
    | _ m ih =>
      intro hr h0
      rcases Int.even_or_odd r with ⟨s, rfl⟩ | ⟨s, rfl⟩
      · refine ih s.natAbs (by omega) s rfl (by omega) (eq_zero_of_two_smul H hsq
          (htriv (k₀ + 1) fun j => by omega) (C_smul_mem_piece (H.commute .plus) s hgmem) ?_)
        rwa [smul_smul, ← map_mul, two_mul]
      · refine hodd ((C (-s) : ℤ[X]) • g) ?_
        rw [smul_smul, ← map_mul]
        rw [map_add, add_smul, map_one, one_smul] at h0
        rw [show (2 : ℤ) * -s = -(2 * s) by ring, map_neg, neg_smul]
        exact (eq_neg_of_add_eq_zero_right h0).symm
  refine ⟨⟨k₀, g, hgmem, hgimg, hfree, he⟩, ?_⟩
  rintro q ⟨k, g₁, hg₁, -, hne₁, rfl⟩
  by_contra hlt
  rw [not_le, he, add_lt_add_iff_right, Int.cast_lt] at hlt
  obtain ⟨r, hr, hkill⟩ := exists_odd_smul_eq_zero H hsq (htriv k fun j => by omega)
  exact hne₁ r (by rintro rfl; simp at hr) (hkill g₁ hg₁)

end FloerAnalysis.EvenTower

end
