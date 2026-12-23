import Canon.GroupTheory.Coxeter.HodgeCombinatorics
import Canon.LinearAlgebra.RootSystem.Parabolic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- `Σ⁺_e = ∅`. Catches a sign flip (`wα ∈ Σ⁺`, giving `Σ⁺_e = Σ⁺`) and a dropped
positivity of `α` (then `-α ∈ Σ⁺_e` for every positive `α`).
Catalogue: rt-not-inversion-set-weyl-group-element. -/
theorem rightInversionSet_one : b.rightInversionSet 1 = ∅ := by
  ext i
  simp only [rightInversionSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
    not_exists]
  intro hi j hj h
  let := P.indexNeg
  have hroot : P.root i = P.root (-j) := by
    rw [one_smul] at h
    rw [h, indexNeg_neg, root_reflectionPerm, reflection_apply_self]
  have hij : i = -j := P.root.injective hroot
  subst hij
  exact (IsPos.neg_iff_not b j).mp hi hj

/-- A simple root `α` lies in `Σ⁺_{s_α}`. Catches a sign flip (`s_α α = -α` is not positive).
Catalogue: rt-not-inversion-set-weyl-group-element. -/
theorem mem_rightInversionSet_ofIdx {i : ι} (hi : i ∈ b.support) :
    i ∈ b.rightInversionSet (RootPairing.weylGroup.ofIdx P i) :=
  ⟨b.isPos_of_mem_support hi, i, b.isPos_of_mem_support hi,
    by simp only [weylGroup.ofIdx_smul, Equiv.reflection_smul, reflection_apply_self]⟩

/-- Characterisation: `α ∈ Σ⁺_w` iff `α > 0` and `wα` is not positive. Catches `Σ⁺_{w⁻¹}` (the
set `{α > 0 | w⁻¹α < 0}`, a different set for `w ≠ w⁻¹`) in place of `Σ⁺_w`.
Catalogue: rt-not-inversion-set-weyl-group-element. -/
theorem mem_rightInversionSet_iff (w : P.weylGroup) (i : ι) :
    i ∈ b.rightInversionSet w ↔ b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm w i) := by
  let := P.indexNeg
  show (b.IsPos i ∧ ∃ j, b.IsPos j ∧ w • P.root i = -P.root j) ↔ _
  rw [weylGroup_apply_root]
  refine and_congr_right fun _ ↦ ⟨?_, fun h ↦ ⟨-(P.weylGroupToPerm w i), ?_, ?_⟩⟩
  · rintro ⟨j, hj, hw⟩
    have : P.weylGroupToPerm w i = -j := P.root.injective (by
      rw [hw, indexNeg_neg, root_reflectionPerm, reflection_apply_self])
    rw [this, IsPos.neg_iff_not]
    exact not_not.2 hj
  · rwa [IsPos.neg_iff_not]
  · rw [indexNeg_neg, root_reflectionPerm, reflection_apply_self, neg_neg]

/-- Agreement with Canon's `RootPairing.Base.inversionSet` (`{α > 0 | w⁻¹α < 0}`, in
`Canon.LinearAlgebra.RootSystem.Parabolic`): `Σ⁺_w` is that set at `w⁻¹`. Catches `Σ⁺_{w⁻¹}` in
place of `Σ⁺_w`.
Catalogue: rt-not-inversion-set-weyl-group-element. -/
theorem rightInversionSet_eq_inversionSet_inv (w : P.weylGroup) :
    b.rightInversionSet w = b.inversionSet w⁻¹ := by
  ext i
  rw [b.mem_rightInversionSet_iff]
  show _ ↔ b.IsPos i ∧ ¬ b.IsPos (P.weylGroupToPerm w⁻¹⁻¹ i)
  rw [inv_inv]

end RootPairing.Base

namespace CoxeterSystem

/-- `π(x, 0) = {1 ⋯ 1}` for every expression. Catches counting kept letters instead of omitted
ones (then `π(x, 0) = {0 ⋯ 0}`).
Catalogue: rt-not-set-subexpressions-pi. -/
theorem subexpressionsOmitting_zero {B : Type*} (ω : List B) :
    subexpressionsOmitting ω 0 = {fun _ ↦ true} := by
  ext e
  simp only [subexpressionsOmitting, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    Finset.mem_univ, Bool.not_eq_false, forall_const, Finset.mem_filter, true_and,
    Finset.mem_singleton, funext_iff]

/-- `#π(x, 1) = 3` for a 3-letter expression. Catches ⸢at most `j`⸣ omitted letters (`4`) and
⸢kept `j`⸣ (also `3`, but caught by `subexpressionsOmitting_zero`).
Catalogue: rt-not-set-subexpressions-pi. -/
theorem card_subexpressionsOmitting_one :
    (subexpressionsOmitting [(), (), ()] 1).card = 3 := by
  decide

end CoxeterSystem

namespace List

/-- The `i`-pairs of `aaa` are the two consecutive pairs, not the outer pair `(1, 3)`. Catches a
dropped separation condition (all equal pairs `r < s`).
Catalogue: rt-def-i-pair-set-x-all-i-pairs. -/
theorem consecutiveOccurrences_aaa :
    ([0, 0, 0] : List ℕ).consecutiveOccurrences = {(0, 1), (1, 2)} := by
  decide

/-- The only `i`-pair of `aba` is `(1, 3)`: the two occurrences may be separated by other
colours. Catches using positional adjacency (`s = r + 1`) instead of consecutive occurrences
of the same colour.
Catalogue: rt-def-i-pair-set-x-all-i-pairs. -/
theorem consecutiveOccurrences_aba :
    ([0, 1, 0] : List ℕ).consecutiveOccurrences = {(0, 2)} := by
  decide

/-- `m(aaa) = 2`. Catches counting all equal pairs `r < s` (`3`).
Catalogue: rt-def-quantity-m-counting-non-adjacent-repeats-sequence. -/
theorem consecutiveOccurrenceCount_aaa : ([0, 0, 0] : List ℕ).consecutiveOccurrenceCount = 2 := by
  decide

/-- `m(aba) = 1`. Catches counting positionally adjacent repeats `i_r = i_{r+1}` (`0`).
Catalogue: rt-def-quantity-m-counting-non-adjacent-repeats-sequence. -/
theorem consecutiveOccurrenceCount_aba : ([0, 1, 0] : List ℕ).consecutiveOccurrenceCount = 1 := by
  decide

/-- The source's ⸢equivalently⸣: `m(i) = d - #colours` on `i = (0, 1, 0, 2, 1, 0)` (`6 - 3`).
Catches counting all equal pairs (`4`) and counting positionally adjacent repeats (`0`).
Catalogue: rt-def-quantity-m-counting-non-adjacent-repeats-sequence. -/
theorem consecutiveOccurrenceCount_eq_length_sub :
    ([0, 1, 0, 2, 1, 0] : List ℕ).consecutiveOccurrenceCount =
      [0, 1, 0, 2, 1, 0].length - ([0, 1, 0, 2, 1, 0] : List ℕ).dedup.length := by
  decide

end List

namespace CoxeterMatrix

/-- The entries of `[n, p, q]`: `m_{sr} = n`, `m_{st} = p`, `m_{rt} = q`. Catches a permuted
placement of `n, p, q`.
Catalogue: rt-not-notation-n-p-q-rank-3-coxeter-system. -/
theorem rankThree_entries (n p q : ℕ) (hn : n ≠ 1) (hp : p ≠ 1) (hq : q ≠ 1) :
    rankThree n p q hn hp hq 0 1 = n ∧ rankThree n p q hn hp hq 0 2 = p ∧
      rankThree n p q hn hp hq 1 2 = q :=
  ⟨rfl, rfl, rfl⟩

/-- `[3, 2, 3]` is the Coxeter matrix of type `A₃`. Catches swapping `p` and `q`.
Catalogue: rt-not-notation-n-p-q-rank-3-coxeter-system. -/
theorem rankThree_three_two_three :
    rankThree 3 2 3 (by decide) (by decide) (by decide) = CoxeterMatrix.A 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `[3, 2, 5]` is the Coxeter matrix of type `H₃`. Catches swapping `p` and `q`.
Catalogue: rt-not-notation-n-p-q-rank-3-coxeter-system. -/
theorem rankThree_three_two_five :
    rankThree 3 2 5 (by decide) (by decide) (by decide) = CoxeterMatrix.H₃ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end CoxeterMatrix

namespace Subgroup

open DihedralGroup

/-- In the infinite dihedral group `Ã₁`, the rotation `r 1` (a translation) lies in `T`. Catches
`T` = the centre (`r 1` has the two conjugates `r 1`, `r (-1)`).
Catalogue: rt-def-translation-subgroup-affine-weyl-group. -/
theorem r_one_mem_fcCenter : r (1 : ZMod 0) ∈ fcCenter (DihedralGroup 0) := by
  refine (((Set.finite_singleton (r (-1 : ZMod 0))).insert (r 1))).subset ?_
  rintro h hh
  obtain ⟨c, rfl⟩ := isConj_iff.mp hh
  rcases c with i | i
  · left
    simp only [r_mul_r, inv_r]
    congr 1
    ring
  · right
    simp only [sr_mul_r, inv_sr, sr_mul_sr, Set.mem_singleton_iff]
    congr 1
    ring

/-- In the infinite dihedral group `Ã₁`, the reflection `sr 0` does not lie in `T`. Catches
`T = G` (every element, finite class or not).
Catalogue: rt-def-translation-subgroup-affine-weyl-group. -/
theorem sr_zero_not_mem_fcCenter : sr (0 : ZMod 0) ∉ fcCenter (DihedralGroup 0) := by
  intro h
  refine Set.infinite_of_injective_forall_mem (α := ℕ)
    (f := fun k ↦ sr (((2 * k : ℕ) : ZMod 0))) ?_ ?_ h
  · intro a a' haa
    simp only [sr.injEq, Nat.cast_inj] at haa
    omega
  · intro k
    refine isConj_iff.mpr ⟨r (-((k : ℕ) : ZMod 0)), ?_⟩
    simp only [r_mul_sr, sr_mul_r, inv_r]
    congr 1
    push_cast
    ring

/-- The degenerate case: in a finite group every conjugacy class is finite, so `T = G`. Catches
`T` = the centre (proper in a finite non-abelian group).
Catalogue: rt-def-translation-subgroup-affine-weyl-group. -/
theorem fcCenter_eq_top_of_finite (G : Type*) [Group G] [Finite G] : fcCenter G = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ Set.toFinite _

end Subgroup

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- For a finite Coxeter group of rank `≥ 2`, `T = W` and no `s` lies in `S_min`. Catches asking
only surjectivity of `W_{S - {s}} → W/T` (true for every `s` here).
Catalogue: rt-def-special-vertices-affine-coxeter-graph. -/
theorem not_mem_specialVertices_of_finite [Finite W] {s s' : B} (h : s ≠ s') :
    s ∉ cs.specialVertices := by
  intro hs
  have hmem : cs.simple s' ∈ cs.parabolicSubgroup {s}ᶜ :=
    Subgroup.subset_closure ⟨s', fun h' ↦ h (Set.mem_singleton_iff.mp h').symm, rfl⟩
  have heq := hs.1 (a₁ := ⟨cs.simple s', hmem⟩) (a₂ := 1)
    (by exact QuotientGroup.eq.mpr (Set.toFinite _))
  have h1 : cs.simple s' = 1 := congrArg Subtype.val heq
  have hl := cs.length_simple s'
  rw [h1, cs.length_one] at hl
  exact absurd hl (by decide)

/-- For a finite Coxeter group of rank `1`, `S_min = S`. Catches `W_{\{s\}}` in place of
`W_{S - {s}}` (`W_{\{s\}} = \{1, s\}` does not inject into the point `W/T`).
Catalogue: rt-def-special-vertices-affine-coxeter-graph. -/
theorem specialVertices_eq_univ_of_finite [Finite W] [Subsingleton B] :
    cs.specialVertices = Set.univ := by
  ext s
  simp only [Set.mem_univ, iff_true]
  have hempty : ({s}ᶜ : Set B) = ∅ := by
    ext t
    simp only [Subsingleton.elim t s, Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false,
      Set.mem_empty_iff_false]
  have hbot : cs.parabolicSubgroup {s}ᶜ = ⊥ := by
    simp only [parabolicSubgroup, hempty, Set.image_empty, Subgroup.closure_empty]
  have key : ∀ x ∈ cs.parabolicSubgroup {s}ᶜ, x = 1 := by
    rw [hbot]
    exact fun x hx ↦ Subgroup.mem_bot.mp hx
  refine ⟨fun a a' _ ↦ ?_, fun q ↦ ?_⟩
  · exact Subtype.ext ((key _ a.2).trans (key _ a'.2).symm)
  · obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨1, by exact QuotientGroup.eq.mpr (Set.toFinite _)⟩

end CoxeterSystem

namespace CoxeterSystem

open DihedralGroup

variable {W : Type*} [Group W] {M : CoxeterMatrix (Fin 2)} (cs : CoxeterSystem M W)

/-- In `Ã₁` (`m_{sr} = ∞`) a simple reflection has an infinite conjugacy class, so it is not in
`T`: its conjugates by the powers of `s₀ s₁` map, under the lift `W → DihedralGroup 0`, to
pairwise distinct reflections. Catches `T = W`.
Catalogue: rt-def-translation-subgroup-affine-weyl-group. -/
theorem simple_not_mem_fcCenter_of_eq_zero (hM : M 0 1 = 0) (i : Fin 2) :
    cs.simple i ∉ Subgroup.fcCenter W := by
  have hf : M.IsLiftable fun j : Fin 2 ↦ sr ((j : ℕ) : ZMod 0) := by
    intro j j'
    by_cases hjj : j = j'
    · subst hjj
      rw [M.diagonal, pow_one, sr_mul_self]
    · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : (j = 0 ∧ j' = 1) ∨ (j = 1 ∧ j' = 0) := by
        revert j j'; decide
      · rw [hM, pow_zero]
      · rw [M.symmetric 1 0, hM, pow_zero]
  have hs : ∀ j, cs.lift ⟨_, hf⟩ (cs.simple j) = sr ((j : ℕ) : ZMod 0) :=
    cs.lift_apply_simple hf
  have hc : cs.lift ⟨_, hf⟩ (cs.simple 0 * cs.simple 1) = r 1 := by
    rw [map_mul, hs, hs, sr_mul_sr]
    rfl
  intro h
  refine Set.infinite_of_injective_forall_mem (α := ℕ)
    (f := fun k ↦ (cs.simple 0 * cs.simple 1) ^ k * cs.simple i *
      ((cs.simple 0 * cs.simple 1) ^ k)⁻¹) ?_ (fun k ↦ isConj_iff.mpr ⟨_, rfl⟩) h
  intro a a' haa
  have := congrArg (cs.lift ⟨_, hf⟩) haa
  simp only [map_mul, map_inv, map_pow, hc, hs, r_one_pow, inv_r, r_mul_sr, sr_mul_r,
    sr.injEq] at this
  change ((i : ℕ) : ℤ) - (a : ℤ) + -(a : ℤ) = ((i : ℕ) : ℤ) - (a' : ℤ) + -(a' : ℤ) at this
  omega

/-- In rank `2` the product `st` of the two simple reflections has conjugacy class within
`{st, ts}`, so it lies in `T`. Catches `T` = the centre (`st ≠ ts` for `m_{st} ≥ 3`).
Catalogue: rt-def-translation-subgroup-affine-weyl-group. -/
theorem simple_mul_simple_mem_fcCenter_of_ne (j k : Fin 2) (h : j ≠ k) :
    cs.simple j * cs.simple k ∈ Subgroup.fcCenter W := by
  have hl : ∀ l : Fin 2, l = j ∨ l = k := by revert j k; decide
  have key : ∀ g : W, g * (cs.simple j * cs.simple k) * g⁻¹ = cs.simple j * cs.simple k ∨
      g * (cs.simple j * cs.simple k) * g⁻¹ = cs.simple k * cs.simple j := by
    intro g
    induction g using cs.simple_induction_left with
    | one => left; group
    | mul_simple_left g l ih =>
      rw [mul_inv_rev, inv_simple, show ∀ x : W, cs.simple l * g * x * (g⁻¹ * cs.simple l) =
        cs.simple l * (g * x * g⁻¹) * cs.simple l from fun x ↦ by group]
      rcases ih with ih | ih <;> rw [ih] <;> rcases hl l with rfl | rfl
      all_goals
        first
        | (left; simp only [← mul_assoc, simple_mul_simple_self, one_mul,
            simple_mul_simple_cancel_right]; done)
        | (right; simp only [← mul_assoc, simple_mul_simple_self, one_mul,
            simple_mul_simple_cancel_right])
  show {x | IsConj (cs.simple j * cs.simple k) x}.Finite
  refine ((Set.finite_singleton (cs.simple k * cs.simple j)).insert
    (cs.simple j * cs.simple k)).subset ?_
  rintro x hx
  obtain ⟨g, rfl⟩ := isConj_iff.mp hx
  exact key g

/-- In rank `2`, `T` and `sT` cover `W` for each simple reflection `s`. -/
theorem mem_or_simple_mul_mem_fcCenter (k : Fin 2) (w : W) :
    w ∈ Subgroup.fcCenter W ∨ cs.simple k * w ∈ Subgroup.fcCenter W := by
  induction w using cs.simple_induction_left with
  | one => exact Or.inl (Subgroup.one_mem _)
  | mul_simple_left w j ih =>
    by_cases hjk : j = k
    · subst hjk
      rw [← mul_assoc, simple_mul_simple_self, one_mul]
      exact ih.symm
    · rcases ih with ih | ih
      · right
        rw [← mul_assoc]
        exact Subgroup.mul_mem _ (cs.simple_mul_simple_mem_fcCenter_of_ne k j (Ne.symm hjk)) ih
      · left
        rw [← one_mul w, ← simple_mul_simple_self cs k, mul_assoc, ← mul_assoc (cs.simple j)]
        exact Subgroup.mul_mem _ (cs.simple_mul_simple_mem_fcCenter_of_ne j k hjk) ih

/-- In rank `2`, `W_{S - {s}} = {1, s'}` for the other simple reflection `s'`. -/
theorem mem_parabolicSubgroup_compl_singleton {s s' : Fin 2} (hs : s' ≠ s) {x : W}
    (hx : x ∈ cs.parabolicSubgroup {s}ᶜ) : x = 1 ∨ x = cs.simple s' := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    have : y = s' := by revert y s s'; decide
    exact Or.inr (this ▸ rfl)
  | one => exact Or.inl rfl
  | mul x y _ _ hx hy =>
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (simple_mul_simple_self cs s')
  | inv x _ hx =>
    rcases hx with rfl | rfl
    · exact Or.inl inv_one
    · exact Or.inr (cs.inv_simple s')

/-- For `Ã₁` (`m_{sr} = ∞`), where `T` is proper, `S_min = S`. Catches a wrong `T`: with `T = W`
the quotient `W/T` is a point and no `W_{S - {s}} = {1, s'}` maps bijectively onto it.
Catalogue: rt-def-special-vertices-affine-coxeter-graph. -/
theorem specialVertices_eq_univ_of_eq_zero (hM : M 0 1 = 0) :
    cs.specialVertices = Set.univ := by
  refine Set.eq_univ_of_forall fun s ↦ ?_
  obtain ⟨s', hs'⟩ : ∃ s', s' ≠ s := ⟨s + 1, by revert s; decide⟩
  have ht := cs.simple_not_mem_fcCenter_of_eq_zero hM s'
  have hmem : cs.simple s' ∈ cs.parabolicSubgroup {s}ᶜ := Subgroup.subset_closure ⟨s', hs', rfl⟩
  refine ⟨fun a a' h ↦ ?_, fun q ↦ ?_⟩
  · have h' := QuotientGroup.eq.mp h
    apply Subtype.ext
    rcases cs.mem_parabolicSubgroup_compl_singleton hs' a.2 with ha | ha <;>
      rcases cs.mem_parabolicSubgroup_compl_singleton hs' a'.2 with ha' | ha' <;>
      rw [ha, ha'] at h' ⊢
    · rw [inv_one, one_mul] at h'
      exact absurd h' ht
    · rw [mul_one] at h'
      exact absurd (inv_mem_iff.mp h') ht
  · obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
    rcases cs.mem_or_simple_mul_mem_fcCenter s' w with hw | hw
    · exact ⟨1, QuotientGroup.eq.mpr (by rwa [OneMemClass.coe_one, inv_one, one_mul])⟩
    · exact ⟨⟨_, hmem⟩, QuotientGroup.eq.mpr (by rwa [inv_simple])⟩

end CoxeterSystem

namespace Representation

variable {k W V : Type*} [CommSemiring k] [Monoid W] [AddCommMonoid V] [Module k V]
  (ρ : Representation k W V)

/-- `Gr(e)` is the diagonal of `V × V`. Catches a carrier other than the points
`(xλ, λ)` (e.g. `V × {0}` or `{(λ, 0)}`).
Catalogue: rt-not-graph-gr-gr-elements-group-acting-representation. -/
theorem twistedGraph_one : ρ.twistedGraph 1 = {p | p.1 = p.2} := by
  ext ⟨a, b⟩
  simp only [twistedGraph, map_one, Module.End.one_apply, Set.mem_ofPred_eq, Prod.mk.injEq]
  exact ⟨fun ⟨l, hl, hl'⟩ ↦ hl.trans hl'.symm, fun h ↦ ⟨b, h, rfl⟩⟩

/-- `Gr(∅) = ∅`. Catches the intersection `⋂_{x ∈ A} Gr(x)` in place of the union
(`⋂ ∅ = V × V`).
Catalogue: rt-not-graph-gr-gr-elements-group-acting-representation. -/
theorem twistedGraphUnion_empty : ρ.twistedGraphUnion ∅ = ∅ := by
  simp only [twistedGraphUnion, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]

/-- `Gr({x}) = Gr(x)`. Catches a union that ignores its index (e.g. `⋃_{x ∈ A} Gr(e)`, whose value
at `{2}` for `ℚˣ` acting on `ℚ` is the diagonal, not `Gr(2)`).
Catalogue: rt-not-graph-gr-gr-elements-group-acting-representation. -/
theorem twistedGraphUnion_singleton (x : W) : ρ.twistedGraphUnion {x} = ρ.twistedGraph x := by
  simp only [twistedGraphUnion, Finset.mem_singleton, Set.iUnion_iUnion_eq_left]

/-- For `ℚˣ` acting on `ℚ` by multiplication, `(2, 1) = (2 · 1, 1) ∈ Gr(2)`. Catches the
unswapped graph `{(λ, xλ)}`.
Catalogue: rt-not-graph-gr-gr-elements-group-acting-representation. -/
theorem two_one_mem_twistedGraph :
    ((2 : ℚ), (1 : ℚ)) ∈ (ofDistribMulAction ℚ ℚˣ ℚ).twistedGraph (Units.mk0 2 two_ne_zero) :=
  ⟨1, by simp only [ofDistribMulAction_apply_apply, Units.smul_def, Units.val_mk0, smul_eq_mul,
    mul_one]⟩

/-- Non-instance: for `ℚˣ` acting on `ℚ` by multiplication, `(1, 2) ∉ Gr(2)`. Catches the
unswapped graph `{(λ, xλ)}`.
Catalogue: rt-not-graph-gr-gr-elements-group-acting-representation. -/
theorem one_two_not_mem_twistedGraph :
    ((1 : ℚ), (2 : ℚ)) ∉ (ofDistribMulAction ℚ ℚˣ ℚ).twistedGraph (Units.mk0 2 two_ne_zero) := by
  rintro ⟨l, hl⟩
  simp only [ofDistribMulAction_apply_apply, Units.smul_def, Units.val_mk0, smul_eq_mul,
    Prod.mk.injEq] at hl
  obtain ⟨h1, rfl⟩ := hl
  norm_num at h1

/-- Agreement with Mathlib: `Gr(x)` is `LinearMap.graph (ρ x)` with the factors swapped. Catches
the unswapped graph.
Catalogue: rt-not-graph-gr-gr-elements-group-acting-representation. -/
theorem twistedGraph_eq_image_swap_graph (x : W) :
    ρ.twistedGraph x = Prod.swap '' (LinearMap.graph (ρ x) : Set (V × V)) := by
  ext p
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨(l, ρ x l), (LinearMap.mem_graph_iff _ _).2 rfl, by rw [hl]; rfl⟩
  · rintro ⟨q, hg, hs⟩
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff] at hg
    exact ⟨q.1, by rw [← hs, Prod.swap, hg]⟩

end Representation
