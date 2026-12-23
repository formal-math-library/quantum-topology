/-
The parity of the generators of a bigraded complex with symmetric homology.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Symmetric bigraded homology and integral gradings

In a finite bigraded complex over the field with two elements the number of generators of an
Alexander grading has the parity of the total of the homology in that grading.  So if the totals
at `s` and `-s` agree and the number of all generators is odd, some generator has grading zero;
when the gradings differ by integers they are then integers.

## Main results

* `FloerAnalysis.Surgery.ncard_eq_finsum_finrank_bigradedHomology_add`: the count in one grading.
* `FloerAnalysis.Surgery.comp_self_eq_zero_of_levels`: the entries between one level.
* `FloerAnalysis.Surgery.exists_int_eq_of_odd_card`: integrality.
-/

open HeegaardFloer Module

noncomputable section

namespace FloerAnalysis.Surgery

variable {G : Type*} [Finite G] {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {M : G → ℤ}
  {A : G → Fin 1 → ℚ} (hsq : δ ∘ₗ δ = 0)
  (hdeg : ∀ x y, δ (Finsupp.single x 1) y ≠ 0 → M y = M x - 1 ∧ A y = A x)

/-- If a differential does not raise a level, its entries between generators of one level square
to zero. -/
theorem comp_self_eq_zero_of_levels {δ₀ δ₁ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    {α : Type*} [PartialOrder α] [DecidableEq α] {lev : G → α} (h : δ₀ ∘ₗ δ₀ = 0)
    (happly : ∀ x y, δ₁ (Finsupp.single x 1) y =
      if lev x = lev y then δ₀ (Finsupp.single x 1) y else 0)
    (hmono : ∀ x y, δ₀ (Finsupp.single x 1) y ≠ 0 → lev y ≤ lev x) : δ₁ ∘ₗ δ₁ = 0 := by
  classical
  have := Fintype.ofFinite G
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  have hexp : ∀ f : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2), ∀ v,
      f v y = ∑ u, v u * f (Finsupp.single u 1) y := fun f v => by
    conv_lhs => rw [← Finsupp.univ_sum_single v, map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finsupp.smul_single_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  change δ₁ (δ₁ (Finsupp.single x 1)) y = 0
  rw [hexp δ₁]
  by_cases hxy : lev x = lev y
  · rw [show (0 : ZMod 2) = δ₀ (δ₀ (Finsupp.single x 1)) y by
      rw [← LinearMap.comp_apply δ₀ δ₀, h]; rfl, hexp δ₀]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [happly, happly]
    by_cases hu : lev x = lev u
    · rw [if_pos hu, if_pos (hu.symm.trans hxy)]
    · rw [if_neg hu, zero_mul]
      by_contra hne
      exact hu (le_antisymm (hxy.trans_le (hmono _ _ fun h0 => hne (by rw [h0, mul_zero])))
        (hmono _ _ fun h0 => hne (by rw [h0, zero_mul])))
  · refine Finset.sum_eq_zero fun u _ => ?_
    rw [happly, happly]
    by_cases hu : lev x = lev u
    · rw [if_neg fun h0 => hxy (hu.trans h0), mul_zero]
    · rw [if_neg hu, zero_mul]

include hdeg in
omit [Finite G] in
/-- The differential carries each bigraded piece to the one of degree one less. -/
theorem map_bigradedPiece_le (e : ℤ) (s : Fin 1 → ℚ) :
    (bigradedPiece M A (e + 1) s).map δ ≤ bigradedPiece M A e s := by
  rw [bigradedPiece, Finsupp.supported_eq_span_single, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine (Finsupp.mem_supported _ _).2 fun y hy => ?_
  obtain ⟨hM, hA⟩ := hdeg x y (Finsupp.mem_support_iff.1 hy)
  exact ⟨by have := hx.1; omega, hA.trans hx.2⟩

omit [Finite G] in
/-- The dimension of a bigraded piece. -/
theorem finrank_bigradedPiece [Fintype G] (e : ℤ) (s : Fin 1 → ℚ) :
    finrank (ZMod 2) (bigradedPiece M A e s) = {x | M x = e ∧ A x = s}.ncard := by
  classical
  rw [bigradedPiece, (Finsupp.supportedEquivFinsupp _).finrank_eq, finrank_finsupp_self,
    Set.fintypeCard_eq_ncard]

include hsq hdeg in
/-- The generators of one grading: the homology and twice the boundaries. -/
theorem ncard_eq_finsum_finrank_bigradedHomology_add (s : Fin 1 → ℚ) :
    ∃ k : ℕ, {x | A x = s}.ncard =
      ∑ᶠ e : ℤ, finrank (ZMod 2) (bigradedHomology δ M A e s) + 2 * k := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have := Fintype.ofFinite G
  set P : ℤ → Submodule (ZMod 2) (G →₀ ZMod 2) := fun e => bigradedPiece M A e s
  set r : ℤ → ℕ := fun e => finrank (ZMod 2) ((P (e + 1)).map δ)
  set n : ℤ → ℕ := fun e => {x | M x = e ∧ A x = s}.ncard
  set h : ℤ → ℕ := fun e => finrank (ZMod 2) (bigradedHomology δ M A e s)
  have hkey : ∀ e, n (e + 1) = h (e + 1) + r e + r (e + 1) := fun e => by
    have hle : (P (e + 1 + 1)).map δ ≤ P (e + 1) ⊓ LinearMap.ker δ :=
      le_inf (map_bigradedPiece_le hdeg _ _) ((LinearMap.map_le_range).trans
        (LinearMap.range_le_ker_iff.2 hsq))
    have hq : h (e + 1) + r (e + 1) =
        finrank (ZMod 2) ↥(P (e + 1) ⊓ LinearMap.ker δ) :=
      (congrArg (_ + ·) (Submodule.comapSubtypeEquivOfLe hle).finrank_eq.symm).trans
        (Submodule.finrank_quotient_add_finrank _)
    have hn := LinearMap.finrank_range_add_finrank_ker (K := ZMod 2) (V := ↥(P (e + 1)))
      (V₂ := G →₀ ZMod 2) (δ.domRestrict (P (e + 1)))
    rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
      (Submodule.equivMapOfInjective _ (P (e + 1)).injective_subtype _).finrank_eq,
      Submodule.map_comap_subtype, finrank_bigradedPiece] at hn
    change r e + _ = n (e + 1) at hn
    omega
  -- everything lives in finitely many degrees
  set S : Finset ℤ := Finset.univ.image M
  have hzero : ∀ e, e ∉ S → n e = 0 := fun e he => by
    refine (Set.ncard_eq_zero (Set.toFinite _)).2 (Set.eq_empty_of_forall_notMem fun x hx => ?_)
    exact he (Finset.mem_image.2 ⟨x, Finset.mem_univ _, hx.1⟩)
  have hfn : (Function.support n).Finite :=
    S.finite_toSet.subset fun e he => by_contra fun h => he (hzero e h)
  have hfh : (Function.support h).Finite := hfn.subset fun e he hne => he (by
    have := hkey (e - 1)
    rw [sub_add_cancel] at this
    omega)
  have hfr : (Function.support r).Finite := hfn.subset fun e he hne => he (by
    have := hkey (e - 1)
    rw [sub_add_cancel] at this
    omega)
  have hfr' : (Function.support fun e => r (e - 1)).Finite :=
    hfr.preimage (f := fun e : ℤ => e - 1) (fun a _ b _ hab => sub_left_injective hab)
  refine ⟨∑ᶠ e, r e, ?_⟩
  calc {x | A x = s}.ncard = ∑ᶠ e, n e := by
        rw [finsum_eq_sum_of_support_subset n (s := S) fun e he => by_contra fun h =>
          he (hzero e h),
          Set.ncard_eq_toFinset_card', Finset.card_eq_sum_card_fiberwise (f := M) (t := S)
            fun x _ => Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [show n e = _ from Set.ncard_eq_toFinset_card' _]
        congr 1
        ext x
        simp [and_comm]
    _ = ∑ᶠ e, (h e + (r (e - 1) + r e)) := finsum_congr fun e => by
        have := hkey (e - 1)
        rw [sub_add_cancel] at this
        omega
    _ = _ := by
        rw [finsum_add_distrib hfh ((hfr'.union hfr).subset (Function.support_add _ _)),
          finsum_add_distrib hfr' hfr,
          show (∑ᶠ e, r (e - 1)) = ∑ᶠ e, r e from finsum_comp_equiv (Equiv.subRight (1 : ℤ)),
          two_mul]

include hsq hdeg in
/-- **Symmetric gradings of an odd complex are integral.**  If the gradings differ by integers,
the totals of the homology at `s` and `-s` agree and the number of generators is odd, then every
grading is an integer. -/
theorem exists_int_eq_of_odd_card (hint : ∀ x y, ∃ n : ℤ, A x 0 - A y 0 = n)
    (hsym : ∀ s : ℚ, ∑ᶠ e : ℤ, finrank (ZMod 2) (bigradedHomology δ M A e fun _ => -s) =
      ∑ᶠ e : ℤ, finrank (ZMod 2) (bigradedHomology δ M A e fun _ => s))
    (hodd : Odd (Nat.card G)) (x : G) : ∃ n : ℤ, A x 0 = n := by
  classical
  have := Fintype.ofFinite G
  let f : ℚ → ZMod 2 := fun s => ({y | A y 0 = s}.ncard : ZMod 2)
  have hf : ∀ s, f (-s) = f s := fun s => by
    have heq : ∀ t : ℚ, {y | A y 0 = t} = {y | A y = fun _ : Fin 1 => t} := fun t => by
      ext y
      exact ⟨fun h => funext fun j => by rw [Subsingleton.elim j 0]; exact h, fun h => congrFun h 0⟩
    obtain ⟨k, hk⟩ := ncard_eq_finsum_finrank_bigradedHomology_add hsq hdeg fun _ => s
    obtain ⟨k', hk'⟩ := ncard_eq_finsum_finrank_bigradedHomology_add hsq hdeg fun _ => -s
    simp only [f, heq, hk, hk', hsym s, Nat.cast_add, Nat.cast_mul]
    rw [show ((2 : ℕ) : ZMod 2) = 0 from by decide, zero_mul, zero_mul]
  -- the values, with zero and the negatives
  let S : Finset ℚ :=
    insert 0 (Finset.univ.image (fun y => A y 0) ∪ Finset.univ.image fun y => -A y 0)
  have hnegS : ∀ s ∈ S, -s ∈ S := fun s hs => by
    simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and] at hs ⊢
    rcases hs with rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl neg_zero
    · exact Or.inr (Or.inr ⟨y, rfl⟩)
    · exact Or.inr (Or.inl ⟨y, (neg_neg _).symm⟩)
  have hsum : (Nat.card G : ZMod 2) = ∑ s ∈ S, f s := by
    simp only [f]
    rw [← Nat.cast_sum, Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := fun y => A y 0) (t := S) fun y _ => by simp [S]]
    refine congrArg _ (Finset.sum_congr rfl fun s _ => ?_)
    rw [Set.ncard_eq_toFinset_card']
    congr 1
    ext y
    simp
  have h0 : ∑ s ∈ S.erase 0, f s = 0 := Finset.sum_involution (fun s _ => -s)
    (fun s _ => by rw [hf]; exact CharTwo.add_self_eq_zero _)
    (fun s hs _ h => (Finset.mem_erase.1 hs).1 (neg_eq_self.1 h))
    (fun s hs => Finset.mem_erase.2
      ⟨neg_ne_zero.2 (Finset.mem_erase.1 hs).1, hnegS s (Finset.mem_erase.1 hs).2⟩)
    fun s _ => neg_neg s
  rw [← Finset.add_sum_erase S f (Finset.mem_insert_self 0 _), h0, add_zero,
    hodd.natCast_zmod_two] at hsum
  obtain ⟨y, hy⟩ : ∃ y, A y 0 = 0 := by
    by_contra hne
    refine one_ne_zero (hsum.trans ?_)
    simp only [f]
    rw [Set.eq_empty_of_forall_notMem (s := {y | A y 0 = 0}) fun y hy => hne ⟨y, hy⟩,
      Set.ncard_empty, Nat.cast_zero]
  obtain ⟨n, hn⟩ := hint x y
  exact ⟨n, by rwa [hy, sub_zero] at hn⟩

end FloerAnalysis.Surgery

end
