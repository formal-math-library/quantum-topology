/-
The hat homology of a filtered complex with homology is not zero.
-/
import Canon.Grid.Filtered
import Canon.Lemmas.ComparisonTheorems.LinkGrading.Contraction
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws
import Mathlib.Algebra.Field.ZMod

/-!
# The hat homology does not vanish

Let a free complex over `F₂[U_1, …, U_k]` on finitely many bigraded generators be filtered, and let
the hat differential consist of the entries of constant coefficient between generators of one
multi-grading.  If the hat homology vanishes in every bidegree, then every cycle of the complex is
a boundary.  So the hat homology of a diagram of a link in the three-sphere, where the homology of
`CF⁻` has a top class, is not zero.

## Main results

* `ComparisonTheorems.LinkGrading.exists_finrank_bigradedHomology_ne_zero`
-/

open HeegaardFloer MvPolynomial

namespace ComparisonTheorems.LinkGrading

variable {Γ : Type*} {k r : ℕ}

/-- If the hat homology vanishes in every bidegree, a differential that lowers the grading by one
and keeps the multi-grading is exact. -/
theorem ker_le_range_of_finrank_bigradedHomology [Finite Γ] {M : Γ → ℤ} {A : Γ → Fin r → ℚ}
    {δ : (Γ →₀ ZMod 2) →ₗ[ZMod 2] (Γ →₀ ZMod 2)}
    (hδ : ∀ x y, δ (Finsupp.single x 1) y ≠ 0 → M y + 1 = M x ∧ A y = A x)
    (h : ∀ e s, Module.finrank (ZMod 2) (bigradedHomology δ M A e s) = 0) :
    LinearMap.ker δ ≤ LinearMap.range δ := by
  classical
  have := Fintype.ofFinite Γ
  intro v hv
  -- the part of bidegree `p` is a boundary
  have hpart : ∀ p : ℤ × (Fin r → ℚ),
      v.filter (fun x => (M x, A x) = p) ∈ LinearMap.range δ := fun p => by
    set u := v.filter fun x => (M x, A x) = p with hu
    have hu' : ∀ x, u x = if (M x, A x) = p then v x else 0 := fun x => Finsupp.filter_apply _ _ _
    have hpiece : u ∈ bigradedPiece M A p.1 p.2 := (Finsupp.mem_supported _ _).2 fun x hx => by
      have hx' := Finsupp.mem_support_iff.1 hx
      rw [hu'] at hx'
      have h1 := (ite_ne_right_iff.1 hx').1
      exact ⟨congrArg Prod.fst h1, congrArg Prod.snd h1⟩
    have hδu : δ u = 0 := Finsupp.ext fun y => by
      rw [Finsupp.zero_apply, apply_eq_sum_single]
      by_cases hp : (M y + 1, A y) = p
      · rw [← Finsupp.zero_apply (M := ZMod 2) (a := y), ← LinearMap.mem_ker.1 hv,
          apply_eq_sum_single δ v]
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : δ (Finsupp.single z 1) y = 0
        · rw [hz, mul_zero, mul_zero]
        · obtain ⟨h1, h2⟩ := hδ z y hz
          rw [hu', if_pos (by rw [← hp, h1, h2])]
      · refine Finset.sum_eq_zero fun z _ => ?_
        by_contra h0
        have h1 := left_ne_zero_of_mul h0
        rw [hu'] at h1
        obtain ⟨h2, h3⟩ := hδ z y (right_ne_zero_of_mul h0)
        exact hp (by rw [h2, h3, (ite_ne_right_iff.1 h1).1])
    have hfin : Module.Finite (ZMod 2) (bigradedHomology δ M A p.1 p.2) :=
      Module.Finite.of_surjective
        (Submodule.mkQ _ : ↥(bigradedPiece M A p.1 p.2 ⊓ LinearMap.ker δ) →ₗ[ZMod 2]
          bigradedHomology δ M A p.1 p.2) (Submodule.mkQ_surjective _)
    have hsub : Subsingleton (bigradedHomology δ M A p.1 p.2) :=
      Module.finrank_zero_iff.1 (h p.1 p.2)
    have hmem := (Submodule.Quotient.subsingleton_iff.1 hsub).ge
      (Submodule.mem_top (x := (⟨u, hpiece, hδu⟩ :
        ↥(bigradedPiece M A p.1 p.2 ⊓ LinearMap.ker δ))))
    obtain ⟨b, -, hb⟩ := hmem
    exact ⟨b, hb⟩
  have hsum : v = ∑ p ∈ Finset.univ.image (fun x => (M x, A x)),
      v.filter fun x => (M x, A x) = p := by
    ext y
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (M y, A y)]
    · rw [Finsupp.filter_apply, if_pos rfl]
    · exact fun p _ hp => by rw [Finsupp.filter_apply, if_neg hp.symm]
    · exact fun hp => absurd (Finset.mem_image_of_mem _ (Finset.mem_univ y)) hp
  rw [hsum]
  exact Submodule.sum_mem _ fun p _ => hpart p

variable {comp : Fin k → Fin r} {M : Γ → ℤ} {A : Γ → Fin r → ℚ}
  {δ : (Γ →₀ MvPolynomial (Fin k) (ZMod 2)) →ₗ[MvPolynomial (Fin k) (ZMod 2)]
    (Γ →₀ MvPolynomial (Fin k) (ZMod 2))}
  (hY : Grid.IsFilteredComplex (fun i : Fin k => Pi.single (comp i) (1 : ℚ)) (maslovPiece M)
    (alexanderLevel comp A) δ)

include hY in
/-- The monomials of an entry of a filtered complex are bounded by the gradings. -/
theorem grading_of_coeff_ne_zero {x y : Γ} {m : Fin k →₀ ℕ}
    (h : coeff m (δ (Finsupp.single x 1) y) ≠ 0) :
    M y - 2 * ∑ i, (m i : ℤ) = M x - 1 ∧
      ∀ j, A y j - ∑ i ∈ Finset.univ.filter (fun i => comp i = j), (m i : ℚ) ≤ A x j := by
  classical
  have hx : ∀ z, ∀ n ∈ ((Finsupp.single x (1 : MvPolynomial (Fin k) (ZMod 2))) z).support,
      z = x ∧ n = 0 := fun z n hn => by
    rw [Finsupp.single_apply] at hn
    split_ifs at hn with hz
    · exact ⟨hz.symm, by simpa using hn⟩
    · simp at hn
  exact ⟨FloerAnalysis.MinusLaws.mem_maslovPiece_iff.1 (hY.d_mem_grade (M x) (Finsupp.single x 1)
      (FloerAnalysis.MinusLaws.mem_maslovPiece_iff.2 fun z n hn => by
        obtain ⟨rfl, rfl⟩ := hx z n hn; simp)) y m (mem_support_iff.2 h),
    FloerAnalysis.MinusLaws.mem_alexanderLevel_iff.1 (hY.d_mem_level (A x) (Finsupp.single x 1)
      (FloerAnalysis.MinusLaws.mem_alexanderLevel_iff.2 fun z n hn j => by
        obtain ⟨rfl, rfl⟩ := hx z n hn; simp)) y m (mem_support_iff.2 h)⟩

variable {δ₀ : (Γ →₀ ZMod 2) →ₗ[ZMod 2] (Γ →₀ ZMod 2)}
  (hhat : ∀ x y, δ₀ (Finsupp.single x 1) y =
    if A x = A y then constantCoeff (δ (Finsupp.single x 1) y) else 0)

include hY hhat in
/-- **The hat differential** squares to zero. -/
theorem hat_comp_hat [Finite Γ] : δ₀ ∘ₗ δ₀ = 0 := by
  classical
  have := Fintype.ofFinite Γ
  have hle : ∀ x y, constantCoeff (δ (Finsupp.single x 1) y) ≠ 0 → A y ≤ A x := fun x y h j => by
    simpa using (grading_of_coeff_ne_zero hY (m := 0) h).2 j
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun z => ?_)
  change δ₀ (δ₀ (Finsupp.single x 1)) z = 0
  rw [apply_eq_sum_single]
  by_cases hxz : A x = A z
  · have h0 := congrArg constantCoeff
      (DFunLike.congr_fun (LinearMap.congr_fun hY.d_comp_d (Finsupp.single x 1)) z)
    change constantCoeff (δ (δ (Finsupp.single x 1)) z) = constantCoeff 0 at h0
    rw [apply_eq_sum_single, map_zero, map_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, hhat, hhat]
    by_cases hxy : A x = A y
    · rw [if_pos hxy, if_pos (hxy.symm.trans hxz)]
    · rw [if_neg hxy, zero_mul]
      by_contra hne
      exact hxy (le_antisymm (hxz.trans_le (hle y z (right_ne_zero_of_mul (Ne.symm hne))))
        (hle x y (left_ne_zero_of_mul (Ne.symm hne))))
  · refine Finset.sum_eq_zero fun y _ => ?_
    rw [hhat, hhat]
    by_cases hxy : A x = A y
    · rw [if_neg fun hyz => hxz (hxy.trans hyz), mul_zero]
    · rw [if_neg hxy, zero_mul]

include hY hhat in
/-- **The hat homology does not vanish** when some cycle of the complex is no boundary. -/
theorem exists_finrank_bigradedHomology_ne_zero [Finite Γ]
    (hne : ∃ c, δ c = 0 ∧ c ∉ LinearMap.range δ) :
    ∃ e s, Module.finrank (ZMod 2) (bigradedHomology δ₀ M A e s) ≠ 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra! h0
  obtain ⟨c, hc, hnc⟩ := hne
  have hδ₀ : ∀ x y, δ₀ (Finsupp.single x 1) y ≠ 0 → M y + 1 = M x ∧ A y = A x := fun x y h => by
    rw [hhat] at h
    obtain ⟨h1, h2⟩ := ite_ne_right_iff.1 h
    have h3 := (grading_of_coeff_ne_zero hY (m := 0) h2).1
    simp at h3
    exact ⟨by omega, h1.symm⟩
  refine hnc (ker_le_range_of_leadingPart (fun x => ∑ j, A x j - M x) hY.d_comp_d
    (hat_comp_hat hY hhat) (ker_le_range_of_finrank_bigradedHomology hδ₀ h0) (fun x y h => ?_)
    (fun x y h => ?_) hc)
  · obtain ⟨h1, h2⟩ := hδ₀ x y h
    rw [h2, ← h1]
    push_cast
    ring
  · obtain ⟨m, hm⟩ : ∃ m, coeff m (δ (Finsupp.single x 1) y) ≠
        if 0 = m then δ₀ (Finsupp.single x 1) y else 0 := by
      by_contra! hall
      exact h (MvPolynomial.ext _ _ fun m => by rw [hall m, algebraMap_eq, coeff_C])
    rcases eq_or_ne 0 m with rfl | hm0
    · rw [if_pos rfl, hhat] at hm
      by_cases hxy : A x = A y
      · exact absurd (if_pos hxy).symm hm
      rw [if_neg hxy] at hm
      obtain ⟨h1, h2⟩ := grading_of_coeff_ne_zero hY hm
      simp only [Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, Finset.sum_const_zero, mul_zero,
        sub_zero] at h1 h2
      have h3 : ∑ j, A y j < ∑ j, A x j := by
        obtain ⟨j, hj⟩ := Function.ne_iff.1 hxy
        exact Finset.sum_lt_sum (fun j _ => h2 j)
          ⟨j, Finset.mem_univ j, lt_of_le_of_ne (h2 j) (Ne.symm hj)⟩
      rw [h1]
      push_cast
      linarith
    · rw [if_neg hm0] at hm
      obtain ⟨h1, h2⟩ := grading_of_coeff_ne_zero hY hm
      have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j
      rw [Finset.sum_sub_distrib, Finset.sum_fiberwise] at h3
      have h4 : (0 : ℚ) < ∑ i, (m i : ℚ) := by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hm0.symm
        exact Finset.sum_pos' (fun i _ => Nat.cast_nonneg _)
          ⟨i, Finset.mem_univ i, Nat.cast_pos.2 (Nat.pos_of_ne_zero hi)⟩
      have h5 : (M y : ℚ) - 2 * ∑ i, (m i : ℚ) = M x - 1 := by exact_mod_cast h1
      linarith

end ComparisonTheorems.LinkGrading
