import Canon.AlgebraicGeometry.FarguesFontaine.Basic.Sanity

universe u
open CategoryTheory Limits Opposite
open scoped Pointwise
namespace FarguesFontaine
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] {ϖ : O}

/-- `Y.interval` only sees the part of `I` in `(0, ∞)`: `Y_{I ∩ (0,∞)} = Y_I` for every `I ⊆ ℝ`
(as `α > 0`), so inputs not inside `(0, ∞)` give no open set beyond those of subsets of `(0, ∞)`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-not-notation-y-i-for-an-interval-i-0. -/
theorem Y.interval_inter_Ioi_zero (I : Set ℝ) :
    Y.interval p ϖ (I ∩ Set.Ioi 0) = Y.interval p ϖ I := by
  refine TopologicalSpace.Opens.ext ?_
  show interior (Y.radius ⁻¹' (I ∩ Set.Ioi 0)) = interior (Y.radius ⁻¹' I)
  rw [Set.preimage_inter]
  exact congrArg interior (Set.inter_eq_left.2 fun x _ => Y.radius_pos x)

/-- For an interval `I ⊆ ℝ`, `Y.interval p ϖ I` equals `Y_J` for an interval `J ⊂ (0, ∞)`
(in the proof `J = I ∩ (0, ∞)`), which is the source's input.
Here `Y.interval` is the interior of `α⁻¹(J)`. So on intervals the more general declaration
recovers only the source's `Y_J`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-not-notation-y-i-for-an-interval-i-0. -/
theorem Y.interval_eq_of_ordConnected {I : Set ℝ} (hI : I.OrdConnected) :
    ∃ J : Set ℝ, J.OrdConnected ∧ J ⊆ Set.Ioi 0 ∧ Y.interval p ϖ I = Y.interval p ϖ J :=
  ⟨I ∩ Set.Ioi 0, hI.inter Set.ordConnected_Ioi, Set.inter_subset_right,
    (Y.interval_inter_Ioi_zero I).symm⟩

/-- Probe outside the source's inputs: for `I ⊆ (-∞, 0]` (for `I ≠ ∅`, no subset of `(0, ∞)`),
`Y_I = ∅`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-not-notation-y-i-for-an-interval-i-0. -/
theorem Y.interval_eq_bot_of_subset_Iic_zero {I : Set ℝ} (h : I ⊆ Set.Iic 0) :
    Y.interval p ϖ I = ⊥ := by
  have hI : I ∩ Set.Ioi 0 = ∅ :=
    Set.subset_empty_iff.1 fun t ht => absurd (show (0 : ℝ) < t from ht.2) (not_lt.2 (h ht.1))
  rw [← Y.interval_inter_Ioi_zero, hI, Y.interval_empty]

/-- Probe outside the source's inputs, on any `I ⊆ ℝ`, an interval or not: `φ` pulls `Y_I` into
`Y_{I/p}` (`α(φ x) = p α(x)`), so the wider `Y.interval` still follows the Frobenius on radii.
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-not-notation-y-i-for-an-interval-i-0. -/
theorem Y.frobenius_preimage_interval_subset [CharP O p] (I : Set ℝ) :
    Y.frobenius ⁻¹' (Y.interval p ϖ I : Set (Y p ϖ)) ⊆
      Y.interval p ϖ ((fun t : ℝ => (p : ℝ) * t) ⁻¹' I) := by
  refine interior_maximal ?_ ((Y.interval p ϖ I).isOpen.preimage Y.continuous_frobenius)
  intro x hx
  show (p : ℝ) * x.radius ∈ I
  rw [← Y.radius_frobenius]
  exact interior_subset (s := Y.radius ⁻¹' I) (show Y.frobenius x ∈ interior _ from hx)

/-- Probe on a non-interval `I = (0, 1] ∪ [2, ∞) ⊂ (0, ∞)`: `Y_I` contains `Y_(0,1] ∪ Y_[2,∞)`.
See more: caraiani-scholze-generic-part, §3.2, unnumbered.
Catalogue: nt-not-notation-y-i-for-an-interval-i-0. -/
theorem Y.interval_union_le :
    Y.interval p ϖ (Set.Ioc 0 1) ⊔ Y.interval p ϖ (Set.Ici 2) ≤
      Y.interval p ϖ (Set.Ioc 0 1 ∪ Set.Ici 2) :=
  sup_le (Y.interval_mono Set.subset_union_left) (Y.interval_mono Set.subset_union_right)

end FarguesFontaine

namespace FarguesFontaine
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] {ϖ : O}
local notation "𝔹" => Localization.Away ((p : WittVector p O) * WittVector.teichmuller p ϖ)

/-- For `0 < r`, as in the source's `[s, r] ⊂ (0, ∞)`, `R_F^{[s,r],+}` holds the
`a`-th power of `p/[ϖ^{1/r}]`: some `g` with `[ϖ]ᵇ g = pᵃ`, where `a/b = r` exactly.
See more: caraiani-scholze-generic-part, Proposition 3.2.1, unnumbered ring construction.
Catalogue: nt-con-period-ring-r-f-s-r. -/
theorem intervalRingPlus.exists_r_of_pos (s : ℚ) {r : ℚ} (hr : 0 < r) :
    ∃ a b : ℕ, 0 < b ∧ (a : ℚ) / b = r ∧ ∃ g : intervalRingPlus p ϖ s r,
      intervalRingPlus.ι p ϖ s r (WittVector.teichmuller p ϖ) ^ b * g =
        (p : intervalRingPlus p ϖ s r) ^ a := by
  refine ⟨r.num.toNat, r.den, r.den_pos, ?_, intervalRingPlus.exists_r s r⟩
  have h : (r.num.toNat : ℤ) = r.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hr.le)
  rw [show (r.num.toNat : ℚ) = r.num by exact_mod_cast h]
  exact Rat.num_div_den r

/-- For `0 < s`, as in the source's `[s, r] ⊂ (0, ∞)`, `R_F^{[s,r],+}` holds the
`d`-th power of `[ϖ^{1/s}]/p`: some `h` with `pᵈ h = [ϖ]ᶜ`, where `d/c = s` exactly.
See more: caraiani-scholze-generic-part, Proposition 3.2.1, unnumbered ring construction.
Catalogue: nt-con-period-ring-r-f-s-r. -/
theorem intervalRingPlus.exists_s_of_pos {s : ℚ} (hs : 0 < s) (r : ℚ) :
    ∃ c d : ℕ, 0 < c ∧ (d : ℚ) / c = s ∧ ∃ h : intervalRingPlus p ϖ s r,
      (p : intervalRingPlus p ϖ s r) ^ d * h =
        intervalRingPlus.ι p ϖ s r (WittVector.teichmuller p ϖ) ^ c := by
  refine ⟨s.den, s.num.toNat, s.den_pos, ?_, intervalRingPlus.exists_s s r⟩
  have h : (s.num.toNat : ℤ) = s.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hs.le)
  rw [show (s.num.toNat : ℚ) = s.num by exact_mod_cast h]
  exact Rat.num_div_den s

/-- For `R_F^{[s,r]} = R_F^{[s,r],+}[1/p]`: for `0 < s` and `0 < r`, as in the source, it
holds `pᵃ/[ϖ]ᵇ` (`a/b = r`) and `[ϖ]ᶜ/pᵈ` (`d/c = s`), the powers of `p/[ϖ^{1/r}]`, `[ϖ^{1/s}]/p`.
See more: caraiani-scholze-generic-part, Proposition 3.2.1, unnumbered ring construction.
Catalogue: nt-con-period-ring-r-f-s-r. -/
theorem intervalRing.exists_of_pos {s r : ℚ} (hs : 0 < s) (hr : 0 < r) :
    ∃ a b c d : ℕ, 0 < b ∧ 0 < c ∧ (a : ℚ) / b = r ∧ (d : ℚ) / c = s ∧
      ∃ g h : intervalRing p ϖ s r,
        algebraMap (intervalRingPlus p ϖ s r) (intervalRing p ϖ s r)
            (intervalRingPlus.ι p ϖ s r (WittVector.teichmuller p ϖ)) ^ b * g =
          (p : intervalRing p ϖ s r) ^ a ∧
        (p : intervalRing p ϖ s r) ^ d * h =
          algebraMap (intervalRingPlus p ϖ s r) (intervalRing p ϖ s r)
            (intervalRingPlus.ι p ϖ s r (WittVector.teichmuller p ϖ)) ^ c := by
  have H1 := intervalRingPlus.exists_r_of_pos (p := p) (ϖ := ϖ) s hr
  have H2 := intervalRingPlus.exists_s_of_pos (p := p) (ϖ := ϖ) hs r
  obtain ⟨a, b, hb, hab, g, hg⟩ := H1
  obtain ⟨c, d, hc, hcd, h, hh⟩ := H2
  have key : ∀ f : intervalRingPlus p ϖ s r →+* intervalRing p ϖ s r,
      f (p : intervalRingPlus p ϖ s r) = (p : intervalRing p ϖ s r) →
      ∃ g' h' : intervalRing p ϖ s r,
        f (intervalRingPlus.ι p ϖ s r (WittVector.teichmuller p ϖ)) ^ b * g' =
          (p : intervalRing p ϖ s r) ^ a ∧
        (p : intervalRing p ϖ s r) ^ d * h' =
          f (intervalRingPlus.ι p ϖ s r (WittVector.teichmuller p ϖ)) ^ c := fun f hp =>
    ⟨f g, f h, by simpa only [map_mul, map_pow, hp] using congrArg f hg,
      by simpa only [map_mul, map_pow, hp] using congrArg f hh⟩
  exact ⟨a, b, c, d, hb, hc, hab, hcd, key _ (map_natCast _ p)⟩

/-- Outside the source's range of inputs: for `r ≤ 0`, `[ϖ]` is a unit in `R_F^{[s,r],+}`
(`[ϖ]ᵇ g = p⁰ = 1` for some `b > 0` and `g`). Informally, this is the ring of the region
`|[ϖ]| ≥ 1`, which misses `Y_(0,∞)`.
See more: caraiani-scholze-generic-part, Proposition 3.2.1, unnumbered ring construction.
Catalogue: nt-con-period-ring-r-f-s-r. -/
theorem intervalRingPlus.isUnit_teichmuller_of_nonpos (s : ℚ) {r : ℚ} (hr : r ≤ 0) :
    IsUnit (intervalRingPlus.ι p ϖ s r (WittVector.teichmuller p ϖ)) := by
  obtain ⟨g, hg⟩ := intervalRingPlus.exists_r (p := p) (ϖ := ϖ) s r
  rw [Int.toNat_eq_zero.2 (Rat.num_nonpos.2 hr), pow_zero] at hg
  exact (isUnit_pow_iff r.den_pos.ne').1 (isUnit_iff_exists_inv.2 ⟨_, hg⟩)

/-- For `s ≤ 0` `intervalRingPre` is that for `s = 0`, as its second generator `[ϖ]ᶜ/p⁰` lies in
`W(O)`.
See more: caraiani-scholze-generic-part, Proposition 3.2.1, unnumbered ring construction.
Catalogue: nt-con-period-ring-r-f-s-r. -/
theorem intervalRingPre_eq_of_nonpos {s : ℚ} (hs : s ≤ 0) (r : ℚ) :
    intervalRingPre p ϖ s r = intervalRingPre p ϖ 0 r := by
  have key : ∀ (x : 𝔹) (w : WittVector p O), Algebra.adjoin (WittVector p O)
      {x, algebraMap _ 𝔹 w} = Algebra.adjoin (WittVector p O) {x} := fun x w =>
    le_antisymm (Algebra.adjoin_le (Set.insert_subset_iff.2 ⟨Algebra.subset_adjoin rfl,
      Set.singleton_subset_iff.2 (Subalgebra.algebraMap_mem _ w)⟩))
      (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)))
  unfold intervalRingPre
  rw [Int.toNat_eq_zero.2 (Rat.num_nonpos.2 hs)]
  simp only [Rat.num_zero, Rat.den_zero, Int.toNat_zero, pow_zero, mul_one]
  rw [key, key]

/-- Outside the source's range of inputs: for `s ≤ 0`, `R_F^{[s,r],+}` is the ring for `s = 0`
(informally, the bound `|[ϖ]| ≤ |p|^s` imposes no condition).
See more: caraiani-scholze-generic-part, Proposition 3.2.1, unnumbered ring construction.
Catalogue: nt-con-period-ring-r-f-s-r. -/
theorem intervalRingPlus.eq_of_nonpos_left {s : ℚ} (hs : s ≤ 0) (r : ℚ) :
    intervalRingPlus p ϖ s r = intervalRingPlus p ϖ 0 r :=
  congrArg (fun S : Subalgebra (WittVector p O) 𝔹 =>
    PeriodSheaf.CompletedPlus (integralClosure S (Localization.Away (p : S))) p)
    (intervalRingPre_eq_of_nonpos hs r)

/-- Probe outside the source's inputs: for `s ≤ 0`, `R_F^{[s,r]}` is the ring for `s = 0`.
See more: caraiani-scholze-generic-part, Proposition 3.2.1, unnumbered ring construction.
Catalogue: nt-con-period-ring-r-f-s-r. -/
theorem intervalRing.eq_of_nonpos_left {s : ℚ} (hs : s ≤ 0) (r : ℚ) :
    intervalRing p ϖ s r = intervalRing p ϖ 0 r :=
  congrArg (fun S : Subalgebra (WittVector p O) 𝔹 =>
    PeriodSheaf.Completed (integralClosure S (Localization.Away (p : S))) p)
    (intervalRingPre_eq_of_nonpos hs r)

/-- The case `s > r`: `R_F^{[2,1],+} = 0`. The identity `p · (p/[ϖ]) · ([ϖ]/p²) = 1` makes `p`
a unit, so the `p`-adic completion vanishes. Informally, this is the ring of the empty `Y_[2,1]`.
See more: caraiani-scholze-generic-part, Proposition 3.2.1, unnumbered ring construction.
Catalogue: nt-con-period-ring-r-f-s-r. -/
theorem intervalRingPlus.subsingleton_two_one : Subsingleton (intervalRingPlus p ϖ 2 1) := by
  let S := intervalRingPre p ϖ 2 1
  let g : S := ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let h : S := ⟨_, Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)⟩
  have hu := IsLocalization.Away.mul_invSelf (S := 𝔹)
    ((p : WittVector p O) * WittVector.teichmuller p ϖ)
  rw [map_mul, map_natCast] at hu
  have hS : (p : S) * (g * h) = 1 := by
    apply Subtype.ext
    show (p : 𝔹) * ((algebraMap _ _ ((p : WittVector p O) ^ ((1 : ℚ).num.toNat + (1 : ℚ).den)) *
      IsLocalization.Away.invSelf _ ^ (1 : ℚ).den) * (algebraMap _ _
        (WittVector.teichmuller p ϖ ^ ((2 : ℚ).den + (2 : ℚ).num.toNat)) *
          IsLocalization.Away.invSelf _ ^ (2 : ℚ).num.toNat)) = 1
    rw [show (1 : ℚ).num.toNat = 1 from rfl, show (1 : ℚ).den = 1 from rfl,
      show (2 : ℚ).num.toNat = 2 from rfl, show (2 : ℚ).den = 1 from rfl,
      map_pow, map_pow, map_natCast]
    set u := IsLocalization.Away.invSelf (S := 𝔹)
      ((p : WittVector p O) * WittVector.teichmuller p ϖ)
    set t := algebraMap (WittVector p O) 𝔹 (WittVector.teichmuller p ϖ)
    linear_combination (((p : 𝔹) * t * u) ^ 2 + (p : 𝔹) * t * u + 1) * hu
  have hunit : IsUnit (p : intervalClosure p ϖ 2 1) := by
    simpa only [map_natCast] using
      (isUnit_iff_exists_inv.2 ⟨_, hS⟩).map (algebraMap S (intervalClosure p ϖ 2 1))
  have htop : Ideal.span {(p : intervalClosure p ϖ 2 1)} = ⊤ :=
    Ideal.span_singleton_eq_top.2 hunit
  show Subsingleton (AdicCompletion (Ideal.span {(p : intervalClosure p ϖ 2 1)})
    (intervalClosure p ϖ 2 1))
  rw [htop]
  refine ⟨fun a b => AdicCompletion.ext fun n =>
    @Subsingleton.elim _ (Submodule.Quotient.subsingleton_iff.2 (eq_top_iff.2 fun x _ => ?_)) _ _⟩
  have h1 : (1 : intervalClosure p ϖ 2 1) ∈ (⊤ : Ideal (intervalClosure p ϖ 2 1)) ^ n := by
    rw [Ideal.top_pow]; exact Submodule.mem_top
  simpa only [one_smul] using Submodule.smul_mem_smul h1 (Submodule.mem_top (x := x))

/-- The case `s > r`: `R_F^{[2,1]} = 0`. Informally, this is the ring of the empty `Y_[2,1]`.
See more: caraiani-scholze-generic-part, Proposition 3.2.1, unnumbered ring construction.
Catalogue: nt-con-period-ring-r-f-s-r. -/
theorem intervalRing.subsingleton_two_one : Subsingleton (intervalRing p ϖ 2 1) := by
  have := intervalRingPlus.subsingleton_two_one (p := p) (ϖ := ϖ)
  let f := algebraMap (intervalRingPlus p ϖ 2 1) (intervalRing p ϖ 2 1)
  have e : f 0 = f 1 := congrArg f (Subsingleton.elim _ _)
  exact subsingleton_of_zero_eq_one ((map_zero f).symm.trans (e.trans (map_one f)))

end FarguesFontaine
