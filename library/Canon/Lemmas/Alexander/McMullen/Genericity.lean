/-
From breadths of generic specialisations to the spread of a Laurent polynomial in every
direction.
-/
import Canon.Lemmas.Alexander.McMullen.RationalSplitting
import Mathlib.Analysis.Seminorm
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Generic classes and homogeneity

Let `H` be free abelian of rank at least two, `f ∈ ℤ[H]`, and `N` a subadditive homogeneous
function of the classes `φ : H → ℤ`.  If the breadth of `f` specialised along every primitive
class off finitely many hyperplanes is at most `N φ` plus a constant, then `φ h - φ h' ≤ N φ` for
all classes `φ` and all exponents `h`, `h'` of `f`: the constant disappears along `k φ + η`, whose
divisibility stays bounded.  A seminorm that dominates the spread on integral classes dominates
it on real ones.

* `Alexander.McMullen.exists_hom_forall_ne_zero`: generic classes exist.
* `Alexander.McMullen.sub_le_breadth_specialize`: generic specialisation keeps the spread.
* `Alexander.McMullen.sub_le_of_forall_primitive`: the integral inequality without the constant.
* `Alexander.McMullen.sub_le_seminorm`: the passage to real classes.
-/

open LaurentPolynomial

namespace Alexander.McMullen

variable {H : Type*} [AddCommGroup H]

/-- A class that is injective on the exponents of `f` specialises `f` without loss of spread. -/
theorem sub_le_breadth_specialize (φ : H →+ ℤ) (f : AddMonoidAlgebra ℤ H)
    (hinj : Set.InjOn φ f.coeff.support) {h h' : H} (hh : h ∈ f.coeff.support)
    (hh' : h' ∈ f.coeff.support) :
    ((φ h - φ h').toNat : WithBot ℕ) ≤ breadth (specialize φ f) := by
  have hcoeff : ∀ x ∈ f.coeff.support, (specialize φ f).coeff (φ x) ≠ 0 := fun x hx => by
    rw [specialize, RingHom.comp_apply, AddMonoidAlgebra.coeff_mapRingHom,
      AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.coeff_mapDomain,
      Finsupp.mapDomain_apply' _ f.coeff (Set.Subset.refl _) hinj hx]
    simpa using Finsupp.mem_support_iff.1 hx
  have h0 : specialize φ f ≠ 0 := fun h0 => hcoeff h hh (by simp [h0])
  obtain ⟨r, s, -, -, -, hall, hb⟩ := exists_extremes_breadth h0
  have h1 := hall _ (hcoeff h hh)
  have h2 := hall _ (hcoeff h' hh')
  rw [hb]
  refine WithBot.coe_le_coe.2 ?_
  change (φ h - φ h').toNat ≤ (s - r).toNat
  omega

variable [Module.Free ℤ H] [Module.Finite ℤ H]

/-- Finitely many nonzero elements of a free abelian group of finite rank are missed by the
kernel of some integral class. -/
theorem exists_hom_forall_ne_zero (Ω : Finset H) (h0 : (0 : H) ∉ Ω) :
    ∃ η : H →+ ℤ, ∀ w ∈ Ω, η w ≠ 0 := by
  let b := Module.finBasis ℤ H
  let P : H → Polynomial ℤ := fun w =>
    ∑ i : Fin (Module.finrank ℤ H), Polynomial.monomial (i : ℕ) (b.repr w i)
  have hP : ∀ w ∈ Ω, P w ≠ 0 := fun w hw hPw => by
    refine (ne_of_mem_of_not_mem hw h0) (b.repr.injective ?_)
    rw [map_zero]
    refine Finsupp.ext fun i => ?_
    have h := congrArg (fun q : Polynomial ℤ => q.coeff i) hPw
    simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using h
  obtain ⟨M, hM⟩ : ∃ M : ℤ, (∏ w ∈ Ω, P w).eval M ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact (Finset.prod_ne_zero_iff.2 hP) (Polynomial.funext fun r => by simp [hcon r])
  rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff] at hM
  refine ⟨(∑ i : Fin (Module.finrank ℤ H), (M ^ (i : ℕ)) • b.coord i).toAddMonoidHom,
    fun w hw => ?_⟩
  have h := hM w hw
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial] at h
  simpa [mul_comm] using h

/-- **Homogeneity removes the constant.**  In rank at least two, if the breadth of `f` along
every primitive class off the hyperplanes of `Ω` is at most `N` plus a constant, then `N` bounds
the spread of `f` along every integral class. -/
theorem sub_le_of_forall_primitive (hH : 2 ≤ Module.finrank ℤ H) (f : AddMonoidAlgebra ℤ H)
    (N : (H →+ ℤ) → ℝ) (hadd : ∀ a b, N (a + b) ≤ N a + N b)
    (hsmul : ∀ (k : ℕ) a, N (k • a) = k * N a) (C : ℝ) (Ω : Finset H) (hΩ : (0 : H) ∉ Ω)
    (hb : ∀ φ : H →+ ℤ, Function.Surjective φ → (∀ w ∈ Ω, φ w ≠ 0) →
      ∃ d : ℕ, breadth (specialize φ f) ≤ (d : WithBot ℕ) ∧ (d : ℝ) ≤ N φ + C)
    (φ : H →+ ℤ) {h h' : H} (hh : h ∈ f.coeff.support) (hh' : h' ∈ f.coeff.support) :
    ((φ h - φ h' : ℤ) : ℝ) ≤ N φ := by
  classical
  -- a nonzero element of the kernel of `φ`
  obtain ⟨w₀, hw₀, hφw₀⟩ : ∃ w : H, w ≠ 0 ∧ φ w = 0 := by
    by_contra hcon
    push Not at hcon
    have hinj : Function.Injective φ.toIntLinearMap := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro w hw
      by_contra hw0
      exact hcon w hw0 hw
    have h1 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_self] at h1
    omega
  let Ω' : Finset H := Ω ∪
    ((f.coeff.support ×ˢ f.coeff.support).image fun x => x.1 - x.2).erase 0
  have hΩ' : (0 : H) ∉ Ω' := by simp [Ω', hΩ]
  obtain ⟨η, hη⟩ := exists_hom_forall_ne_zero (insert w₀ Ω') (by
    rw [Finset.mem_insert]
    exact not_or_intro hw₀.symm hΩ')
  set e := |η w₀| with he
  set R : ℝ := N η + (e : ℝ) * |C| + |((η h - η h' : ℤ) : ℝ)| with hR
  by_contra hlt
  push Not at hlt
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (R / (((φ h - φ h' : ℤ) : ℝ) - N φ))
  set k : ℕ := k₁ + (∑ w ∈ Ω', |η w|).toNat + 1 with hk
  set χ : H →+ ℤ := k • φ + η with hχ
  have hχapp : ∀ w, χ w = (k : ℤ) * φ w + η w := fun w => by simp [hχ]
  have hχne : ∀ w ∈ Ω', χ w ≠ 0 := fun w hw hz => by
    have h1 : |η w| ≤ ∑ w ∈ Ω', |η w| := Finset.single_le_sum (fun i _ => abs_nonneg (η i)) hw
    have h2 : |η w| < (k : ℤ) := by
      rw [hk]
      push_cast
      omega
    rw [hχapp] at hz
    rcases eq_or_ne (φ w) 0 with h3 | h3
    · rw [h3, mul_zero, zero_add] at hz
      exact hη w (Finset.mem_insert_of_mem hw) hz
    · have h4 : |η w| = (k : ℤ) * |φ w| := by
        rw [show η w = -((k : ℤ) * φ w) by omega, abs_neg, abs_mul, Nat.abs_cast]
      have h5 : 1 ≤ |φ w| := Int.one_le_abs h3
      nlinarith
  have hχw₀ : χ w₀ = η w₀ := by rw [hχapp, hφw₀, mul_zero, zero_add]
  -- the primitive class under `χ`
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic χ.range
  have hdvd : ∀ w, g ∣ χ w := fun w => by
    have h1 : χ w ∈ χ.range := ⟨w, rfl⟩
    rw [hg, AddSubgroup.mem_closure_singleton] at h1
    obtain ⟨n, hn⟩ := h1
    exact ⟨n, by rw [← hn, smul_eq_mul, mul_comm]⟩
  obtain ⟨wg, hwg⟩ : ∃ w, χ w = g := by
    have h1 : g ∈ χ.range := by
      rw [hg]
      exact AddSubgroup.subset_closure rfl
    exact h1
  have hg0 : g ≠ 0 := fun h0 => by
    obtain ⟨a, ha⟩ := hdvd w₀
    rw [h0, zero_mul, hχw₀] at ha
    exact hη w₀ (Finset.mem_insert_self _ _) ha
  set G : ℕ := g.natAbs with hG
  have hG0 : (G : ℤ) ≠ 0 := by omega
  have hGdvd : ∀ w, (G : ℤ) ∣ χ w := fun w => Int.natAbs_dvd.2 (hdvd w)
  let p : H →+ ℤ :=
    AddMonoidHom.mk' (fun w => χ w / G) fun a b => by
      rw [map_add, Int.add_ediv_of_dvd_left (hGdvd a)]
  have hp : ∀ w, (G : ℤ) * p w = χ w := fun w => Int.mul_ediv_cancel' (hGdvd w)
  have hχp : χ = G • p := by
    ext w
    rw [show (G • p) w = G • p w from rfl, nsmul_eq_mul, hp]
  have hpone : p wg = 1 ∨ p wg = -1 := by
    have h1 : (G : ℤ) * p wg = g := (hp wg).trans hwg
    rcases Int.natAbs_eq g with h2 | h2 <;> rw [← hG] at h2
    · exact Or.inl (mul_left_cancel₀ hG0 (by rw [h1, mul_one]; exact h2))
    · exact Or.inr (mul_left_cancel₀ hG0 (by rw [h1, mul_neg, mul_one]; exact h2))
  have hpsurj : Function.Surjective p := fun a => by
    rcases hpone with h1 | h1
    · exact ⟨a • wg, by simp [h1]⟩
    · exact ⟨(-a) • wg, by simp [h1]⟩
  have hpne : ∀ w ∈ Ω', p w ≠ 0 := fun w hw hz => hχne w hw (by rw [← hp, hz, mul_zero])
  have hinj : Set.InjOn p f.coeff.support := fun a ha b hb hab => by
    by_contra hne
    refine hpne (a - b) (Finset.mem_union_right _ (Finset.mem_erase.2 ⟨sub_ne_zero.2 hne,
      Finset.mem_image.2 ⟨(a, b), Finset.mem_product.2 ⟨ha, hb⟩, rfl⟩⟩)) ?_
    rw [map_sub, hab, sub_self]
  obtain ⟨d, hd, hdN⟩ := hb p hpsurj fun w hw => hpne w (Finset.mem_union_left _ hw)
  have hspread : ((p h - p h' : ℤ) : ℝ) ≤ d := by
    have h1 := WithBot.coe_le_coe.1 ((sub_le_breadth_specialize p f hinj hh hh').trans hd)
    have h2 : p h - p h' ≤ ((p h - p h').toNat : ℤ) := Int.self_le_toNat _
    have h3 : p h - p h' ≤ (d : ℤ) := by
      refine h2.trans ?_
      exact_mod_cast h1
    exact_mod_cast h3
  have hGle : (G : ℝ) ≤ e := by
    have h1 : (G : ℤ) ∣ e := by
      rw [he, dvd_abs, ← hχw₀]
      exact hGdvd w₀
    have h2 : 0 < e := abs_pos.2 (hη w₀ (Finset.mem_insert_self _ _))
    exact_mod_cast Int.le_of_dvd h2 h1
  have hNχ : N χ ≤ k * N φ + N η := by
    refine (hadd _ _).trans (le_of_eq ?_)
    rw [hsmul]
  rw [hχp, hsmul] at hNχ
  have hmain : (k : ℝ) * ((φ h - φ h' : ℤ) : ℝ) + ((η h - η h' : ℤ) : ℝ) ≤
      k * N φ + N η + (e : ℝ) * |C| := by
    have h1 : (k : ℝ) * ((φ h - φ h' : ℤ) : ℝ) + ((η h - η h' : ℤ) : ℝ) =
        (G : ℝ) * ((p h - p h' : ℤ) : ℝ) := by
      have h2 : ((G : ℤ) * (p h - p h') : ℤ) = (k : ℤ) * (φ h - φ h') + (η h - η h') := by
        rw [mul_sub, hp, hp, hχapp, hχapp]
        ring
      exact_mod_cast h2.symm
    rw [h1]
    have h3 : (G : ℝ) * ((p h - p h' : ℤ) : ℝ) ≤ (G : ℝ) * (N p + C) :=
      mul_le_mul_of_nonneg_left (hspread.trans hdN) (Nat.cast_nonneg G)
    have h4 : (G : ℝ) * C ≤ (e : ℝ) * |C| :=
      (mul_le_mul_of_nonneg_left (le_abs_self C) (Nat.cast_nonneg G)).trans
        (mul_le_mul_of_nonneg_right hGle (abs_nonneg C))
    linarith
  have hlarge : R < (k : ℝ) * (((φ h - φ h' : ℤ) : ℝ) - N φ) := by
    have h1 : (k₁ : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast (show k₁ ≤ k by omega)
    rw [← div_lt_iff₀ (sub_pos.2 hlt)]
    exact hk₁.trans_le h1
  have := neg_abs_le ((η h - η h' : ℤ) : ℝ)
  linarith

/-- **Real classes.**  A seminorm that bounds `φ h - φ h'` on the integral classes bounds
`v h - v h'` on the real ones. -/
theorem sub_le_seminorm (q : Seminorm ℝ (H →+ ℝ)) {h h' : H}
    (hq : ∀ φ : H →+ ℤ, ((φ h - φ h' : ℤ) : ℝ) ≤ q ((Int.castAddHom ℝ).comp φ)) (v : H →+ ℝ) :
    v h - v h' ≤ q v := by
  let b := Module.finBasis ℤ H
  let c : Fin (Module.finrank ℤ H) → (H →+ ℝ) := fun i =>
    (Int.castAddHom ℝ).comp (b.coord i).toAddMonoidHom
  have hc : ∀ i w, c i w = (b.repr w i : ℝ) := fun i w => rfl
  have hv : v = ∑ i, v (b i) • c i := by
    ext w
    conv_lhs => rw [← b.sum_repr w, map_sum]
    simp only [AddMonoidHom.finsetSum_apply, map_zsmul, zsmul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => by
      rw [show (v (b i) • c i) w = v (b i) * c i w from rfl, hc, mul_comm]
  set R : ℝ := ∑ i, (q (c i) + |c i h - c i h'|) with hR
  by_contra hlt
  push Not at hlt
  obtain ⟨M, hM⟩ := exists_nat_gt (R / (v h - v h' - q v))
  let φ : H →+ ℤ := (∑ i, ⌊(M : ℝ) * v (b i)⌋ • b.coord i).toAddMonoidHom
  set δ : Fin (Module.finrank ℤ H) → ℝ :=
    fun i => (⌊(M : ℝ) * v (b i)⌋ : ℝ) - (M : ℝ) * v (b i) with hδ
  have hφ : (Int.castAddHom ℝ).comp φ = (M : ℝ) • v + ∑ i, δ i • c i := by
    conv_rhs => rw [hv, Finset.smul_sum]
    ext w
    rw [AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply,
      ← Finset.sum_add_distrib]
    simp only [φ, AddMonoidHom.coe_comp, Int.coe_castAddHom, Function.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
      Module.Basis.coord_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = (M : ℝ) * (v (b i) * c i w) + δ i * c i w
    rw [hc, hδ]
    ring
  have hδ1 : ∀ i, |δ i| ≤ 1 := fun i => by
    rw [hδ, abs_le]
    have h1 := Int.floor_le ((M : ℝ) * v (b i))
    have h2 := Int.lt_floor_add_one ((M : ℝ) * v (b i))
    constructor <;> linarith
  have hqφ : q ((Int.castAddHom ℝ).comp φ) ≤ M * q v + ∑ i, q (c i) := by
    rw [hφ]
    refine (map_add_le_add q _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [map_smul_eq_mul, Real.norm_natCast]
    · refine (Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q)
        _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [map_smul_eq_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (hδ1 i) (apply_nonneg q _)).trans_eq (one_mul _)
  have hspread : (M : ℝ) * (v h - v h') - ∑ i, |c i h - c i h'| ≤ ((φ h - φ h' : ℤ) : ℝ) := by
    have happ : ∀ w, (φ w : ℝ) = (M : ℝ) * v w + ∑ i, δ i * c i w := fun w => by
      have h1 := DFunLike.congr_fun hφ w
      rw [AddMonoidHom.add_apply, AddMonoidHom.finsetSum_apply] at h1
      exact h1
    have h3 : -(∑ i, |c i h - c i h'|) ≤ ∑ i, δ i * (c i h - c i h') := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun i _ => (neg_le_neg ?_).trans (neg_abs_le _)
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hδ1 i) (abs_nonneg _)).trans_eq (one_mul _)
    simp only [mul_sub, Finset.sum_sub_distrib] at h3
    push_cast
    rw [happ, happ, mul_sub]
    linarith
  have hM' : R < (M : ℝ) * (v h - v h' - q v) := by
    rwa [← div_lt_iff₀ (sub_pos.2 hlt)]
  have h4 := hq φ
  rw [hR, Finset.sum_add_distrib] at hM'
  nlinarith

end Alexander.McMullen
