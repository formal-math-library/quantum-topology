import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Invariant.Basic

/-!
# Extensions of henselian local rings are local

If a finite group `G` acts on a domain `B` with ring of invariants a henselian local ring `A`, then
`B` is local.
-/

open IsLocalRing Polynomial

open scoped Pointwise

namespace ComplementaryLemmas.LocalGalois

/-- If a finite group `G` acts on a domain `B` with ring of invariants a henselian local ring `A`,
then `B` is local. -/
theorem isLocalRing_of_isInvariant (A B G : Type*) [CommRing A] [HenselianLocalRing A] [CommRing B]
    [IsDomain B] [Algebra A B] [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] : IsLocalRing B := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hint : Algebra.IsIntegral A B := Algebra.IsInvariant.isIntegral A B G
  have hover : ∀ 𝔭 : Ideal B, 𝔭.IsMaximal → 𝔭.under A = maximalIdeal A := fun 𝔭 h𝔭 =>
    eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal 𝔭)
  obtain ⟨𝔭, h𝔭⟩ := Ideal.exists_maximal B
  refine IsLocalRing.of_unique_max_ideal ⟨𝔭, h𝔭, fun 𝔮 h𝔮 => ?_⟩
  obtain ⟨g₀, hg₀⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G 𝔭 𝔮
    ((hover 𝔭 h𝔭).trans (hover 𝔮 h𝔮).symm)
  by_contra hne
  have hsmul : ∀ g : G, (g • 𝔭).IsMaximal := fun g => by
    have := (inferInstance : 𝔭.IsPrime)
    refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := A) (g • 𝔭) ?_
    show ((g • 𝔭).under A).IsMaximal
    rw [𝔭.under_smul A g, hover 𝔭 h𝔭]
    exact maximalIdeal.isMaximal A
  -- choose `z ≡ 1` modulo `𝔭` and `z ∈ g 𝔭` for all the other conjugates `g 𝔭`
  obtain ⟨z, hz, hz'⟩ : ∃ z : B, 1 - z ∈ 𝔭 ∧ ∀ g : G, g • 𝔭 ≠ 𝔭 → z ∈ g • 𝔭 := by
    have h1 : 𝔭 ⊔ ⨅ g ∈ Finset.univ.filter fun g : G => g • 𝔭 ≠ 𝔭, g • 𝔭 = ⊤ :=
      Ideal.sup_iInf_eq_top fun g hg => h𝔭.coprime_of_ne (hsmul g) (Finset.mem_filter.1 hg).2.symm
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 h1)
    refine ⟨z, by rwa [← hyz, add_sub_cancel_right], fun g hg => ?_⟩
    simp only [Submodule.mem_iInf] at hz
    exact hz g (Finset.mem_filter.2 ⟨Finset.mem_univ g, hg⟩)
  -- the product `w` of its conjugates under the stabiliser of `𝔭` has the same properties
  obtain ⟨w, hw⟩ : ∃ w : B, w = ∏ d : MulAction.stabilizer G 𝔭, d • z := ⟨_, rfl⟩
  have hw1 : ∀ d : G, d • 𝔭 = 𝔭 → d • w = w := fun d hd => by
    rw [hw]
    exact Finset.smul_prod_perm (b := z) (⟨d, hd⟩ : MulAction.stabilizer G 𝔭)
  have hw2 : 1 - w ∈ 𝔭 := by
    rw [← Ideal.Quotient.eq, hw, map_prod, map_one, eq_comm]
    refine Finset.prod_eq_one fun d _ => ?_
    rw [← map_one (Ideal.Quotient.mk 𝔭), eq_comm, Ideal.Quotient.eq]
    have h1 : d.1 • (1 - z) ∈ d.1 • 𝔭 := Ideal.smul_mem_pointwise_smul_iff.2 hz
    rwa [smul_sub, smul_one, d.2] at h1
  have hw3 : ∀ g : G, g • 𝔭 ≠ 𝔭 → w ∈ g • 𝔭 := fun g hg => by
    refine Ideal.mem_of_dvd _ ?_ (hz' g hg)
    rw [hw]
    exact (one_smul (MulAction.stabilizer G 𝔭) z).symm.dvd.trans
      (Finset.dvd_prod_of_mem (fun d : MulAction.stabilizer G 𝔭 => d • z) (Finset.mem_univ 1))
  have hw4 : ∀ g : G, g • 𝔭 ≠ 𝔭 → g • w ∈ 𝔭 := fun g hg => by
    refine Ideal.mem_inv_pointwise_smul_iff.1 (hw3 g⁻¹ fun h => hg ?_)
    rw [← h, smul_inv_smul, h]
  -- the polynomial of `w` has the simple root `1` modulo `𝔭`, hence a root in `A`
  obtain ⟨F, hF, -, hFm⟩ := lifts_and_natDegree_eq_and_monic
    ((lifts_iff_coeff_lifts _).2 fun n => Algebra.IsInvariant.isInvariant (A := A) (G := G) _
      fun g => prodXSubSMul.coeff G B w g n) (prodXSubSMul.monic G B w)
  have hFe : ∀ (f : A[X]) (a : A), algebraMap A B (f.eval a) =
      (f.map (algebraMap A B)).eval (algebraMap A B a) := fun f a => (eval_map_apply _ _).symm
  have hmem : ∀ a : A, algebraMap A B a ∈ 𝔭 → a ∈ maximalIdeal A := fun a ha => by
    rw [← hover 𝔭 h𝔭]
    exact ha
  have hF1 : F.eval 1 ∈ maximalIdeal A := hmem _ (by
    have h1 := sub_dvd_eval_sub 1 w (prodXSubSMul G B w)
    rw [prodXSubSMul.eval, sub_zero] at h1
    rw [hFe, hF, map_one]
    exact Ideal.mem_of_dvd _ h1 hw2)
  have hF2 : IsUnit (F.derivative.eval 1) := by
    by_contra h
    have h1 : algebraMap A B (F.derivative.eval 1) ∈ 𝔭 := by
      have h2 : F.derivative.eval 1 ∈ 𝔭.under A := by
        rw [hover 𝔭 h𝔭]
        exact h
      exact h2
    rw [hFe, ← derivative_map, hF, map_one] at h1
    have h2 := Ideal.sub_mem _ h1
      (Ideal.mem_of_dvd _ (sub_dvd_eval_sub 1 w (derivative (prodXSubSMul G B w))) hw2)
    rw [sub_sub_cancel, prodXSubSMul, ← Finset.mul_prod_erase _ _
      (Finset.mem_univ (QuotientGroup.mk 1 : G ⧸ MulAction.stabilizer G w)), derivative_mul,
      MulAction.ofQuotientStabilizer_mk, one_smul, derivative_X_sub_C, one_mul, eval_add, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod] at h2
    obtain ⟨g, hg, hg'⟩ := Ideal.IsPrime.prod_mem_iff.1 h2
    induction g using QuotientGroup.induction_on with | _ g
    rw [MulAction.ofQuotientStabilizer_mk, eval_sub, eval_X, eval_C] at hg'
    have h3 : g • w ∈ 𝔭 := hw4 g fun h4 => Finset.ne_of_mem_erase hg (QuotientGroup.eq.2
      (by rw [mul_one]; exact inv_mem (MulAction.mem_stabilizer_iff.2 (hw1 g h4))))
    refine h𝔭.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
    have h4 := add_mem hw2 (add_mem hg' h3)
    rwa [sub_add_cancel, sub_add_cancel] at h4
  obtain ⟨a, ha, ha'⟩ := HenselianLocalRing.is_henselian F hFm 1 hF1 hF2
  obtain ⟨g, hg⟩ : ∃ g : G, g • w = algebraMap A B a := by
    have h1 := hFe F a
    rw [ha.eq_zero, map_zero, hF, prodXSubSMul, eval_prod, eq_comm, Finset.prod_eq_zero_iff] at h1
    obtain ⟨g, -, hg⟩ := h1
    induction g using QuotientGroup.induction_on with | _ g
    rw [MulAction.ofQuotientStabilizer_mk, eval_sub, eval_X, eval_C, sub_eq_zero] at hg
    exact ⟨g, hg.symm⟩
  have hwa : w = algebraMap A B a := by
    rw [← inv_smul_smul g w, hg, smul_algebraMap]
  have h1 : algebraMap A B a ∈ 𝔮 := by
    rw [← hwa, hg₀]
    exact hw3 g₀ fun h => hne (hg₀.trans h)
  have h2 : a ∈ maximalIdeal A := by
    rw [← hover 𝔮 h𝔮]
    exact h1
  exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2
    (by simpa using sub_mem h2 ha'))

end ComplementaryLemmas.LocalGalois
