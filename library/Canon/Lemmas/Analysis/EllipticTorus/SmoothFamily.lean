/-
Operators on coefficient families applied to smooth families of test functions.
-/
import Canon.Lemmas.Analysis.EllipticTorus.ModeMap
import Canon.Lemmas.Analysis.EllipticTorus.PseudoLocal

/-!
# Smooth families

An operator of some order, applied to a smooth family of functions supported in one compact
subset of the cube and read as a series, depends smoothly on the parameter and the point: near
a parameter the family is a test function on a cube in all variables, and the result is the sum
over its modes.

## Main results

* `EllipticTorus.IsOfOrder.contDiffOn_family_openCube`: parameters in a cube.
* `EllipticTorus.IsOfOrder.contDiff_family`: any finite number of parameters.
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology

noncomputable section

namespace EllipticTorus

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The character of a mode in two groups of variables. -/
theorem character_elim (q : κ ⊕ ι → ℤ) (s : κ → ℝ) (x : ι → ℝ) :
    character q (Sum.elim s x) = character (q ∘ Sum.inl) s * character (q ∘ Sum.inr) x := by
  simp only [character, ← Complex.exp_add, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Function.comp_apply]
  ring_nf

/-- The weights of the two groups are at most the weight. -/
theorem weight_comp_le (q : κ ⊕ ι → ℤ) :
    weight (q ∘ Sum.inl) ≤ weight q ∧ weight (q ∘ Sum.inr) ≤ weight q := by
  simp only [weight, Fintype.sum_sum_type, Function.comp_apply]
  refine ⟨?_, ?_⟩
  · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (q (Sum.inr i) : ℝ)]
  · linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (q (Sum.inl i) : ℝ)]

variable [DecidableEq ι] {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [CompleteSpace W] {G : ((ι → ℤ) → V) → (ι → ℤ) → W} {d : ℤ}

namespace IsOfOrder

/-- A family with parameters in a cube, as a test function in all variables. -/
theorem contDiffOn_family_openCube (hG : IsOfOrder d G) {f : (κ ⊕ ι → ℝ) → V}
    (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ openCube (κ ⊕ ι)) :
    ContDiffOn ℝ ∞ (fun p : (κ → ℝ) × (ι → ℝ) =>
      fourierSeries (G (coeff fun y => f (Sum.elim p.1 y))) p.2) (openCube κ ×ˢ univ) := by
  classical
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  set F := periodize f
  have hFp : IsPeriodic F := isPeriodic_periodize f
  have hFd : ContDiff ℝ ∞ F := contDiff_periodize hfs hf
  set c := coeff F
  have hc : ∀ r, kerNorm r c ≠ ⊤ := fun r => kerNorm_coeff_ne_top r hFp hFd
  have hsum := summable_norm_of_kerNorm (hc 0)
  let eq : ((κ → ℤ) × (ι → ℤ)) ≃ (κ ⊕ ι → ℤ) := (Equiv.sumArrowEquivProdArrow κ ι ℤ).symm
  let T : (κ ⊕ ι → ℤ) → (κ → ℝ) × (ι → ℝ) → W := fun q p =>
    (character (q ∘ Sum.inl) p.1 • modeMap G (q ∘ Sum.inr) p.2) (c q)
  -- the series in all variables is smooth
  have hM : ∀ q : κ ⊕ ι → ℤ, ContDiff ℝ ∞ fun p : (κ → ℝ) × (ι → ℝ) =>
      character (q ∘ Sum.inl) p.1 • modeMap G (q ∘ Sum.inr) p.2 := fun q =>
    ((contDiff_character _).comp contDiff_fst).smul ((hG.contDiff_modeMap _).comp contDiff_snd)
  choose C hC0 hC using fun j => hG.exists_norm_iteratedFDeriv_character_modeMap_le κ j
  let N : ℕ → ℕ := fun j => j + ((j : ℤ) + Fintype.card ι + d).toNat
  have hT : ∀ j q p, ‖iteratedFDeriv ℝ j (T q) p‖ ≤ C j * (weight q ^ N j * ‖c q‖) := by
    intro j q p
    let L : (V →L[ℂ] W) →L[ℝ] W := (ContinuousLinearMap.apply ℂ W (c q)).restrictScalars ℝ
    have hL : ‖L‖ ≤ ‖c q‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun A => by
      simpa [L, mul_comm] using A.le_opNorm (c q)
    refine (L.norm_iteratedFDeriv_comp_left ((hM q).contDiffAt (x := p))
      (by exact_mod_cast le_top)).trans ?_
    obtain ⟨h1, h2⟩ := weight_comp_le q
    have hk := hC j (q ∘ Sum.inl) (q ∘ Sum.inr) p
    refine (mul_le_mul hL hk (norm_nonneg _) (norm_nonneg _)).trans ?_
    rw [mul_comm, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hC0 j)
    simp only [N]
    rw [pow_add, ← zpow_natCast (weight q) (Int.toNat _)]
    refine mul_le_mul (pow_le_pow_left₀ (weight_pos _).le h1 _) ?_
      (zpow_pos (weight_pos _) _).le (pow_nonneg (weight_pos _).le _)
    refine le_trans (zpow_le_zpow_right₀ (one_le_weight _) (Int.self_le_toNat _)) ?_
    simp only [zpow_natCast]
    exact pow_le_pow_left₀ (weight_pos _).le h2 _
  have hsm : ContDiff ℝ ∞ fun p => ∑' q, T q p :=
    contDiff_tsum (N := (⊤ : ℕ∞)) (v := fun j q => C j * (weight q ^ N j * ‖c q‖))
      (fun q => ((ContinuousLinearMap.apply ℂ W (c q)).restrictScalars ℝ).contDiff.comp (hM q))
      (fun j _ => (summable_weight_pow_mul_norm (hc _)).mul_left _) fun j q p _ => hT j q p
  refine hsm.contDiffOn.congr fun p hp => ?_
  obtain ⟨s, x⟩ := p
  obtain ⟨hs, -⟩ := hp
  dsimp only
  -- the coefficients of a slice
  let b : (ι → ℤ) → V := fun n => ∑' k, character k s • c (eq (k, n))
  have hprod : Summable fun p : (κ → ℤ) × (ι → ℤ) => ‖c (eq p)‖ := eq.summable_iff.2 hsum
  have hswap : Summable fun p : (ι → ℤ) × (κ → ℤ) => ‖c (eq (p.2, p.1))‖ :=
    (Equiv.prodComm (ι → ℤ) (κ → ℤ)).summable_iff.2 hprod
  have hbk : ∀ n, Summable fun k => character k s • c (eq (k, n)) := fun n =>
    Summable.of_norm ((hswap.prod_factor n).congr fun k => by simp [norm_smul, norm_character])
  have hb : kerNorm 0 b ≠ ⊤ := by
    simp only [kerNorm, pow_zero, ENNReal.ofReal_one, one_mul]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum (g := fun n => ∑' k, ‖c (eq (k, n))‖ₑ)
      fun n => enorm_tsum_le_tsum_enorm.trans_eq (tsum_congr fun k => by
        rw [enorm_smul, ← ofReal_norm, norm_character, ENNReal.ofReal_one, one_mul]))
    rw [← ENNReal.tsum_prod]
    simpa only [ofReal_norm] using hswap.tsum_ofReal_ne_top
  have hb' : ∀ x : ι → ℝ, fourierSeries b x = F (Sum.elim s x) := fun x => by
    rw [← tsum_character_smul_coeff hFp hFd.continuous hsum, ← eq.tsum_eq,
      ← (Equiv.prodComm (ι → ℤ) (κ → ℤ)).tsum_eq, Summable.tsum_prod' ?_ fun n => ?_]
    · refine tsum_congr fun n => ?_
      simp only [b]
      rw [← (hbk n).tsum_const_smul]
      refine tsum_congr fun k => ?_
      rw [Equiv.prodComm_apply, Prod.swap_prod_mk, character_elim]
      simp only [eq, Equiv.sumArrowEquivProdArrow, Equiv.coe_fn_symm_mk, Sum.elim_comp_inl,
        Sum.elim_comp_inr, smul_smul]
      rw [mul_comm]
    · exact Summable.of_norm (hswap.congr fun p => by simp [norm_smul, norm_character, c, Prod.swap])
    · exact Summable.of_norm ((hswap.prod_factor n).congr fun p => by
        simp [norm_smul, norm_character, c])
  have hbc : coeff (fun y => f (Sum.elim s y)) = b := by
    rw [← coeff_fourierSeries hb]
    refine coeff_congr ((ae_restrict_mem measurableSet_unitCube).mono fun y hy => ?_)
    dsimp only
    rw [hb' y]
    refine (periodize_of_mem_Icc hfs ?_).symm
    refine ⟨fun i => ?_, fun i => ?_⟩
    · exact i.rec (fun a => (hs a (mem_univ a)).1.le) fun a => (unitCube_subset_Icc hy).1 a
    · exact i.rec (fun a => (hs a (mem_univ a)).2.le) fun a => (unitCube_subset_Icc hy).2 a
  have hslice : ∀ t, sobNorm t b ≠ ⊤ := fun t => by
    rw [← hbc]
    refine sobNorm_coeff_ne_top_of_tsupport t ?_
      (hf.comp (contDiff_pi.2 fun i => i.rec (fun a => contDiff_const)
        fun a => contDiff_apply ℝ ℝ a))
    refine (tsupport_comp_subset_preimage f (continuous_pi fun i => i.rec (fun a => continuous_const)
      fun a => continuous_apply a)).trans fun y hy a _ => ?_
    exact hfs hy (Sum.inr a) (mem_univ _)
  rw [hbc, ← (hG.hasSum_modeMap (hslice _) x).tsum_eq]
  have hterm : ∀ n, modeMap G n x (b n) = ∑' k, T (eq (k, n)) (s, x) := fun n => by
    rw [(modeMap G n x).map_tsum (hbk n)]
    refine tsum_congr fun k => ?_
    simp [T, eq, Equiv.sumArrowEquivProdArrow]
  simp only [hterm]
  have hTs : Summable fun q => T q (s, x) :=
    Summable.of_norm_bounded ((summable_weight_pow_mul_norm (hc _)).mul_left (C 0)) fun q => by
      simpa using hT 0 q (s, x)
  rw [← eq.tsum_eq, ← (Equiv.prodComm (ι → ℤ) (κ → ℤ)).tsum_eq]
  exact (((Equiv.prodComm _ _).summable_iff.2 (eq.summable_iff.2 hTs)).tsum_prod).symm

/-- **Smooth families**: the series of the images of a smooth family supported in a compact
subset of the cube is smooth in parameter and point. -/
theorem contDiff_family (hG : IsOfOrder d G) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {f : P × (ι → ℝ) → V} (hf : ContDiff ℝ ∞ f) {K : Set (ι → ℝ)}
    (hK : IsClosed K) (hKc : K ⊆ openCube ι) (h0 : ∀ t y, y ∉ K → f (t, y) = 0) :
    ContDiff ℝ ∞ fun p : P × (ι → ℝ) => fourierSeries (G (coeff fun y => f (p.1, y))) p.2 := by
  classical
  refine contDiff_iff_contDiffAt.2 fun ⟨t₀, x₀⟩ => ?_
  set m := Module.finrank ℝ P
  let L : P ≃L[ℝ] (Fin m → ℝ) := (Module.finBasis ℝ P).equivFunL
  let z : Fin m → ℝ := fun _ => 1 / 2
  let A : P → Fin m → ℝ := fun t => L (t - t₀) + z
  let B : (Fin m → ℝ) → P := fun s => L.symm (s - z) + t₀
  have hz : z ∈ openCube (Fin m) := fun i _ => by constructor <;> norm_num [z]
  have hcube : IsOpen (openCube (Fin m)) := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo
  obtain ⟨β, hβ, -, hβ1⟩ := exists_isTest_between (isClosed_singleton (x := z)) hcube
    (singleton_subset_iff.2 hz) subset_rfl
  let g : (Fin m ⊕ ι → ℝ) → V := fun w => β (w ∘ Sum.inl) • f (B (w ∘ Sum.inl), w ∘ Sum.inr)
  have hl : ContDiff ℝ ∞ fun w : Fin m ⊕ ι → ℝ => w ∘ Sum.inl :=
    contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ _
  have hr : ContDiff ℝ ∞ fun w : Fin m ⊕ ι → ℝ => w ∘ Sum.inr :=
    contDiff_pi.2 fun _ => contDiff_apply ℝ ℝ _
  have hB : ContDiff ℝ ∞ B := (L.symm.contDiff.comp (contDiff_id.sub contDiff_const)).add
    contDiff_const
  have hg : ContDiff ℝ ∞ g := (hβ.1.comp hl).smul (hf.comp ((hB.comp hl).prodMk hr))
  have hgs : tsupport g ⊆ openCube (Fin m ⊕ ι) := by
    have hcl : IsClosed {w : Fin m ⊕ ι → ℝ | w ∘ Sum.inl ∈ tsupport β ∧ w ∘ Sum.inr ∈ K} :=
      ((isClosed_tsupport β).preimage hl.continuous).inter (hK.preimage hr.continuous)
    refine (closure_minimal (fun w hw => ?_) hcl).trans fun w hw i _ => ?_
    · refine ⟨subset_closure fun h => hw (by simp [g, h]), ?_⟩
      by_contra h
      exact hw (by simp [g, h0 _ _ h])
    · exact i.rec (fun a => hβ.2 hw.1 a (mem_univ a)) fun a => hKc hw.2 a (mem_univ a)
  have hA : ContDiff ℝ ∞ A := (L.contDiff.comp (contDiff_id.sub contDiff_const)).add contDiff_const
  have hA0 : A t₀ = z := by simp [A]
  have hAp : ContDiff ℝ ∞ fun p : P × (ι → ℝ) => (A p.1, p.2) :=
    (hA.comp contDiff_fst).prodMk contDiff_snd
  have hat := ((hG.contDiffOn_family_openCube hg hgs).contDiffAt
    ((hcube.prod isOpen_univ).mem_nhds (x := (A t₀, x₀))
      ⟨hA0.symm ▸ hz, mem_univ _⟩)).comp (t₀, x₀) hAp.contDiffAt
  refine hat.congr_of_eventuallyEq ?_
  have hev : ∀ᶠ p : P × (ι → ℝ) in 𝓝 (t₀, x₀), β (A p.1) = 1 :=
    ((hA.continuous.tendsto' t₀ z hA0).eventually (hβ1 z rfl)).prod_inl_nhds x₀
  filter_upwards [hev] with p hp
  simp only [Function.comp_apply, g, Sum.elim_comp_inl, Sum.elim_comp_inr, hp, one_smul]
  simp [A, B]

end IsOfOrder

end EllipticTorus
