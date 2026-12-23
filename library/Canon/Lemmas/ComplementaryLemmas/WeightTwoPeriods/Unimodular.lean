import Canon.Lemmas.ComplementaryLemmas.EichlerShimura.Surjective
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.FiniteRank
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.HolomorphicPairing
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.PeriodLattice
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.Riesz
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The intersection form on the lattice of periods

The lattice of periods of the cusp forms of weight two of `Γ₀(N)` carries a unimodular form `e` with
`4π² e(φ, ψ) = Im ⟨F, G⟩`, where `φ` and `ψ` are the Petersson products with `F` and `G`.  If `φ`
and `ψ` belong to the integral closed symbols `a` and `b`, then `e(φ, ψ)` is `-1/6` times the
pairing of `a` and `b`.  The proof uses that every real closed symbol is the real part of the
periods of a cusp form up to a boundary symbol, and that the periods of two cusp forms pair to zero.

## Main results

* `ComplementaryLemmas.Haberland.exists_intersectionForm`
-/

open Complex ModularGroup
open UpperHalfPlane hiding I
open CongruenceSubgroup Matrix.SpecialLinearGroup
open scoped Real ComplexConjugate MatrixGroups ModularForm

noncomputable section

namespace ComplementaryLemmas.Haberland

variable {N : ℕ} [NeZero N]

/-- Haberland's formula in terms of the pairing of symbols. -/
theorem symbolPairing_conj (f g : CuspForm (Gamma0 N) 2) :
    symbolPairing (Gamma0 N) (cuspPeriod f) (fun s ↦ conj (cuspPeriod g s)) =
      48 * π ^ 2 * I * CuspForm.peterssonProduct (Gamma0 N) 2 f g := by
  rw [peterssonProduct_eq_finsum_cuspPeriod, comap_gamma0]
  simp only [symbolPairing, map_sub, smul_eq_mul]

/-- The periods of a cusp form of weight two of `Γ₀(N)` are a closed symbol for `Γ₀(N)`. -/
theorem isClosedSymbol_cuspPeriod_gamma0 (f : CuspForm (Gamma0 N) 2) :
    IsClosedSymbol (Gamma0 N) (cuspPeriod f) := by
  have h := isClosedSymbol_cuspPeriod f
  rwa [comap_gamma0] at h

/-- The imaginary part of the Petersson product of two cusp forms, in terms of the closed symbols
that belong to them. -/
theorem im_peterssonProduct_eq {m m' : SL(2, ℤ) → ℤ} (hm : IsClosedSymbol (Gamma0 N) m)
    (hm' : IsClosedSymbol (Gamma0 N) m') {F G : CuspForm (Gamma0 N) 2}
    (hF : ∀ h : CuspForm (Gamma0 N) 2, symbolPairing (Gamma0 N) m (cuspPeriod h) =
      6 * CuspForm.peterssonProduct (Gamma0 N) 2 h F)
    (hG : ∀ h : CuspForm (Gamma0 N) 2, symbolPairing (Gamma0 N) m' (cuspPeriod h) =
      6 * CuspForm.peterssonProduct (Gamma0 N) 2 h G) :
    6 * (CuspForm.peterssonProduct (Gamma0 N) 2 F G).im =
      -(4 * π ^ 2 * (symbolPairing (Gamma0 N) m m' : ℤ)) := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Gamma0 N)
  obtain ⟨f, h, hh, hT, hneg, hf⟩ := EichlerShimura.exists_cuspForm_re_cuspPeriod
    (m := fun s ↦ (m' s : ℝ)) (hm'.map (Int.castAddHom ℝ))
  have h1 (g : CuspForm (Gamma0 N) 2) : CuspForm.peterssonProduct (Gamma0 N) 2 g G =
      -(4 * π ^ 2 * I * CuspForm.peterssonProduct (Gamma0 N) 2 g f) := by
    have hg := isClosedSymbol_cuspPeriod_gamma0 g
    have e1 : symbolPairing (Gamma0 N) m' (cuspPeriod g) =
        (symbolPairing (Gamma0 N) (cuspPeriod f) (cuspPeriod g) +
          symbolPairing (Gamma0 N) (fun s ↦ conj (cuspPeriod f s)) (cuspPeriod g)) / 2 +
        symbolPairing (Gamma0 N) (fun s ↦ (h s : ℂ) - h (s * S)) (cuspPeriod g) := by
      simp only [symbolPairing, finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have e2 : (m' q.out⁻¹ : ℂ) = (cuspPeriod f q.out⁻¹ + conj (cuspPeriod f q.out⁻¹)) / 2 +
          (h q.out⁻¹ - h (q.out⁻¹ * S)) := by
        rw [← re_eq_add_conj]
        exact_mod_cast hf q.out⁻¹
      simp only [zsmul_eq_mul, smul_eq_mul, e2]
      ring
    have e3 := ((isClosedSymbol_cuspPeriod_gamma0 f).map
      (starRingEnd ℂ).toAddMonoidHom).symbolPairing_comm hg
    have e4 := (isClosedSymbol_sub (H := Gamma0 N) (B := fun s ↦ (h s : ℂ))
      (fun g hg s t ↦ by rw [hh g hg, hh g hg]) (fun s ↦ by rw [hT])
      fun s ↦ by rw [hneg]).symbolPairing_comm hg
    rw [hg.symbolPairing_boundary (fun g hg s ↦ by rw [hh g hg]) (fun s ↦ by rw [hT])
      fun s ↦ by rw [hneg], neg_zero] at e4
    change symbolPairing (Gamma0 N) (fun s ↦ conj (cuspPeriod f s)) (cuspPeriod g) =
      -symbolPairing (Gamma0 N) (cuspPeriod g) (fun s ↦ conj (cuspPeriod f s)) at e3
    rw [hG, symbolPairing_cuspPeriod_cuspPeriod, e3, e4, symbolPairing_conj] at e1
    linear_combination e1 / 6
  have h2 : ((symbolPairing (Gamma0 N) m m' : ℤ) : ℝ) =
      6 * (CuspForm.peterssonProduct (Gamma0 N) 2 f F).re := by
    have e1 : ((symbolPairing (Gamma0 N) m m' : ℤ) : ℝ) =
        (symbolPairing (Gamma0 N) m (cuspPeriod f)).re +
          symbolPairing (Gamma0 N) m fun s ↦ h s - h (s * S) := by
      simp only [symbolPairing, finsum_eq_sum_of_fintype, re_sum, ← Finset.sum_add_distrib,
        Int.cast_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [smul_eq_mul, Int.cast_mul, Int.cast_sub, hf, zsmul_eq_mul]
      simp
      ring
    rw [e1, hm.symbolPairing_boundary hh hT hneg, hF, add_zero]
    simp
  rw [h2, h1, ← peterssonProduct_conj F f, conj_re, neg_im, mul_assoc, mul_comm I, ← mul_assoc,
    mul_I_im, ← ofReal_ofNat, ← ofReal_pow, ← ofReal_mul, re_ofReal_mul]
  ring

/-- **The intersection form on the lattice of periods.**  There is an alternating and unimodular
form `e` on the lattice of periods of `Γ₀(N)`, such that `4π² e(φ, ψ) = Im ⟨F, G⟩` if `φ` and `ψ`
are the Petersson products with `F` and `G`. -/
theorem exists_intersectionForm :
    ∃ e : LinearMap.BilinForm ℤ (ModularCurve.jacobianPeriodLattice N), e.IsPerfPair ∧
      (∀ φ, e φ φ = 0) ∧
      ∀ (φ ψ : ModularCurve.jacobianPeriodLattice N) (F G : CuspForm (Gamma0 N) 2),
        (∀ h, φ.1 h = CuspForm.peterssonProduct (Gamma0 N) 2 h F) →
        (∀ h, ψ.1 h = CuspForm.peterssonProduct (Gamma0 N) 2 h G) →
        4 * π ^ 2 * (e φ ψ : ℝ) = (CuspForm.peterssonProduct (Gamma0 N) 2 F G).im := by
  let := Fintype.ofFinite (SL(2, ℤ) ⧸ Gamma0 N)
  have h0 : (4 * π ^ 2 : ℝ) ≠ 0 := by positivity
  -- the cusp form that belongs to a period
  choose F hF using fun φ : ModularCurve.jacobianPeriodLattice N ↦
    exists_eq_peterssonProduct (Γ := Gamma0 N) φ.1
  -- the closed symbol that belongs to a period
  have hm (φ : ModularCurve.jacobianPeriodLattice N) : ∃ γ : Gamma0 N,
      WeightTwoPeriods.periodFunctional γ = φ.1 :=
    WeightTwoPeriods.mem_jacobianPeriodLattice_iff.1 φ.2
  choose e he using fun φ ψ : ModularCurve.jacobianPeriodLattice N ↦
    show ∃ n : ℤ, 4 * π ^ 2 * (n : ℝ) =
      (CuspForm.peterssonProduct (Gamma0 N) 2 (F φ) (F ψ)).im by
    obtain ⟨γ, hγ⟩ := hm φ
    obtain ⟨δ, hδ⟩ := hm ψ
    obtain ⟨m, hm, h1, -⟩ := exists_isClosedSymbol_eichlerPeriod γ
    obtain ⟨m', hm', h1', -⟩ := exists_isClosedSymbol_eichlerPeriod δ
    obtain ⟨n, hn⟩ := hm.exists_symbolPairing_eq hm' (by simp)
    have h2 := im_peterssonProduct_eq hm hm' (F := F φ) (G := F ψ)
      (fun h ↦ by rw [h1, ← hF, ← hγ, WeightTwoPeriods.periodFunctional_apply])
      (fun h ↦ by rw [h1', ← hF, ← hδ, WeightTwoPeriods.periodFunctional_apply])
    rw [hn] at h2
    refine ⟨-n, ?_⟩
    push_cast at h2 ⊢
    linear_combination -h2 / 6
  have he1 (φ ψ : ModularCurve.jacobianPeriodLattice N) :
      4 * π ^ 2 * (e φ ψ : ℝ) = (ψ.1 (F φ)).im := by rw [he, hF]
  have he2 (φ ψ : ModularCurve.jacobianPeriodLattice N) :
      4 * π ^ 2 * (e φ ψ : ℝ) = -(φ.1 (F ψ)).im := by
    rw [he, hF, ← peterssonProduct_conj, conj_im]
  have hinj {a b : ℤ} (h : 4 * π ^ 2 * (a : ℝ) = 4 * π ^ 2 * (b : ℝ)) : a = b := by
    exact_mod_cast mul_left_cancel₀ h0 h
  let E : LinearMap.BilinForm ℤ (ModularCurve.jacobianPeriodLattice N) := LinearMap.mk₂ ℤ e
    (fun φ φ' ψ ↦ hinj <| by
      rw [Int.cast_add, mul_add, he2, he2, he2]
      simp [add_comm])
    (fun c φ ψ ↦ hinj <| by
      rw [smul_eq_mul, Int.cast_mul, mul_left_comm, he2, he2]
      simp)
    (fun φ ψ ψ' ↦ hinj <| by
      rw [Int.cast_add, mul_add, he1, he1, he1]
      simp)
    (fun c φ ψ ↦ hinj <| by
      rw [smul_eq_mul, Int.cast_mul, mul_left_comm, he1, he1]
      simp)
  refine ⟨E, ?_, fun φ ↦ hinj ?_, fun φ ψ F' G' hF' hG' ↦ ?_⟩
  · have hsurj : Function.Surjective E := fun l ↦ by
      -- the homomorphism as a function on the cusps
      obtain ⟨l', hl'⟩ : ∃ l' : SL(2, ℤ) → ℤ, ∀ g : Gamma0 N, l' g =
          l ⟨_, WeightTwoPeriods.mem_jacobianPeriodLattice_iff.2 ⟨g, rfl⟩⟩ := by
        classical
        exact ⟨fun g ↦ if hg : g ∈ Gamma0 N then
          l ⟨_, WeightTwoPeriods.mem_jacobianPeriodLattice_iff.2 ⟨⟨g, hg⟩, rfl⟩⟩ else 0,
          fun g ↦ dif_pos g.2⟩
      have hl1 : ∀ g ∈ Gamma0 N, ∀ h ∈ Gamma0 N, l' (g * h) = l' g + l' h := fun g hg h hh ↦ by
        rw [hl' ⟨g, hg⟩, hl' ⟨h, hh⟩, ← map_add]
        refine (hl' (⟨g, hg⟩ * ⟨h, hh⟩)).trans (congrArg l ?_)
        exact Subtype.ext (WeightTwoPeriods.periodFunctional_mul _ _)
      obtain ⟨B, hB1, hB2⟩ := exists_apply_mul_eq_add hl1 fun g hg s n h ↦ by
        rw [hl' ⟨g, hg⟩, ← map_zero l]
        exact congrArg l (Subtype.ext (LinearMap.ext fun f ↦
          eichlerPeriod_eq_zero_of_mul_eq f hg s n h))
      have hneg (s : SL(2, ℤ)) : B (-s) = B s := by
        have h1 : (-1 : SL(2, ℤ)) ∈ Gamma0 N := by simp
        have h2 := hB1 _ h1 s
        have h3 := hB1 _ h1 (-1 * s)
        rw [← mul_assoc, neg_one_mul, neg_neg, one_mul] at h3
        rw [neg_one_mul] at h2 h3
        linarith
      have hB3 : ∀ g ∈ Gamma0 N, ∀ s t, B (g * s) - B (g * t) = B s - B t := fun g hg s t ↦ by
        rw [hB1 g hg, hB1 g hg]
        ring
      have hb := isClosedSymbol_sub hB3 hB2 hneg
      obtain ⟨φ, hφ, h1⟩ := exists_mem_jacobianPeriodLattice hb
      refine ⟨⟨φ, hφ⟩, LinearMap.ext ?_⟩
      rintro ⟨_, hψ⟩
      obtain ⟨γ, rfl⟩ := WeightTwoPeriods.mem_jacobianPeriodLattice_iff.1 hψ
      obtain ⟨m, hm, h2, h3⟩ := exists_isClosedSymbol_eichlerPeriod γ
      have h4 := im_peterssonProduct_eq hb hm (F := F ⟨φ, hφ⟩)
        (G := F ⟨WeightTwoPeriods.periodFunctional γ, hψ⟩) (fun h ↦ by rw [h1, ← hF])
        (fun h ↦ by rw [h2, ← hF, WeightTwoPeriods.periodFunctional_apply])
      have h5 := hB1 γ γ.2 1
      rw [mul_one, hl'] at h5
      rw [hb.symbolPairing_comm hm, h3 B hB3 hB2 hneg, h5] at h4
      refine hinj ((he ⟨φ, hφ⟩ _).trans ?_)
      push_cast at h4
      linear_combination h4 / 6
    refine .of_bijective _ ⟨?_, hsurj⟩
    let b := (Module.Free.chooseBasis ℤ (ModularCurve.jacobianPeriodLattice N)).toDualEquiv
    have h1 : Function.Injective (b.symm.toLinearMap ∘ₗ E) :=
      OrzechProperty.injective_of_surjective_endomorphism _ (b.symm.surjective.comp hsurj)
    rw [LinearMap.coe_comp] at h1
    exact h1.of_comp
  · have h1 := he1 φ φ
    have h2 := he2 φ φ
    change 4 * π ^ 2 * (e φ φ : ℝ) = 4 * π ^ 2 * ((0 : ℤ) : ℝ)
    rw [Int.cast_zero, mul_zero]
    linarith
  · change 4 * π ^ 2 * (e φ ψ : ℝ) = _
    rw [he2, hF', ← peterssonProduct_conj, conj_im, neg_neg, ← hF, hG']

end ComplementaryLemmas.Haberland
