/-
The number of independent primitive Vassiliev invariants of each degree.
-/
import Canon.Vassiliev.PrimitiveInvariants
import Canon.Lemmas.ChordDiagram.CoeffChange
import Canon.Lemmas.FiniteTypeBound.PrimitiveDecomposition
import Canon.Lemmas.Knot.ConnectedSumExistence
import Canon.Lemmas.Kontsevich.KnotSum
import Canon.Lemmas.Kontsevich.TrefoilDegreeTwo
import Canon.Lemmas.Kontsevich.Universal
import Canon.Lemmas.Vassiliev.Fundamental.Assembly

/-!
# Primitive Vassiliev invariants and primitive chord diagrams

The terms of the normalised Kontsevich integral are multiplicative under connected sum and their
symbols are the classes of the diagrams. So the symbol of an additive invariant of degree `n ≥ 1`
vanishes on the products of diagrams with chords, and a weight system that does so gives, applied
to the term of degree `n`, an additive invariant with that symbol. A linear form `ℂ → ℚ` fixing
one carries this back to rational values.

## Main results

* `Vassiliev.finrank_quotient_primitiveInvariantsOfOrderLE`: the primitive invariants of order at
  most `n` modulo those of order at most `n - 1` have the dimension of the primitive part of
  degree `n` of the algebra of unframed chord diagrams.
-/

open scoped Manifold

noncomputable section

namespace Vassiliev

open Knot ChordDiagram

/-- Knots in three-space. -/
abbrev R3Knot : Type :=
  Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1

/-! ### The terms of the normalised integral -/

/-- The term of degree zero of the normalised integral of a knot is one. -/
theorem normalizedIntegral_knot_apply_zero (K : R3Knot) :
    (Kontsevich.normalizedIntegral K 0 : ReducedSpace ℂ 1) = 1 := by
  obtain ⟨J, e, hJ⟩ := K.exists_isotopic_isMorse
  rw [Kontsevich.normalizedIntegral_eq_of_isotopicB e,
    Kontsevich.normalizedIntegral_eq_mul_finalIntegral hJ, Completed.mul_apply]
  simp [Kontsevich.finalIntegral_knot_apply_zero J hJ, Kontsevich.integral_knot_apply_zero]

/-- A functional applied to the term of degree `n` of the normalised integral is an invariant of
order at most `n`, and its symbol is the functional at the classes of the diagrams. -/
theorem exists_symbolMap_normalizedIntegral (φ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ) (n : ℕ) :
    ∃ h : (fun K : R3Knot => φ (Kontsevich.normalizedIntegral K n)) ∈ invariantsOfOrderLE ℂ 1 n,
      (symbolMap n ⟨_, h⟩).1 = fun D => φ (ReducedSpace.of ℂ D.1) := by
  obtain ⟨J, hM, hV, hS⟩ := Kontsevich.exists_finalIntegral_isSymbol_of
    (fun _ _ hK hK' h => Kontsevich.Invariance.finalIntegral_eq_of_isotopic hK hK' h)
    fun K hK => Kontsevich.Invariance.isConvergent_of_isMorse hK
  have hZ : ∀ K : R3Knot, (Kontsevich.normalizedIntegral K n : ReducedSpace ℂ 1)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          (Kontsevich.integral Kontsevich.hump p.1 : ReducedSpace ℂ 1)
            * (J K p.2 : ReducedSpace ℂ 1) := fun K => by
    obtain ⟨K', e, hK'⟩ := K.exists_isotopic_isMorse
    rw [Kontsevich.normalizedIntegral_eq_of_isotopicB e,
      Kontsevich.normalizedIntegral_eq_mul_finalIntegral hK', Completed.mul_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [show J K p.2 = J K' p.2 from (hV p.2).1 K K' e, hM K' hK']
  set g : ℕ × ℕ → R3Knot → ℂ := fun p K =>
    φ ((Kontsevich.integral Kontsevich.hump p.1 : ReducedSpace ℂ 1) * (J K p.2 : ReducedSpace ℂ 1))
    with hgdef
  have hgmem : ∀ p : ℕ × ℕ, g p ∈ invariantsOfOrderLE ℂ 1 p.2 := fun p =>
    isVassilievOfOrderLE_map (hV p.2) ((φ.comp (LinearMap.mulLeft ℂ
      (Kontsevich.integral Kontsevich.hump p.1 : ReducedSpace ℂ 1))).comp
        (ReducedSpace.degree ℂ 1 p.2).subtype).toAddMonoidHom
  have hsum : (fun K : R3Knot => φ (Kontsevich.normalizedIntegral K n))
      = ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n), g p + g (0, n) := by
    funext K
    rw [Finset.sum_erase_add _ _ (by simp)]
    simp only [Finset.sum_apply, hgdef, hZ K, map_sum]
  have hlow : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n), g p ∈
      (LinearMap.ker (symbolMap (R := ℂ) n)).map (invariantsOfOrderLE ℂ 1 n).subtype := by
    refine Submodule.sum_mem _ fun p hp => ?_
    obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hlt : p.2 < n := by
      rcases lt_or_eq_of_le (show p.2 ≤ n by omega) with h | h
      · exact h
      · exact absurd (Prod.ext (show p.1 = 0 by omega) h) hne
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨⟨g p, (hgmem p).mono (by omega)⟩, ?_, rfl⟩
    rw [ker_symbolMap]
    exact (hgmem p).mono (by omega)
  obtain ⟨⟨l, hl⟩, hl0, hle⟩ := hlow
  have htop : g (0, n) ∈ invariantsOfOrderLE ℂ 1 n := hgmem (0, n)
  have hmem : (fun K : R3Knot => φ (Kontsevich.normalizedIntegral K n))
      ∈ invariantsOfOrderLE ℂ 1 n := by
    rw [hsum, ← hle]
    exact add_mem hl htop
  refine ⟨hmem, ?_⟩
  have he : (⟨_, hmem⟩ : invariantsOfOrderLE ℂ 1 n) = ⟨l, hl⟩ + ⟨_, htop⟩ :=
    Subtype.ext (hsum.trans (by rw [← hle]; rfl))
  rw [he, map_add, LinearMap.mem_ker.1 hl0, zero_add]
  refine isSymbol_unique (isSymbol_symbolMap _) ?_
  have h := isSymbol_map (hS n) (φ.comp (ReducedSpace.degree ℂ 1 n).subtype).toAddMonoidHom
  have e1 : g (0, n) = fun K => φ (J K n : ReducedSpace ℂ 1) := by
    funext K
    simp only [hgdef, Kontsevich.integral_knot_apply_zero, one_mul]
  show IsSymbol n (g (0, n)) fun D => φ (ReducedSpace.of ℂ D.1)
  rw [e1]
  exact h

/-- If a combination of functionals of the terms of degree at most `n` of the normalised integral
vanishes at every knot, then each functional vanishes in its degree. -/
theorem eq_zero_of_sum_normalizedIntegral_eq_zero : ∀ (n : ℕ)
    (ψ : ℕ → ReducedSpace ℂ 1 →ₗ[ℂ] ℂ),
    (∀ K : R3Knot, ∑ b ∈ Finset.range (n + 1), ψ b (Kontsevich.normalizedIntegral K b) = 0) →
    ∀ b ≤ n, ReducedSpace.degree ℂ 1 b ≤ LinearMap.ker (ψ b)
  | 0, ψ, h, b, hb => by
    obtain rfl : b = 0 := Nat.le_zero.1 hb
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    have h0 := h Knot.unknot
    rw [zero_add, Finset.sum_range_one, normalizedIntegral_knot_apply_zero] at h0
    rw [SetLike.mem_coe, LinearMap.mem_ker, ReducedSpace.of_eq_one_of_order_eq_zero ℂ hD, h0]
  | n + 1, ψ, h, b, hb => by
    obtain ⟨hm, hs⟩ := exists_symbolMap_normalizedIntegral (ψ (n + 1)) (n + 1)
    have hlow : (fun K : R3Knot => ψ (n + 1) (Kontsevich.normalizedIntegral K (n + 1)))
        ∈ invariantsOfOrderLE ℂ 1 n := by
      have e : (fun K : R3Knot => ψ (n + 1) (Kontsevich.normalizedIntegral K (n + 1)))
          = -∑ b ∈ Finset.range (n + 1),
              fun K : R3Knot => ψ b (Kontsevich.normalizedIntegral K b) := by
        funext K
        have hK := h K
        rw [Finset.sum_range_succ] at hK
        rw [Pi.neg_apply, Finset.sum_apply]
        exact eq_neg_of_add_eq_zero_right hK
      rw [e]
      refine neg_mem (Submodule.sum_mem _ fun b hb => ?_)
      exact (exists_symbolMap_normalizedIntegral (ψ b) b).1.mono
        (by rw [Finset.mem_range] at hb; omega)
    have hzero : symbolMap (n + 1) ⟨_, hm⟩ = 0 := by
      rw [← LinearMap.mem_ker, ker_symbolMap]
      exact hlow
    have htop : ReducedSpace.degree ℂ 1 (n + 1) ≤ LinearMap.ker (ψ (n + 1)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨D, hD, rfl⟩
      have := congrFun (hs.symm.trans (congrArg Subtype.val hzero)) ⟨D, hD⟩
      exact this
    rcases lt_or_eq_of_le hb with hb' | rfl
    · refine eq_zero_of_sum_normalizedIntegral_eq_zero n ψ (fun K => ?_) b (by omega)
      have hK := h K
      rwa [Finset.sum_range_succ, LinearMap.mem_ker.1
        (htop (Kontsevich.normalizedIntegral K (n + 1)).2), add_zero] at hK
    · exact htop

/-- The weight system of a functional of degree `n` extended to the whole space. -/
theorem exists_functional_eq (F : Type*) [Field F] (n : ℕ) (W : unframedWeightSystem F n) :
    ∃ φ : ReducedSpace F 1 →ₗ[F] F, ∀ D, φ (ReducedSpace.of F D.1) = W.1 D := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (weightFunctional F n W)
  refine ⟨φ, fun D => ?_⟩
  rw [← weightFunctional_apply_unframedClass W D, ← hφ]
  rfl

/-- Every complex invariant of order at most `n` is a combination of functionals of the terms of
degree at most `n` of the normalised integral, and the functional of degree `n` is its symbol. -/
theorem exists_eq_sum_normalizedIntegral : ∀ (n : ℕ) (v : invariantsOfOrderLE ℂ 1 n),
    ∃ ψ : ℕ → ReducedSpace ℂ 1 →ₗ[ℂ] ℂ,
      (∀ K, v.1 K = ∑ b ∈ Finset.range (n + 1), ψ b (Kontsevich.normalizedIntegral K b)) ∧
      ∀ D, ψ n (ReducedSpace.of ℂ D.1) = (symbolMap n v).1 D
  | 0, v => by
    obtain ⟨φ, hφ⟩ := exists_functional_eq ℂ 0 (symbolMap 0 v)
    obtain ⟨hm, hs⟩ := exists_symbolMap_normalizedIntegral φ 0
    have e : v = ⟨_, hm⟩ := injective_symbolMap_zero (Subtype.ext
      ((funext fun D => (hφ D).symm).trans hs.symm))
    refine ⟨fun _ => φ, fun K => ?_, hφ⟩
    rw [zero_add, Finset.sum_range_one, e]
  | n + 1, v => by
    obtain ⟨φ, hφ⟩ := exists_functional_eq ℂ (n + 1) (symbolMap (n + 1) v)
    obtain ⟨hm, hs⟩ := exists_symbolMap_normalizedIntegral φ (n + 1)
    have hker : v - ⟨_, hm⟩ ∈ LinearMap.ker (symbolMap (R := ℂ) (n + 1)) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact Subtype.ext ((funext fun D => (hφ D).symm).trans hs.symm)
    rw [ker_symbolMap] at hker
    obtain ⟨ψ, hψ, -⟩ := exists_eq_sum_normalizedIntegral n ⟨_, hker⟩
    refine ⟨Function.update ψ (n + 1) φ, fun K => ?_, fun D => ?_⟩
    · rw [Finset.sum_range_succ, Function.update_self, Finset.sum_congr rfl fun b hb => by
        rw [Function.update_of_ne (by rw [Finset.mem_range] at hb; omega)], ← hψ K]
      simp
    · rw [Function.update_self]
      exact hφ D

/-! ### Additive invariants and decomposable elements -/

/-- A functional with the values of the symbol of an additive complex invariant of degree `n`
vanishes on the products of two diagrams with chords. -/
theorem apply_mul_eq_zero_of_primitive {n : ℕ} (v : invariantsOfOrderLE ℂ 1 n)
    (hv : v.1 ∈ primitiveInvariantsOfOrderLE ℂ n) (φ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ)
    (hφ : ∀ D, φ (ReducedSpace.of ℂ D.1) = (symbolMap n v).1 D) {D₁ D₂ : OnCircles 1}
    (h1 : 1 ≤ D₁.order) (h2 : 1 ≤ D₂.order) (hn : D₁.order + D₂.order = n) :
    φ (ReducedSpace.of ℂ D₁ * ReducedSpace.of ℂ D₂) = 0 := by
  obtain ⟨ψ, hψ, hψn⟩ := exists_eq_sum_normalizedIntegral n v
  have hagree : ReducedSpace.degree ℂ 1 n ≤ LinearMap.ker (φ - ψ n) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, hφ ⟨D, hD⟩, hψn ⟨D, hD⟩,
      sub_self]
  have hprod : ReducedSpace.of ℂ D₁ * ReducedSpace.of ℂ D₂ ∈ ReducedSpace.degree ℂ 1 n := hn ▸
    SetLike.GradedMul.mul_mem (ReducedSpace.of_mem_degree ℂ D₁) (ReducedSpace.of_mem_degree ℂ D₂)
  rw [sub_eq_zero.1 (LinearMap.mem_ker.1 (hagree hprod))]
  set i := D₁.order with hi
  set x := ReducedSpace.of ℂ D₁ with hxdef
  set ε : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ := Coalgebra.counit with hε
  have hε1 : ∀ K : R3Knot, ε (Kontsevich.normalizedIntegral K 0) = 1 := fun K => by
    rw [normalizedIntegral_knot_apply_zero, hε, Bialgebra.counit_one]
  let Z : R3Knot → ℕ → ReducedSpace ℂ 1 := fun K b => Kontsevich.normalizedIntegral K b
  have hleft : ∀ K₂ : R3Knot,
      ∑ b ∈ Finset.Ico i (n + 1), ψ b (x * Z K₂ (b - i)) = ψ i x := by
    intro K₂
    let χ : ℕ → ReducedSpace ℂ 1 →ₗ[ℂ] ℂ := fun a =>
      (∑ b ∈ Finset.Ico a (n + 1), (ψ b).comp (LinearMap.mulRight ℂ (Z K₂ (b - a)))) - ψ a
        - (if a = 0 then v.1 K₂ else 0) • ε
    have hχ : ∀ K₁ : R3Knot, ∑ a ∈ Finset.range (n + 1), χ a (Z K₁ a) = 0 := by
      intro K₁
      obtain ⟨K, hK⟩ := Knot.exists_isConnectedSum K₁ K₂
      have hsum := hv.2 K₁ K₂ K hK
      rw [hψ K, hψ K₁] at hsum
      have hswap : ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.Ico a (n + 1),
            ψ b (Z K₁ a * Z K₂ (b - a))
          = ∑ b ∈ Finset.range (n + 1), ψ b (Kontsevich.normalizedIntegral K b) := by
        rw [Finset.sum_comm' (t' := Finset.range (n + 1)) (s' := fun b => Finset.range (b + 1))
          (fun a b => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hK.normalizedIntegral_eq_mul, Completed.mul_apply, map_sum,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun p q =>
            ψ b (Z K₁ p * Z K₂ q)]
      have hconst : ∑ a ∈ Finset.range (n + 1), (if a = 0 then v.1 K₂ else 0) * ε (Z K₁ a)
          = v.1 K₂ := by
        rw [Finset.sum_eq_single_of_mem 0 (by simp) fun a _ ha => by rw [if_neg ha, zero_mul],
          if_pos rfl, hε1, mul_one]
      simp only [χ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply,
        LinearMap.smul_apply, smul_eq_mul, LinearMap.mulRight_apply, Finset.sum_sub_distrib,
        hswap, hconst]
      rw [hsum]
      show _ - ∑ a ∈ Finset.range (n + 1), ψ a (Z K₁ a) - _ = 0
      simp only [Z]
      ring
    have hx := LinearMap.mem_ker.1 (eq_zero_of_sum_normalizedIntegral_eq_zero n χ hχ i
      (by omega) (ReducedSpace.of_mem_degree ℂ D₁))
    simp only [χ, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.mulRight_apply, show i ≠ 0 by omega, if_false, zero_smul,
      sub_zero] at hx
    exact sub_eq_zero.1 hx
  let ρ : ℕ → ReducedSpace ℂ 1 →ₗ[ℂ] ℂ := fun c =>
    (ψ (i + c)).comp (LinearMap.mulLeft ℂ x) - (if c = 0 then ψ i x else 0) • ε
  have hρ : ∀ K₂ : R3Knot, ∑ c ∈ Finset.range (D₂.order + 1), ρ c (Z K₂ c) = 0 := by
    intro K₂
    have h := hleft K₂
    rw [Finset.sum_Ico_eq_sum_range, show n + 1 - i = D₂.order + 1 by omega] at h
    simp only [Nat.add_sub_cancel_left] at h
    have hconst : ∑ c ∈ Finset.range (D₂.order + 1), (if c = 0 then ψ i x else 0) * ε (Z K₂ c)
        = ψ i x := by
      rw [Finset.sum_eq_single_of_mem 0 (by simp) fun a _ ha => by rw [if_neg ha, zero_mul],
        if_pos rfl, hε1, mul_one]
    simp only [ρ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.mulLeft_apply, Finset.sum_sub_distrib, h, hconst, sub_self]
  have := LinearMap.mem_ker.1 (eq_zero_of_sum_normalizedIntegral_eq_zero D₂.order ρ hρ
    D₂.order le_rfl (ReducedSpace.of_mem_degree ℂ D₂))
  simpa [ρ, show D₂.order ≠ 0 by omega, hn] using this

/-- A functional that vanishes on the products of two diagrams with chords gives, applied to the
term of degree `n ≥ 1` of the normalised integral, an additive invariant. -/
theorem apply_normalizedIntegral_mem_primitive {n : ℕ} (hn : 1 ≤ n)
    (φ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ)
    (hφ : ∀ D₁ D₂ : OnCircles 1, 1 ≤ D₁.order → 1 ≤ D₂.order → D₁.order + D₂.order = n →
      φ (ReducedSpace.of ℂ D₁ * ReducedSpace.of ℂ D₂) = 0) :
    (fun K : R3Knot => φ (Kontsevich.normalizedIntegral K n))
      ∈ primitiveInvariantsOfOrderLE ℂ n := by
  refine ⟨(exists_symbolMap_normalizedIntegral φ n).1, fun K₁ K₂ K h => ?_⟩
  have hker := (decomposable_le_ker_iff ℂ n φ).2 hφ
  show φ (Kontsevich.normalizedIntegral K n : ReducedSpace ℂ 1) = _
  rw [h.normalizedIntegral_eq_mul, Completed.mul_apply, map_sum,
    Finset.sum_eq_add_of_mem (0, n) (n, 0) (by simp) (by simp)
      (by simp only [ne_eq, Prod.mk.injEq]; omega)]
  · rw [normalizedIntegral_knot_apply_zero, normalizedIntegral_knot_apply_zero, one_mul, mul_one,
      add_comm]
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    obtain ⟨hne1, hne2⟩ := hne
    have ha : 1 ≤ p.1 := Nat.one_le_iff_ne_zero.2 fun h0 => hne1 (Prod.ext h0 (by omega))
    have hb : 1 ≤ p.2 := Nat.one_le_iff_ne_zero.2 fun h0 => hne2 (Prod.ext (by omega) h0)
    refine LinearMap.mem_ker.1 (hker (hp ▸ Bialgebra.mul_mem_posPower_succ _ ha
      (Kontsevich.normalizedIntegral K₁ p.1).2 ?_))
    rw [Bialgebra.posPower_one _ hb]
    exact (Kontsevich.normalizedIntegral K₂ p.2).2

/-! ### Rational invariants -/

/-- A complex functional with the values of a rational one at the diagrams of order `n` has
them on all rational classes of degree `n`. -/
theorem apply_mapCoeff_eq {n : ℕ} (φ : ReducedSpace ℚ 1 →ₗ[ℚ] ℚ)
    (φ' : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ)
    (h : ∀ D : OnCircles 1, D.order = n →
      φ' (ReducedSpace.of ℂ D) = (φ (ReducedSpace.of ℚ D) : ℂ))
    {z : ReducedSpace ℚ 1} (hz : z ∈ ReducedSpace.degree ℚ 1 n) :
    φ' (ReducedSpace.mapCoeff (algebraMap ℚ ℂ) z) = (φ z : ℂ) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [ReducedSpace.mapCoeff_of, h D hD]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, map_add, Rat.cast_add]
  | smul c x _ hx =>
    rw [ReducedSpace.mapCoeff_smul, map_smul, hx, map_smul, smul_eq_mul, smul_eq_mul,
      Rat.cast_mul, eq_ratCast]

/-- A complex functional with rational values at the diagrams of order `n` vanishes on the
products of two diagrams with chords exactly when the rational functional does. -/
theorem apply_mul_eq_zero_iff {n : ℕ} (φ : ReducedSpace ℚ 1 →ₗ[ℚ] ℚ)
    (φ' : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ)
    (h : ∀ D : OnCircles 1, D.order = n →
      φ' (ReducedSpace.of ℂ D) = (φ (ReducedSpace.of ℚ D) : ℂ))
    {D₁ D₂ : OnCircles 1} (hn : D₁.order + D₂.order = n) :
    φ' (ReducedSpace.of ℂ D₁ * ReducedSpace.of ℂ D₂) = 0
      ↔ φ (ReducedSpace.of ℚ D₁ * ReducedSpace.of ℚ D₂) = 0 := by
  have e := apply_mapCoeff_eq φ φ' h (hn ▸ SetLike.GradedMul.mul_mem
    (ReducedSpace.of_mem_degree ℚ D₁) (ReducedSpace.of_mem_degree ℚ D₂))
  rw [ReducedSpace.mul_eq_connectedSum, ReducedSpace.mapCoeff_connectedSum,
    ReducedSpace.mapCoeff_of, ReducedSpace.mapCoeff_of,
    ← ReducedSpace.mul_eq_connectedSum] at e
  rw [e, ← ReducedSpace.mul_eq_connectedSum, Rat.cast_eq_zero]

/-- A complex invariant with rational values has the symbol with rational values. -/
theorem symbolMap_ratCast {n : ℕ} (v : invariantsOfOrderLE ℚ 1 n) :
    ∃ h : (fun K : R3Knot => (v.1 K : ℂ)) ∈ invariantsOfOrderLE ℂ 1 n,
      (symbolMap n ⟨_, h⟩).1 = fun D => (((symbolMap n v).1 D : ℚ) : ℂ) :=
  ⟨isVassilievOfOrderLE_map v.2 (Rat.castHom ℂ).toAddMonoidHom,
    isSymbol_unique (isSymbol_symbolMap _)
      (isSymbol_map (isSymbol_symbolMap v) (Rat.castHom ℂ).toAddMonoidHom)⟩

/-- The functional of the symbol of a primitive rational invariant of degree `n`. -/
def primitiveSymbol (n : ℕ) :
    primitiveInvariantsOfOrderLE ℚ n →ₗ[ℚ] Module.Dual ℚ (ReducedSpace.degree ℚ 1 n) :=
  (weightFunctional ℚ n).toLinearMap.comp
    ((symbolMap n).comp (Submodule.inclusion fun _ h => h.1))

/-- The primitive invariants with zero symbol are those of smaller order. -/
theorem ker_primitiveSymbol (m : ℕ) :
    LinearMap.ker (primitiveSymbol (m + 1)) = (primitiveInvariantsOfOrderLE ℚ m).submoduleOf
      (primitiveInvariantsOfOrderLE ℚ (m + 1)) := by
  ext v
  rw [primitiveSymbol, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.map_eq_zero_iff, LinearMap.comp_apply, ← LinearMap.mem_ker, ker_symbolMap]
  exact ⟨fun h => ⟨h, v.2.2⟩, fun h => h.1⟩

/-- The symbols of the primitive invariants of degree `n ≥ 1` are the functionals that vanish on
the decomposable elements. -/
theorem range_primitiveSymbol {n : ℕ} (hn : 1 ≤ n) :
    LinearMap.range (primitiveSymbol n) = ((Bialgebra.posPower (ReducedSpace.degree ℚ 1) 2 n)
      |>.submoduleOf (ReducedSpace.degree ℚ 1 n)).dualAnnihilator := by
  refine le_antisymm ?_ fun f hf => ?_
  · rintro _ ⟨v, rfl⟩
    set v₀ : invariantsOfOrderLE ℚ 1 n := ⟨v.1, v.2.1⟩
    obtain ⟨φ, hφ⟩ := exists_functional_eq ℚ n (symbolMap n v₀)
    obtain ⟨hc, hcs⟩ := symbolMap_ratCast v₀
    obtain ⟨φ', hφ'⟩ := exists_functional_eq ℂ n (symbolMap n ⟨_, hc⟩)
    have hcp : (fun K : R3Knot => (v.1 K : ℂ)) ∈ primitiveInvariantsOfOrderLE ℂ n :=
      ⟨hc, fun K₁ K₂ K h => by
        show ((v.1 K : ℚ) : ℂ) = _
        rw [v.2.2 K₁ K₂ K h, Rat.cast_add]⟩
    have hker := (decomposable_le_ker_iff ℚ n φ).2 fun D₁ D₂ h1 h2 h12 =>
      (apply_mul_eq_zero_iff φ φ' (fun D hD => by rw [hφ' ⟨D, hD⟩, hcs, hφ ⟨D, hD⟩]) h12).1
        (apply_mul_eq_zero_of_primitive ⟨_, hc⟩ hcp φ' hφ' h1 h2 h12)
    rw [Submodule.mem_dualAnnihilator]
    rintro ⟨z, hz⟩ hzW
    have he : φ.comp (ReducedSpace.degree ℚ 1 n).subtype = primitiveSymbol n v := by
      refine ReducedSpace.degree_hom_ext ℚ n fun D => ?_
      exact (hφ D).trans (weightFunctional_apply_unframedClass _ D).symm
    rw [← he]
    exact LinearMap.mem_ker.1 (hker hzW)
  · obtain ⟨φ, hφ⟩ := LinearMap.exists_extend f
    rw [Submodule.mem_dualAnnihilator] at hf
    obtain ⟨v₀, hv₀⟩ := surjective_symbolMap (R := ℚ) n ((weightFunctional ℚ n).symm f)
    obtain ⟨hc, hcs⟩ := symbolMap_ratCast v₀
    obtain ⟨φ', hφ'⟩ := exists_functional_eq ℂ n (symbolMap n ⟨_, hc⟩)
    have hval : ∀ D : {D : OnCircles 1 // D.order = n},
        (symbolMap n v₀).1 D = φ (ReducedSpace.of ℚ D.1) := by
      intro D
      rw [← weightFunctional_apply_unframedClass (symbolMap n v₀) D, hv₀,
        LinearEquiv.apply_symm_apply, ← hφ]
      rfl
    have hφ'' : ∀ D : OnCircles 1, D.order = n →
        φ' (ReducedSpace.of ℂ D) = (φ (ReducedSpace.of ℚ D) : ℂ) := fun D hD => by
      rw [hφ' ⟨D, hD⟩, congrFun hcs ⟨D, hD⟩, hval ⟨D, hD⟩]
    have hker : ∀ D₁ D₂ : OnCircles 1, 1 ≤ D₁.order → 1 ≤ D₂.order →
        D₁.order + D₂.order = n → φ' (ReducedSpace.of ℂ D₁ * ReducedSpace.of ℂ D₂) = 0 := by
      intro D₁ D₂ h1 h2 h12
      rw [apply_mul_eq_zero_iff φ φ' hφ'' h12]
      have hle : Bialgebra.posPower (ReducedSpace.degree ℚ 1) 2 n ≤ ReducedSpace.degree ℚ 1 n :=
        (Bialgebra.posPower_succ_le_posPower _ le_rfl).trans (Bialgebra.posPower_one _ hn).le
      refine LinearMap.mem_ker.1 ((decomposable_le_ker_iff ℚ n φ).1 ?_ D₁ D₂ h1 h2 h12)
      intro z hz
      rw [LinearMap.mem_ker]
      exact (DFunLike.congr_fun hφ ⟨z, hle hz⟩).trans (hf ⟨z, hle hz⟩ hz)
    obtain ⟨π, hπ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
    have hu := apply_normalizedIntegral_mem_primitive hn φ' hker
    obtain ⟨hm, hs⟩ := exists_symbolMap_normalizedIntegral φ' n
    refine ⟨⟨fun K : R3Knot => π (φ' (Kontsevich.normalizedIntegral K n)),
      isVassilievOfOrderLE_map hm π.toAddMonoidHom, fun K₁ K₂ K h => ?_⟩, ?_⟩
    · have e := hu.2 K₁ K₂ K h
      simp only at e ⊢
      rw [e, map_add]
    · apply (weightFunctional ℚ n).symm.injective
      rw [primitiveSymbol, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply, LinearMap.comp_apply, ← hv₀]
      refine Subtype.ext (isSymbol_unique (isSymbol_symbolMap _) ?_)
      have h := isSymbol_map (isSymbol_symbolMap ⟨_, hm⟩) π.toAddMonoidHom
      have e : (fun D => π.toAddMonoidHom ((symbolMap n ⟨_, hm⟩).1 D)) = (symbolMap n v₀).1 := by
        funext D
        rw [hs, hval D]
        show π (φ' _) = _
        rw [hφ'' D.1 D.2]
        exact DFunLike.congr_fun hπ (φ (ReducedSpace.of ℚ D.1))
      rwa [e] at h

/-- The primitive rational invariants of order at most `n` modulo those of order at most `n - 1`
form a space of finite dimension, the dimension of the primitive part of degree `n` of the
algebra of unframed chord diagrams. -/
theorem finrank_quotient_primitiveInvariantsOfOrderLE (n : ℕ) :
    Module.Finite ℚ (↥(primitiveInvariantsOfOrderLE ℚ n) ⧸
        (primitiveInvariantsOfOrderLE ℚ (n - 1)).submoduleOf
          (primitiveInvariantsOfOrderLE ℚ n)) ∧
      Module.finrank ℚ (↥(primitiveInvariantsOfOrderLE ℚ n) ⧸
          (primitiveInvariantsOfOrderLE ℚ (n - 1)).submoduleOf
            (primitiveInvariantsOfOrderLE ℚ n)) =
        Module.finrank ℚ (ReducedSpace.primitivePart ℚ n) := by
  rcases n with - | m
  · have : Subsingleton (↥(primitiveInvariantsOfOrderLE ℚ 0) ⧸
        (primitiveInvariantsOfOrderLE ℚ 0).submoduleOf (primitiveInvariantsOfOrderLE ℚ 0)) :=
      Submodule.Quotient.subsingleton_iff.2 (Submodule.submoduleOf_self _)
    rw [primitivePart_zero_eq_bot, finrank_bot]
    exact ⟨inferInstance, Module.finrank_zero_of_subsingleton⟩
  · rw [Nat.add_sub_cancel, ← ker_primitiveSymbol m]
    have e := (primitiveSymbol (m + 1)).quotKerEquivRange
    have := (finrank_reducedDegree_le_regularCount ℚ (m + 1)).1
    refine ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans ?_⟩
    rw [range_primitiveSymbol m.succ_pos]
    exact finrank_dualAnnihilator_decomposable ℚ m.succ_pos

end Vassiliev

end
