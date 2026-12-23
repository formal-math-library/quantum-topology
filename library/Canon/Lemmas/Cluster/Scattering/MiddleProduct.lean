/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.PrincipalData
import Canon.Lemmas.Cluster.Scattering.PrincipalWall
import Canon.Lemmas.Cluster.Scattering.StructureConstants
import Canon.Lemmas.Cluster.Scattering.ThetaTranslation

/-!
# The product on the exponents with finite theta functions

Let a lattice `J` of exponents in `M°` be complemented in a lattice with the exponents `p*(ν)` by
a lattice `T` of translations that are moved by no crossing. The structure constants of a cluster
diagram, summed over the translations, define an associative commutative product with unit `ϑ_0`
on the vector space with the basis of the exponents in `J` with finite theta functions.

## Main definitions

* `Cluster.SplitExponents`: the lattices `J` and `T`.
* `Cluster.identitySplit`, `Cluster.translationSplit`, `Cluster.weightZeroSplit`: the lattices of
  `A_prin`, `A` and `X`.

## Main statements

* `Cluster.SplitExponents.exists_middleProduct`.
-/

noncomputable section

open Matrix Finset Filter Topology

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- A lattice `J` of exponents in `M°` and a lattice `T` of translations, of height zero on every
degree, whose sum is direct and has the exponents of the degrees. -/
structure SplitExponents (B : Matrix ι ex ℤ) (d : ι → ℕ+) (J T : Type*) [AddCommGroup J]
    [AddCommGroup T] where
  /-- The exponents of `J`. -/
  expo : J →+ ι → ℤ
  /-- The exponents of the translations. -/
  shift : T →+ ι → ℤ
  /-- The part in `J` of the exponent of a degree. -/
  degJ : (ex →₀ ℕ) → J
  /-- The translation part of the exponent of a degree. -/
  degT : (ex →₀ ℕ) → T
  /-- The sum is direct. -/
  injective : Function.Injective fun x : J × T => expo x.1 + shift x.2
  /-- The parts add up to the exponent. -/
  expo_add_shift : ∀ ν, expo (degJ ν) + shift (degT ν) = wallExponent B ν
  /-- The exponents of `J` are in `M°`. -/
  expo_mem : ∀ x, IsMultiplierExponent d (expo x)
  /-- The translations are in `M°`. -/
  shift_mem : ∀ n, IsMultiplierExponent d (shift n)
  /-- The translations have height zero on every degree. -/
  wallHeight_shift : ∀ (p : ex →₀ ℕ) n, wallHeight p (shift n) = 0

namespace SplitExponents

variable {B : Matrix ι ex ℤ} {d : ι → ℕ+} {J T : Type*} [AddCommGroup J] [AddCommGroup T]

/-- The parts of the exponent of a degree are additive. -/
theorem deg_add (S : SplitExponents B d J T) (a b : ex →₀ ℕ) :
    S.degJ (a + b) = S.degJ a + S.degJ b := by
  have h : S.expo (S.degJ (a + b)) + S.shift (S.degT (a + b)) =
      S.expo (S.degJ a + S.degJ b) + S.shift (S.degT a + S.degT b) := by
    rw [S.expo_add_shift, map_add, map_add, wallExponent_add, ← S.expo_add_shift,
      ← S.expo_add_shift]
    abel
  exact congrArg Prod.fst (S.injective (a₁ := (_, _)) (a₂ := (_, _)) h)

/-- The parts of the exponent of the zero degree vanish. -/
theorem degJ_zero (S : SplitExponents B d J T) : S.degJ 0 = 0 := by
  have h := S.deg_add 0 0
  rwa [add_zero, left_eq_add] at h

/-- An exponent `r + n` is `p + q + p*(ν)` exactly when both parts agree. -/
theorem eq_add_wallExponent_iff (S : SplitExponents B d J T) (p q r : J) (n : T)
    (ν : ex →₀ ℕ) :
    S.expo r + S.shift n = S.expo p + S.expo q + wallExponent B ν ↔
      p + q + S.degJ ν = r ∧ S.degT ν = n := by
  rw [← S.expo_add_shift, ← add_assoc, ← map_add, ← map_add]
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (S.injective (a₁ := (r, n)) (a₂ := (_, _)) h)
  exact ⟨h1.symm, h2.symm⟩

variable [DecidableEq ι] {k : Type*} [Field k] [CharZero k] {𝔇 : ScatteringDiagram B k}

/-- The structure constants summed over the translations are an associative commutative product
with unit `ϑ_0` on the exponents with finite theta functions, and are natural numbers. -/
theorem exists_middleProduct (S : SplitExponents B d J T) (h : 𝔇.IsClusterDiagram d)
    (hinj : Function.Injective (wallExponent B)) (R : Set (ι → ℝ))
    (hR : ∃ Q ∈ R, LinearIndependent ℚ Q) (Θ : Set J)
    (hΘ : Θ = {p | S.expo p ∈ 𝔇.finiteThetaExponents d R}) :
    ∃ (h₀ : 0 ∈ Θ) (mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k)),
      (∀ p q : Θ, ∀ r : J, ∃ β : T →₀ k,
        (∀ n : T, 𝔇.HasStructureConstant d (S.expo p.1) (S.expo q.1) (S.expo r + S.shift n)
          (β n)) ∧
        (∃ F : Finset T, ∀ n ∉ F,
          ∀ᶠ z in 𝓝 (fun i => ((S.expo r + S.shift n) i : ℝ)), LinearIndependent ℚ z →
            𝔇.brokenLinePairs d z (S.expo p.1) (S.expo q.1) (S.expo r + S.shift n) = ∅) ∧
        (∀ hr : r ∈ Θ, (β.sum fun _ c => c) =
          mul (Finsupp.single p 1) (Finsupp.single q 1) ⟨r, hr⟩) ∧
        (r ∉ Θ → (β.sum fun _ c => c) = 0) ∧ ∃ a : ℕ, (β.sum fun _ c => c) = a) ∧
      (∀ u v w, mul (mul u v) w = mul u (mul v w)) ∧ (∀ u v, mul u v = mul v u) ∧
      ∀ u, mul (Finsupp.single ⟨0, h₀⟩ 1) u = u := by
  classical
  set D := 𝔇.rescale d
  have hB := h.skew
  have hF := h.isConsistentFamily_rescale hB
  set L : AddSubmonoid (ι → ℤ) := (multiplierLattice d).toAddSubmonoid
  have hL : ∀ ν, wallExponent B ν ∈ L := fun ν => by
    show IsMultiplierExponent d _
    simpa using h.1.add_wallExponent (m := 0) (multiplierLattice d).zero_mem ν
  have hnat : ∀ m ∈ L, ∀ x : ι → ℝ, IsGenericOn 0 x → ∀ μ, ∃ a : ℕ, D.lineSum 1 m x μ = a :=
    fun m hm x hx μ => h.exists_nat_lineSum hB hm μ x (hx.isArrivalPoint _)
  obtain ⟨Q₀, hQ₀R, hQ₀⟩ := hR
  have hQ₀' := IsGenericOn.of_linearIndependent hQ₀
  -- the exponents with finite sums
  have hΘ' : ∀ p : J, p ∈ Θ ↔ ∀ Q ∈ R, LinearIndependent ℚ Q →
      (Function.support (D.lineSum 1 (S.expo p) Q)).Finite := by
    intro p
    rw [hΘ, Set.mem_ofPred_eq, ScatteringDiagram.finiteThetaExponents, Set.mem_ofPred_eq,
      and_iff_right (S.expo_mem p)]
    exact forall₃_congr fun Q _ hQ => h.finite_iff_finite_support_lineSum hinj
      (IsGenericOn.of_linearIndependent hQ) (S.expo_mem p)
  set pc : J → J → (ex →₀ ℕ) → k := fun p q => D.productCoeff (S.expo p) (S.expo q) with hpc
  have hfinK : ∀ p q : Θ, {ν | pc p.1 q.1 ν ≠ 0}.Finite := fun p q =>
    ScatteringDiagram.finite_setOf_productCoeff_ne_zero hB hF hL hnat (S.expo_mem _) (S.expo_mem _)
      hQ₀' ((hΘ' p).1 p.2 Q₀ hQ₀R hQ₀) ((hΘ' q).1 q.2 Q₀ hQ₀R hQ₀)
  -- the exponents that occur in a product have finite sums
  have hclosed : ∀ (p q : Θ) (ν : ex →₀ ℕ), pc p.1 q.1 ν ≠ 0 → p.1 + q.1 + S.degJ ν ∈ Θ := by
    intro p q ν hν
    rw [hΘ']
    intro Q hQR hQ
    have hQ' := IsGenericOn.of_linearIndependent hQ
    have he : S.expo (p.1 + q.1 + S.degJ ν) + S.shift (S.degT ν) =
        S.expo p.1 + S.expo q.1 + wallExponent B ν :=
      (S.eq_add_wallExponent_iff p.1 q.1 _ _ ν).2 ⟨rfl, rfl⟩
    have heq : D.lineSum 1 (S.expo (p.1 + q.1 + S.degJ ν)) Q =
        D.lineSum 1 (S.expo p.1 + S.expo q.1 + wallExponent B ν) Q := funext fun μ => by
      rw [← he, ← D.coeff_lineSeries, ← D.coeff_lineSeries,
        ScatteringDiagram.lineSeries_add_of_wallHeight_eq_zero hB hF
          (fun p => S.wallHeight_shift p _) _ hQ']
    rw [heq]
    exact ScatteringDiagram.finite_support_of_productCoeff_ne_zero hB hF hL hnat (S.expo_mem _)
      (S.expo_mem _) hν hQ' ((hΘ' p).1 p.2 Q hQR hQ) ((hΘ' q).1 q.2 Q hQR hQ)
  -- a monomial of the product
  set δ : J → k →ₗ[k] (Θ →₀ k) := fun r =>
    if hr : r ∈ Θ then Finsupp.lsingle ⟨r, hr⟩ else 0 with hδ
  have hδpos : ∀ r (hr : r ∈ Θ) (c : k), δ r c = Finsupp.single ⟨r, hr⟩ c := fun r hr c => by
    simp only [hδ, dif_pos hr, Finsupp.lsingle_apply]
  set P : Θ → Θ → (Θ →₀ k) := fun p q =>
    ∑ ν ∈ (hfinK p q).toFinset, δ (p.1 + q.1 + S.degJ ν) (pc p.1 q.1 ν) with hP
  set mul : (Θ →₀ k) →ₗ[k] (Θ →₀ k) →ₗ[k] (Θ →₀ k) :=
    Finsupp.linearCombination k fun p => Finsupp.linearCombination k fun q => P p q with hmul
  have hsingle : ∀ p q : Θ, mul (Finsupp.single p 1) (Finsupp.single q 1) = P p q := fun p q => by
    simp [hmul, Finsupp.linearCombination_single]
  have h₀ : (0 : J) ∈ Θ := by
    rw [hΘ']
    intro Q _ hQ
    refine (Set.finite_singleton 0).subset fun μ hμ => ?_
    rw [Function.mem_support, ← D.coeff_lineSeries, map_zero,
      ScatteringDiagram.lineSeries_zero hB hF (IsGenericOn.of_linearIndependent hQ),
      MvPowerSeries.coeff_one] at hμ
    exact by_contra fun h0 => hμ (if_neg h0)
  refine ⟨h₀, mul, fun p q r => ?_, ?_⟩
  · -- the structure constants
    set K := (hfinK p q).toFinset.filter fun ν => p.1 + q.1 + S.degJ ν = r with hK
    set β : T →₀ k := ∑ ν ∈ K, Finsupp.single (S.degT ν) (pc p.1 q.1 ν) with hβ
    have hsum : (β.sum fun _ c => c) = ∑ ν ∈ K, pc p.1 q.1 ν := by
      rw [hβ, ← Finsupp.sum_finsetSum_index (fun _ => rfl) fun _ _ _ => rfl]
      exact Finset.sum_congr rfl fun ν _ => Finsupp.sum_single_index rfl
    have hβn : ∀ (n : T) (ν : ex →₀ ℕ),
        S.expo r + S.shift n = S.expo p.1 + S.expo q.1 + wallExponent B ν →
          β n = pc p.1 q.1 ν := by
      intro n ν hν
      obtain ⟨h1, h2⟩ := (S.eq_add_wallExponent_iff p.1 q.1 r n ν).1 hν
      rw [hβ, Finsupp.finsetSum_apply, Finset.sum_eq_single ν]
      · rw [h2, Finsupp.single_eq_same]
      · intro μ hμ hne
        refine Finsupp.single_eq_of_ne fun hc => hne (hinj (add_left_cancel
          (a := S.expo p.1 + S.expo q.1) ?_))
        rw [← hν, ← (S.eq_add_wallExponent_iff p.1 q.1 r n μ).2
          ⟨(Finset.mem_filter.1 hμ).2, hc.symm⟩]
      · intro hν'
        rw [h2, Finsupp.single_eq_same]
        by_contra hne
        exact hν' (Finset.mem_filter.2 ⟨(hfinK p q).mem_toFinset.2 hne, h1⟩)
    have hβ0 : ∀ n : T,
        (∀ ν, S.expo r + S.shift n ≠ S.expo p.1 + S.expo q.1 + wallExponent B ν) → β n = 0 := by
      intro n hn
      rw [hβ, Finsupp.finsetSum_apply]
      exact Finset.sum_eq_zero fun μ hμ => Finsupp.single_eq_of_ne fun hc => hn μ
        ((S.eq_add_wallExponent_iff p.1 q.1 r n μ).2 ⟨(Finset.mem_filter.1 hμ).2, hc.symm⟩)
    refine ⟨β, fun n => ?_, ⟨β.support, fun n hn => ?_⟩, fun hr => ?_, fun hr => ?_, ?_⟩
    · by_cases hex : ∃ ν, S.expo r + S.shift n = S.expo p.1 + S.expo q.1 + wallExponent B ν
      · obtain ⟨ν, hν⟩ := hex
        filter_upwards [h.eventually_brokenLinePairs hinj (S.expo_mem _) (S.expo_mem _) hν]
          with z hz hzli
        obtain ⟨⟨hfin, hs⟩, -⟩ := hz (IsGenericOn.of_linearIndependent hzli)
        exact ⟨hfin, hs.trans (hβn n ν hν).symm⟩
      · push Not at hex
        refine Eventually.of_forall fun z _ => ?_
        rw [h.brokenLinePairs_eq_empty (S.expo_mem _) (S.expo_mem _) hex, finsum_mem_empty,
          hβ0 n hex]
        exact ⟨Set.finite_empty, rfl⟩
    · by_cases hex : ∃ ν, S.expo r + S.shift n = S.expo p.1 + S.expo q.1 + wallExponent B ν
      · obtain ⟨ν, hν⟩ := hex
        filter_upwards [h.eventually_brokenLinePairs hinj (S.expo_mem _) (S.expo_mem _) hν]
          with z hz hzli
        exact (hz (IsGenericOn.of_linearIndependent hzli)).2
          ((hβn n ν hν).symm.trans (Finsupp.notMem_support_iff.1 hn))
      · push Not at hex
        exact Eventually.of_forall fun z _ =>
          h.brokenLinePairs_eq_empty (S.expo_mem _) (S.expo_mem _) hex z
    · rw [hsum, hsingle, hP, Finsupp.finsetSum_apply, hK, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ν hν => ?_
      rw [hδpos _ (hclosed p q ν ((hfinK p q).mem_toFinset.1 hν)), Finsupp.single_apply]
      exact if_congr ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩ rfl rfl
    · rw [hsum, Finset.sum_eq_zero]
      intro ν hν
      obtain ⟨hνK, hνr⟩ := Finset.mem_filter.1 hν
      exact absurd (hνr ▸ hclosed p q ν ((hfinK p q).mem_toFinset.1 hνK)) hr
    · choose a ha using fun ν => ScatteringDiagram.exists_productCoeff_eq_natCast hB hF
        (hnat _ (S.expo_mem p.1)) (hnat _ (S.expo_mem q.1)) ν
      exact ⟨∑ ν ∈ K, a ν, by rw [hsum, Nat.cast_sum]; exact Finset.sum_congr rfl fun ν _ => ha ν⟩
  · have hext : ∀ f g : (Θ →₀ k) →ₗ[k] (Θ →₀ k),
        (∀ p, f (Finsupp.single p 1) = g (Finsupp.single p 1)) → ∀ u, f u = g u := fun f g hfg u =>
      LinearMap.congr_fun (Finsupp.lhom_ext fun p c => by
        rw [← Finsupp.smul_single_one, map_smul, map_smul, hfg]) u
    have hcomm : ∀ u v, mul u v = mul v u := by
      intro u v
      refine hext (mul.flip v) (mul v) (fun p => ?_) u
      refine hext (mul (Finsupp.single p 1)) (mul.flip (Finsupp.single p 1)) (fun q => ?_) v
      change mul (Finsupp.single p 1) (Finsupp.single q 1) =
        mul (Finsupp.single q 1) (Finsupp.single p 1)
      rw [hsingle, hsingle, hP]
      refine Finset.sum_congr ?_ fun ν _ => ?_
      · ext ν
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hpc]
        rw [ScatteringDiagram.productCoeff_comm hB hF]
      · simp only [hpc]
        rw [add_comm p.1, ScatteringDiagram.productCoeff_comm hB hF]
    -- a product of three monomials by its coefficients
    set G : J → J → J → (ex →₀ ℕ) → k := fun p q s κ => ∑ e ∈ antidiagonal κ, pc p q e.1 *
      D.productCoeff (S.expo p + S.expo q + wallExponent B e.1) (S.expo s) e.2 with hG
    have htriple : ∀ p q s : Θ, ∃ U : Finset (ex →₀ ℕ), ∀ U', U ⊆ U' →
        mul (P p q) (Finsupp.single s 1) =
          ∑ κ ∈ U', δ (p.1 + q.1 + s.1 + S.degJ κ) (G p.1 q.1 s.1 κ) := by
      intro p q s
      set K' : (ex →₀ ℕ) → Finset (ex →₀ ℕ) := fun ν =>
        if hν : p.1 + q.1 + S.degJ ν ∈ Θ then (hfinK ⟨_, hν⟩ s).toFinset else ∅ with hK'
      refine ⟨(hfinK p q).toFinset.biUnion fun ν => (K' ν).image fun μ => ν + μ, fun U' hU => ?_⟩
      have hfirst : ∀ ν μ, pc (p.1 + q.1 + S.degJ ν) s.1 μ =
          D.productCoeff (S.expo p.1 + S.expo q.1 + wallExponent B ν) (S.expo s.1) μ := by
        intro ν μ
        rw [hpc, ← (S.eq_add_wallExponent_iff p.1 q.1 _ _ ν).2 ⟨rfl, rfl⟩,
          ScatteringDiagram.productCoeff_add_of_wallHeight_eq_zero hB hF
            fun x => S.wallHeight_shift x _]
      have hL1 : mul (P p q) (Finsupp.single s 1) = ∑ e ∈ (hfinK p q).toFinset.sigma K',
          δ (p.1 + q.1 + s.1 + S.degJ (e.1 + e.2))
            (pc p.1 q.1 e.1 * pc (p.1 + q.1 + S.degJ e.1) s.1 e.2) := by
        rw [Finset.sum_sigma, hP, map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun ν hν => ?_
        have hmem := hclosed p q ν ((hfinK p q).mem_toFinset.1 hν)
        have hval : δ (p.1 + q.1 + S.degJ ν) (pc p.1 q.1 ν) =
            pc p.1 q.1 ν • Finsupp.single (⟨_, hmem⟩ : Θ) 1 := by
          rw [hδpos _ hmem, Finsupp.smul_single_one]
        rw [hval, map_smul, LinearMap.smul_apply, hsingle, hP, Finset.smul_sum, hK']
        simp only [dif_pos hmem]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← map_smul, smul_eq_mul, S.deg_add]
        congr 2
        abel
      rw [hL1]
      simp only [hG, map_sum]
      rw [Finset.sum_sigma' U']
      refine Finset.sum_bij_ne_zero (fun e _ _ => ⟨e.1 + e.2, (e.1, e.2)⟩)
        (fun e he _ => ?_) (fun e _ _ e' _ _ hee => ?_) (fun e he hne => ?_) (fun e he _ => ?_)
      · obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 he
        exact Finset.mem_sigma.2 ⟨hU (Finset.mem_biUnion.2 ⟨e.1, h1,
          Finset.mem_image.2 ⟨e.2, h2, rfl⟩⟩), mem_antidiagonal.2 rfl⟩
      · obtain ⟨a, b⟩ := e
        obtain ⟨a', b'⟩ := e'
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq] at hee
        obtain ⟨-, rfl, rfl⟩ := hee
        rfl
      · obtain ⟨κ, a, b⟩ := e
        obtain ⟨-, hab⟩ := Finset.mem_sigma.1 he
        obtain rfl : a + b = κ := mem_antidiagonal.1 hab
        have hne' : pc p.1 q.1 a *
            D.productCoeff (S.expo p.1 + S.expo q.1 + wallExponent B a) (S.expo s.1) b ≠ 0 :=
          fun h0 => hne (by rw [h0, map_zero])
        refine ⟨⟨a, b⟩, Finset.mem_sigma.2 ⟨(hfinK p q).mem_toFinset.2 (left_ne_zero_of_mul hne'),
          ?_⟩, ?_, rfl⟩
        · simp only [hK']
          rw [dif_pos (hclosed p q a (left_ne_zero_of_mul hne')), Set.Finite.mem_toFinset,
            Set.mem_ofPred_eq]
          exact (hfirst a b).symm ▸ right_ne_zero_of_mul hne'
        · simp only [hfirst]
          exact hne
      · simp only [hfirst]
    have hcyc : ∀ p q s : Θ, mul (P p q) (Finsupp.single s 1) =
        mul (P q s) (Finsupp.single p 1) := by
      intro p q s
      obtain ⟨U, hU⟩ := htriple p q s
      obtain ⟨U', hU'⟩ := htriple q s p
      rw [hU (U ∪ U') Finset.subset_union_left, hU' (U ∪ U') Finset.subset_union_right]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [show q.1 + s.1 + p.1 = p.1 + q.1 + s.1 by abel]
      congr 1
      simp only [hG, hpc]
      rw [ScatteringDiagram.sum_productCoeff_assoc hB hF]
      exact Finset.sum_congr rfl fun e _ => by
        rw [ScatteringDiagram.productCoeff_comm hB hF (S.expo p.1)]
    refine ⟨fun u v w => ?_, hcomm, fun u => ?_⟩
    · refine hext (mul (mul u v)) (mul u ∘ₗ mul v) (fun s => ?_) w
      refine hext (mul.flip (Finsupp.single s 1) ∘ₗ mul u)
        (mul u ∘ₗ mul.flip (Finsupp.single s 1)) (fun q => ?_) v
      refine hext (mul.flip (Finsupp.single s 1) ∘ₗ mul.flip (Finsupp.single q 1))
        (mul.flip (mul (Finsupp.single q 1) (Finsupp.single s 1))) (fun p => ?_) u
      change mul (mul (Finsupp.single p 1) (Finsupp.single q 1)) (Finsupp.single s 1) =
        mul (Finsupp.single p 1) (mul (Finsupp.single q 1) (Finsupp.single s 1))
      rw [hsingle, hsingle, hcyc, hcomm]
    · refine hext (mul (Finsupp.single ⟨0, h₀⟩ 1)) LinearMap.id (fun q => ?_) u
      have hz : ∀ ν, pc 0 q.1 ν = if ν = 0 then 1 else 0 := fun ν => by
        simp only [hpc, map_zero]
        exact ScatteringDiagram.productCoeff_zero_left hB hF _ ν
      rw [LinearMap.id_apply, hsingle, hP]
      refine (Finset.sum_eq_single 0 (fun ν _ hν => by rw [hz, if_neg hν, map_zero])
        fun hν => ?_).trans ?_
      · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not, hz, if_pos rfl] at hν
        exact absurd hν one_ne_zero
      · simp only [hz, if_true, zero_add, S.degJ_zero, add_zero, hδpos _ q.2, Subtype.coe_eta]

end SplitExponents

/-! ### The lattices of the three varieties -/

section Lattices

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The exponents of `M° ⊕ N` of `A`: the first summand, translated by the second. -/
def translationSplit (B : Matrix ι ex ℤ) (d : ι → ℕ+)
    (hd : ∀ (i : ι) (j : ex), ∃ a : ℤ, B i j = dualBasisPoint d (fun _ => a) i) :
    SplitExponents (principalCoefficientMatrix B d) (Sum.elim d d) (ι → ℤ) (ι → ℤ) where
  expo := (dualBasisHom (Sum.elim d d)).comp
    (AddMonoidHom.mk' (fun g => Sum.elim g 0) fun _ _ => by
      rw [← Sum.elim_add_add, add_zero])
  shift := (dualBasisHom (Sum.elim d d)).comp
    (AddMonoidHom.mk' (fun n => Sum.elim 0 n) fun _ _ => by
      rw [← Sum.elim_add_add, add_zero])
  degJ ν := Matrix.of (fun a j => if hj : j ∈ ex then (hd a ⟨j, hj⟩).choose else 0) *ᵥ
    degreeCoord ν
  degT := degreeCoord
  injective x y h := by
    simp only [AddMonoidHom.comp_apply, ← map_add, AddMonoidHom.mk'_apply] at h
    have h' := dualBasisHom_injective _ h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · simpa using congrFun h' (Sum.inl i)
    · simpa using congrFun h' (Sum.inr i)
  expo_add_shift ν := by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, ← map_add, AddMonoidHom.mk'_apply,
      AddMonoidHom.mk'_apply, ← Sum.elim_add_add, add_zero, zero_add,
      wallExponent_principalCoefficientMatrix B d
        (fun a j => if hj : j ∈ ex then (hd a ⟨j, hj⟩).choose else 0) fun i j => by
        simp only [dualBasisPoint, dif_pos j.2]
        exact (hd i j).choose_spec]
    rfl
  expo_mem g := isMultiplierExponent_dualBasisPoint (Sum.elim d d) (Sum.elim g 0)
  shift_mem n := isMultiplierExponent_dualBasisPoint (Sum.elim d d) (Sum.elim 0 n)
  wallHeight_shift := wallHeight_dualBasisPoint_inr

/-- The exponents of `A_prin`: all points of `M° ⊕ N`, without translations. -/
def identitySplit (B : Matrix ι ex ℤ) (d : ι → ℕ+) (v : ι → ι → ℤ)
    (hv : ∀ i, ∀ j : ex, B i j = dualBasisPoint d (fun a => v a j) i) :
    SplitExponents (principalCoefficientMatrix B d) (Sum.elim d d) (ι ⊕ ι → ℤ) (Fin 0 → ℤ) where
  expo := dualBasisHom (Sum.elim d d)
  shift := 0
  degJ ν := Sum.elim (Matrix.of v *ᵥ degreeCoord ν) (degreeCoord ν)
  degT := 0
  injective x y hxy := Prod.ext (dualBasisHom_injective _ (by simpa using hxy))
    (Subsingleton.elim _ _)
  expo_add_shift ν := by
    rw [AddMonoidHom.zero_apply, add_zero, wallExponent_principalCoefficientMatrix B d v hv]
    rfl
  expo_mem := isMultiplierExponent_dualBasisPoint _
  shift_mem _ := (multiplierLattice _).zero_mem
  wallHeight_shift _ _ := zero_dotProduct _

/-- The exponents of `X`: the points `(-P n, -n)` of weight `0`, without translations. -/
def weightZeroSplit (B : Matrix ι ex ℤ) (d : ι → ℕ+) (P : Matrix ι ι ℤ)
    (hv : ∀ i, ∀ j : ex, B i j = dualBasisPoint d (fun a => P a j) i) :
    SplitExponents (principalCoefficientMatrix B d) (Sum.elim d d) (ι → ℤ) (Fin 0 → ℤ) where
  expo := (dualBasisHom (Sum.elim d d)).comp (AddMonoidHom.mk'
    (fun n => Sum.elim (-(P *ᵥ n)) (-n))
    fun a b => by rw [Matrix.mulVec_add, neg_add, neg_add, Sum.elim_add_add])
  shift := 0
  degJ ν := -degreeCoord ν
  degT := 0
  injective x y hxy := Prod.ext
    (funext fun i => neg_injective
      (congrFun (dualBasisHom_injective _ (by simpa using hxy)) (Sum.inr i)))
    (Subsingleton.elim _ _)
  expo_add_shift ν := by
    rw [AddMonoidHom.zero_apply, add_zero,
      wallExponent_principalCoefficientMatrix B d (fun a j => P a j) hv, AddMonoidHom.comp_apply,
      AddMonoidHom.mk'_apply, Matrix.mulVec_neg, neg_neg, neg_neg]
    rfl
  expo_mem _ := isMultiplierExponent_dualBasisPoint _ _
  shift_mem _ := (multiplierLattice _).zero_mem
  wallHeight_shift _ _ := zero_dotProduct _

end Lattices

end Cluster
