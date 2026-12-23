import Canon.AlgebraicGeometry.Adic.Almost
import Canon.Lemmas.ComplementaryLemmas.Almost.CubeRootTower
import Canon.Lemmas.ComplementaryLemmas.Almost.TameQuadratic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Unramified.Field

namespace AdicAlmostSanity

universe u v

open CategoryTheory Opposite TopologicalSpace Simplicial ComplementaryLemmas.Almost
open scoped NNReal

section Integral

open AlgebraicGeometry.ValuedRingedSpace

variable (X : AlgebraicGeometry.ValuedRingedSpace.{u}) {U : Opens X.carrier}

/-- A section is in `𝒪_X⁺(U)` iff `|f(x)| ≤ 1` in the valuative relation `|·(x)|` at every
`x ∈ U`.
Catalogue: nt-not-integral-structure-sheaf-on-an-adic-rigid-space. -/
theorem mem_integralSections_iff (f : X.presheaf.obj (op U)) :
    f ∈ X.integralSections U ↔ ∀ x (hx : x ∈ U), (X.valuation x).vle
      (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) U x hx f) 1 := by
  simp only [integralSections, Subring.mem_iInf]
  constructor
  · intro h x hx
    let _ := X.valuation x
    exact (Valuation.vle_one_iff (ValuativeRel.valuation _)).2 (h ⟨x, hx⟩)
  · intro h x
    let _ := X.valuation x.1
    exact (Valuation.vle_one_iff (ValuativeRel.valuation _)).1 (h x.1 x.2)

/-- A section with `|f(x)| > 1` at some point `x ∈ U` is not in `𝒪_X⁺(U)`.
Catalogue: nt-not-integral-structure-sheaf-on-an-adic-rigid-space. -/
theorem not_mem_integralSections {f : X.presheaf.obj (op U)} {x : X.carrier} (hx : x ∈ U)
    (h : ¬ (X.valuation x).vle
      (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) U x hx f) 1) :
    f ∉ X.integralSections U := by
  intro hf
  simp only [integralSections, Subring.mem_iInf] at hf
  let _ := X.valuation x
  exact h ((Valuation.vle_one_iff (ValuativeRel.valuation _)).2 (hf ⟨x, hx⟩))

/-- `𝒪_X⁺(U)` is closed under square roots in `𝒪_X(U)`: `f² ∈ 𝒪_X⁺(U)` implies `f ∈ 𝒪_X⁺(U)`.
Catalogue: nt-not-integral-structure-sheaf-on-an-adic-rigid-space. -/
theorem mem_integralSections_of_sq_mem {f : X.presheaf.obj (op U)}
    (h : f ^ 2 ∈ X.integralSections U) : f ∈ X.integralSections U := by
  simp only [integralSections, Subring.mem_iInf] at h ⊢
  intro x
  let _ := X.valuation x.1
  have h2 : ValuativeRel.valuation _ ((TopCat.Presheaf.germ
      (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) U x.1 x.2).hom (f ^ 2)) ≤ 1 := h x
  have h3 : ValuativeRel.valuation _ ((TopCat.Presheaf.germ
      (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) U x.1 x.2).hom f) ^ 2 ≤ 1 :=
    (map_pow _ _ 2).symm.trans_le ((congrArg (ValuativeRel.valuation _)
      (map_pow (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) U x.1
        x.2).hom f 2)).symm.trans_le h2)
  exact (pow_le_one_iff two_ne_zero).1 h3

/-- Degenerate case: over `U = ∅` every section is integral, `𝒪_X⁺(∅) = 𝒪_X(∅)` (empty infimum).
Catalogue: nt-not-integral-structure-sheaf-on-an-adic-rigid-space. -/
theorem integralSections_bot : X.integralSections ⊥ = ⊤ := by
  ext f
  simp only [integralSections, Functor.comp_obj, Subring.mem_iInf, Subtype.forall, Opens.mem_bot,
    IsEmpty.forall_iff, implies_true, Subring.mem_top]

/-- A section of the presheaf `𝒪_X⁺` over `U` is a section of `𝒪_X` with `|s(x)| ≤ 1` on `U`.
Catalogue: nt-not-integral-structure-sheaf-on-an-adic-rigid-space. -/
theorem integralPresheaf_vle_one (s : X.integralPresheaf.obj (op U)) (x : X.carrier)
    (hx : x ∈ U) : (X.valuation x).vle
      (TopCat.Presheaf.germ (X.presheaf ⋙ forget₂ TopCommRingCat CommRingCat) U x hx s.1) 1 := by
  have hs := s.2
  simp only [integralSections, Subring.mem_iInf] at hs
  let _ := X.valuation x
  exact (Valuation.vle_one_iff (ValuativeRel.valuation _)).2 (hs ⟨x, hx⟩)

end Integral

section AlmostEtale

variable (A : Type u) (B : Type v) [CommRing A] [IsDomain A] [ValuationRing A] [CommRing B]
  [IsDomain B] [ValuationRing B] [Algebra A B]

/-- In the setting of the definition, an unramified extension is almost étale. -/
theorem isAlmostEtaleExtension_of_formallyUnramified (h0 : IsLocalRing.maximalIdeal A ≠ ⊥)
    (h1 : IsIdempotentElem (IsLocalRing.maximalIdeal A))
    (h2 : Function.Injective (algebraMap A B)) [Algebra.IsIntegral A B]
    (h3 : Module.rank A B < Cardinal.aleph0) [Algebra.FormallyUnramified A B] :
    Algebra.IsAlmostEtaleExtension A B :=
  ⟨h0, h1, h2, inferInstance, h3, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The integers of a ramified quadratic extension `K(√π)` of a field with a dense rank one
valuation are almost étale over those of `K`, if `2` is a unit. -/
theorem isAlmostEtaleExtension_quadraticIntegers {K : Type u} [Field K] {v : Valuation K ℝ≥0}
    (hv : ∀ r : ℝ≥0, r < 1 → ∃ x : K, r < v x ∧ v x < 1) {π : K} (hπ : ∀ x, v x ^ 2 ≠ v π)
    (h2 : IsUnit (2 : v.integer)) :
    letI := isDomain_quadraticIntegers hπ
    letI := valuationRing_quadraticIntegers hπ
    Algebra.IsAlmostEtaleExtension v.integer (quadraticIntegers v π) := by
  let := isDomain_quadraticIntegers hπ
  let := valuationRing_quadraticIntegers hπ
  have := subsingleton_kaehlerDifferential hv hπ h2
  refine ⟨fun h => ?_, isIdempotentElem_maximalIdeal hv, FaithfulSMul.algebraMap_injective _ _,
    isIntegral_quadraticIntegers hπ, rank_quadraticIntegers_lt, fun _ _ _ => Subsingleton.elim _ _⟩
  obtain ⟨x, hx, hx1⟩ := hv 0 one_pos
  have h3 : (⟨x, hx1.le⟩ : v.integer) ∈ IsLocalRing.maximalIdeal v.integer :=
    mem_maximalIdeal_iff.2 hx1
  rw [h, Ideal.mem_bot] at h3
  exact (v.ne_zero_iff).1 hx.ne' (congrArg Subtype.val h3)

/-- An infinitely ramified extension of `ℚ₃`, as in the source: let `K∞` be the union of the fields
`ℚ₃(3^(1/3ⁿ))`. The integers of the ramified extension `K∞(√3)` are almost étale over those of
`K∞`. -/
theorem isAlmostEtaleExtension_tower :
    letI := isDomain_quadraticIntegers (ComplementaryLemmas.RootTower.value_sq_ne 3 (by decide))
    letI := valuationRing_quadraticIntegers (ComplementaryLemmas.RootTower.value_sq_ne 3 (by decide))
    Algebra.IsAlmostEtaleExtension (ComplementaryLemmas.RootTower.value 3).integer
      (quadraticIntegers (ComplementaryLemmas.RootTower.value 3) (3 : ℕ)) :=
  isAlmostEtaleExtension_quadraticIntegers (ComplementaryLemmas.RootTower.exists_lt_value 3)
    (ComplementaryLemmas.RootTower.value_sq_ne 3 (by decide))
    (ComplementaryLemmas.RootTower.isUnit_two 3 (by decide))

/-- The ramified extension `ℤ₃ → ℤ₃[√3]` is not almost étale, although the differentials are killed
by the maximal ideal (`smul_kaehlerDifferential_eq_zero`): the valuation of `ℚ₃` is discrete. -/
theorem not_isAlmostEtaleExtension_sqrtThree :
    letI := isDomain_quadraticIntegers valuationThree_sq_ne
    letI := valuationRing_quadraticIntegers valuationThree_sq_ne
    ¬ Algebra.IsAlmostEtaleExtension valuationThree.integer
      (quadraticIntegers valuationThree 3) := by
  let := isDomain_quadraticIntegers valuationThree_sq_ne
  let := valuationRing_quadraticIntegers valuationThree_sq_ne
  intro h
  refine ((Ideal.isIdempotentElem_iff_eq_bot_or_top _ ?_).1
    h.isIdempotentElem_maximalIdeal).elim h.maximalIdeal_ne_bot
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top
  rw [maximalIdeal_valuationThree]
  exact Submodule.fg_span_singleton 3

/-- The transcendental extension `ℚ → ℚ(T)` is not almost étale, although the maximal ideal `0` of
`ℚ(T)` kills everything. -/
theorem not_isAlmostEtaleExtension_ratFunc : ¬ Algebra.IsAlmostEtaleExtension ℚ (RatFunc ℚ) :=
  fun h => h.maximalIdeal_ne_bot IsLocalRing.maximalIdeal_eq_bot

variable {A B} (K : Type u) (M : Type v) [Field K] [Field M] [Algebra A K] [IsFractionRing A K]
  [Algebra B M] [IsFractionRing B M] [Algebra K M] [Algebra A M] [IsScalarTower A K M]
  [IsScalarTower A B M]

/-- The fraction fields of an almost étale extension form a finite extension. -/
theorem finiteDimensional_of_isAlmostEtaleExtension (h : Algebra.IsAlmostEtaleExtension A B) :
    FiniteDimensional K M := by
  have := (faithfulSMul_iff_algebraMap_injective A B).2 h.injective
  have := h.isIntegral
  refine Module.rank_lt_aleph0_iff.1 ?_
  rw [Algebra.IsAlgebraic.rank_of_isFractionRing A K B M]
  exact h.rank_lt_aleph0

/-- The fraction fields of an almost étale extension form a separable extension. -/
theorem isSeparable_of_isAlmostEtaleExtension (h : Algebra.IsAlmostEtaleExtension A B) :
    Algebra.IsSeparable K M := by
  have := finiteDimensional_of_isAlmostEtaleExtension K M h
  have := (faithfulSMul_iff_algebraMap_injective A B).2 h.injective
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.maximalIdeal_ne_bot
  have := h.isIntegral
  have hb : algebraMap A B a ∈ IsLocalRing.maximalIdeal B :=
    map_nonunit (algebraMap A B) a ha
  have hb0 : algebraMap A B a ≠ 0 := (map_ne_zero_iff _ h.injective).2 ha0
  have : Algebra.FormallyUnramified A M := ⟨subsingleton_of_forall_eq 0 fun y => by
    obtain ⟨⟨x, s⟩, hx⟩ := IsLocalizedModule.surj (nonZeroDivisors B)
      (KaehlerDifferential.map A A B M) y
    have h1 := congrArg (algebraMap A B a • ·) hx
    simp only at h1
    rw [← map_smul, h.smul_eq_zero _ hb, map_zero, Submonoid.smul_def, smul_smul,
      algebra_compatible_smul M, smul_eq_zero_iff_right] at h1
    · exact h1
    · exact (map_ne_zero_iff _ (IsFractionRing.injective B M)).2
        (mul_ne_zero hb0 (nonZeroDivisors.ne_zero s.2))⟩
  have := Algebra.FormallyUnramified.of_restrictScalars A K M
  exact Algebra.FormallyUnramified.isSeparable K M

end AlmostEtale

section PerfdAlmost

variable {R : Type u} [CommRing R]

/-- For `J = ⊤` (`(R/J)_perfd = 0`) an `R`-module is `J`-almost zero iff it is zero.
Catalogue: nt-con-almost-mathematics-with-respect-to-an-arbitrary-closed-set. -/
theorem isAlmostZero_top_iff {p : ℕ} [Fact p.Prime] (S : (⊤ : Ideal R).PerfdAlmostSetup p)
    (M : Type v) [AddCommGroup M] [Module R M] : S.IsAlmostZero M ↔ Subsingleton M := by
  refine ⟨fun h => ⟨fun m m' => ?_⟩, fun _ _ _ _ => Subsingleton.elim _ _⟩
  have h1 : (1 : R) ∈ S.perfdIdeal := S.le_ker Submodule.mem_top
  rw [← one_smul R m, ← one_smul R m', h 1 h1 m, h 1 h1 m']

/-- A `J`-almost zero module is killed by `J` (`J ⊆ J_perfd`).
Catalogue: nt-con-almost-mathematics-with-respect-to-an-arbitrary-closed-set. -/
theorem smul_eq_zero_of_isAlmostZero {p : ℕ} [Fact p.Prime] {J : Ideal R}
    (S : J.PerfdAlmostSetup p) {M : Type v} [AddCommGroup M] [Module R M]
    (h : S.IsAlmostZero M) : ∀ ε ∈ J, ∀ m : M, ε • m = 0 :=
  fun ε hε m => h ε (S.le_ker hε) m

/-- `J_perfd` is determined by `(R, J, p)`: any two setups have the same ideal, since each map
`R → (R/J)_perfd` factors through the other.
Catalogue: nt-con-almost-mathematics-with-respect-to-an-arbitrary-closed-set. -/
theorem perfdIdeal_eq {p : ℕ} [Fact p.Prime] {J : Ideal R} (S S' : J.PerfdAlmostSetup p) :
    S.perfdIdeal = S'.perfdIdeal := by
  have key : ∀ S S' : J.PerfdAlmostSetup p, S.perfdIdeal ≤ S'.perfdIdeal := by
    intro S S' x hx
    obtain ⟨g, hg, -⟩ := S.lift S'.perfd S'.isPerfectoid S'.toPerfd S'.le_ker
    change S'.toPerfd x = 0
    rw [← hg, RingHom.comp_apply, RingHom.mem_ker.1 hx, map_zero]
  exact le_antisymm (key S S') (key S' S)

/-- `𝔽_p` is perfectoid (`π = 0`, `ker θ = (p)`), as in the sanity module of
`Canon.RingTheory.Perfectoid.Integral`. -/
theorem isPerfectoidRing_zmod (p : ℕ) [Fact p.Prime] : IsPerfectoidRing (ZMod p) p := by
  have hp0 : (p : ZMod p) = 0 := ZMod.natCast_self p
  have hbot : Ideal.span {(p : ZMod p)} = ⊥ := by rw [hp0, Ideal.span_singleton_eq_bot]
  have hc : IsAdicComplete (Ideal.span {(p : ZMod p)}) (ZMod p) := by
    rw [hbot]; infer_instance
  unfold IsPerfectoidRing
  refine ⟨⟨0, ?_, by rw [hp0]; exact dvd_zero _⟩,
    fun x => ⟨x, 0, by rw [ZMod.pow_card, mul_zero, add_zero]⟩, hc,
    fun _ => ⟨⟨(p : WittVector p (PreTilt (ZMod p) p)), ?_⟩⟩⟩
  · rw [Ideal.span_singleton_eq_bot.2 rfl]; infer_instance
  have : (Ideal.span {(p : ZMod p)}).IsPrime := by rw [hbot]; exact Ideal.isPrime_bot
  ext x
  rw [RingHom.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have h0 : PreTilt.coeff 0 (x.coeff 0) = 0 := by
      rw [← WittVector.mk_fontaineTheta, hx, map_zero]
    have hn : ∀ n, PreTilt.coeff n (x.coeff 0) = 0 := fun n => by
      induction n with
      | zero => exact h0
      | succ n ih => exact IsReduced.eq_zero _ ⟨p, by rw [PreTilt.coeff_pow_p]; exact ih⟩
    have hx0 : x.coeff 0 = 0 := Perfection.ext fun n => by
      show PreTilt.coeff n (x.coeff 0) = PreTilt.coeff n 0
      rw [map_zero]; exact hn n
    obtain ⟨z, hz⟩ := WittVector.map_surjective (f := frobenius (PreTilt (ZMod p) p) p)
      (hf := fun a => ⟨(frobeniusEquiv (PreTilt (ZMod p) p) p).symm a,
        frobenius_apply_frobeniusEquiv_symm _ p a⟩) (x.shift 1)
    rw [← WittVector.frobenius_eq_map_frobenius] at hz
    have hx1 : x = WittVector.verschiebung (x.shift 1) := by
      simpa using WittVector.eq_iterate_verschiebung (n := 1) (x := x)
        fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hx0
    refine ⟨z, ?_⟩
    rw [smul_eq_mul, hx1, ← hz, WittVector.verschiebung_frobenius]
  · rintro ⟨b, rfl⟩
    rw [smul_eq_mul, map_mul, map_natCast, hp0, mul_zero]

/-- A `2`-perfectoid ring kills the idempotent `(0, 1)` of `𝔽₂ × 𝔽₃`: its image `e`
satisfies `e = 4e = π⁴c²e` (`2 = π²c`), so `e` lies in every power of `(π)`. -/
theorem map_zero_one_eq_zero {T : Type} [CommRing T] (hT : IsPerfectoidRing T 2)
    (f : ZMod 2 × ZMod 3 →+* T) : f (0, 1) = 0 := by
  obtain ⟨⟨π, hc, c, hπc⟩, -, -⟩ := hT
  have h4 : (π ^ 4 * c ^ 2) * f (0, 1) = f (0, 1) := by
    have h : ((0, 1) : ZMod 2 × ZMod 3) = (2 : ZMod 2 × ZMod 3) * 2 * (0, 1) := by decide
    have h2 : (2 : T) = π ^ 2 * c := by exact_mod_cast hπc
    rw [show π ^ 4 * c ^ 2 = (π ^ 2 * c) * (π ^ 2 * c) by ring, ← h2]
    conv_rhs => rw [h, map_mul, map_mul, map_ofNat]
  generalize f (0, 1) = e at h4 ⊢
  have hn : ∀ n : ℕ, e ∈ Ideal.span {π} ^ n := fun n => by
    have he : e = (π ^ 4 * c ^ 2) ^ n * e := by
      induction n with
      | zero => rw [pow_zero, one_mul]
      | succ n ih => rw [pow_succ, mul_assoc, h4, ← ih]
    rw [Ideal.span_singleton_pow, he, Ideal.mem_span_singleton]
    exact (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self π (by norm_num)) _) n).mul_right e
  refine IsHausdorff.haus hc.toIsHausdorff e fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top]
  exact hn n

/-- The test datum `R = 𝔽₂ × 𝔽₃`, `p = 2`, `J = 0`: `(R/J)_perfd = 𝔽₂` by the first projection,
since every map from `R` to a `2`-perfectoid ring kills the `𝔽₃` factor. A test object for the
definition, which is stated for any `R`; not a model of the source, whose `R` is perfectoid
(`𝔽₂ × 𝔽₃` is not). -/
def zmodTwoThreeSetup : (⊥ : Ideal (ZMod 2 × ZMod 3)).PerfdAlmostSetup 2 where
  perfd := ZMod 2
  toPerfd := RingHom.fst _ _
  surjective x := ⟨(x, 0), rfl⟩
  le_ker := bot_le
  isPerfectoid := isPerfectoidRing_zmod 2
  lift T _ hT f _ := by
    have he := map_zero_one_eq_zero hT f
    have h2 : (2 : T) = 0 := by
      have h : (2 : ZMod 2 × ZMod 3) = 2 * (0, 1) := by decide
      rw [← map_ofNat f 2, h, map_mul, he, mul_zero]
    let g : ZMod 2 →+* T :=
      ZMod.castHom (ringChar.dvd (show ((2 : ℕ) : T) = 0 by exact_mod_cast h2)) T
    have hg : ∀ x : ZMod 2 × ZMod 3, g x.1 = f x := by
      intro x
      have hx : x = ((x.1.val : ℕ) : ZMod 2 × ZMod 3) +
          ((x.2.val + 2 * x.1.val : ℕ) : ZMod 2 × ZMod 3) * (0, 1) := by
        revert x; decide
      conv_rhs => rw [hx]
      rw [map_add, map_mul, he, mul_zero, add_zero, map_natCast]
      conv_lhs => rw [← ZMod.natCast_zmod_val x.1]
      rw [map_natCast]
    refine ⟨g, RingHom.ext hg, fun g' hg' => RingHom.ext fun a => ?_⟩
    have h1 := RingHom.congr_fun hg' (a, 0)
    exact h1.trans (hg (a, 0)).symm

/-- For `R = 𝔽₂ × 𝔽₃`, `p = 2` and `J = 0`, every setup has `J_perfd ∋ (0, 1)`: `J_perfd` is the
kernel of `R → (R/J)_perfd`, strictly bigger than `J`.
Catalogue: nt-con-almost-mathematics-with-respect-to-an-arbitrary-closed-set. -/
theorem zero_one_mem_perfdIdeal (S : (⊥ : Ideal (ZMod 2 × ZMod 3)).PerfdAlmostSetup 2) :
    ((0, 1) : ZMod 2 × ZMod 3) ∈ S.perfdIdeal := by
  rw [perfdIdeal_eq S zmodTwoThreeSetup]
  rfl

/-- `R = 𝔽₂ × 𝔽₂` is perfectoid (perfect and reduced of characteristic `2`: `π = 0`,
`ker θ = (2)`), so the model `zmodTwoTwoSetup` satisfies the source's hypothesis on `R`. -/
theorem isPerfectoidRing_zmodTwoTwo : IsPerfectoidRing (ZMod 2 × ZMod 2) 2 := by
  have hp0 : ((2 : ℕ) : ZMod 2 × ZMod 2) = 0 := by decide
  have hbot : Ideal.span {((2 : ℕ) : ZMod 2 × ZMod 2)} = ⊥ := by
    rw [hp0, Ideal.span_singleton_eq_bot]
  have hc : IsAdicComplete (Ideal.span {((2 : ℕ) : ZMod 2 × ZMod 2)}) (ZMod 2 × ZMod 2) := by
    rw [hbot]; infer_instance
  have hfrob : ∀ x : ZMod 2 × ZMod 2, x ^ 2 = x := by decide
  unfold IsPerfectoidRing
  refine ⟨⟨0, ?_, by rw [hp0]; exact dvd_zero _⟩,
    fun x => ⟨x, 0, by rw [hfrob, mul_zero, add_zero]⟩, hc,
    fun _ => ⟨⟨((2 : ℕ) : WittVector 2 (PreTilt (ZMod 2 × ZMod 2) 2)), ?_⟩⟩⟩
  · rw [Ideal.span_singleton_eq_bot.2 rfl]; infer_instance
  have hrad : (⊥ : Ideal (ZMod 2 × ZMod 2)).IsRadical := fun x ⟨n, hn⟩ =>
    (Ideal.mem_bot).2 (IsReduced.eq_zero x ⟨n, (Ideal.mem_bot).1 hn⟩)
  have hred : IsReduced (ModP (ZMod 2 × ZMod 2) 2) :=
    (Ideal.isRadical_iff_quotient_reduced _).1 (hbot ▸ hrad)
  ext x
  rw [RingHom.mem_ker, Submodule.mem_span_singleton]
  constructor
  · intro hx
    have h0 : PreTilt.coeff 0 (x.coeff 0) = 0 := by
      rw [← WittVector.mk_fontaineTheta, hx, map_zero]
    have hn : ∀ n, PreTilt.coeff n (x.coeff 0) = 0 := fun n => by
      induction n with
      | zero => exact h0
      | succ n ih => exact IsReduced.eq_zero _ ⟨2, by rw [PreTilt.coeff_pow_p]; exact ih⟩
    have hx0 : x.coeff 0 = 0 := Perfection.ext fun n => by
      show PreTilt.coeff n (x.coeff 0) = PreTilt.coeff n 0
      rw [map_zero]; exact hn n
    obtain ⟨z, hz⟩ := WittVector.map_surjective
      (f := frobenius (PreTilt (ZMod 2 × ZMod 2) 2) 2)
      (hf := fun a => ⟨(frobeniusEquiv (PreTilt (ZMod 2 × ZMod 2) 2) 2).symm a,
        frobenius_apply_frobeniusEquiv_symm _ 2 a⟩) (x.shift 1)
    rw [← WittVector.frobenius_eq_map_frobenius] at hz
    have hx1 : x = WittVector.verschiebung (x.shift 1) := by
      simpa using WittVector.eq_iterate_verschiebung (n := 1) (x := x)
        fun i hi => by rw [Nat.lt_one_iff.1 hi]; exact hx0
    refine ⟨z, ?_⟩
    rw [smul_eq_mul, hx1, ← hz, WittVector.verschiebung_frobenius]
  · rintro ⟨b, rfl⟩
    rw [smul_eq_mul, map_mul, map_natCast, hp0, mul_zero]

/-- The model: `R = 𝔽₂ × 𝔽₂` (a perfectoid ring, `isPerfectoidRing_zmodTwoTwo`), `p = 2`,
`J = 0 × 𝔽₂` (neither `⊥` nor `⊤`), `(R/J)_perfd = 𝔽₂` by the first projection, so
`J_perfd = J = √J`, as for any perfect `𝔽_p`-algebra. -/
def zmodTwoTwoSetup : (Ideal.span {((0, 1) : ZMod 2 × ZMod 2)}).PerfdAlmostSetup 2 where
  perfd := ZMod 2
  toPerfd := RingHom.fst _ _
  surjective x := ⟨(x, 0), rfl⟩
  le_ker := by
    rw [Ideal.span_le]
    rintro _ rfl
    rfl
  isPerfectoid := isPerfectoidRing_zmod 2
  lift T _ _ f hf := by
    have he : f (0, 1) = 0 := hf (Ideal.subset_span rfl)
    have h2 : (2 : T) = 0 := by
      rw [← map_ofNat f 2, show (2 : ZMod 2 × ZMod 2) = 0 by decide, map_zero]
    let g : ZMod 2 →+* T :=
      ZMod.castHom (ringChar.dvd (show ((2 : ℕ) : T) = 0 by exact_mod_cast h2)) T
    have hg : ∀ x : ZMod 2 × ZMod 2, g x.1 = f x := by
      intro x
      have hx : x = ((x.1.val : ℕ) : ZMod 2 × ZMod 2) +
          ((x.2.val + x.1.val : ℕ) : ZMod 2 × ZMod 2) * (0, 1) := by
        revert x; decide
      conv_rhs => rw [hx]
      rw [map_add, map_mul, he, mul_zero, add_zero, map_natCast]
      conv_lhs => rw [← ZMod.natCast_zmod_val x.1]
      rw [map_natCast]
    refine ⟨g, RingHom.ext hg, fun g' hg' => RingHom.ext fun a => ?_⟩
    exact (RingHom.congr_fun hg' (a, 0)).trans (hg (a, 0)).symm

end PerfdAlmost

section Cotangent

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- `L^a_{S/R}` is `L_{S/R}` almostified term by term: its `n`-th term is `(S ⊗_{Qₙ} Ω_{Qₙ/R})ᵃ`.
Catalogue: nt-con-almost-cotangent-complex. -/
theorem almostCotangentComplex_obj (I : Ideal R) (Q : CommAlgCat.CofibrantResolution
      ((SimplicialObject.const _).obj (CommAlgCat.of R S))) (n : SimplexCategoryᵒᵖ) :
    (Algebra.almostCotangentComplex I Q).obj n =
      (Ideal.almostificationModule _).obj ((CommAlgCat.cotangentComplex Q).obj n) :=
  rfl

/-- For `I = ⊤` the almost isomorphisms of `S`-modules are isomorphisms. -/
theorem isIso_of_almostIsoModule_top {M N : ModuleCat.{u} S} (f : M ⟶ N)
    (hf : ((⊤ : Ideal R).map (algebraMap R S)).almostIsoModule f) : IsIso f := by
  rw [Ideal.map_top] at hf
  obtain ⟨h1, h2⟩ := hf
  have hb : Function.Bijective f.hom := ⟨fun x y hxy => by
      have := h1 (x - y) (by rw [map_sub, hxy, sub_self]) 1 Submodule.mem_top
      rwa [one_smul, sub_eq_zero] at this,
    fun y => by
      obtain ⟨x, hx⟩ := h2 y 1 Submodule.mem_top
      exact ⟨x, by rw [hx, one_smul]⟩⟩
  exact (LinearEquiv.toModuleIso (LinearEquiv.ofBijective f.hom hb)).isIso_hom

/-- For `I = ⊤` (almost isomorphisms are isomorphisms) `L^a_{S/R}` carries no less than
`L_{S/R}`: a functor out of the almost category takes it back to `L_{S/R}`.
Catalogue: nt-con-almost-cotangent-complex. -/
theorem exists_almostCotangentComplex_top (Q : CommAlgCat.CofibrantResolution
      ((SimplicialObject.const _).obj (CommAlgCat.of R S))) :
    ∃ F : Ideal.AlmostModuleCat.{u, u} ((⊤ : Ideal R).map (algebraMap R S)) ⥤ ModuleCat.{u} S,
      Nonempty (Algebra.almostCotangentComplex ⊤ Q ⋙ F ≅ CommAlgCat.cotangentComplex Q) := by
  have hW : ((⊤ : Ideal R).map (algebraMap R S)).almostIsoModule.IsInvertedBy (𝟭 _) :=
    fun _ _ f hf => isIso_of_almostIsoModule_top f hf
  refine ⟨Localization.Construction.lift (𝟭 _) hW, ⟨?_⟩⟩
  exact Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (Localization.Construction.fac (𝟭 _) hW)) ≪≫
    Functor.rightUnitor _

/-- Degenerate case `I = ⊥` (every map is an almost isomorphism): every term of `L^a_{S/R}` is
isomorphic to `0ᵃ`, the almostification of the zero module.
Catalogue: nt-con-almost-cotangent-complex. -/
theorem almostCotangentComplex_bot (Q : CommAlgCat.CofibrantResolution
      ((SimplicialObject.const _).obj (CommAlgCat.of R S))) (n : SimplexCategoryᵒᵖ) :
    IsIso ((Ideal.almostificationModule ((⊥ : Ideal R).map (algebraMap R S))).map
      (0 : (CommAlgCat.cotangentComplex Q).obj n ⟶ ModuleCat.of S PUnit)) := by
  have hW : ((⊥ : Ideal R).map (algebraMap R S)).almostIsoModule
      (0 : (CommAlgCat.cotangentComplex Q).obj n ⟶ ModuleCat.of S PUnit) := by
    rw [Ideal.map_bot]
    refine ⟨fun x _ ε hε => ?_, fun y ε hε => ⟨0, ?_⟩⟩
    · rw [(Ideal.mem_bot).1 hε, zero_smul]
    · rw [(Ideal.mem_bot).1 hε, zero_smul]
  exact MorphismProperty.Q_inverts _ _ hW

end Cotangent

end AdicAlmostSanity
