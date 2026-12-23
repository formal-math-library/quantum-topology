import Canon.Lemmas.ComplementaryLemmas.DirectImage.Generation
import Mathlib.Algebra.Module.LocalizedModule.Int
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.EssentialFiniteness
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Vector fields and volume forms over the field of fractions

Let `A` be a domain of finite type over a field `k`, with field of fractions `K`. Some functions
`x_i` in `A` are coordinates on `K` (`exists_coordinates`), every derivation of `K` is one of `A` up
to a denominator (`exists_extendDer_eq_smul`), and a form on the derivations of `A` whose degree is
the number of coordinates is a multiple of `dx_1 ∧ … ∧ dx_n` (`exists_eq_mul_det`).
-/

namespace ComplementaryLemmas.DirectImage

open KaehlerDifferential

variable {k A : Type*} (K : Type*) [Field k] [CommRing A] [Algebra k A] [Field K] [Algebra A K]
  [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K]

/-- Some functions in `A` are coordinates on its field of fractions. -/
theorem exists_coordinates (k A : Type*) (K : Type*) [Field k] [CommRing A] [Algebra k A] [Field K]
    [Algebra A K] [IsFractionRing A K] [Algebra k K] [IsScalarTower k A K]
    [Algebra.FiniteType k A] :
    ∃ (n : ℕ) (x : Fin n → A) (d : Fin n → Derivation k K K),
      (∀ i j, d i (algebraMap A K (x j)) = if i = j then 1 else 0) ∧
        ∀ θ : Derivation k K K, (∀ i, θ (algebraMap A K (x i)) = 0) → θ = 0 := by
  have : Algebra.EssFiniteType A K := .of_isLocalization K (nonZeroDivisors A)
  have : Algebra.EssFiniteType k K := Algebra.EssFiniteType.comp k A K
  have hs := (span_range_map_derivation_of_isLocalization k A K (nonZeroDivisors A)).ge
  let b := Module.Basis.ofSpan hs
  let : Fintype _ := FiniteDimensional.fintypeBasisIndex b
  let e := b.reindex (Fintype.equivFin _)
  have hx (i) : ∃ x : A, D k K (algebraMap A K x) = e i := by
    obtain ⟨x, hx⟩ := Module.Basis.ofSpan_subset hs ⟨(Fintype.equivFin _).symm i, rfl⟩
    exact ⟨x, (map_D k k A K x).symm.trans (hx.trans (b.reindex_apply _ _).symm)⟩
  choose x hx using hx
  refine ⟨_, x, fun i => (e.coord i).compDer (D k K), fun i j => ?_, fun θ hθ => ?_⟩
  · change e.coord i (D k K (algebraMap A K (x j))) = _
    rw [hx, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  · have h1 : θ.liftKaehlerDifferential = 0 := e.ext fun i => by
      rw [← hx, Derivation.liftKaehlerDifferential_comp_D, hθ, LinearMap.zero_apply]
    refine Derivation.ext fun a => ?_
    rw [← θ.liftKaehlerDifferential_comp_D, h1]
    rfl

/-- A derivation of `A` extends to the field of fractions. -/
theorem exists_extension (θ : Derivation k A A) :
    ∃ θ' : Derivation k K K, ∀ a, θ' (algebraMap A K a) = algebraMap A K (θ a) := by
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := K) (nonZeroDivisors A)
  refine ⟨(((Algebra.linearMap A K).comp θ.liftKaehlerDifferential).liftBaseChange K ∘ₗ
    (tensorKaehlerEquivOfFormallyEtale k A K).symm.toLinearMap).compDer (D k K), fun a => ?_⟩
  change LinearMap.liftBaseChange K _ ((tensorKaehlerEquivOfFormallyEtale k A K).symm
    (D k K (algebraMap A K a))) = _
  rw [tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap, LinearMap.liftBaseChange_tmul, one_smul,
    LinearMap.comp_apply, Derivation.liftKaehlerDifferential_comp_D]
  rfl

omit [Algebra k A] [IsScalarTower k A K] in
/-- A derivation of the field of fractions is determined on `A`. -/
theorem ext_fraction {D D' : Derivation k K K}
    (h : ∀ a : A, D (algebraMap A K a) = D' (algebraMap A K a)) : D = D' := by
  refine Derivation.ext fun a => ?_
  obtain ⟨a, s, -, rfl⟩ := IsFractionRing.div_surjective (A := A) a
  rw [Derivation.leibniz_div, Derivation.leibniz_div, h, h]

/-- The extension of derivations of `A` to the field of fractions. -/
noncomputable def extendDer : Derivation k A A →ₗ[A] Derivation k K K where
  toFun θ := (exists_extension K θ).choose
  map_add' θ η := ext_fraction (A := A) K fun a => by
    rw [(exists_extension K (θ + η)).choose_spec, Derivation.add_apply, Derivation.add_apply,
      (exists_extension K θ).choose_spec, (exists_extension K η).choose_spec, map_add]
  map_smul' b θ := ext_fraction (A := A) K fun a => by
    rw [(exists_extension K (b • θ)).choose_spec, RingHom.id_apply, Derivation.smul_apply,
      Derivation.smul_apply, (exists_extension K θ).choose_spec, smul_eq_mul, map_mul,
      Algebra.smul_def]

/-- The extension of a derivation agrees with it on `A`. -/
theorem extendDer_apply (θ : Derivation k A A) (a : A) :
    extendDer K θ (algebraMap A K a) = algebraMap A K (θ a) :=
  (exists_extension K θ).choose_spec a

/-- The extension of derivations respects brackets. -/
theorem extendDer_lie (θ η : Derivation k A A) :
    extendDer K ⁅θ, η⁆ = ⁅extendDer K θ, extendDer K η⁆ := ext_fraction (A := A) K fun a => by
  rw [extendDer_apply, Derivation.commutator_apply, Derivation.commutator_apply, extendDer_apply,
    extendDer_apply, extendDer_apply, extendDer_apply, map_sub]

/-- The extension of derivations is injective. -/
theorem extendDer_injective : Function.Injective (extendDer (k := k) (A := A) K) := fun θ η h =>
  Derivation.ext fun a => IsFractionRing.injective A K (by
    rw [← extendDer_apply, ← extendDer_apply, h])

/-- A derivation of the field of fractions is one of `A`, up to a denominator. -/
theorem exists_extendDer_eq_smul [Module.FinitePresentation A (Ω[A⁄k])] (D : Derivation k K K) :
    ∃ (s : nonZeroDivisors A) (θ : Derivation k A A), extendDer K θ = s • D := by
  let d : Derivation k A K := D.compAlgebraMap A
  obtain ⟨E, s, h⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule
    (nonZeroDivisors A) (Algebra.linearMap A K) d.liftKaehlerDifferential
  refine ⟨s, E.compDer (KaehlerDifferential.D k A), ext_fraction (A := A) K fun a => ?_⟩
  have h1 := LinearMap.congr_fun h (KaehlerDifferential.D k A a)
  rw [LinearMap.comp_apply, LinearMap.smul_apply, d.liftKaehlerDifferential_comp_D] at h1
  rw [extendDer_apply]
  exact h1

/-- The derivations of the field of fractions are a localisation of those of `A`. -/
theorem isLocalizedModule_extendDer [Module.FinitePresentation A (Ω[A⁄k])] :
    IsLocalizedModule (nonZeroDivisors A) (extendDer (k := k) (A := A) K) where
  map_units s := by
    have := (algebraMap A K).domain_nontrivial
    have hs : algebraMap A K s ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
    refine (Module.End.isUnit_iff _).2 ⟨fun D D' h => ?_, fun D => ⟨(algebraMap A K s)⁻¹ • D, ?_⟩⟩
    · refine Derivation.ext fun a => mul_left_cancel₀ hs ?_
      have h1 := DFunLike.congr_fun h a
      simpa [Algebra.smul_def] using h1
    · refine Derivation.ext fun a => ?_
      change s.1 • ((algebraMap A K s)⁻¹ * D a) = D a
      rw [Algebra.smul_def, mul_inv_cancel_left₀ hs]
  surj D := by
    obtain ⟨s, θ, h⟩ := exists_extendDer_eq_smul (A := A) K D
    exact ⟨⟨θ, s⟩, h.symm⟩
  exists_of_eq h := ⟨1, by rw [extendDer_injective K h]⟩

/-- The rank of the module of derivations is the number of coordinates. -/
theorem finrank_derivation [Module.FinitePresentation A (Ω[A⁄k])] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {x : ι → K} {d : ι → Derivation k K K}
    (hx : ∀ i j, d i (x j) = if i = j then 1 else 0)
    (hgen : ∀ θ : Derivation k K K, (∀ i, θ (x i) = 0) → θ = 0) :
    Module.finrank A (Derivation k A A) = Fintype.card ι := by
  have := isLocalizedModule_extendDer (k := k) (A := A) K
  rw [← IsLocalizedModule.finrank_eq (nonZeroDivisors A) (extendDer (k := k) (A := A) K) le_rfl,
    ← IsLocalization.finrank_eq K (nonZeroDivisors A) (N := Derivation k K K) le_rfl,
    Module.finrank_eq_card_basis (derivationBasis hx hgen)]

/-- A form on the derivations of `A` whose degree is the number of coordinates `x_i` is a multiple
of `dx_1 ∧ … ∧ dx_n` over the field of fractions. -/
theorem exists_eq_mul_det [Module.FinitePresentation A (Ω[A⁄k])] {n : ℕ} {x : Fin n → A}
    {d : Fin n → Derivation k K K}
    (hx : ∀ i j, d i (algebraMap A K (x j)) = if i = j then 1 else 0)
    (hgen : ∀ θ : Derivation k K K, (∀ i, θ (algebraMap A K (x i)) = 0) → θ = 0)
    (ω : Derivation k A A [⋀^Fin n]→ₗ[A] A) :
    ∃ c : K, ∀ v : Fin n → Derivation k A A, algebraMap A K (ω v) =
      c * (derivationBasis (x := algebraMap A K ∘ x) hx hgen).det fun i => extendDer K (v i) := by
  have := isLocalizedModule_extendDer (k := k) (A := A) K
  obtain ⟨s, hs⟩ := IsLocalizedModule.exist_integer_multiples_of_finite (nonZeroDivisors A)
    (extendDer (k := k) (A := A) K) d
  choose θ hθ using hs
  let f : (Fin n → A) →ₗ[A] Derivation k A A := Fintype.linearCombination A θ
  have h1 (v : Derivation k A A) : f (fun j => v (x j)) = s.1 • v := by
    refine extendDer_injective K ?_
    rw [Fintype.linearCombination_apply, map_sum, map_smul,
      derivation_eq_sum hx hgen (extendDer K v), Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [extendDer_apply, map_smul, hθ, algebraMap_smul, smul_comm]
  have h2 (v : Fin n → Derivation k A A) :
      s.1 ^ n * ω v = ω θ * (Matrix.of fun i j => v i (x j)).det := by
    have h3 := DFunLike.congr_fun ((ω.compLinearMap f).eq_smul_basis_det (Pi.basisFun A (Fin n)))
      fun i j => v i (x j)
    rw [AlternatingMap.smul_apply, Pi.basisFun_det_apply, AlternatingMap.compLinearMap_apply,
      AlternatingMap.compLinearMap_apply, smul_eq_mul] at h3
    have h4 (i) : f (Pi.basisFun A (Fin n) i) = θ i := by
      rw [Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]
    simp only [h1, h4] at h3
    have h5 := ω.map_smul_univ (fun _ => s.1) v
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h5
    exact h5.symm.trans h3
  have hs0 : algebraMap A K s ≠ 0 := by
    have := (algebraMap A K).domain_nontrivial
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.2
  refine ⟨algebraMap A K (ω θ) / algebraMap A K s ^ n, fun v => ?_⟩
  have h6 : (derivationBasis (x := algebraMap A K ∘ x) hx hgen).det (fun i => extendDer K (v i)) =
      algebraMap A K (Matrix.of fun i j => v i (x j)).det := by
    rw [derivationBasis_det_apply, RingHom.map_det, ← Matrix.det_transpose]
    exact congrArg Matrix.det (Matrix.ext fun i j => extendDer_apply K (v i) (x j))
  rw [h6, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero n hs0), ← map_mul, ← h2, map_mul, map_pow,
    mul_comm]

end ComplementaryLemmas.DirectImage
