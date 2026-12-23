import Canon.AlgebraicGeometry.Perverse.LocalConstant
import Canon.Lemmas.ComplementaryLemmas.LocalTrait.ContinuousRepresentation
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Topology.Instances.ZMod

open CategoryTheory Module LocalGaloisGroup PowerSeries ComplementaryLemmas.LocalTrait

noncomputable section

namespace TripletWidening

/-- `2` is prime: `ZMod 2 = 𝔽₂` is a field.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- `3` is prime: `ZMod 3 = 𝔽₃` is a field.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance fact_prime_three : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- `{±1}` with the discrete topology.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5),
paragraph beginning 'Plus précisément, considérons les triplets (T,K,ω)'.

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def C₂ : Type := ℤˣ

/-- The group law of `C₂`, that of `ℤˣ`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance : CommGroup C₂ := inferInstanceAs (CommGroup ℤˣ)

/-- The discrete topology on `C₂`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance : TopologicalSpace C₂ := ⊥

/-- `C₂` is discrete.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance : DiscreteTopology C₂ := ⟨rfl⟩

/-- `C₂` is finite.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance : Finite C₂ := inferInstanceAs (Finite ℤˣ)

/-- The generator `-1` of `C₂`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def g₀ : C₂ := (-1 : ℤˣ)

/-- Every element of `C₂` squares to `1`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem C₂_sq (g : C₂) : g ^ 2 = 1 := Int.units_sq g

/-- The generator of `C₂` is not `1`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem g₀_ne_one : g₀ ≠ 1 := by
  show (-1 : ℤˣ) ≠ 1
  decide

/-- `G = C₂` with one jump of the upper-numbering filtration, at `1`; `p = 2`: wild, `I = P = G`,
the shape of the Galois group of `y² + y = t⁻¹` over `𝔽₂((t))`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
abbrev toy : LocalGaloisGroup.{0} where
  G := C₂
  p := 2
  prime := Nat.prime_two
  ramification v := if v ≤ 1 then ⊤ else ⊥
  antitone v w hvw := by
    dsimp only
    split_ifs with h₁ h₂ <;>
      first | exact le_rfl | exact le_top | exact bot_le | exact absurd (hvw.trans h₁) h₂
  isClosed _ := isClosed_discrete _
  normal _ := ⟨fun n hn g => by rwa [mul_comm g n, mul_inv_cancel_right]⟩
  leftContinuous v hv := by
    by_cases h : v ≤ 1
    · rw [if_pos h]
      exact (eq_top_iff.2 (le_iInf fun w => by
        simp only [show (w : ℝ) ≤ 1 from (Set.mem_Iio.1 w.2).le.trans h, ↓reduceIte,
          Std.le_refl])).symm
    · rw [if_neg h]
      replace h := not_le.1 h
      refine (eq_bot_iff.2 (iInf_le_of_le ⟨(1 + v) / 2, Set.mem_Iio.2 (by linarith)⟩ ?_)).symm
      simp only [show ¬ (1 + v) / 2 ≤ 1 by linarith, ↓reduceIte, Std.le_refl]
  separated := eq_bot_iff.2 (iInf_le_of_le 2
    (by simp only [show ¬ (2 : ℝ) ≤ 1 by norm_num, ↓reduceIte, Std.le_refl]))
  isProP g _ U _ hU := ⟨1, by rw [pow_one, C₂_sq]; exact hU⟩

/-- The group of order `1`, with the discrete topology.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def C₁ : Type := Unit

/-- The group law of `C₁`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance : CommGroup C₁ := inferInstanceAs (CommGroup Unit)

/-- The discrete topology on `C₁`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance : TopologicalSpace C₁ := ⊥

/-- `C₁` is discrete.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance : DiscreteTopology C₁ := ⟨rfl⟩

/-- `C₁` is finite.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance : Finite C₁ := inferInstanceAs (Finite Unit)

/-- `C₁` has one element.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance : Subsingleton C₁ := inferInstanceAs (Subsingleton Unit)

/-- The local Galois group of order `1` (every `G^{(v)} = 1`), `p = 2`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
abbrev trivialGroup : LocalGaloisGroup.{0} where
  G := C₁
  p := 2
  prime := Nat.prime_two
  ramification _ := ⊥
  antitone _ _ _ := le_rfl
  isClosed _ := isClosed_discrete _
  normal _ := Subgroup.normal_bot
  leftContinuous v hv := by
    have : Nonempty (Set.Iio v) := ⟨⟨0, hv⟩⟩
    exact iInf_const.symm
  separated := iInf_const
  isProP g _ U _ hU := ⟨0, by rw [Subsingleton.elim (g ^ 2 ^ 0) 1]; exact hU⟩

/-- Over a discrete `G`, `P` acts on every module through a finite quotient.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem isSmooth_of_discrete (𝒢 : LocalGaloisGroup.{0}) [DiscreteTopology 𝒢.G] {E V : Type}
    [Field E] [AddCommGroup V] [Module E V] (ρ : Representation E 𝒢.G V) :
    𝒢.IsSmoothOnWildInertia (MonoidHom.id _) ρ :=
  ⟨⊥, isOpen_discrete _, fun h _ hh => by
    rw [show h = 1 from Subgroup.mem_bot.1 hh, map_one]⟩

/-- `C₂ → 𝔽₃`, `±1 ↦ ±1`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def sgn₃ : C₂ →* ZMod 3 :=
  (Units.coeHom (ZMod 3)).comp (Units.map (Int.castRingHom (ZMod 3)).toMonoidHom)

/-- The sign character of `C₂` on `𝔽₃`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def sign₃ : Representation (ZMod 3) C₂ (ZMod 3) :=
  (Algebra.lmul (ZMod 3) (ZMod 3)).toRingHom.toMonoidHom.comp sgn₃

/-- The sign character over `𝔽₃` is not trivial: `g₀` acts by `-1 ≠ 1`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem sign₃_g₀ : sign₃ g₀ 1 = -1 := by
  show ((((-1 : ℤˣ) : ℤ) : ZMod 3)) * 1 = -1
  decide

/-- `p = 2` is invertible in `𝔽₃`: the source's `ℓ ≠ p`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem toy_p_ne_zero : (toy.p : ZMod 3) ≠ 0 := by
  show ((2 : ℕ) : ZMod 3) ≠ 0
  decide

/-- `p = 2` is invertible in `𝔽₃`, for the group of order `1`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem trivialGroup_p_ne_zero : (trivialGroup.p : ZMod 3) ≠ 0 := by
  show ((2 : ℕ) : ZMod 3) ≠ 0
  decide

/-- `j_! sign` over `𝔽₃` on `toy`: local monodromy the sign character, stalk `0`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
abbrev jShriekSign : toy.TraitSheaf (ZMod 3) :=
  TraitSheaf.jShriek (FDRep.of sign₃) toy_p_ne_zero (isSmooth_of_discrete _ _)
    (isContinuousLinear_of_discrete _)

/-- `j_! 𝔽₃` on the group of order `1`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
abbrev jShriekOne : trivialGroup.TraitSheaf (ZMod 3) :=
  TraitSheaf.jShriek (FDRep.of (Representation.trivial (ZMod 3) C₁ (ZMod 3)))
    trivialGroup_p_ne_zero (isSmooth_of_discrete _ _) (isContinuousLinear_of_discrete _)

section Trait

/-- `R = 𝔽₂[[t]]`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
abbrev R₂ : Type := PowerSeries (ZMod 2)

/-- `K_t = 𝔽₂((t))`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
abbrev K₂ : Type := LaurentSeries (ZMod 2)

/-- `𝔽₂[[t]]` is complete for its maximal ideal.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance : IsAdicComplete (IsLocalRing.maximalIdeal R₂) R₂ := by
  rw [maximalIdeal_eq_span_X]
  infer_instance

/-- `𝔽₂[[t]]` is henselian.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance : HenselianLocalRing R₂ where
  is_henselian f hf a₀ h₁ h₂ :=
    HenselianRing.is_henselian (I := IsLocalRing.maximalIdeal R₂) f hf a₀ h₁ (h₂.map _)

/-- The residue field of `𝔽₂[[t]]` is finite.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance : Finite (IsLocalRing.ResidueField R₂) := by
  have e := RingHom.quotientKerEquivOfSurjective (f := constantCoeff (R := ZMod 2))
    fun a => ⟨C a, by simp only [constantCoeff_C]⟩
  exact Finite.of_equiv _ (e.symm.trans (Ideal.quotEquivOfEq ker_coeff_eq_max_ideal)).toEquiv

/-- `𝔽₂[[t]]` has characteristic `p = 2` of `toy`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance : CharP R₂ toy.p := by
  show CharP (PowerSeries (ZMod 2)) 2
  exact charP_of_injective_ringHom (f := C) C_injective 2

/-- `𝔽₂[[t]]` has characteristic `p = 2` of the group of order `1`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance : CharP R₂ trivialGroup.p := by
  show CharP (PowerSeries (ZMod 2)) 2
  exact charP_of_injective_ringHom (f := C) C_injective 2

/-- `𝔽₂((t))` is a localisation of `𝔽₂[[t]]`, so formally étale over it.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
instance : Algebra.FormallyEtale R₂ K₂ :=
  Algebra.FormallyEtale.of_isLocalization (Rₘ := K₂) (nonZeroDivisors R₂)

attribute [local instance high] Ring.toIntAlgebra

/-- `d/dt : 𝔽₂[[t]] → 𝔽₂((t))`, a `ℤ`-derivation.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def dT : Derivation ℤ R₂ K₂ :=
  (Algebra.linearMap R₂ K₂).compDer ((derivative (ZMod 2)).restrictScalars ℤ)

/-- The differential `dt ∈ Ω¹_{K_t}`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def dt : Ω[K₂⁄ℤ] := KaehlerDifferential.D ℤ K₂ (algebraMap R₂ K₂ X)

/-- `d/dt` on `Ω[K₂⁄ℤ]`: the `K₂`-linear lift of `dT` through `Ω_{K_t} = K_t ⊗ Ω_R`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def ddt : Ω[K₂⁄ℤ] →ₗ[K₂] K₂ :=
  LinearMap.liftBaseChange K₂ dT.liftKaehlerDifferential ∘ₗ
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ R₂ K₂).symm.toLinearMap

/-- `d/dt (df) = f'`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem ddt_D (f : R₂) : ddt (KaehlerDifferential.D ℤ K₂ (algebraMap R₂ K₂ f)) =
    algebraMap R₂ K₂ (derivative (ZMod 2) f) := by
  simp only [ddt, LinearMap.comp_apply, LinearEquiv.coe_coe,
    KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D, one_smul]
  rfl

/-- `dt ≠ 0`: `d/dt` sends it to `1`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem dt_ne_zero : dt ≠ 0 := fun h => by
  have h1 : ddt dt = 1 := by rw [dt, ddt_D, derivative_X, map_one]
  rw [h, map_zero] at h1
  exact zero_ne_one h1

/-- `dt` lies in the line `K_t · dπ` of the uniformiser `π = t`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem dt_mem : ∃ π : R₂, Irreducible π ∧
    dt ∈ Submodule.span K₂ {KaehlerDifferential.D ℤ K₂ (algebraMap R₂ K₂ π)} :=
  ⟨X, X_irreducible, Submodule.mem_span_singleton_self _⟩

/-- The triplet `(Spec 𝔽₂[[t]], j_! sign, dt)` with coefficients `𝔽₃`, on `toy`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5),
paragraph beginning 'Plus précisément, considérons les triplets (T,K,ω)'.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def tripletF₃ : toy.Triplet R₂ K₂ (ZMod 3) := ⟨.single jShriekSign 0, dt, dt_ne_zero, dt_mem⟩

/-- The triplet `(Spec 𝔽₂[[t]], j_! 𝔽₃, dt)` on the local Galois group of order `1`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5),
paragraph beginning 'Plus précisément, considérons les triplets (T,K,ω)'.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
def tripletOne : trivialGroup.Triplet R₂ K₂ (ZMod 3) :=
  ⟨.single jShriekOne 0, dt, dt_ne_zero, dt_mem⟩

/-- Fact (1), the instance is not degenerate: in degree `0` the complex of `tripletF₃` is a
sheaf of generic rank `1` on which the generator of `G` does not act trivially (it acts by `-1`:
`sign₃_g₀`).
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5),
paragraph beginning 'Plus précisément, considérons les triplets (T,K,ω)'.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem tripletF₃_degree_zero : (tripletF₃.complex.X 0).rank = 1 ∧
    (tripletF₃.complex.X 0).localMonodromy.ρ g₀ ≠ LinearMap.id := by
  have hX : tripletF₃.complex.X 0 = jShriekSign := by
    show (if (0 : ℤ) = 0 then jShriekSign else TraitSheaf.zero jShriekSign.p_ne_zero) =
      jShriekSign
    exact if_pos rfl
  rw [hX]
  refine ⟨Module.finrank_self (ZMod 3), fun h => ?_⟩
  have h1 : sign₃ g₀ 1 = 1 := LinearMap.congr_fun h (1 : ZMod 3)
  rw [sign₃_g₀] at h1
  exact absurd h1 (by decide)

/-- Fact (2), coefficients: `𝔽₃` has characteristic `3`, not `0`: it is not the source's
`ℚ_ℓ` (nor `ℚ̄_ℓ`), both of characteristic `0`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5),
paragraph beginning 'Plus précisément, considérons les triplets (T,K,ω)'.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem coefficients_not_charZero : ¬ CharZero (ZMod 3) := fun _ =>
  absurd ((ZMod.ringChar_zmod_n 3).symm.trans ringChar.eq_zero) (by norm_num)

/-- No group is isomorphic both to `toy`'s `G` (order `2`) and to the group of order `1`.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5).

Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem not_both_iso (H : Type) [Group H] :
    ¬ (Nonempty (toy.G ≃* H) ∧ Nonempty (trivialGroup.G ≃* H)) := by
  rintro ⟨⟨e₁⟩, ⟨e₂⟩⟩
  have h : e₂.symm (e₁ g₀) = e₂.symm (e₁ 1) := Subsingleton.elim _ _
  exact g₀_ne_one (e₁.injective (e₂.symm.injective h))

/-- Fact (2), the group: for every extension `K_s` of `K_t = 𝔽₂((t))`, `Gal(K_s/K_t)` is not
isomorphic both to the group of `tripletF₃` and to that of `tripletOne`: at least one of these two
triplets on the one trait `Spec 𝔽₂[[t]]` lives on a group that is not the trait's own.
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5),
paragraph beginning 'Plus précisément, considérons les triplets (T,K,ω)'.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem not_both_galois (Ks : Type) [Field Ks] [Algebra K₂ Ks] :
    ¬ (Nonempty (toy.G ≃* (Ks ≃ₐ[K₂] Ks)) ∧ Nonempty (trivialGroup.G ≃* (Ks ≃ₐ[K₂] Ks))) :=
  not_both_iso _

/-- The widening, whole: `LocalGaloisGroup.Triplet` is inhabited by two triplets on `Spec 𝔽₂[[t]]`
with coefficients `𝔽₃` (characteristic `3`, excluded by the print's `ℚ_ℓ`), over two groups
that are not both `Gal(K_s/K_t)` for any `K_s` (excluded by the print's `G`).
See more: Laumon, Transformation de Fourier (Publ. Math. IHÉS 65, 1987), (3.1.5),
paragraph beginning 'Plus précisément, considérons les triplets (T,K,ω)'.
Catalogue: rt-def-triplet-henselian-trait-complex-differential. -/
theorem triplet_wider : Nonempty (toy.Triplet R₂ K₂ (ZMod 3)) ∧
    Nonempty (trivialGroup.Triplet R₂ K₂ (ZMod 3)) ∧ ¬ CharZero (ZMod 3) ∧
    ∀ (Ks : Type) [Field Ks] [Algebra K₂ Ks],
      ¬ (Nonempty (toy.G ≃* (Ks ≃ₐ[K₂] Ks)) ∧ Nonempty (trivialGroup.G ≃* (Ks ≃ₐ[K₂] Ks))) :=
  ⟨⟨tripletF₃⟩, ⟨tripletOne⟩, coefficients_not_charZero, fun Ks _ _ => not_both_galois Ks⟩

end Trait

end TripletWidening
