import Canon.AlgebraicGeometry.Perverse.LocalMonodromy
import Canon.Lemmas.ComplementaryLemmas.LocalGalois.Infinite
import Canon.Lemmas.ComplementaryLemmas.LocalGalois.ProP
import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# The local Galois group of a henselian trait

`traitGroup R K Ks p` is the local Galois group of a henselian discrete valuation ring `R` with
perfect residue field of characteristic `p`: the laws of its upper numbering are proved, so that
`LocalGaloisGroup.ofHenselianTrait` needs no further hypothesis; `laurentGaloisGroup k Ks p` is the
case of the field `k((t))` of Laurent series over a perfect field `k` of characteristic `p`. Over an
extension of `ℚ_ℓ`, `ℓ ≠ p`, the wild inertia of any local Galois group acts through a finite
quotient on every finite-dimensional continuous representation.
-/

universe u

open scoped PowerSeries

noncomputable section

namespace ComplementaryLemmas.LocalGalois

/-- The local Galois group of the henselian trait `Spec R`, with the upper numbering. -/
def traitGroup (R K Ks : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [PerfectField (IsLocalRing.ResidueField R)] [Field K] [Algebra R K]
    [IsFractionRing R K] [Field Ks] [Algebra K Ks] [Algebra R Ks] [IsScalarTower R K Ks]
    [IsSepClosure K Ks] (p : ℕ) [hp : Fact p.Prime] [h : CharP (IsLocalRing.ResidueField R) p] :
    LocalGaloisGroup.{u} :=
  haveI : IsGalois K Ks := IsSepClosure.isGalois
  LocalGaloisGroup.ofHenselianTrait R K Ks p hp.out h antitone_upperNumbering
    isClosed_upperNumbering normal_upperNumbering
    (fun _ hv => upperNumbering_eq_iInf (by linarith)) iInf_upperNumbering
    fun _ hg _ hU h1 => exists_pow_pow_mem (by
      rw [← IsLocalRing.residue_eq_zero_iff, map_natCast, CharP.cast_eq_zero]) hg hU h1

/-- The ring `k[[t]]` of power series over a field is henselian. -/
theorem henselianLocalRing_powerSeries (k : Type u) [Field k] : HenselianLocalRing k⟦X⟧ where
  is_henselian f hf a₀ h₁ h₂ := by
    rw [PowerSeries.maximalIdeal_eq_span_X] at h₁ ⊢
    exact HenselianRing.is_henselian f hf a₀ h₁ (h₂.map _)

/-- The Galois group of the field `k((t))` of Laurent series over a perfect field `k` of
characteristic `p`, for a separable closure `Ks`, with the upper numbering. -/
def laurentGaloisGroup (k Ks : Type u) [Field k] [PerfectField k] [Field Ks]
    [Algebra (LaurentSeries k) Ks] [Algebra k⟦X⟧ Ks] [IsScalarTower k⟦X⟧ (LaurentSeries k) Ks]
    [IsSepClosure (LaurentSeries k) Ks] (p : ℕ) [Fact p.Prime] [CharP k p] : LocalGaloisGroup.{u} :=
  let e := (PowerSeries.residueFieldOfPowerSeries (k := k)).symm
  haveI := henselianLocalRing_powerSeries k
  haveI : PerfectField (IsLocalRing.ResidueField k⟦X⟧) := PerfectField.of_ringEquiv e
  haveI : CharP (IsLocalRing.ResidueField k⟦X⟧) p :=
    charP_of_injective_ringHom (f := e.toRingHom) e.injective p
  traitGroup k⟦X⟧ (LaurentSeries k) Ks p

/-- On a finite-dimensional continuous representation over an extension of `ℚ_ℓ`, `ℓ ≠ p`, the wild
inertia group acts through a finite quotient. -/
theorem isSmoothOnWildInertia (𝒢 : LocalGaloisGroup.{u}) {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : 𝒢.p ≠ ℓ)
    {E : Type u} [NormedField E] [IsUltrametricDist E] [NormedAlgebra ℚ_[ℓ] E] {V : Type u}
    [AddCommGroup V] [Module E V] [FiniteDimensional E V] (ρ : Representation E 𝒢.G V)
    (hρ : ∀ (v : V) (f : V →ₗ[E] E), Continuous fun g => f (ρ g v)) :
    𝒢.IsSmoothOnWildInertia (MonoidHom.id _) ρ := by
  obtain ⟨U, hU, h⟩ := exists_isOpen_forall_eq_one (norm_natCast_eq_one E 𝒢.prime hℓ) ρ hρ
  exact ⟨U, hU, fun g hg hgU => h g hgU (𝒢.isProP g hg)⟩

end ComplementaryLemmas.LocalGalois
