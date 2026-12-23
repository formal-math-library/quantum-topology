/-
Landweber exact formal group laws and flat base change.
-/
import Canon.Lemmas.ComplementaryLemmas.Landweber.Additive
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Landweber exactness under flat base change

The base change of a Landweber exact formal group law along a flat ring map, for instance a
localization, is Landweber exact.
-/

noncomputable section

universe u

open CategoryTheory FormalGroup TensorProduct

namespace ComplementaryLemmas.Landweber

/-- A ring map out of a localization is flat if its restriction is flat. -/
theorem flat_of_flat_comp_algebraMap {A S T : Type*} [CommRing A] [CommRing S] [CommRing T]
    [Algebra A S] (M : Submonoid A) [IsLocalization M S] (m : S →+* T)
    (h : (m.comp (algebraMap A S)).Flat) : m.Flat := by
  algebraize [m, m.comp (algebraMap A S)]
  exact (Module.flat_iff_of_isLocalization S M T).mpr h

attribute [local instance] MvPolynomial.algebraMvPolynomial in
/-- A flat ring map induces a flat map of polynomial rings. -/
theorem flat_mvPolynomial_map {R R' σ : Type*} [CommRing R] [CommRing R'] {g : R →+* R'}
    (hg : g.Flat) : (MvPolynomial.map (σ := σ) g).Flat := by
  algebraize [g]
  have h : Algebra.IsPushout R (MvPolynomial σ R) R' (MvPolynomial σ R') := inferInstance
  exact Module.Flat.isBaseChange R (MvPolynomial σ R) R' (MvPolynomial σ R') h.out

variable {R R' : Type u} [CommRing R] [CommRing R']

/-- Landweber exactness is kept by base change along a flat ring map. -/
theorem isLandweberFlat_baseChange {G : FGL R} (hG : G.IsLandweberFlat) {g : R →+* R'}
    (hg : g.Flat) : ((FGL.baseChange g).obj G).IsLandweberFlat := by
  intro L _ F hF φ' hφ'
  obtain ⟨φ, hφ, -⟩ := hF _ G.genericTransport
  obtain ⟨m, hm, hm'⟩ := exists_map_genericCoordinate_eq
    ((algebraMap R' (FGL.CoordinateChangeRing R')).comp g) constantCoeff_genericCoordinate
    isUnit_coeff_one_genericCoordinate
  have h1 : m.comp φ = φ' := by
    refine (hF _ _).unique ?_ hφ'
    have h2 := baseChange_transport m ((FGL.baseChange (algebraMap R _)).obj G)
      FGL.genericCoordinate constantCoeff_genericCoordinate isUnit_coeff_one_genericCoordinate
      (by rw [hm', constantCoeff_genericCoordinate])
      (by rw [hm']; exact isUnit_coeff_one_genericCoordinate)
    rw [baseChange_comp, hφ, FGL.genericTransport, h2, ← baseChange_comp, hm, baseChange_comp]
    simp only [hm']
    rfl
  rw [← h1]
  refine (hG L F hF φ hφ).comp
    (flat_of_flat_comp_algebraMap (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial ℕ R)) m ?_)
  have h3 : m.comp (algebraMap (MvPolynomial ℕ R) (FGL.CoordinateChangeRing R)) =
      (algebraMap (MvPolynomial ℕ R') (FGL.CoordinateChangeRing R')).comp
        (MvPolynomial.map g) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_
    · have h := RingHom.congr_fun hm r
      rw [RingHom.comp_apply, RingHom.comp_apply,
        IsScalarTower.algebraMap_apply R (MvPolynomial ℕ R),
        IsScalarTower.algebraMap_apply R' (MvPolynomial ℕ R')] at h
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_C]
      exact h
    · have h := congrArg (PowerSeries.coeff (i + 1)) hm'
      rw [PowerSeries.coeff_map, coeff_succ_genericCoordinate, coeff_succ_genericCoordinate] at h
      rw [RingHom.comp_apply, RingHom.comp_apply, MvPolynomial.map_X, h]
  rw [h3]
  exact (flat_mvPolynomial_map hg).comp (RingHom.flat_algebraMap_iff.mpr
    (IsLocalization.flat _ (Submonoid.powers (MvPolynomial.X 0 : MvPolynomial ℕ R'))))

/-- The localization of a Landweber exact formal group law is Landweber exact. -/
theorem isLandweberFlat_localization {G : FGL R} (hG : G.IsLandweberFlat) [Algebra R R']
    (M : Submonoid R) [IsLocalization M R'] :
    ((FGL.baseChange (algebraMap R R')).obj G).IsLandweberFlat :=
  isLandweberFlat_baseChange hG (RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat R' M))

end ComplementaryLemmas.Landweber
