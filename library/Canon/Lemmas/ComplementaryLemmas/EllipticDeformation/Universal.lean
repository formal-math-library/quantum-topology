import Canon.Lemmas.ComplementaryLemmas.EllipticDeformation.PowerSeriesRing
import Canon.Lemmas.ComplementaryLemmas.EllipticDeformation.Transverse
import Canon.Lemmas.ComplementaryLemmas.EllipticDeformation.WittLift
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# The universal deformation of an elliptic curve

Let `k` be a perfect field of characteristic `p`. Every elliptic curve `E` over `k` has a universal
deformation `universalCurve p E` over the ring of power series in one variable over the Witt
vectors of `k`, a complete Noetherian local ring with residue field `k`.

## Main results

* `ComplementaryLemmas.EllipticDeformation.isAdicComplete_maximalIdeal`: the ring is complete.
* `ComplementaryLemmas.EllipticDeformation.map_universalCurve`: the reduction of the deformation is `E`.
* `ComplementaryLemmas.EllipticDeformation.existsUnique_universalCurve`: the deformation is universal.
-/

open PowerSeries WeierstrassCurve

namespace ComplementaryLemmas.EllipticDeformation

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k]

/-- The map from the power series over the Witt vectors of a field to the field. -/
noncomputable def residue : PowerSeries (WittVector p k) →+* k :=
  WittVector.constantCoeff.comp constantCoeff

theorem residue_comp_C : (residue p k).comp C = WittVector.constantCoeff := by
  ext a
  simp [residue]

theorem residue_X : residue p k X = 0 := by
  simp [residue]

theorem residue_surjective : Function.Surjective (residue p k) :=
  (WittVector.constantCoeff_surjective p).comp constantCoeff_surj

/-- **The ring of power series over the Witt vectors is complete.** -/
theorem isAdicComplete_maximalIdeal [PerfectField k] [CharP k p] :
    IsAdicComplete (IsLocalRing.maximalIdeal (PowerSeries (WittVector p k)))
      (PowerSeries (WittVector p k)) := by
  have h := isAdicComplete_powerSeries (I := Ideal.span {(p : WittVector p k)})
  rwa [← WittVector.ker_constantCoeff, RingHom.comap_ker, ← residue,
    IsLocalRing.ker_eq_maximalIdeal _ (residue_surjective p k)] at h

variable {k}

/-- A lift of a Weierstrass curve to the Witt vectors. -/
noncomputable def wittCurve (E : WeierstrassCurve k) : WeierstrassCurve (WittVector p k) where
  a₁ := WittVector.teichmuller p E.a₁
  a₂ := WittVector.teichmuller p E.a₂
  a₃ := WittVector.teichmuller p E.a₃
  a₄ := WittVector.teichmuller p E.a₄
  a₆ := WittVector.teichmuller p E.a₆

/-- The universal deformation of an elliptic curve. -/
noncomputable def universalCurve (E : WeierstrassCurve k) :
    WeierstrassCurve (PowerSeries (WittVector p k)) :=
  deform ((wittCurve p E).map C) X

theorem map_wittCurve (E : WeierstrassCurve k) :
    (wittCurve p E).map WittVector.constantCoeff = E := by
  ext <;> exact WittVector.teichmuller_coeff_zero p _

/-- The universal deformation is a deformation. -/
theorem map_universalCurve (E : WeierstrassCurve k) :
    (universalCurve p E).map (residue p k) = E := by
  have h : ((wittCurve p E).map C).map (residue p k) = E := by
    rw [WeierstrassCurve.map_map]
    exact map_wittCurve p E
  rw [universalCurve, map_deform, h, residue_X, deform_zero]

variable [PerfectField k] [CharP k p] (E : WeierstrassCurve k) [E.IsElliptic]

instance : (universalCurve p E).IsElliptic := by
  have h := (residue_surjective p k).isLocalHom
  refine ⟨isUnit_of_map_unit (residue p k) _ ?_⟩
  rw [← WeierstrassCurve.map_Δ, map_universalCurve]
  exact E.isUnit_Δ

/-- **The universal deformation of an elliptic curve over a perfect field.** -/
theorem existsUnique_universalCurve {A : Type*} [CommRing A] [IsLocalRing A] [IsArtinianRing A]
    {r : A →+* k} (hr : Function.Surjective r) {D : WeierstrassCurve A} {c : VariableChange k}
    (hc : c • D.map r = E) :
    ∃! φ : PowerSeries (WittVector p k) →+* A, r.comp φ = residue p k ∧
      ∃ c' : VariableChange A, c' • (universalCurve p E).map φ = D ∧ c * c'.map r = 1 := by
  have hloc := hr.isLocalHom
  have hm : IsNilpotent (RingHom.ker r) := by
    rw [IsLocalRing.ker_eq_maximalIdeal r hr, ← IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact IsArtinianRing.isNilpotent_jacobson_bot
  obtain ⟨ψ, hψ, hψuniq⟩ := existsUnique_wittLift (p := p) hr hm
  have hcurve {φ : PowerSeries (WittVector p k) →+* A} (h : φ.comp C = ψ) :
      (universalCurve p E).map φ = deform ((wittCurve p E).map ψ) (φ X) := by
    rw [universalCurve, map_deform, WeierstrassCurve.map_map, h]
  have hnil {x : A} (hx : r x = 0) : IsNilpotent x := by
    obtain ⟨n, hn⟩ := hm
    refine ⟨n, ?_⟩
    simpa [hn] using Ideal.pow_mem_pow ((RingHom.mem_ker).2 hx) n
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : VariableChange A, c₀.map r = c := by
    obtain ⟨u, hu⟩ := IsLocalRing.surjective_units_map_of_local_ringHom r hr hloc c.u
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, d, hd⟩ := hr c.r, hr c.s, hr c.t
    exact ⟨⟨u, a, b, d⟩, VariableChange.ext hu ha hb hd⟩
  have hW : ((wittCurve p E).map ψ).map r = E := by
    rw [WeierstrassCurve.map_map, hψ, map_wittCurve]
  have hD : (c₀ • D).map r = ((wittCurve p E).map ψ).map r := by
    rw [← map_variableChange, hc₀, hc, hW]
  have hE : (((wittCurve p E).map ψ).map r).IsElliptic := by rwa [hW]
  obtain ⟨⟨x, c₁⟩, ⟨hx, hc₁, hc₁D⟩, huniq⟩ := existsUnique_deform r hm hD
  obtain ⟨φ, hφC, hφX⟩ := exists_powerSeriesMap ψ (hnil hx)
  refine ⟨φ, ⟨?_, c₀⁻¹ * c₁, ?_, ?_⟩, fun φ' ⟨h1, c', h2, h3⟩ => ?_⟩
  · refine powerSeriesMap_ext ?_ ?_ ?_
    · rw [RingHom.comp_assoc, hφC, hψ, residue_comp_C]
    · rw [RingHom.comp_apply, hφX, hx, residue_X]
    · rw [RingHom.comp_apply, hφX, hx]
      exact IsNilpotent.zero
  · rw [hcurve hφC, hφX, mul_smul, hc₁D, inv_smul_smul]
  · have h1 := map_mul (VariableChange.mapHom r) c₀⁻¹ c₁
    rw [map_inv] at h1
    change _ = (c₀.map r)⁻¹ * c₁.map r at h1
    rw [hc₀, hc₁, mul_one] at h1
    exact mul_eq_one_iff_eq_inv'.2 h1
  · have hφ'C : φ'.comp C = ψ :=
      hψuniq _ ((congrArg (RingHom.comp · C) h1).trans (residue_comp_C p k))
    have hφ'X : r (φ' X) = 0 := (RingHom.congr_fun h1 X).trans (residue_X p k)
    have h4 := huniq (φ' X, c₀ * c') ⟨hφ'X, ?_, ?_⟩
    · exact powerSeriesMap_ext (hφ'C.trans hφC.symm) ((Prod.ext_iff.1 h4).1.trans hφX.symm)
        (hnil hφ'X)
    · have h5 := map_mul (VariableChange.mapHom r) c₀ c'
      exact h5.trans ((congrArg (· * c'.map r) hc₀).trans h3)
    · rw [mul_smul, ← hcurve hφ'C, h2]

end ComplementaryLemmas.EllipticDeformation
