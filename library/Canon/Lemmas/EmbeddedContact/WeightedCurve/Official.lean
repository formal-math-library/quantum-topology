/-
The almost complex structure of a symplectisation is tamed.
-/
import Canon.Lemmas.EmbeddedContact.Ends.PulledStructure
import Canon.Lemmas.EmbeddedContact.Stable.CurveEquation
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Structure

/-!
# Symplectisations are tamed

The almost complex structure of the symplectisation of a contact manifold is tamed by the contact
form, and its holomorphic curves and currents are the usual ones.

## Main results

* `EmbeddedContact.isTamedStructure_complexStructure`: the structure is tamed.
* `EmbeddedContact.isTamedCurrent_complexStructure`: its currents are holomorphic currents.
-/

open scoped Manifold ContDiff
open Set Manifold3 FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}

/-- A two-form does not see the parts along a vector in its kernel. -/
theorem apply_add_smul_of_apply_eq_zero (η : Space [⋀^Fin 2]→L[ℝ] ℝ) {R : Space}
    (hR : ∀ v, η ![R, v] = 0) (v w : Space) (a b : ℝ) : η ![v + a • R, w + b • R] = η ![v, w] := by
  have h1 (v w : Space) (a : ℝ) : η ![v + a • R, w] = η ![v, w] :=
    (η.toAlternatingMap.map_vecCons_add ![w] v (a • R)).trans <| by
      rw [η.toAlternatingMap.map_vecCons_smul ![w] a R]
      exact (congrArg (fun c => η ![v, w] + a • c) (hR w)).trans (by rw [smul_zero, add_zero])
  have h2 (v w : Space) : η ![v, w] = -η ![w, v] := by
    have h2 := η.toAlternatingMap.map_swap ![w, v] (show (0 : Fin 2) ≠ 1 by decide)
    have h3 : (![w, v] ∘ Equiv.swap (0 : Fin 2) 1) = ![v, w] :=
      funext fun i => by fin_cases i <;> rfl
    rwa [h3] at h2
  rw [h1, h2, h1, ← h2]

section Stable

variable (hS : IsStableStructure α (Manifold.extDeriv (𝓡 3) α) (reebVector α) J)
include hS

/-- **The structure of a symplectisation** is tamed by the contact form. -/
theorem IsStableStructure.isTamedStructure_complexStructure :
    IsTamedStructure α (complexStructure α J) := by
  have h1 (x : M) : complexStructure α J x (1, 0) = (0, reebVector α x) :=
    (invariantStructure_height x 1).trans (Prod.ext rfl (one_smul ℝ _))
  refine ⟨⟨hS.contDiffOn_chartStructure, hS.invariantStructure_apply_apply⟩, fun x => ?_,
    fun x w hw => ?_⟩
  · rw [h1]
    exact ⟨rfl, hS.form_field x, hS.extDeriv_field x⟩
  · rw [h1] at hw
    let L : Space →L[ℝ] Space := J x
    let R : Space := reebVector α x
    let c := contactCovector α x w.2
    have h2 : contactCovector α x (w.2 - c • R) = 0 := by
      rw [map_sub, map_smul, contactCovector_apply x R, show α x (fun _ => R) = 1 from
        hS.form_field x, smul_eq_mul, mul_one, sub_self]
    have h3 : L (w.2 - c • R) = L w.2 := by
      rw [map_sub, map_smul, show L R = 0 from hS.complex_field x, smul_zero, sub_zero]
    refine lt_of_lt_of_eq (hS.area_pos x (w.2 - c • R) ((contactCovector_apply x _).symm.trans h2)
      (sub_ne_zero.2 (hw c))) ?_
    refine (apply_add_smul_of_apply_eq_zero _ (hS.extDeriv_field x) (w.2 - c • R)
      (L (w.2 - c • R)) c w.1).symm.trans ?_
    rw [h3, sub_add_cancel, add_comm]
    rfl

/-- **Holomorphic maps** are the maps with complex linear differential. -/
theorem IsStableStructure.isHolomorphicAt_iff {u : Parametrisation M} {z : u.Domain} :
    u.IsHolomorphicAt α J z ↔ ∀ h, curveDeriv u z (Complex.I * h) =
      complexStructure α J (u.map z).2 (curveDeriv u z h) := by
  refine ⟨fun hz h => (complexStructure_curveDeriv hS hz h).symm, fun hz h => ⟨?_, fun w => ?_⟩⟩
  · exact (congrArg Prod.fst (hz h)).trans (congrArg Neg.neg (contactCovector_apply _ _))
  · let L : Space →L[ℝ] Space := J (u.map z).2
    let R : Space := reebVector α (u.map z).2
    have h1 : u.projDeriv z (Complex.I * h) = u.heightDeriv z h • R + L (u.projDeriv z h) :=
      congrArg Prod.snd (hz h)
    have h2 := apply_add_smul_of_apply_eq_zero _ (hS.extDeriv_field (u.map z).2) 0 w
      (u.heightDeriv z h) 0
    have h3 : u.projDeriv z (Complex.I * h) - L (u.projDeriv z h) =
        0 + u.heightDeriv z h • R := by rw [h1, add_sub_cancel_right, zero_add]
    have h4 (w : Space) : w + (0 : ℝ) • R = w := by rw [zero_smul, add_zero]
    exact (congrArg₂ (fun v w : Space => Manifold.extDeriv (𝓡 3) α (u.map z).2 ![v, w]) h3
      (h4 w).symm).trans (h2.trans ((Manifold.extDeriv (𝓡 3) α (u.map z).2).map_coord_zero 0 rfl))

/-- **Holomorphic curves** for the structure of the symplectisation are the usual ones. -/
theorem IsStableStructure.isTamedCurve_iff {u : Parametrisation M} :
    u.IsTamedCurve α (complexStructure α J) ↔ u.IsCurve α J := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  have h1 : (∀ z ∈ u.interior, u.IsHolomorphicAt α J z) ↔ ∀ z ∈ u.interior, ∀ h,
      curveDeriv u z (Complex.I * h) = complexStructure α J (u.map z).2 (curveDeriv u z h) :=
    forall₂_congr fun z _ => hS.isHolomorphicAt_iff
  rw [h1]
  refine and_congr_right fun h => and_congr_right fun _ => exists_congr fun z =>
    and_congr_right fun hz => and_congr_right fun _ => ⟨fun h0 v h2 h3 => ?_, fun h2 h0 => ?_⟩
  · by_contra hne
    refine h0 (ContinuousLinearMap.ext fun w => ?_)
    have h4 : curveDeriv u z v = 0 := Prod.ext h2 h3
    have h5 : w = (w / v).re • v + (w / v).im • (Complex.I * v) := by
      rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul, Complex.re_add_im,
        div_mul_cancel₀ _ hne]
    rw [h5, map_add, map_smul, map_smul, h z hz, h4, map_zero, smul_zero, smul_zero, add_zero]
    rfl
  · exact one_ne_zero (h2 1 (congrArg (fun L => (L 1).1) h0) (congrArg (fun L => (L 1).2) h0))

/-- **Holomorphic currents** for the structure of the symplectisation are the usual ones. -/
theorem IsStableStructure.isTamedCurrent_iff {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} :
    IsTamedCurrent α (complexStructure α J) p m 𝒞 ↔ IsCurrent α J p m 𝒞 := by
  refine ⟨fun ⟨u, P, N, h, hp, hm⟩ => ⟨u, fun k => hS.isTamedCurve_iff.1 (h k).1,
    fun k => (h k).2.1, P, N, fun k => (h k).2.2, hp, hm⟩, fun ⟨u, h, h', P, N, h'', hp, hm⟩ =>
      ⟨u, P, N, fun k => ⟨hS.isTamedCurve_iff.2 (h k), h' k, h'' k⟩, hp, hm⟩⟩

end Stable

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
include hα hJ

/-- **The structure of a symplectisation** is tamed by the contact form. -/
theorem isTamedStructure_complexStructure : IsTamedStructure α (complexStructure α J) :=
  (isStableStructure_of_isContactForm hα hJ).isTamedStructure_complexStructure

/-- **Holomorphic currents** for the structure of a symplectisation are the usual ones. -/
theorem isTamedCurrent_complexStructure {p m : Set M →₀ ℕ} {𝒞 : Set (ℝ × M) →₀ ℕ} :
    IsTamedCurrent α (complexStructure α J) p m 𝒞 ↔ IsCurrent α J p m 𝒞 :=
  (isStableStructure_of_isContactForm hα hJ).isTamedCurrent_iff

end EmbeddedContact
