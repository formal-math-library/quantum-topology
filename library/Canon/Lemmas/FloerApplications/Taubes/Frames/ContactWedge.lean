/-
The part of a vector of a symplectisation off the contact plane.
-/
import Canon.Lemmas.FloerApplications.Taubes.Frames.ChernDegree
import Canon.Lemmas.FloerApplications.Taubes.Frames.NormalPlanes

/-!
# Combinations of vectors in the contact planes

The contact planes are complex lines in the tangent spaces of a symplectisation.  Two tangent
vectors have a complex combination in the contact plane, which is zero only if they are dependent.

## Main definitions

* `FarFloer.Taubes.reebPart α x`: the part of a vector off the contact plane, a complex number.
* `FarFloer.Taubes.contactWedge α J x e w`: the combination of two vectors in the contact plane.

## Main results

* `FarFloer.Taubes.exists_eq_complexLine`: vectors whose combination vanishes are dependent.
* `FarFloer.Taubes.frameCoord_contactWedge`: the combination of a normal and a tangent vector of a
  holomorphic curve.
-/

universe u

open Complex EmbeddedContact Manifold3 Set
open scoped ContDiff Manifold

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

section Definitions

variable (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)

/-- The complex number `a + b i` for a vector of the symplectisation that is `a ∂/∂s + b R` up to
the contact plane. -/
def reebPart (x : M) : ℝ × Space →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ Space).smulRight (1 : ℂ) +
    ((contactCovector α x).comp (ContinuousLinearMap.snd ℝ ℝ Space)).smulRight I

/-- The combination of two vectors of the symplectisation that lies in the contact plane; it is
complex bilinear and alternating. -/
def contactWedge (x : M) (e w : ℝ × Space) : ℝ × Space :=
  complexLine α J x e (reebPart α x w) - complexLine α J x w (reebPart α x e)

end Definitions

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v : Parametrisation M} {U : Set v.Domain}
  {η ζ : v.Domain → ℝ × Space}

omit [IsManifold (𝓡 3) ∞ M] in
theorem reebPart_apply (x : M) (w : ℝ × Space) :
    reebPart α x w = w.1 + contactCovector α x w.2 * I := by
  simp [reebPart]

section Pointwise

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) (x : M) (e w : ℝ × Space) (c : ℂ)
include hα hJ

theorem reebPart_complexStructure :
    reebPart α x (complexStructure α J x w) = I * reebPart α x w := by
  have h := isComplexPlane hα hJ x
  have h1 : contactCovector α x (complexStructure α J x w).2 = w.1 := by
    change contactCovector α x (w.1 • reebVector α x + (show Space →L[ℝ] Space from J x) w.2) = w.1
    rw [map_add, map_smul, h.apply_reeb, h.apply_structure, smul_eq_mul, mul_one, add_zero]
  have h2 : (complexStructure α J x w).1 = -contactCovector α x w.2 := rfl
  rw [reebPart_apply, reebPart_apply, h1, h2]
  apply Complex.ext <;> simp

theorem reebPart_complexLine : reebPart α x (complexLine α J x w c) = c * reebPart α x w := by
  rw [complexLine_apply, map_add, map_smul, map_smul, reebPart_complexStructure hα hJ, real_smul,
    real_smul, ← mul_assoc, ← add_mul, re_add_im]

theorem reebPart_contactWedge : reebPart α x (contactWedge α J x e w) = 0 := by
  rw [contactWedge, map_sub, reebPart_complexLine hα hJ, reebPart_complexLine hα hJ, mul_comm,
    sub_self]

omit hα hJ in
theorem complexLine_sub : complexLine α J x (e - w) c =
    complexLine α J x e c - complexLine α J x w c := by
  simp only [complexLine_apply, map_sub, smul_sub]
  abel

/-- Combinations are vectors of the contact plane. -/
theorem contactWedge_eq : (0, (contactWedge α J x e w).2) = contactWedge α J x e w :=
  Prod.ext (by
    have h := congrArg re (reebPart_contactWedge hα hJ x e w)
    rw [reebPart_apply] at h
    simpa using h.symm) rfl

theorem contactWedge_complexLine : contactWedge α J x e (complexLine α J x w c) =
    complexLine α J x (contactWedge α J x e w) c := by
  rw [contactWedge, contactWedge, complexLine_sub, reebPart_complexLine hα hJ,
    complexLine_complexLine hα hJ, complexLine_complexLine hα hJ, complexLine_complexLine hα hJ,
    mul_comm c (reebPart α x e)]

theorem contactWedge_complexLine_left : contactWedge α J x (complexLine α J x e c) w =
    complexLine α J x (contactWedge α J x e w) c := by
  rw [contactWedge, contactWedge, complexLine_sub, reebPart_complexLine hα hJ,
    complexLine_complexLine hα hJ, complexLine_complexLine hα hJ, complexLine_complexLine hα hJ,
    mul_comm c (reebPart α x w)]

omit hα hJ in
theorem contactWedge_self : contactWedge α J x w w = 0 := sub_self _

omit hα hJ in
theorem contactWedge_sub (e' : ℝ × Space) : contactWedge α J x (e - e') w =
    contactWedge α J x e w - contactWedge α J x e' w := by
  rw [contactWedge, contactWedge, contactWedge, complexLine_sub, map_sub, map_sub]
  abel

omit hα hJ in
theorem contactWedge_of_reebPart_eq_zero (he : reebPart α x e = 0) :
    contactWedge α J x e w = complexLine α J x e (reebPart α x w) := by
  rw [contactWedge, he, map_zero, sub_zero]

/-- Two vectors whose combination vanishes are dependent. -/
theorem exists_eq_complexLine (hw : w ≠ 0) (h : contactWedge α J x e w = 0) :
    ∃ c, e = complexLine α J x w c := by
  have h1 : complexLine α J x e (reebPart α x w) = complexLine α J x w (reebPart α x e) :=
    sub_eq_zero.1 h
  have hq (c : ℂ) : quotientMap α J x w (complexLine α J x w c) = c := by
    rw [quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ hw, mul_one]
  by_cases h0 : reebPart α x w = 0
  · have h2 := hq (reebPart α x e)
    rw [← h1, h0, map_zero, map_zero] at h2
    have h3 (w : ℝ × Space) (hw : reebPart α x w = 0) : w.1 = 0 ∧ contactCovector α x w.2 = 0 := by
      rw [reebPart_apply] at hw
      exact ⟨by simpa using congrArg re hw, by simpa using congrArg im hw⟩
    obtain ⟨h4, h5⟩ := h3 w h0
    obtain ⟨h6, h7⟩ := h3 e h2.symm
    obtain ⟨a, b, hab⟩ := (isComplexPlane hα hJ x).exists_eq_add h5
      (fun h => hw (Prod.ext h4 h)) e.2
    refine ⟨⟨a, b⟩, ?_⟩
    rw [h7, zero_smul, add_zero] at hab
    have h8 : complexStructure α J x w = (0, (show Space →L[ℝ] Space from J x) w.2) := by
      refine Prod.ext ?_ ?_
      · exact (congrArg (-·) h5).trans neg_zero
      · exact (congrArg (· • reebVector α x + _) h4).trans (by rw [zero_smul, zero_add])
    rw [complexLine_apply, h8]
    refine Prod.ext ?_ hab
    simp [h4, h6]
  · refine ⟨reebPart α x e * (reebPart α x w)⁻¹, ?_⟩
    have h2 := congrArg (fun e => complexLine α J x e (reebPart α x w)⁻¹) h1
    rw [complexLine_complexLine hα hJ, complexLine_complexLine hα hJ, inv_mul_cancel₀ h0] at h2
    rw [mul_comm, ← h2, complexLine_apply]
    simp

end Pointwise

theorem IsSmoothAlong.contMDiffOn_reebPart (hα : IsContactForm o α) (hU : IsOpen U)
    (hη : IsSmoothAlong v η U) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => reebPart α (v.map z).2 (η z)) U :=
  ((hη.1.smul (contMDiffOn_const (c := (1 : ℂ)))).add
    ((hη.contMDiffOn_contactCovector hα.1 hU).smul (contMDiffOn_const (c := I)))).congr
      fun z _ => by simp [reebPart_apply]

theorem IsSmoothAlong.contactWedge (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hU : IsOpen U) (hη : IsSmoothAlong v η U) (hζ : IsSmoothAlong v ζ U) :
    IsSmoothAlong v (fun z => contactWedge α J (v.map z).2 (η z) (ζ z)) U :=
  ((hη.complexLine hα hJ hU (hζ.contMDiffOn_reebPart hα hU)).add hU
    ((hζ.complexLine hα hJ hU (hη.contMDiffOn_reebPart hα hU)).smul hU
      (contMDiffOn_const (c := (-1 : ℝ))))).congr fun z _ => by
        rw [neg_one_smul, ← sub_eq_add_neg]; rfl

/-- The coordinate of a vector of a contact plane is a quotient. -/
theorem frameCoord_eq_quotientMap (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {ψ : (x : M) → TangentSpace (𝓡 3) x} {x : M} (hψ : α x (fun _ => ψ x) = 0) (w : Space) :
    frameCoord α J ψ x w = quotientMap α J x (0, ψ x) (0, w) :=
  (frameCoord_eq ..).trans ((complexQuotient_contact hα hJ x
    ((contactCovector_apply _ _).trans hψ) w).symm.trans (quotientMap_apply ..).symm)

/-- The part of a tangent vector of a holomorphic curve off the contact plane, by the height. -/
theorem reebPart_curveDeriv (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {z : v.Domain}
    (hz : v.IsHolomorphicAt α J z) (h : ℂ) : reebPart α (v.map z).2 (curveDeriv v z h) =
      v.heightDeriv z h - I * v.heightDeriv z (I * h) := by
  have h1 := complexStructure_curveDeriv (isStableStructure_of_isContactForm hα hJ) hz h
  have h2 : -contactCovector α (v.map z).2 (curveDeriv v z h).2 = v.heightDeriv z (I * h) :=
    congrArg Prod.fst h1
  rw [reebPart_apply, ← h2]
  change (v.heightDeriv z h : ℂ) + _ = _
  push_cast
  ring

/-- Tangent parts do not count in combinations with tangent vectors. -/
theorem contactWedge_normalPart (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {z : v.Domain} (hz : v.IsHolomorphicAt α J z) {h : ℂ} (h0 : h ≠ 0) (e : ℝ × Space) :
    contactWedge α J (v.map z).2 (normalPart α J v z e) (curveDeriv v z h) =
      contactWedge α J (v.map z).2 e (curveDeriv v z h) := by
  rw [normalPart_apply hα hJ hz h0, contactWedge_sub, contactWedge_complexLine_left hα hJ,
    contactWedge_self, complexLine_apply, smul_zero, map_zero, smul_zero, add_zero, sub_zero]

/-- The combination of a turned section of the normal planes with a tangent vector, in a frame of
the contact planes. -/
theorem frameCoord_contactWedge (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {z : v.Domain} (hz : v.IsHolomorphicAt α J z) {h : ℂ} (h0 : h ≠ 0)
    {ψ : (x : M) → TangentSpace (𝓡 3) x} (hψ : α (v.map z).2 (fun _ => ψ (v.map z).2) = 0)
    (hψ0 : ψ (v.map z).2 ≠ 0) (c : ℂ) :
    frameCoord α J ψ (v.map z).2 (contactWedge α J (v.map z).2 (complexLine α J (v.map z).2
      (normalPart α J v z (0, ψ (v.map z).2)) c) (curveDeriv v z h)).2 =
        c * (v.heightDeriv z h - I * v.heightDeriv z (I * h)) := by
  obtain ⟨s, hs⟩ : ∃ s : ℝ × Space, s = (0, ψ (v.map z).2) := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := fun h => hψ0 (congrArg Prod.snd (hs.symm.trans h))
  have h1 : reebPart α (v.map z).2 s = 0 := by
    have h2 : contactCovector α (v.map z).2 s.2 = 0 := by
      rw [hs]
      exact (contactCovector_apply _ _).trans hψ
    have h3 : s.1 = 0 := congrArg Prod.fst hs
    rw [reebPart_apply, h2, h3, ofReal_zero, zero_mul, add_zero]
  have h2 := contactWedge_normalPart hα hJ hz h0 s
  rw [contactWedge_of_reebPart_eq_zero _ s _ h1, reebPart_curveDeriv hα hJ hz] at h2
  rw [frameCoord_eq_quotientMap hα hJ hψ]
  have h3 : (contactWedge α J (v.map z).2 (complexLine α J (v.map z).2
      (normalPart α J v z s) c) (curveDeriv v z h)) = complexLine α J (v.map z).2 s
        (c * (v.heightDeriv z h - I * v.heightDeriv z (I * h))) := by
    rw [contactWedge_complexLine_left hα hJ, h2, complexLine_complexLine hα hJ]
  have h4 := (contactWedge_eq hα hJ (v.map z).2 (complexLine α J (v.map z).2
    (normalPart α J v z s) c) (curveDeriv v z h)).trans h3
  have h5 := congrArg (quotientMap α J (v.map z).2 s) h4
  rw [quotientMap_complexLine hα hJ, quotientMap_self hα hJ _ hs0, mul_one] at h5
  subst hs
  exact h5

end FarFloer.Taubes
