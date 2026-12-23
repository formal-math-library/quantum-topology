/-
The Hermitian form by gluing on the space of a Heegaard splitting: existence and uniqueness.
-/
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.CollarIsotopy
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.DoubleLink
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.MeridianBracket
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.SignChange
import Canon.Lemmas.Skein.MirrorSemilinear
import Canon.Lemmas.WRT.SkeinHermitianFormLaws

/-!
# The form by gluing

For each global dimension of the `SO(3)` theory there is exactly one form by gluing on the space of
a Heegaard splitting.  The invariants of the double of the handlebody, with a link in each copy, are
the values of a form on the skein module of the handlebody.  Every skein comes from the collar, and
there surgery on a system of meridians gives the values.  So they depend on the vectors of the two
links only, and neither on the double nor on the system.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.IsHandlebodyDouble.exists_sesquilinear`: the form on skeins.
* `ComparisonTheorems.SkeinHermitianForm.IsHandlebodyDouble.sesquilinear_eq`: its values.
* `ComparisonTheorems.SkeinHermitianForm.exists_isGluingForm`: existence.
* `ComparisonTheorems.SkeinHermitianForm.IsGluingForm.eq`: uniqueness.
-/

open scoped Manifold ContDiff
open Function Metric QuantumRep Set Skein WRT

noncomputable section

namespace ComparisonTheorems.SkeinHermitianForm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {s : HeegaardSplitting oF g} {p : ℕ} {A : ℂˣ} {D : ℂ}

section Uniqueness

variable {B B' : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ}

/-- Two forms on the space of a splitting are equal if they agree on links. -/
theorem form_ext (h : ∀ L₁ L₂ : FramedLink (𝓡 3) s.lower,
    B (BHMVSpace.ofLink s ℂ A L₁) (BHMVSpace.ofLink s ℂ A L₂) =
      B' (BHMVSpace.ofLink s ℂ A L₁) (BHMVSpace.ofLink s ℂ A L₂)) : B = B' := by
  refine LinearMap.ext fun v => LinearMap.ext fun w => ?_
  obtain ⟨u, rfl⟩ : ∃ u, BHMVSpace.mk s ℂ A u = v := Submodule.mkQ_surjective _ v
  obtain ⟨u', rfl⟩ : ∃ u', BHMVSpace.mk s ℂ A u' = w := Submodule.mkQ_surjective _ w
  induction u using SkeinModule.induction_on with
  | hadd u₁ u₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | hsmul r u h => simp only [map_smul, LinearMap.smul_apply, h]
  | hmk L₁ =>
    induction u' using SkeinModule.induction_on with
    | hadd u₁ u₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | hsmul r u h => simp only [map_smulₛₗ, RingHom.id_apply, h]
    | hmk L₂ => exact h L₁ L₂

/-- **There is at most one form by gluing.** -/
theorem IsGluingForm.eq (h : IsGluingForm s p A D B) (h' : IsGluingForm s p A D B') : B = B' := by
  obtain ⟨N, i₁, i₂, hN⟩ := exists_handlebodyDouble s
  have : ConnectedSpace N.carrier := connectedSpace_iff_univ.2 hN.isConnected_univ
  refine form_ext fun L₁ L₂ => ?_
  obtain ⟨K, hK⟩ := hN.exists_framedLink L₁ L₂
  obtain ⟨z, hz, -⟩ := h.1.existsUnique_isSurgeryValue K
  exact (h.2 N i₁ i₂ hN L₁ L₂ K z hK hz).trans (h'.2 N i₁ i₂ hN L₁ L₂ K z hK hz).symm

end Uniqueness

variable {N : BordismB.ClosedOrientedManifold 3}
  {i₁ i₂ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N.carrier}

/-- **The invariants of a double** with a link in each copy of the handlebody are the values of a
form on the skein module of the handlebody. -/
theorem IsHandlebodyDouble.exists_sesquilinear (hN : IsHandlebodyDouble s N i₁ i₂)
    (hD : IsGlobalDimension p A D) :
    ∃ Q : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
        SkeinModule s.lowerOrientation ℂ A →ₛₗ[starRingEnd ℂ] ℂ,
      ∀ (L₁ L₂ : FramedLink (𝓡 3) s.lower) (K : FramedLink (𝓡 3) N.carrier) (z : ℂ),
        (K : Set N.carrier) = i₁ '' (Subtype.val '' (L₁ : Set s.lower)) ∪
            i₂ '' (Subtype.val '' (L₂ : Set s.lower)) →
          (IsSurgeryValue p A D N.carrier N.orientation K z ↔
            z = Q (SkeinModule.mk s.lowerOrientation ℂ A L₁)
              (SkeinModule.mk s.lowerOrientation ℂ A L₂)) := by
  have : ConnectedSpace N.carrier := connectedSpace_iff_univ.2 hN.isConnected_univ
  obtain ⟨Φ, hΦ⟩ := hD.exists_isSurgeryValue_iff (N := N)
  obtain ⟨⟨h₁, h₁', h₁o⟩, ⟨h₂, h₂', h₂o⟩, hd⟩ := hN.comp_val
  obtain ⟨P, hP⟩ := SkeinModule.exists_bilinear_union (R := ℂ) (A := A) h₁ h₁' h₁o h₂ h₂' h₂o hd
  let m := (SkeinModule.mirrorEquiv s.lowerOrientation (A := A) (A' := A) (starRingEnd ℂ)
    (by rw [← conj_eq_inv_of_isPrimitiveRoot hD.2.2.1 (by have := hD.2.1; omega),
      starRingEnd_self_apply])).symm
  refine ⟨(P.compr₂ Φ).compl₂ m.toLinearMap, fun L₁ L₂ K z hK => (hΦ K z).trans ?_⟩
  rw [LinearMap.compl₂_apply, LinearMap.compr₂_apply, LinearEquiv.coe_coe,
    SkeinModule.mirrorEquiv_symm_mk, hP L₁ L₂ K (by simpa only [image_comp] using hK)]

variable [T2Space F] {Q : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
    SkeinModule s.lowerOrientation ℂ A →ₛₗ[starRingEnd ℂ] ℂ}

/-- **The invariants of a double by surgery on the meridians.** -/
theorem IsHandlebodyDouble.sesquilinear_eq (hN : IsHandlebodyDouble s N i₁ i₂)
    (hD : IsGlobalDimension p A D)
    (hQ : ∀ (L₁ L₂ : FramedLink (𝓡 3) s.lower) (K : FramedLink (𝓡 3) N.carrier) (z : ℂ),
      (K : Set N.carrier) = i₁ '' (Subtype.val '' (L₁ : Set s.lower)) ∪
          i₂ '' (Subtype.val '' (L₂ : Set s.lower)) →
        (IsSurgeryValue p A D N.carrier N.orientation K z ↔
          z = Q (SkeinModule.mk s.lowerOrientation ℂ A L₁)
            (SkeinModule.mk s.lowerOrientation ℂ A L₂)))
    {γ : Fin g → Set F} (hγ : s.IsMeridianSystem γ) {ζ : BHMVSpace s ℂ A →ₗ[ℂ] ℂ}
    (hζ : ∀ u, SkeinModule.map s.lowerOrientation s.orientation ℂ A Subtype.val u =
      ζ (BHMVSpace.mk s ℂ A u) • SkeinModule.mk s.orientation ℂ A ∅)
    (hc : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) (x : SkeinAlgebra oF ℂ A)
    (u : SkeinModule s.lowerOrientation ℂ A) :
    Q u (BHMVSpace.collarAction s ℂ A x (SkeinModule.mk s.lowerOrientation ℂ A ∅)) =
      (D ^ (g + 1))⁻¹ * ζ (skeinOperator s ℂ A
        (kirbyColouredSystem oF p A γ * mirrorConj oF hc x) (BHMVSpace.mk s ℂ A u)) := by
  have := s.compactSpace
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  rw [← hρ]
  induction x using SkeinModule.induction_on with
  | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, mul_add, hx, hy]
  | hsmul r x hx =>
    simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, mul_smul_comm, smul_eq_mul, hx,
      mul_left_comm]
  | hmk L₂ =>
    induction u using SkeinModule.induction_on with
    | hadd u v hu hv => simp only [map_add, LinearMap.add_apply, mul_add, hu, hv]
    | hsmul r u hu => simp only [map_smul, LinearMap.smul_apply, hu, smul_eq_mul, mul_left_comm]
    | hmk L₀ =>
    obtain ⟨L₁, hiso, hoff⟩ :=
      s.isSplittingCollar.exists_isotopic_disjoint_collar s.preserves_lower s.coe_collar L₀
    rw [SkeinModule.mk_eq_of_isotopic s.lowerOrientation ℂ A hiso]
    obtain ⟨L, hL, -, hLγ⟩ := exists_isMeridianLink s hγ
    obtain ⟨T, φ, ν, hT, hS, h₁, h₂, hTs, hTd⟩ :=
      exists_isFramedSurgery_double (fun x t => s.coe_collar (x, t)) hL hN L₂.isCompact_coe
    obtain ⟨K₂, hK₂⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower
      s.coe_collar L₂ (L' := ∅) (by simp)
    obtain ⟨K, hK⟩ := hN.exists_framedLink L₁ K₂
    have hL₂ := SkeinAlgebra.coe_map_heightMirror oF L₂
    obtain ⟨-, -, -, hinj⟩ := s.exists_sphereValue ℂ A
    rw [s.isCollarAction_collarAction ℂ A L₂ ∅ K₂ (by simp) hK₂, mirrorConj_mk oF hc hL₂, hρ,
      s.skeinOperator_mk]
    have key := smul_mk_empty_eq_map_collarAction hD.2.1
      (IsPrimitiveRoot.coe_units_iff.2 hD.2.2.1) hL.linkingMatrix_eq_zero hT hTs hLγ hS hoff
      (L₂ := L₂.map heightMirror) (hTd.mono_right ?_) (K := K) ?_
      ((isSurgeryValue_inv_eta_iff hD.1 hD.2.1 hD.2.2.1).1
        ((hN.isSurgeryValue_iff hD).1 ((hQ L₁ K₂ K _ hK).2 rfl)))
    · rw [hζ, smul_smul] at key
      have h := hinj _ _ key
      rw [eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ hD.ne_zero)]
      refine mul_left_cancel₀ (pow_ne_zero (1 + g) hD.eta_ne_zero) (Eq.trans ?_ h)
      ring
    · rw [hL₂]
      exact image_mono (union_subset_union_left _ hoff.subset_compl_left)
    · rw [hK, hL₂, hK₂, FramedLink.coe_empty, union_empty, image_union, image_union]
      simp only [image_image]
      exact congrArg₂ _ (image_congr fun q hq => (h₁ q (disjoint_right.1 hoff hq)).symm)
        (image_congr fun q hq => (h₂ q.1 q.2 hq).symm)

variable (s) in
/-- **The form by gluing** on the space of a splitting exists and is Hermitian, and surgery on the
meridians gives its values. -/
theorem exists_isGluingForm (hD : IsGlobalDimension p A D) :
    ∃ B, IsGluingForm s p A D B ∧ (∀ v w, B w v = starRingEnd ℂ (B v w)) ∧
      ∀ γ, s.IsMeridianSystem γ → ∀ ζ : BHMVSpace s ℂ A →ₗ[ℂ] ℂ,
        (∀ u, SkeinModule.map s.lowerOrientation s.orientation ℂ A Subtype.val u =
          ζ (BHMVSpace.mk s ℂ A u) • SkeinModule.mk s.orientation ℂ A ∅) →
        ∀ (hc : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) (x : SkeinAlgebra oF ℂ A) v,
          B v (skeinOperator s ℂ A x (BHMVSpace.ofLink s ℂ A ∅)) = (D ^ (g + 1))⁻¹ *
            ζ (skeinOperator s ℂ A (kirbyColouredSystem oF p A γ * mirrorConj oF hc x) v) := by
  obtain ⟨N, i₁, i₂, hN⟩ := exists_handlebodyDouble s
  obtain ⟨Q, hQ⟩ := hN.exists_sesquilinear hD
  obtain ⟨γ₀, hγ₀⟩ := exists_isMeridianSystem s
  obtain ⟨ζ₀, -, hζ₀, -⟩ := s.exists_sphereValue ℂ A
  have hc₀ := conj_eq_inv_of_isPrimitiveRoot hD.2.2.1 (by have := hD.2.1; omega)
  have hval := hN.sesquilinear_eq hD hQ hγ₀ hζ₀ hc₀
  -- the values are the same for all doubles
  have hdouble : ∀ (N' : BordismB.ClosedOrientedManifold 3) (i₁' i₂' : _ → N'.carrier),
      IsHandlebodyDouble s N' i₁' i₂' →
      ∀ (L₁ L₂ : FramedLink (𝓡 3) s.lower) (K : FramedLink (𝓡 3) N'.carrier) (z : ℂ),
        (K : Set N'.carrier) = i₁' '' (Subtype.val '' (L₁ : Set s.lower)) ∪
            i₂' '' (Subtype.val '' (L₂ : Set s.lower)) →
          IsSurgeryValue p A D N'.carrier N'.orientation K z →
            Q (SkeinModule.mk s.lowerOrientation ℂ A L₁)
              (SkeinModule.mk s.lowerOrientation ℂ A L₂) = z := by
    intro N' i₁' i₂' hN' L₁ L₂ K z hK hz
    obtain ⟨Q', hQ'⟩ := hN'.exists_sesquilinear hD
    obtain ⟨x, hx⟩ := exists_collarAction_eq s (SkeinModule.mk s.lowerOrientation ℂ A L₂)
    rw [(hQ' L₁ L₂ K z hK).1 hz, ← hx, hN'.sesquilinear_eq hD hQ' hγ₀ hζ₀ hc₀, hval]
  -- the form is Hermitian
  have hconj : ∀ u w, Q w u = starRingEnd ℂ (Q u w) := by
    intro u w
    induction u using SkeinModule.induction_on with
    | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | hsmul r x hx => simp [hx]
    | hmk L₁ =>
      induction w using SkeinModule.induction_on with
      | hadd x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | hsmul r x hx => simp [hx]
      | hmk L₂ =>
        obtain ⟨K, hK⟩ := hN.exists_framedLink L₁ L₂
        exact hdouble N.reverse i₂ i₁ hN.reverse L₂ L₁ K _ (hK.trans (union_comm _ _))
          ((hQ L₁ L₂ K _ hK).2 rfl).neg
  have hker : ∀ u u' w, BHMVSpace.mk s ℂ A u = BHMVSpace.mk s ℂ A u' → Q u w = Q u' w := by
    intro u u' w h
    obtain ⟨x, rfl⟩ := exists_collarAction_eq s w
    rw [hval, hval, h]
  obtain ⟨σ, hσ⟩ := (BHMVSpace.mk s ℂ A).exists_rightInverse_of_surjective
    (Submodule.range_mkQ _)
  have hσ' : ∀ v, BHMVSpace.mk s ℂ A (σ v) = v := LinearMap.congr_fun hσ
  have hB : ∀ u w, (Q.comp σ).compl₂ σ (BHMVSpace.mk s ℂ A u) (BHMVSpace.mk s ℂ A w) = Q u w :=
    fun u w => by
      rw [LinearMap.compl₂_apply, LinearMap.comp_apply, hker _ u _ (hσ' _), hconj,
        hker _ w _ (hσ' _), ← hconj]
  refine ⟨(Q.comp σ).compl₂ σ, ⟨hD, fun N' i₁' i₂' hN' L₁ L₂ K z hK hz =>
    (hB _ _).trans (hdouble N' i₁' i₂' hN' L₁ L₂ K z hK hz)⟩, fun v w => hconj _ _,
    fun γ hγ ζ hζ hc x v => ?_⟩
  obtain ⟨u, rfl⟩ : ∃ u, BHMVSpace.mk s ℂ A u = v := Submodule.mkQ_surjective _ v
  rw [← hN.sesquilinear_eq hD hQ hγ hζ hc, ← hB]
  exact congrArg _ (s.skeinOperator_mk ℂ A _ _)

end ComparisonTheorems.SkeinHermitianForm
