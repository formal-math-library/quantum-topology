/-
The Hermitian form of the SO(3) theory on the space of a Heegaard splitting is the form by gluing:
the proof.
-/
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.GluingForm
import Canon.Lemmas.ComparisonTheorems.SkeinHermitianForm.Proofs.StandardValues
import Canon.FurtherNotions.SkeinHermitianForm.Statements

/-!
# The Hermitian form of the `SO(3)` theory is the form by gluing: the proof

Surgery on the 3-sphere along a system of meridians of the handlebody gives its double.  So the
form by gluing has the values that `WRT.IsBHMVHermitianForm` asks for, and only one form has them.

## Main results

* `ComparisonTheorems.SkeinHermitianForm.exists_isBHMVHermitianForm`: the form by gluing meets the
  condition `WRT.IsBHMVHermitianForm`.
* `ComparisonTheorems.SkeinHermitianForm.isBHMVHermitianForm_iff_isGluingForm_proved`: the theorem.
-/

open scoped Manifold ContDiff
open Metric QuantumRep Skein WRT

namespace ComparisonTheorems.SkeinHermitianForm

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- There is a form by gluing that meets the condition on brackets with coloured meridians. -/
theorem exists_isBHMVHermitianForm (s : HeegaardSplitting oF g) {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p)
    {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * p)) :
    ∃ B, IsBHMVHermitianForm s p A B ∧
      IsGluingForm s p A (√p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖ : ℝ) B := by
  obtain ⟨B, hB, hherm, hval⟩ := exists_isGluingForm s (isGlobalDimension_sqrt_div_norm hp hp3 hA)
  obtain ⟨ζ, -, hζ, hinj⟩ := s.exists_sphereValue ℂ A
  have hc := conj_eq_inv_of_isPrimitiveRoot hA (by omega)
  refine ⟨B, ⟨⟨hp, hp3, hA⟩, hherm, fun γ hγ L₁ L₂ L₂' u z hL hu hz => ?_⟩, hB⟩
  rw [hval γ hγ ζ hζ hc, mirrorConj_mk oF hc hL, ← hu, hinj _ _ ((hζ u).symm.trans hz),
    Complex.ofReal_pow]

/-- **The Hermitian form of the `SO(3)` theory is the form by gluing.**

Route: the sources define the invariant and the form and have no proof.  As in the text, surgery
along a system of meridians compares the two forms.  The invariant has exactly one value by
`IsGlobalDimension.existsUnique_isSurgeryValue`, and the surgery is
`linkingMatrix_eq_zero_and_exists_isFramedSurgery`.  It gives the values of the invariant on a
double (`IsHandlebodyDouble.sesquilinear_eq`) and with them the form by gluing
(`exists_isGluingForm`).  Only one form meets the condition
(`WRT.IsBHMVHermitianForm.eq_of_cyclic`), because every skein of the handlebody comes from the
collar (`exists_collarAction_eq`).  The sign for the constant `η` is `isGluingForm_iff_smul`. -/
theorem isBHMVHermitianForm_iff_isGluingForm_proved (s : HeegaardSplitting oF g)
    {c : F × ℝ → s.lower}
    (hc : ∀ x t, (c (x, t) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      s.bicollar (x, -1 / (1 + Real.exp t)))
    {p : ℕ} (hp : Odd p) (hp3 : 3 ≤ p) {A : ℂˣ} (hA : IsPrimitiveRoot A (2 * p)) {D : ℝ}
    (hD : D = √p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖) {η : ℂ}
    (hη : η = ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) / (Complex.I * √p)) :
    ((∀ (M : BordismB.ClosedOrientedManifold 3) [ConnectedSpace M.carrier]
        (K : FramedLink (𝓡 3) M.carrier),
          ∃! z, IsSurgeryValue p A D M.carrier M.orientation K z) ∧
      IsSurgeryValue p A D _ (Manifold.sphereOrientation 3) ∅ (1 / D) ∧
      ∀ M : BordismB.ClosedOrientedManifold 3, M.IsSphereTimesCircle →
        IsSurgeryValue p A D M.carrier M.orientation ∅ 1) ∧
    (∃ N i₁ i₂, IsHandlebodyDouble s N i₁ i₂) ∧
    (∀ L, IsMeridianLink s L → L.toLink.linkingMatrix L.framing = 0 ∧
      ∀ N i₁ i₂, IsHandlebodyDouble s N i₁ i₂ →
        ∀ (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)),
          Disjoint (L₁ : Set s.lower) (Set.range c) →
            ∃ (T : Knot.Tube L.toLink) (φ : _ → N.carrier) (ν : Fin g → ℝ × ℂ → N.carrier),
              L.IsFramedBy T ∧
              Clasper.IsFramedSurgery s.orientation (fun i => T i) N.orientation φ ν ∧
              φ '' (Subtype.val '' ((L₁ : Set s.lower) ∪
                  c '' (Prod.map id Neg.neg '' (L₂ : Set (F × ℝ))))) =
                i₁ '' (Subtype.val '' (L₁ : Set s.lower)) ∪
                  i₂ '' (Subtype.val '' (c '' (L₂ : Set (F × ℝ))))) ∧
    (∃! B, IsGluingForm s p A D B) ∧
    (∀ B, IsBHMVHermitianForm s p A B ↔ IsGluingForm s p A D B) ∧
    ∀ B, IsGluingForm s p A D B ↔
      IsGluingForm s p A η⁻¹ (((Real.sign η.re ^ (g + 1) : ℝ) : ℂ) • B) := by
  obtain ⟨B, hB, hG⟩ := exists_isBHMVHermitianForm s hp hp3 hA
  rw [← hD] at hG
  have hDg := hG.1
  have h0 : 0 < D := lt_of_le_of_ne (hD ▸ by positivity) fun h =>
    hDg.ne_zero (by rw [← h, Complex.ofReal_zero])
  obtain rfl : η = eta p A := hη
  refine ⟨⟨fun M _ K => hDg.existsUnique_isSurgeryValue K, ?_,
    fun M hM => isSurgeryValue_sphereTimesCircle hDg hM⟩, exists_handlebodyDouble s,
    fun L hL => linkingMatrix_eq_zero_and_exists_isFramedSurgery hc L hL,
    ⟨B, hG, fun B' h => h.eq hG⟩, fun B' => ⟨fun h => ?_, fun h => h.eq hG ▸ hB⟩,
    isGluingForm_iff_smul hDg h0⟩
  · rw [one_div]
    exact isSurgeryValue_sphere hDg _
  · rw [h.eq_of_cyclic hB (exists_isMeridianSystem s)
      (exists_skeinOperator_ofLink_empty_eq s)]
    exact hG

end ComparisonTheorems.SkeinHermitianForm
