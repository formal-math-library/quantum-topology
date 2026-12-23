/-
Tubes with the same framings correspond under an isotopy of the 3-sphere.
-/
import Canon.Lemmas.Knot.TubeAmbient
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Manifold.SmoothIsotopyRefl

/-!
# Isotopy of framed tubes

Two orientation-preserving tubes of one link of the 3-sphere whose parallels link the components
equally often are carried onto one another, on their solid tori, by the end of an isotopy of the
sphere from the identity; the link stays where it is.

## Main results

* `Export.SphereGluing.exists_isotopicRefl_of_isCoreFamily`
* `Export.SphereGluing.exists_isotopicRefl_tube`
-/

open scoped Manifold ContDiff
open Set Metric

noncomputable section

namespace Export.SphereGluing

variable {n : ℕ}

/-- Isotopy extension in a tube, remembering the isotopy. -/
theorem exists_isotopicRefl_of_isCoreFamily {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M] [IsManifold (𝓡 3) ∞ M]
    {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) {Γ : Fin n → ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΓ : ∀ i, Knot.IsCoreFamily (Γ i)) :
    ∃ Ξ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsSmoothlyIsotopicRefl Ξ ∧
      ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → Ξ (T i (Γ i 0 p)) = T i (Γ i 1 p) := by
  choose ψ R hψc hψ0 hψ1 hψR using fun i => (hΓ i).exists_diffeomorph_family_torusModel
  choose Ξ hΞ hΞR using fun s : ℝ =>
    T.exists_homeomorph_of_torusModel (fun i => (ψ i s).toHomeomorph) R fun i => hψR i s
  have hne : ∀ i s (e : ℝ × ℂ), e.2 ≠ 0 ↔ (ψ i s e).2 ≠ 0 := fun i s e =>
    Knot.snd_ne_zero_iff_of_torusModel (ψ i s).toEquiv (hψR i s) e
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Ξ p.1 p.2 :=
    T.contMDiff_of_torusModel hψc (fun i s e => (hne i s e).1) (fun s i p q h => hΞ s i p q h) hΞR
  have hinv : ∀ s, ContMDiff (𝓡 3) (𝓡 3) ∞ (Ξ s).symm := fun s => by
    refine (T.contMDiff_of_torusModel (ψ := fun i _ => (ψ i s).symm) (R := R)
      (Ξ := fun _ => (Ξ s).symm)
      (fun i => (contMDiff_iff_contDiff.1 (ψ i s).symm.contMDiff).comp contDiff_snd)
      (fun i _ e he => (hne i s _).2 (by rwa [(ψ i s).apply_symm_apply]))
      (fun _ i p q h => ?_) fun _ x hx => ?_).comp
        ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)
    · rw [Homeomorph.symm_apply_eq]
      refine (hΞ s i q p ?_).symm
      show (ψ i s) (Knot.torusModel q) = Knot.torusModel p
      rw [← h, (ψ i s).apply_symm_apply]
    · rw [Homeomorph.symm_apply_eq, hΞR s x hx]
  let Φ : ℝ → M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := fun s =>
    { toEquiv := (Ξ s).toEquiv
      contMDiff_toFun := hsm.comp ((contMDiff_const (c := s)).prodMk contMDiff_id)
      contMDiff_invFun := hinv s }
  have h0 : ∀ x, Φ 0 x = x := fun x => by
    show Ξ 0 x = x
    by_cases hx : x ∈ ⋃ i, T i '' (univ ×ˢ closedBall (0 : ℂ) (R i))
    · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx
      refine hΞ 0 i p p ?_
      show (ψ i 0) (Knot.torusModel p) = Knot.torusModel p
      rw [hψ0]
      rfl
    · exact hΞR 0 x hx
  exact ⟨Φ 1, Manifold.IsSmoothlyIsotopicRefl.of_family (Ψ := Φ) hsm h0 fun _ => rfl,
    fun i p hp => hΞ 1 i _ _ (hψ1 i p hp)⟩

/-- A diffeomorphism isotopic to the identity preserves every orientation. -/
theorem preserves_of_isotopicRefl {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M} (h : Manifold.IsSmoothlyIsotopicRefl Φ)
    (o : Manifold.Orientation (𝓡 3) M) : o.Preserves o Φ := by
  obtain ⟨Ψ, hΨ, h0, h1⟩ := h.exists_family
  have h0' : Ψ 0 = Diffeomorph.refl (𝓡 3) M ∞ := Diffeomorph.ext h0
  have h1' : Ψ 1 = Φ := Diffeomorph.ext h1
  exact h1' ▸ o.preserves_of_diffeomorph_family Ψ hΨ h0' 1

variable {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **Framed tubes are unique up to isotopy.** -/
theorem exists_isotopicRefl_tube (A B : Knot.Tube L)
    (hA : A.PreservesOrientation (Manifold.sphereOrientation 3))
    (hB : B.PreservesOrientation (Manifold.sphereOrientation 3))
    (h : ∀ i, (A.corePair i).sphereLinkingNumber 0 1 = (B.corePair i).sphereLinkingNumber 0 1) :
    ∃ Ξ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Manifold.IsSmoothlyIsotopicRefl Ξ ∧
      ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ (A i (t, w)) = B i (t, w) := by
  choose S G k ε Γ₃ Γ₄ hS hG hAG hε hΓ₃ hΓ₄ h3G h43 h4 using A.exists_isCoreFamily_change B
  obtain ⟨Ξ₄, hi₄, hΞ₄⟩ := exists_isotopicRefl_of_isCoreFamily A hΓ₄
  obtain ⟨Ξ₃, hi₃, hΞ₃⟩ := exists_isotopicRefl_of_isCoreFamily A hΓ₃
  obtain ⟨Ξ₁, hi₁, hΞ₁⟩ := exists_isotopicRefl_of_isCoreFamily B fun i =>
    Knot.isCoreFamily_radialShrink (hS i)
  have hiso : Manifold.IsSmoothlyIsotopicRefl (Ξ₄.symm.trans (Ξ₃.trans Ξ₁.symm)) :=
    hi₄.symm.trans (hi₃.trans hi₁.symm)
  have hmove : ∀ i (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → Ξ₄.symm.trans (Ξ₃.trans Ξ₁.symm)
      (A.twist k i (t, w)) = B i (t, w) := fun i t w hw => by
    have hε' : ε i = true :=
      (hε i).2 fun t => Knot.Tube.coreDet_pos_of_preservesOrientation hA hB i (hG i) (hAG i) t
    show Ξ₁.symm (Ξ₃ (Ξ₄.symm _)) = _
    have e4 := hΞ₄ i (t, w) hw
    rw [h4, h43, hε'] at e4
    have e1 := hΞ₁ i (t, w) hw
    simp only [Real.smoothTransition.zero, mul_zero, Knot.radialShrink_zero_left,
      Real.smoothTransition.one, mul_one] at e1
    have et : A.twist k i (t, w) = A i (t, Complex.exp (k i * t * Complex.I) * w) := by
      rw [Knot.Tube.twist_apply]
    rw [et, show A i (t, Complex.exp (k i * t * Complex.I) * w) =
        Ξ₄ (A i (Γ₃ i 0 (t, w))) by simpa using e4.symm, Ξ₄.symm_apply_apply,
      hΞ₃ i (t, w) hw, h3G, hAG, ← e1, Ξ₁.symm_apply_apply]
  have hA' : (A.twist k).PreservesOrientation (Manifold.sphereOrientation 3) := fun i =>
    Knot.Tube.twist_preserves k (hA i)
  have hk : ∀ i, k i = 0 := fun i => by
    have h1 := Knot.Tube.sphereLinkingNumber_corePair_eq_of_homeomorph hA' hB
      (Ξ₄.symm.trans (Ξ₃.trans Ξ₁.symm)).toHomeomorph hmove i
    rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hA k i, h i] at h1
    linarith
  refine ⟨_, hiso, fun i t w hw => ?_⟩
  have := hmove i t w hw
  rw [Knot.Tube.twist_apply, hk i] at this
  simpa using this

end Export.SphereGluing
