/-
Oriented band slides in space are handle slides in the sphere.
-/
import Canon.Bridge.Proofs.Kirby.BandedSlideMove
import Canon.Bridge.Proofs.Kirby.HandleSlideOriented
import Canon.Lemmas.Knot.LinkingNumber

/-!
# Oriented band slides as handle slides

A handle slide in the sphere stays one when components are reversed, the new component with the
one that slides. So an oriented band slide of framed links of period one is, up to isotopies that
keep the numberings and the directions, a handle slide of the sphere in which the new component
runs along the one that slides.

## Main results

* `Kirby.IsHandleSlideAt.reorient`: reversing components.
* `Canon.SpatialFramedLink.IsOrientedBandSlide.exists_isHandleSlideAt`: the slide in the sphere.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function Metric

namespace Kirby

/-- Reversing both knots keeps one running in the direction of the other. -/
theorem Codirected.reverse {K K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (h : Codirected K K') : Codirected K.reverse K'.reverse := by
  intro s t hst
  obtain ⟨c, hc, he⟩ := h (-s) (-t) hst
  refine ⟨c, hc, ?_⟩
  have key : ∀ (J : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (u : ℝ),
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (J.reverse 0) u (1 : ℝ) =
        (-1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (J 0) (-u) (1 : ℝ) := fun J u =>
    mfderiv_comp_reparam_apply (I := 𝓡 3) (f := J 0)
      ((J.contMDiff 0).mdifferentiableAt (by simp)) (hasDerivAt_neg' u)
  rw [key, key, he]
  exact smul_comm (-1 : ℝ) c (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (K' 0) (-t) (1 : ℝ))

/-- **A handle slide stays one when components of both links are reversed**, the new component
with the one that slides. -/
theorem IsHandleSlideAt.reorient {m n : ℕ} {e : Fin m ≃ Fin n} {i j : Fin m}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : IsHandleSlideAt e i j L L') (r : Fin m → Bool) :
    IsHandleSlideAt e i j ⟨L.toLink.reorient r, L.framing⟩
      ⟨L'.toLink.reorient (r ∘ e.symm), L'.framing⟩ := by
  obtain ⟨hij, hkeep, ε, T, b, hT, hmiss, htube, hsum, hleft, hright, hf⟩ := h
  have hmiss' : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, ∀ k, k ≠ i → b p ∉ range ((L.toLink.reorient r) k) := by
    rintro p hp k hk ⟨t, ht⟩
    exact hmiss p hp k hk ⟨Knot.Link.flip (r k) t, ht⟩
  refine ⟨hij, fun k hk => ⟨funext fun t => ?_, (hkeep k hk).2⟩, ?_⟩
  · show L'.toLink (e k) (Knot.Link.flip ((r ∘ e.symm) (e k)) t) =
      L.toLink k (Knot.Link.flip (r k) t)
    rw [comp_apply, e.symm_apply_apply, (hkeep k hk).1]
  have hri : (r ∘ e.symm) (e i) = r i := by rw [comp_apply, e.symm_apply_apply]
  cases hr : r i with
  | false =>
    refine ⟨fun k => xor (r k) (ε k), ?_⟩
    rw [Knot.Link.reorient_reorient_xor,
      Knot.Link.component_reorient_of_eq_false L'.toLink (hri.trans hr)]
    exact ⟨T, b, hT, hmiss', htube, hsum, hleft, hright, hf⟩
  | true =>
    refine ⟨fun k => !xor (r k) (ε k), ?_⟩
    rw [Knot.Link.reorient_reorient_not_xor,
      Knot.Link.component_reorient_of_eq_true L'.toLink (hri.trans hr)]
    refine ⟨T.rev, b, ?_, hmiss', fun p hp => ?_, ?_, ?_, ?_, ?_⟩
    · rw [Knot.Tube.corePair_rev, Knot.Link.sphereLinkingNumber_reverse]
      exact hT
    · rw [Knot.Tube.rev_image_ball]
      exact htube p hp
    · exact hsum.of_carrier_eq
        (by rw [Knot.Link.component_reverse, Knot.Link.carrier_reverse])
        (by rw [Knot.Tube.parallel_rev, Knot.Link.carrier_reverse])
        (by rw [Knot.Link.carrier_reverse])
    · rw [Knot.Link.component_reverse]
      exact hleft.reverse
    · rw [Knot.Tube.parallel_rev]
      exact hright.reverse
    · rw [Knot.Link.sphereLinkingNumber_reverse]
      exact hf

/-- Reversing both links in the same way keeps the new component running along the one that
slides. -/
theorem Codirected.component_reorient {m n : ℕ} {i : Fin m} {l : Fin n}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (h : Codirected (L'.component l) (L.component i)) {r : Fin m → Bool} {r' : Fin n → Bool}
    (hr : r' l = r i) : Codirected ((L'.reorient r').component l) ((L.reorient r).component i) := by
  cases hri : r i with
  | false =>
    rwa [Knot.Link.component_reorient_of_eq_false L' (hr.trans hri),
      Knot.Link.component_reorient_of_eq_false L hri]
  | true =>
    rw [Knot.Link.component_reorient_of_eq_true L' (hr.trans hri),
      Knot.Link.component_reorient_of_eq_true L hri]
    exact h.reverse

end Kirby

namespace Canon.SpatialFramedLink

/-- A framed link whose reversed copy is isotopic to `N` with the numbering is, in the sphere,
`N` reversed in the same way. -/
theorem isotopicB_reorient_of_isIsotopicVia {m : ℕ} {A N : SpatialFramedLink}
    {r : Fin A.numComponents → Bool} {c : Fin A.numComponents ≃ Fin N.numComponents}
    (h : (A.reverseComponents r).IsIsotopicVia N c) (a : Fin m ≃ Fin A.numComponents)
    (g : Fin m ≃ Fin N.numComponents) (hg : a.trans c = g) :
    (Knot.IntFramedLink.ofPeriodOne A a).toSphere.toLink.IsotopicB
        ((Knot.IntFramedLink.ofPeriodOne N g).toSphere.toLink.reorient (r ∘ a)) ∧
      ∀ k, A.framingNumber (a k) = N.framingNumber (g k) := by
  subst hg
  refine ⟨?_, fun k => ?_⟩
  · have hcur : ∀ (l : Fin m) t, (A.reverseComponents r).curve (a l) t =
        ((Knot.Link.ofPeriodOne A.toLink a).reorient (r ∘ a)) l (2 * π * t) := fun l t => by
      refine (congrFun (A.reverseComponents_eq_comp r (a l)).1 t).trans ?_
      show A.curve (a l) _ = A.curve (a l) ((2 * π)⁻¹ * Knot.Link.flip (r (a l)) (2 * π * t))
      congr 1
      have hp : (2 * π) ≠ 0 := by positivity
      cases r (a l) <;> simp [Knot.Link.flip, ← mul_assoc]
    have h1 := (Kirby.isotopicB_toSphere_of_isIsotopicVia (F := A.reverseComponents r) (a := a)
        hcur h).reorient (r ∘ a)
    rw [← Knot.Link.toSphere_reorient, Knot.Link.reorient_reorient_self] at h1
    exact h1
  · exact ((h.framingNumber_eq (a k)).trans (A.framingNumber_reverseComponents r (a k))).symm

/-- **An oriented band slide is a handle slide of the sphere**, up to isotopies that keep the
numberings and the directions, in which the new component runs along the one that slides. -/
theorem IsOrientedBandSlide.exists_isHandleSlideAt {A B : SpatialFramedLink}
    {e : Fin A.numComponents ≃ Fin B.numComponents} {i j : Fin A.numComponents}
    (h : A.IsOrientedBandSlide B e i j) :
    ∃ (m : ℕ) (a : Fin m ≃ Fin A.numComponents)
      (L L' : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m),
      Kirby.IsHandleSlideAt (Equiv.refl _) (a.symm i) (a.symm j) L L' ∧
      Kirby.Codirected (L'.toLink.component (a.symm i)) (L.toLink.component (a.symm i)) ∧
      (Knot.IntFramedLink.ofPeriodOne A a).toSphere.toLink.IsotopicB L.toLink ∧
      (∀ k, A.framingNumber (a k) = L.framing k) ∧
      (Knot.IntFramedLink.ofPeriodOne B (a.trans e)).toSphere.toLink.IsotopicB L'.toLink ∧
      ∀ k, B.framingNumber (e (a k)) = L'.framing k := by
  obtain ⟨ε, φ, hb, hdir⟩ := h
  obtain ⟨L₀, eA, D, c, d, M, f, r, r', hc, hd, ha, hva, hb', hvb, hM, hAL, hBM, hk, hi⟩ :=
    hb.exists_sumLink_via
  obtain ⟨N, M', g, f', hLN, hMM', hslide, hco⟩ :=
    exists_isHandleSlideAt_of_isSumLink hM hc hd ha hva hb' hvb
  have hr : ∀ k, r' (e k) = r k := fun k => by
    rcases eq_or_ne k i with rfl | hne
    · exact hi hdir
    · exact hk k hne
  obtain ⟨hA₁, hA₂⟩ := isotopicB_reorient_of_isIsotopicVia (hAL.trans hLN) eA.symm g
    (Equiv.ext fun k => congrArg g (eA.apply_symm_apply k))
  obtain ⟨hB₁, hB₂⟩ := isotopicB_reorient_of_isIsotopicVia (hBM.trans hMM') (eA.symm.trans e) f'
    (Equiv.ext fun k => congrArg f' ((f.symm_apply_apply _).trans
      ((congrArg eA (e.symm_apply_apply _)).trans (eA.apply_symm_apply k))))
  have hrr : r' ∘ eA.symm.trans e = r ∘ eA.symm := funext fun k => hr _
  rw [hrr] at hB₁
  refine ⟨L₀.numComponents, eA.symm, _, _, hslide.reorient (r ∘ eA.symm),
    hco.component_reorient ?_, hA₁, hA₂, ?_, hB₂⟩
  · simp
  · simpa using hB₁

end Canon.SpatialFramedLink

end
