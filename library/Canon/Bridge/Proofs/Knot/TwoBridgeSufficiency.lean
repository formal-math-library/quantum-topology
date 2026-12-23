import Canon.Bridge.Proofs.Knot.SmallTwistKnots
import Canon.Bridge.Proofs.Knot.TwoBridgePlats
import Canon.Bridge.Proofs.KnotPolynomial.RationalTangle
import Canon.Bridge.Proofs.Diagram.SlotCode
import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsTurnOver
import Canon.Lemmas.Diagram.RationalLoops
import Canon.Lemmas.Diagram.RationalReflect

/-!
# Links drawn as numerator closures of rational tangles

A link of the 3-sphere drawn by the numerator closure of the rational tangle of `l`, with value
`p / q`, `p, q ≠ 0`, is carried onto the plat of the twist word of `0 :: -l` by a homeomorphism
isotopic to the identity: turn the diagram over, read it as a denominator closure, and compare
with the view of the plat.  With the comparison of plats this gives the sufficiency of Schubert's
conditions: the links of `p / q` and `p' / q'` differ by a homeomorphism isotopic to the identity
if `p = p'` and `q' ≡ q` or `q q' ≡ 1` modulo `p`.

## Main results

* `Knot.TwoBridgeCover.exists_isotopicB_refl_image_carrier`
-/

open scoped Manifold ContDiff
open Metric Set Function Canon Canon.PlatModel

noncomputable section

namespace Knot.TwoBridgeCover

open UnorientedVirtualTangleDiagram (rationalTangle denominatorClosure)

/-- A link of space drawn by the denominator closure of a rational tangle without a free circle
lies, up to a change of orientations and an isotopy, on the plat of the twist word. -/
theorem exists_link_image_platSet_twistWord {l : List ℤ} {L : Canon.Link}
    (h : (denominatorClosure (rationalTangle l)).Represents L)
    (hfree : (denominatorClosure (rationalTangle l)).numFreeCircles = 0) :
    ∃ L₀ : Canon.Link, L₀.IsIsotopicUnoriented L ∧
      L₀.image = platSet (twistWord true l) := by
  obtain ⟨L₀, hL₀⟩ := PlatModel.exists_link_image_platSet (PlatModel.twistWord_image true l)
  set Φ := PlatModel.pictureMap true l
  obtain ⟨ψ, hψ⟩ := AmbientIsotopy.exists_eq_of_det_pos Φ.contDiff Φ.symm.contDiff
    Φ.symm_apply_apply Φ.apply_symm_apply (PlatModel.det_fderiv_pictureMap_pos true l)
  have himg : (L₀.move ψ).image = PlatModel.viewSet true l := by
    rw [PlatModel.viewSet, ← hL₀, Canon.Link.image, Canon.Link.image, Set.image_iUnion]
    refine Set.iUnion_congr fun i => ?_
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun t => hψ _)
  obtain ⟨D, hD, hiso⟩ := PlatModel.exists_isProjectionOf_viewSet l (L₀.move ψ) himg hfree
  obtain ⟨E, hE, r, hr⟩ := h
  obtain ⟨r', hr'⟩ := hD.exists_represents_of_isIso (hiso.trans hE.symm)
  exact ⟨L₀, (Canon.Link.IsIsotopic.isIsotopicUnoriented (L₀.isIsotopic_move ψ)).trans
    (Canon.Link.IsIsotopicUnoriented.trans ⟨r', hr'.isIsotopic hr⟩
      (Canon.Link.IsIsotopicUnoriented.symm ⟨r, Canon.Link.isIsotopic_refl _⟩)), hL₀⟩

/-- Ambient isotopic subsets of the sphere differ by a homeomorphism isotopic to the identity. -/
theorem exists_isotopicB_refl_of_ambientIsotopic
    {S T : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : AmbientIsotopic S T) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      g.IsotopicB (Homeomorph.refl _) ∧ g '' S = T := by
  obtain ⟨f, hf, h0, h1⟩ := h
  exact ⟨f 1, Homeomorph.IsotopicB.symm (Homeomorph.isotopic_iff.2 ⟨⟨fun p => f p.1 p.2, hf⟩,
    fun x => congrArg (fun e : _ ≃ₜ _ => e x) h0, fun x => rfl, fun t => (f t).isHomeomorph⟩), h1⟩

/-- A link of the sphere drawn by the numerator closure of a rational tangle, without a component
without crossings, is carried onto the plat of the twist word of the reflected tangle. -/
theorem exists_isotopicB_refl_image_carrier_platSet {k : ℕ} {l : List ℤ}
    (h0 : (Diagram.numerator (Diagram.rationalTangle l)).loops = 0)
    {o : (Diagram.numerator (Diagram.rationalTangle l)).Orientation}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    (h : (Diagram.numerator (Diagram.rationalTangle l)).IsDiagramOfSphere o K) :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      g.IsotopicB (Homeomorph.refl _) ∧
        g '' K.carrier = stereoInv '' platSet (twistWord true (0 :: l.map Neg.neg)) := by
  obtain ⟨L, hKL, hL⟩ := h
  set l' := 0 :: l.map Neg.neg
  have hiso : (Diagram.numerator (Diagram.rationalTangle l)).turnOver.toUnoriented.IsIso
      (denominatorClosure (rationalTangle l')) :=
    (Diagram.numerator_rationalTangle_turnOver_iso l).isIso_toUnoriented.trans
      (Diagram.isIso_denominatorClosure_rationalTangle l').symm
  have hfree : (denominatorClosure (rationalTangle l')).numFreeCircles = 0 := hiso.1.symm.trans h0
  obtain ⟨L₀, hu, himg⟩ := exists_link_image_platSet_twistWord
    (hL.turnOver.represents_toUnoriented hiso) hfree
  obtain ⟨r, hr⟩ := id hu
  have hn : L₀.numComponents = k := hr.numComponents_eq
  subst hn
  have hM : (Link.ofPeriodOne L₀ (Equiv.refl _)).UnorientedEquivalent L := by
    rw [← Link.isIsotopicUnoriented_toPeriodOne_iff, Link.toPeriodOne_ofPeriodOne]
    exact hu
  have hcar : (Link.ofPeriodOne L₀ (Equiv.refl _)).toSphere.carrier =
      stereoInv '' platSet (twistWord true l') := by
    rw [← himg, ← Link.carrier_ofPeriodOne L₀ (Equiv.refl _)]
    exact Link.carrier_map _ _ _ _ _
  obtain ⟨g₁, hg₁, hi₁⟩ := exists_isotopicB_refl_of_ambientIsotopic
    hKL.equivalent.unorientedEquivalent.ambientIsotopic_carrier
  obtain ⟨g₂, hg₂, hi₂⟩ := exists_isotopicB_refl_of_ambientIsotopic
    (Link.unorientedEquivalent_toSphere_iff.2 hM).symm.ambientIsotopic_carrier
  refine ⟨g₁.trans g₂, hg₁.trans_homeomorph hg₂, ?_⟩
  rw [← hcar, ← hi₂, ← hi₁, image_image]
  rfl

/-- The continued fraction of the reflected tangle. -/
theorem continuedFractionPair_zero_cons_neg (l : List ℤ) : ∃ ε : ℤˣ,
    (continuedFractionPair (0 :: l.map Neg.neg)).2 = ε * (Diagram.fraction l).1 ∧
      (continuedFractionPair (0 :: l.map Neg.neg)).1 = -(ε * (Diagram.fraction l).2) := by
  have key : ∀ l : List ℤ, ∃ ε : ℤˣ,
      (continuedFractionPair (l.map Neg.neg)).1 = ε * (Diagram.fraction l).1 ∧
        (continuedFractionPair (l.map Neg.neg)).2 = -(ε * (Diagram.fraction l).2) := by
    intro l
    induction l with
    | nil => exact ⟨1, by simp [continuedFractionPair, Diagram.fraction],
        by simp [continuedFractionPair, Diagram.fraction]⟩
    | cons a l ih =>
      obtain ⟨ε, h1, h2⟩ := ih
      refine ⟨-ε, ?_, ?_⟩ <;>
        simp only [List.map_cons, continuedFractionPair, Diagram.fraction, h1, h2,
          Units.val_neg] <;> ring
  obtain ⟨ε, h1, h2⟩ := key l
  exact ⟨ε, by simp [continuedFractionPair, h1], by simp [continuedFractionPair, h2]⟩

/-- **Sufficiency in Schubert's classification.**  Two links of the sphere drawn by the numerator
closures of rational tangles with values `p / q` and `p / q'`, written with the signs `σ` and
`σ'`, where `q' ≡ q` or `q q' ≡ 1` modulo `p` and `p, q, q'` are not zero, differ by a
homeomorphism of the sphere isotopic to the identity. -/
theorem exists_isotopicB_refl_image_carrier {k k' : ℕ} {l l' : List ℤ} {p q q' : ℤ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hq' : q' ≠ 0) {σ σ' : ℤˣ}
    (hl : Diagram.fraction l = (σ * p, σ * q)) (hl' : Diagram.fraction l' = (σ' * p, σ' * q'))
    (hcong : q' ≡ q [ZMOD p] ∨ q * q' ≡ 1 [ZMOD p])
    {o : (Diagram.numerator (Diagram.rationalTangle l)).Orientation}
    {o' : (Diagram.numerator (Diagram.rationalTangle l')).Orientation}
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k}
    {K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k'}
    (h : (Diagram.numerator (Diagram.rationalTangle l)).IsDiagramOfSphere o K)
    (h' : (Diagram.numerator (Diagram.rationalTangle l')).IsDiagramOfSphere o' K') :
    ∃ g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      g.IsotopicB (Homeomorph.refl _) ∧ g '' K.carrier = K'.carrier := by
  have hu : ∀ u : ℤˣ, ((u : ℤ) * u = 1) := fun u => by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  obtain ⟨g, hg, hgi⟩ := exists_isotopicB_refl_image_carrier_platSet
    (Diagram.loops_numerator_rationalTangle (by simp [hl, hp]) (by simp [hl, hq])) h
  obtain ⟨g', hg', hgi'⟩ := exists_isotopicB_refl_image_carrier_platSet
    (Diagram.loops_numerator_rationalTangle (by simp [hl', hp]) (by simp [hl', hq'])) h'
  obtain ⟨ε, e1, e2⟩ := continuedFractionPair_zero_cons_neg l
  obtain ⟨ε', e1', e2'⟩ := continuedFractionPair_zero_cons_neg l'
  simp only [hl] at e1 e2
  simp only [hl'] at e1' e2'
  obtain ⟨f, hf, hfi⟩ := exists_isotopicB_refl_image_platSet (0 :: l.map Neg.neg)
    (0 :: l'.map Neg.neg) (ε' * σ' * (ε * σ)) (by
      rw [e1', e1]
      push_cast
      linear_combination -((ε' : ℤ) * σ' * p) * (σ : ℤ) ^ 2 * hu ε - ((ε' : ℤ) * σ' * p) * hu σ) (by
      rw [e1, e2, e2']
      push_cast
      have hd : ∀ {x : ℤ}, p ∣ x → (ε : ℤ) * ((σ : ℤ) * p) ∣ x := fun {x} hx => by
        rw [← mul_assoc, ← Units.val_mul]
        exact (IsUnit.mul_left_dvd (Units.isUnit _)).2 hx
      rcases hcong with hc | hc
      · refine Or.inl (hd ?_)
        obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 hc
        refine ⟨(ε : ℤ) * σ * c, ?_⟩
        linear_combination (ε : ℤ) * σ * hc - (q' * ε * σ * (σ' : ℤ) ^ 2) * hu ε' -
          (q' * ε * σ) * hu σ'
      · refine Or.inr (hd ?_)
        obtain ⟨c, hc⟩ := Int.modEq_iff_dvd.1 hc
        refine ⟨-c, ?_⟩
        linear_combination -hc + (q * q') * hu ε + (q * q' * (ε : ℤ) ^ 2) * hu σ +
          (q * q' * (ε : ℤ) ^ 2 * (σ : ℤ) ^ 2) * hu ε' +
          (q * q' * (ε : ℤ) ^ 2 * (σ : ℤ) ^ 2 * (ε' : ℤ) ^ 2) * hu σ')
  have hg'' : g'.symm.IsotopicB (Homeomorph.refl _) := by
    have h3 := (Homeomorph.IsotopicB.refl g'.symm).trans_homeomorph hg'.symm
    rw [show g'.symm.trans (Homeomorph.refl _) = g'.symm from Homeomorph.ext fun _ => rfl,
      show g'.symm.trans g' = Homeomorph.refl _ from Homeomorph.ext g'.apply_symm_apply] at h3
    exact h3
  refine ⟨g.trans (f.trans g'.symm), hg.trans_homeomorph (hf.trans_homeomorph hg''), ?_⟩
  rw [← hgi, ← hgi', image_image] at hfi
  calc (g.trans (f.trans g'.symm)) '' K.carrier
      = g'.symm '' ((fun x => f (g x)) '' K.carrier) := (image_image g'.symm (fun x => f (g x)) _).symm
    _ = K'.carrier := by rw [hfi, image_image]; simp

end Knot.TwoBridgeCover
