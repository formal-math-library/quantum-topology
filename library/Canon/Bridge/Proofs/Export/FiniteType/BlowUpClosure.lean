import Canon.Bridge.Proofs.Braid.LabelledClosure
import Canon.Bridge.Proofs.Kirby.BlowUp
import Canon.Lemmas.Knot.LinkingInertia
import Canon.Other.Proofs.Lemmas.Braid.Closure.SplitCurl
import Canon.Other.Proofs.Lemmas.Knot.Framing.BlowUpSliced
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SigmaInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LinkColourValue

/-!
# A blow-up of a closed braid is a closed braid

Let a framed link of the 3-sphere be the closure of a braid word, and insert a split unknot of
framing `±1`. Up to isotopy without orientations the new link is the closure of the word with
two more strands on the right and one crossing of them, and the indices of inertia of the
linking matrix grow by the sign of that crossing.

## Main results

* `Export.exists_isFramedClosure_of_isBlowUp`: the closed braid of a blow-up.
-/

noncomputable section

open scoped Manifold
open Metric

namespace Export

variable {n m m' : ℕ}

/-- The index of inertia of an integer-framed link of the sphere, read on a framed link of period
one that represents it. -/
theorem inertia_eq_of_isotopicB_ofPeriodOne
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {F : Canon.SpatialFramedLink} {a : Fin m ≃ Fin F.numComponents}
    (h : L.IsotopicB (Knot.IntFramedLink.ofPeriodOne F a).toSphere) :
    ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).posInertia = F.sigmaPos ∧
      ((L.toLink.linkingMatrix L.framing).map (Int.cast : ℤ → ℝ)).negInertia = F.sigmaNeg :=
  ⟨h.posInertia_linkingMatrix_eq.symm.trans
      (Knot.IntFramedLink.posInertia_linkingMatrix_ofPeriodOne F a),
    h.negInertia_linkingMatrix_eq.symm.trans
      (Knot.IntFramedLink.negInertia_linkingMatrix_ofPeriodOne F a)⟩

/-- A first Kirby move that adds a component is an insertion. -/
theorem isBlowUp_of_isStabilization
    {A : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {B : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
    (h : Kirby.IsStabilization A B) (hm : m' = m + 1) : Kirby.IsBlowUp A B := by
  refine h.resolve_right fun hBA => ?_
  obtain ⟨k, ι, -⟩ := hBA
  have := Fintype.card_le_of_injective ι ι.injective
  simp only [Fintype.card_fin] at this
  omega

/-- An unoriented isotopy from a labelled closure ends at a labelled closure of the same braid
once some components are reversed. -/
theorem exists_reverse_isLabelledClosure {β : Canon.BraidGroup n} {F G : Canon.SpatialFramedLink}
    {g : Fin n → Fin F.numComponents} (h : Canon.BraidGroup.IsLabelledClosure β F g)
    (hFG : F.IsIsotopicUnoriented G) :
    ∃ r g', Canon.BraidGroup.IsLabelledClosure β (G.reverseComponents r) g' := by
  obtain ⟨r, e, he⟩ := hFG.symm
  exact ⟨r, _, h.of_isIsotopicVia he.symm⟩

/-- **Braid closure presentation of a blow-up.** If the framed link `B` arises from the closure
`A` of a word `w` by inserting a split unknot of framing `±1`, it is isotopic without
orientations to the closure of `w` with two more strands and one last crossing of them of a sign
`o`, it has one component more, and its positive or negative index of inertia is one larger. -/
theorem exists_isFramedClosure_of_isBlowUp
    {A : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {B : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m'}
    {w : List (Fin (n - 1) × Bool)} {e : Fin m → ReshetikhinTuraev.Component w}
    (hA : Braid.IsFramedClosure w A e) (h : Kirby.IsBlowUp A B) :
    ∃ (o : Bool) (B' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m')
      (e' : Fin m' → ReshetikhinTuraev.Component (Canon.BraidWord.withCurl w o)),
      B.IsotopicB B'.toSphere ∧
        Braid.IsFramedClosure (Canon.BraidWord.withCurl w o) B'.toSphere e' ∧
        m' = m + 1 ∧
        ((B.toLink.linkingMatrix B.framing).map (Int.cast : ℤ → ℝ)).posInertia =
          ((A.toLink.linkingMatrix A.framing).map (Int.cast : ℤ → ℝ)).posInertia + cond o 1 0 ∧
        ((B.toLink.linkingMatrix B.framing).map (Int.cast : ℤ → ℝ)).negInertia =
          ((A.toLink.linkingMatrix A.framing).map (Int.cast : ℤ → ℝ)).negInertia + cond o 0 1 := by
  obtain ⟨L₀, v, hv, g, hiso, hF, -, hnum⟩ := hA.exists_isLabelledClosure
  set F : Canon.SpatialFramedLink := ⟨L₀.toPeriodOne, v, hv⟩
  have hAF : A.IsotopicB (Knot.IntFramedLink.ofPeriodOne F (Equiv.refl _)).toSphere := by
    refine Knot.IntFramedLink.isotopicB_of_toLink ?_ hnum
    refine hiso.trans (Knot.Link.IsotopicB.of_eq ?_)
    exact congrArg Knot.Link.toSphere (Knot.Link.ofPeriodOne_toPeriodOne L₀).symm
  obtain ⟨G, b, hBG⟩ := Knot.IntFramedLink.exists_isotopicB_ofPeriodOne B
  obtain ⟨A₀, B₀, hFA, hadd, hBG'⟩ := h.isBlowUp_ofPeriodOne hAF hBG
  obtain ⟨r, g', hA₁⟩ := exists_reverse_isLabelledClosure hF hFA
  obtain ⟨B₁, hadd₁, hB₀⟩ := hadd.exists_reverseComponents r
  obtain ⟨o, B₂, f', hB₁, hB₂, hcard, hpos, hneg⟩ := hadd₁.exists_isLabelledClosure hA₁
  have hFA₁ : F.IsIsotopicUnoriented (A₀.reverseComponents r) :=
    hFA.trans (A₀.isIsotopicUnoriented_reverseComponents r)
  have hGB₂ : G.IsIsotopicUnoriented B₂ := (hBG'.symm.trans hB₀).trans hB₁
  have hGB₁ : G.IsIsotopicUnoriented B₁ := hBG'.symm.trans hB₀
  have hm : m' = B₂.numComponents := by
    obtain ⟨_, e₁, -⟩ := hGB₂
    exact (Fin.equiv_iff_eq.1 ⟨b⟩).trans (Fin.equiv_iff_eq.1 ⟨e₁⟩)
  have hm₁ : m = (A₀.reverseComponents r).numComponents := by
    obtain ⟨_, e₁, -⟩ := hFA₁
    exact Fin.equiv_iff_eq.1 ⟨e₁⟩
  rw [← Canon.BraidWord.ofWord_withCurl] at hB₂
  obtain ⟨e', hcl, -⟩ := Braid.exists_isFramedClosure_of_isLabelledClosure
    (L := (Knot.IntFramedLink.ofPeriodOne B₂ (finCongr hm)).toSphere) hB₂ (finCongr hm)
    (Knot.Link.IsotopicB.of_eq rfl) fun _ => rfl
  refine ⟨o, _, e', hBG.trans ((Knot.IntFramedLink.isIsotopicUnoriented_iff_isotopicB_toSphere
    b (finCongr hm)).1 hGB₂), hcl, by omega, ?_, ?_⟩
  · have hAi := (inertia_eq_of_isotopicB_ofPeriodOne hAF).1
    rw [(inertia_eq_of_isotopicB_ofPeriodOne hBG).1, ← hGB₁.sigma_eq.1, hpos, hFA₁.sigma_eq.1]
    exact congrArg (· + cond o 1 0) hAi.symm
  · have hAi := (inertia_eq_of_isotopicB_ofPeriodOne hAF).2
    rw [(inertia_eq_of_isotopicB_ofPeriodOne hBG).2, ← hGB₁.sigma_eq.2, hneg, hFA₁.sigma_eq.2]
    exact congrArg (· + cond o 0 1) hAi.symm

end Export
