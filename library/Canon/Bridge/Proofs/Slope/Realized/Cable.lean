/-
Realised degree branches pass from a knot to its cables.
-/
import Canon.Other.Proofs.Lemmas.KnotPolynomial.IteratedTorusSlopes

/-!
# Realised branches of cables

If in every smooth Seifert-framed tube about a knot the coloured Jones polynomials have branches
realised by straight surfaces, then the same holds for every non-trivial cable of the knot; so it
holds for iterated torus knots.

## Main definitions

* `Canon.Knot.IsRealizedEverywhere`: realised in every such tube about the knot.

## Main results

* `Canon.Knot.IsIteratedTorusKnot.isRealizedEverywhere`
* `Canon.Knot.IsNontrivialCable.isRealizedEverywhere`
-/

noncomputable section

open Set Topology Filter

namespace Canon

open CableSurface

/-- In every smooth, orientation preserving, Seifert-framed tube about the knot the coloured Jones
polynomials of every diagram of it are realised by straight surfaces. -/
def Knot.IsRealizedEverywhere (K : Knot) : Prop :=
  ∀ {τ : SolidTorus → SphereThree} (hτ : IsTube τ), IsOrientationPreservingTube τ →
    IsSeifertFramed τ → Canon.IsSmoothTube τ → tubeCore τ = K.1.sphereImage →
      ∀ {D : LinkDiagram}, D.Represents K.1 → IsRealized hτ D.coloredJones

/-- An iterated torus knot is realised in every tube. -/
theorem Knot.IsIteratedTorusKnot.isRealizedEverywhere {K : Knot}
    (h : Knot.IsIteratedTorusKnot K) : K.IsRealizedEverywhere :=
  fun hτ ho hn hs hK _ hD => h.isRealized hτ ho hn hs hK hD

/-- A non-trivial cable of a knot realised in every tube is realised in every tube. -/
theorem Knot.IsNontrivialCable.isRealizedEverywhere {p q : ℤ} {C K : Knot}
    (hc : Knot.IsNontrivialCable p q C K) (hC : C.IsRealizedEverywhere) :
    K.IsRealizedEverywhere := by
  intro τ' hτ' ho' hn' hs' hK' D' hD'
  obtain ⟨P, Q, hQ, hcab⟩ := hc.exists_natCast
  obtain ⟨D, hD⟩ := C.1.exists_represents
  have hf := hcab.coloredJones_eq hQ hD hD'
  obtain ⟨hco, σ, L, ho, hn, hs, hC', hL, hiso⟩ := hcab
  have hσ := ho.isTube
  obtain ⟨f, hfo, hfσ⟩ := hσ
  have h1 : IsRealized (isTube_cableTube (one_le_two.trans hQ) hfo hfσ hco) D'.coloredJones :=
    (hC ho.isTube ho hn hs hC' hD).cable hQ hco _
      (fun m => LinkDiagram.coloredJones_neg (hD.isKnotDiagram_iff.2 C.2) m) hf
  obtain ⟨e, ε, hε, he⟩ := exists_exteriorHomeomorph_of_isIsotopicUnoriented hiso.symm
    (isTube_cableTube (one_le_two.trans hQ) hfo hfσ hco) hτ'
    (isOrientationPreservingTube_cableTube _ ho hco) ho'
    (isSeifertFramed_cableTube _ C ho hn hC' hco) hn' (isSmoothTube_cableTube _ hs hco) hs'
    ((tubeCore_cableTube _ σ).trans hL.symm) hK'
  exact h1.map e hε he

end Canon
