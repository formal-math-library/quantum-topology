/-
HOMFLY-PT invariants coloured by symmetric powers, as values of satellites in the skein of space.
-/
import Canon.Homfly.IdempotentClosure
import Canon.Homfly.Satellite
import Canon.Homfly.TwoVariableField
import Canon.Knot.SelfLinking

/-!
# HOMFLY-PT invariants coloured by symmetric powers

The invariant of a link coloured by the `r`-th symmetric power is the value of its satellite with
the closed idempotent of the row of `r` cells on every component, the components having framing
zero, in the skein with `x = 1`, `v = a⁻¹` and `s = q`.

* `Homfly.IsSymmetricColouredHomfly L P`: the unreduced invariants of every degree.
* `Homfly.symmetricUnknotValue r`: their values on the unknot.
* `Homfly.IsReducedSymmetricColouredHomfly L P`: the invariants divided by those of the unknot.
-/

noncomputable section

namespace Homfly

open Set
open scoped Manifold

/-- The Young diagram with the single row of `r` cells, the colour `S^r`. -/
def symmetricColour (r : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLens [r] (List.sortedGE_iff_pairwise.2 (List.pairwise_singleton _ _))

/-- The element `y` is the value of the satellite of the framed link `L` by the closed idempotent of
`μ` on every component, in the skein of space at `z = s - s⁻¹`, where the empty link has the value
`1`. -/
def IsSatelliteValue {F : Type*} [Field F] (x v s : Fˣ) {k : ℕ}
    (L : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k) (μ : YoungDiagram) (y : F) : Prop :=
  ∃ (E : Fin k → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (hE : IsTubularFamily L E)
    (Q : ClosedSkein Annulus.region x v ((s : F) - ((s⁻¹ : Fˣ) : F)))
    (X : ClosedSkein (univ : Set ℂ) x v ((s : F) - ((s⁻¹ : Fˣ) : F)) →ₗ[F] F),
    Annulus.IsIdempotentClosure x v s μ Q ∧
      X (ClosedSkein.mk x v _ (ClosedLink.empty univ)) = 1 ∧
      X (ClosedSkein.pushMap hE.isEmbeddingFamily x v _ fun _ => Q) = y

/-- The function `P` gives, for every `r`, the unreduced HOMFLY-PT invariant `P r ∈ ℚ(a, q)` of the
link `L` with every component coloured by the `r`-th symmetric power `S^r` of the vector
representation and framed with framing zero: the value of the satellite of this framed link by
the closed idempotent of the row of `r` cells, in the framed Homfly skein with `x = 1`,
`v = a⁻¹`, `s = q`, where `L₊ - L₋ = (q - q⁻¹) L₀`, a positive curl is the factor `a` and the empty
link has value `1`. At `a = q ^ N` it is the invariant of the quantum group of `gl_N`.

See more: krss-knots-quivers-correspondence p.7
See more: stosic-wedrich-rational-links-dt p.2
See more: aiston-morton-idempotents-hecke p.25
Convention: of the two mirror conventions in use, Aiston and Morton's at `v = a⁻¹`, `s = q`: a positive curl is `a ^ r q ^ (r (r - 1))`, the direction in which framing acts in KRSS, whose `3₁`, with positive powers of `a`, is the left-handed trefoil; Stošić and Wedrich give a positive curl `a ^ (-j)`, so, signs of framing aside, their invariant of a link is this one at `a⁻¹`, `q⁻¹`, that of the mirror image. Framing zero on every component, so for a knot `a P(L₊) - a⁻¹ P(L₋) = (q - q⁻¹) P(L₀)` at `r = 1`; for several components this differs from the writhe-normalised invariant by a power of `a ^ r q ^ (r (r - 1))` given by the linking numbers; links lie in `ℝ³`. -/
def IsSymmetricColouredHomfly {k : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (P : ℕ → AQField) : Prop :=
  ∀ r, ∃ L' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k, L'.toLink = L ∧
    (∀ (i : Fin k) (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
      K.toFun 0 = L'.toFun i → K.framing 0 = L'.framing i → K.IsSelfLinkingNumber 0) ∧
    IsSatelliteValue 1 AQField.a⁻¹ AQField.q L' (symmetricColour r) (P r)

/-- The unreduced invariant of the unknot coloured by `S^r`:
`∏_{i = 1}^{r} (a q ^ (i - 1) - a⁻¹ q ^ (1 - i)) / (q ^ i - q ^ (-i))`, equal to
`a ^ (-r) q ^ r (a²; q²)_r / (q²; q²)_r`.

See more: krss-knots-quivers-correspondence p.19
See more: aganagic-vafa-large-n-duality p.10
Convention: `Q = a²` and `q²` are the variables of Aganagic and Vafa; `1` for `r = 0`. -/
def symmetricUnknotValue (r : ℕ) : AQField :=
  ∏ i ∈ Finset.range r,
    (((AQField.a * AQField.q ^ i : AQFieldˣ) : AQField) - ↑(AQField.a * AQField.q ^ i)⁻¹) /
      (((AQField.q ^ (i + 1) : AQFieldˣ) : AQField) - ↑(AQField.q ^ (i + 1))⁻¹)

/-- The function `P` gives, for every `r`, the reduced HOMFLY-PT invariant of the link `L` with
every component coloured by `S^r` and framed with framing zero: the unreduced invariant divided
by that of the unknot.

See more: krss-knots-quivers-correspondence p.7
See more: stosic-wedrich-rational-links-dt p.2
Convention: one division by the unknot, also for links with several components; the handedness is that of `Homfly.IsSymmetricColouredHomfly`, so the left-handed trefoil has KRSS's `a² q⁻² + a² q² - a⁴` and Stošić and Wedrich's values are these at `a⁻¹`, `q⁻¹`. -/
def IsReducedSymmetricColouredHomfly {k : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (P : ℕ → AQField) : Prop :=
  IsSymmetricColouredHomfly L fun r => P r * symmetricUnknotValue r

end Homfly
