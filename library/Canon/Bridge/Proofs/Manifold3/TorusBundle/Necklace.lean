import Canon.Lemmas.TorusBundle.Necklace
import Canon.Other.Proofs.Lemmas.Braid.SeifertModel

/-!
# The necklaces of torus bundles as closed braids

Neighbouring rings clasp, the clasps alternate in sign, and the unknot threads the necklace, so
that it links no ring.  As a closed pure braid the unknot is the strand at `0`, the rings are the
following strands, and all clasps are squares of bands, the closing one passing round the strand
at `0`.

## Main definitions

* `Canon.BraidGroup.necklaceBraid`: the braid;
* `Canon.SpatialFramedLink.IsNecklaceModel`: the framed link.
-/

noncomputable section

namespace Canon

namespace BraidGroup

/-- The pure braid of a necklace of `2 * m` rings round the strand at `0`: the clasps of the ring
`2 * j + 1` with the next have sign `ε`, the others `-ε`, and the closing clasp is conjugated by
the clasp of sign `δ` of the first ring with the strand at `0`. -/
def necklaceBraid (m : ℕ) (ε δ : ℤ) : BraidGroup (2 * m + 1) :=
  ((List.range m).map fun j => natBand _ (2 * j + 1) (2 * j + 2) ^ (2 * ε)).prod *
    ((List.range (m - 1)).map fun j => natBand _ (2 * j + 2) (2 * j + 3) ^ (-(2 * ε))).prod *
    (natBand _ 0 1 ^ (2 * δ) * natBand _ 1 (2 * m) ^ (-(2 * ε)) * natBand _ 0 1 ^ (-(2 * δ)))

end BraidGroup

/-- The framed link is, framings apart, the closure of the braid of a necklace with its
components numbered by the positions through `e`, and its framing numbers are those given. -/
def SpatialFramedLink.IsNecklaceModel (L : SpatialFramedLink) {m : ℕ} (a : Fin (2 * m) → ℤ)
    (ε δ : ℤ) (e : Fin (2 * m + 1) ≃ Fin L.numComponents) : Prop :=
  (∃ (φ : Fin L.numComponents → ℝ → EuclideanSpace ℝ (Fin 3))
    (hφ : ∀ i, IsFraming (L.curve i) (φ i)),
      (BraidGroup.necklaceBraid m ε δ).IsLabelledClosure ⟨L.toLink, φ, hφ⟩ e) ∧
    ∀ p, L.framingNumber (e p) = necklaceFraming a p

end Canon

end
