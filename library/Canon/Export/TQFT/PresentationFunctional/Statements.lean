/-
The functional on the skein module given by a surgery presentation with Kirby coloured components.
-/
import Canon.Bordism.Basic
import Canon.Knot.SurgerySignature
import Canon.Export.Skein.ColouredLink
import Canon.Export.TQFT.LevelConstants
import Canon.Export.TQFT.SurgeryIdentification
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The functional of a surgery presentation
-/

open scoped Manifold ContDiff
open Metric

noncomputable section

namespace Export

/-- **The functional of a surgery presentation.**  Let `M` be a closed oriented 3-manifold
obtained by surgery on the framed link `L` of the 3-sphere, with the tube `T` of `L`, whose
parallels have the framings as linking numbers, and the gluing identification `g`.  Let `p ≥ 3`
and let `a` be a primitive `2p`-th root of unity.  Some linear functional on the skein module of
`M` takes, on the image under `g` of a framed link of the exterior of the tube, the value
`η ^ (1 + k) κ ^ (-σ)` times the bracket in the sphere of that link beside the bands of `T`
coloured by `ω_p`, where `k` is the number of components of `L` and `σ` the signature of its
linking matrix.

Catalogue: qt-thm-w-export-exists-presentationfunctional
Convention: the complement of `L` is read as the exterior of the closed tube, and skeins there by the framed links which span them; the bracket of a skein of the sphere is its multiple of the class of the empty link; the bands of `L` are the real diameters of the tube, the parallel giving the framing. -/
theorem exists_presentationFunctional (M : BordismB.ClosedOrientedManifold 3) {k : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (T : Knot.Tube L.toLink)
    (hT : ∀ i, ∃ P : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ t, P 0 t = L.toLink i t) ∧ (∀ t, P 1 t = T i (t, 1)) ∧
        P.sphereLinkingNumber 0 1 = L.framing i)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M.carrier)
    (hg : IsSurgeryIdentification T M.orientation g)
    (p : ℕ) (hp : 3 ≤ p) (a : ℂˣ) (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) :
    ∃ Φ : Skein.SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ,
      ∀ (l : ℕ) (K : Skein.FramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (b : Fin l → ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Λ : Skein.FramedLink (𝓡 3) M.carrier),
        IsBandParametrisation K b →
        (∀ x ∈ K, ∀ (i : Fin k) (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 → T i (t, w) ≠ x) →
        (Λ : Set M.carrier) = g '' (K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
          Φ (Skein.SkeinModule.mk M.orientation ℂ a Λ) •
              Skein.SkeinModule.mk (Manifold.sphereOrientation 3) ℂ a ∅ =
            (levelEta p a ^ (1 + k) * levelKappa p a ^ (-L.surgerySignature)) •
              colouredLink (Manifold.sphereOrientation 3) a
                (Fin.append (fun _ : Fin l => (Polynomial.X : Polynomial ℂ))
                  fun _ : Fin k => levelKirbyColour p a)
                (Fin.append b fun i q => T i (2 * Real.pi * q.1, (q.2 : ℂ))) := sorry

end Export

end
