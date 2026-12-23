import Canon.Bridge.Proofs.ClarkMorrisonWalker.FramedPresentations
import Canon.ClarkMorrisonWalker.Presentation
import Canon.Lemmas.BarNatan.PlaneRecord

/-!
# Every link has a chosen diagram

## Main results

* `ClarkMorrisonWalker.nonempty_diagramChoice`: every link of `ℝ³` has a chosen diagram.
* `ClarkMorrisonWalker.nonempty_sphereDiagramChoice`: every link of the 3-sphere has one.
-/

noncomputable section

open scoped Manifold
open Metric Knot

namespace ClarkMorrisonWalker

open BarNatan

/-- **Every link of `ℝ³` has a chosen diagram.** -/
theorem nonempty_diagramChoice {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Nonempty (DiagramChoice L) := by
  obtain ⟨X, F, h, f, -⟩ := Link.exists_frame_isotopy L
  subst h
  have he : F.link = F.link.sublink (Equiv.refl (Fin F.n)).toEmbedding := Link.ext fun i t => rfl
  exact ⟨⟨X.ofFrame F, X.frameOfFrame F, OrientedTangleDiagram.isPlaneRecord_ofFrame X F,
    Equiv.refl _, he ▸ f⟩⟩

/-- **Every link of the 3-sphere has a chosen diagram.** -/
theorem nonempty_sphereDiagramChoice {n : ℕ}
    (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    Nonempty (SphereDiagramChoice L) := by
  obtain ⟨X, F, h, ⟨f⟩⟩ := Link.exists_frame_sphereIsotopy L
  subst h
  have he : F.link = F.link.sublink (Equiv.refl (Fin F.n)).toEmbedding := Link.ext fun i t => rfl
  exact ⟨⟨X.ofFrame F, X.frameOfFrame F, OrientedTangleDiagram.isPlaneRecord_ofFrame X F,
    Equiv.refl _, he ▸ f⟩⟩

end ClarkMorrisonWalker

end
