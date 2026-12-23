/-
Parallels of a tube of space as the mirror image of a link.
-/
import Canon.Lasagna.SphereProduct.Proofs.CapCup.FramedShells
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Models.StatementNotions.Shapes.Constructor

/-!
# Parallels as mirror images

## Main results

* `Lasagna.Shape.IsPlaced.isFramedMirror`: a framed link made of parallels of a tube is the mirror
  image of every link whose mirror has the same curves.
-/

open Metric
open scoped Manifold

noncomputable section

namespace Lasagna

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

variable {m n : ℕ} {L : Knot.Link (𝓡 3) E3 m} {T : Knot.Tube L} {K : SphereLink} {σ : Type}
  {cmp : σ → Fin m} {place : σ → ℂ} {dir : σ → ℝ} {Y : Knot.Link (𝓡 3) E3 n}

/-- **Parallels of a tube of space** are the mirror image of every link whose mirror has the same
curves. -/
theorem Shape.IsPlaced.isFramedMirror (hK : Shape.IsPlaced T.toSphere K cmp place dir)
    (e : Fin n ≃ σ) (h : ∀ i t, Y.mirror i t = T (cmp (e i)) (dir (e i) * t, place (e i))) :
    IsFramedMirror K Y := by
  have hc : ∀ i, (Y.mirror.toSphere i : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      fun t => T.toSphere (cmp (e i)) (dir (e i) * t, place (e i)) :=
    fun i => funext fun t => congrArg Knot.stereoInv (h i t)
  rw [IsFramedMirror, hK.tangents_eq]
  ext v
  constructor
  · rintro ⟨a, t, c, hc0, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective a
    refine ⟨i, t, c, hc0, ?_⟩
    rw [hc]
  · rintro ⟨i, t, c, hc0, rfl⟩
    refine ⟨e i, t, c, hc0, ?_⟩
    rw [hc]

end Lasagna

end
