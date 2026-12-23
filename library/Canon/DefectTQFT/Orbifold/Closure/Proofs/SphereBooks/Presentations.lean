/-
Two open books of the 3-sphere with signatures that differ by one.
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Present.ClosedBraid
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Presentation
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Braid.ClosedBraid.HopfClosure
import Canon.Lemmas.Braid.ClosureSurgery

/-!
# Two open books of the 3-sphere

The closed braids of `σ₀` and of `σ₀²` are the unknot with the framing `1` and the Hopf link with
the framings `0`.  Surgery on both gives the 3-sphere, and their signatures are `1` and `0`.

## Main results

* `FurtherProofs.Orbifold.isClosureSurgery_hopfWord`: surgery on the closed braid of `σ₀²`.
* `FurtherProofs.Orbifold.nonempty_presentation_sphere`: the open books.
-/

open scoped Manifold ContDiff
open Metric DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open ReshetikhinTuraev (Component)

noncomputable section

namespace FurtherProofs.Orbifold

/-- Surgery on the closed braid of `σ₀²` gives the 3-sphere. -/
theorem isClosureSurgery_hopfWord : Braid.IsClosureSurgery hopfWord
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Manifold.sphereOrientation 3) := by
  obtain ⟨h, g, hg⟩ := Kirby.Trace.exists_homeomorph_sphere_boundary_hopfTube 0
  refine ⟨2, ⟨Kirby.complexHopf, 0⟩, Component.mk hopfWord, ⟨id, hopfClosure,
    Braid.ClosedBraid.isClosedBraidFrom_closedBraid .., isotopicB_hopfClosure.symm, fun _ => rfl,
    by decide⟩, inferInstance, Kirby.hopfTube 0, fun i => ?_, h, g, hg⟩
  rw [Kirby.sphereLinkingNumber_corePair_hopfTube]
  fin_cases i <;> rfl

/-- **A word that presents the 3-sphere has an open book of it.** -/
theorem nonempty_presentation_sphere (ν : FundamentalGroup.Concat PUnit.{1} PUnit.unit ≃* PUnit.{1})
    {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    (h : Braid.IsClosureSurgery w (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (Manifold.sphereOrientation 3)) :
    Nonempty (Presentation ν w (fun _ => PUnit.unit) (fun _ => PUnit.unit)
      (BordismB.sphere 2).orientation
      (ContinuousMap.const (BordismB.sphere 2).carrier PUnit.unit)) := by
  obtain ⟨m, L₀, e, ⟨f, L, hL, hiso, he, hfr⟩, hs⟩ := h
  obtain ⟨T, -, -, -, hT, hlk, -⟩ := exists_roundTube hL
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      orientation := Manifold.sphereOrientation 3 }
    T.toSphere hT (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨h, g, h₁, h₂, h₃⟩ :=
    Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery hN
  have hS : Kirby.IsSurgery ⟨L.toSphere, L₀.framing⟩ N.carrier N.orientation :=
    ⟨inferInstance, T.toSphere.twist fun _ => 0, fun i => by
      rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hN.2.1, add_zero,
        hlk i, hfr i, he i], h, g, h₁, h₂, h₃⟩
  have := hS.connectedSpace
  have := hs.connectedSpace
  obtain ⟨Φ, hΦ⟩ := ShortProofs.SurgeryHQFT.exists_diffeomorph_of_isSurgery hS
    (hs.of_isotopicB ⟨Equiv.refl _, fun _ => false, hiso, fun _ => rfl⟩)
  obtain ⟨σ, hσ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hN
  let Ψ := Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞
  exact nonempty_presentation _ w _ _ _ _ ⟨ShortProofs.SurgeryHQFT.wordRow_slotRow_one w, m, f, L,
    T.toSphere, fun y => Ψ (Φ (σ y)), hL, hlk, (hσ.comp_diffeomorph Φ hΦ).comp_diffeomorph Ψ
      (Manifold.ModelChange.preserves_equiv _ _ _),
    _, ContinuousMap.Homotopic.refl _, fun a => ⟨Path.refl _, fun s => rfl, rfl⟩⟩

end FurtherProofs.Orbifold
