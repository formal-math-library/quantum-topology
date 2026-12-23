import Canon.Bridge.Proofs.Export.Manifold.SurfaceClassification
import Canon.Bridge.Proofs.Export.Manifold.SurfaceOrientable
import Canon.Lemmas.Surface.DiscType
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.GroupIso.NonseparatingBand

/-!
# Nonseparating annuli in closed oriented surfaces

The bands of the other part of the library, read as open embeddings of the cylinder, and the genus of a
surface that is not simply connected.

## Main results

* `Export.exists_nonseparating_annulus`: an open cylinder with connected complement of its core.
* `Export.exists_one_le_isOfType`: the genus is positive.
* `Export.exists_nonseparating_annulus_of_isClosedManifold`: both, for topological surfaces.
-/

open Set Function Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Export

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- In a closed connected oriented surface that is not simply connected there is an openly
embedded cylinder whose core has connected, nonempty complement. -/
theorem exists_nonseparating_annulus (o : Manifold.Orientation (𝓡 2) S)
    (hS : ¬ SimplyConnectedSpace S) :
    ∃ e : Circle × ℝ → S, IsOpenEmbedding e ∧
      IsConnected (range fun z : Circle => e (z, 0))ᶜ := by
  let C : Canon.ClosedOrientedManifold 2 := { carrier := S, orientation := o.toOther }
  obtain ⟨b, hb, hbc⟩ := C.exists_nonseparating_band hS
  obtain ⟨e, he, heb⟩ := hb.exists_isOpenEmbedding_circle
  have hcore : (range fun z : Circle => e (z, 0)) = range fun t : ℝ => b (t, 0) := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨x, rfl⟩ : ∃ x : ℝ, Circle.exp (2 * Real.pi * x) = z :=
        ⟨Complex.arg (z : ℂ) / (2 * Real.pi), by
          rw [mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_arg]⟩
      exact ⟨x, (heb x 0).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Circle.exp (2 * Real.pi * t), heb t 0⟩
  refine ⟨e, he, ⟨e (1, 1), ?_⟩, hcore ▸ hbc⟩
  rintro ⟨z, hz⟩
  simpa using congrArg Prod.snd (he.injective hz)

/-- A closed connected oriented surface that is not simply connected has positive genus. -/
theorem exists_one_le_isOfType (o : Manifold.Orientation (𝓡 2) S)
    (hS : ¬ SimplyConnectedSpace S) : ∃ g, 1 ≤ g ∧ Surface.IsOfType S g 0 0 := by
  let C : Canon.ClosedOrientedManifold 2 := { carrier := S, orientation := o.toOther }
  obtain ⟨g, e, -⟩ := Canon.StandardSurface.exists_diffeomorph_standardSurface C
  obtain ⟨k⟩ := Surface.nonempty_homeomorph_closedModel_standard g
  let φ : S ≃ₜ Surface.standard g := e.toHomeomorph.trans k
  refine ⟨g, Nat.one_le_iff_ne_zero.2 fun h0 => hS ?_,
    Surface.isOfType_of_homeomorph_standard φ⟩
  subst h0
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Canon.simplyConnectedSpace_sphere (by simp)
  exact (φ.trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere))
    |>.toHomotopyEquiv.simplyConnectedSpace

/-- In a topological closed connected oriented surface that is not simply connected there is an
open cylinder whose core has connected complement, and the genus is positive. -/
theorem exists_nonseparating_annulus_of_isClosedManifold {F : Type} [TopologicalSpace F]
    [ConnectedSpace F] (hF : TopManifold.IsClosedManifold 2 F)
    (ho : Nonempty (TopManifold.Orientation 2 F)) (hS : ¬ SimplyConnectedSpace F) :
    (∃ e : Circle × ℝ → F, IsOpenEmbedding e ∧
      IsConnected (range fun z : Circle => e (z, 0))ᶜ) ∧
      ∃ g, 1 ≤ g ∧ Surface.IsOfType F g 0 0 := by
  obtain ⟨cs, hcs, _, ⟨o⟩⟩ := exists_smooth_isOrientableB_of_surface hF ho
  have := hF.toOther.t2Space
  have := hF.toOther.compactSpace
  exact ⟨exists_nonseparating_annulus o hS, exists_one_le_isOfType o hS⟩

end Export
