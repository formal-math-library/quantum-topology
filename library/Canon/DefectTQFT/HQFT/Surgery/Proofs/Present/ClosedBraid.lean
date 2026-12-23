/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Braid.ClosureSurgeryExists
import Canon.DefectTQFT.HQFT.SurgeryInvariant
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Monodromy.Rows
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Tube
import Canon.Lemmas.Kirby.SurgeryIsotopy
import Canon.Lemmas.Kirby.SurgeryOriented
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryMapDiffeomorph
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Closed manifolds as surgeries on closed braids

The results of surgery on one framed link are diffeomorphic.  As every closed connected oriented
manifold is surgery on the closure of a braid word, it has a surgery map from the sphere, which
with trivial labels presents the manifold with a constant map.

## Main results

* `ShortProofs.SurgeryHQFT.exists_diffeomorph_of_isSurgery`: the diffeomorphism.
* `ShortProofs.SurgeryHQFT.exists_isXBraidSurgery_const`: the presentation.
-/

open Set Filter Metric DefectTQFT
open DefectTQFT.SurgeryHQFT DefectTQFT.SurgeryHQFT.OpenBook
open scoped Manifold ContDiff Topology

universe w' v'

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- **The results of surgery on one framed link** in the 3-sphere are related by an orientation
preserving diffeomorphism. -/
theorem exists_diffeomorph_of_isSurgery {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {M M' : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M}
    [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'} (h : Kirby.IsSurgery L M o)
    (h' : Kirby.IsSurgery L M' o') : ∃ Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M', o.Preserves o' Φ := by
  obtain ⟨e, U, hU, ⟨x, hx⟩, hs, ho⟩ := h.exists_homeomorph_contMDiffOn_preservesAt h'
  obtain ⟨P, hP, hPc, hPU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hx)
  obtain ⟨Φ, hΦ, -⟩ := Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn_homotopic e hPc
    fun y hy => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hU.mem_nhds (hPU hy)) fun z hz => hs.contMDiffAt (hU.mem_nhds hz))
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (ho y (hPU hy)))
  have hΦx : o.PreservesAt o' Φ x := (ho x hx).congr_of_eventuallyEq
    (eventually_of_mem hP fun y hy => (hΦ hy).symm)
  exact ⟨Φ, fun y => hΦx.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_univ (fun z _ => Φ.isLocalDiffeomorph z) (mem_univ x) (mem_univ y)⟩

/-- Trivial labels return to themselves along every braid word. -/
theorem wordRow_slotRow_one {G : Type w'} [Group G] {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    wordRow (fun _ : ReshetikhinTuraev.Component w => (1 : G)) w (slotRow w fun _ => 1) =
      slotRow w fun _ => 1 := by
  let ρ : PathDegree (punctured n) G :=
    { deg := fun _ => 1, deg_congr := fun _ => rfl, deg_trans := fun _ _ => (one_mul 1).symm }
  refine (wordRow_legRow ρ _ (ReshetikhinTuraev.Component.mk w) w fun _ => one_mul 1).trans
    (congrArg List.ofFn (funext fun k => Prod.ext rfl (Quotient.sound ?_)))
  exact Equiv.Perm.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl _ _)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

/-- **A closed connected oriented manifold with a constant map** is presented by surgery on a
closed braid with trivial labels. -/
theorem exists_isXBraidSurgery_const {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] (o : Manifold.Orientation (𝓡 3) M) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
      IsXBraidSurgery φ w (fun _ => 1) (fun _ => 1) o (ContinuousMap.const M x) := by
  obtain ⟨n, w, m, L₀, e, ⟨f, L, hL, hiso, he, hfr⟩, hs⟩ := Braid.exists_isClosureSurgery o
  obtain ⟨T, -, -, -, hT, hlk, -⟩ := exists_roundTube hL
  obtain ⟨N, hN⟩ := Manifold3.exists_closed_isOrientedDehnSurgery
    { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
      orientation := Manifold.sphereOrientation 3 }
    T.toSphere hT (p := fun _ => 0) (q := fun _ => 1) fun _ => isCoprime_one_right
  obtain ⟨h, g, h₁, h₂, h₃⟩ :=
    Kirby.Trace.exists_homeomorph_boundary_twist_of_isOrientedDehnSurgery hN
  have hS : Kirby.IsSurgery ⟨L.toSphere, L₀.framing⟩ N.carrier N.orientation :=
    ⟨inferInstance, T.toSphere.twist fun _ => 0, fun i => by
      rw [Knot.Tube.sphereLinkingNumber_corePair_twist_of_preservesOrientation hN.2.1, add_zero,
        hlk i, hfr i, he i], h, g, h₁, h₂, h₃⟩
  have := hS.connectedSpace
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_isSurgery hS
    (hs.of_isotopicB ⟨Equiv.refl _, fun _ => false, hiso, fun _ => rfl⟩)
  obtain ⟨σ, hσ⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hN
  exact ⟨n, w, wordRow_slotRow_one w, m, f, L, T.toSphere, fun y => Φ (σ y), hL, hlk,
    hσ.comp_diffeomorph Φ hΦ, _, ContinuousMap.Homotopic.refl _, fun a =>
      ⟨Path.refl _, fun s => rfl, by simp [strandDegree]⟩⟩

end ShortProofs.SurgeryHQFT

end
