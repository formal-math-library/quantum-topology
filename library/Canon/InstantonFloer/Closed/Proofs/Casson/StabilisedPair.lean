/-
A twice stabilised marked splitting of a homology sphere.
-/
import Canon.Bridge.Proofs.Casson.Transfer
import Canon.Bridge.Proofs.Heegaard.NodeSides
import Canon.InstantonFloer.Closed.Proofs.Casson.MarkingChange
import Canon.InstantonFloer.Closed.Proofs.Casson.NodeStabilisation
import Canon.InstantonFloer.Closed.Proofs.Casson.StabiliseChange
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.StabilisationMarking

/-!
# A twice stabilised marked splitting

A homology sphere has a marked splitting of genus at least two and a splitting of genus two more
with standard generators that have the sense of a boundary and whose classes in the two
handlebodies are, in suitable free generators, the words of the first marking stabilised twice.

## Main results

* `FarTopology.InstantonClosed.Casson.exists_stabilisedPair_middleSurface`: the splitting.
-/

noncomputable section

open Set Topology Canon Canon.CassonHeegaard
open scoped Manifold ContDiff
open FundamentalGroup (fundamentalGroupMulEquivOfPath)
open Canon.SurfaceWord (orientableWord)

namespace FarTopology.InstantonClosed.Casson

/-- A twice stabilised marked splitting of a homology sphere, the last one the two sides of a
middle surface of a flow. -/
theorem exists_stabilisedPair_middleSurface {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) :
    ∃ (g : ℕ) (U₀ V₀ : Set (OrientedHomologySphere.ofData M o hM).carrier)
      (D : HeegaardFlow (OrientedHomologySphere.ofData M o hM).toClosedOrientedManifold)
      (S : D.MiddleSurface) (U V : Set (OrientedHomologySphere.ofData M o hM).carrier)
      (m : HeegaardMarking (OrientedHomologySphere.ofData M o hM).orientation g U₀ V₀)
      (base : ↥(U ∩ V)) (x : Fin (g + 1 + 1) × Fin 2 → FundamentalGroup ↥(U ∩ V) base)
      (eU : FreeGroup (Fin (g + 1 + 1)) ≃*
        FundamentalGroup ↥U (Set.inclusion Set.inter_subset_left base))
      (eV : FreeGroup (Fin (g + 1 + 1)) ≃*
        FundamentalGroup ↥V (Set.inclusion Set.inter_subset_right base)),
      (D.zeros 1).card = g + 1 + 1 ∧ U = S.sideBelow 0 ∧ V = S.reverse.sideBelow 0 ∧
      2 ≤ g ∧ IsHeegaardSplitting (g + 1 + 1) U V ∧
      CharacterVariety.IsStandardSurfaceGenerators (fun i => x (i, 0)) (fun i => x (i, 1)) ∧
      Bridge.HasBoundaryBasis o U V x ∧
      (∀ j, eU (stabiliseLeft (stabiliseLeft m.leftWord) j) = FundamentalGroup.map
        ⟨Set.inclusion Set.inter_subset_left, continuous_inclusion Set.inter_subset_left⟩ base
        (x j)) ∧
      ∀ j, eV (stabiliseRight (stabiliseRight m.rightWord) j) = FundamentalGroup.map
        ⟨Set.inclusion Set.inter_subset_right, continuous_inclusion Set.inter_subset_right⟩ base
        (x j) := by
  set X := OrientedHomologySphere.ofData M o hM
  have : ConnectedSpace X.carrier := X.isIntegralHomologySphere.connectedSpace
  have : ConnectedSpace M := this
  obtain ⟨g, U₀, V₀, U₁, V₁, N, hg, h₀, h₁, hN, hst₁, hst₂⟩ :=
    exists_twice_stabilised X.toClosedOrientedManifold
  have h₂ := hN ▸ N.isHeegaardSplitting_lowSide
  obtain ⟨m₀, m₁', hl₁, hr₁⟩ := hst₁.exists_marking_stabilise X.orientation h₀ h₁
  obtain ⟨m₁, m₂, hl₂, hr₂⟩ := hst₂.exists_marking_stabilise X.orientation h₁ h₂
  obtain ⟨s, P, hs, hsP⟩ := exists_relatorAutomorphism_of_markings (by omega) m₁ m₁'
  obtain ⟨r₁, C₁, hr₁R, hr₁C⟩ := exists_rotationEquiv g
  obtain ⟨r₂, C₂, hr₂R, hr₂C⟩ := exists_rotationEquiv (g + 1)
  obtain ⟨T, hT, hT'⟩ := exists_extendEquiv
    ((Fin.castSucc_injective (g + 1)).prodMap Function.injective_id) (r₁.trans s)
  have hlast : ∀ k : Fin 2, T (FreeGroup.of (Fin.last (g + 1), k)) =
      FreeGroup.of (Fin.last (g + 1), k) := fun k =>
    hT' _ fun a h => (Fin.castSucc_lt_last a.1).ne (congrArg Prod.fst h)
  set σ := T.trans r₂
  have hσ : σ (orientableWord (g + 1 + 1)) = orientableWord (g + 1 + 1) := by
    rw [MulEquiv.trans_apply, apply_orientableWord_succ hT hlast
      (by rw [MulEquiv.trans_apply, hr₁R, hs]), hr₂R]
  obtain ⟨α, hα⟩ := exists_leftWord_change m₁ m₁' P s hsP
  obtain ⟨β, hβ⟩ := exists_rightWord_change m₁ m₁' P s hsP
  obtain ⟨a, ha⟩ := lift_stabiliseLeft_change hT hlast (v := stabiliseLeft m₀.leftWord)
    (κ := (MulAut.conj (FreeGroup.lift m₁'.leftWord C₁)).trans α) fun j => by
      rw [MulEquiv.trans_apply, hα, lift_rotationEquiv hr₁C, hl₁, FreeGroup.lift_apply_of]
      rfl
  obtain ⟨b, hb⟩ := lift_stabiliseRight_change hT hlast (v := stabiliseRight m₀.rightWord)
    (κ := (MulAut.conj (FreeGroup.lift m₁'.rightWord C₁)).trans β) fun j => by
      rw [MulEquiv.trans_apply, hβ, lift_rotationEquiv hr₁C, hr₁, FreeGroup.lift_apply_of]
      rfl
  have hgen : CharacterVariety.IsStandardSurfaceGenerators
      (fun i => markingGen m₂ (i, 0)) (fun i => markingGen m₂ (i, 1)) := m₂.generators
  refine ⟨g, U₀, V₀, N.flow, N.middle, _, _, m₀, m₂.base,
    fun j => FreeGroup.lift (markingGen m₂) (σ (FreeGroup.of j)),
    (a.trans (MulAut.conj (FreeGroup.lift m₂.leftWord C₂))).trans m₂.freeLeft,
    (b.trans (MulAut.conj (FreeGroup.lift m₂.rightWord C₂))).trans m₂.freeRight,
    hN, (Bridge.sideBelow_zero N.middle).symm,
    by simpa using (Bridge.reverse_sideBelow_zero N.middle).symm,
    hg, h₂, isStandardSurfaceGenerators_change hgen (MulEquiv.refl _) σ hσ, ?_,
    fun j => ?_, fun j => ?_⟩
  · simpa [equivOfPath_refl] using hasBoundaryBasis_change
      (hasBoundaryBasis_markingGen (o := o) (by omega) m₂) (Path.refl _) σ hσ
  · have h : FreeGroup.lift m₂.leftWord (σ (FreeGroup.of j)) =
        MulAut.conj (FreeGroup.lift m₂.leftWord C₂)
          (a (stabiliseLeft (stabiliseLeft m₀.leftWord) j)) := by
      rw [MulEquiv.trans_apply, lift_rotationEquiv hr₂C, hl₂, ha]
      rfl
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, ← h, m₂.lift_leftWord]
    exact m₂.freeLeft.apply_symm_apply _
  · have h : FreeGroup.lift m₂.rightWord (σ (FreeGroup.of j)) =
        MulAut.conj (FreeGroup.lift m₂.rightWord C₂)
          (b (stabiliseRight (stabiliseRight m₀.rightWord) j)) := by
      rw [MulEquiv.trans_apply, lift_rotationEquiv hr₂C, hr₂, hb]
      rfl
    rw [MulEquiv.trans_apply, MulEquiv.trans_apply, ← h, m₂.lift_rightWord]
    exact m₂.freeRight.apply_symm_apply _

end FarTopology.InstantonClosed.Casson
