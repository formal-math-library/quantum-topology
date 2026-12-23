/-
A chain of steps in nested pieces of a family of bands has bounded length.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Tori.InteriorMesh
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Canon.Manifold3.TorusDecomposition.Proofs.Existence.Chain
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.SmoothBalls

/-!
# Chains of steps

A chain of steps starts with bands whose piece at hand has commutative fundamental group if it
meets the boundary, and each later step is in a new piece of the one before.  Its pieces are
nested stages of the interior that carry no edge, as a torus carried to the edge would be parallel
to the boundary of its piece.  So for a manifold homeomorphic to a polyhedron of space the length
is bounded by the size of the polyhedron.

## Main definitions

* `NormalSurfaces.TorusUniqueness.BandFamily.HasStepChain`: a piece is reached by a chain.

## Main results

* `NormalSurfaces.TorusUniqueness.BandFamily.HasStepChain.exists_stages`: the stages.
* `NormalSurfaces.TorusUniqueness.BandFamily.HasStepChain.lt_of_step`: **the bound**.
-/

noncomputable section

open Set Function Topology Metric
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness.BandFamily

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [SecondCountableTopology M]

/-- The piece of `y` is reached by `n` steps, each in a piece that the one before made. -/
inductive HasStepChain : BandFamily M → M → ℕ → Prop
  | start {S : BandFamily M} {y : M} (hn : 0 < S.n) (hy : y ∈ S.cut)
      (hc : (S.piece y ∩ (𝓡∂ 3).boundary M).Nonempty →
        ∀ (z : S.piece y) (a b : FundamentalGroup ↥(S.piece y) z), Commute a b) :
      HasStepChain S y 0
  | step {S : BandFamily M} {y : M} {n : ℕ} (h : HasStepChain S y n) (s : S.Step)
      (hs : s.x ∈ S.piece y) {y' : M} (hy' : y' ∈ s.next.cut) (hyy' : y' ∈ S.piece y) :
      HasStepChain s.next y' (n + 1)

namespace HasStepChain

variable {S : BandFamily M} {y : M} {n : ℕ}

/-- A reached piece is one of a family with bands. -/
theorem pos_and_mem (h : HasStepChain S y n) : 0 < S.n ∧ y ∈ S.cut := by
  cases h with
  | start hn hy _ => exact ⟨hn, hy⟩
  | step _ _ _ hy' _ => exact ⟨Nat.succ_pos _, hy'⟩

/-- A reached piece that meets the boundary lies in one with commutative fundamental group. -/
theorem exists_commutative (h : HasStepChain S y n)
    (hb : (S.piece y ∩ (𝓡∂ 3).boundary M).Nonempty) :
    ∃ P, S.piece y ⊆ P ∧ ∀ (z : P) (a b : FundamentalGroup P z), Commute a b := by
  induction h with
  | start hn hy hc => exact ⟨_, subset_rfl, hc hb⟩
  | @step S y n h s hs y' hy' hyy' ih =>
    have hsub : s.next.piece y' ⊆ S.piece y := by
      rw [S.piece_eq hyy']
      exact s.piece_next_subset y'
    obtain ⟨P, hP, hc⟩ := ih (hb.mono (inter_subset_inter_left _ hsub))
    exact ⟨P, hsub.trans hP, hc⟩

variable [CompactSpace M] [ConnectedSpace M] (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
  (hirr : Manifold3.IsIrreducible M)
  (hbd : ∀ x ∈ (𝓡∂ 3).boundary M,
    Nonempty (↥(connectedComponentIn ((𝓡∂ 3).boundary M) x) ≃ₜ Circle × Circle))

include hM hirr hbd in
/-- The piece of a step is in the interior. -/
theorem piece_subset_interior (h : HasStepChain S y n) (s : S.Step) (hs : s.x ∈ S.piece y) :
    S.piece y ⊆ (𝓡∂ 3).interior M := fun z hz => by
  rw [← ModelWithCorners.compl_boundary]
  intro hzb
  obtain ⟨P, hP, hc⟩ := h.exists_commutative ⟨z, hz, hzb⟩
  exact s.false_of_commutative hM hirr hbd h.pos_and_mem.1 ((S.piece_eq hs).symm ▸ hP) hc

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {κ : N → M}

omit [IsManifold (𝓡 3) ∞ N] in
include hM hirr hbd in
/-- **The stages of a chain.**  A chain with a further step gives nested stages that carry no
edge, the last one the piece of the further step. -/
theorem exists_stages (hκd : IsLocalDiffeomorph (𝓡 3) (𝓡∂ 3) ∞ κ) (hκo : IsOpenEmbedding κ)
    (hκr : range κ = (𝓡∂ 3).interior M) (hc : HasStepChain S y n) (s : S.Step)
    (hs : s.x ∈ S.piece y) :
    ∃ h : ℕ → N → ℝ, Canon.Chartwise.IsNestedStages univ h n ∧
      (∀ j < n, ¬ TorusFiniteness.EdgesCarried h j) ∧ {z | 0 ≤ h n z} = κ ⁻¹' S.piece y ∧
      {z | h n z = 0} = κ ⁻¹' (S.piece y ∩ S.ends) := by
  -- one stage
  have hone : ∀ {S : BandFamily M} {y : M} {n : ℕ}, HasStepChain S y n → ∀ (s : S.Step),
      s.x ∈ S.piece y → ∃ g : N → ℝ, Canon.Chartwise.IsNestedStages univ (fun _ => g) 0 ∧
        {z | 0 ≤ g z} = κ ⁻¹' S.piece y ∧ {z | g z = 0} = κ ⁻¹' (S.piece y ∩ S.ends) := by
    intro S y n hc s hs
    obtain ⟨hn, hy⟩ := hc.pos_and_mem
    have hint := hc.piece_subset_interior hM hirr hbd s hs
    obtain ⟨g, hg, hgP, hg0⟩ := S.exists_stageFunction hκd hκo hκr hy hint
    refine ⟨g, ⟨fun _ _ => hg, fun _ _ => hgP ▸ ⟨?_, ?_⟩, subset_univ _,
      fun j hj => absurd hj j.not_lt_zero, fun _ _ f hf _ hfs => ?_, fun _ _ z hz => ?_⟩, hgP, hg0⟩
    · obtain ⟨z, hz⟩ : y ∈ range κ := hκr ▸ hint (S.mem_piece hy)
      refine ⟨z, ?_⟩
      show κ z ∈ S.piece y
      rw [hz]
      exact S.mem_piece hy
    · rw [← hκo.isInducing.isPreconnected_image,
        image_preimage_eq_of_subset (hint.trans hκr.ge)]
      exact S.isPreconnected_piece _
    · rw [hg0] at hfs ⊢
      exact S.exists_disc_in_edge hirr hbd hn hκo hκr hint hf hfs
    · rw [hg0]
      exact S.not_sphere_edge hM hirr hbd hn hκo hκr hint hy (hg0.subset hz)
  induction hc with
  | start hn hy hc =>
    obtain ⟨g, hg, hgP, hg0⟩ := hone (.start hn hy hc) s hs
    exact ⟨fun _ => g, hg, fun j hj => absurd hj j.not_lt_zero, hgP, hg0⟩
  | @step S y n hc s₀ hs₀ y' hy' hyy' ih =>
    obtain ⟨h, hh, hnot, hP, hE⟩ := ih s₀ hs₀
    obtain ⟨g, hg, hgP, hg0⟩ := hone (hc.step s₀ hs₀ hy' hyy') s hs
    have hQ : s₀.next.piece y' ⊆ S.piece y := by
      rw [S.piece_eq hyy']
      exact s₀.piece_next_subset y'
    let h' : ℕ → N → ℝ := fun j => if j ≤ n then h j else g
    have hle : ∀ j ≤ n, h' j = h j := fun j hj => if_pos hj
    have hlast : h' (n + 1) = g := if_neg (Nat.not_succ_le_self n)
    have hnest : {z | 0 ≤ g z} ⊆ {z | 0 < h n z} := fun z hz => by
      have hz' : κ z ∈ s₀.next.piece y' := hgP.subset hz
      have h0 : 0 ≤ h n z := hP.superset (hQ hz')
      refine h0.lt_of_ne fun h1 => ?_
      exact (s₀.cut_next_subset (s₀.next.piece_subset _ hz')).2 (hE.subset h1.symm).2
    refine ⟨h', ?_, fun j hj => ?_, ?_, ?_⟩
    · refine Canon.Chartwise.IsNestedStages.of_single (fun j hj => ?_) fun j hj => ?_
      · rcases Nat.lt_or_ge n j with hjn | hjn
        · rw [show j = n + 1 by omega, hlast]
          exact ⟨_, hg.single (j := 0) le_rfl⟩
        · rw [hle j hjn]
          exact ⟨_, hh.single hjn⟩
      · rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hjn | rfl
        · rw [hle j hjn.le, hle (j + 1) hjn]
          exact hh.nested j hjn
        · rw [hle j le_rfl, hlast]
          exact hnest
    · rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hjn | rfl
      · unfold TorusFiniteness.EdgesCarried
        rw [hle j hjn.le, hle (j + 1) hjn]
        exact hnot j hjn
      · intro hcar
        unfold TorusFiniteness.EdgesCarried at hcar
        rw [hle j le_rfl, hlast] at hcar
        -- the side of the new band in the new piece
        have hT : s₀.x ∈ S.cut := s₀.mem_cut
        have hyT : y' ∈ (S.widen s₀.h).cut := (S.widen s₀.h).cut_snoc_subset hy'
        have heT : range s₀.e ⊆ (S.widen s₀.h).piece y' := by
          rw [S.piece_widen s₀.h hyT, ← S.piece_eq hyy', S.piece_eq hs₀]
          exact subset_inter s₀.range_subset_piece s₀.range_subset_cut
        obtain ⟨q, hq, hqy⟩ := (S.widen s₀.h).exists_end_mem_piece_snoc heT hy'
          ((S.widen s₀.h).mem_piece hyT)
        have hband : s₀.next.band (Fin.last _) = s₀.e := by simp [Step.next, snoc]
        have habs : |q.2| = 1 := by rcases hq with e | e <;> simp [e]
        have hsides : ∀ k, s₀.e (k, q.2) ∈ s₀.next.piece y' ∩ s₀.next.ends := fun k => by
          rw [← hband]
          refine ⟨(s₀.next.band_mem_piece_iff (i := Fin.last _) habs.ge habs.ge ?_).1
            (show s₀.next.band (Fin.last _) (q.1, q.2) ∈ s₀.next.piece y' by rw [hband]; exact hqy),
            mem_iUnion.2 ⟨Fin.last _, (k, q.2), hq, rfl⟩⟩
          rcases hq with e | e <;> simp [e]
        obtain ⟨x, hx⟩ : s₀.e (q.1, q.2) ∈ range κ :=
          hκr ▸ s₀.range_subset_interior (mem_range_self _)
        obtain ⟨w, hw, p, hp, hγ⟩ := hcar x (hg0.superset (by
          rw [mem_preimage, hx]
          exact hsides q.1))
        refine s₀.false_of_carried hM hirr hbd hc.pos_and_mem.1 hκo hκr s₀.isOpenEmbedding.continuous
          subset_rfl (fun _ => rfl) q.1 hx ((S.piece_eq hs₀) ▸ hE.subset hw) p
          (fun t => (S.piece_eq hs₀) ▸ hP.subset (hp t)) fun γ hγm => ?_
        obtain ⟨δ, hδ, hom⟩ := hγ γ fun t => hg0.superset <| by
          obtain ⟨k, hk⟩ := hγm t
          rw [mem_preimage, ← hk]
          exact hsides k
        exact ⟨δ, fun t => (S.piece_eq hs₀) ▸ hE.subset (hδ t), hom⟩
    · simp only [hlast]
      exact hgP
    · simp only [hlast]
      exact hg0

include hM hirr hbd in
/-- **Chains are short.**  In a manifold homeomorphic to a polyhedron of space of size `t` a chain
with a further step has fewer than `6 (384 t + 2) ^ 36` steps. -/
theorem lt_of_step (hc : HasStepChain S y n) (s : S.Step)
    (hs : s.x ∈ S.piece y) {t : ℕ} {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : LowDimensionalTopology.Tower.IsPolyhedronWith t P) (hPm : TopManifold.IsTopologicalManifold 3 P)
    (e : M ≃ₜ P) : n < 6 * (384 * t + 2) ^ 36 := by
  by_contra hge
  have hMt : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  have hirr' : Canon.IsIrreducible M := hirr.toOther (.ofOther hMt)
  obtain ⟨o⟩ := hM
  obtain ⟨N, _, _, _, _, _, o₀, κ, hκd, hκo, hκr, -⟩ := Canon.exists_interiorModel o.toOther
  have hr' : range κ = Canon.manifoldInterior 3 M :=
    hκr.trans TopManifold.other_manifoldInterior_eq_modelInterior.symm
  let eN : N ≃ₜ Canon.manifoldInterior 3 M :=
    hκo.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr')
  have hB := Canon.Chartwise.spheresBoundBalls_univ_of_isIrreducible o₀
    (hirr'.isIrreducible_manifoldInterior.of_homeomorph eN.symm)
  -- the interior of the polyhedron
  have hint : e '' Canon.manifoldInterior 3 M = Subtype.val ⁻¹' interior P := by
    rw [Canon.image_manifoldInterior e]
    have hb := LowDimensionalTopology.Tower.boundary_eq_preimage_frontier hPm
    rw [TopManifold.boundary_eq_other_of_other (hMt.of_homeomorph e)] at hb
    rw [← compl_compl (Canon.manifoldInterior 3 P)]
    rw [show (Canon.manifoldInterior 3 P)ᶜ = Canon.manifoldBoundary 3 P from rfl, hb]
    ext z
    simp [hP.isClosed.frontier_eq]
  let eP : ↥(Subtype.val ⁻¹' interior P : Set P) ≃ₜ interior P :=
    { toFun := fun z => ⟨z.1, z.2⟩
      invFun := fun z => ⟨⟨z, interior_subset z.2⟩, z.2⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let eI : N ≃ₜ interior P :=
    eN.trans ((e.image _).trans ((Homeomorph.setCongr hint).trans eP))
  obtain ⟨h, hh, hnot, -, -⟩ := hc.exists_stages ⟨o⟩ hirr hbd hκd hκo hκr s hs
  obtain ⟨j, hj, hcar⟩ :=
    LowDimensionalTopology.Tower.exists_lt_edgesCarried hP eI hB (not_lt.1 hge) hh
  exact hnot j hj hcar

end HasStepChain

end NormalSurfaces.TorusUniqueness.BandFamily

end
