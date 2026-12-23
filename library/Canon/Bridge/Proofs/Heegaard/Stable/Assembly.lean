/-
Stabilisation chains from chains of bends.
-/
import Canon.Bridge.Proofs.Heegaard.NodeHandlebodies
import Canon.Bridge.Proofs.Heegaard.SmoothSides
import Canon.Bridge.Proofs.Heegaard.Stable.BendNode
import Canon.Bridge.Proofs.Heegaard.Stable.BendStabilisation
import Canon.Lemmas.Manifold3.StabilisationImage

/-!
# Stabilisation chains

A chain of bends from the low side of a node gives a chain of stabilisations of every surface
ambient isotopic to the middle surface, each a Heegaard surface of the genus one more than that
before, ending in a surface ambient isotopic to the frontier of the last set. With the confluence
of bends this gives common stabilisations, up to ambient isotopy, of any two middle surfaces.

## Main results

* `Bridge.Stable.exists_stabilisations_of_nodes`.
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Bridge.Stable

open Canon Manifold3

/-- A chain of stabilisations from `S` to `T` through Heegaard surfaces of genus counting up from
`g`. -/
def IsStabilisationChain {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] (g : ℕ) (S : Set M) (n : ℕ) (T : Set M) : Prop :=
  ∃ a : Fin (n + 1) → Set M, a 0 = S ∧ a (Fin.last n) = T ∧
    (∀ i : Fin n, IsSurfaceStabilisation (a i.castSucc) (a i.succ)) ∧
    ∀ i : Fin (n + 1), IsHeegaardSurface (g + (i : ℕ)) (a i)

variable {M : ClosedOrientedManifold 3}

/-- A set moved to the low side of a node has a frontier which is a Heegaard surface of the
genus of the node, and its closure and complement are such a splitting. -/
theorem isSmoothHeegaardSplitting_of_isFlowMovable {N : SplittingNode M} {U : Set M.carrier}
    (hU : IsFlowMovable 3 N.middle.lowSide U) :
    IsSmoothHeegaardSplitting N.genus (closure U) Uᶜ ∧ closure U ∩ Uᶜ = frontier U := by
  obtain ⟨e, -, he, hec, hef⟩ := exists_isIsotopyEnd_of_isFlowMovable hU
  have h := (isSmoothHeegaardSplitting_node N).image e
  have hcompl : e '' N.middle.lowSideᶜ = Uᶜ :=
    (e.toHomeomorph.image_compl _).trans (congrArg compl he)
  rw [hec, hcompl] at h
  refine ⟨h, ?_⟩
  rw [← hec, ← hcompl, ← hef, ← image_inter (f := ⇑e) e.injective,
    closure_lowSide_inter_compl]

/-- The frontier of a set moved to the low side of a node is a Heegaard surface of its genus. -/
theorem isHeegaardSurface_frontier {N : SplittingNode M} {U : Set M.carrier}
    (hU : IsFlowMovable 3 N.middle.lowSide U) : IsHeegaardSurface N.genus (frontier U) :=
  let h := isSmoothHeegaardSplitting_of_isFlowMovable hU
  ⟨_, _, h.1, h.2⟩

/-- A bend of a set moved from the low side of a node stabilises its frontier, up to ambient
isotopy. -/
theorem exists_isSurfaceStabilisation_of_isBend {N : SplittingNode M} {U V : Set M.carrier}
    (hU : IsFlowMovable 3 N.middle.lowSide U) (hb : IsBend U V) :
    ∃ T, IsSurfaceStabilisation (frontier U) T ∧
      Skein.AmbientIsotopic (𝓡 3) (frontier V) T := by
  obtain ⟨hs, hmid⟩ := isSmoothHeegaardSplitting_of_isFlowMovable hU
  obtain ⟨h, K₁, K₂, hh, hK, -, -, hV⟩ :=
    exists_isStabilisation_of_isBend ((isFlatSide_lowSide N).of_isFlowMovable hU) hb
  exact ⟨K₁ ∩ K₂, ⟨_, _, _, K₁, K₂, hs, hmid, hK, rfl⟩, hV ▸ hh _⟩

/-- A chain of bends from the low side of a node gives a chain of stabilisations of any surface
ambient isotopic to the middle surface. -/
theorem exists_isStabilisationChain [ConnectedSpace M.carrier] {N : SplittingNode M}
    {W S : Set M.carrier} (hW : Relation.ReflTransGen IsBend N.middle.lowSide W)
    (hS : Skein.AmbientIsotopic (𝓡 3) (frontier N.middle.lowSide) S) :
    ∃ n T, IsStabilisationChain N.genus S n T ∧ Skein.AmbientIsotopic (𝓡 3) (frontier W) T ∧
      ∃ N' : SplittingNode M, N'.genus = N.genus + n ∧
        IsFlowMovable 3 N'.middle.lowSide W := by
  induction hW with
  | refl =>
    refine ⟨0, S, ⟨fun _ => S, rfl, rfl, Fin.elim0, fun i => ?_⟩, hS, N, rfl, .refl⟩
    rw [show (i : ℕ) = 0 by omega, add_zero]
    exact (isHeegaardSurface_frontier .refl).of_ambientIsotopic hS
  | @tail U V _ hb ih =>
    obtain ⟨n, T, ⟨a, ha0, haT, hstep, hgen⟩, hT, N', hN', hU⟩ := ih
    obtain ⟨T₁, hT₁, hV⟩ := exists_isSurfaceStabilisation_of_isBend hU hb
    obtain ⟨T', hT', hTT⟩ := hT₁.exists_of_ambientIsotopic hT
    obtain ⟨N'', hN'', hVN⟩ := hb.exists_node hU
    have hsurf : IsHeegaardSurface (N.genus + (n + 1)) T' := by
      rw [← add_assoc, ← hN', ← hN'']
      exact (isHeegaardSurface_frontier hVN.symm).of_ambientIsotopic (hV.trans hTT)
    refine ⟨n + 1, T', ⟨Fin.snoc a T', ?_, Fin.snoc_last _ _, fun i => ?_, fun i => ?_⟩,
      hV.trans hTT, N'', by omega, hVN.symm⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc, ha0]
    · induction i using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc, haT]
        exact hT'
      | cast j =>
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hstep j
    · induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact hsurf
      | cast j =>
        rw [Fin.snoc_castSucc]
        exact hgen j

/-- Any two middle surfaces have stabilisations which are ambient isotopic. -/
theorem exists_stabilisations_of_nodes [ConnectedSpace M.carrier] (N N' : SplittingNode M)
    {S T : Set M.carrier}
    (hS : Skein.AmbientIsotopic (𝓡 3) (frontier N.middle.lowSide) S)
    (hT : Skein.AmbientIsotopic (𝓡 3) (frontier N'.middle.lowSide) T) :
    ∃ m n S' T', IsStabilisationChain N.genus S m S' ∧ IsStabilisationChain N'.genus T n T' ∧
      Skein.AmbientIsotopic (𝓡 3) S' T' := by
  obtain ⟨W, W', hW, hW', hWW⟩ := exists_bends_isFlowMovable N N'
  obtain ⟨m, S', hm, hS', -⟩ := exists_isStabilisationChain hW hS
  obtain ⟨n, T', hn, hT', -⟩ := exists_isStabilisationChain hW' hT
  exact ⟨m, n, S', T', hm, hn,
    (hS'.symm.trans (ambientIsotopic_of_isFlowMovable hWW).2.2).trans hT'⟩

/-- A diffeomorphism carries a chain of stabilisations to one. -/
theorem IsStabilisationChain.image {P Q : Type*} [TopologicalSpace P] [T2Space P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] [TopologicalSpace Q]
    [T2Space Q] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Q] [IsManifold (𝓡 3) ∞ Q] {g n : ℕ} {S T : Set P}
    (h : IsStabilisationChain g S n T) (e : P ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q) :
    IsStabilisationChain g (e '' S) n (e '' T) := by
  obtain ⟨a, rfl, rfl, hstep, hgen⟩ := h
  exact ⟨fun i => e '' a i, rfl, rfl, fun i => (hstep i).image e, fun i => (hgen i).image e⟩

end Bridge.Stable

end
