/-
Root storeys with null caps on the turned sockets of thin first stages over a covering.
-/
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.PairTube.SocketSign
import Canon.Lemmas.DiscEmbedding.Proofs.Main.SheetStoreys
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.RootStoreys
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.SheetCaps

/-!
# Storeys with null caps on the sockets of thin first stages

Let paired discs attached to a closed set `X` have thickened dual spheres and couples on one sheet
of a covering by a commutative group with simply connected total space, over which the interior
less `X` has simply connected preimage. Then thin first stages carry on their turned sockets two
families of storeys of any height from three on, the second off the first, negligible together,
whose caps have double point loops dying off both bodies.

## Main results

* `DiscEmbedding.PairedDiscs.eventually_exists_sheetStoreys`: the storeys.
-/

open Set Metric Function Filter Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

namespace PairedDiscs

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]
  [IsManifold J 1 M] [SecondCountableTopology M] [LocallyPathConnectedSpace M]
  {G : Type*} [CommGroup G] {E : Type*} [TopologicalSpace E] [ChartedSpace HM E]
  [IsManifold J ∞ E] [T2Space E] [LocallyPathConnectedSpace E] [SimplyConnectedSpace E]
  [MulAction G E] {p : E → M}
  {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {o : Manifold.Orientation J M}
  {ι : Type} [Finite ι] (P : PairedDiscs J M ι) {L : ι → ℂ × ℂ → E}

/-- **Storeys with null caps on thin first stages over a covering.** -/
theorem eventually_exists_sheetStoreys (hp : IsQuotientCoveringMap p G)
    (hloc : IsLocalDiffeomorph J J ∞ p) (hdim : finrank ℝ EM = 4)
    (hP : P.PreservesOrientation ν o) {X : Set M} (hXc : IsClosed X) (hX : P.AttachedTo X)
    {g : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    {c : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {x : ι → ℂ}
    (hg : ∀ i, P.IsDualSphere X i (g i) (c i) (x i))
    {T : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → M}
    (hT : ∀ i, ContMDiff ((𝓡 2).prod (𝓡 2)) J ∞ (T i))
    (hTb : ∀ i a, Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) J (T i) (a, 0)))
    (hTg : ∀ i a, T i (a, 0) = g i a)
    (hs : IsSimplyConnected (p ⁻¹' (J.interior M \ X)))
    (hL : ∀ i, ContinuousOn (L i) (ball 0 2 ×ˢ ball 0 P.radius))
    (hLp : ∀ i, ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) P.radius, p (L i q) = P.toFun i q)
    (hsheet : ∀ k ∈ P.couples, ∃ a : G, ∀ b, L k.1.1 (k.1.2 + endShift P.halfLength b, 0) =
      a • L k.2.1 (k.2.2 + endShift P.halfLength b, 0))
    (m : ℕ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 32 * ε ≤ P.radius ∧
      (∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X) ∧
      IsSimplyConnected (p ⁻¹' (J.interior M \ (X ∪ ⋃ i, P.stage ε i))) ∧
      ∃ δ, 0 < δ ∧ δ ≤ P.radius ∧
        (∀ k s, IsTube J circlePeriods (P.socket ε δ s k) ∧
          ∀ q, P.socket ε δ s k q ∈ ⋃ i, P.stage ε i ↔ q.2 = 0) ∧
        ∃ (j : Bool → {k // k ∈ P.couples} → ℤ) (PA : Set (Σ ι : Type, PlumbedDiscs J M ι))
          (A : Set M) (PB : Set (Σ ι : Type, PlumbedDiscs J M ι)) (B : Set M),
          IsStorey J (X ∪ ⋃ i, P.stage ε i) (fun k => P.turnedSocket ε δ (j true k) true k) (m + 3)
            PA A ∧
          IsStorey J (X ∪ (⋃ i, P.stage ε i) ∪ A)
            (fun k => P.turnedSocket ε δ (j false k) false k) (m + 3) PB B ∧
          IsNegligible (J.interior M \ (X ∪ ⋃ i, P.stage ε i)) (A ∪ B) ∧
          IsSimplyConnected (p ⁻¹' (J.interior M \ (X ∪ (⋃ i, P.stage ε i) ∪ A ∪ B))) ∧
          IsPathConnected (J.interior M \ (X ∪ (⋃ i, P.stage ε i) ∪ A ∪ B)) ∧
          ∀ d ∈ PA ∪ PB, d.2.HasNullDoubleLoops
            ((J.interior M \ (X ∪ ⋃ i, P.stage ε i)) \ (storeyBody PA A ∪ storeyBody PB B)) := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_exists_rootStoreys (P := P) hdim hP hp hXc hX hg hT hTb hTg hs hL hLp hsheet]
    with ε (hε : 0 < ε) ⟨hεr, htube, hsc, δ, hδ, hδr, hsk, hroot⟩
  have h16 : 16 * ε ≤ P.radius := by linarith
  refine ⟨hεr, htube, hsc, δ, hδ, hδr, hsk, ?_⟩
  obtain ⟨j, PA, A, PB, B, hA, hB, hnA, hnB, -⟩ := hroot 3
  refine ⟨j, exists_sheetStoreys hp.isCoveringMap hp.surjective (by omega)
    (hXc.union (isClosed_iUnion_of_finite fun i => (P.isCompact_stage hε h16 i).isClosed)) hsc
    (C := fun s k => P.turnedSocket ε δ (j s k) s k)
    (fun s k => (P.turnedSocket_spec (hsk k s) (j s k)).1)
    (fun s k t => Or.inr (((P.turnedSocket_spec (hsk k s) (j s k)).2.2 _).2 rfl))
    hA hB hnA hnB fun s {Z} {Q} {S} hZ hZs hS hSn => hS.exists_nullCaps_of_quotientCovering hp
      hloc hdim hZ ?_ (fun k => (P.turnedSocket_spec (hsk k s) (j s k)).1)
      (fun k => preservesAt_turnedSocket hP hε h16 hδ hδr (j s k) s k) hSn m⟩
  have h := hZs.isPathConnected.image hp.continuous
  rwa [image_preimage_eq _ hp.surjective] at h

end PairedDiscs

end DiscEmbedding
