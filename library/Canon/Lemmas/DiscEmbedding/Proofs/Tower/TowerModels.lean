/-
Tower models on first stages with simply connected complement.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PairedPlanar
import Canon.Lemmas.DiscEmbedding.HandleModel.StageEmbedding.PairedStages
import Canon.Lemmas.DiscEmbedding.Proofs.Grope.PairTube.SocketSign
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.RootStoreys
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.RootWitness
import Canon.Lemmas.DiscEmbedding.Proofs.Tower.RoundExists
import Canon.Lemmas.DiscEmbedding.Tower.RootTowers
import Canon.Lemmas.Topology.TwoPointFibres

/-!
# Tower models on first stages

Where the complement of the first stages is simply connected, two negligible families of storeys
on their sockets, the second off the first, have caps whose double point loops die off both
bodies.  Two rounds make witnesses for them, so given a node step, rounds on positive circles
and frames of the stages, each disc gets a tower model over its first stage.

## Main results

* `DiscEmbedding.PairedDiscs.exists_towerModels_of_negligible`: the models.
* `DiscEmbedding.PairedDiscs.exists_towerModels`: the same from thickened dual spheres, for thin
  first stages.
-/

open Set Metric Function Module Topology
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

open StageEmbedding StageHandle

attribute [local instance] ChartedPattern.finite BingWhitehead.Tower.finite

section Negligible

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [T2Space M] [IsManifold J ∞ M]
  [LocallyPathConnectedSpace M]

/-- **Two negligible storeys in a simply connected complement** are negligible together, leave a
path connected complement and have caps whose double point loops die off both bodies. -/
theorem exists_negligible_pair (hdim : 3 < finrank ℝ EM) {X : Set M} (hX : IsClosed X)
    (hs : IsSimplyConnected (J.interior M \ X)) {κ : Type} [Finite κ]
    {C : Bool → κ → ℂ × ℂ → M} (hC : ∀ s k, IsTube J circlePeriods (C s k))
    (hcore : ∀ s k (t : ℝ), C s k ((t : ℂ), 0) ∈ X) {n : ℕ}
    {PA PB : Set (Σ ι : Type, PlumbedDiscs J M ι)} {A B : Set M}
    (hA : IsStorey J X (C true) n PA A) (hB : IsStorey J (X ∪ A) (C false) n PB B)
    (hnA : IsNegligible (J.interior M \ X) A) (hnB : IsNegligible (J.interior M \ (X ∪ A)) B) :
    IsNegligible (J.interior M \ X) (A ∪ B) ∧ IsPathConnected (J.interior M \ (X ∪ A ∪ B)) ∧
      ∀ d ∈ PA ∪ PB, d.2.HasNullDoubleLoops
        ((J.interior M \ X) \ (storeyBody PA A ∪ storeyBody PB B)) := by
  set W := J.interior M \ X with hW
  have hWo : IsOpen W := (J.isOpen_interior (n := ∞) (by simp)).sdiff hX
  have hdiff : ∀ S : Set M, J.interior M \ (X ∪ S) = W \ S := fun S => sdiff_sdiff.symm
  have hid : IsCoveringMap (id : M → M) := isCoveringMap_id
  rw [hdiff] at hnB
  have hall : IsNegligible W (A ∪ B) := hnA.union hnB
  refine ⟨hall, ?_, fun d _ => ?_⟩
  · rw [union_assoc, hdiff]
    exact (isSimplyConnected_preimage_diff_of_isSurfaceCovered hid hdim hWo sdiff_subset hs
      (hA.isCompact.union hB.isCompact).isClosed (hA.isSurfaceCovered.union hB.isSurfaceCovered)
      hall).isPathConnected
  · obtain ⟨hbA, -⟩ := hA.storeyBody_spec (hC true)
    have h1 : IsNegligible W (storeyBody PA A) := hA.isNegligible_storeyBody (hC true) hX hnA
    have h2 : IsNegligible (J.interior M \ (X ∪ A)) (storeyBody PB B) :=
      hB.isNegligible_storeyBody (hC false) (hX.union hA.isCompact.isClosed)
        (by rwa [hdiff])
    have h3 := hB.isNegligible_storeyBody_of_base (hC false) (hX.union hA.isCompact.isClosed)
      (hX.union hbA) (union_subset_union_right X sdiff_subset)
      (fun k t => Or.inl (hcore false k t)) h2
    rw [hdiff] at h3
    intro pq _ _ x γ _
    have := hs.simplyConnectedSpace
    exact homotopic_refl_diff_of_preimage (p := id) hid surjective_id hs (h1.union h3)
      γ ((SimplyConnectedSpace.paths_homotopic
        (γ.map (ContinuousMap.inclusion (sdiff_subset :
          W \ (storeyBody PA A ∪ storeyBody PB B) ⊆ W)).continuous) (Path.refl _)).map
        ⟨Subtype.val, continuous_subtype_val⟩)

end Negligible

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M] [T2Space M]
  [IsManifold (𝓡∂ 4) ∞ M]

/-- **Tower models from negligible storeys on the sockets.** -/
theorem PairedDiscs.exists_towerModels_of_negligible (hN : IsNodeStep M) {ι : Type} [Finite ι]
    (P : PairedDiscs (𝓡∂ 4) M ι) {ε δ : ℝ} (hε : 0 < ε) (hεr : 32 * ε ≤ P.radius) (hδ : 0 < δ)
    (hδr : δ ≤ P.radius)
    (hsock : ∀ k s, IsTube (𝓡∂ 4) circlePeriods (P.socket ε δ s k) ∧
      ∀ p, P.socket ε δ s k p ∈ ⋃ j, P.stage ε j ↔ p.2 = 0)
    {X : Set M} (hXc : IsClosed X) (hX : P.AttachedTo X)
    (htube : ∀ k ∈ P.couples, Disjoint (P.tubeCore ε k) X)
    (hXrim : ∃ a > (0 : ℝ), ∀ i x v, P.toFun i (x, v) ∈ X → 1 - a ≤ ‖x‖ → ‖x‖ ≤ 1 → ‖v‖ ≤ a →
      ‖x‖ = 1)
    (hs : IsSimplyConnected ((𝓡∂ 4).interior M \ (X ∪ ⋃ i, P.stage ε i)))
    (j : Bool → {k // k ∈ P.couples} → ℤ)
    {m : ℕ} (hm : 6 ≤ m) {PA PB : Set (Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι)} {A B : Set M}
    (hA : IsStorey (𝓡∂ 4) (X ∪ ⋃ i, P.stage ε i)
      (fun k => P.turnedSocket ε δ (j true k) true k) m PA A)
    (hB : IsStorey (𝓡∂ 4) ((X ∪ ⋃ i, P.stage ε i) ∪ A)
      (fun k => P.turnedSocket ε δ (j false k) false k) m PB B)
    (hnA : IsNegligible ((𝓡∂ 4).interior M \ (X ∪ ⋃ i, P.stage ε i)) A)
    (hnB : IsNegligible ((𝓡∂ 4).interior M \ ((X ∪ ⋃ i, P.stage ε i) ∪ A)) B)
    {m' : ℕ}
    (round : ∀ {X' : Set M} {κ : Type} [Finite κ] {C : κ → ℂ × ℂ → M}
      {Q : Set (Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι)} {S : Set M},
      range C ⊆ range (fun k => P.turnedSocket ε δ (j true k) true k) ∪
        range (fun k => P.turnedSocket ε δ (j false k) false k) → IsClosed X' →
      IsPathConnected ((𝓡∂ 4).interior M \ X') → (∀ k, IsTube (𝓡∂ 4) circlePeriods (C k)) →
      IsStorey (𝓡∂ 4) X' C m Q S →
      (∀ d ∈ Q, d.2.HasNullDoubleLoops (((𝓡∂ 4).interior M \ X') \ storeyBody Q S)) →
      ∃ R : Round (𝓡∂ 4) X' C m m', storeyBody R.caps R.body = storeyBody Q S ∧
        IsNegligible (((𝓡∂ 4).interior M \ X') \ storeyBody Q S)
          (R.body ∪ (⋃ d, (R.plan d).fins) ∪ R.upperBody))
    {n : ι → ℕ} {f : (Σ i, Fin (n i) × Bool) → {k // k ∈ P.couples} × Bool} (hf : Injective f)
    {e : ι → ℝ} {c : ι → Bool → ℝ} {φ : ι → Bool → ℝ → ℝ} {N : ι → M × ℂ → M} {κ : ι → ℝ}
    (hF : ∀ i, IsStageFrame (𝓡∂ 4) (P.toFun i) (e i)
      (fun l s => P.turnedSocket ε δ (j (f ⟨i, (l, s)⟩).2 (f ⟨i, (l, s)⟩).1) (f ⟨i, (l, s)⟩).2
        (f ⟨i, (l, s)⟩).1)
      (c i) (φ i) (P.stage ε i) (N i) (κ i))
    (hplanar : ∀ i, ∀ᶠ η in 𝓝[>] (0 : ℝ),
      ∃ (L : Bool → ℝ → ℝ) (β : Fin (n i) → ℝ × ℝ × ℝ → M) (θ : ℂ → M),
        (∀ s, IsTurn (c i s) (φ i s) η (L s)) ∧
        (∀ l, ContinuousOn (β l) SaddleBlock.surface ∧ InjOn (β l) SaddleBlock.surface ∧
          ∀ s t y, |y| ≤ 1 → β l (bandPoint L s t y) =
            P.turnedSocket ε δ (j (f ⟨i, (l, s)⟩).2 (f ⟨i, (l, s)⟩).1) (f ⟨i, (l, s)⟩).2
              (f ⟨i, (l, s)⟩).1 (⟨t, holeLevel s * (η * y)⟩, 0)) ∧
        IsPlanarMap (P.toFun i) (P.stage ε i) (κ i) η β θ)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (η : ℝ) (G : ι → List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop)
      (R : ι → ∀ k, RootPiece k) (μ : ι → ℂ × ℂ → M),
      (0 < η ∧ η ≤ δ₀) ∧ (∀ i, IsExtensionStep (G i)) ∧ (∀ i k, (R i k).IsGood (G i)) ∧
      (∀ i, ContinuousOn (μ i) (R i rootChambers).model) ∧
      (∀ i, InjOn (μ i) (R i rootChambers).model) ∧
      (∀ i, MapsTo (μ i) (R i rootChambers).model ((𝓡∂ 4).interior M)) ∧
      (Pairwise fun i j =>
        Disjoint (μ i '' (R i rootChambers).model) (μ j '' (R j rootChambers).model)) ∧
      (∀ i, ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ 5 / 12 → μ i (z, w) = P.toFun i (z, η • w)) ∧
      ∀ i, ∀ y ∈ (R i rootChambers).model, μ i y ∈ X → ‖y.1‖ = 1 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) M
  have hdim : 3 < finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by simp
  have hX₀ : IsClosed (X ∪ ⋃ i, P.stage ε i) := hXc.union (isClosed_iUnion_of_finite fun i =>
    (P.isCompact_stage hε (by linarith) i).isClosed)
  have hC := fun s k => P.turnedSocket_spec (hsock k s) (j s k)
  have hcore : ∀ s k (t : ℝ), P.turnedSocket ε δ (j s k) s k ((t : ℂ), 0) ∈
      X ∪ ⋃ i, P.stage ε i := fun s k t => Or.inr (((hC s k).2.2 _).2 rfl)
  obtain ⟨hneg, hc, hnull⟩ := exists_negligible_pair hdim hX₀ hs
    (C := fun s k => P.turnedSocket ε δ (j s k) s k) (fun s k => (hC s k).1) hcore hA hB hnA hnB
  obtain ⟨S, E, Q, hS, hSX, hE, hloop, hsep, -⟩ := exists_witnessedStoreys hdim hX₀
    (fun k => (hC true k).1) (fun k => (hC false k).1) (hcore false) hA hB hneg hc hnull
    round
  exact P.exists_towerModels_of_storeys hN hε hεr hδ hδr hsock hXc hX htube hXrim j hf hF hplanar
    hm ⟨hS, hSX, hE, hloop, hsep⟩ hδ₀

/-- **Tower models from thickened dual spheres.** The first stages are thin enough, their
sockets carry negligible storeys with rounds, and frames come with planar maps. -/
theorem PairedDiscs.exists_towerModels [SecondCountableTopology M]
    (hN : IsNodeStep M) {ι : Type} [Finite ι] (P : PairedDiscs (𝓡∂ 4) M ι)
    {ν : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))}
    {o : Manifold.Orientation (𝓡∂ 4) M} (hP : P.PreservesOrientation ν o)
    {X : Set M} (hXc : IsClosed X) (hX : P.AttachedTo X)
    (hXrim : ∃ a > (0 : ℝ), ∀ i x v, P.toFun i (x, v) ∈ X → 1 - a ≤ ‖x‖ → ‖x‖ ≤ 1 → ‖v‖ ≤ a →
      ‖x‖ = 1)
    (hs : IsSimplyConnected ((𝓡∂ 4).interior M \ X))
    {g : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → M}
    {p : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {x : ι → ℂ}
    (hg : ∀ i, P.IsDualSphere X i (g i) (p i) (x i))
    {T : ι → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → M}
    (hT : ∀ i, ContMDiff ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ (T i))
    (hTb : ∀ i a, Bijective (mfderiv ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) (T i) (a, 0)))
    (hTg : ∀ i a, T i (a, 0) = g i a)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) :
    ∃ (η : ℝ) (G : ι → List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop)
      (R : ι → ∀ k, RootPiece k) (μ : ι → ℂ × ℂ → M),
      (0 < η ∧ η ≤ δ₀) ∧ (∀ i, IsExtensionStep (G i)) ∧ (∀ i k, (R i k).IsGood (G i)) ∧
      (∀ i, ContinuousOn (μ i) (R i rootChambers).model) ∧
      (∀ i, InjOn (μ i) (R i rootChambers).model) ∧
      (∀ i, MapsTo (μ i) (R i rootChambers).model ((𝓡∂ 4).interior M)) ∧
      (Pairwise fun i j =>
        Disjoint (μ i '' (R i rootChambers).model) (μ j '' (R j rootChambers).model)) ∧
      (∀ i, ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ 5 / 12 → μ i (z, w) = P.toFun i (z, η • w)) ∧
      ∀ i, ∀ y ∈ (R i rootChambers).model, μ i y ∈ X → ‖y.1‖ = 1 := by
  classical
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 4) M
  have := IsManifold.of_le (I := 𝓡∂ 4) (M := M) (n := ∞) (m := 1) (by simp)
  -- thin first stages with dual discs and a simply connected complement
  obtain ⟨ε, ⟨hε, -, hd⟩, ⟨-, -, -, -, hsε⟩, htube, hεr⟩ :=
    ((P.eventually_hasDualDiscs hXc hX hg hT hTb hTg).and
      ((P.eventually_isNegligible_stages hXc hX hg).and
        ((P.eventually_disjoint_tubeCores hXc hX).and (eventually_nhdsWithin_of_eventually_nhds
          (eventually_le_nhds (show (0 : ℝ) < P.radius / 32 by linarith [P.radius_pos])))))).exists
  replace hεr : 32 * ε ≤ P.radius := by linarith
  have hsε' := hsε hs
  rw [sdiff_sdiff] at hsε'
  obtain ⟨δ, hδ, hδr, hsock⟩ := P.exists_sockets hε hεr
  -- storeys on the sockets
  obtain ⟨j, PA, A, PB, B, hA, hB, hnA, hnB, -⟩ := exists_rootStoreys (n := 5) (p := id)
    (by simp) hP hXc hX hε hεr hδ hδr htube hsock isCoveringMap_id surjective_id hsε'
    (fun k s => ⟨P.socket ε δ s k, (hsock k s).1.contMDiff.continuous,
      fun z w => (hsock k s).1.apply_add (mem_circlePeriods.2 ⟨1, by simp⟩) z w, fun _ => rfl⟩)
    (fun k s => P.hasDualDiscs_socket hε hεr hXc hX htube hδ hδr hsock
      (hg k.1.1.1).norm_lt (hd k.1.1.1).1 (hd k.1.1.1).2 s)
  -- the sockets numbered disc by disc
  obtain ⟨n, q, hq, hqi, hall, hbij⟩ := P.exists_pairedNumbering
  choose N κ hF using fun i => P.exists_pairedFrame (i := i) (q := q i) hε hεr hδ hδr hsock
    (hq i) (hqi i) (hall i) fun a s => j (!s) (q i a)
  refine P.exists_towerModels_of_negligible hN hε hεr hδ hδr hsock hXc hX htube hXrim hsε' j
    le_rfl hA hB hnA hnB (m' := 6) (fun hC hX' hc' hC' hS hnull => ?_)
    (f := fun a => (q a.1 a.2.1, !a.2.2)) hbij.injective (e := fun _ => -1)
    (c := fun _ => pairedCentre) (φ := fun _ => pairedLine δ) hF (fun i => ?_) hδ₀
  · obtain ⟨R, hb, -, hneg⟩ := exists_round (ν := ν) (o := o) hX' hc' hC' (fun k => by
      obtain ⟨i, hi⟩ | ⟨i, hi⟩ := hC ⟨k, rfl⟩
      all_goals
        rw [← hi]
        exact preservesAt_turnedSocket hP hε (by linarith) hδ hδr _ _ _) le_rfl hS hnull le_rfl
    exact ⟨R, hb, hneg⟩
  · exact eventually_exists_pairedPlanar hε hεr hδ hδr (hq i) (hqi i) (hall i) _ (hF i)

end DiscEmbedding
