/-
Regular paths that are the complex structure at given times.
-/
import Canon.Lemmas.FloerAnalysis.TR.Proofs.GenericRegularity

/-!
# Regular paths that are the complex structure near the ends of the interval

For a closed set `S` of times without `1 / 2`, the paths of the data that are the complex structure
at the times in `S` form a non-empty Baire space.  At every disc finitely many directions that
vanish at those times make the singular parameters null, and the families in such directions stay
in this space, so some path of this space has all its non-constant discs regular.

## Main definitions and results

* `FloerAnalysis.NearlySymmetricData.PathsEqIOn A S`: the space of paths.
* `FloerAnalysis.NearlySymmetricData.baireSpace_pathsEqIOn`: it is a Baire space.
* `FloerAnalysis.TR.exists_regular_path_eq_I_on`: some path in it has regular discs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer

noncomputable section

namespace FloerAnalysis.NearlySymmetricData

variable {D : PointedDiagram} (A : NearlySymmetricData D) (S : Set ℝ)

/-- The paths of the data that are the complex structure at the times in `S`. -/
abbrev PathsEqIOn : Type :=
  {J : A.PathsOf // ∀ s ∈ Icc (0 : ℝ) 1, s ∈ S →
    ∀ (x : SymmetricProductSpace D.Surface D.d) (v : Fin D.d → ℂ), J.1 s x v = Complex.I • v}

/-- The paths that are the complex structure at given times form a Baire space. -/
theorem baireSpace_pathsEqIOn : BaireSpace (A.PathsEqIOn S) := by
  classical
  have := compactSpace_symmetricProduct D
  set V : ℝ → SymmetricProductSpace D.Surface D.d →
      Set ((Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) :=
    fun s x => structureValues A.nearDiagonal s x ∩ {L | s ∈ S → ∀ v, L v = Complex.I • v}
  have hclosed : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, IsClosed (V s x) := fun s _ x => by
    refine (isClosed_structureValues s x).inter ?_
    by_cases hs : s ∈ S
    · simp only [hs, true_implies, ofPred_forall]
      exact isClosed_iInter fun v => isClosed_eq
        ((ContinuousLinearMap.apply ℝ (Fin D.d → ℂ) v).continuous) continuous_const
    · simp [hs]
  set Q := PathSpace.smoothPaths (Fin D.d → ℂ) V
  have := PathSpace.baireSpace_smoothPaths hclosed
  have hsub : Q ⊆ PathSpace.smoothPaths (Fin D.d → ℂ) (structureValues A.nearDiagonal) :=
    fun J hJ => ⟨hJ.1, fun s hs x => (hJ.2 s hs x).1⟩
  have ho : IsOpen {J : Q | A.IsPath J.1} := isOpen_iff_mem_nhds.2 fun J hJ => by
    have h := (eventually_isNearlySymmetricPathFor A.isOpen_nearDiagonal A.diagonal_subset
      hJ).filter_mono (nhdsWithin_mono _ hsub)
    rw [nhdsWithin_eq_map_subtype_coe J.2] at h
    exact h
  have : BaireSpace {J : Q | A.IsPath J.1} := ho.baireSpace
  have hmem : ∀ J : A.PathsEqIOn S, J.1.1 ∈ Q := fun J => by
    obtain ⟨h1, h2⟩ := mem_smoothPaths_iff.2 ⟨J.1.2.1, J.1.2.2.1⟩
    exact ⟨h1, fun s hs x => ⟨h2 s hs x, fun hsS v => J.2 s hs hsS x v⟩⟩
  let e : {J : Q | A.IsPath J.1} ≃ₜ A.PathsEqIOn S :=
    { toFun := fun J => ⟨⟨J.1.1, J.2⟩, fun s hs hsS x v => (J.1.2.2 s hs x).2 hsS v⟩
      invFun := fun J => ⟨⟨J.1.1, hmem J⟩, J.1.2⟩
      continuous_toFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun :=
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  exact e.baireSpace

/-- The complex structure is such a path. -/
theorem nonempty_pathsEqIOn : Nonempty (A.PathsEqIOn S) := by
  obtain ⟨K, hK⟩ := A.exists_isNearlySymmetric
  exact ⟨⟨⟨complexStructurePath (SymmetricProductSpace D.Surface D.d),
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I A.diagonal_subset A.metric⟩,
    fun _ _ _ _ _ => rfl⟩⟩

end FloerAnalysis.NearlySymmetricData

namespace FloerAnalysis.TR

variable {D : PointedDiagram} (A : AnalyticData D)

/-- **Regular paths with fixed ends.**  For a closed set of times without `1 / 2` some path of the
data is the complex structure at these times and has all non-constant discs regular. -/
theorem exists_regular_path_eq_I_on {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hindex : HasDiscIndex A p) {S : Set ℝ} (hS : IsClosed S) (hhalf : (1 / 2 : ℝ) ∉ S) :
    ∃ J : A.toNearlySymmetricData.PathsEqIOn S, ∀ x y u, IsDisc A J.1 x y u →
      (∃ z z', u z ≠ u z') →
        IsRegularDisc p J.1.1 (lowerTorus D) (upperTorus D) x.1 y.1 u := by
  classical
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  have := compactSpace_symmetricProduct D
  have := secondCountableTopology_diskMaps D
  set B := A.toNearlySymmetricData
  set W := B.PathsEqIOn S
  have : BaireSpace W := B.baireSpace_pathsEqIOn S
  have : FirstCountableTopology B.PathsOf := firstCountableTopology_isNearlySymmetricPathFor
  have : FirstCountableTopology W := Topology.IsInducing.subtypeVal.firstCountableTopology
  let fam : W → ∀ {m : ℕ}, (Fin m → {Y : B.DirectionOf // ∀ s ∈ S, ∀ q, Y.1 s q = 0}) →
      EuclideanSpace ℝ (Fin m) → W := fun J {_} y c =>
    if h : c ∈ B.directionDomain J.1 (Subtype.val ∘ y) then
      ⟨B.directionFamily J.1 (Subtype.val ∘ y) c, fun s hs hsS x v => by
        rw [(B.directionFamily_spec J.1 _).2.2.2.2.2.1 c h s x fun i => (y i).2 s hsS x]
        exact J.2 s hs hsS x v⟩
    else J
  have hzero : ∀ J {m : ℕ} (y : Fin m → {Y : B.DirectionOf // ∀ s ∈ S, ∀ q, Y.1 s q = 0}),
      fam J y 0 = J := fun J {m} y => by
    obtain ⟨-, h0, hJ, -⟩ := B.directionFamily_spec J.1 (Subtype.val ∘ y)
    exact Subtype.ext (by simp [fam, h0, hJ])
  have hval : ∀ J {m : ℕ} (y : Fin m → {Y : B.DirectionOf // ∀ s ∈ S, ∀ q, Y.1 s q = 0}),
      ∀ᶠ c in 𝓝 (0 : EuclideanSpace ℝ (Fin m)),
        (fam J y c).1 = B.directionFamily J.1 (Subtype.val ∘ y) c := fun J {m} y => by
    obtain ⟨ho, h0, -⟩ := B.directionFamily_spec J.1 (Subtype.val ∘ y)
    filter_upwards [ho.mem_nhds h0] with c hc
    simp [fam, hc]
  have hsmooth := hasSmoothDiscs A
  have hcpt : ∀ k, IsSeqCompactFamily fun J : W => diagramPiece A e k J.1 := fun k Jn J₀ hJ =>
    isSeqCompactFamily_diagramPiece T k (fun n => (Jn n).1) J₀.1
      ((continuous_subtype_val.tendsto J₀).comp hJ)
  have hreg : ∀ k, IsRegularityOpen (fun J : W => diagramPiece A e k J.1)
      (fun J u => IsRegularPieceDisc A p J.1 u) := fun k Jn J₀ hJ =>
    hasOpenRegularity hp hp' hindex hsmooth e T k (fun n => (Jn n).1) J₀.1
      ((continuous_subtype_val.tendsto J₀).comp hJ)
  have hpert : ∀ k (J : W), ∀ u ∈ diagramPiece A e k J.1,
      ∃ Ys : Finset {Y : B.DirectionOf // ∀ s ∈ S, ∀ q, Y.1 s q = 0}, ∃ M ∈ 𝓝 u,
        ∀ {m : ℕ} (y : Fin m → {Y : B.DirectionOf // ∀ s ∈ S, ∀ q, Y.1 s q = 0}),
          (↑Ys ⊆ range y) → ∀ v ∈ diagramPiece A e k J.1 ∩ M,
            IsNullSingularAt (fun J : W => diagramPiece A e k J.1)
              (fun J u => IsRegularPieceDisc A p J.1 u) (fam J y) v := by
    intro k J u hu
    obtain ⟨Ys, hYs, M, hM, hnull⟩ := exists_finset_isNullSingularAt hp hp'
      (GLUA.hasDiscCharts A p) hindex (fun J x y v => hsmooth x y J v) k J.1 hu hS hhalf
    refine ⟨Ys.subtype _, M, hM, fun {m} y hy v hv => ?_⟩
    obtain ⟨N', hN', δ, hδ, hμ⟩ := hnull (Subtype.val ∘ y) (fun Y hY => by
      obtain ⟨i, hi⟩ := hy (Finset.mem_subtype.2 (show (⟨Y, hYs Y hY⟩ :
        {Y : B.DirectionOf // ∀ s ∈ S, ∀ q, Y.1 s q = 0}).1 ∈ Ys from hY))
      exact ⟨i, congrArg Subtype.val hi⟩) v hv
    obtain ⟨δ', hδ', hsub⟩ := Metric.mem_nhds_iff.1 (hval J y)
    refine ⟨N', hN', min δ δ', lt_min hδ hδ', MeasureTheory.measure_mono_null ?_ hμ⟩
    rintro c ⟨hc, w, ⟨hw, hwN⟩, hnot⟩
    have he : (fam J y c).1 = B.directionFamily J.1 (Subtype.val ∘ y) c :=
      hsub (mem_ball_zero_iff.2 (hc.trans_le (min_le_right _ _)))
    refine ⟨hc.trans_le (min_le_left _ _), w, ⟨?_, hwN⟩, ?_⟩
    · rw [← he]
      exact hw
    · rw [← he]
      exact hnot
  obtain ⟨G, -, hGd, hG⟩ := exists_isGδ_dense_regular
    (pieces := fun k (J : W) => diagramPiece A e k J.1)
    (Reg := fun J u => IsRegularPieceDisc A p J.1 u) fam hzero
    (fun J {m} y => by
      obtain ⟨-, -, hJ, hc, -⟩ := B.directionFamily_spec J.1 (Subtype.val ∘ y)
      refine tendsto_subtype_rng.2 ?_
      rw [hzero]
      have ht := hc.tendsto
      rw [hJ] at ht
      exact Filter.Tendsto.congr' (EventuallyEq.symm (hval J y)) ht)
    hcpt hreg hpert
  obtain ⟨J, hJ⟩ := hGd.inter_open_nonempty univ isOpen_univ
    (@univ_nonempty _ (B.nonempty_pathsEqIOn S))
  refine ⟨J, fun x y u hu hne => ?_⟩
  obtain ⟨hsm, hends⟩ := hsmooth x y J.1 u hu
  obtain ⟨k, hk⟩ :=
    exists_mem_diagramPiece T.contMDiff T.isClosedEmbedding.injective hu hsm hends hne
  obtain ⟨x', y', hu', hr⟩ := hG J hJ.2 k u hk
  obtain ⟨rfl, rfl⟩ := hu.generators_eq hu'
  exact hr

end FloerAnalysis.TR
