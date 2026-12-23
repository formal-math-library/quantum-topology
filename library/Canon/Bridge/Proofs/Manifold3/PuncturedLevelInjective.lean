/-
A regular level less a curve that every disc of the level meets.
-/
import Canon.Bridge.Proofs.Surface.LoopCondition
import Canon.Bridge.Proofs.Waldhausen.SphereComponents
import Canon.Lemmas.EilenbergMacLane.Filling
import Canon.Lemmas.Manifold3.Compressible
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.PuncturedBand

/-!
# The loop theorem for a punctured level

Let `γ` be a simple closed curve on a regular level of a height on a closed manifold, not
null-homotopic in the manifold and met by every essential disc of the level in its two sides.
Then the level less the curve injects on fundamental groups in the complement of the curve: a
compressing disc has a rim that bounds a disc of the level, and that disc holds the curve or
misses it.

## Main results

* `Manifold3.SeifertIsotopy.injective_map_puncturedLevel`
-/

open Set Function Topology Metric

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- A space with plane charts has all its points interior. -/
theorem manifoldInterior_eq_univ_of_hasPlaneCharts {X : Type*} [TopologicalSpace X]
    (hX : Canon.HasPlaneCharts X) : Canon.manifoldInterior 2 X = univ :=
  eq_univ_of_forall fun x => by
    obtain ⟨e, he⟩ := hX x
    exact ⟨e.trans Complex.orthonormalBasisOneI.repr.toHomeomorph.toOpenPartialHomeomorph,
      by simp [he]⟩

/-- A contractible simple closed curve of a surface is the rim of an embedded disc. -/
theorem exists_isDiscMap_of_isContractibleCurve {X : Type*} [TopologicalSpace X] [T2Space X]
    (hX : Canon.HasPlaneCharts X) {C : Set X} (hC : Surface.IsContractibleCurve C) :
    ∃ G : ℂ → X, Canon.IsDiscMap G ∧ G '' sphere 0 1 = C := by
  classical
  obtain ⟨γ, hγ, hγC, hnull⟩ := hC
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extend_closedBall_of_nullhomotopic (V := ℂ)
    (f := γ.comp ⟨fun z => ⟨z.1, z.2⟩, by fun_prop⟩) (hnull.comp_left _)
  let F : ℂ → X := extend Subtype.val g fun _ => γ 1
  have hF : ∀ z (hz : z ∈ closedBall (0 : ℂ) 1), F z = g ⟨z, hz⟩ := fun z hz =>
    Subtype.val_injective.extend_apply g (fun _ => γ 1) ⟨z, hz⟩
  have hFs : ∀ (z : ℂ) (hz : z ∈ sphere (0 : ℂ) 1), F z = γ ⟨z, hz⟩ := fun z hz =>
    (hF z (sphere_subset_closedBall hz)).trans (hg ⟨z, hz⟩)
  have hFc : ContinuousOn F (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact g.continuous.congr fun z => (hF z.1 z.2).symm
  obtain ⟨G, hG, hGs⟩ := Canon.exists_isDiscMap_of_injOn_sphere hX hFc fun z hz w hw e => by
    rw [hFs z hz, hFs w hw] at e
    exact congrArg Subtype.val (hγ.injective e)
  refine ⟨G, hG, hGs.trans (subset_antisymm ?_ ?_)⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hFs z hz, ← hγC]
    exact mem_range_self _
  · rw [← hγC]
    rintro _ ⟨u, rfl⟩
    exact ⟨u, u.2, hFs u u.2⟩

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {Θ : ℝ → M → M} {t δ : ℝ} {γ : C(Circle, M)}

/-- **The punctured level is incompressible.** -/
theorem injective_map_puncturedLevel (hh : Continuous h) (hΘ : Thin.IsBandFlow h Θ t δ)
    (hL : Canon.HasPlaneCharts ↥(h ⁻¹' {t})) (hγL : range γ ⊆ h ⁻¹' {t})
    (hnull : ¬γ.Nullhomotopic)
    (hdisc : ∀ A ∈ ({h ⁻¹' Iic t, h ⁻¹' Ici t} : Set (Set M)), ∀ D,
      IsEssentialDiscRel (h ⁻¹' {t}) D → D ⊆ A → ¬Disjoint D (range γ))
    (p : ↥(h ⁻¹' {t} \ range γ)) :
    Injective (FundamentalGroup.map (⟨fun x => ⟨x, x.2.2⟩, continuous_subtype_val.subtype_mk _⟩ :
      C(↥(h ⁻¹' {t} \ range γ), ↥(range γ)ᶜ)) p) := by
  revert p
  set K := range γ
  have hKc : IsClosed K := (isCompact_range γ.continuous).isClosed
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M
  set S : Set ↥Kᶜ := {x | h x = t}
  have hSc : IsClosed S := isClosed_eq (hh.comp continuous_subtype_val) continuous_const
  let e : ↥(h ⁻¹' {t} \ K) ≃ₜ S :=
    { toFun := fun x => ⟨⟨x, x.2.2⟩, x.2.1⟩
      invFun := fun x => ⟨x.1.1, x.2, x.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  -- the complement is a manifold
  have hXi : Canon.manifoldInterior 3 ↥Kᶜ = univ := eq_univ_of_forall fun x => by
    have : Nonempty ↥Kᶜ := ⟨x⟩
    exact ⟨(hKc.isOpen_compl.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans
      (chartAt (EuclideanSpace ℝ (Fin 3)) x.1), by simp⟩
  have hX := Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hXi
  -- the punctured level is a two-sided surface
  have hPc : Canon.HasPlaneCharts ↥(h ⁻¹' {t} \ K) := fun x => by
    let j : ↥(h ⁻¹' {t} \ K) → ↥(h ⁻¹' {t}) := fun y => ⟨y, y.2.1⟩
    have hj : IsOpenEmbedding j := by
      refine ⟨IsEmbedding.inclusion sdiff_subset, ?_⟩
      rw [show range j = (Subtype.val ⁻¹' K)ᶜ from subset_antisymm
        (by rintro _ ⟨y, rfl⟩; exact y.2.2) fun y hy => ⟨⟨y, y.2, hy⟩, rfl⟩]
      exact (hKc.preimage continuous_subtype_val).isOpen_compl
    have : Nonempty ↥(h ⁻¹' {t} \ K) := ⟨x⟩
    obtain ⟨c, hc⟩ := hL (j x)
    exact ⟨(hj.toOpenPartialHomeomorph j).trans c, by simp [hc]⟩
  have hSi : Canon.manifoldInterior 2 S = univ := by
    rw [← Canon.image_manifoldInterior e, manifoldInterior_eq_univ_of_hasPlaneCharts hPc,
      image_univ, e.range_coe]
  have hS₂ : Canon.IsTwoSided S := by
    let ν : Ioo (-1 : ℝ) 1 ≃ₜ ℝ := (orderIsoIooNegOneOne ℝ).toHomeomorph.symm.trans
      (Homeomorph.addRight (-(orderIsoIooNegOneOne ℝ).symm ⟨0, by simp⟩))
    refine ⟨Thin.levelBand hΘ hγL ∘ Prod.map e.symm ν,
      (Thin.isOpenEmbedding_levelBand hΘ hγL hh hKc).comp
        (e.symm.isOpenEmbedding.prodMap ν.isOpenEmbedding), fun x => Subtype.ext ?_⟩
    show (Thin.levelBand hΘ hγL (e.symm x, ν ⟨0, _⟩) : M) = x.1
    rw [show ν ⟨0, by simp⟩ = 0 from add_neg_cancel _, Thin.levelBand_zero]
    rfl
  have hS : Canon.IsProperlyEmbeddedSurface S :=
    { isClosed := hSc
      isSurface := Canon.isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hSi
      boundary_eq := by
        rw [Canon.manifoldBoundary_eq_empty_iff.2 hSi, Canon.manifoldBoundary_eq_empty_iff.2 hXi]
        simp
      isLocallyBicollared := hS₂.isLocallyBicollared }
  suffices hinj : Canon.IsPi1Injective S by
    intro p a b hab
    let ι : C(S, ↥Kᶜ) := ⟨Subtype.val, continuous_subtype_val⟩
    let e' : C(↥(h ⁻¹' {t} \ K), S) := e
    exact (FundamentalGroup.map_homeomorph_bijective e p).1 (hinj (e p)
      (((FundamentalGroup.map_comp_apply ι e' p a).symm.trans hab).trans
        (FundamentalGroup.map_comp_apply ι e' p b)))
  -- a compressing disc
  by_contra hn
  obtain ⟨f, hf, hfS, hfd⟩ := hS.exists_isCompressingDisc_of_not_isPi1Injective
    Canon.Smoothing.handleStraightens hX hS₂ hn
  let d : closedBall (0 : ℂ) 1 → M := fun z => (f (Manifold3.discToComplex.symm z)).1
  have hd : IsEmbedding d :=
    IsEmbedding.subtypeVal.comp (hf.comp Manifold3.discToComplex.symm.isEmbedding)
  have hdL : d ⁻¹' (h ⁻¹' {t}) = {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := by
    ext z
    have h2 := Set.ext_iff.1 hfS (Manifold3.discToComplex.symm z)
    have h1 := norm_discToComplex (Manifold3.discToComplex.symm z)
    rw [Manifold3.discToComplex.apply_symm_apply] at h1
    show f _ ∈ S ↔ _
    rw [← mem_preimage, h2, mem_ofPred_eq, mem_ofPred_eq, h1]
  have hdK : Disjoint (range d) K := Set.disjoint_left.2 fun _ ⟨z, hz⟩ hK =>
    (f (Manifold3.discToComplex.symm z)).2 (show d z ∈ K from hz ▸ hK)
  -- it lies in one side
  have hside : ∃ A ∈ ({h ⁻¹' Iic t, h ⁻¹' Ici t} : Set (Set M)), range d ⊆ A := by
    let g : ball (0 : ℂ) 1 → M := fun z => d ⟨(z : ℂ), ball_subset_closedBall z.2⟩
    have hg : Continuous g := hd.continuous.comp (continuous_subtype_val.subtype_mk _)
    have hne : ∀ z, h (g z) ≠ t := fun z e => by
      have := (Set.ext_iff.1 hdL ⟨z, ball_subset_closedBall z.2⟩).1 e
      exact (mem_ball_zero_iff.1 z.2).ne this
    have hrim : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → h (d z) = t := fun z hz =>
      (Set.ext_iff.1 hdL z).2 hz
    have := isPreconnected_iff_preconnectedSpace.1 (convex_ball (0 : ℂ) 1).isPreconnected
    let z₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self one_pos⟩
    have hsign : (∀ z, h (g z) < t) ∨ ∀ z, t < h (g z) := by
      rcases (hne z₀).lt_or_gt with h0 | h0
      · refine Or.inl fun z => (hne z).lt_or_gt.resolve_right fun hz => ?_
        obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ z₀) (mem_univ z)
          (hh.comp hg).continuousOn ⟨h0.le, hz.le⟩
        exact hne w hw
      · refine Or.inr fun z => (hne z).lt_or_gt.resolve_left fun hz => ?_
        obtain ⟨w, -, hw⟩ := isPreconnected_univ.intermediate_value (mem_univ z) (mem_univ z₀)
          (hh.comp hg).continuousOn ⟨hz.le, h0.le⟩
        exact hne w hw
    have hcase : ∀ z : closedBall (0 : ℂ) 1, h (d z) = t ∨ ∃ w, g w = d z := fun z =>
      (mem_closedBall_zero_iff.1 z.2).eq_or_lt.imp (hrim z) fun hlt =>
        ⟨⟨z, mem_ball_zero_iff.2 hlt⟩, rfl⟩
    rcases hsign with hs | hs
    · refine ⟨_, Or.inl rfl, range_subset_iff.2 fun z => ?_⟩
      rcases hcase z with e | ⟨w, hw⟩
      exacts [e.le, hw ▸ (hs w).le]
    · refine ⟨_, Or.inr rfl, range_subset_iff.2 fun z => ?_⟩
      rcases hcase z with e | ⟨w, hw⟩
      exacts [e.ge, hw ▸ (hs w).le]
  obtain ⟨A, hA, hdA⟩ := hside
  by_cases hess : Surface.IsContractibleCurve
      (X := ↥(h ⁻¹' {t})) (Subtype.val ⁻¹' range d)
  swap
  · exact hdisc A hA _ ⟨⟨d, hd, rfl, hdL⟩, hess⟩ hdA hdK
  -- the rim bounds a disc of the level
  obtain ⟨G, hG, hGs⟩ := exists_isDiscMap_of_isContractibleCurve hL hess
  have hrim : ∀ z ∈ sphere (0 : ℂ) 1, (G z : M) ∈ range d := fun z hz =>
    hGs.subset (mem_image_of_mem G hz)
  have hcompact : IsCompact (G '' closedBall 0 1) :=
    (isCompact_closedBall _ _).image_of_continuousOn hG.continuousOn
  have hopen : IsOpen (G '' ball 0 1) := Canon.isOpen_image_of_planeCharts
    (fun z => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ z⟩) hL isOpen_ball (hG.continuousOn.mono ball_subset_closedBall)
      (hG.injOn.mono ball_subset_closedBall)
  let γL : Circle → ↥(h ⁻¹' {t}) := fun u => ⟨γ u, hγL (mem_range_self u)⟩
  have hγLc : Continuous γL := γ.continuous.subtype_mk _
  by_cases hmeet : ∃ u, γL u ∈ G '' closedBall 0 1
  · -- it holds the curve, which contracts in it
    have hall : ∀ u, γL u ∈ G '' ball 0 1 := by
      have hin : ∀ u, γL u ∈ G '' closedBall 0 1 → γL u ∈ G '' ball 0 1 := by
        rintro u ⟨z, hz, hzu⟩
        refine ⟨z, mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun h1 => ?_), hzu⟩
        refine Set.disjoint_left.1 hdK (hrim z (mem_sphere_zero_iff_norm.2 h1)) ?_
        rw [hzu]
        exact mem_range_self u
      obtain ⟨u₀, hu₀⟩ := hmeet
      have hclopen : IsClopen (γL ⁻¹' (G '' ball 0 1)) := by
        refine ⟨?_, hopen.preimage hγLc⟩
        rw [show γL ⁻¹' (G '' ball 0 1) = γL ⁻¹' (G '' closedBall 0 1) from
          subset_antisymm (preimage_mono (image_mono ball_subset_closedBall)) hin]
        exact hcompact.isClosed.preimage hγLc
      exact fun u => (hclopen.eq_univ ⟨u₀, hin u₀ hu₀⟩).ge (mem_univ u)
    let G' : C(↥(closedBall (0 : ℂ) 1), M) :=
      ⟨fun z => (G z).1, continuous_subtype_val.comp
        (continuousOn_iff_continuous_domRestrict.1 hG.continuousOn)⟩
    have hG' : IsEmbedding G' := (G'.continuous.isClosedEmbedding fun z w e =>
      Subtype.ext (hG.injOn z.2 w.2 (Subtype.ext e))).isEmbedding
    have hmem : ∀ u, γ u ∈ range G' := fun u => by
      obtain ⟨z, hz, hzu⟩ := hall u
      exact ⟨⟨z, ball_subset_closedBall hz⟩, congrArg Subtype.val hzu⟩
    let τ : C(Circle, ↥(closedBall (0 : ℂ) 1)) :=
      ⟨fun u => hG'.toHomeomorph.symm ⟨γ u, hmem u⟩,
        hG'.toHomeomorph.symm.continuous.comp (γ.continuous.subtype_mk _)⟩
    have := (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    refine hnull ?_
    rw [show γ = G'.comp τ from ContinuousMap.ext fun u =>
      (congrArg Subtype.val (hG'.toHomeomorph.apply_symm_apply ⟨γ u, hmem u⟩)).symm]
    exact (Circle.nullhomotopic_of_contractibleSpace τ).comp_right G'
  · -- it misses the curve
    refine hfd ?_
    have hoff : ∀ z : closedBall (0 : ℂ) 1, (G z : M) ∈ Kᶜ := fun z ⟨u, hu⟩ =>
      hmeet ⟨u, z, z.2, Subtype.ext hu.symm⟩
    let G'' : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → ↥Kᶜ := fun v =>
      ⟨(G (Manifold3.discToComplex v)).1, hoff _⟩
    have hG''c : Continuous G'' := ((continuous_subtype_val.comp
      (continuousOn_iff_continuous_domRestrict.1 hG.continuousOn)).comp
        Manifold3.discToComplex.continuous).subtype_mk _
    refine ⟨G'', (hG''c.isClosedEmbedding fun v w e => Manifold3.discToComplex.injective
      (Subtype.ext (hG.injOn (Subtype.prop _) (Subtype.prop _)
        (Subtype.ext (congrArg (fun y : ↥Kᶜ => (y : M)) e))))).isEmbedding, ?_, ?_⟩
    · rintro _ ⟨v, rfl⟩
      exact (G (Manifold3.discToComplex v)).2
    refine Subtype.val_injective.image_injective (subset_antisymm ?_ ?_)
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hv' : ‖(Manifold3.discToComplex v : ℂ)‖ = 1 := (norm_discToComplex v).trans hv
      obtain ⟨w, hw⟩ := hrim _ (mem_sphere_zero_iff_norm.2 hv')
      refine ⟨f (Manifold3.discToComplex.symm w), ⟨_, ?_, rfl⟩, hw⟩
      have hwt : h (d w) = t := by rw [hw]; exact (G (Manifold3.discToComplex v)).2
      have := norm_discToComplex (Manifold3.discToComplex.symm w)
      rw [Manifold3.discToComplex.apply_symm_apply] at this
      exact this.symm.trans ((Set.ext_iff.1 hdL w).1 hwt)
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      have hvd : (f v).1 = d (Manifold3.discToComplex v) := by
        simp [d, Manifold3.discToComplex.symm_apply_apply]
      have hvL : h (f v).1 = t := (Set.ext_iff.1 hfS v).2 hv
      obtain ⟨z, hz, hzv⟩ := hGs.ge (show (⟨(f v).1, hvL⟩ : ↥(h ⁻¹' {t})) ∈
        Subtype.val ⁻¹' range d from ⟨_, hvd.symm⟩)
      refine ⟨G'' (Manifold3.discToComplex.symm ⟨z, sphere_subset_closedBall hz⟩),
        ⟨_, ?_, rfl⟩, ?_⟩
      · have := norm_discToComplex
          (Manifold3.discToComplex.symm ⟨z, sphere_subset_closedBall hz⟩)
        rw [Manifold3.discToComplex.apply_symm_apply] at this
        exact this.symm.trans (mem_sphere_zero_iff_norm.1 hz)
      · show (G (Manifold3.discToComplex (Manifold3.discToComplex.symm _))).1 = _
        rw [Manifold3.discToComplex.apply_symm_apply, hzv]

end Manifold3.SeifertIsotopy

end
