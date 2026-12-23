/-
Closed surfaces that separate, with charts that straighten both sides.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Compress.SmoothLevel
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Extension.Labels
import Canon.Bridge.Proofs.Manifold3.Sides.PushedOff
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Smoothable
import Canon.Lemmas.Surface.InteriorModelUnoriented

/-!
# Levels between two sides

Two closed sets that cover a 3-manifold and are the two closed half spaces in a chart `ℝ² × ℝ`
about each of their common points meet in a closed surface.  It has a bicollar whose positive half
avoids the second set, and an isotopy fixing the boundary makes it smooth and two-sided.

## Main definitions

* `CyclicSurgery.Compress.HasLevelCharts`: the charts.

## Main results

* `CyclicSurgery.Compress.HasLevelCharts.exists_bicollar`: the bicollar with its sides.
* `CyclicSurgery.Compress.HasLevelCharts.exists_smooth`: the smooth surface.
* `CyclicSurgery.Compress.HasLevelCharts.exists_smooth_labelled`: with the labels of the level.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace CyclicSurgery.Compress

/-- About each common point of two sets a chart takes them to the closed half spaces. -/
def HasLevelCharts {M : Type*} [TopologicalSpace M] (X₁ X₂ : Set M) : Prop :=
  ∀ x ∈ X₁ ∩ X₂, ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
    ∀ y ∈ Φ.source, (y ∈ X₁ ↔ 0 ≤ (Φ y).2) ∧ (y ∈ X₂ ↔ (Φ y).2 ≤ 0)

namespace HasLevelCharts

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {X₁ X₂ : Set M} (h : HasLevelCharts X₁ X₂)
  (h₁ : IsClosed X₁) (h₂ : IsClosed X₂) (hcov : X₁ ∪ X₂ = univ)

include h in
omit [T2Space M] [CompactSpace M] in
/-- The level misses the boundary. -/
theorem notMem_boundary {x : M} (hx : x ∈ X₁ ∩ X₂) : x ∉ (𝓡∂ 3).boundary M := by
  obtain ⟨Φ, hxΦ, -⟩ := h x hx
  let L : (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  intro hb
  exact Canon.manifoldBoundary_eq_boundary.ge hb
    ⟨Φ.transHomeomorph L.toHomeomorph, by simpa using hxΦ⟩

omit [CompactSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M] in
include h in
/-- The level is a surface without boundary. -/
theorem manifoldInterior_level : Canon.manifoldInterior 2 ↥(X₁ ∩ X₂) = univ :=
  eq_univ_of_forall fun x => by
    obtain ⟨Φ, hxΦ, hΦ⟩ := h x x.2
    let ψ : ↥{q : EuclideanSpace ℝ (Fin 2) × ℝ | q.2 = 0} ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun q => q.1.1
        invFun := fun v => ⟨(v, 0), rfl⟩
        left_inv := fun q => Subtype.ext (Prod.ext rfl q.2.symm)
        right_inv := fun v => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    obtain ⟨e, he, -⟩ := Canon.SurfaceSide.exists_subsetChart Φ _ (fun y hy => by
      rw [mem_inter_iff, (hΦ y hy).1, (hΦ y hy).2]
      exact ⟨fun ⟨a, b⟩ => le_antisymm b a, fun a => ⟨a.ge, a.le⟩⟩) ψ x hxΦ
    exact ⟨e, he⟩

include h h₁ h₂ hcov in
/-- **The bicollar with its sides.** -/
theorem exists_bicollar :
    ∃ e : ↥(X₁ ∩ X₂) × ℝ → M, IsOpenEmbedding e ∧ (∀ x, e (x, 0) = x) ∧
      (∀ x, ∀ t, 0 < t → e (x, t) ∉ X₂) ∧ ∀ x, ∀ t, t < 0 → e (x, t) ∉ X₁ := by
  classical
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  let half := (Canon.euclideanToHalfSpace (n := 2)).prod (OpenPartialHomeomorph.refl ℝ)
  choose Φ hΦ hΦs using fun x : ↥(X₁ ∩ X₂) => h x x.2
  let c := fun x => (Φ x).trans half
  have hc : ∀ x, (x : M) ∈ (c x).source := fun x => by
    simp [c, half, hΦ, Canon.euclideanToHalfSpace]
  have hcs : ∀ x, ∀ y ∈ (c x).source,
      (y ∈ X₁ ↔ 0 ≤ (c x y).2) ∧ (y ∈ X₂ ↔ (c x y).2 ≤ 0) := fun x y hy => hΦs x y hy.1
  have hmem : ∀ (x : ↥(X₁ ∩ X₂)), ∀ y ∈ (c x).source, y ∈ X₁ ∩ X₂ ↔ (c x y).2 = 0 :=
    fun x y hy => by
      rw [mem_inter_iff, (hcs x y hy).1, (hcs x y hy).2, and_comm, ← le_antisymm_iff]
  have hK : IsCompact (X₁ ∩ X₂) := (h₁.inter h₂).isCompact
  obtain ⟨N, f, hN, hSN, hf, hz, hloc⟩ :=
    Canon.SurfaceSide.exists_height_of_coherent hM hK c hc hmem fun p q s hp hq => by
      filter_upwards [(c p).open_source.mem_nhds hp, (c q).open_source.mem_nhds hq] with y hyp hyq
      rw [← not_le, ← not_le, ← (hcs p y hyp).2, ← (hcs q y hyq).2]
  obtain ⟨d, hd, hd0⟩ := Canon.SurfaceSide.isTwoSided_of_height hM hN hK hSN
    (Canon.isProperlyEmbeddedSurface_of_charts (h₁.inter h₂)
      fun x hx => ⟨c ⟨x, hx⟩, hc ⟨x, hx⟩, hmem ⟨x, hx⟩⟩)
    hf.continuousOn hz hloc
  let e : ↥(X₁ ∩ X₂) × ℝ → M :=
    d ∘ (Homeomorph.refl _).prodCongr (orderIsoIooNegOneOne ℝ).toHomeomorph
  have he : IsOpenEmbedding e := hd.comp (Homeomorph.isOpenEmbedding _)
  have he0 : ∀ x, e (x, 0) = x := fun x => by
    show d (x, orderIsoIooNegOneOne ℝ 0) = _
    rw [show orderIsoIooNegOneOne ℝ 0 = ⟨0, by simp⟩ from
      Subtype.ext (by
        simp [orderIsoIooNegOneOne]
        show (0 : ℝ) / (1 + |0|) = 0
        simp)]
    exact hd0 x
  have hdisj : ∀ p : ↥(X₁ ∩ X₂) × ℝ, p.2 ≠ 0 → e p ∈ X₁ → e p ∉ X₂ := fun p hp a b =>
    hp (congrArg Prod.snd (he.injective (he0 ⟨e p, a, b⟩).symm) :)
  have hcov' : ∀ y, y ∈ X₁ ∨ y ∈ X₂ := fun y => hcov.ge (mem_univ y)
  -- each half line lies on one side
  have hside : ∀ x (s : Set ℝ), IsPreconnected s → (0 : ℝ) ∉ s →
      (∀ t ∈ s, e (x, t) ∉ X₂) ∨ ∀ t ∈ s, e (x, t) ∉ X₁ := fun x s hs h0 => by
    have hfc : Continuous fun t => e (x, t) := he.continuous.comp (by fun_prop)
    refine (isPreconnected_iff_subset_of_disjoint.1 hs _ _ (h₂.isOpen_compl.preimage hfc)
      (h₁.isOpen_compl.preimage hfc) (fun t ht => ?_) ?_).imp (fun h t ht => h ht)
      fun h t ht => h ht
    · have htn : t ≠ 0 := fun e => h0 (e ▸ ht)
      exact (hcov' (e (x, t))).imp (hdisj (x, t) htn) fun b a => hdisj (x, t) htn a b
    · refine eq_empty_of_forall_notMem fun t ht => ?_
      exact (hcov' (e (x, t))).elim ht.2.2 ht.2.1
  -- the two half lines lie on different sides
  have hopp : ∀ x, e (x, 1) ∈ X₁ ↔ e (x, -1) ∈ X₂ := fun x => by
    have key : ∀ {A B : Set M}, IsClosed B → (∀ y, y ∈ A ∨ y ∈ B) → (∀ x ∈ X₁ ∩ X₂, x ∈ A) →
        (∀ x ∈ X₁ ∩ X₂, ∀ U ∈ 𝓝 x, ∃ y ∈ U, y ∉ A) →
        (∀ x (s : Set ℝ), IsPreconnected s → (0 : ℝ) ∉ s →
          (∀ t ∈ s, e (x, t) ∉ B) ∨ ∀ t ∈ s, e (x, t) ∉ A) →
        ¬ (e (x, 1) ∉ B ∧ e (x, -1) ∉ B) := by
      intro A B hB hAB hlev hout hside' ⟨hp, hm⟩
      let U : Set ↥(X₁ ∩ X₂) := {z | e (z, 1) ∉ B ∧ e (z, -1) ∉ B}
      have hU : IsOpen U := (hB.isOpen_compl.preimage (he.continuous.comp (by fun_prop))).inter
        (hB.isOpen_compl.preimage (he.continuous.comp (by fun_prop)))
      obtain ⟨y, ⟨⟨z, t⟩, ⟨hzU, -⟩, rfl⟩, hy⟩ := hout x x.2 _
        ((he.isOpenMap _ (hU.prod isOpen_univ)).mem_nhds
          ⟨(x, 0), ⟨⟨hp, hm⟩, trivial⟩, he0 x⟩)
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · exact (hside' z (Iio 0) isPreconnected_Iio self_notMem_Iio).elim
          (fun h => (hAB _).elim hy (h t ht))
          fun h => (hAB _).elim (h _ (by norm_num : (-1 : ℝ) < 0)) hzU.2
      · exact hy (he0 z ▸ hlev _ z.2)
      · exact (hside' z (Ioi 0) isPreconnected_Ioi self_notMem_Ioi).elim
          (fun h => (hAB _).elim hy (h t ht))
          fun h => (hAB _).elim (h _ (by norm_num : (0 : ℝ) < 1)) hzU.1
    have hnear : ∀ y ∈ X₁ ∩ X₂, ∀ U ∈ 𝓝 y, (∃ z ∈ U, z ∉ X₁) ∧ ∃ z ∈ U, z ∉ X₂ := by
      intro y hy U hU
      obtain ⟨Ψ, hyΨ, hΨ⟩ := h y hy
      have h0 : (Ψ y).2 = 0 := le_antisymm ((hΨ y hyΨ).2.1 hy.2) ((hΨ y hyΨ).1.1 hy.1)
      let w : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun t => ((Ψ y).1, t)
      have hw0 : w 0 = Ψ y := Prod.ext rfl h0.symm
      have hev : ∀ᶠ t in 𝓝 (0 : ℝ), Ψ.symm (w t) ∈ U ∧ w t ∈ Ψ.target := by
        have hw : Tendsto w (𝓝 0) (𝓝 (Ψ y)) := hw0 ▸ (show Continuous w by fun_prop).tendsto 0
        refine Eventually.and ?_ (hw.eventually (Ψ.open_target.mem_nhds (Ψ.map_source hyΨ)))
        exact hw.eventually ((Ψ.continuousAt_symm (Ψ.map_source hyΨ)).preimage_mem_nhds
          (by rwa [Ψ.left_inv hyΨ]))
      constructor
      · obtain ⟨t, ⟨htU, htt⟩, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Iio 0))).exists
        refine ⟨_, htU, fun hc => (show ¬ 0 ≤ t from not_le.2 ht) ?_⟩
        have := (hΨ _ (Ψ.map_target htt)).1.1 hc
        rwa [Ψ.right_inv htt] at this
      · obtain ⟨t, ⟨htU, htt⟩, ht⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
        refine ⟨_, htU, fun hc => (show ¬ t ≤ 0 from not_le.2 ht) ?_⟩
        have := (hΨ _ (Ψ.map_target htt)).2.1 hc
        rwa [Ψ.right_inv htt] at this
    constructor
    · intro ha
      by_contra hb
      exact key h₂ hcov' (fun y hy => hy.1) (fun y hy U hU => (hnear y hy U hU).1) hside
        ⟨hdisj _ one_ne_zero ha, hb⟩
    · intro hb
      by_contra ha
      exact key h₁ (fun y => (hcov' y).symm) (fun y hy => hy.2)
        (fun y hy U hU => (hnear y hy U hU).2) (fun z s hs h0 => (hside z s hs h0).symm)
        ⟨ha, fun a => hdisj _ (by norm_num : ((x, (-1 : ℝ))).2 ≠ 0) a hb⟩
  -- the sign
  let sg : ↥(X₁ ∩ X₂) → ℝ := fun x => if e (x, 1) ∈ X₁ then 1 else -1
  have hsg : Continuous sg := by
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
    have hc1 : Continuous fun z => e (z, (1 : ℝ)) := he.continuous.comp (by fun_prop)
    by_cases hx : e (x, 1) ∈ X₁
    · filter_upwards [(h₂.isOpen_compl.preimage hc1).mem_nhds (hdisj (x, 1) one_ne_zero hx)] with
        z hz
      simp [sg, hx, (hcov' (e (z, 1))).resolve_right hz]
    · filter_upwards [(h₁.isOpen_compl.preimage hc1).mem_nhds hx] with z hz
      simp only [sg, if_neg hx]
      exact if_neg hz
  have hsgsg : ∀ x, sg x * sg x = 1 := fun x => by
    by_cases hx : e (x, 1) ∈ X₁ <;> simp [sg, hx]
  let θ : ↥(X₁ ∩ X₂) × ℝ ≃ₜ ↥(X₁ ∩ X₂) × ℝ :=
    { toFun := fun p => (p.1, sg p.1 * p.2)
      invFun := fun p => (p.1, sg p.1 * p.2)
      left_inv := fun p => Prod.ext rfl (by simp [← mul_assoc, hsgsg])
      right_inv := fun p => Prod.ext rfl (by simp [← mul_assoc, hsgsg])
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine ⟨e ∘ θ, he.comp θ.isOpenEmbedding, fun x => ?_, fun x t ht => ?_, fun x t ht => ?_⟩
  · show e (x, sg x * 0) = x
    rw [mul_zero, he0]
  all_goals show e (x, sg x * t) ∉ _
  all_goals by_cases hx : e (x, 1) ∈ X₁
  · simp only [sg, if_pos hx, one_mul]
    exact (hside x (Ioi 0) isPreconnected_Ioi self_notMem_Ioi).resolve_right
      (fun h => h 1 (show (0 : ℝ) < 1 from one_pos) hx) t ht
  · simp only [sg, if_neg hx, neg_one_mul]
    exact (hside x (Iio 0) isPreconnected_Iio self_notMem_Iio).resolve_right
      (fun h => h (-1) (by norm_num : (-1 : ℝ) < 0)
        ((hcov' _).resolve_right fun b => hx ((hopp x).2 b))) _ (neg_neg_of_pos ht)
  · simp only [sg, if_pos hx, one_mul]
    exact (hside x (Iio 0) isPreconnected_Iio self_notMem_Iio).resolve_left
      (fun h => h (-1) (by norm_num : (-1 : ℝ) < 0) ((hopp x).1 hx)) t ht
  · simp only [sg, if_neg hx, neg_one_mul]
    exact (hside x (Ioi 0) isPreconnected_Ioi self_notMem_Ioi).resolve_left
      (fun h => h 1 (show (0 : ℝ) < 1 from one_pos) ((hcov' _).resolve_left hx)) _ (neg_pos.2 ht)

variable [IsManifold (𝓡∂ 3) ∞ M]

include h h₁ h₂ hcov in
/-- **The smooth surface.**  An isotopy fixing the boundary takes the level to a smooth two-sided
surface. -/
theorem exists_smooth :
    ∃ T : M ≃ₜ M, Canon.IsIsotopicToIdRel ((𝓡∂ 3).boundary M) T ∧
      Canon.IsSmoothTwoSidedSurface (T '' (X₁ ∩ X₂)) ∧
      T '' (X₁ ∩ X₂) ∩ Canon.manifoldBoundary 3 M = ∅ := by
  obtain ⟨e, he, he0, -⟩ := h.exists_bicollar h₁ h₂ hcov
  have : CompactSpace ↥(X₁ ∩ X₂) := isCompact_iff_compactSpace.1 (h₁.inter h₂).isCompact
  obtain ⟨cs, hcs⟩ := Canon.exists_chartedSpace_isManifold_of_surface h.manifoldInterior_level
  obtain ⟨F, _, _, _, _, _, _, j, hj, hjr, -⟩ :=
    Manifold.exists_interior_model_unoriented (J := 𝓡 2) (F := ↥(X₁ ∩ X₂))
      finrank_euclideanSpace_fin
  rw [ModelWithCorners.interior_eq_univ] at hjr
  let θ : F ≃ₜ ↥(X₁ ∩ X₂) := hj.isEmbedding.toHomeomorphOfSurjective (range_eq_univ.1 hjr)
  have : CompactSpace F := θ.symm.compactSpace
  let e' : F × ℝ → M := e ∘ (θ.prodCongr (Homeomorph.refl ℝ))
  have he' : IsOpenEmbedding e' := he.comp (Homeomorph.isOpenEmbedding _)
  obtain ⟨T, hT, hreg⟩ := Manifold3.exists_isotopicToId_regular_band he' isOpen_empty
    ModelWithCorners.Boundaryless.boundary_eq_empty.subset
    (fun x hx => hx.elim)
  refine ⟨T, hT, ?_, ?_⟩
  · have hr : T '' (X₁ ∩ X₂) = range fun x => (T ∘ e') (x, 0) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨θ.symm ⟨z, hz⟩, ?_⟩
        show T (e (θ (θ.symm _), 0)) = _
        rw [θ.apply_symm_apply, he0]
      · rintro ⟨x, rfl⟩
        exact ⟨_, (θ x).2, congrArg T (he0 (θ x)).symm⟩
    rw [hr]
    exact isSmoothTwoSidedSurface_middle (T.isOpenEmbedding.comp he') hreg
  · refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨z, hz, rfl⟩, hb⟩
    rw [Canon.manifoldBoundary_eq_boundary] at hb
    obtain ⟨K, -, hK⟩ := hT.exists_homotopy
    have hfix : T (T z) = T z := by simpa using hK 1 _ hb
    exact h.notMem_boundary hz ((T.injective hfix) ▸ hb)

include h h₁ h₂ hcov in
/-- **The labels of the smooth surface.**  Labellings of the level and of its complement give ones
of a smooth two-sided surface off the boundary, with the same label at a base point on the
boundary. -/
theorem exists_smooth_labelled {x₀ : M} (hx₀ : x₀ ∈ (𝓡∂ 3).boundary M) {V E : Type*}
    {actV : FundamentalGroup M x₀ → V → V} {actE : FundamentalGroup M x₀ → E → E}
    (Lc : Canon.Labelling actV (X₁ ∩ X₂)ᶜ) (Ls : Canon.Labelling actE (X₁ ∩ X₂)) :
    ∃ S : Set M, Canon.IsSmoothTwoSidedSurface S ∧ S ∩ Canon.manifoldBoundary 3 M = ∅ ∧
      ∃ (hx : x₀ ∈ Sᶜ) (Lc' : Canon.Labelling actV Sᶜ) (_ : Canon.Labelling actE S),
        Lc'.toFun x₀ hx (.refl x₀) =
          Lc.toFun x₀ (fun hm => h.notMem_boundary hm hx₀) (.refl x₀) := by
  obtain ⟨T, hT, hsm, hoff⟩ := h.exists_smooth h₁ h₂ hcov
  obtain ⟨K, -, hK⟩ := hT.symm.exists_homotopy
  have hx : x₀ ∈ (T '' (X₁ ∩ X₂))ᶜ := fun hm =>
    (hoff ▸ Set.notMem_empty x₀) ⟨hm, Canon.manifoldBoundary_eq_boundary.ge hx₀⟩
  have hmem : ∀ x, T.symm x ∈ X₁ ∩ X₂ ↔ x ∈ T '' (X₁ ∩ X₂) := fun x => by
    rw [T.image_eq_preimage_symm]; rfl
  exact ⟨_, hsm, hoff, hx,
    pullbackLabelling Lc (K.comp (.refl ⟨Subtype.val, continuous_subtype_val⟩))
      fun x hm => x.2 ((hmem _).1 hm),
    pullbackLabelling Ls (K.comp (.refl ⟨Subtype.val, continuous_subtype_val⟩))
      fun x => (hmem _).2 x.2,
    pullbackLabelling_refl _ _ _ _ _ fun s => hK s x₀ hx₀⟩

end HasLevelCharts

end CyclicSurgery.Compress

end
