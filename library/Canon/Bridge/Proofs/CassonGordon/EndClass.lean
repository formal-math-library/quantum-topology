/-
A class of the end of the completed double covering that survives in it.
-/
import Canon.Bridge.Proofs.CassonGordon.FillingClass
import Canon.Lemmas.CassonGordon.SliceCover.EndBall
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# The end of the branched double covering is seen in its first homology

The completion `U` of the double covering along a conical plane has, over the ball of radius two,
a compact four-manifold with boundary `M`, where `M × Ioi 1` is the end.  If `H₁ M` is not zero,
some class of `M` is not zero in `U`; in general the number of classes dying divides that of
the image.

## Main results

* `CassonGordon.card_ker_endClass_dvd`.
* `CassonGordon.exists_endClass_ne_zero`.
-/

open Set Metric TopManifold Topology CategoryTheory AlgebraicTopology

noncomputable section

namespace CassonGordon

variable {f : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)}
  (hf : IsClosedEmbedding f) (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
  (hcone : ∀ x (c : ℝ), 1 ≤ ‖x‖ → 0 < c → 1 ≤ ‖c • x‖ → (c • x ∈ range f ↔ x ∈ range f))
  {E : Type} [TopologicalSpace E] [PathConnectedSpace E] {p : E → ↥(range f)ᶜ}
  (hp : IsCoveringMap p) (hs : Function.Surjective p) (h2 : ∀ x, Nat.card (p ⁻¹' {x}) = 2)

/-- The inclusion of the end over the sphere of radius two into the ball of that radius. -/
private def endSphereMap {M : Type} [TopologicalSpace M]
    (Φ : C(M × ↥(Ioi (1 : ℝ)), Completion p)) (hΦn : ∀ a, ‖Completion.proj (Φ a)‖ = a.2) :
    C(M, ↥(Completion.proj ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 : Set (Completion p))) :=
  ⟨fun m => ⟨Φ (m, ⟨2, mem_Ioi.2 one_lt_two⟩), mem_closedBall_zero_iff.2 (hΦn _).le⟩,
    (Φ.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩

include hf hflat hcone hp hs h2 in
/-- The ball of radius two is a compact manifold bounded by the end over its sphere. -/
private theorem endFilling {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    {Φ : C(M × ↥(Ioi (1 : ℝ)), Completion p)} (hΦ : IsOpenEmbedding Φ)
    (hΦn : ∀ a, ‖Completion.proj (Φ a)‖ = a.2)
    (hΦr : range Φ = Completion.proj ⁻¹' {x : EuclideanSpace ℝ (Fin 4) | 1 < ‖x‖}) :
    CompactSpace ↥(Completion.proj ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 :
        Set (Completion p)) ∧
      PathConnectedSpace ↥(Completion.proj ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 :
        Set (Completion p)) ∧
      Canon.IsTopologicalManifoldWithBoundary 4
        ↥(Completion.proj ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 : Set (Completion p)) ∧
      IsEmbedding (endSphereMap Φ hΦn) ∧
      range (endSphereMap Φ hΦn) = Canon.manifoldBoundary 4
        ↥(Completion.proj ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 : Set (Completion p)) := by
  have : T2Space E := hp.t2Space
  have := Completion.t2Space (p := p)
  let := ChartedSpace.ofForallExistsChart (EuclideanSpace ℝ (Fin 4)) (Completion p)
    (exists_chart_completion hf hflat isAcyclic_univ_of_contractibleSpace hp h2)
  let V : Set (Completion p) := Completion.proj ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2
  have hVc : IsCompact V := isCompact_preimage_closedBall hf hp h2 2
  have : CompactSpace ↥V := isCompact_iff_compactSpace.1 hVc
  have : PathConnectedSpace ↥V := pathConnectedSpace_preimage_closedBall hf hflat hcone hp h2 hs
  have hπ : Continuous fun u : Completion p => ‖Completion.proj u‖ :=
    Completion.continuous_proj.norm
  have hVmem : ∀ u, u ∈ V ↔ ‖Completion.proj u‖ ≤ 2 := fun u => mem_closedBall_zero_iff
  have hbdry : ∀ u : ↥V, ‖Completion.proj u.1‖ = 2 → ∃ e : OpenPartialHomeomorph ↥V
      (EuclideanHalfSpace (1 + 3)), u ∈ e.source ∧ (e u).1 0 = 0 :=
    exists_halfSpaceChart_of_collar hπ hΦ hΦn
      (hΦr.trans rfl) hVmem
  have hint : ∀ u : ↥V, ‖Completion.proj u.1‖ < 2 → u ∈ Canon.manifoldInterior 4 ↥V := by
    intro u hu
    obtain ⟨e, he⟩ := exists_chart_completion hf hflat isAcyclic_univ_of_contractibleSpace hp h2 u.1
    let O : Set (Completion p) := {v | ‖Completion.proj v‖ < 2}
    have hO : IsOpen O := isOpen_lt hπ continuous_const
    have hOV : O ⊆ V := fun v hv => (hVmem _).2 (le_of_lt hv)
    have hι : IsOpenEmbedding (Set.inclusion hOV) :=
      ⟨IsEmbedding.inclusion hOV, by
        rw [Set.range_inclusion]; exact hO.preimage continuous_subtype_val⟩
    have : Nonempty ↥O := ⟨⟨u.1, hu⟩⟩
    refine ⟨((hι.toOpenPartialHomeomorph _).symm.trans
      (hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _)).trans e, ?_⟩
    have h1 : (hι.toOpenPartialHomeomorph _).symm u = ⟨u.1, hu⟩ :=
      (hι.toOpenPartialHomeomorph _).left_inv (x := ⟨u.1, hu⟩) (by simp)
    simp [h1, he]
    exact hu
  have hman : Canon.IsTopologicalManifoldWithBoundary 4 ↥V := by
    refine ⟨inferInstance, ?_, fun u => ?_⟩
    · obtain ⟨t, ht⟩ := hVc.elim_finite_subcover
        (fun x : Completion p => (chartAt (EuclideanSpace ℝ (Fin 4)) x).source)
        (fun x => (chartAt _ x).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source _ x⟩
      let S : t → Set ↥V := fun x =>
        Subtype.val ⁻¹' (chartAt (EuclideanSpace ℝ (Fin 4)) x.1).source
      have : ∀ x, SecondCountableTopology ↥(S x) := fun x => by
        let c := chartAt (EuclideanSpace ℝ (Fin 4)) x.1
        have := c.toHomeomorphSourceTarget.secondCountableTopology
        exact (((IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal).codRestrict c.source
          (fun v : ↥(S x) => v.2)).secondCountableTopology
      refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := S)
        (fun x => (chartAt _ x.1).open_source.preimage continuous_subtype_val)
        (eq_univ_of_forall fun v => ?_)
      obtain ⟨x, hxt, hx⟩ := mem_iUnion₂.1 (ht v.2)
      exact mem_iUnion.2 ⟨⟨x, hxt⟩, hx⟩
    · rcases ((hVmem _).1 u.2).lt_or_eq with h | h
      · exact Canon.exists_halfSpace_chart_of_mem_manifoldInterior (hint u h)
      · exact (hbdry u h).imp fun e he => he.1
  let j : C(M, ↥V) := endSphereMap Φ hΦn
  have hj : IsEmbedding j := IsEmbedding.of_comp j.continuous continuous_subtype_val
    (hΦ.isEmbedding.comp (isEmbedding_prodMkLeft _))
  have hr : range j = Canon.manifoldBoundary 4 ↥V := by
    ext u
    constructor
    · rintro ⟨m, rfl⟩
      obtain ⟨e, he, h0⟩ := hbdry (j m) (hΦn _)
      exact (Canon.OpenPartialHomeomorph.mem_manifoldBoundary_iff e he).2
        (Canon.mem_manifoldBoundary_halfSpace_iff.2 h0)
    · intro hu
      rcases ((hVmem _).1 u.2).lt_or_eq with h | h
      · exact absurd (hint u h) hu
      · have hu1 : (u : Completion p) ∈ range Φ := by
          rw [hΦr]
          show (1 : ℝ) < _
          rw [h]
          norm_num
        obtain ⟨⟨m, t⟩, ht⟩ := hu1
        refine ⟨m, Subtype.ext ?_⟩
        obtain rfl : t = ⟨2, mem_Ioi.2 one_lt_two⟩ :=
          Subtype.ext ((hΦn _).symm.trans (ht ▸ h))
        exact ht
  exact ⟨inferInstance, inferInstance, hman, hj, hr⟩

include hf hflat hcone hp hs h2 in
/-- **The classes of the end that die in the completion are at most those that survive**: their
number divides that of the classes of the image. -/
theorem card_ker_endClass_dvd (T : E ≃ₜ E) (hT : ∀ a, T (T a) = a) (hfree : ∀ a, T a ≠ a)
    (hpT : ∀ a, p (T a) = p a) (hfib : ∀ a b, p a = p b → b = a ∨ b = T a)
    {M : Type} [TopologicalSpace M] [PathConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [Finite ((chainHomology 1).obj (TopCat.of M))]
    {Φ : C(M × ↥(Ioi (1 : ℝ)), Completion p)} (hΦ : IsOpenEmbedding Φ)
    (hΦn : ∀ a, ‖Completion.proj (Φ a)‖ = a.2)
    (hΦr : range Φ = Completion.proj ⁻¹' {x : EuclideanSpace ℝ (Fin 4) | 1 < ‖x‖}) :
    Nat.card ((chainHomology 1).map (TopCat.ofHom (Φ.comp ((ContinuousMap.id M).prodMk
        (ContinuousMap.const M ⟨2, mem_Ioi.2 one_lt_two⟩))))).hom.toAddMonoidHom.ker ∣
      Nat.card ((chainHomology 1).map (TopCat.ofHom (Φ.comp ((ContinuousMap.id M).prodMk
        (ContinuousMap.const M ⟨2, mem_Ioi.2 one_lt_two⟩))))).hom.toAddMonoidHom.range := by
  have : T2Space E := hp.t2Space
  have := Completion.t2Space (p := p)
  obtain ⟨_, _, hman, hj, hr⟩ := endFilling hf hflat hcone hp hs h2 hΦ hΦn hΦr
  obtain ⟨m₁, hm₁, hk₁⟩ :=
    exists_odd_zsmul_eq_zero_completion hf hflat hcone hp h2 hs T hT hfree hpT hfib 0
  obtain ⟨m₂, hm₂, hk₂⟩ :=
    exists_odd_zsmul_eq_zero_completion hf hflat hcone hp h2 hs T hT hfree hpT hfib 1
  have h := card_ker_dvd_card_range_of_filling hman hj hr hm₁
    (fun x => injective_map_preimage_closedBall hcone hp 1 (by rw [map_zsmul, hk₁, map_zero]))
    (m' := m₂) (fun h => by simp [h] at hm₂)
    (fun x => injective_map_preimage_closedBall hcone hp 2 (by rw [map_zsmul, hk₂, map_zero]))
  let incl : C(↥(Completion.proj ⁻¹' closedBall (0 : EuclideanSpace ℝ (Fin 4)) 2 :
      Set (Completion p)), Completion p) := ⟨Subtype.val, continuous_subtype_val⟩
  have hmap : ((chainHomology 1).map (TopCat.ofHom (Φ.comp ((ContinuousMap.id M).prodMk
      (ContinuousMap.const M ⟨2, mem_Ioi.2 one_lt_two⟩))))).hom.toAddMonoidHom =
      ((chainHomology 1).map (TopCat.ofHom incl)).hom.toAddMonoidHom.comp
        ((chainHomology 1).map (TopCat.ofHom (endSphereMap Φ hΦn))).hom.toAddMonoidHom := by
    rw [show TopCat.ofHom (Φ.comp ((ContinuousMap.id M).prodMk
      (ContinuousMap.const M ⟨2, mem_Ioi.2 one_lt_two⟩))) =
        TopCat.ofHom (endSphereMap Φ hΦn) ≫ TopCat.ofHom incl from rfl, Functor.map_comp]
    rfl
  have hinj : Function.Injective
      ((chainHomology 1).map (TopCat.ofHom incl)).hom.toAddMonoidHom :=
    injective_map_preimage_closedBall hcone hp 1
  rw [hmap, AddMonoidHom.range_comp]
  rw [Nat.card_congr (AddSubgroup.equivMapOfInjective _ _ hinj).symm.toEquiv]
  rwa [show (((chainHomology 1).map (TopCat.ofHom incl)).hom.toAddMonoidHom.comp
    ((chainHomology 1).map (TopCat.ofHom (endSphereMap Φ hΦn))).hom.toAddMonoidHom).ker =
      ((chainHomology 1).map (TopCat.ofHom (endSphereMap Φ hΦn))).hom.toAddMonoidHom.ker from
    AddSubgroup.ext fun x => ⟨fun hx => hinj ((AddMonoidHom.mem_ker.1 hx).trans (map_zero _).symm),
      fun hx => AddMonoidHom.mem_ker.2 (by
        rw [AddMonoidHom.comp_apply, AddMonoidHom.mem_ker.1 hx, map_zero])⟩]

include hf hflat hcone hp hs h2 in
/-- **A class of the end is nonzero in the completion.** -/
theorem exists_endClass_ne_zero (T : E ≃ₜ E) (hT : ∀ a, T (T a) = a) (hfree : ∀ a, T a ≠ a)
    (hpT : ∀ a, p (T a) = p a) (hfib : ∀ a b, p a = p b → b = a ∨ b = T a)
    {M : Type} [TopologicalSpace M] [PathConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (hM : Nontrivial ((chainHomology 1).obj (TopCat.of M)))
    {Φ : C(M × ↥(Ioi (1 : ℝ)), Completion p)} (hΦ : IsOpenEmbedding Φ)
    (hΦn : ∀ a, ‖Completion.proj (Φ a)‖ = a.2)
    (hΦr : range Φ = Completion.proj ⁻¹' {x : EuclideanSpace ℝ (Fin 4) | 1 < ‖x‖}) :
    ∃ a : (chainHomology 1).obj (TopCat.of M), ((chainHomology 1).map (TopCat.ofHom
      (Φ.comp ((ContinuousMap.id M).prodMk
        (ContinuousMap.const M ⟨2, mem_Ioi.2 one_lt_two⟩))))).hom a ≠ 0 := by
  have : T2Space E := hp.t2Space
  have := Completion.t2Space (p := p)
  obtain ⟨_, _, hman, hj, hr⟩ := endFilling hf hflat hcone hp hs h2 hΦ hΦn hΦr
  obtain ⟨m₁, hm₁, hk₁⟩ :=
    exists_odd_zsmul_eq_zero_completion hf hflat hcone hp h2 hs T hT hfree hpT hfib 0
  obtain ⟨m₂, hm₂, hk₂⟩ :=
    exists_odd_zsmul_eq_zero_completion hf hflat hcone hp h2 hs T hT hfree hpT hfib 1
  obtain ⟨a, ha⟩ := exists_homologyMap_ne_zero_of_filling hman hj hr hm₁
    (fun x => injective_map_preimage_closedBall hcone hp 1 (by rw [map_zsmul, hk₁, map_zero]))
    (m' := m₂) (fun h => by simp [h] at hm₂)
    (fun x => injective_map_preimage_closedBall hcone hp 2 (by rw [map_zsmul, hk₂, map_zero])) hM
  refine ⟨a, fun h => ha (injective_map_preimage_closedBall hcone hp 1 ?_)⟩
  rw [map_zero, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← Functor.map_comp]
  exact h

end CassonGordon

end
