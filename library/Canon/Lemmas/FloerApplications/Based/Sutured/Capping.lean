/-
Capped balanced diagrams as based diagrams.
-/
import Canon.Lemmas.FloerApplications.Based.HatComplex
import Canon.Lemmas.FloerAnalysis.MOV.AdmissibleIsotopy
import Canon.Lemmas.HeegaardFloer.MultiplicityPositive
import Canon.Lemmas.Sutured.CappedDiagram.ClassTransfer
import Canon.Lemmas.Sutured.CappedDiagram.Counts
import Canon.Lemmas.Sutured.Orientations.FramedTori

/-!
# Capped balanced diagrams as based diagrams

A balanced diagram with circles, capped off, is a based diagram with one basepoint.  It is
admissible when the balanced diagram is, data of the balanced diagram give analytic data on it,
and a property of a generic path for these gives one for the data of the balanced diagram.

## Main results

* `FarFloer.Based.cappedDiagram`: the based diagram.
* `FarFloer.Based.isAdmissible_cappedDiagram`: its admissibility.
* `FarFloer.Based.exists_cappedData`: its data.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer FloerAnalysis Sutured SymmetricProductSpace

noncomputable section

namespace FarFloer.Based

section Path

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J J' : ℝ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p}

/-- The discs of a path depend on the path over `[0, 1]` only. -/
theorem moduliSpace_congr (h : EqOn J J' (Icc 0 1)) (Tα Tβ : Set X) (x y : X)
    (φ : WhitneyClass Tα Tβ x y) :
    moduliSpace 𝓘(ℝ, E) J Tα Tβ x y φ = moduliSpace 𝓘(ℝ, E) J' Tα Tβ x y φ := by
  suffices H : ∀ {K K' : ℝ → ∀ p : X, TangentSpace 𝓘(ℝ, E) p →L[ℝ] TangentSpace 𝓘(ℝ, E) p},
      EqOn K K' (Icc 0 1) →
        moduliSpace 𝓘(ℝ, E) K Tα Tβ x y φ ⊆ moduliSpace 𝓘(ℝ, E) K' Tα Tβ x y φ from
    (H h).antisymm (H h.symm)
  intro K K' hK u ⟨hac, hW, hφ, hsm, heq⟩
  refine ⟨⟨fun s hs => hK hs ▸ hac.1 s hs, hac.2.congr fun a ha => ?_⟩, hW, hφ, hsm,
    fun z hz => ?_⟩
  · show _ = (⟨a.2.1, K a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)
    rw [hK ha.1]
  · rw [← hK (MultiplicityPositive.stripCoordinate_mem_Icc hz)]
    exact heq z hz

/-- The discs of a path modulo translation depend on the path over `[0, 1]` only. -/
theorem unparametrizedModuli_congr (h : EqOn J J' (Icc 0 1)) (Tα Tβ : Set X) (x y : X)
    (φ : WhitneyClass Tα Tβ x y) :
    unparametrizedModuli 𝓘(ℝ, E) J Tα Tβ x y φ =
      unparametrizedModuli 𝓘(ℝ, E) J' Tα Tβ x y φ := by
  unfold unparametrizedModuli
  rw [moduliSpace_congr h]

end Path

/-- The hat differential depends on the path over `[0, 1]` only. -/
theorem hatDifferential_congr (D : BasedDiagram)
    {J J' : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}
    (h : EqOn J J' (Icc 0 1)) : D.hatDifferential J = D.hatDifferential J' := by
  simp only [BasedDiagram.hatDifferential, hatFloerDifferential, diskCount,
    unparametrizedModuli_congr h]
  rfl

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {K : Set D.Surface} (C : D.Capping K)

/-- The capped surface of a balanced diagram with circles, as a based diagram with one
basepoint. -/
abbrev cappedDiagram (h : 0 < D.size) : BasedDiagram where
  genus := C.exists_isOfType.choose
  k := 1
  d := D.size
  d_pos := h
  Surface := C.Closed
  isOfType := C.exists_isOfType.choose_spec
  lower := C.lower
  upper := C.upper
  w := ![C.base]
  lower_isSmoothEmbedding := C.lower_isSmoothEmbedding
  upper_isSmoothEmbedding := C.upper_isSmoothEmbedding
  lower_disjoint := C.lower_disjoint
  upper_disjoint := C.upper_disjoint
  transverse := C.transverse
  w_injective := fun _ _ _ => Subsingleton.elim _ _
  w_notMem := fun _ => by rw [Matrix.cons_val_fin_one]; exact C.base_notMem_circles
  lower_component := fun p hp => ⟨0, by simpa using C.lower_component hp,
    fun m _ => Subsingleton.elim _ _⟩
  upper_component := fun p hp => ⟨0, by simpa using C.upper_component hp,
    fun m _ => Subsingleton.elim _ _⟩

/-- **The capped diagram of an admissible diagram is admissible.** -/
theorem isAdmissible_cappedDiagram [Nonempty D.Surface] (h : 0 < D.size)
    (hD : D.IsAdmissible) : (cappedDiagram C h).IsAdmissible := by
  classical
  intro ψ hψ hpos y hy
  have : T2Space D.Surface := D.t2Space_surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have : LocallyConnectedSpace C.Closed := ChartedSpace.locallyConnectedSpace ℂ C.Closed
  set A := Manifold3.circleSet D.lower with hAdef
  set B := Manifold3.circleSet D.upper with hBdef
  set T := A ∪ B with hTdef
  have hTs : T ⊆ C.map.source := union_subset (iUnion_subset C.lower_mem_source)
    (iUnion_subset C.upper_mem_source)
  have hTc : IsCompact T := (D.isCompact_iUnion_range D.isCurveFamily_lower).union
    (D.isCompact_iUnion_range D.isCurveFamily_upper)
  have hAi : Manifold3.circleSet C.lower = C.map '' A := by
    simp [hAdef, Manifold3.circleSet, BalancedDiagram.Capping.lower, range_comp, image_iUnion]
  have hBi : Manifold3.circleSet C.upper = C.map '' B := by
    simp [hBdef, Manifold3.circleSet, BalancedDiagram.Capping.upper, range_comp, image_iUnion]
  have hclosed : ∀ {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] {n : ℕ}
      {a : Fin n → Circle → X}, CurveFamily.IsCurveFamily a →
      IsClosed (Manifold3.circleSet a) := fun ha =>
    isClosed_iUnion_of_finite fun k => (isCompact_range (ha.continuous k)).isClosed
  have hsplit := isSplit_of_isPeriodicDomain (hclosed C.isCurveFamily_lower')
    (hclosed C.isCurveFamily_upper')
    (fun _ hp => MOV.exists_isCrossingChart_of_crosses C.isCurveFamily_lower'
      C.isCurveFamily_upper' C.transverse hp) hψ
  -- a point whose region leaves the domain has multiplicity zero
  have hbase : ψ C.base = 0 := hψ.2.1 _ ⟨0, by simp⟩
  have hzero : ∀ q ∈ C.map.source, q ∉ T →
      ¬ connectedComponentIn Tᶜ q ⊆ C.map.source → ψ (C.map q) = 0 := by
    intro q hq hqT hsub
    have hmem := C.isCapOff.subset_connectedComponentIn hTc hTs hq hqT hsub C.base_notMem
    have hU : univ \ (Manifold3.circleSet C.lower ∪ Manifold3.circleSet C.upper) =
        (C.map '' T)ᶜ := by rw [hAi, hBi, hTdef, image_union, compl_eq_univ_sdiff]
    rw [← hbase]
    refine (hψ.1 (C.map q) (hU ▸ fun hm => ?_) C.base (hU ▸ hmem)).symm
    obtain ⟨p, hp, he⟩ := hm
    exact hqT (C.map.injOn (hTs hp) hq he ▸ hp)
  -- so the domain comes from a periodic domain of the balanced diagram
  set φ : D.Surface → ℤ := C.map.source.indicator (ψ ∘ C.map) with hφdef
  have hφsplit : IsSplit A B φ := fun q => by
    by_cases hq : q ∈ C.map.source
    · obtain ⟨U, hU, hqU, f₁, f₂, hf₁, hf₂, hsum⟩ := hsplit (C.map q)
      have hiff : ∀ {V : Set D.Surface}, V ⊆ C.map.source → ∀ {z}, z ∈ C.map.source →
          (C.map z ∈ C.map '' V ↔ z ∈ V) := fun hV z hz =>
        ⟨fun ⟨p, hp, he⟩ => C.map.injOn (hV hp) hz he ▸ hp, mem_image_of_mem _⟩
      have hA : A ⊆ C.map.source := subset_union_left.trans hTs
      have hB : B ⊆ C.map.source := subset_union_right.trans hTs
      refine ⟨C.map.source ∩ C.map ⁻¹' U,
        C.map.continuousOn.isOpen_inter_preimage C.map.open_source hU, ⟨hq, hqU⟩,
        f₁ ∘ C.map, f₂ ∘ C.map, ?_, ?_, fun z hz => ?_⟩
      · exact hf₁.comp (C.map.continuousOn.mono fun z hz => hz.1.1) fun z hz =>
          ⟨hz.1.2, fun h' => hz.2 ((hiff hA hz.1.1).1 (hAi ▸ h'))⟩
      · exact hf₂.comp (C.map.continuousOn.mono fun z hz => hz.1.1) fun z hz =>
          ⟨hz.1.2, fun h' => hz.2 ((hiff hB hz.1.1).1 (hBi ▸ h'))⟩
      · rw [hφdef, indicator_of_mem hz.1.1]
        exact hsum _ ⟨hz.1.2, fun h' => hz.2 (h'.imp (fun h'' => (hiff hA hz.1.1).1 (hAi ▸ h''))
          fun h'' => (hiff hB hz.1.1).1 (hBi ▸ h''))⟩
    · have hqT : q ∈ Tᶜ := fun hm => hq (hTs hm)
      refine ⟨connectedComponentIn Tᶜ q, hTc.isClosed.isOpen_compl.connectedComponentIn,
        mem_connectedComponentIn hqT, 0, 0, continuousOn_const, continuousOn_const,
        fun z hz => ?_⟩
      by_cases hzs : z ∈ C.map.source
      · rw [hφdef, indicator_of_mem hzs]
        refine (hzero z hzs (connectedComponentIn_subset _ _ hz.1) fun hsub => hq ?_).trans
          (add_zero 0).symm
        rw [← connectedComponentIn_eq hz.1] at hsub
        exact hsub (mem_connectedComponentIn hqT)
      · rw [hφdef, indicator_of_notMem hzs]
        exact (add_zero 0).symm
  have hout : ∀ q ∈ D.outerRegions, φ q = 0 := fun q hq => by
    by_cases hqs : q ∈ C.map.source
    · rw [hφdef, indicator_of_mem hqs]
      obtain ⟨r, hr, hrq⟩ := C.exists_notMem_source_of_mem_outerRegions hq
      rw [← BalancedDiagram.circleSet_union_eq (D := D)] at hrq
      refine hzero q hqs hq.1 fun hsub => hr ?_
      exact hsub (connectedComponentIn_eq hrq ▸
        mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨q, hrq⟩))
    · rw [hφdef, indicator_of_notMem hqs]
  have hφ := hD φ (isPeriodicDomain_of_isSplit hφsplit hout) fun q hq => by
    by_cases hqs : q ∈ C.map.source
    · rw [hφdef, indicator_of_mem hqs]
      refine hpos _ ⟨trivial, ?_⟩
      show C.map q ∉ Manifold3.circleSet C.lower ∪ Manifold3.circleSet C.upper
      rw [hAi, hBi, ← image_union]
      rintro ⟨p, hp, he⟩
      exact hq.2 (C.map.injOn (hTs hp) hqs he ▸ hp)
    · rw [hφdef, indicator_of_notMem hqs]
  by_cases hyt : y ∈ C.map.target
  · have hys := C.map.map_target hyt
    have h0 := hφ (C.map.symm y) ⟨trivial, fun hm => hy.2 ?_⟩
    · rwa [hφdef, indicator_of_mem hys, Function.comp_apply, C.map.right_inv hyt] at h0
    · show y ∈ Manifold3.circleSet C.lower ∪ Manifold3.circleSet C.upper
      rw [hAi, hBi, ← image_union]
      exact ⟨_, hm, C.map.right_inv hyt⟩
  · rw [← hbase]
    refine hψ.1 C.base ⟨trivial, C.base_notMem_circles⟩ y ?_
    refine C.isCapOff.isConnected_compl.isPreconnected.subset_connectedComponentIn C.base_notMem
      ?_ hyt
    refine fun z hz => ⟨trivial, fun hm => hz ?_⟩
    replace hm : z ∈ C.map '' T := by rwa [hTdef, image_union, ← hAi, ← hBi]
    obtain ⟨p, hp, rfl⟩ := hm
    exact C.map.map_source (hTs hp)

variable [Nonempty D.Surface] {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
  (hK : IsCompact K) (hVK : ∀ x : D.SymProduct, (∃ a ∈ points x, a ∉ K) → x ∈ T.nearDiagonal)

include hK hVK in
/-- **Data of a balanced diagram on its capped diagram.**  They are the complex structure at the
tuples with a point outside the image of the diagram, and a property of a generic path for these
gives one of a generic path for the data of the balanced diagram. -/
theorem exists_cappedData (h : 0 < D.size) :
    ∃ A : AnalyticData (cappedDiagram C h),
      (∀ J : T.Path, A.IsPath (C.pushPath J.1)) ∧
      (∀ s, (∃ a ∈ points s, a ∉ C.map.target) → s ∈ A.nearDiagonal) ∧
        ∀ (Q : (ℝ → ∀ x : SymmetricProductSpace C.Closed D.size,
            TangentSpace 𝓘(ℝ, Fin D.size → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.size → ℂ) x) →
              Prop) (P : T.Path → Prop), A.HoldsForGenericPath Q →
          (∀ (J : T.Path) J', EqOn J' (C.pushPath J.1) (Icc 0 1) → Q J' → P J) →
            T.HoldsForGenericPath P := by
  obtain ⟨g', hgg, J', hJ'⟩ := C.isNearlySymmetric_capped hK T.exists_isNearlySymmetric.choose_spec
    hVK T.disjoint_closure
  exact ⟨⟨⟨C.marked T.marked, C.nearDiagonal T.nearDiagonal, g', hJ'.1,
      C.meetsEveryRegion_marked T.meetsEveryRegion⟩, C.disjoint_closure_nearDiagonal hVK
        T.disjoint_closure, fun m => by fin_cases m; exact mem_insert _ _⟩,
    fun J => C.isNearlySymmetricPathFor_pushPath hK hVK hgg J.2.1.1,
    fun s ⟨a, ha, hat⟩ => Or.inr fun h => hat <| by
      obtain ⟨b, hb, rfl⟩ := h a ha
      exact C.map.map_source (C.subset_source hb),
    fun Q P hQ hP => C.holdsForGenericPath hK hVK hgg hQ hP⟩

end FarFloer.Based
