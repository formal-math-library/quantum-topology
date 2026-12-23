/-
Smooth fields along a holomorphic curve with boundary that span the tangent spaces.
-/
import Canon.Lemmas.BareCurves.Linear.Curve
import Canon.Lemmas.FloerAnalysis.CPT.Ambient
import Canon.Lemmas.FurtherProofs.SkeinCount.NormalSpaces
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Fields along a curve that are tangent to the threefold at the boundary

Let `u` be a holomorphic curve with boundary on a totally real threefold.  Each tangent vector along
`u`, at the boundary each tangent vector of the threefold, is the value of a smooth field along `u`
which is tangent to the threefold along the whole boundary.  If the curve is compact, then finitely
many of these fields span all tangent spaces over the complex numbers.  The same is true for all
smooth families of subspaces at the boundary that span the tangent spaces.

## Main definitions

* `BareCurves.IsBoundaryBundle`: smooth families of subspaces at the boundary.
* `BareCurves.SpansAlong`: those that span the tangent spaces over the complex numbers.
* `BareCurves.IsComplexField`: fields of complex structures for which the threefold is totally real.

## Main results

* `BareCurves.IsBoundaryBundle.exists_isSmoothAlong_eq`: fields with a given value.
* `BareCurves.SpansAlong.exists_spanning_fields`: finitely many fields span the tangent spaces.
* `BareCurves.exists_chartField_eq_threefoldDeriv`: fields that are tangent to the threefold.
* `BareCurves.exists_isSmoothAlong_eq`, `BareCurves.exists_field_eq`: such fields with a given
  value.
-/

open Set SkeinCount Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The field with the constant coordinates `v` in the chart `c`. -/
def chartField (c : OpenPartialHomeomorph X E) (v : E) (x : X) : E :=
  mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm c.target (c x) v

/-- The fields with constant coordinates are smooth along smooth maps. -/
theorem contMDiffAt_chartField {F H N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {K : ModelWithCorners ℝ F H} [TopologicalSpace N] [ChartedSpace H N]
    {c : OpenPartialHomeomorph X E} (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) (v : E)
    {g : N → X} {p : N} (hg : ContMDiffAt K 𝓘(ℝ, E) ∞ g p) (hp : g p ∈ c.source) :
    ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨g q, chartField (E := E) c v (g q)⟩ : TangentBundle 𝓘(ℝ, E) X)) p := by
  have h1 := (contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffOn_tangentMapWithin (m := ∞)
    (by simp) c.open_target.uniqueMDiffOn
  have h2 : ContMDiffAt K 𝓘(ℝ, E).tangent ∞
      (fun q => (⟨c (g q), v⟩ : TangentBundle 𝓘(ℝ, E) E)) p :=
    Bundle.contMDiffAt_totalSpace.2 ⟨(contMDiffAt_of_mem_maximalAtlas hc hp).comp p hg,
      (contMDiffAt_const (c := v)).congr_of_eventuallyEq (.of_forall fun q =>
        congrArg Prod.snd (trivializationAt_model_space_apply
          (⟨c (g q), v⟩ : TangentBundle 𝓘(ℝ, E) E) _))⟩
  have h3 := (h1.contMDiffAt (x := ⟨c (g p), v⟩) ((c.open_target.preimage
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E)))).mem_nhds (c.map_source hp))).comp p h2
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp)] with q hq
  exact congrArg (fun x => (⟨x, chartField (E := E) c v (g q)⟩ : TangentBundle 𝓘(ℝ, E) X))
    (c.left_inv hq).symm

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The fields with constant coordinates take all values. -/
theorem exists_chartField_eq {c : OpenPartialHomeomorph X E}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X) {x : X} (hx : x ∈ c.source) (e : E) :
    ∃ v, chartField c v x = e := by
  obtain ⟨v, hv⟩ := (FloerAnalysis.mdifferentiable_of_mem_maximalAtlas hc).symm.mfderiv_surjective
    (c.map_source hx) e
  exact ⟨v, (congrArg (fun T : E →L[ℝ] E => T v) (mfderivWithin_of_mem_nhds
    (c.open_target.mem_nhds (c.map_source hx)))).trans hv⟩

section Boundary

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- The sets `R p` of tangent vectors along `u` at the boundary are subspaces, and each of their
vectors is the value of a field with constant coordinates and values in `R`. -/
structure IsBoundaryBundle (R : S → Set E) (u : S → X) : Prop where
  exists_submodule : ∀ p ∈ (𝓡∂ 2).boundary S, ∃ V : Submodule ℝ E, V = R p
  exists_chartField : ∀ p₀ ∈ (𝓡∂ 2).boundary S, ∀ e ∈ R p₀,
    ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X, u p₀ ∈ c.source ∧ ∃ v, chartField c v (u p₀) = e ∧
      ∀ᶠ p in 𝓝 p₀, p ∈ (𝓡∂ 2).boundary S → chartField c v (u p) ∈ R p

/-- The smooth map `u` with the smooth field `I` of complex structures along it: the subspaces `R`
at the boundary span the tangent spaces over the complex numbers. -/
structure SpansAlong (I : S → E →L[ℝ] E) (R : S → Set E) (u : S → X) : Prop
    extends IsBoundaryBundle R u where
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u
  isSmoothAlong : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => I p (w p)
  apply_apply : ∀ p e, I p (I p e) = -e
  exists_add_eq : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ e, ∃ v ∈ R p, ∃ w ∈ R p, v + I p w = e

variable {R : S → Set E} {u : S → X} [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- Each tangent vector along a map of a surface, at the boundary each one of the bundle, is the
value of a smooth field with values in the bundle along the boundary. -/
theorem IsBoundaryBundle.exists_isSmoothAlong_eq (hR : IsBoundaryBundle R u)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) {p₀ : S} {e : E}
    (he : p₀ ∈ (𝓡∂ 2).boundary S → e ∈ R p₀) :
    ∃ w, IsSmoothAlong u w ∧ w p₀ = e ∧ ∀ p ∈ (𝓡∂ 2).boundary S, w p ∈ R p := by
  obtain ⟨c, hc, hp₀, v, hv, hvR⟩ : ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X,
      u p₀ ∈ c.source ∧ ∃ v, chartField c v (u p₀) = e ∧
        ∀ᶠ p in 𝓝 p₀, p ∈ (𝓡∂ 2).boundary S → chartField c v (u p) ∈ R p := by
    by_cases hp₀ : p₀ ∈ (𝓡∂ 2).boundary S
    · exact hR.exists_chartField p₀ hp₀ e (he hp₀)
    · have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, E)) (n := ∞) (u p₀)
      obtain ⟨v, hv⟩ := exists_chartField_eq hc (mem_chart_source E (u p₀)) e
      refine ⟨_, hc, mem_chart_source E (u p₀), v, hv, ?_⟩
      filter_upwards [((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isOpen_compl.mem_nhds hp₀]
        with p hp hpb
      exact absurd hpb hp
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡∂ 2) p₀).mem_iff.1
    (inter_mem (hu.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hp₀)) hvR)
  refine ⟨fun p => χ p • chartField c v (u p), fun p => ?_, ?_, fun p hp => ?_⟩
  · by_cases hp : p ∈ tsupport χ
    · have h := Bundle.contMDiffAt_totalSpace.1
        (contMDiffAt_chartField hc v hu.contMDiffAt (hχ hp).1)
      exact Bundle.contMDiffAt_totalSpace.2 ⟨h.1, (χ.contMDiffAt.smul h.2).congr_of_eventuallyEq
        (.of_forall fun q => map_smul (tangentCoordChange 𝓘(ℝ, E) (u q) (u p) (u q)) _ _)⟩
    · refine (contMDiff_field_zero hu p).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp] with q hq
      exact congrArg (fun e => (⟨u q, e⟩ : TangentBundle 𝓘(ℝ, E) X))
        ((congrArg (· • chartField c v (u q)) hq).trans (zero_smul ℝ _))
  · exact (congrArg (· • chartField c v (u p₀)) χ.eq_one).trans ((one_smul ℝ _).trans hv)
  · obtain ⟨V, hV⟩ := hR.exists_submodule p hp
    refine hV.le (show χ p • chartField c v (u p) ∈ V from ?_)
    by_cases h : χ p = 0
    · rw [h, zero_smul]
      exact V.zero_mem
    · exact V.smul_mem _ (hV.ge ((hχ (subset_tsupport _ h)).2 hp))

/-- Finitely many smooth fields with values in the bundle along the boundary span the tangent spaces
along the map over the complex numbers. -/
theorem SpansAlong.exists_spanning_fields [CompactSpace S] [FiniteDimensional ℝ E]
    {I : S → E →L[ℝ] E} (hu : SpansAlong I R u) :
    ∃ (n : ℕ) (s : Fin n → S → E), (∀ k, IsSmoothAlong u (s k)) ∧
      (∀ k, ∀ p ∈ (𝓡∂ 2).boundary S, s k p ∈ R p) ∧
      ∀ p, ∀ φ : E →L[ℝ] ℝ, (∀ k, φ (s k p) = 0 ∧ φ (I p (s k p)) = 0) → φ = 0 := by
  let G : Set (S → E) := {s | IsSmoothAlong u s ∧ ∀ p ∈ (𝓡∂ 2).boundary S, s p ∈ R p}
  have hspan (p₀ : S) : Submodule.span ℝ
      {e | ∃ s ∈ G, s p₀ = e ∨ I p₀ (s p₀) = e} = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun e => ?_
    by_cases hp₀ : p₀ ∈ (𝓡∂ 2).boundary S
    · obtain ⟨v, hv, w, hw, rfl⟩ := hu.exists_add_eq p₀ hp₀ e
      obtain ⟨s, hs, hsv, hsb⟩ := hu.exists_isSmoothAlong_eq hu.contMDiff fun _ => hv
      obtain ⟨t, ht, htw, htb⟩ := hu.exists_isSmoothAlong_eq hu.contMDiff fun _ => hw
      exact Submodule.add_mem _ (Submodule.subset_span ⟨s, ⟨hs, hsb⟩, .inl hsv⟩)
        (Submodule.subset_span ⟨t, ⟨ht, htb⟩, .inr (congrArg (I p₀) htw)⟩)
    · obtain ⟨s, hs, hsp, hsb⟩ := hu.exists_isSmoothAlong_eq hu.contMDiff (e := e)
        fun h => absurd h hp₀
      exact Submodule.subset_span ⟨s, ⟨hs, hsb⟩, .inl hsp⟩
  have hloc (p₀ : S) : ∃ F ⊆ G, F.Finite ∧ ∀ᶠ p in 𝓝 p₀, ∀ φ : E →L[ℝ] ℝ,
      (∀ s ∈ F, φ (s p) = 0 ∧ φ (I p (s p)) = 0) → φ = 0 := by
    obtain ⟨b, hbV, hb, hli⟩ := exists_linearIndependent ℝ
      {e | ∃ s ∈ G, s p₀ = e ∨ I p₀ (s p₀) = e}
    have hw (x : b) : ∃ s ∈ G, ∃ w : S → E, IsSmoothAlong u w ∧ w p₀ = x ∧ ∀ p, ∀ φ : E →L[ℝ] ℝ,
        φ (s p) = 0 ∧ φ (I p (s p)) = 0 → φ (w p) = 0 := by
      obtain ⟨s, hs, h | h⟩ := hbV x.2
      exacts [⟨s, hs, s, hs.1, h, fun _ _ h => h.1⟩,
        ⟨s, hs, _, hu.isSmoothAlong s hs.1, h, fun _ _ h => h.2⟩]
    choose s hs w hw hwp hφ using hw
    have := hli.setFinite.fintype
    refine ⟨range s, range_subset_iff.2 hs, finite_range s, ?_⟩
    have h1 : ContinuousAt (fun p (x : b) => tangentCoordChange 𝓘(ℝ, E) (u p) (u p₀) (u p) (w x p))
        p₀ := continuousAt_pi.2 fun x => (contMDiff_field_iff.1 (hw x) p₀).2.continuousAt
    have h2 : (fun x => tangentCoordChange 𝓘(ℝ, E) (u p₀) (u p₀) (u p₀) (w x p₀)) =
        ((↑) : b → E) := funext fun x =>
      (tangentCoordChange_self (mem_extChartAt_source (u p₀))).trans (hwp x)
    filter_upwards [h1.preimage_mem_nhds (isOpen_setOfPred_linearIndependent.mem_nhds
      (show LinearIndependent ℝ _ from h2 ▸ hli))] with p hp φ h
    have h3 : LinearIndependent ℝ fun x => w x p := LinearIndependent.of_comp
      (tangentCoordChange 𝓘(ℝ, E) (u p) (u p₀) (u p)).toLinearMap hp
    have h4 := h3.span_eq_top_of_card_eq_finrank' (by
      rw [Module.finrank_eq_card_basis (Module.Basis.mk hli (by simp [hb, hspan]))])
    exact ContinuousLinearMap.coe_injective (LinearMap.ext_on_range h4 fun x =>
      hφ x p φ (h _ (mem_range_self x)))
  obtain ⟨F, hFG, hF, h⟩ := isCompact_univ.induction_on (p := fun K : Set S => ∃ F ⊆ G, F.Finite ∧
      ∀ p ∈ K, ∀ φ : E →L[ℝ] ℝ,
        (∀ s ∈ F, φ (s p) = 0 ∧ φ (I p (s p)) = 0) → φ = 0)
    ⟨∅, empty_subset _, finite_empty, fun _ h => absurd h (notMem_empty _)⟩
    (fun _ _ hKL ⟨F, hFG, hF, h⟩ => ⟨F, hFG, hF, fun p hp => h p (hKL hp)⟩)
    (fun _ _ ⟨F, hFG, hF, h⟩ ⟨F', hFG', hF', h'⟩ => ⟨F ∪ F', union_subset hFG hFG', hF.union hF',
      fun p hp φ hφ => hp.elim (fun hp => h p hp φ fun s hs => hφ s (.inl hs))
        fun hp => h' p hp φ fun s hs => hφ s (.inr hs)⟩)
    (fun p₀ _ => by
      obtain ⟨F, hFG, hF, h⟩ := hloc p₀
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, F, hFG, hF, fun p hp => hp⟩)
  obtain ⟨n, s, -, rfl⟩ := hF.fin_param
  exact ⟨n, s, fun k => (hFG (mem_range_self k)).1, fun k => (hFG (mem_range_self k)).2,
    fun p φ hφ => h p (mem_univ p) φ (forall_mem_range.2 hφ)⟩

end Boundary

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {i : M → X}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The tangent vectors of an immersed threefold have constant coordinates in a chart. -/
theorem threefoldDeriv_eq_chartField {m₀ m : M}
    (h : Manifold.IsImmersionAt (𝓡 3) 𝓘(ℝ, E) ∞ i m₀) (hm : m ∈ h.domChart.source)
    (w : EuclideanSpace ℝ (Fin 3)) :
    threefoldDeriv i m w = chartField h.codChart
      (h.equiv (mfderiv (𝓡 3) (𝓡 3) h.domChart m w, 0)) (i m) := by
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := h.equiv.toContinuousLinearMap.comp (.inl ℝ _ _)
  have h1 (m) (hm : m ∈ h.domChart.source) : h.codChart (i m) = L (h.domChart m) := by
    have h2 := h.writtenInCharts (show h.domChart m ∈ (h.domChart.extend (𝓡 3)).target by
      simpa using h.domChart.map_source hm)
    simp only [comp_apply, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, id_eq, h.domChart.left_inv hm] at h2
    exact h2
  have h2 : i =ᶠ[𝓝 m] h.codChart.symm ∘ L ∘ h.domChart := by
    filter_upwards [h.domChart.open_source.mem_nhds hm] with m' hm'
    rw [comp_apply, comp_apply, ← h1 m' hm', h.codChart.left_inv
      (h.source_subset_preimage_source hm')]
  have h3 : h.codChart (i m) ∈ h.codChart.target :=
    h.codChart.map_source (h.source_subset_preimage_source hm)
  have h4 : HasMFDerivAt (𝓡 3) (𝓡 3) h.domChart m (mfderiv (𝓡 3) (𝓡 3) h.domChart m) :=
    ((contMDiffAt_of_mem_maximalAtlas h.domChart_mem_maximalAtlas hm).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h5 : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) h.codChart.symm (L (h.domChart m))
      (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) h.codChart.symm h.codChart.target (h.codChart (i m))) := by
    rw [← h1 m hm]
    exact (((contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas).mdifferentiableOn
      (by simp) _ h3).hasMFDerivWithinAt).hasMFDerivAt (h.codChart.open_target.mem_nhds h3)
  have h6 := (h5.comp m (L.hasMFDerivAt.comp m h4)).congr_of_eventuallyEq h2
  exact congrArg (fun T : EuclideanSpace ℝ (Fin 3) →L[ℝ] E => T w) h6.mfderiv

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The tangent vectors of an embedded threefold are values of fields with constant coordinates that
are tangent to it. -/
theorem exists_chartField_eq_threefoldDeriv (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (m₀ : M) (v : EuclideanSpace ℝ (Fin 3)) :
    ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X, ∃ v₀ : E, ∃ U ∈ 𝓝 (i m₀), U ⊆ c.source ∧
      chartField c v₀ (i m₀) = threefoldDeriv i m₀ v ∧
        ∀ m, i m ∈ U → ∃ w, chartField c v₀ (i m) = threefoldDeriv i m w := by
  let h := hi.isImmersion.isImmersionAt m₀
  obtain ⟨O, hO, hOφ⟩ := hi.isEmbedding.isInducing.isOpen_iff.1 h.domChart.open_source
  have hm₀O : i m₀ ∈ O := hOφ.ge h.mem_domChart_source
  refine ⟨h.codChart, h.codChart_mem_maximalAtlas,
    h.equiv (mfderiv (𝓡 3) (𝓡 3) h.domChart m₀ v, 0), h.codChart.source ∩ O,
    inter_mem (h.codChart.open_source.mem_nhds h.mem_codChart_source) (hO.mem_nhds hm₀O),
    inter_subset_left, (threefoldDeriv_eq_chartField h h.mem_domChart_source v).symm,
    fun m hm => ?_⟩
  obtain ⟨w, hw⟩ := (FloerAnalysis.mdifferentiable_of_mem_maximalAtlas
    h.domChart_mem_maximalAtlas).mfderiv_surjective (hOφ.le hm.2)
      (mfderiv (𝓡 3) (𝓡 3) h.domChart m₀ v)
  exact ⟨w, ((threefoldDeriv_eq_chartField h (hOφ.le hm.2) w).trans
    (congrArg (fun v => chartField h.codChart (h.equiv (v, 0)) (i m)) hw)).symm⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {u : S → X}

/-- The square of the almost complex structure is minus the identity. -/
theorem structureAt_structureAt (hJ : IsAlmostComplexStructure J) (x : X) (e : E) :
    structureAt J x (structureAt J x e) = -e :=
  congrArg (fun T : E →L[ℝ] E => T e) (hJ.comp_self x)

/-- The almost complex structure carries smooth fields along a curve to smooth fields. -/
theorem isSmoothAlong_structureAt (hu : IsBorderedCurve J i u) {w : S → E}
    (hw : IsSmoothAlong u w) : IsSmoothAlong u fun p => structureAt J (u p) (w p) :=
  (hu.isAlmostComplexStructure.contMDiff.comp hu.contMDiff).clm_bundle_apply hw

/-- The map `u` to a manifold of dimension six has its boundary on the embedded threefold `i`, which
is totally real there for the smooth field `I` of complex structures along `u`. -/
structure IsComplexField (I : S → E →L[ℝ] E) (i : M → X) (u : S → X) : Prop where
  finrank_eq : Module.finrank ℝ E = 6
  isSmoothEmbedding : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i
  contMDiff : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u
  mapsTo : MapsTo u ((𝓡∂ 2).boundary S) (range i)
  isSmoothAlong : ∀ w, IsSmoothAlong u w → IsSmoothAlong u fun p => I p (w p)
  apply_apply : ∀ p e, I p (I p e) = -e
  isTotallyReal : ∀ p ∈ (𝓡∂ 2).boundary S, ∀ m, i m = u p → ∀ v w,
    threefoldDeriv (E := E) i m v = I p (threefoldDeriv i m w) → v = 0

/-- The complex structures of the tangent spaces along a curve. -/
theorem IsBorderedCurve.isComplexField (hu : IsBorderedCurve J i u) :
    IsComplexField (fun p => structureAt J (u p)) i u where
  __ := hu
  isSmoothAlong _ := isSmoothAlong_structureAt hu
  apply_apply _ := structureAt_structureAt hu.isAlmostComplexStructure _
  isTotallyReal _ _ m hm := hm ▸ hu.isTotallyReal m

variable {I : S → E →L[ℝ] E}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The tangent vectors of a totally real threefold span the tangent space over the complex
numbers. -/
theorem exists_add_apply_eq [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = 6) {T : E →L[ℝ] E}
    (hT : ∀ e, T (T e) = -e) {m : M}
    (h : ∀ v w, threefoldDeriv (E := E) i m v = T (threefoldDeriv i m w) → v = 0) (e : E) :
    ∃ v w, threefoldDeriv i m v + T (threefoldDeriv i m w) = e := by
  let Φ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ] E :=
    (threefoldDeriv i m).coprod (T.comp (threefoldDeriv i m))
  have hΦ : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun ⟨v, w⟩ h1 => by
    have h2 : threefoldDeriv i m v + T (threefoldDeriv i m w) = 0 := h1
    obtain rfl := h v (-w) (by
      rw [map_neg, map_neg]
      exact eq_neg_of_add_eq_zero_left h2)
    rw [map_zero, zero_add] at h2
    have h3 := congrArg T h2
    rw [hT, map_zero, neg_eq_zero] at h3
    rw [h w 0 (by rw [h3, map_zero, map_zero]), Prod.mk_zero_zero]
  obtain ⟨⟨v, w⟩, h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [hE]) (f := Φ.toLinearMap)).1 hΦ e
  exact ⟨v, w, h⟩

/-- The tangent vectors of the threefold span the tangent spaces over the complex numbers. -/
theorem IsBorderedCurve.exists_add_structureAt_eq [FiniteDimensional ℝ E]
    (hu : IsBorderedCurve J i u) (m : M) (e : E) :
    ∃ v w, threefoldDeriv i m v + structureAt J (i m) (threefoldDeriv i m w) = e :=
  exists_add_apply_eq hu.finrank_eq (structureAt_structureAt hu.isAlmostComplexStructure _)
    (hu.isTotallyReal m) e

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The tangent spaces of the threefold, at the boundary of a surface. -/
theorem isBoundaryBundle_threefold (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hu : Continuous u) (hb : MapsTo u ((𝓡∂ 2).boundary S) (range i)) :
    IsBoundaryBundle (fun p => {e : E | ∃ m, i m = u p ∧ ∃ v, e = threefoldDeriv i m v}) u where
  exists_submodule p hp := by
    obtain ⟨m, hm⟩ := hb hp
    refine ⟨LinearMap.range (threefoldDeriv (E := E) i m).toLinearMap, ext fun e =>
      ⟨fun ⟨v, hv⟩ => ⟨m, hm, v, hv.symm⟩, ?_⟩⟩
    rintro ⟨m', hm', v, rfl⟩
    obtain rfl := hi.isEmbedding.injective (hm'.trans hm.symm)
    exact ⟨v, rfl⟩
  exists_chartField := by
    rintro p₀ - _ ⟨m₀, hm₀, v, rfl⟩
    obtain ⟨c, hc, v₀, U, hU, hUc, hv₀, hUb⟩ := exists_chartField_eq_threefoldDeriv hi m₀ v
    rw [hm₀] at hU hv₀
    refine ⟨c, hc, hUc (mem_of_mem_nhds hU), v₀, hv₀, ?_⟩
    filter_upwards [hu.continuousAt.preimage_mem_nhds hU] with p hp hpb
    obtain ⟨m, hm⟩ := hb hpb
    obtain ⟨w, hw⟩ := hUb m (hm ▸ hp)
    exact ⟨m, hm, w, hm ▸ hw⟩

/-- A totally real threefold spans the tangent spaces along a map over the complex numbers. -/
theorem IsComplexField.spansAlong [FiniteDimensional ℝ E] (hu : IsComplexField I i u) :
    SpansAlong I (fun p => {e : E | ∃ m, i m = u p ∧ ∃ v, e = threefoldDeriv i m v}) u where
  __ := hu
  __ := isBoundaryBundle_threefold hu.isSmoothEmbedding hu.contMDiff.continuous hu.mapsTo
  exists_add_eq p hp e := by
    obtain ⟨m, hm⟩ := hu.mapsTo hp
    obtain ⟨v, w, h⟩ := exists_add_apply_eq hu.finrank_eq (hu.apply_apply p)
      (hu.isTotallyReal p hp m hm) e
    exact ⟨_, ⟨m, hm, v, rfl⟩, _, ⟨m, hm, w, rfl⟩, h⟩

variable [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- Each tangent vector along a map of a surface with boundary on the threefold, at the boundary
each one of the threefold, is the value of a smooth field which is tangent to the threefold along
the boundary. -/
theorem exists_isSmoothAlong_eq (hi : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, E) ∞ i)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u) (hb : MapsTo u ((𝓡∂ 2).boundary S) (range i)) {p₀ : S}
    {e : E}
    (he : p₀ ∈ (𝓡∂ 2).boundary S → ∃ m, i m = u p₀ ∧ ∃ v, e = threefoldDeriv i m v) :
    ∃ w, IsSmoothAlong u w ∧ w p₀ = e ∧
      ∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧ ∃ v, w p = threefoldDeriv i m v :=
  (isBoundaryBundle_threefold hi hu.continuous hb).exists_isSmoothAlong_eq hu he

/-- Each tangent vector along the curve, at the boundary each one of the threefold, is the value of
a smooth field which is tangent to the threefold along the boundary. -/
theorem exists_field_eq (hu : IsBorderedCurve J i u) {p₀ : S} {e : E}
    (he : p₀ ∈ (𝓡∂ 2).boundary S → ∃ m, i m = u p₀ ∧ ∃ v, e = threefoldDeriv i m v) :
    ∃ w, IsSmoothAlong u w ∧ w p₀ = e ∧
      ∀ p ∈ (𝓡∂ 2).boundary S, ∃ m, i m = u p ∧ ∃ v, w p = threefoldDeriv i m v :=
  exists_isSmoothAlong_eq hu.isSmoothEmbedding hu.contMDiff hu.mapsTo he

end BareCurves
