/-
Taming is open in the space of paths, which is a Baire space.
-/
import Canon.FloerAnalysis.Diagram
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Canon.Lemmas.FloerAnalysis.EN.Taming
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Complete

/-!
# The space of nearly symmetric paths

A smooth path acts on tangent vectors continuously in the path, the parameter and the vector, so
on the symmetric product of a compact surface the taming condition off `V` is open among the
paths of almost complex structures that are the complex structure on `V`.  These form a Baire
space, hence so do the nearly symmetric paths, and properties that hold for generic paths can be
intersected.

## Main results

* `FloerAnalysis.eventually_isNearlySymmetricPathFor`: taming is open.
* `FloerAnalysis.baireSpace_isNearlySymmetricPathFor`: the Baire property; `_of_isCompact`
  replaces compactness of the surface by compactness of the complement of `V`.
* `FloerAnalysis.firstCountableTopology_isNearlySymmetricPathFor`: first countability.
* `FloerAnalysis.NearlySymmetricData.holdsForGenericPath_forall`: countably many generic
  properties hold at once.
* `FloerAnalysis.NearlySymmetricData.holdsForGenericPath_of_forall_dense`: open dense sets give
  a generic property.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer HeegaardFloer.PathCoefficients

namespace FloerAnalysis

namespace PathSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The derivatives of the coefficients depend continuously on the smooth path, the parameter and
the point. -/
theorem continuousOn_coeffDeriv_family [FiniteDimensional ℝ E] {Q : Set (Family E X)}
    (hQ : ∀ J ∈ Q, ∀ x, ContDiffOn ℝ ∞ (coefficients J x) (chartDomain E x)) (x₀ : X) (k : ℕ) :
    ContinuousOn (fun a : Q × (ℝ × E) => coeffDeriv a.1.1 x₀ k a.2)
      (univ ×ˢ chartDomain E x₀) := by
  rintro ⟨J₀, q₀⟩ ⟨-, hq⟩
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨ρ, hρ, hρT⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((isOpen_extChartAt_target x₀).mem_nhds hq.2)
  set L : Set (ℝ × E) := Icc (0 : ℝ) 1 ×ˢ Metric.closedBall q₀.2 ρ with hL
  have hLs : L ⊆ chartDomain E x₀ := prod_mono Subset.rfl hρT
  have hu := tendsto_nhds_iff.1 (continuous_subtype_val.continuousAt (x := J₀)) x₀ k L
    (isCompact_Icc.prod (isCompact_closedBall _ _)) hLs
  have h0 : Tendsto (fun a : Q × (ℝ × E) => coeffDeriv J₀.1 x₀ k a.2)
      (𝓝[univ ×ˢ chartDomain E x₀] (J₀, q₀)) (𝓝 (coeffDeriv J₀.1 x₀ k q₀)) :=
    ((hQ _ J₀.2 x₀).continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top)
      ((uniqueDiffOn_Icc zero_lt_one).prod (isOpen_extChartAt_target x₀).uniqueDiffOn)
      q₀ hq).tendsto.comp
      (continuous_snd.continuousWithinAt.tendsto_nhdsWithin fun a ha => ha.2)
  refine (Metric.tendsto_nhds (α := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E)
    (E →L[ℝ] E))).2 fun ε hε => ?_
  have hball : ∀ᶠ a : Q × (ℝ × E) in 𝓝[univ ×ˢ chartDomain E x₀] (J₀, q₀), a.2 ∈ L := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((continuous_snd.snd.continuousAt (x := (J₀, q₀))).preimage_mem_nhds
        (Metric.closedBall_mem_nhds q₀.2 hρ))] with a ha ha'
    exact ⟨ha.2.1, ha'⟩
  filter_upwards [hball, (continuous_fst.continuousWithinAt (x := (J₀, q₀))).eventually
    ((tendstoUniformlyOn_deriv_iff.1 hu) (ε / 2) (half_pos hε)),
    (Metric.tendsto_nhds (α := ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × E)
      (E →L[ℝ] E))).1 h0 (ε / 2) (half_pos hε)] with a ha h1 h2
  refine (dist_triangle _ (coeffDeriv J₀.1 x₀ k a.2) _).trans_lt ?_
  exact (add_lt_add ((dist_comm _ _).trans_lt (h1 a.2 ha)) h2).trans_le (add_halves ε).le

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The coefficients depend continuously on the smooth path, the parameter and the point. -/
theorem continuousOn_coefficients [FiniteDimensional ℝ E] {Q : Set (Family E X)}
    (hQ : ∀ J ∈ Q, ∀ x, ContDiffOn ℝ ∞ (coefficients J x) (chartDomain E x)) (x₀ : X) :
    ContinuousOn (fun a : Q × (ℝ × E) => coefficients a.1.1 x₀ a.2)
      (univ ×ˢ chartDomain E x₀) := by
  rw [show (fun a : Q × (ℝ × E) => coefficients a.1.1 x₀ a.2) =
      fun a => coeffDeriv a.1.1 x₀ 0 a.2 0 from
    funext fun a => (iteratedFDerivWithin_zero_apply 0).symm]
  exact (continuous_eval_const (F := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ × E)
    (E →L[ℝ] E)) 0).comp_continuousOn (continuousOn_coeffDeriv_family hQ x₀ 0)

omit [TopologicalSpace X] [ChartedSpace E X] in
/-- A function of two variables that is continuous on a product with the whole space is continuous
along continuous curves in it. -/
theorem continuousAt_comp_of_continuousOn {A B G Y : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace G] [TopologicalSpace Y] {f : A × B → G} {t : Set B}
    (hf : ContinuousOn f (univ ×ˢ t)) {a : Y → A} {b : Y → B} {y : Y} (ha : ContinuousAt a y)
    (hb : ContinuousAt b y) (hmem : ∀ᶠ y' in 𝓝 y, b y' ∈ t) :
    ContinuousAt (fun y => f (a y, b y)) y :=
  (hf (a y, b y) ⟨mem_univ _, hmem.self_of_nhds⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨ha.prodMk hb, hmem.mono fun _ h => ⟨mem_univ _, h⟩⟩)

/-- In the trivialisation of the tangent bundle at `x₀` a path acts by its coefficients. -/
theorem trivializationAt_action (J : Family E X) (s : ℝ) {x₀ x : X}
    (hx : x ∈ (chartAt E x₀).source) (v : TangentSpace 𝓘(ℝ, E) x) :
    coefficients J x₀ (s, extChartAt 𝓘(ℝ, E) x₀ x)
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨x, v⟩).2 =
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨x, J s x v⟩).2 := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  have hl : ∀ v : TangentSpace 𝓘(ℝ, E) x,
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀ ⟨x, v⟩).2 =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) x v := fun v => by
    rw [← (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀).continuousLinearMapAt_apply_of_mem
        (R := ℝ) hx v, TangentBundle.continuousLinearMapAt_trivializationAt hx]
    rfl
  have hx' : x ∈ (extChartAt 𝓘(ℝ, E) x₀).source := by rwa [extChartAt_source]
  rw [hl, hl]
  have h1 := mfderiv_chart_apply_symm x₀ ((extChartAt 𝓘(ℝ, E) x₀).map_source hx')
  rw [(extChartAt 𝓘(ℝ, E) x₀).left_inv hx'] at h1
  erw [apply_eq_coefficients J s hx']
  exact (h1 _).symm

/-- Smooth paths act on tangent vectors continuously in the path, the parameter and the
vector. -/
theorem continuous_action [FiniteDimensional ℝ E] {Q : Set (Family E X)}
    (hQ : ∀ J ∈ Q, ∀ x, ContDiffOn ℝ ∞ (coefficients J x) (chartDomain E x)) :
    Continuous fun a : (Q × Icc (0 : ℝ) 1) × TangentBundle 𝓘(ℝ, E) X =>
      (⟨a.2.1, a.1.1.1 a.1.2 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, E) X) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  refine continuous_iff_continuousAt.2 fun a₀ => ?_
  set x₀ := a₀.2.1 with hx₀
  set e := trivializationAt E (TangentSpace 𝓘(ℝ, E) : X → Type _) x₀ with he
  rw [FiberBundle.continuousAt_totalSpace]
  have hproj : Continuous fun a : (Q × Icc (0 : ℝ) 1) × TangentBundle 𝓘(ℝ, E) X => a.2.1 :=
    (FiberBundle.continuous_proj E (TangentSpace 𝓘(ℝ, E))).comp continuous_snd
  refine ⟨hproj.continuousAt, ?_⟩
  have hO : {a : (Q × Icc (0 : ℝ) 1) × TangentBundle 𝓘(ℝ, E) X |
      a.2.1 ∈ (chartAt E x₀).source} ∈ 𝓝 a₀ :=
    ((chartAt E x₀).open_source.preimage hproj).mem_nhds (mem_chart_source E x₀)
  have hv : ContinuousAt
      (fun a : (Q × Icc (0 : ℝ) 1) × TangentBundle 𝓘(ℝ, E) X => (e a.2).2) a₀ :=
    ((e.toOpenPartialHomeomorph.continuousAt (e.mem_source.2 (mem_chart_source E x₀))).comp_of_eq
      continuous_snd.continuousAt rfl).snd
  have hext : ContinuousAt (extChartAt 𝓘(ℝ, E) x₀) a₀.2.1 := continuousAt_extChartAt x₀
  have hc : ContinuousAt (fun a : (Q × Icc (0 : ℝ) 1) × TangentBundle 𝓘(ℝ, E) X =>
      coefficients a.1.1.1 x₀ ((a.1.2 : ℝ), extChartAt 𝓘(ℝ, E) x₀ a.2.1)) a₀ := by
    refine continuousAt_comp_of_continuousOn
      (f := fun b : Q × (ℝ × E) => coefficients b.1.1 x₀ b.2)
      (a := fun a : (Q × Icc (0 : ℝ) 1) × TangentBundle 𝓘(ℝ, E) X => a.1.1)
      (continuousOn_coefficients hQ x₀) continuous_fst.fst.continuousAt
      ((continuous_subtype_val.comp continuous_fst.snd).continuousAt.prodMk
        (hext.comp_of_eq hproj.continuousAt rfl)) ?_
    filter_upwards [hO] with a ha
    exact ⟨a.1.2.2, (extChartAt 𝓘(ℝ, E) x₀).map_source (by rwa [extChartAt_source])⟩
  refine (hc.clm_apply hv).congr ?_
  filter_upwards [hO] with a ha
  exact trivializationAt_action a.1.1.1 a.1.2 ha a.2.2

end PathSpace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

variable (V) in
/-- The admitted values of a path at a point: square `-1`, and `i` on `V`. -/
def structureValues : ℝ → SymmetricProductSpace S d →
    Set ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :=
  fun _ x => {L | ∀ v, L (L v) = -v ∧ (x ∈ V → L v = Complex.I • v)}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The admitted values form closed sets. -/
theorem isClosed_structureValues (s : ℝ) (x : SymmetricProductSpace S d) :
    IsClosed (structureValues V s x) := by
  have hev : ∀ v : Fin d → ℂ, Continuous fun L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => L v :=
    fun v => (ContinuousLinearMap.apply ℝ (Fin d → ℂ) v).continuous
  have h : structureValues V s x =
      ⋂ v : Fin d → ℂ, {L | L (L v) = -v} ∩ {L | x ∈ V → L v = Complex.I • v} := by
    ext L
    simp [structureValues, forall_and]
  rw [h]
  refine isClosed_iInter fun v => (isClosed_eq (continuous_id.clm_apply (hev v))
    continuous_const).inter ?_
  by_cases hx : x ∈ V
  · simpa [hx] using isClosed_eq (hev v) (continuous_const (y := Complex.I • v))
  · simp [hx]

/-- Smooth paths of almost complex structures that are `i` on `V` are the smooth paths with
admitted values. -/
theorem mem_smoothPaths_iff {J : PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d)} :
    J ∈ PathSpace.smoothPaths (Fin d → ℂ) (structureValues V) ↔
      IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J ∧
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ V, ∀ v : Fin d → ℂ, J s x v = Complex.I • v := by
  refine ⟨fun h => ⟨isAlmostComplexPath_iff_contDiffOn_coefficients.2
      ⟨fun s hs x v => (h.2 s hs x v).1, h.1⟩, fun s hs x hx v => (h.2 s hs x v).2 hx⟩, fun h => ?_⟩
  obtain ⟨h1, h2⟩ := isAlmostComplexPath_iff_contDiffOn_coefficients.1 h.1
  exact ⟨h2, fun s hs x v => ⟨h1 s hs x v, fun hx => h.2 s hs x hx v⟩⟩

/-- **Taming is open.**  Near a nearly symmetric path, every path of almost complex structures
that is the complex structure on `V` is nearly symmetric. -/
theorem eventually_isNearlySymmetricPathFor_of_isCompact
    (hK₀ : IsCompact ((SymmetricProductSpace.mk : (Fin d → S) → _) ⁻¹' V)ᶜ)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {J₀ : PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀) :
    Filter.Eventually (fun J : PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) =>
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
      (𝓝[PathSpace.smoothPaths (Fin d → ℂ) (structureValues V)] J₀) := by
  set Q := PathSpace.smoothPaths (Fin d → ℂ) (structureValues V) with hQ
  rw [nhdsWithin_eq_map_subtype_coe (mem_smoothPaths_iff.2 ⟨hJ₀.1, hJ₀.2.1⟩)]
  set q : Q := ⟨J₀, mem_smoothPaths_iff.2 ⟨hJ₀.1, hJ₀.2.1⟩⟩
  have hK : IsCompact ((univ : Set (Icc (0 : ℝ) 1)) ×ˢ
      ((SymmetricProductSpace.mk : (Fin d → S) → _) ⁻¹' V)ᶜ) :=
    isCompact_univ.prod hK₀
  have hinj : ∀ p : Fin d → S, SymmetricProductSpace.mk p ∉ V → Injective p := fun p hp =>
    not_not.1 fun h => hp (hdiag ⟨p, h, rfl⟩)
  have hc := PathSpace.continuous_action (Q := Q) fun J hJ => hJ.1
  have hev := hK.eventually_forall_of_forall_eventually (x₀ := q)
    (P := fun (J : Q) (c : Icc (0 : ℝ) 1 × (Fin d → S)) => ∀ v w : Fin d → ℂ, v ≠ 0 →
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
          SymmetricProductSpace.mk c.2 w =
        J.1 c.1 (SymmetricProductSpace.mk c.2)
          (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
            SymmetricProductSpace.mk c.2 v) →
      0 < ∑ k, g.inner (c.2 k) (Complex.I * v k) (w k)) fun c hcK => by
    obtain ⟨C, hC, hev⟩ := exists_eventually_sum_sq_le_taming g
      (J := fun l : Q × Icc (0 : ℝ) 1 => l.1.1 l.2) hc (l₀ := (q, c.1)) (hinj c.2 hcK.2)
      fun v w hv hw => hJ₀.2.2 c.1 c.1.2 c.2 hcK.2 v w hv hw
    have hcont : Continuous fun z : Q × (Icc (0 : ℝ) 1 × (Fin d → S)) =>
        ((z.1, z.2.1), z.2.2) :=
      (continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd
    filter_upwards [(hcont.continuousAt (x := (q, c))).eventually hev] with z hz v w hv hw
    have hpos : 0 < ∑ k, (g.inner (z.2.2 k) (v k) (v k) + g.inner (z.2.2 k) (w k) (w k)) := by
      rw [Finset.sum_add_distrib]
      refine add_pos_of_pos_of_nonneg (sum_inner_self_pos g z.2.2 hv) ?_
      by_cases hw0 : w = 0
      · subst hw0
        exact (Finset.sum_eq_zero fun k _ => map_zero (g.inner (z.2.2 k) (0 : ℂ))).ge
      · exact (sum_inner_self_pos g z.2.2 hw0).le
    by_contra hneg
    exact absurd (hz v w hw) (not_le.2
      ((mul_nonpos_of_nonneg_of_nonpos hC.le (not_lt.1 hneg)).trans_lt hpos))
  refine eventually_map.2 (hev.mono fun J hJ => ?_)
  obtain ⟨h1, h2⟩ := mem_smoothPaths_iff.1 J.2
  exact ⟨h1, h2, fun s hs p hp v w hv hw => hJ (⟨s, hs⟩, p) ⟨mem_univ _, hp⟩ v w hv hw⟩

/-- **Taming is open** on a compact surface. -/
theorem eventually_isNearlySymmetricPathFor [CompactSpace S] (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V)
    {J₀ : PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J₀) :
    Filter.Eventually (fun J : PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) =>
        IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
      (𝓝[PathSpace.smoothPaths (Fin d → ℂ) (structureValues V)] J₀) :=
  eventually_isNearlySymmetricPathFor_of_isCompact
    (hV.preimage SymmetricProductSpace.mk.continuous).isClosed_compl.isCompact hdiag hJ₀

/-- The nearly symmetric paths form a Baire space. -/
theorem baireSpace_isNearlySymmetricPathFor_of_isCompact
    [LindelofSpace (SymmetricProductSpace S d)]
    (hK₀ : IsCompact ((SymmetricProductSpace.mk : (Fin d → S) → _) ⁻¹' V)ᶜ)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V) :
    BaireSpace {J : PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) |
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J} := by
  set Q := PathSpace.smoothPaths (Fin d → ℂ) (structureValues V)
  set P := {J : PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) |
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J} with hP
  have hPQ : P ⊆ Q := fun J hJ => mem_smoothPaths_iff.2 ⟨hJ.1, hJ.2.1⟩
  have : BaireSpace Q := PathSpace.baireSpace_smoothPaths_of_lindelof fun s _ x => isClosed_structureValues s x
  have ho : IsOpen {J : Q | J.1 ∈ P} := isOpen_iff_mem_nhds.2 fun J hJ => by
    have h := eventually_isNearlySymmetricPathFor_of_isCompact hK₀ hdiag hJ
    rw [nhdsWithin_eq_map_subtype_coe (hPQ hJ)] at h
    exact h
  have : BaireSpace {J : Q | J.1 ∈ P} := ho.baireSpace
  let e : {J : Q | J.1 ∈ P} ≃ₜ P :=
    { toFun := fun J => ⟨J.1.1, J.2⟩
      invFun := fun J => ⟨⟨J.1, hPQ J.2⟩, J.2⟩
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  exact e.baireSpace

/-- The nearly symmetric paths form a Baire space on a compact surface. -/
theorem baireSpace_isNearlySymmetricPathFor [CompactSpace S] (hV : IsOpen V)
    (hdiag : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Injective p} ⊆ V) :
    BaireSpace {J : PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) |
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J} := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    ⟨(SymmetricProductSpace.mk_surjective (S := S) (d := d)).range_eq ▸
      isCompact_range (ContinuousMap.continuous _)⟩
  exact baireSpace_isNearlySymmetricPathFor_of_isCompact
    (hV.preimage SymmetricProductSpace.mk.continuous).isClosed_compl.isCompact hdiag

/-- The nearly symmetric paths form a first countable space. -/
theorem firstCountableTopology_isNearlySymmetricPathFor [CompactSpace S] :
    FirstCountableTopology {J : PathSpace.Family (Fin d → ℂ) (SymmetricProductSpace S d) |
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J} := by
  have : CompactSpace (SymmetricProductSpace S d) :=
    ⟨(SymmetricProductSpace.mk_surjective (S := S) (d := d)).range_eq ▸
      isCompact_range (ContinuousMap.continuous _)⟩
  have := PathSpace.firstCountableTopology_smoothPaths (E := Fin d → ℂ)
    (X := SymmetricProductSpace S d) (A := structureValues V)
  exact (Topology.IsEmbedding.inclusion fun J hJ =>
    mem_smoothPaths_iff.2 ⟨hJ.1, hJ.2.1⟩).toIsInducing.firstCountableTopology

namespace NearlySymmetricData

variable {D : PointedDiagram} (A : NearlySymmetricData D)

/-- The open set of the data is open. -/
theorem isOpen_nearDiagonal : IsOpen A.nearDiagonal := by
  obtain ⟨J, hJ⟩ := A.exists_isNearlySymmetric
  exact hJ.1.2.2.1

/-- The space of paths of the data: all structures of a nearly symmetric path are nearly
symmetric. -/
theorem nearlySymmetricPaths_eq :
    nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
        {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
          A.metric F} =
      {J : PathSpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) | A.IsPath J} := by
  obtain ⟨K, hK⟩ := A.exists_isNearlySymmetric
  refine Set.ext fun J => ⟨fun h => h.1, fun h => ⟨h, fun s hs => ⟨hK.1, ⟨?_, ?_⟩,
    fun _ _ => h.2.1 s hs, fun _ _ => h.2.2 s hs⟩⟩⟩
  · exact fun _ _ => h.1.1 s hs
  · exact h.1.2.comp (contMDiff_const.prodMk contMDiff_snd).contMDiffOn
      fun a _ => ⟨hs, mem_univ _⟩

/-- The space of paths of the data is a Baire space. -/
theorem baireSpace_nearlySymmetricPaths :
    BaireSpace (nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
        {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
          A.metric F}) := by
  rw [nearlySymmetricPaths_eq]
  exact baireSpace_isNearlySymmetricPathFor A.isOpen_nearDiagonal A.diagonal_subset

/-- The space of paths of the data is first countable. -/
theorem firstCountableTopology_nearlySymmetricPaths :
    FirstCountableTopology (nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
        {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal
          A.metric F}) := by
  rw [nearlySymmetricPaths_eq]
  exact firstCountableTopology_isNearlySymmetricPathFor

/-- Countably many properties that hold for generic paths hold for a generic path together. -/
theorem holdsForGenericPath_forall {ι : Type*} [Countable ι]
    {P : ι → (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (h : ∀ i, A.HoldsForGenericPath (P i)) : A.HoldsForGenericPath fun J => ∀ i, P i J := by
  have := A.baireSpace_nearlySymmetricPaths
  choose G hGδ hG hP using h
  exact ⟨⋂ i, G i, IsGδ.iInter hGδ, dense_iInter_of_Gδ hGδ hG,
    fun J hJ i => hP i J (mem_iInter.1 hJ i)⟩

/-- A property of the paths in countably many sets, each relatively open and dense in the space
of paths, holds for a generic path. -/
theorem holdsForGenericPath_of_forall_dense {ι : Type*} [Countable ι]
    {P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (O : ι → Set (PathSpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)))
    (ho : ∀ (i : ι) (J : PathSpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      A.IsPath J → J ∈ O i → O i ∈
        𝓝[{J : PathSpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
          A.IsPath J}] J)
    (hd : ∀ (i : ι) (J : PathSpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      A.IsPath J → J ∈ closure
        ({J : PathSpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
          A.IsPath J} ∩ O i))
    (hP : ∀ J : PathSpace.Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d), A.IsPath J →
      (∀ i, J ∈ O i) → P J) : A.HoldsForGenericPath P := by
  have hmem := A.nearlySymmetricPaths_eq
  have := A.baireSpace_nearlySymmetricPaths
  set N := nearlySymmetricPaths SymmetricProductSpace.mk A.nearDiagonal A.metric
    {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) A.marked A.nearDiagonal A.metric F}
  have hopen : ∀ i, IsOpen (Subtype.val ⁻¹' O i : Set N) := fun i =>
    isOpen_iff_mem_nhds.2 fun J hJ => by
      have h := ho i J.1 J.2.1 hJ
      rw [← hmem] at h
      exact preimage_coe_mem_nhds_subtype.2 h
  refine ⟨⋂ i, Subtype.val ⁻¹' O i, IsGδ.iInter fun i => (hopen i).isGδ,
    dense_iInter_of_isOpen hopen fun i => Subtype.dense_iff.2 ?_,
    fun J hJ => hP J.1 J.2.1 fun i => mem_iInter.1 hJ i⟩
  rw [Subtype.image_preimage_coe]
  intro J hJ
  exact closure_mono (inter_subset_inter_left _ hmem.symm.subset) (hd i J hJ.1)

end NearlySymmetricData

end FloerAnalysis
