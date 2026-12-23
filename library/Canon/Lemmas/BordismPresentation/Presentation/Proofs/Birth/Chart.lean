/-
Charts in which a birth is normal.
-/
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.GenericPath.Chart
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthNormal

/-!
# Charts for births

A chart of a manifold with any model which is smooth both ways, with values in the model space,
reads critical points as calculus does.  At a birth there is one in which the family, scaled, is
normal.

## Main definitions

* `BordismPresentation.IsSmoothChart I φ`: a chart smooth both ways.

## Main results

* `BordismPresentation.IsSmoothChart.isCriticalPoint_iff`,
  `BordismPresentation.IsSmoothChart.isNondegenerateCriticalPoint_iff`: critical points in it.
* `BordismPresentation.IsBirthPointOn.exists_isNormalBirth`: normal coordinates at a birth.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Canon Canon.BirthJet Canon.BirthModel

noncomputable section

namespace BordismPresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- A chart with values in the model space is smooth when it and its inverse are. -/
structure IsSmoothChart (φ : OpenPartialHomeomorph M E) : Prop where
  /-- The chart is smooth. -/
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, E) ∞ φ φ.source
  /-- Its inverse is smooth. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm φ.target

namespace IsSmoothChart

variable {φ : OpenPartialHomeomorph M E} (hφ : IsSmoothChart I φ)
include hφ

/-- The inverse of a smooth chart is a local diffeomorphism at the points of its target. -/
theorem isLocalDiffeomorphAt_symm {y : E} (hy : y ∈ φ.target) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ φ.symm y :=
  (⟨φ.symm.toPartialEquiv, φ.open_target, φ.open_source, hφ.contMDiffOn_symm, hφ.contMDiffOn⟩ :
    PartialDiffeomorph 𝓘(ℝ, E) I E M ∞).isLocalDiffeomorphAt 𝓘(ℝ, E) I ∞ hy

/-- The points of a smooth chart are interior points. -/
theorem isInteriorPoint {x : M} (hx : x ∈ φ.source) [IsManifold I ∞ M] : I.IsInteriorPoint x := by
  rw [← φ.left_inv hx]
  exact ((hφ.isLocalDiffeomorphAt_symm (φ.map_source hx)).isInteriorPoint_iff (by simp)).1
    BoundarylessManifold.isInteriorPoint

/-- A smooth family read in a smooth chart is smooth. -/
theorem contDiffOn_family {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : P → M → ℝ}
    (hK : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, ℝ) ∞ fun q : P × M => K q.1 q.2) :
    ContDiffOn ℝ ∞ (fun q : P × E => K q.1 (φ.symm q.2)) (univ ×ˢ φ.target) := by
  intro q hq
  have h1 : ContMDiffAt 𝓘(ℝ, P × E) I ∞ (fun q : P × E => φ.symm q.2) q :=
    (hφ.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hq.2)).comp q
      contDiff_snd.contMDiff.contMDiffAt
  exact ((hK.contMDiffAt.comp q
    (contDiff_fst.contMDiff.contMDiffAt.prodMk h1)).contDiffAt).contDiffWithinAt

/-- A smooth function read in a smooth chart is smooth. -/
theorem contDiffAt_comp {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {y : E} (hy : y ∈ φ.target) :
    ContDiffAt ℝ ∞ (f ∘ φ.symm) y :=
  (hf.contMDiffAt.comp y
    (hφ.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hy))).contDiffAt

/-- Critical points in a smooth chart. -/
theorem isCriticalPoint_iff [IsManifold I ∞ M] {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {x : M} (hx : x ∈ φ.source) :
    Manifold.IsCriticalPoint I f x ↔ fderiv ℝ (f ∘ φ.symm) (φ x) = 0 := by
  conv_lhs => rw [← φ.left_inv hx]
  rw [Manifold.isCriticalPoint_iff_comp_of_isLocalDiffeomorphAt
    (hφ.isLocalDiffeomorphAt_symm (φ.map_source hx)) (hf.mdifferentiableAt (by simp))]
  exact and_iff_right ((hφ.contDiffAt_comp hf (φ.map_source hx)).differentiableAt (by simp))

/-- Non-degenerate critical points in a smooth chart. -/
theorem isNondegenerateCriticalPoint_iff [IsManifold I ∞ M] [FiniteDimensional ℝ E] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {x : M} (hx : x ∈ φ.source) :
    Manifold.IsNondegenerateCriticalPointB I f x ↔ fderiv ℝ (f ∘ φ.symm) (φ x) = 0 ∧
      Injective (fderiv ℝ (fderiv ℝ (f ∘ φ.symm)) (φ x)) := by
  conv_lhs => rw [← φ.left_inv hx]
  rw [Manifold.isNondegenerateCriticalPoint_iff_comp_of_isLocalDiffeomorphAt
    (hφ.isLocalDiffeomorphAt_symm (φ.map_source hx)) (Eventually.of_forall fun z => hf z),
    and_iff_right ((hφ.contDiffAt_comp hf (φ.map_source hx)).differentiableAt (by simp)),
    injective_iff_map_eq_zero]
  refine and_congr_right fun _ => forall_congr' fun u => ?_
  rw [← not_imp_not]
  simp [DFunLike.ext_iff]

/-- A smooth chart followed by a smooth change of coordinates is one. -/
theorem transHomeomorph (T : E ≃ₜ E) (hT : ContDiff ℝ ∞ T) (hT' : ContDiff ℝ ∞ T.symm) :
    IsSmoothChart I (φ.transHomeomorph T) :=
  ⟨hT.contMDiff.comp_contMDiffOn hφ.contMDiffOn,
    hφ.contMDiffOn_symm.comp hT'.contMDiff.contMDiffOn fun _ hy => hy⟩

/-- A restriction of a smooth chart is one. -/
theorem restr (s : Set M) : IsSmoothChart I (φ.restr s) :=
  ⟨hφ.contMDiffOn.mono inter_subset_left, hφ.contMDiffOn_symm.mono inter_subset_left⟩

end IsSmoothChart

variable [IsManifold I ∞ M]

/-- The preferred chart on the interior of its target is smooth. -/
theorem isSmoothChart_interiorChartAt (x₀ : M) :
    IsSmoothChart I (Manifold.interiorChartAt I x₀) :=
  ⟨contMDiffOn_extChartAt.mono fun _ hx => extChartAt_source (I := I) x₀ ▸ hx.1,
    (contMDiffOn_extChartAt_symm x₀).mono inter_subset_left⟩

end BordismPresentation

namespace BordismPresentation

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Space H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : ℝ → M → ℝ} {t₀ : ℝ} {z : M}

/-- At a birth there are a smooth chart and scales in which the family is normal. -/
theorem IsBirthPointOn.exists_isNormalBirth
    (hF : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × M => F q.1 q.2)
    (hb : IsBirthPointOn I F t₀ z) :
    ∃ (s s' c κ : ℝ) (φ : OpenPartialHomeomorph M Space), s ^ 2 = 1 ∧ s' ^ 2 = 1 ∧ 0 < c ∧
      κ ≠ 0 ∧ IsSmoothChart I φ ∧ z ∈ φ.source ∧ φ z = 0 ∧
      IsNormalBirth (fun q => c * F (t₀ + κ * q.1) (φ.symm q.2)) φ.target s s' := by
  obtain ⟨x₀, hzs, hzi, hj⟩ := hb
  set e := Manifold.interiorChartAt I x₀
  have he : IsSmoothChart I e := isSmoothChart_interiorChartAt x₀
  have het : extChartAt I x₀ z ∈ e.target :=
    ⟨interior_subset hzi, interior_mono (extChartAt_target_subset_range x₀) hzi⟩
  have hze : z ∈ e.source := by
    rw [← (extChartAt I x₀).left_inv hzs]
    exact e.map_target het
  obtain ⟨s, s', c, κ, L, hs, hs', hc, hκ, hn⟩ := exists_isNormalBirth_of_isBirthJet e.open_target
    (he.contDiffOn_family hF) het hj
  set S : Space ≃ₜ Space :=
    (Homeomorph.addLeft (-extChartAt I x₀ z)).trans L.symm.toHomeomorph
  have hS : ContDiff ℝ ∞ S := L.symm.contDiff.comp (contDiff_const.add contDiff_id)
  have hS' : ContDiff ℝ ∞ S.symm := by
    show ContDiff ℝ ∞ fun p => -(-extChartAt I x₀ z) + L p
    fun_prop
  refine ⟨s, s', c, κ, e.transHomeomorph S, hs, hs', hc, hκ, he.transHomeomorph S hS hS',
    hze, ?_, ?_⟩
  · show S (extChartAt I x₀ z) = 0
    simp [S]
  · have e1 : ∀ p, S.symm p = extChartAt I x₀ z + L p := fun p => by
      show -(-extChartAt I x₀ z) + L p = _
      rw [neg_neg]
    convert hn using 1
    · funext q
      show c * F _ (e.symm (S.symm q.2)) = _
      rw [e1]
    · show S.symm ⁻¹' e.target = _
      ext p
      simp only [mem_preimage, e1]

end BordismPresentation
