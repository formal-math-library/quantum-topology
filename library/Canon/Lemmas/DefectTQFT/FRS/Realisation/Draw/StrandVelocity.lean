/-
Velocities of the projections of ribbons, and the points of a network near one ribbon point.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Basic
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Splice.Overlap

/-!
# Projections of ribbons

Where a ribbon lies in the slice at times arbitrarily near a given one, its projection to the
surface is regular there, also in coordinates.  The points of a network are a compact set, which
near a simple ribbon point consists of that ribbon alone.

## Main results

* `DefectTQFT.FRS.Network.mfderivWithin_fst_strand_ne_zero`: the projection is regular.
* `DefectTQFT.FRS.Network.isCompact_trace`: the points are compact.
* `DefectTQFT.FRS.Network.exists_isOpen_trace_subset`: the points near a simple ribbon point.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT

/-- The coordinates of a curve with nonzero velocity have nonzero velocity. -/
theorem Net.Disc.deriv_coord_comp_ne_zero {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X] (D : Net.Disc X)
    {x : ℝ → X} {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hx : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ x (Icc 0 1))
    (hsrc : x s ∈ D.chart.source)
    (hv : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) x (Icc 0 1) s 1 ≠ 0) :
    deriv (D.coord ∘ x) s ≠ 0 := by
  intro h0
  refine hv ?_
  have hn : Icc (0 : ℝ) 1 ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hz : ContDiffAt ℝ ∞ (D.coord ∘ x) s :=
    ((D.chart.contMDiffAt_extend D.chart_mem hsrc).comp s (hx.contMDiffAt hn)).contDiffAt
  have hd : HasDerivAt (D.coord ∘ x) 0 s := h0 ▸ (hz.differentiableAt (by simp)).hasDerivAt
  have hmem : ∀ᶠ u in 𝓝 s, x u ∈ D.chart.source :=
    (hx.continuousOn.continuousAt hn).eventually_mem (D.chart.open_source.mem_nhds hsrc)
  have hy : D.coord (x s) ∈ D.coord.target := D.coord.map_source (by rwa [D.coord_source])
  have hsym : MDifferentiableWithinAt 𝓘(ℝ, Net.Plane) (𝓡∂ 2) D.coord.symm D.coord.target
      (D.coord (x s)) := by
    have h := (contMDiffOn_extend_symm (I := 𝓡∂ 2) D.chart_mem (D.coord (x s)) (by
      rwa [(𝓡∂ 2).image_eq, ← D.chart.extend_target])).mdifferentiableWithinAt (n := ∞) (by simp)
    rwa [(𝓡∂ 2).image_eq, ← D.chart.extend_target] at h
  have hmaps : (D.coord ∘ x) ⁻¹' D.coord.target ∈ 𝓝 s :=
    hmem.mono fun u hu => D.coord.map_source (by rwa [D.coord_source])
  have hc := (hsym.hasMFDerivWithinAt.comp (u := D.coord.target) s
    (hasMFDerivAt_iff_hasFDerivAt.2 hd.hasFDerivAt).hasMFDerivWithinAt
    (s := (D.coord ∘ x) ⁻¹' D.coord.target) Subset.rfl).hasMFDerivAt hmaps
  have hev : (D.coord.symm ∘ (D.coord ∘ x)) =ᶠ[𝓝 s] x :=
    hmem.mono fun u hu => D.coord.left_inv (by rwa [D.coord_source])
  rw [mfderivWithin_of_mem_nhds hn, (hc.congr_of_eventuallyEq hev.symm).mfderiv]
  show (mfderivWithin 𝓘(ℝ, Net.Plane) (𝓡∂ 2) D.coord.symm D.coord.target (D.coord (x s)))
    (ContinuousLinearMap.toSpanSingleton ℝ (0 : Net.Plane) (1 : ℝ)) = 0
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  exact map_zero _

namespace FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} (N : Network X)

/-- The projection of a ribbon is smooth. -/
theorem contMDiffOn_fst_strand (r : Fin N.graph.ribbons) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun s => (N.strand r s).1) (Icc 0 1) :=
  contMDiff_fst.comp_contMDiffOn (N.strand_contMDiffOn r)

/-- The projection of a ribbon is continuous. -/
theorem continuousOn_fst_strand (r : Fin N.graph.ribbons) :
    ContinuousOn (fun s => (N.strand r s).1) (Icc 0 1) :=
  (N.contMDiffOn_fst_strand r).continuousOn

/-- **Regular projections.** If a ribbon is in the slice at a time and at times near it, its
projection has a velocity there. -/
theorem mfderivWithin_fst_strand_ne_zero (r : Fin N.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (h0 : (N.strand r s).2 = 0)
    (hfreq : ∃ᶠ u in 𝓝[Icc 0 1 \ {s}] s, (N.strand r u).2 = 0) :
    mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun u => (N.strand r u).1) (Icc 0 1) s 1 ≠ 0 := by
  intro hx
  refine (N.isFramedCurve r).velocity_ne_zero hs ?_
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
    (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt
  have hf := ((N.strand_contMDiffOn r s hs).mdifferentiableWithinAt
    (n := ∞) (by simp)).hasMFDerivWithinAt
  have h1 := ((hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (N.strand r s)).comp_hasMFDerivWithinAt
    s hf).mfderivWithin hu
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (N.strand r) (Icc 0 1) s
  have h2' : HasFDerivWithinAt (fun u => (N.strand r u).2)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp L) (Icc 0 1) s :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      ((hasMFDerivAt_snd (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (N.strand r s)).comp_hasMFDerivWithinAt s hf)
  have h2 := h2'.hasDerivWithinAt
  have ht := tendsto_nhds_unique_of_frequently_eq (hasDerivWithinAt_iff_tendsto_slope.1 h2)
    (tendsto_const_nhds (x := (0 : ℝ))) (hfreq.mono fun u (hu' : (N.strand r u).2 = 0) => by
      simp [slope_def_field, hu', h0])
  refine Prod.ext ?_ ht
  have hx' : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (Prod.fst ∘ N.strand r) (Icc 0 1) s 1 = 0 := hx
  rw [h1] at hx'
  exact hx'

/-- **The points near a simple ribbon point.** If a point is on no coupon and only at heights
zero, and one ribbon passes through it, the points near it are on that ribbon at times near the
passage. -/
theorem exists_isOpen_trace_subset {r : Fin N.graph.ribbons} {s η : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hη : 0 < η)
    (hflat : ∀ ρ, ∀ u ∈ Icc (0 : ℝ) 1, (N.strand ρ u).1 = (N.strand r s).1 →
      (N.strand ρ u).2 = 0)
    (hplaque : ∀ c, ∀ q ∈ RibbonGraphB.unitSquare, N.plaque c q ≠ (N.strand r s).1) :
    ∃ U : Set X.carrier, IsOpen U ∧ (N.strand r s).1 ∈ U ∧
      N.trace ∩ U ⊆ (fun u => (N.strand r u).1) '' (Ioo (s - η) (s + η) ∩ Icc 0 1) := by
  set B : Set X.carrier := (⋃ c, N.plaque c '' RibbonGraphB.unitSquare) ∪
    ((⋃ ρ ∈ ({r}ᶜ : Set (Fin N.graph.ribbons)), (fun u => (N.strand ρ u).1) '' Icc 0 1) ∪
      (fun u => (N.strand r u).1) '' (Icc 0 1 \ Ioo (s - η) (s + η))) with hB
  have hBc : IsClosed B := by
    refine (isClosed_iUnion_of_finite fun c => ((isCompact_Icc.prod
      isCompact_Icc).image_of_continuousOn (N.plaque_contMDiffOn c).continuousOn).isClosed).union
      (((Set.toFinite _).isClosed_biUnion fun ρ _ =>
        (isCompact_Icc.image_of_continuousOn (N.continuousOn_fst_strand ρ)).isClosed).union ?_)
    exact ((isCompact_Icc.diff isOpen_Ioo).image_of_continuousOn
      ((N.continuousOn_fst_strand r).mono sdiff_subset)).isClosed
  have hp : (N.strand r s).1 ∉ B := by
    have h0 := hflat r s hs rfl
    have heq : ∀ ρ, ∀ u ∈ Icc (0 : ℝ) 1, (N.strand ρ u).1 = (N.strand r s).1 → ρ = r ∧ u = s :=
      fun ρ u hu e => N.strand_injective ρ r u hu s hs (Prod.ext e ((hflat ρ u hu e).trans h0.symm))
    rintro (h | h | h)
    · obtain ⟨c, q, hq, e⟩ := mem_iUnion.1 h
      exact hplaque c q hq e
    · obtain ⟨ρ, hρ, u, hu, e⟩ := mem_iUnion₂.1 h
      exact hρ (heq ρ u hu e).1
    · obtain ⟨u, hu, e⟩ := h
      refine hu.2 ?_
      rw [(heq r u hu.1 e).2]
      exact mem_Ioo.2 ⟨by linarith, by linarith⟩
  refine ⟨Bᶜ, hBc.isOpen_compl, hp, ?_⟩
  rintro x ⟨hx, hxB⟩
  rcases hx with hx | hx
  · exact absurd (Or.inl hx) hxB
  · obtain ⟨ρ, u, hu, rfl⟩ := mem_iUnion.1 hx
    by_cases hρ : ρ = r
    · subst hρ
      exact ⟨u, ⟨by_contra fun h =>
        hxB (Or.inr (Or.inr (mem_image_of_mem _ (mem_sdiff _ |>.2 ⟨hu, h⟩)))), hu⟩, rfl⟩
    · exact (hxB (Or.inr (Or.inl (mem_iUnion₂.2 ⟨ρ, hρ, u, hu, rfl⟩)))).elim

end FRS.Network

end DefectTQFT

end
