/-
Subsurfaces of the boundary as piecewise-linear surfaces.
-/
import Canon.PL.Subsurface
import Canon.PL.Groupoid
import Canon.Bridge.Proofs.PL.Basic
import Canon.Other.Proofs.Manifold.PL.Surface

/-!
# Subsurfaces of the boundary are piecewise-linear surfaces
-/

open Set Filter Topology
open scoped Manifold

namespace PL

/-- The affine map `(s, t) ↦ (0, c + r s, b + r t)` of the square into the bounding plane. -/
noncomputable def planeSquareMap (c b r : ℝ) : (Fin 2 → ℝ) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousAffineMap.const ℝ (Fin 2 → ℝ) !₂[(0 : ℝ), c, b] +
    ((r • ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi
        ![(0 : (Fin 2 → ℝ) →L[ℝ] ℝ), ContinuousLinearMap.proj 0,
          ContinuousLinearMap.proj 1]))).toContinuousAffineMap)

/-- The values of `planeSquareMap`. -/
theorem planeSquareMap_apply (c b r : ℝ) (z : Fin 2 → ℝ) :
    planeSquareMap c b r z = !₂[(0 : ℝ), c + r * z 0, b + r * z 1] := by
  ext i
  fin_cases i <;> simp [planeSquareMap]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsPLManifold (𝓡∂ 3) M] [Canon.IsPLManifold (𝓡∂ 3) M]

/-- Near each point of a subsurface of the boundary, a small square in a flattening chart is a
piecewise-linearly embedded square that is a neighbourhood of the point in the subsurface. -/
theorem isPLSurface_of_isBoundarySubsurface {F : Set M} (hF : IsBoundarySubsurface F) :
    Canon.IsPLSurface (𝓡∂ 3) F := by
  intro p hp
  obtain ⟨e, he, hpe, himg⟩ := hF p hp
  have hq : e p ∈ e.target ∩ {y | y.1 0 = 0 ∧ 0 ≤ y.1 1} :=
    himg ▸ mem_image_of_mem e ⟨hp, hpe⟩
  set a := (e p).1 1 with ha
  set b := (e p).1 2 with hb
  obtain ⟨V, hV, hVe⟩ := isOpen_induced_iff.1 e.open_target
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV (e p).1 (hVe.symm ▸ hq.1 :)
  obtain ⟨r, hr, hrε⟩ : ∃ r : ℝ, 0 < r ∧ 3 * r < ε := ⟨ε / 4, by positivity, by linarith⟩
  set c := max a r with hc
  have hca : a ≤ c ∧ r ≤ c ∧ c ≤ a + r :=
    ⟨le_max_left _ _, le_max_right _ _, max_le (by linarith) (by linarith [hq.2.2])⟩
  let L : (Fin 2 → ℝ) → EuclideanHalfSpace 3 := fun z =>
    ⟨planeSquareMap c b r z, by rw [planeSquareMap_apply]; simp⟩
  have hLc : Continuous L := (planeSquareMap c b r).continuous.subtype_mk _
  have hIL : ∀ z, (𝓡∂ 3) (L z) = planeSquareMap c b r z := fun z => rfl
  have hcoord : ∀ z, (L z).1 0 = 0 ∧ (L z).1 1 = c + r * z 0 ∧ (L z).1 2 = b + r * z 1 := by
    intro z
    simp [L, planeSquareMap_apply]
  have hmem : ∀ z ∈ Canon.plBall 2, L z ∈ e.target ∩ {y | y.1 0 = 0 ∧ 0 ≤ y.1 1} := by
    intro z hz
    have h0 := abs_le.1 (hz 0)
    have h1 := abs_le.1 (hz 1)
    obtain ⟨e0, e1, e2⟩ := hcoord z
    refine ⟨hVe ▸ hball ?_, e0, by nlinarith⟩
    have hsq : dist (L z).1 (e p).1 ^ 2 ≤ (3 * r) ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three, Real.dist_eq, Real.dist_eq,
        Real.dist_eq, sq_abs, sq_abs, sq_abs, e0, e1, e2, hq.2.1, ← ha, ← hb]
      have d1 : (c + r * z 0 - a) ^ 2 ≤ (2 * r) ^ 2 := by
        apply sq_le_sq'
        · nlinarith
        · nlinarith
      have d2 : (b + r * z 1 - b) ^ 2 ≤ r ^ 2 := by
        apply sq_le_sq'
        · nlinarith
        · nlinarith
      nlinarith
    have hd := (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hsq
    exact hd.trans_lt hrε
  have hfc : ContinuousOn (e.symm ∘ L) (Canon.plBall 2) :=
    e.continuousOn_symm.comp hLc.continuousOn fun z hz => (hmem z hz).1
  have hfinj : InjOn (e.symm ∘ L) (Canon.plBall 2) := by
    intro z hz w hw hzw
    have hL : L z = L w := e.symm.injOn (hmem z hz).1 (hmem w hw).1 hzw
    have h₁ := congrArg (fun y : EuclideanHalfSpace 3 => y.1 1) hL
    have h₂ := congrArg (fun y : EuclideanHalfSpace 3 => y.1 2) hL
    simp only [(hcoord z).2, (hcoord w).2, add_right_inj, mul_eq_mul_left_iff, hr.ne',
      or_false] at h₁ h₂
    ext i
    fin_cases i
    · exact h₁
    · exact h₂
  have hcompact : IsCompact (Canon.plBall 2) := plBall_eq_Icc 2 ▸ isCompact_Icc
  refine ⟨e.symm ∘ L, ⟨⟨hfc, fun x hx => ?_⟩, ?_⟩, ?_, ?_⟩
  · let C := chartAt (EuclideanHalfSpace 3) (e.symm (L x))
    have hτ : e.symm ≫ₕ C ∈ Canon.plGroupoid (𝓡∂ 3) := by
      rw [← plGroupoid_eq]
      exact StructureGroupoid.compatible_of_mem_maximalAtlas he
        (StructureGroupoid.chart_mem_maximalAtlas _ _)
    have haff : Canon.IsPiecewiseAffineOn ((𝓡∂ 3) ∘ L)
        (Canon.plBall 2 ∩ (e.symm ∘ L) ⁻¹' C.source) :=
      (Canon.isPiecewiseAffineOn_continuousAffineMap (planeSquareMap c b r) _).congr
        fun z _ => hIL z
    have hcomp := hτ.1.comp haff fun z hz => ⟨by
      simp only [Function.comp_apply, mem_preimage, ModelWithCorners.left_inv]
      exact ⟨(hmem z hz.1).1, hz.2⟩, mem_range_self _⟩
    refine hcomp.congr fun z _ => ?_
    simp [C, extChartAt, Function.comp_def]
    rw [show (𝓡∂ 3).symm (L z).1 = L z from (𝓡∂ 3).left_inv (L z)]
  · have : CompactSpace (Canon.plBall 2) := isCompact_iff_compactSpace.1 hcompact
    exact ((continuousOn_iff_continuous_domRestrict.1 hfc).isClosedEmbedding
      hfinj.injective).isEmbedding
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨y, ⟨hyF, hye⟩, hy⟩ : L z ∈ e '' (F ∩ e.source) := himg ▸ hmem z hz
    simp only [Function.comp_apply, ← hy, e.left_inv hye]
    exact hyF
  · have hev : ∀ᶠ y in 𝓝 p, y ∈ e.source ∧ dist (e y).1 (e p).1 < r / 2 := by
      refine Filter.Eventually.and (e.open_source.mem_nhds hpe) ?_
      have hcts : ContinuousAt (fun y => (e y).1) p :=
        continuous_subtype_val.continuousAt.comp (e.continuousAt hpe)
      exact hcts (Metric.ball_mem_nhds _ (by positivity))
    refine mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds hev) self_mem_nhdsWithin) ?_
    rintro y ⟨⟨hye, hyd⟩, hyF⟩
    have hy : e y ∈ e.target ∩ {y | y.1 0 = 0 ∧ 0 ≤ y.1 1} :=
      himg ▸ mem_image_of_mem e ⟨hyF, hye⟩
    rw [dist_eq_norm] at hyd
    have h1 := abs_le.1 (((Real.norm_eq_abs _).symm.le.trans
      (PiLp.norm_apply_le ((e y).1 - (e p).1) 1)).trans hyd.le)
    have h2 := abs_le.1 (((Real.norm_eq_abs _).symm.le.trans
      (PiLp.norm_apply_le ((e y).1 - (e p).1) 2)).trans hyd.le)
    simp only [PiLp.sub_apply, ← ha, ← hb] at h1 h2
    refine ⟨![((e y).1 1 - c) / r, ((e y).1 2 - b) / r], ?_, ?_⟩
    · intro i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, abs_div, abs_of_pos hr,
          div_le_one hr, abs_le]
        have : c - r ≤ (e y).1 1 := by
          rcases max_cases a r with ⟨h, -⟩ | ⟨h, -⟩
          · rw [hc, h]; linarith
          · rw [hc, h]; linarith [hy.2.2]
        constructor <;> linarith
      · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          abs_div, abs_of_pos hr, div_le_one hr, abs_le]
        constructor <;> linarith
    · have hLy : L ![((e y).1 1 - c) / r, ((e y).1 2 - b) / r] = e y := by
        apply Subtype.ext
        ext i
        fin_cases i
        · simpa using (hcoord _).1.trans hy.2.1.symm
        · simpa [mul_div_cancel₀ _ hr.ne'] using
            (hcoord ![((e y).1 1 - c) / r, ((e y).1 2 - b) / r]).2.1
        · simpa [mul_div_cancel₀ _ hr.ne'] using
            (hcoord ![((e y).1 1 - c) / r, ((e y).1 2 - b) / r]).2.2
      simp only [Function.comp_apply, hLy, e.left_inv hye]

end PL
