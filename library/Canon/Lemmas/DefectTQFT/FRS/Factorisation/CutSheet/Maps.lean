/-
Local maps of oriented surfaces with boundary and their positive vectors.
-/
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs
import Canon.Lemmas.Manifold.BoundaryLevelSet
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Local maps of oriented surfaces

A map which preserves orientation at a point carries positive pairs there to positive pairs, and a
map which carries one positive pair to one preserves orientation.  At a boundary point a local
diffeomorphism also carries positive boundary vectors to positive ones and keeps the side of a
boundary point along the boundary.

## Main results

* `DefectTQFT.FRS.preservesAt_of_isPositivePair`: the criterion.
* `DefectTQFT.FRS.isPositivePair_mfderiv_iff`, `DefectTQFT.FRS.isBoundaryPositive_mfderiv_iff`.
-/

open Module Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT.FRS

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
  [IsManifold (𝓡∂ 2) ∞ Y] {oX : Manifold.Orientation (𝓡∂ 2) X}
  {oY : Manifold.Orientation (𝓡∂ 2) Y} {f : X → Y} {p : X}

/-- A map which preserves orientation at a point keeps the positive pairs there. -/
theorem isPositivePair_mfderiv_iff (hf : oX.PreservesAt oY f p) {u v : TangentSpace (𝓡∂ 2) p} :
    IsPositivePair oY (f p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p u) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p v) ↔
      IsPositivePair oX p u v := by
  obtain ⟨A, hA, hAo⟩ := hf
  replace hAo := (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hAo
  have hcomp : ∀ i : Fin 2, ![mfderiv (𝓡∂ 2) (𝓡∂ 2) f p u, mfderiv (𝓡∂ 2) (𝓡∂ 2) f p v] i =
      A (![u, v] i) := fun i => by fin_cases i <;> simp [hA]
  constructor
  · rintro ⟨b, hb, hbo⟩
    refine ⟨b.map A.symm, fun i => ?_, ?_⟩
    · rw [Basis.map_apply, hb, hcomp, LinearEquiv.symm_apply_apply]
    · rw [Basis.orientation_map, hbo, ← hAo, ← _root_.Orientation.map_symm,
        Equiv.symm_apply_apply]
  · rintro ⟨b, hb, hbo⟩
    refine ⟨b.map A, fun i => ?_, ?_⟩
    · rw [Basis.map_apply, hb, hcomp]
    · rw [Basis.orientation_map, hbo, hAo]

/-- A map which carries one positive pair to a positive pair preserves orientation. -/
theorem preservesAt_of_isPositivePair {u v : TangentSpace (𝓡∂ 2) p}
    (h : IsPositivePair oX p u v)
    (h' : IsPositivePair oY (f p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p u)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p v)) :
    oX.PreservesAt oY f p := by
  obtain ⟨b, hb, -⟩ := id h
  obtain ⟨b', hb', hb'o⟩ := id h'
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p).toLinearMap
  have hbij : Function.Bijective (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p) := by
    have hsurj : Function.Surjective T := fun w => by
      refine LinearMap.range_eq_top.1 (top_le_iff.1 (b'.span_eq.ge.trans ?_)) w
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨b i, ?_⟩
      rw [hb, hb']
      generalize Fin.cast _ i = j
      fin_cases j <;> rfl
    exact ⟨(LinearMap.injective_iff_surjective (f := T)).2 hsurj, hsurj⟩
  refine (Manifold.Orientation.preservesAt_or_neg oX oY hbij).resolve_right fun hn => ?_
  obtain ⟨b'', hb'', hb''o⟩ := (isPositivePair_mfderiv_iff hn).2 h
  have he : b'' = b' := Basis.eq_of_apply_eq fun i => by rw [hb', hb'']
  rw [he, hb'o] at hb''o
  exact Module.Ray.ne_neg_self _ hb''o

/-- Along the boundary a function changes as its derivative along a boundary vector says. -/
theorem eventually_sign_along_boundary {G : X → ℝ}
    {L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (hG : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) G p L)
    (hp : p ∈ (𝓡∂ 2).boundary X) {v : TangentSpace (𝓡∂ 2) p} (hv : tangentCoord v 0 = 0)
    (hGv : L (tangentCoord v) ≠ 0) :
    ∀ᶠ x in 𝓝 p, x ∈ (𝓡∂ 2).boundary X →
      SignType.sign ((G x - G p) * L (tangentCoord v)) =
        SignType.sign ((extChartAt (𝓡∂ 2) p x 1 - extChartAt (𝓡∂ 2) p p 1) * tangentCoord v 1) := by
  set φ := extChartAt (𝓡∂ 2) p with hφ
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := G ∘ φ.symm with hg
  have hz : φ p 0 = 0 :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ p)).1 hp
  have hL : HasFDerivWithinAt g L (range (𝓡∂ 2)) (φ p) := by
    have h := hG.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] at h
    exact h
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he₁
  have hmem : ∀ t : ℝ, φ p + t • e₁ ∈ range (𝓡∂ 2) := fun t => by
    rw [range_modelWithCornersEuclideanHalfSpace]
    simp [he₁, hz]
  rw [← add_zero (φ p), ← zero_smul ℝ e₁] at hL
  have hd : HasDerivAt (fun t : ℝ => g (φ p + t • e₁)) (L e₁) 0 := by
    have h1 : HasDerivWithinAt (fun t : ℝ => φ p + t • e₁) e₁ univ 0 := by
      simpa using ((hasDerivWithinAt_id (0 : ℝ) univ).smul_const e₁).const_add (φ p)
    exact (hL.comp_hasDerivWithinAt (0 : ℝ) h1 fun t _ => hmem t).hasDerivAt univ_mem
  have hLv : L (tangentCoord v) = tangentCoord v 1 * L e₁ := by
    rw [← smul_eq_mul, ← map_smul]
    congr 1
    ext i
    fin_cases i <;> simp [he₁, hv]
  set κ := L e₁
  have hκ0 : κ ≠ 0 := fun e => hGv (by rw [hLv, e, mul_zero])
  have hsl : ∀ᶠ t in 𝓝 (0 : ℝ),
      SignType.sign ((g (φ p + t • e₁) - g (φ p)) * κ) = SignType.sign t := by
    have h1 := hasDerivAt_iff_tendsto_slope.1 hd
    have h2 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < slope (fun t : ℝ => g (φ p + t • e₁)) 0 t * κ :=
      (h1.mul_const κ).eventually (lt_mem_nhds (mul_self_pos.2 hκ0))
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [h2] with t ht
    rcases eq_or_ne t 0 with rfl | ht0
    · simp
    · have h3 := ht ht0
      rw [slope_def_field, zero_smul, add_zero, sub_zero, div_mul_eq_mul_div] at h3
      rcases div_pos_iff.1 h3 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [sign_pos ha, sign_pos hb]
      · rw [sign_neg ha, sign_neg hb]
  have hcont : Tendsto (fun x => φ x 1 - φ p 1) (𝓝 p) (𝓝 0) := by
    have h1 : ContinuousAt (fun x => φ x 1 - φ p 1) p :=
      ContinuousAt.sub (ContinuousAt.comp (g := fun z : EuclideanSpace ℝ (Fin 2) => z 1)
        (PiLp.continuous_apply 2 _ (1 : Fin 2)).continuousAt (continuousAt_extChartAt p))
        continuousAt_const
    simpa using h1.tendsto
  filter_upwards [hcont.eventually hsl, extChartAt_source_mem_nhds (I := 𝓡∂ 2) p] with x hx hxs hxb
  have hx0 : φ x 0 = 0 :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (by simpa [hφ] using hxs)).1 hxb
  have hxe : φ p + (φ x 1 - φ p 1) • e₁ = φ x := by
    ext i
    fin_cases i <;> simp [he₁, hz, hx0]
  have hgx : ∀ y ∈ φ.source, g (φ y) = G y := fun y hy => congrArg G (φ.left_inv hy)
  rw [hxe, hgx x hxs, hgx p (mem_extChartAt_source p)] at hx
  rw [hLv, mul_comm (tangentCoord v 1) κ, ← mul_assoc, sign_mul, hx, ← sign_mul]

/-- The inward coordinate and the boundary line of a local diffeomorphism at a boundary point. -/
theorem exists_coord_mfderiv_of_isLocalDiffeomorphAt
    (hf : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f p) (hp : p ∈ (𝓡∂ 2).boundary X) :
    ∃ c > (0 : ℝ), (∀ v : TangentSpace (𝓡∂ 2) p,
        tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p v) 0 = c * tangentCoord v 0) ∧
      ∀ v : TangentSpace (𝓡∂ 2) p, tangentCoord v 0 = 0 → v ≠ 0 →
        ∀ᶠ x in 𝓝 p, x ∈ (𝓡∂ 2).boundary X →
          SignType.sign ((extChartAt (𝓡∂ 2) (f p) (f x) 1 - extChartAt (𝓡∂ 2) (f p) (f p) 1) *
              tangentCoord (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p v) 1) =
            SignType.sign ((extChartAt (𝓡∂ 2) p x 1 - extChartAt (𝓡∂ 2) p p 1) *
              tangentCoord v 1) := by
  set φ := extChartAt (𝓡∂ 2) p with hφ
  set g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    writtenInExtChartAt (𝓡∂ 2) (𝓡∂ 2) p f with hg
  set R : Set (EuclideanSpace ℝ (Fin 2)) := range (𝓡∂ 2) with hR
  have hRmem : ∀ z, z ∈ R ↔ 0 ≤ z 0 := fun z => by
    rw [hR, range_modelWithCornersEuclideanHalfSpace]
    rfl
  let T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡∂ 2) (𝓡∂ 2) f p
  have hT : HasFDerivWithinAt g T R (φ p) :=
    (hf.mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hz : φ p 0 = 0 :=
    (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ p)).1 hp
  have hgx : ∀ x ∈ φ.source, g (φ x) = extChartAt (𝓡∂ 2) (f p) (f x) := fun x hx => by
    show extChartAt (𝓡∂ 2) (f p) (f (φ.symm (φ x))) = _
    rw [φ.left_inv hx]
  have hgp : g (φ p) = extChartAt (𝓡∂ 2) (f p) (f p) := hgx p (mem_extChartAt_source p)
  have hfp : f p ∈ (𝓡∂ 2).boundary Y := (hf.isBoundaryPoint_iff (by simp)).1 hp
  have hg0 : g (φ p) 0 = 0 := by
    rw [hgp]
    exact (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (mem_chart_source _ _)).1 hfp
  -- near the point the half-space and the line are kept
  have hev : ∀ᶠ z in 𝓝[R] (φ p), 0 ≤ g z 0 ∧ (z 0 = 0 → g z 0 = 0) := by
    have h1 : Tendsto φ.symm (𝓝[R] (φ p)) (𝓝 p) :=
      tendsto_map'_iff.1 (le_of_eq (map_extChartAt_symm_nhdsWithin_range p))
    have h2 : ∀ᶠ y in 𝓝 p, f y ∈ (chartAt (EuclideanHalfSpace 2) (f p)).source ∧
        y ∈ (chartAt (EuclideanHalfSpace 2) p).source ∧
          ((𝓡∂ 2).IsBoundaryPoint y → (𝓡∂ 2).IsBoundaryPoint (f y)) := by
      obtain ⟨Φ, hpΦ, hΦ⟩ := id hf
      filter_upwards [hf.contMDiffAt.continuousAt
          (chart_source_mem_nhds (EuclideanHalfSpace 2) (f p)),
        chart_source_mem_nhds (EuclideanHalfSpace 2) p, Φ.open_source.mem_nhds hpΦ] with y h1 h2 h3
      exact ⟨h1, h2, fun hy =>
        ((show IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f y from ⟨Φ, h3, hΦ⟩).isBoundaryPoint_iff
          (by simp)).1 hy⟩
    filter_upwards [h1.eventually h2, extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p] with z hz2
      hzt
    refine ⟨(hRmem _).1 (by simp [hg, writtenInExtChartAt, hR]), fun h0 => ?_⟩
    refine (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hz2.1).1 (hz2.2.2 ?_)
    rw [Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hz2.2.1]
    show φ (φ.symm z) 0 = 0
    rw [φ.right_inv hzt]
    exact h0
  -- along lines
  have hline : ∀ w : EuclideanSpace ℝ (Fin 2), ∀ s : Set ℝ,
      (∀ t ∈ s, φ p + t • w ∈ R) →
        HasDerivWithinAt (fun t : ℝ => g (φ p + t • w)) (T w) s 0 := fun w s hs => by
    have h := (hT.congr_of_eventuallyEq (f₁ := g) Filter.EventuallyEq.rfl rfl)
    rw [← add_zero (φ p), ← zero_smul ℝ w] at h
    have hd : HasDerivWithinAt (fun t : ℝ => φ p + t • w) w s 0 := by
      simpa using ((hasDerivWithinAt_id (0 : ℝ) s).smul_const w).const_add (φ p)
    exact h.comp_hasDerivWithinAt (0 : ℝ) hd hs
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1 with he₀
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1 with he₁
  have hmem₁ : ∀ t : ℝ, φ p + t • e₁ ∈ R := fun t => (hRmem _).2 (by simp [he₁, hz])
  have hd₁ : HasDerivAt (fun t : ℝ => g (φ p + t • e₁)) (T e₁) 0 :=
    (hline e₁ univ fun t _ => hmem₁ t).hasDerivAt univ_mem
  have htend : Tendsto (fun t : ℝ => φ p + t • e₁) (𝓝 0) (𝓝[R] (φ p)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using
      ((continuous_id.smul continuous_const).const_add (φ p)).tendsto (0 : ℝ),
      .of_forall hmem₁⟩
  have hT1 : T e₁ 0 = 0 := by
    have h1 : HasDerivAt (fun t : ℝ => g (φ p + t • e₁) 0) (T e₁ 0) 0 :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hd₁
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [htend.eventually hev] with t ht
    exact ht.2 (by simp [he₁, hz])
  have hTinj : Function.Injective T := (IsLocalDiffeomorphAt.bijective_mfderiv hf (by simp)).1
  have hT0 : 0 < T e₀ 0 := by
    refine lt_of_le_of_ne ?_ fun h => ?_
    · have h1 : HasDerivWithinAt (fun t : ℝ => g (φ p + t • e₀) 0) (T e₀ 0) (Ioi 0) 0 :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt).comp_hasDerivWithinAt (0 : ℝ)
          (hline e₀ _ fun t ht => (hRmem _).2 (by simp [he₀, hz, (mem_Ioi.1 ht).le]))
      have h3 := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1 h1
      refine ge_of_tendsto h3 ?_
      have h2 : Tendsto (fun t : ℝ => φ p + t • e₀) (𝓝[>] 0) (𝓝[R] (φ p)) :=
        tendsto_nhdsWithin_iff.2 ⟨(by simpa using
          ((continuous_id.smul continuous_const).const_add (φ p)).tendsto (0 : ℝ) :
            Tendsto _ _ _).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun t ht =>
            (hRmem _).2 (by simp [he₀, hz, (mem_Ioi.1 ht).le])⟩
      filter_upwards [h2.eventually hev, self_mem_nhdsWithin] with t ht ht0
      rw [slope_def_field, zero_smul, add_zero, hg0, sub_zero, sub_zero]
      exact div_nonneg ht.1 (mem_Ioi.1 ht0).le
    · have he : T e₀ 1 • e₁ = T e₁ 1 • e₀ → False := fun he => by
        have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) he
        simp [he₀, he₁] at h2
        have h3 : T e₁ = 0 := by
          have h4 : T e₁ 1 = 0 := h2.symm
          ext i; fin_cases i <;> simp [hT1, h4]
        simpa [he₁] using hTinj (h3.trans (map_zero T).symm)
      refine he (hTinj ?_)
      rw [map_smul, map_smul]
      ext i
      fin_cases i <;> simp [hT1, h, mul_comm]
  have hsplit : ∀ w : EuclideanSpace ℝ (Fin 2), T w = w 0 • T e₀ + w 1 • T e₁ := fun w => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext i
    fin_cases i <;> simp [he₀, he₁]
  refine ⟨T e₀ 0, hT0, fun v => ?_, fun v hv hv0 => ?_⟩
  · show T (tangentCoord v) 0 = _
    rw [hsplit]
    simp [hT1, mul_comm]
  have hG : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) (fun x => extChartAt (𝓡∂ 2) (f p) (f x) 1) p
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp T) := by
    refine ⟨ContinuousAt.comp (g := fun z : EuclideanSpace ℝ (Fin 2) => z 1)
      (PiLp.continuous_apply 2 _ (1 : Fin 2)).continuousAt
        ((continuousAt_extChartAt (f p)).comp hf.contMDiffAt.continuousAt), ?_⟩
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]
    exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasFDerivWithinAt _ hT
  refine eventually_sign_along_boundary hG hp hv fun e => ?_
  have h3 : T (tangentCoord v) = 0 := by
    ext i
    fin_cases i
    · show T (tangentCoord v) 0 = 0
      rw [hsplit]
      simp [hT1, hv]
    · exact e
  exact hv0 (hTinj (h3.trans (map_zero T).symm))

/-- A local diffeomorphism which preserves orientation keeps the positive boundary vectors. -/
theorem isBoundaryPositive_mfderiv_iff (hf : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ f p)
    (ho : oX.PreservesAt oY f p) (hp : p ∈ (𝓡∂ 2).boundary X) {v : TangentSpace (𝓡∂ 2) p} :
    IsBoundaryPositive oY (f p) (mfderiv (𝓡∂ 2) (𝓡∂ 2) f p v) ↔ IsBoundaryPositive oX p v := by
  obtain ⟨c, hc, hcv, -⟩ := exists_coord_mfderiv_of_isLocalDiffeomorphAt hf hp
  refine and_congr ?_ ⟨fun hY n hn => (isPositivePair_mfderiv_iff ho).1 (hY _ ?_),
    fun hX n hn => ?_⟩
  · rw [hcv]
    simp [hc.ne']
  · rw [hcv]
    exact mul_pos hc hn
  · obtain ⟨n, rfl⟩ := (IsLocalDiffeomorphAt.bijective_mfderiv hf (by simp)).2 n
    refine (isPositivePair_mfderiv_iff ho).2 (hX n ?_)
    rw [hcv] at hn
    exact pos_of_mul_pos_right hn hc.le

end DefectTQFT.FRS

end
