/-
The double of a compact 3-manifold with a straight seam.
-/
import Canon.Bridge.Proofs.StateSum.FourManifold.Uniqueness.Basic
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Topology.Metrizable.Urysohn

/-!
# The double of a compact 3-manifold with a straight seam

A compact smooth 3-manifold with boundary is the half of a compact metric space with charts in
`ℝ × ℝ²` whose changes are strictly differentiable, in which the boundary is straight and in
which each half carries complexes that are regular in the manifold to complexes of class `C¹`.

Route: the double is the set of pairs `(x, s)` with `|s|` the height of `x` in a collar; near the
seam the charts read `s` and the point of the boundary under `x`, elsewhere the manifold's charts.

## Main results

* `Manifold3.exists_straightDouble`
-/

noncomputable section

open Set Filter Topology Geometry Function
open scoped Manifold ContDiff

namespace Manifold3

namespace StraightDouble

/-- A collar of the boundary of `M` with parameters in a surface `B`. -/
structure BoundaryCollar (M B : Type) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B] where
  /-- The parametrisation. -/
  toFun : EuclideanHalfSpace 1 × B → M
  isLocalDiffeomorph : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ toFun
  isOpenEmbedding : IsOpenEmbedding toFun
  mem_boundary_iff : ∀ x, x ∈ (𝓡∂ 3).boundary M ↔ ∃ b, toFun (Manifold.halfLineMk 0, b) = x

variable {M B : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) B] (C : BoundaryCollar M B)

/-- The height in the collar, cut off at one. -/
def height : M → ℝ :=
  Function.extend C.toFun (fun q => min 1 (Manifold.halfLineCoord q.1)) fun _ => 1

theorem height_apply (q : EuclideanHalfSpace 1 × B) :
    height C (C.toFun q) = min 1 (Manifold.halfLineCoord q.1) :=
  C.isOpenEmbedding.injective.extend_apply _ _ q

theorem height_of_notMem {x : M} (hx : x ∉ range C.toFun) : height C x = 1 :=
  Function.extend_apply' _ _ _ hx

theorem height_nonneg (x : M) : 0 ≤ height C x := by
  by_cases hx : x ∈ range C.toFun
  · obtain ⟨q, rfl⟩ := hx
    rw [height_apply]
    exact le_min zero_le_one (Manifold.halfLineCoord_nonneg _)
  · rw [height_of_notMem C hx]
    exact zero_le_one

theorem exists_of_height_lt_one {x : M} (hx : height C x < 1) :
    ∃ q, C.toFun q = x ∧ Manifold.halfLineCoord q.1 = height C x := by
  by_cases h : x ∈ range C.toFun
  · obtain ⟨q, rfl⟩ := h
    rw [height_apply] at hx ⊢
    rcases min_lt_iff.1 hx with h1 | h1
    · exact absurd h1 (lt_irrefl 1)
    · exact ⟨q, rfl, (min_eq_right h1.le).symm⟩
  · rw [height_of_notMem C h] at hx
    exact absurd hx (lt_irrefl 1)

theorem height_eq_zero_iff {x : M} : height C x = 0 ↔ x ∈ (𝓡∂ 3).boundary M := by
  rw [C.mem_boundary_iff]
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨q, rfl, hq⟩ := exists_of_height_lt_one C (x := x) (h ▸ zero_lt_one)
    refine ⟨q.2, congrArg C.toFun (Prod.ext ?_ rfl)⟩
    rw [← Manifold.halfLineMk_coord q.1, hq, h]
  · rintro ⟨b, rfl⟩
    rw [height_apply, Manifold.halfLineCoord_mk_of_nonneg le_rfl, min_eq_right zero_le_one]

variable [T2Space M] [CompactSpace B]

theorem continuous_height : Continuous (height C) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range C.toFun
  · obtain ⟨q, rfl⟩ := hx
    rw [← C.isOpenEmbedding.continuousAt_iff]
    exact ((continuous_const.min (Manifold.continuous_halfLineCoord.comp continuous_fst)).congr
      fun p => (height_apply C p).symm).continuousAt
  · let K := C.toFun '' ((Manifold.halfLineMk '' Icc 0 1) ×ˢ (univ : Set B))
    have hK : IsCompact K := ((isCompact_Icc.image Manifold.continuous_halfLineMk).prod
      isCompact_univ).image C.isOpenEmbedding.continuous
    have hxK : x ∉ K := fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩
    refine continuousAt_const.congr (f := fun _ => (1 : ℝ))
      (eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds hxK) fun y hy => ?_)
    by_cases hy' : y ∈ range C.toFun
    · obtain ⟨q, rfl⟩ := hy'
      rw [height_apply]
      refine (min_eq_left (le_of_not_ge fun h => hy ⟨q, ⟨⟨_, ?_, Manifold.halfLineMk_coord _⟩,
        mem_univ _⟩, rfl⟩)).symm
      exact ⟨Manifold.halfLineCoord_nonneg _, h⟩
    · exact (height_of_notMem C hy').symm

/-- The double: the points of `M` with a sign, the seam carrying both. -/
abbrev Space : Type := {p : M × ℝ // |p.2| = height C p.1}

/-- The sign of a sheet. -/
def sgn : Bool → ℝ
  | true => 1
  | false => -1

/-- The two sheets. -/
def incl (σ : Bool) (x : M) : Space C :=
  ⟨(x, sgn σ * height C x), by cases σ <;> simp [sgn, abs_of_nonneg (height_nonneg C x)]⟩

theorem continuous_incl (σ : Bool) : Continuous (incl C σ) :=
  (continuous_id.prodMk (continuous_const.mul (continuous_height C))).subtype_mk _

omit [T2Space M] [CompactSpace B] in
theorem incl_injective (σ : Bool) : Injective (incl C σ) := fun _ _ h =>
  congrArg (fun p : Space C => p.1.1) h

omit [T2Space M] [CompactSpace B] in
theorem exists_incl_eq (p : Space C) : ∃ σ, incl C σ p.1.1 = p := by
  rcases le_total 0 p.1.2 with h | h
  · refine ⟨true, Subtype.ext (Prod.ext rfl ?_)⟩
    simp [incl, sgn, ← p.2, abs_of_nonneg h]
  · refine ⟨false, Subtype.ext (Prod.ext rfl ?_)⟩
    simp [incl, sgn, ← p.2, abs_of_nonpos h]

omit [T2Space M] [CompactSpace B] in
theorem incl_eq_of_pos {σ : Bool} {p : Space C} (h : 0 < sgn σ * p.1.2) :
    incl C σ p.1.1 = p := by
  refine Subtype.ext (Prod.ext rfl ?_)
  show sgn σ * height C p.1.1 = p.1.2
  rw [← p.2]
  cases σ <;> simp only [sgn, one_mul, neg_one_mul, neg_pos] at h ⊢
  · rw [abs_of_neg h, neg_neg]
  · exact abs_of_pos h

/-- The projection of an open sheet onto the part of `M` of positive height. -/
def sheet (σ : Bool) : OpenPartialHomeomorph (Space C) M where
  toFun p := p.1.1
  invFun := incl C σ
  source := {p | 0 < sgn σ * p.1.2}
  target := {x | 0 < height C x}
  map_source' p hp := by
    simp only [mem_ofPred_eq] at hp ⊢
    rw [← p.2]
    exact abs_pos.2 (right_ne_zero_of_mul hp.ne')
  map_target' x hx := by cases σ <;> simpa [incl, sgn] using hx
  left_inv' p hp := incl_eq_of_pos C hp
  right_inv' _ _ := rfl
  open_source := isOpen_lt continuous_const
    (continuous_const.mul (continuous_snd.comp continuous_subtype_val))
  open_target := isOpen_lt continuous_const (continuous_height C)
  continuousOn_toFun := (continuous_fst.comp continuous_subtype_val).continuousOn
  continuousOn_invFun := (continuous_incl C σ).continuousOn

variable (M) in
omit [T2Space M] in
/-- The chart at `x` as a map into the vectors, over the interior points. -/
def interiorChart (x : M) : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) where
  toFun := extChartAt (𝓡∂ 3) x
  invFun := (extChartAt (𝓡∂ 3) x).symm
  source := (extChartAt (𝓡∂ 3) x).source ∩ extChartAt (𝓡∂ 3) x ⁻¹' interior (range (𝓡∂ 3))
  target := (extChartAt (𝓡∂ 3) x).target ∩ interior (range (𝓡∂ 3))
  map_source' _ hy := ⟨(extChartAt (𝓡∂ 3) x).map_source hy.1, hy.2⟩
  map_target' z hz := ⟨(extChartAt (𝓡∂ 3) x).map_target hz.1,
    by rw [mem_preimage, (extChartAt (𝓡∂ 3) x).right_inv hz.1]; exact hz.2⟩
  left_inv' _ hy := (extChartAt (𝓡∂ 3) x).left_inv hy.1
  right_inv' _ hz := (extChartAt (𝓡∂ 3) x).right_inv hz.1
  open_source := isOpen_extChartAt_preimage' x isOpen_interior
  open_target := by
    rw [extChartAt_target, inter_assoc, inter_eq_right.2 interior_subset]
    exact ((chartAt (EuclideanHalfSpace 3) x).open_target.preimage
      (𝓡∂ 3).continuous_symm).inter isOpen_interior
  continuousOn_toFun := (continuousOn_extChartAt x).mono inter_subset_left
  continuousOn_invFun := (continuousOn_extChartAt_symm x).mono inter_subset_left

/-- Three-space split as a line and a plane. -/
def splitting : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
  .ofFinrankEq (by simp)

/-- The charts of the open sheets. -/
def sheetChart (i : Bool × M) :
    OpenPartialHomeomorph (Space C) (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  (sheet C i.1).trans ((interiorChart M i.2).trans splitting.toHomeomorph.toOpenPartialHomeomorph)

/-- Real numbers brought into `[-1, 1]`. -/
def clamp (s : ℝ) : ℝ := max (-1) (min 1 s)

theorem abs_clamp (s : ℝ) : |clamp s| = min 1 |s| := by
  rcases le_total 0 s with h | h
  · rw [clamp, abs_of_nonneg h, max_eq_right (by linarith [le_min zero_le_one h]),
      abs_of_nonneg (le_min zero_le_one h)]
  · rw [clamp, abs_of_nonpos h, min_eq_right (h.trans zero_le_one),
      abs_of_nonpos (max_le (by norm_num) h), ← min_neg_neg, neg_neg]

theorem clamp_of_mem {s : ℝ} (h : |s| < 1) : clamp s = s := by
  rw [clamp, min_eq_right (abs_lt.1 h).2.le, max_eq_right (abs_lt.1 h).1.le]

theorem continuous_clamp : Continuous clamp :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The parameters of the points of the collar. -/
def parameter [Nonempty B] : OpenPartialHomeomorph M (EuclideanHalfSpace 1 × B) :=
  (C.isOpenEmbedding.toOpenPartialHomeomorph C.toFun).symm

omit [T2Space M] [CompactSpace B] in
theorem parameter_apply [Nonempty B] (q : EuclideanHalfSpace 1 × B) :
    parameter C (C.toFun q) = q :=
  C.isOpenEmbedding.toOpenPartialHomeomorph_left_inv C.toFun

/-- The point of the double with parameters `(s, b)`. -/
def seamPoint (z : ℝ × B) : Space C :=
  ⟨(C.toFun (Manifold.halfLineMk |z.1|, z.2), clamp z.1), by
    rw [height_apply, Manifold.halfLineCoord_mk_of_nonneg (abs_nonneg _), abs_clamp]⟩

omit [T2Space M] [CompactSpace B] in
theorem continuous_seamPoint : Continuous (seamPoint C) :=
  ((C.isOpenEmbedding.continuous.comp
    ((Manifold.continuous_halfLineMk.comp continuous_fst.abs).prodMk continuous_snd)).prodMk
      (continuous_clamp.comp continuous_fst)).subtype_mk _

/-- The neighbourhood of the seam as a product. -/
def seam [Nonempty B] : OpenPartialHomeomorph (Space C) (ℝ × B) where
  toFun p := (p.1.2, (parameter C p.1.1).2)
  invFun := seamPoint C
  source := {p | |p.1.2| < 1}
  target := {z | |z.1| < 1}
  map_source' _ hp := hp
  map_target' z hz := by
    show |clamp z.1| < 1
    rwa [clamp_of_mem hz]
  left_inv' p hp := by
    simp only [mem_ofPred_eq] at hp
    obtain ⟨q, hq, hqs⟩ := exists_of_height_lt_one C (x := p.1.1) (p.2 ▸ hp)
    refine Subtype.ext (Prod.ext ?_ (clamp_of_mem hp))
    show C.toFun (Manifold.halfLineMk |p.1.2|, (parameter C p.1.1).2) = p.1.1
    rw [← hq, parameter_apply, p.2, ← hqs, Manifold.halfLineMk_coord]
  right_inv' z hz := by
    show (clamp z.1, (parameter C (C.toFun (Manifold.halfLineMk |z.1|, z.2))).2) = z
    rw [parameter_apply, clamp_of_mem hz]
  open_source := isOpen_lt (continuous_snd.comp continuous_subtype_val).abs continuous_const
  open_target := isOpen_lt continuous_fst.abs continuous_const
  continuousOn_toFun := by
    refine (continuous_snd.comp continuous_subtype_val).continuousOn.prodMk
      (continuous_snd.comp_continuousOn ((parameter C).continuousOn.comp
        (continuous_fst.comp continuous_subtype_val).continuousOn fun p hp => ?_))
    simp only [mem_ofPred_eq] at hp
    obtain ⟨q, hq, -⟩ := exists_of_height_lt_one C (x := p.1.1) (p.2 ▸ hp)
    rw [parameter, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨q, hq⟩
  continuousOn_invFun := (continuous_seamPoint C).continuousOn

/-- The charts about the seam. -/
def seamChart (b : B) : OpenPartialHomeomorph (Space C) (ℝ × EuclideanSpace ℝ (Fin 2)) :=
  haveI : Nonempty B := ⟨b⟩
  (seam C).trans ((OpenPartialHomeomorph.refl ℝ).prod (chartAt (EuclideanSpace ℝ (Fin 2)) b))

/-- The charts of the double. -/
def atlas : Set (OpenPartialHomeomorph (Space C) (ℝ × EuclideanSpace ℝ (Fin 2))) :=
  range (sheetChart C) ∪ range (seamChart C)

variable [IsManifold (𝓡∂ 3) ∞ M] [IsManifold (𝓡 2) ∞ B]

/-- The charts read on a sheet are smooth with injective differential. -/
theorem contMDiffAt_chart_incl {φ} (hφ : φ ∈ atlas C) (σ : Bool) (x : M)
    (hx : incl C σ x ∈ φ.source) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ (fun y => φ (incl C σ y)) x ∧
      Injective (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))
        (fun y => φ (incl C σ y)) x) := by
  rcases hφ with ⟨⟨τ, x₀⟩, rfl⟩ | ⟨b, rfl⟩
  · have hsrc : x ∈ (chartAt (EuclideanHalfSpace 3) x₀).source :=
      extChartAt_source (𝓡∂ 3) x₀ ▸ hx.2.1.1
    have hext : x ∈ (extChartAt (𝓡∂ 3) x₀).source := hx.2.1.1
    have he : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (extChartAt (𝓡∂ 3) x₀) x :=
      contMDiffAt_extChartAt' hsrc
    have heq : (fun y => sheetChart C (τ, x₀) (incl C σ y)) =
        splitting ∘ extChartAt (𝓡∂ 3) x₀ := rfl
    rw [heq]
    refine ⟨splitting.contDiff.contMDiff.contMDiffAt.comp x he, ?_⟩
    rw [mfderiv_comp x (splitting.contDiff.contMDiff.contMDiffAt.mdifferentiableAt (n := ∞)
      (by simp)) (he.mdifferentiableAt (by simp))]
    refine Injective.comp (g := mfderiv _ _ splitting _) ?_
      (isInvertible_mfderiv_extChartAt hext).injective
    rw [mfderiv_eq_fderiv, ← ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.fderiv]
    exact splitting.injective
  · have : Nonempty B := ⟨b⟩
    have hlt : height C x < 1 := by
      have h : |sgn σ * height C x| < 1 := hx.1
      cases σ <;> simpa [sgn, abs_of_nonneg (height_nonneg C x)] using h
    obtain ⟨q, hq, hqh⟩ := exists_of_height_lt_one C hlt
    subst hq
    have hq1 : Manifold.halfLineCoord q.1 < 1 := hqh ▸ hlt
    have hb : q.2 ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) b).source := by
      have h : (parameter C (C.toFun q)).2 ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) b).source :=
        hx.2.2
      rwa [parameter_apply] at h
    set F : M → ℝ × EuclideanSpace ℝ (Fin 2) := fun y => seamChart C b (incl C σ y) with hF
    set G : EuclideanHalfSpace 1 × B → ℝ × EuclideanSpace ℝ (Fin 2) := fun r =>
      (sgn σ * Manifold.halfLineCoord r.1, chartAt (EuclideanSpace ℝ (Fin 2)) b r.2) with hG
    have hFG : ∀ r : EuclideanHalfSpace 1 × B, Manifold.halfLineCoord r.1 < 1 →
        F (C.toFun r) = G r := fun r hr => by
      show (sgn σ * height C (C.toFun r),
        chartAt (EuclideanSpace ℝ (Fin 2)) b (parameter C (C.toFun r)).2) = G r
      rw [parameter_apply, height_apply, min_eq_right hr.le]
    have hev : ∀ᶠ r in 𝓝 q, Manifold.halfLineCoord r.1 < 1 :=
      (Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt.eventually_lt
        continuousAt_const hq1
    have hG₁ : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun r : EuclideanHalfSpace 1 × B => sgn σ * Manifold.halfLineCoord r.1) q :=
      contMDiffAt_const.mul (Manifold.contMDiff_halfLineCoord.contMDiffAt.comp q contMDiffAt_fst)
    have hψ : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (chartAt (EuclideanSpace ℝ (Fin 2)) b) q.2 :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b) hb
    have hG' : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ G q :=
      hG₁.prodMk_space (hψ.comp q contMDiffAt_snd)
    have hc := C.isLocalDiffeomorph q
    have hF' : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) ∞ F (C.toFun q) := by
      have hli : hc.localInverse (C.toFun q) = q :=
        hc.localInverse_left_inv hc.localInverse_mem_target
      refine ((hli.symm ▸ hG').comp (C.toFun q)
        hc.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      have hev' : ∀ᶠ y in 𝓝 (C.toFun q),
          Manifold.halfLineCoord (hc.localInverse y).1 < 1 :=
        hc.localInverse_contMDiffAt.continuousAt.eventually (hli.symm ▸ hev)
      filter_upwards [hev', hc.localInverse_open_source.mem_nhds hc.localInverse_mem_source]
        with y hy hys
      conv_lhs => rw [← hc.localInverse_right_inv hys]
      exact hFG _ hy
    refine ⟨hF', ?_⟩
    -- the differential after that of the collar is injective
    have hFd := hF'.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hcd := hc.contMDiffAt.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hGd := hG'.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
    have hchain : mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) G q =
        (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) F (C.toFun q)).comp
          (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) C.toFun q) := by
      rw [← mfderiv_comp q hFd hcd]
      exact EventuallyEq.mfderiv_eq (hev.mono fun r hr => (hFG r hr).symm)
    have hGinj : Injective (mfderiv ((𝓡∂ 1).prod (𝓡 2))
        𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) G q) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have h1 : mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ)
          (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2)) ∘ G) q v = 0 := by
        rw [mfderiv_comp q (ContinuousLinearMap.fst ℝ ℝ
          (EuclideanSpace ℝ (Fin 2))).hasMFDerivAt.mdifferentiableAt hGd,
          ContinuousLinearMap.comp_apply, hv, map_zero]
      have h2 : mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡 2)
          (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)) ∘ G) q v = 0 := by
        rw [mfderiv_comp q (ContinuousLinearMap.snd ℝ ℝ
          (EuclideanSpace ℝ (Fin 2))).hasMFDerivAt.mdifferentiableAt hGd,
          ContinuousLinearMap.comp_apply, hv, map_zero]
      let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := sgn σ • EuclideanSpace.proj (0 : Fin 1)
      have hcomp₁ : (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2)) ∘ G :
          EuclideanHalfSpace 1 × B → ℝ) =
          L ∘ ((𝓡∂ 1) ∘ Prod.fst) := rfl
      rw [hcomp₁, mfderiv_comp q L.hasMFDerivAt.mdifferentiableAt
          ((𝓡∂ 1).hasMFDerivAt.mdifferentiableAt.comp q mdifferentiableAt_fst),
        mfderiv_comp q (𝓡∂ 1).hasMFDerivAt.mdifferentiableAt mdifferentiableAt_fst,
        (𝓡∂ 1).hasMFDerivAt.mfderiv, mfderiv_fst, mfderiv_eq_fderiv, L.fderiv] at h1
      have hcomp₂ : (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2)) ∘ G :
          EuclideanHalfSpace 1 × B → EuclideanSpace ℝ (Fin 2)) =
          chartAt (EuclideanSpace ℝ (Fin 2)) b ∘ Prod.snd := rfl
      rw [hcomp₂, mfderiv_comp q (hψ.mdifferentiableAt (by simp)) mdifferentiableAt_snd,
        mfderiv_snd] at h2
      have hψinj : Injective (mfderiv (𝓡 2) (𝓡 2) (chartAt (EuclideanSpace ℝ (Fin 2)) b) q.2) :=
        ((mdifferentiable_chart b).mfderiv_bijective hb).1
      refine Prod.ext ?_ (hψinj (h2.trans (map_zero _).symm))
      have h0 : sgn σ * (v.1 : EuclideanSpace ℝ (Fin 1)) 0 = 0 := h1
      refine PiLp.ext fun i => ?_
      rw [Subsingleton.elim i 0]
      exact (mul_eq_zero.1 h0).resolve_left (by cases σ <;> norm_num [sgn])
    intro v w hvw
    let Φ := C.isLocalDiffeomorph.mfderivToContinuousLinearEquiv (by simp : (∞ : ℕ∞ω) ≠ 0) q
    have key : ∀ u, (mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) G q
        (Φ.symm u) : ℝ × EuclideanSpace ℝ (Fin 2)) =
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) F (C.toFun q) u := fun u =>
      (DFunLike.congr_fun hchain (Φ.symm u)).trans
        (congrArg (fun x => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) F (C.toFun q) x)
          (Φ.apply_symm_apply u))
    exact Φ.symm.injective (hGinj ((key v).trans (hvw.trans (key w).symm)))

/-- Off the seam the inverse of a chart is smooth. -/
theorem contMDiffAt_fst_symm {φ} (hφ : φ ∈ atlas C) {y} (hy : y ∈ φ.target)
    (hoff : (φ.symm y).1.2 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ 3) ∞ (fun z => (φ.symm z).1.1) y := by
  rcases hφ with ⟨⟨τ, x₀⟩, rfl⟩ | ⟨b, rfl⟩
  · have hz : splitting.symm y ∈ (extChartAt (𝓡∂ 3) x₀).target ∩ interior (range (𝓡∂ 3)) :=
      hy.1.2
    have h := (contMDiffWithinAt_extChartAt_symm_range (I := 𝓡∂ 3) (n := ∞) x₀ hz.1).contMDiffAt
      (mem_interior_iff_mem_nhds.1 hz.2)
    exact h.comp y splitting.symm.contDiff.contMDiff.contMDiffAt
  · have : Nonempty B := ⟨b⟩
    have hy₁ : |y.1| < 1 := hy.2
    have hy₂ : y.2 ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) b).target := hy.1.2
    have hne : y.1 ≠ 0 := by
      intro h0
      have : clamp y.1 ≠ 0 := hoff
      rw [clamp_of_mem hy₁] at this
      exact this h0
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡∂ 1) ∞
        (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => Manifold.halfLineMk |z.1|) y := by
      rw [Manifold.contMDiffAt_iff_halfLineCoord_comp]
      simp only [Manifold.halfLineCoord_mk_of_nonneg (abs_nonneg _)]
      exact ((contDiffAt_abs hne).comp y contDiffAt_fst).contMDiffAt
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞
        (fun z : ℝ × EuclideanSpace ℝ (Fin 2) =>
          (chartAt (EuclideanSpace ℝ (Fin 2)) b).symm z.2) y :=
      (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b) hy₂).comp y
        contDiffAt_snd.contMDiffAt
    exact C.isLocalDiffeomorph.contMDiff.contMDiffAt.comp y (h1.prodMk h2)

/-- The changes of charts are of class `C¹`. -/
theorem contDiffAt_change {φ} (hφ : φ ∈ atlas C) {ψ} (hψ : ψ ∈ atlas C) {p : Space C}
    (hp : p ∈ φ.source) (hp' : p ∈ ψ.source) : ContDiffAt ℝ 1 (ψ ∘ φ.symm) (φ p) := by
  by_cases h0 : p.1.2 = 0
  · -- on the seam both charts are charts about the seam
    rcases hφ with ⟨⟨τ, x₀⟩, rfl⟩ | ⟨b, rfl⟩
    · have h : 0 < sgn τ * p.1.2 := hp.1
      rw [h0, mul_zero] at h
      exact absurd h (lt_irrefl 0)
    rcases hψ with ⟨⟨τ, x₀⟩, rfl⟩ | ⟨b', rfl⟩
    · have h : 0 < sgn τ * p.1.2 := hp'.1
      rw [h0, mul_zero] at h
      exact absurd h (lt_irrefl 0)
    have : Nonempty B := ⟨b⟩
    set e := chartAt (EuclideanSpace ℝ (Fin 2)) b
    set e' := chartAt (EuclideanSpace ℝ (Fin 2)) b'
    have hb : (parameter C p.1.1).2 ∈ e.source := hp.2.2
    have hb' : (parameter C p.1.1).2 ∈ e'.source := hp'.2.2
    have hφp : seamChart C b p = (p.1.2, e (parameter C p.1.1).2) := rfl
    rw [hφp]
    have hfun : seamChart C b' ∘ (seamChart C b).symm =
        fun z : ℝ × EuclideanSpace ℝ (Fin 2) => (clamp z.1, e' (e.symm z.2)) := by
      funext z
      show (clamp z.1, e' (parameter C (C.toFun (Manifold.halfLineMk |z.1|, e.symm z.2))).2) = _
      rw [parameter_apply]
    have htrans : ContDiffAt ℝ 1 (e' ∘ e.symm) (e (parameter C p.1.1).2) := by
      have h : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (e' ∘ e.symm) (e (parameter C p.1.1).2) :=
        (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b') (by
          rwa [e.left_inv hb])).comp _
          (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas b)
            (e.map_source hb))
      exact (contMDiffAt_iff_contDiffAt.1 h).of_le (by simp)
    rw [hfun]
    refine ContDiffAt.prodMk (contDiffAt_fst.congr_of_eventuallyEq ?_)
      (htrans.comp (f := Prod.snd) (p.1.2, e (parameter C p.1.1).2) contDiffAt_snd)
    filter_upwards [(isOpen_lt continuous_fst.abs continuous_const).mem_nhds
      (show |(p.1.2, e (parameter C p.1.1).2).1| < (1 : ℝ) by simp [h0])] with z hz
    exact clamp_of_mem hz
  · obtain ⟨σ, hσ⟩ : ∃ σ, 0 < sgn σ * p.1.2 := by
      rcases lt_or_gt_of_ne h0 with h | h
      · exact ⟨false, by simp [sgn, h]⟩
      · exact ⟨true, by simp [sgn, h]⟩
    have hp0 : incl C σ p.1.1 = p := incl_eq_of_pos C hσ
    have hfst := contMDiffAt_fst_symm C hφ (φ.map_source hp) (by rwa [φ.left_inv hp])
    have hread := (contMDiffAt_chart_incl C hψ σ p.1.1 (hp0.symm ▸ hp')).1
    rw [show p.1.1 = (φ.symm (φ p)).1.1 by rw [φ.left_inv hp]] at hread
    have h := contMDiffAt_iff_contDiffAt.1 (hread.comp (φ p) hfst)
    refine (h.of_le (by simp)).congr_of_eventuallyEq ?_
    have hmem : φ.symm ⁻¹' {r | 0 < sgn σ * r.1.2} ∈ 𝓝 (φ p) := by
      refine (φ.continuousAt_symm (φ.map_source hp)).preimage_mem_nhds ?_
      rw [φ.left_inv hp]
      exact (isOpen_lt continuous_const
        (continuous_const.mul (continuous_snd.comp continuous_subtype_val))).mem_nhds hσ
    filter_upwards [hmem] with z hz
    simp only [Function.comp_apply]
    rw [incl_eq_of_pos C hz]

/-- The charts of the double have changes of class `C¹`. -/
theorem isC1Atlas : Canon.IsC1Atlas (atlas C) := by
  refine ⟨fun φ hφ ψ hψ p hp hp' => ?_⟩
  have h := (contDiffAt_change C hφ hψ hp hp').hasStrictFDerivAt (by simp)
  have h' := (contDiffAt_change C hψ hφ hp' hp).hasStrictFDerivAt (by simp)
  refine ⟨_, h, fun v w hvw => ?_⟩
  have hψp : (ψ ∘ φ.symm) (φ p) = ψ p := by rw [Function.comp_apply, φ.left_inv hp]
  rw [← hψp] at h'
  have hev : ((φ ∘ ψ.symm) ∘ (ψ ∘ φ.symm)) =ᶠ[𝓝 (φ p)] id := by
    have hmem : φ.symm ⁻¹' ψ.source ∈ 𝓝 (φ p) := by
      refine (φ.continuousAt_symm (φ.map_source hp)).preimage_mem_nhds ?_
      rw [φ.left_inv hp]
      exact ψ.open_source.mem_nhds hp'
    filter_upwards [hmem, φ.open_target.mem_nhds (φ.map_source hp)] with z hz hz'
    simp only [Function.comp_apply, id_eq]
    rw [ψ.left_inv hz, φ.right_inv hz']
  have hid := (h'.comp (φ p) h).hasFDerivAt.unique
    ((hasFDerivAt_id (φ p)).congr_of_eventuallyEq hev)
  have hv := DFunLike.congr_fun hid v
  have hw := DFunLike.congr_fun hid w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
  rw [← hv, ← hw, hvw]

/-- A complex regular in the charts of `M` gives one of class `C¹` on each sheet. -/
theorem isC1Complex_incl (σ : Bool) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : SimplicialComplex ℝ E) (f : E → M) (hfin : K.faces.Finite) (hinj : InjOn f K.space)
    (hcont : ContinuousOn f K.space)
    (hreg : ∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E),
      ∃ A : E →L[ℝ] EuclideanSpace ℝ (Fin 3),
        Canon.StrictWithin (fun y => extChartAt (𝓡∂ 3) (f x) (f y)) A
          (convexHull ℝ (s : Set E)) x ∧
          ∀ w ∈ vectorSpan ℝ (s : Set E), A w = 0 → w = 0) :
    Canon.IsC1Complex (atlas C) K (incl C σ ∘ f) := by
  refine ⟨hfin, (incl_injective C σ).comp_injOn hinj, (continuous_incl C σ).comp_continuousOn hcont,
    fun φ hφ s hs x hx hxφ => ?_⟩
  obtain ⟨A, hA, hAinj⟩ := hreg s hs x hx
  obtain ⟨hsm, hdinj⟩ := contMDiffAt_chart_incl C hφ σ (f x) hxφ
  set e := extChartAt (𝓡∂ 3) (f x)
  set F := fun u => φ (incl C σ (e.symm u)) with hF
  have hFd : ContDiffWithinAt ℝ 1 F (range (𝓡∂ 3)) (e (f x)) := by
    have h := (contMDiffAt_iff.1 hsm).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
    exact h.of_le (by simp)
  have hrange : e (f x) ∈ range (𝓡∂ 3) := mem_range_self _
  obtain ⟨D, hD, hD'⟩ :=
    Canon.StrictWithin.of_contDiffWithinAt (𝓡∂ 3).convex_range hrange hFd
  have hDinj : Injective D := by
    have h : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))
        (fun y => φ (incl C σ y)) (f x) = D := by
      rw [(hsm.mdifferentiableAt (by simp)).mfderiv]
      exact hD'.fderivWithin ((𝓡∂ 3).uniqueDiffOn _ hrange)
    rw [h] at hdinj
    exact hdinj
  have hu : Tendsto (fun y => e (f y)) (𝓝[convexHull ℝ (s : Set E)] x)
      (𝓝[range (𝓡∂ 3)] e (f x)) :=
    tendsto_nhdsWithin_iff.2 ⟨(hA.continuousWithinAt hx).tendsto,
      Eventually.of_forall fun y => mem_range_self _⟩
  have hcomp : Canon.StrictWithin (fun y => F (e (f y))) (D.comp A)
      (convexHull ℝ (s : Set E)) x := HasFDerivAtFilter.comp hD hA (hu.prodMap hu)
  refine ⟨D.comp A, hcomp.congr_of_eqOn
    (((hcont.mono (K.convexHull_subset_space hs)) x hx).preimage_mem_nhdsWithin
      (extChartAt_source_mem_nhds (I := 𝓡∂ 3) (f x))) fun y hy => ?_,
    fun w hw h0 => hAinj w hw (hDinj (h0.trans (map_zero D).symm))⟩
  simp only [hF, Function.comp_apply, e.left_inv hy]

end StraightDouble

open StraightDouble in
/-- **The double with a straight seam.** A compact smooth 3-manifold with boundary embeds twice
in a compact metric space with charts in `ℝ × ℝ²` of class `C¹`, the two copies meeting in the
boundary, which is straight in the charts; complexes regular in the charts of the manifold give
complexes of class `C¹` in both copies. -/
theorem exists_straightDouble {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] :
    ∃ (D : Type) (_ : MetricSpace D) (_ : CompactSpace D)
      (𝔄 : Set (OpenPartialHomeomorph D (ℝ × EuclideanSpace ℝ (Fin 2)))) (i j : M → D),
      Canon.IsC1Atlas 𝔄 ∧ IsEmbedding i ∧ IsEmbedding j ∧ range i ∪ range j = univ ∧
        range i ∩ range j = i '' (𝓡∂ 3).boundary M ∧ (∀ x ∈ (𝓡∂ 3).boundary M, i x = j x) ∧
        (∀ p, ∃ φ ∈ 𝔄, ∃ (O : Set D) (G : Type) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G)
          (_ : CompleteSpace G) (Λ : ℝ × EuclideanSpace ℝ (Fin 2) →L[ℝ] G) (a : G),
          IsOpen O ∧ p ∈ O ∧ O ⊆ φ.source ∧
            ∀ q ∈ O, q ∈ i '' (𝓡∂ 3).boundary M ↔ Λ (φ q) = a) ∧
        ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (K : SimplicialComplex ℝ E)
          (f : E → M), K.faces.Finite → InjOn f K.space → ContinuousOn f K.space →
          (∀ s ∈ K.faces, ∀ x ∈ convexHull ℝ (s : Set E), ∃ A : E →L[ℝ] EuclideanSpace ℝ (Fin 3),
            Canon.StrictWithin (fun y => extChartAt (𝓡∂ 3) (f x) (f y)) A
              (convexHull ℝ (s : Set E)) x ∧
              ∀ w ∈ vectorSpan ℝ (s : Set E), A w = 0 → w = 0) →
          Canon.IsC1Complex 𝔄 K (i ∘ f) ∧ Canon.IsC1Complex 𝔄 K (j ∘ f) := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 M
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) := Manifold.BoundaryChart.isManifold_boundary 3 M
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  obtain ⟨c, hc, hce, hc0, hci⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  let C : BoundaryCollar M ((𝓡∂ 3).boundary M) :=
    { toFun := c
      isLocalDiffeomorph := hc
      isOpenEmbedding := hce
      mem_boundary_iff := fun x => ⟨fun hx => ⟨⟨x, hx⟩, hc0 ⟨x, hx⟩⟩,
        fun ⟨b, hb⟩ => hb ▸ (hc0 b).symm ▸ b.2⟩ }
  have hsplit : ∀ p : Space C, p ∈ range (incl C true) ∪ range (incl C false) := fun p => by
    obtain ⟨σ, hσ⟩ := exists_incl_eq C p
    cases σ
    · exact .inr ⟨_, hσ⟩
    · exact .inl ⟨_, hσ⟩
  have hmem0 : ∀ p : Space C, p ∈ incl C true '' (𝓡∂ 3).boundary M ↔ p.1.2 = 0 := fun p => by
    refine ⟨?_, fun h => ⟨p.1.1, ?_, Subtype.ext (Prod.ext rfl ?_)⟩⟩
    · rintro ⟨x, hx, rfl⟩
      simp [incl, (height_eq_zero_iff C).2 hx]
    · rw [← height_eq_zero_iff C, ← p.2, h, abs_zero]
    · simp [incl, ← p.2, h]
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {v : EuclideanSpace ℝ (Fin 3) // 0 ≤ v 0})
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hcpt : CompactSpace (Space C) := ⟨by
    rw [← eq_univ_of_forall hsplit]
    exact (isCompact_range (continuous_incl C true)).union
      (isCompact_range (continuous_incl C false))⟩
  have : TopologicalSpace.MetrizableSpace (Space C) :=
    (IsEmbedding.subtypeVal (p := fun p : M × ℝ => |p.2| = height C p.1)).metrizableSpace
  refine ⟨Space C, TopologicalSpace.metrizableSpaceMetric (Space C), hcpt, atlas C, incl C true,
    incl C false, isC1Atlas C,
    ((continuous_incl C true).isClosedEmbedding (incl_injective C true)).isEmbedding,
    ((continuous_incl C false).isClosedEmbedding (incl_injective C false)).isEmbedding,
    eq_univ_of_forall hsplit, ?_, fun x hx => ?_, fun p => ?_,
    fun K f h₁ h₂ h₃ h₄ => ⟨isC1Complex_incl C true K f h₁ h₂ h₃ h₄,
      isC1Complex_incl C false K f h₁ h₂ h₃ h₄⟩⟩
  · ext p
    rw [hmem0]
    refine ⟨?_, fun h => ⟨⟨p.1.1, ?_⟩, ⟨p.1.1, ?_⟩⟩⟩
    · rintro ⟨⟨x, rfl⟩, y, hy⟩
      obtain rfl : y = x := congrArg (fun r : Space C => r.1.1) hy
      have h := congrArg (fun r : Space C => r.1.2) hy
      simp [incl, sgn] at h ⊢
      linarith
    · refine Subtype.ext (Prod.ext rfl ?_)
      simp [incl, ← p.2, h]
    · refine Subtype.ext (Prod.ext rfl ?_)
      simp [incl, ← p.2, h]
  · refine Subtype.ext (Prod.ext rfl ?_)
    simp [incl, (height_eq_zero_iff C).2 hx]
  · by_cases h0 : p.1.2 = 0
    · obtain ⟨b, hb⟩ := (C.mem_boundary_iff p.1.1).1
        ((height_eq_zero_iff C).1 (by rw [← p.2, h0, abs_zero]))
      have : Nonempty ((𝓡∂ 3).boundary M) := ⟨b⟩
      refine ⟨seamChart C b, .inr ⟨b, rfl⟩, (seamChart C b).source, ℝ, inferInstance,
        inferInstance, inferInstance, ContinuousLinearMap.fst ℝ ℝ _, 0,
        (seamChart C b).open_source, ⟨show |p.1.2| < 1 by simp [h0], mem_univ _, ?_⟩, Subset.rfl,
        fun q _ => hmem0 q⟩
      show (parameter C p.1.1).2 ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) b).source
      rw [← hb, parameter_apply]
      exact mem_chart_source _ b
    · obtain ⟨σ, hσ⟩ : ∃ σ, 0 < sgn σ * p.1.2 := by
        rcases lt_or_gt_of_ne h0 with h | h
        · exact ⟨false, by simp [sgn, h]⟩
        · exact ⟨true, by simp [sgn, h]⟩
      refine ⟨sheetChart C (σ, p.1.1), .inl ⟨_, rfl⟩, (sheetChart C (σ, p.1.1)).source, ℝ,
        inferInstance, inferInstance, inferInstance, 0, 1, (sheetChart C (σ, p.1.1)).open_source,
        ⟨hσ, ⟨mem_extChartAt_source p.1.1, ?_⟩, mem_univ _⟩, Subset.rfl, fun q hq => ?_⟩
      · by_contra hint
        refine h0 (abs_eq_zero.1 (p.2.trans ((height_eq_zero_iff C).2 ?_)))
        exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint p.1.1).2 hint
      · rw [hmem0]
        refine iff_of_false (fun h => ?_) (by simp)
        have hq' : 0 < sgn σ * q.1.2 := hq.1
        rw [h, mul_zero] at hq'
        exact lt_irrefl 0 hq'

end Manifold3
