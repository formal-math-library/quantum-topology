import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc
import Canon.Lemmas.BordismPresentation.StringNet.Normal.RimChange
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Germ
import Canon.Lemmas.BordismPresentation.StringNet.Cells.RimLine
import Canon.Lemmas.BordismPresentation.StringNet.Cells.Sides

/-!
# A square at a vertex

In a chart at a vertex every dart there starts along a segment, and near the vertex there is
nothing else of the skeleton. So a small square round the vertex, turned so that no segment
points at a corner, is met by the skeleton in a ray from its centre for every dart.

## Main definitions and results

* `BordismPresentation.StringNets.IsVertexSquare`: such a square, with some room round it.
* `BordismPresentation.StringNets.eventually_isVertexSquare`: small squares in given coordinates.
* `BordismPresentation.StringNets.exists_isVertexSquare_ray`: it exists in every neighbourhood, and
  a given path from the vertex may be a ray, too.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s t

/-- A turn after which none of finitely many directions points at a corner of the square. -/
theorem exists_turn {ι : Type*} [Finite ι] (u : ι → ℂ) :
    ∃ ω : ℂ, ω ≠ 0 ∧ ∀ i, u i ≠ 0 → |(u i / ω).re| ≠ |(u i / ω).im| := by
  obtain ⟨k, hk⟩ := ((finite_range fun i => ((u i).im - (u i).re) / ((u i).im + (u i).re)).union
    (finite_range fun i => ((u i).im + (u i).re) / ((u i).re - (u i).im))).exists_notMem
  simp only [mem_union, mem_range, not_or, not_exists] at hk
  refine ⟨⟨1, k⟩, fun e => by simpa using congrArg Complex.re e, fun i hi h => ?_⟩
  have hne : (u i).re ≠ 0 ∨ (u i).im ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hi (Complex.ext hc.1 hc.2)
  have hn : (1 : ℝ) + k * k ≠ 0 := by nlinarith [mul_self_nonneg k]
  simp only [Complex.div_re, Complex.div_im, Complex.normSq_mk, mul_one] at h
  rw [← add_div, ← sub_div, abs_div, abs_div, div_left_inj' (abs_ne_zero.2 hn)] at h
  rcases abs_eq_abs.1 h with e | e
  · refine hk.1 i ?_
    have h1 : (u i).im + (u i).re ≠ 0 := fun h0 => by
      have h3 : k * (u i).im + k * (u i).re = 0 := by rw [← mul_add, h0, mul_zero]
      rcases hne with h2 | h2 <;> apply h2 <;> linarith
    rw [div_eq_iff h1]
    linarith
  · refine hk.2 i ?_
    have h1 : (u i).re - (u i).im ≠ 0 := fun h0 => by
      have h3 : k * (u i).re - k * (u i).im = 0 := by rw [← mul_sub, h0, mul_zero]
      rcases hne with h2 | h2 <;> apply h2 <;> linarith
    rw [div_eq_iff h1]
    linarith

/-- A ray from the centre that points at no corner leaves the square inside one of its sides. -/
theorem exists_rim_exit {w : ℂ} (hw : |w.re| ≠ |w.im|) :
    ∃ (m : Fin 4) (τ l : ℝ), τ ∈ Ioo ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4) ∧ 0 < l ∧
      rim τ = squareCentre + l • w ∧
      ∀ r, 0 ≤ r → squareCentre + r • w ∈ unitSquare → r ≤ l := by
  set n := max |w.re| |w.im| with hn
  have hn0 : 0 < n := by
    rcases lt_or_gt_of_ne hw with h | h
    · exact lt_max_of_lt_right ((abs_nonneg _).trans_lt h)
    · exact lt_max_of_lt_left ((abs_nonneg _).trans_lt h)
  set l := (2 * n)⁻¹ with hl
  have hl0 : 0 < l := by positivity
  have hln : l * n = 1 / 2 := by rw [hl]; field_simp
  have hre : (squareCentre + l • w).re = 1 / 2 + l * w.re := by simp [squareCentre]
  have him : (squareCentre + l • w).im = 1 / 2 + l * w.im := by simp [squareCentre]
  have hmax : ∀ r, 0 ≤ r → squareCentre + r • w ∈ unitSquare → r ≤ l := by
    intro r hr h
    obtain ⟨⟨a, b⟩, c, d⟩ := h
    simp [squareCentre] at a b c d
    have : r * n ≤ 1 / 2 := by
      rw [hn, mul_max_of_nonneg _ _ hr]
      refine max_le ?_ ?_ <;> rw [← abs_of_nonneg hr, ← abs_mul, abs_le] <;>
        constructor <;> linarith
    nlinarith
  have h1 : |l * w.re| ≤ 1 / 2 ∧ |l * w.im| ≤ 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hl0, ← hln]
    exact ⟨mul_le_mul_of_nonneg_left (le_max_left _ _) hl0.le,
      mul_le_mul_of_nonneg_left (le_max_right _ _) hl0.le⟩
  rw [abs_le, abs_le] at h1
  obtain ⟨⟨hx0, hx1⟩, hy0, hy1⟩ := h1
  have hne : |l * w.re| ≠ |l * w.im| := by
    rw [abs_mul, abs_mul]
    exact fun e => hw (mul_left_cancel₀ (abs_ne_zero.2 hl0.ne') e)
  have hside : |l * w.re| = 1 / 2 ∨ |l * w.im| = 1 / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hl0, ← hln]
    rcases max_choice |w.re| |w.im| with h | h
    · exact .inl (by rw [hn, h])
    · exact .inr (by rw [hn, h])
  have hlt : ∀ {x y : ℝ}, |x| = 1 / 2 → |y| ≤ 1 / 2 → |y| ≠ |x| → y ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
    fun hx hy hxy => abs_lt.1 (lt_of_le_of_ne hy fun e => hxy (e.trans hx.symm))
  rcases hside with h | h
  · have hy := hlt h (abs_le.2 ⟨hy0, hy1⟩) hne.symm
    rcases (abs_eq (by norm_num)).1 h with e | e
    · have hτ : (3 / 2 + l * w.im) / 4 ∈ Ioo (((1 : Fin 4).1 : ℝ) / 4)
          ((((1 : Fin 4).1 : ℝ) + 1) / 4) := by
        norm_num; constructor <;> linarith [hy.1, hy.2]
      refine ⟨1, _, l, hτ, hl0, ?_, hmax⟩
      rw [rim_quarter 1 (Ioo_subset_Icc_self hτ)]
      apply Complex.ext <;> simp only [hre, him] <;> simp <;> linarith
    · have hτ : (7 / 2 - l * w.im) / 4 ∈ Ioo (((3 : Fin 4).1 : ℝ) / 4)
          ((((3 : Fin 4).1 : ℝ) + 1) / 4) := by
        norm_num; constructor <;> linarith [hy.1, hy.2]
      refine ⟨3, _, l, hτ, hl0, ?_, hmax⟩
      rw [rim_quarter 3 (Ioo_subset_Icc_self hτ)]
      apply Complex.ext <;> simp only [hre, him] <;> simp <;> linarith
  · have hx := hlt h (abs_le.2 ⟨hx0, hx1⟩) hne
    rcases (abs_eq (by norm_num)).1 h with e | e
    · have hτ : (5 / 2 - l * w.re) / 4 ∈ Ioo (((2 : Fin 4).1 : ℝ) / 4)
          ((((2 : Fin 4).1 : ℝ) + 1) / 4) := by
        norm_num; constructor <;> linarith [hx.1, hx.2]
      refine ⟨2, _, l, hτ, hl0, ?_, hmax⟩
      rw [rim_quarter 2 (Ioo_subset_Icc_self hτ)]
      apply Complex.ext <;> simp only [hre, him] <;> simp <;> linarith
    · have hτ : (1 / 2 + l * w.re) / 4 ∈ Ioo (((0 : Fin 4).1 : ℝ) / 4)
          ((((0 : Fin 4).1 : ℝ) + 1) / 4) := by
        norm_num; constructor <;> linarith [hx.1, hx.2]
      refine ⟨0, _, l, hτ, hl0, ?_, hmax⟩
      rw [rim_quarter 0 (Ioo_subset_Icc_self hτ)]
      apply Complex.ext <;> simp only [hre, him] <;> simp <;> linarith

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {D V E F : Type t} [Finite D]
  {σ : SurfaceOrientation S} {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}}

/-- Read in a chart at a vertex the darts there start along segments. -/
theorem exists_vertex_germs (Δ : CellDecomposition σ M base) (p : V)
    {e : OpenPartialHomeomorph S ℂ} (he : e ∈ σ.charts) (hpe : Δ.point p ∈ e.source) :
    ∃ (δ : D → ℝ) (u : D → ℂ),
      ∀ x, M.vert x = p → δ x ∈ Ioc (0 : ℝ) (1 / 4) ∧ u x ≠ 0 ∧
        ∀ r ∈ Icc (0 : ℝ) (δ x), Δ.arc x r ∈ e.source ∧
          e (Δ.arc x r) = e (Δ.point p) + r • u x := by
  have key : ∀ x, ∃ (δ : ℝ) (u : ℂ), M.vert x = p → δ ∈ Ioc (0 : ℝ) (1 / 4) ∧ u ≠ 0 ∧
      ∀ r ∈ Icc (0 : ℝ) δ, Δ.arc x r ∈ e.source ∧
        e (Δ.arc x r) = e (Δ.point p) + r • u := fun x => by
    by_cases hx : M.vert x = p
    · have h0 : Δ.arc x 0 = Δ.point p := by rw [Δ.arc_zero, hx]
      obtain ⟨δ, hδ, -, u, hu⟩ := exists_segment_germ (Δ.isPLPath x) (σ.subset_maximalAtlas he)
        (t := 0) ⟨le_rfl, one_pos⟩ (by rwa [h0])
      have hu' : ∀ r ∈ Icc (0 : ℝ) (min δ (1 / 4)), Δ.arc x r ∈ e.source ∧
          e (Δ.arc x r) = e (Δ.point p) + r • u := fun r hr => by
        simpa [h0] using hu r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
      have hδ' : 0 < min δ (1 / 4) := lt_min hδ (by norm_num)
      refine ⟨min δ (1 / 4), u, fun _ => ⟨⟨hδ', min_le_right _ _⟩, fun hu0 => ?_, hu'⟩⟩
      -- a path that stood still would stay at the vertex
      obtain ⟨hs, he'⟩ := hu' _ (right_mem_Icc.2 hδ'.le)
      rw [hu0, smul_zero, add_zero] at he'
      exact Δ.arc_notMem x _ ⟨hδ', (min_le_right _ _).trans_lt (by norm_num)⟩
        ⟨p, (e.injOn hs hpe he').symm⟩
    · exact ⟨1, 0, fun h => absurd h hx⟩
  choose δ u hu using key
  exact ⟨δ, u, hu⟩

/-- Near a vertex the skeleton consists of the starts of the darts there. -/
theorem exists_skeleton_nhds [T2Space S] (Δ : CellDecomposition σ M base) (p : V) {δ : D → ℝ}
    (hδ : ∀ x, M.vert x = p → 0 < δ x) :
    ∃ O ∈ 𝓝 (Δ.point p), ∀ q ∈ O, q ∈ Δ.skeleton →
      q = Δ.point p ∨ ∃ x, M.vert x = p ∧ ∃ r ∈ Ioo (0 : ℝ) (δ x), q = Δ.arc x r := by
  classical
  let lo : D → ℝ := fun d => if M.vert d = p then δ d else 0
  let hi : D → ℝ := fun d => if M.vert (M.flip d) = p then 1 - δ (M.flip d) else 1
  have : Finite V := Finite.of_surjective _ M.vert_surjective
  set K : Set S := (range Δ.point \ {Δ.point p}) ∪
    ⋃ d, Δ.arc d '' (Icc (0 : ℝ) 1 ∩ Icc (lo d) (hi d)) with hK
  have hKc : IsClosed K := ((finite_range Δ.point).sdiff.isClosed).union
    (isClosed_iUnion_of_finite fun d => ((isCompact_Icc.inter_right
      isClosed_Icc).image_of_continuousOn ((continuousOn_iff_continuous_domRestrict.2
        (Δ.isPLPath d).1).mono inter_subset_left)).isClosed)
  refine ⟨Kᶜ, hKc.isOpen_compl.mem_nhds ?_, fun q hq hsk => ?_⟩
  · rintro (⟨-, h⟩ | h)
    · exact h rfl
    · obtain ⟨d, r, ⟨⟨hr0, hr1⟩, hlo, hhi⟩, hr⟩ := mem_iUnion.1 h
      rcases eq_or_lt_of_le hr0 with rfl | hr0
      · have hd : M.vert d = p := Δ.point_injective (by rw [← Δ.arc_zero, hr])
        simp only [lo, if_pos hd] at hlo
        linarith [hδ d hd]
      rcases eq_or_lt_of_le hr1 with rfl | hr1
      · have hd : M.vert (M.flip d) = p := Δ.point_injective (by
          rw [← Δ.arc_zero, Δ.arc_flip d 0 ⟨le_rfl, zero_le_one⟩, sub_zero, hr])
        simp only [hi, if_pos hd] at hhi
        linarith [hδ _ hd]
      exact Δ.arc_notMem d r ⟨hr0, hr1⟩ ⟨p, hr.symm⟩
  · rcases hsk with h | h
    · exact .inl (by_contra fun hne => hq (.inl ⟨h, hne⟩))
    obtain ⟨d, r, hr, rfl⟩ := mem_iUnion.1 h
    by_cases h1 : r ∈ Icc (lo d) (hi d)
    · exact absurd (.inr (mem_iUnion.2 ⟨d, r, ⟨hr, h1⟩, rfl⟩)) hq
    rcases not_and_or.1 h1 with h1 | h1 <;> rw [not_le] at h1
    · by_cases hd : M.vert d = p
      · simp only [lo, if_pos hd] at h1
        rcases eq_or_lt_of_le hr.1 with rfl | h0
        · exact .inl (by rw [Δ.arc_zero, hd])
        · exact .inr ⟨d, hd, r, ⟨h0, h1⟩, rfl⟩
      · simp only [lo, if_neg hd] at h1
        linarith [hr.1]
    · by_cases hd : M.vert (M.flip d) = p
      · simp only [hi, if_pos hd] at h1
        rcases eq_or_lt_of_le hr.2 with rfl | h2
        · refine .inl ?_
          rw [← hd, ← Δ.arc_zero, Δ.arc_flip d 0 ⟨le_rfl, zero_le_one⟩, sub_zero]
        · refine .inr ⟨M.flip d, hd, 1 - r, ⟨by linarith, by linarith⟩, ?_⟩
          rw [Δ.arc_flip d _ ⟨by linarith, by linarith [hr.1]⟩, sub_sub_cancel]
      · simp only [hi, if_neg hd] at h1
        linarith [hr.2]

/-- The square is in a ball round its centre. -/
theorem unitSquare_subset_ball : unitSquare ⊆ Metric.ball squareCentre 2 :=
  fun z ⟨⟨a1, a2⟩, a3, a4⟩ => by
    rw [Metric.mem_ball, dist_eq_norm]
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have h1 : |(z - squareCentre).re| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> simp [squareCentre] <;> linarith
    have h2 : |(z - squareCentre).im| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> simp [squareCentre] <;> linarith
    linarith

/-- A square round the vertex `p`, with some room round it, which the skeleton meets in one ray
from the centre for every dart at `p`, each leaving it inside one of its sides. -/
structure IsVertexSquare (Δ : CellDecomposition σ M base) (p : V) (h : ℂ → S)
    (time place : D → ℝ) : Prop where
  disc_comp : ∀ A : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det A.linear →
    MapsTo A unitSquare (Metric.ball squareCentre 2) → IsEmbeddedDisc σ univ (h ∘ A)
  disc : IsEmbeddedDisc σ univ h
  centre : h squareCentre = Δ.point p
  inter_points : h '' unitSquare ∩ range Δ.point = {Δ.point p}
  time_mem : ∀ x, M.vert x = p → ∃ m : Fin 4,
    time x ∈ Ioo ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4)
  place_mem : ∀ x, M.vert x = p → place x ∈ Ioo (0 : ℝ) (1 / 4)
  ray : ∀ x, M.vert x = p → ∀ r ∈ Icc (0 : ℝ) 2,
    Δ.arc x (place x * r) = h (AffineMap.lineMap squareCentre (rim (time x)) r)
  mem_skeleton : ∀ z ∈ unitSquare, h z ∈ Δ.skeleton →
    ∃ x, M.vert x = p ∧ z ∈ segment ℝ squareCentre (rim (time x))

/-- The affine copy of the plane that takes the centre of the square to `c` and the differences
from it to those of the linear map `ρ T`. -/
noncomputable def scaledMap (c : ℂ) (T : ℂ →ₗ[ℝ] ℂ) (ρ : ℝ) : ℂ →ᵃ[ℝ] ℂ :=
  AffineMap.const ℝ ℂ (c - ρ • T squareCentre) + (ρ • T).toAffineMap

theorem scaledMap_apply (c : ℂ) (T : ℂ →ₗ[ℝ] ℂ) (ρ : ℝ) (z : ℂ) :
    scaledMap c T ρ (squareCentre + z) = c + ρ • T z := by
  simp [scaledMap]
  ring

/-- Small copies are in a neighbourhood. -/
theorem eventually_mapsTo_scaledMap {c : ℂ} (T : ℂ →ₗ[ℝ] ℂ) {N : Set ℂ} (hN : N ∈ 𝓝 c) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), MapsTo (scaledMap c T ρ) (Metric.closedBall squareCentre 2) N := by
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨B, hB⟩ := ((isCompact_closedBall (0 : ℂ) 2).image
    T.continuous_of_finiteDimensional).isBounded.exists_norm_le
  have hB0 : 0 ≤ B := by simpa using hB 0 ⟨0, by simp, map_zero T⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < R / (B + 1) by positivity)] with ρ hρ z hz
  obtain ⟨w, rfl⟩ : ∃ w, z = squareCentre + w := ⟨z - squareCentre, by ring⟩
  refine hball ?_
  rw [Metric.mem_ball, dist_eq_norm, scaledMap_apply, add_sub_cancel_left, norm_smul,
    Real.norm_of_nonneg hρ.1.le]
  have h1 : ‖T w‖ ≤ B := hB _ ⟨w, by simpa [dist_eq_norm] using hz, rfl⟩
  have h2 := (lt_div_iff₀ (by positivity)).1 hρ.2
  nlinarith [hρ.1]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A path that is straight in the coordinates of a map of the plane is a ray in small copies. -/
theorem eventually_ray_scaledMap {κ : ℂ → S} {γ : ℝ → S} {c u : ℂ} {T : ℂ →ₗ[ℝ] ℂ} {δ l s : ℝ}
    (hδ : 0 < δ) (hγ : ∀ r ∈ Icc (0 : ℝ) δ, γ r = κ (c + r • T u)) (hl : 0 < l)
    (hs : rim s = squareCentre + l • u) {q : ℝ} (hq : 0 < q) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ρ * l ∈ Ioo 0 q ∧ ∀ r ∈ Icc (0 : ℝ) 2,
      γ (ρ * l * r) = κ (scaledMap c T ρ (AffineMap.lineMap squareCentre (rim s) r)) := by
  have h0 : 0 < min q (δ / 2) / l := div_pos (lt_min hq (half_pos hδ)) hl
  filter_upwards [Ioo_mem_nhdsGT h0] with ρ hρ
  have h1 := (lt_div_iff₀ hl).1 hρ.2
  have h2 := mul_pos hρ.1 hl
  refine ⟨⟨h2, h1.trans_le (min_le_left _ _)⟩, fun r hr => ?_⟩
  have h3 := h1.trans_le (min_le_right _ _)
  rw [hγ _ ⟨mul_nonneg h2.le hr.1, by nlinarith [hr.2]⟩, AffineMap.lineMap_apply_module', hs,
    add_sub_cancel_left, add_comm _ squareCentre, scaledMap_apply, smul_smul, map_smul, smul_smul]
  congr 3
  ring

/-- **Small squares in the coordinates of a map of the plane**, when the darts at a vertex, read
there, start along segments, none of which points at a corner of the squares. -/
theorem eventually_isVertexSquare [T2Space S] (Δ : CellDecomposition σ M base) (p : V)
    {κ : ℂ → S} {N : Set ℂ} {c : ℂ} (hN : N ∈ 𝓝 c) (hκ : InjOn κ N) (hκc : ContinuousAt κ c)
    (hc : κ c = Δ.point p) (hdisc : ∀ A : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det A.linear →
      MapsTo A unitSquare N → IsEmbeddedDisc σ univ (κ ∘ A))
    {T : ℂ →ₗ[ℝ] ℂ} (hT : 0 < LinearMap.det T) {δ : D → ℝ} {u : D → ℂ}
    (hu : ∀ x, M.vert x = p → δ x ∈ Ioc (0 : ℝ) 1 ∧ |(u x).re| ≠ |(u x).im| ∧
      ∀ r ∈ Icc (0 : ℝ) (δ x), c + r • T (u x) ∈ N ∧ Δ.arc x r = κ (c + r • T (u x))) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ time place, IsVertexSquare Δ p (κ ∘ scaledMap c T ρ) time place := by
  choose! m time l ht hl hrim hmax using fun x (hx : M.vert x = p) =>
    exists_rim_exit (hu x hx).2.1
  obtain ⟨O, hO, hsk⟩ := exists_skeleton_nhds Δ p (δ := δ) fun x hx => (hu x hx).1.1
  have hq : (0 : ℝ) < 1 / 4 := by norm_num
  filter_upwards [eventually_mapsTo_scaledMap T (inter_mem hN (hκc (hc.symm ▸ hO))),
    self_mem_nhdsWithin, eventually_all.2 fun x => eventually_imp_distrib_left.2
      fun hx : M.vert x = p => eventually_ray_scaledMap (hu x hx).1.1
        (fun r hr => ((hu x hx).2.2 r hr).2) (hl x hx) (hrim x hx) hq]
    with ρ hmap (hρ : 0 < ρ) hray
  set L := scaledMap c T ρ with hLdef
  have hL : ∀ z, L (squareCentre + z) = c + ρ • T z := scaledMap_apply c T ρ
  have hLc : L squareCentre = c := by simpa using hL 0
  have hdet : 0 < LinearMap.det L.linear := by
    have : L.linear = ρ • T := by simp [hLdef, scaledMap]
    rw [this, LinearMap.det_smul]
    positivity
  have hLinj : Function.Injective L := (AffineMap.linear_injective_iff L).1
    (LinearMap.equivOfDetNeZero L.linear hdet.ne').injective
  have hsq := unitSquare_subset_ball.trans Metric.ball_subset_closedBall
  have hcomp : ∀ A : ℂ →ᵃ[ℝ] ℂ, 0 < LinearMap.det A.linear →
      MapsTo A unitSquare (Metric.closedBall squareCentre 2) →
      IsEmbeddedDisc σ univ ((κ ∘ L) ∘ A) := fun A hA hAm => hdisc (L.comp A)
    (by rw [AffineMap.comp_linear, LinearMap.det_comp]; exact mul_pos hdet hA)
    fun z hz => (hmap (hAm hz)).1
  refine ⟨time, fun x => ρ * l x,
    fun A hA hAm => hcomp A hA fun z hz => Metric.ball_subset_closedBall (hAm hz),
    by simpa using hcomp (AffineMap.id ℝ ℂ) (by simp) hsq, (congrArg κ hLc).trans hc, ?_,
    fun x hx => ⟨m x, ht x hx⟩, fun x hx => (hray x hx).1, fun x hx => (hray x hx).2,
    fun z hz hsz => ?_⟩
  · refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨⟨squareCentre, ⟨⟨by norm_num [squareCentre],
      by norm_num [squareCentre]⟩, by norm_num [squareCentre], by norm_num [squareCentre]⟩,
      (congrArg κ hLc).trans hc⟩, p, rfl⟩)
    rintro _ ⟨⟨z, hz, rfl⟩, hzp⟩
    rcases hsk _ (hmap (hsq hz)).2 (.inl hzp) with h | ⟨x, hx, r, hr, h⟩
    · exact h
    · exact absurd (h ▸ hzp) (Δ.arc_notMem x r ⟨hr.1, hr.2.trans_le (hu x hx).1.2⟩)
  · obtain ⟨hzN, hzO⟩ := hmap (hsq hz)
    rcases hsk _ hzO hsz with h | ⟨x, hx, r, hr, h⟩
    · obtain ⟨d, hd⟩ := M.vert_surjective p
      refine ⟨d, hd, ?_⟩
      have hz0 : z = squareCentre := hLinj ((hκ hzN (mem_of_mem_nhds hN)
        (h.trans hc.symm)).trans hLc.symm)
      rw [hz0]
      exact left_mem_segment ℝ _ _
    · refine ⟨x, hx, ?_⟩
      obtain ⟨hr1, hr2⟩ := (hu x hx).2.2 r (Ioo_subset_Icc_self hr)
      have hz1 : z = squareCentre + (r / ρ) • u x := hLinj <| by
        rw [hL, map_smul, smul_smul, mul_div_cancel₀ _ hρ.ne']
        exact hκ hzN hr1 (h.trans hr2)
      have hr' : r / ρ ≤ l x := hmax x hx _ (div_nonneg hr.1.le hρ.le) (hz1 ▸ hz)
      rw [segment_eq_image_lineMap]
      refine ⟨r / ρ / l x, ⟨div_nonneg (div_nonneg hr.1.le hρ.le) (hl x hx).le,
        (div_le_one (hl x hx)).2 hr'⟩, ?_⟩
      rw [AffineMap.lineMap_apply_module', hrim x hx, add_sub_cancel_left, smul_smul,
        div_mul_cancel₀ _ (hl x hx).ne', hz1, add_comm]

/-- **Every neighbourhood of a vertex holds such a square**, in which a given path from the vertex
is a ray, too. -/
theorem exists_isVertexSquare_ray [T2Space S] (Δ : CellDecomposition σ M base) (p : V) {O : Set S}
    (hO : O ∈ 𝓝 (Δ.point p)) {γ : ℝ → S} (hγ : IsPLPath γ) (hγ0 : γ 0 = Δ.point p)
    (hγp : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ≠ Δ.point p) :
    ∃ h time place, IsVertexSquare Δ p h time place ∧
      MapsTo h (Metric.closedBall squareCentre 2) O ∧ ∃ (m : Fin 4) (s q : ℝ),
        s ∈ Ioo ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4) ∧ q ∈ Ioo (0 : ℝ) (1 / 2) ∧
        ∀ r ∈ Icc (0 : ℝ) 2, γ (q * r) = h (AffineMap.lineMap squareCentre (rim s) r) := by
  obtain ⟨e, he, hpe⟩ := σ.exists_chart (Δ.point p)
  obtain ⟨δ, u, hu⟩ := exists_vertex_germs Δ p he hpe
  obtain ⟨δ', hδ', hδ1, u', hu'⟩ := exists_segment_germ hγ (σ.subset_maximalAtlas he)
    (t := 0) ⟨le_rfl, one_pos⟩ (by rwa [hγ0])
  simp only [zero_add, hγ0] at hδ1 hu'
  have hu0 : u' ≠ 0 := fun hu0 => by
    obtain ⟨hs, he'⟩ := hu' (δ' / 2) ⟨by linarith, by linarith⟩
    rw [hu0, smul_zero, add_zero] at he'
    exact hγp _ ⟨half_pos hδ', by linarith⟩ (e.injOn hs hpe he')
  obtain ⟨ω, hω, hturn⟩ := exists_turn fun x : Option D => x.elim u' u
  obtain ⟨m, s, l, hs, hl, hrim, -⟩ := exists_rim_exit (hturn none hu0)
  have hT : 0 < LinearMap.det (LinearMap.mulLeft ℝ ω) := by
    simpa [similarity] using det_similarity_linear_pos hω 0
  have hTu : ∀ u, LinearMap.mulLeft ℝ ω (u / ω) = u := fun u => mul_div_cancel₀ u hω
  have hγr := eventually_ray_scaledMap (κ := e.symm) (γ := γ) (c := e (Δ.point p)) (u := u' / ω)
    (T := LinearMap.mulLeft ℝ ω) hδ' (fun r hr => by
      obtain ⟨h1, h2⟩ := hu' r hr
      rw [hTu, ← h2, e.left_inv h1]) hl hrim (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨ρ, ⟨time, place, H⟩, hm, hray⟩ := ((eventually_isVertexSquare Δ p (κ := e.symm)
    (e.open_target.mem_nhds (e.map_source hpe)) e.symm.injOn
    (e.continuousAt_symm (e.map_source hpe)) (e.left_inv hpe)
    (fun A hA hm => isEmbeddedDisc_symm_comp he A hA hm (mapsTo_univ _ _)) hT
    (u := fun x => u x / ω) fun x hx => ⟨⟨(hu x hx).1.1, (hu x hx).1.2.trans (by norm_num)⟩,
      hturn (some x) (hu x hx).2.1, fun r hr => by
        obtain ⟨h1, h2⟩ := (hu x hx).2.2 r hr
        rw [hTu, ← h2]
        exact ⟨e.map_source h1, (e.left_inv h1).symm⟩⟩).and
    ((eventually_mapsTo_scaledMap (LinearMap.mulLeft ℝ ω)
      (e.continuousAt_symm (e.map_source hpe) (by rw [e.left_inv hpe]; exact hO))).and hγr)).exists
  exact ⟨_, time, place, H, hm, m, s, ρ * l, hs, hray⟩

/-- **Every neighbourhood of a vertex holds such a square.** -/
theorem exists_isVertexSquare [T2Space S] (Δ : CellDecomposition σ M base) (p : V) {O : Set S}
    (hO : O ∈ 𝓝 (Δ.point p)) :
    ∃ h time place, IsVertexSquare Δ p h time place ∧
      MapsTo h (Metric.closedBall squareCentre 2) O := by
  obtain ⟨d, rfl⟩ := M.vert_surjective p
  obtain ⟨h, time, place, H, hh, -⟩ := exists_isVertexSquare_ray Δ _ hO (Δ.isPLPath d)
    (Δ.arc_zero d) fun t ht e => Δ.arc_notMem d t ht ⟨_, e.symm⟩
  exact ⟨h, time, place, H, hh⟩

end BordismPresentation.StringNets
