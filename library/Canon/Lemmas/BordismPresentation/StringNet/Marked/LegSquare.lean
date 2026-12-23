import Canon.Lemmas.BordismPresentation.StringNet.Closed.CornerGeometry
import Canon.Lemmas.BordismPresentation.StringNet.Marked.DualLaws

/-!
# Squares round a marked point

Round a marked point there is a small square which the edge from the marked point leaves straight,
like the darts there, and every smaller copy of the square is of the same kind.

## Main definitions and results

* `BordismPresentation.StringNets.IsVertexSquare.shrink`: the smaller squares at a vertex.
* `BordismPresentation.StringNets.IsLegSquare`: a square round a marked point.
* `BordismPresentation.StringNets.exists_isLegSquare`: every neighbourhood holds one.
-/

namespace BordismPresentation.StringNets

open Set
open _root_.BordismPresentation.StringNet
open scoped Manifold

universe s t

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Δ : CellDecomposition σ M base} {p : V}
  {h : ℂ → S} {time place : D → ℝ} {r : ℝ}

/-- The square made smaller is in the square. -/
theorem homothety_mem_unitSquare (hr : r ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : z ∈ unitSquare) :
    AffineMap.homothety squareCentre r z ∈ unitSquare := by
  have := isPiece_unitSquare.convex.lineMap_mem (openUnitSquare_subset squareCentre_mem) hz hr
  rwa [AffineMap.homothety_eq_lineMap]

/-- A point of a ray in the square comes before its end. -/
theorem lineMap_mem_unitSquare {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : AffineMap.lineMap squareCentre (rim t) u ∈ unitSquare) : u ≤ 1 := by
  by_contra hu
  rw [not_le] at hu
  have hu0 : 0 < u := one_pos.trans hu
  refine (rim_mem ht).2 ?_
  have := homothety_mem_openUnitSquare (r := u⁻¹) ⟨(inv_pos.2 hu0).le, inv_lt_one_of_one_lt₀ hu⟩ h
  rwa [AffineMap.homothety_apply, AffineMap.lineMap_apply, vadd_vsub, smul_smul,
    inv_mul_cancel₀ hu0.ne', one_smul, vsub_vadd] at this

/-- **A smaller copy of a square at a vertex.** -/
theorem IsVertexSquare.shrink (H : IsVertexSquare Δ p h time place) (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsVertexSquare Δ p (h ∘ AffineMap.homothety squareCentre r) time fun x => place x * r where
  disc_comp A hA hm := by
    refine H.disc_comp ((AffineMap.homothety squareCentre r).comp A) ?_ fun z hz => ?_
    · rw [AffineMap.comp_linear, LinearMap.det_comp]
      exact mul_pos (det_homothety_pos hr.1) hA
    · have := hm hz
      rw [Metric.mem_ball, dist_eq_norm] at this ⊢
      rw [AffineMap.coe_comp, Function.comp_apply, AffineMap.homothety_apply, vsub_eq_sub,
        vadd_eq_add, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.1.le]
      nlinarith [norm_nonneg (A z - squareCentre), hr.2]
  disc := H.disc_comp _ (det_homothety_pos hr.1) fun z hz =>
    unitSquare_subset_ball (homothety_mem_unitSquare (Ioc_subset_Icc_self hr) hz)
  centre := by simpa using H.centre
  inter_points := by
    refine subset_antisymm (fun x hx => H.inter_points.subset ⟨?_, hx.2⟩)
      (singleton_subset_iff.2 ⟨⟨squareCentre, openUnitSquare_subset squareCentre_mem,
        by simpa using H.centre⟩, p, rfl⟩)
    obtain ⟨⟨z, hz, rfl⟩, -⟩ := hx
    exact mem_image_of_mem h (homothety_mem_unitSquare (Ioc_subset_Icc_self hr) hz)
  time_mem := H.time_mem
  place_mem x hx := by
    obtain ⟨a, b⟩ := H.place_mem x hx
    exact ⟨mul_pos a hr.1, by nlinarith [hr.2]⟩
  ray x hx s hs := by
    rw [mul_assoc, H.ray x hx (r * s) ⟨mul_nonneg hr.1.le hs.1, by nlinarith [hs.2, hr.2, hs.1]⟩,
      Function.comp_apply, AffineMap.homothety_apply, AffineMap.lineMap_apply,
      AffineMap.lineMap_apply, vadd_vsub, smul_smul]
  mem_skeleton z hz hs := by
    obtain ⟨x, hx, hzx⟩ :=
      H.mem_skeleton _ (homothety_mem_unitSquare (Ioc_subset_Icc_self hr) hz) hs
    refine ⟨x, hx, ?_⟩
    rw [segment_eq_image_lineMap] at hzx ⊢
    obtain ⟨u, hu, he⟩ := hzx
    have hz' : AffineMap.lineMap squareCentre (rim (time x)) (u / r) = z := by
      rw [AffineMap.homothety_apply, AffineMap.lineMap_apply] at he
      have he' := vadd_right_cancel _ he
      rw [AffineMap.lineMap_apply, div_eq_inv_mul, ← smul_smul, he', smul_smul,
        inv_mul_cancel₀ hr.1.ne', one_smul, vsub_vadd]
    exact ⟨u / r, ⟨div_nonneg hu.1 hr.1.le, lineMap_mem_unitSquare
      (Ioo_subset_Icc_self (H.time_mem_Ioo hx)) (hz' ▸ hz)⟩, hz'⟩

variable {Φ : Set F}

variable (Δ) in
/-- A square round the marked point of the face `f`: the edge from the marked point leaves it
straight, at the time `τ` of its rim and at the time `q` of the edge. -/
structure IsLegSquare (f : Φ) (h : ℂ → S) (time place : D → ℝ) (τ q : ℝ) : Prop
    extends IsVertexSquare Δ (M.vert (base.1 f)) h time place where
  leg_time : ∃ m : Fin 4, τ ∈ Ioo ((m.1 : ℝ) / 4) (((m.1 : ℝ) + 1) / 4)
  leg_place : q ∈ Ioo (0 : ℝ) (1 / 2)
  leg : ∀ r ∈ Icc (0 : ℝ) 2, markedArc Δ f (q * r) = h (AffineMap.lineMap squareCentre (rim τ) r)

/-- **Every neighbourhood of a marked point holds such a square.** -/
theorem exists_isLegSquare [T2Space S] (Δ : CellDecomposition σ M base) (f : Φ) {O : Set S}
    (hO : O ∈ nhds (Δ.point (M.vert (base.1 f)))) :
    ∃ h time place τ q, IsLegSquare Δ f h time place τ q ∧
      MapsTo h (Metric.closedBall squareCentre 2) O := by
  obtain ⟨h, time, place, H, hO, m, τ, q, hτ, hq, hr⟩ := exists_isVertexSquare_ray Δ _ hO
    (isPLPath_markedArc Δ f) (markedArc_zero Δ f) fun t ht e => Δ.cell_notMem f _
      (smul_squareCentre_mem (s := t) ⟨ht.1, by linarith [ht.2]⟩) (.inl ⟨_, e.symm⟩)
  exact ⟨h, time, place, τ, q, ⟨H, ⟨m, hτ⟩, hq, hr⟩, hO⟩

/-- A smaller copy of a square round a marked point. -/
theorem IsLegSquare.shrink {f : Φ} {τ q : ℝ} (H : IsLegSquare Δ f h time place τ q)
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    IsLegSquare Δ f (h ∘ AffineMap.homothety squareCentre r) time (fun x => place x * r) τ
      (q * r) where
  toIsVertexSquare := H.toIsVertexSquare.shrink hr
  leg_time := H.leg_time
  leg_place := ⟨mul_pos H.leg_place.1 hr.1, by nlinarith [hr.2, H.leg_place.1, H.leg_place.2]⟩
  leg s hs := by
    rw [mul_assoc, H.leg (r * s) ⟨mul_nonneg hr.1.le hs.1, by nlinarith [hs.2, hr.2, hs.1]⟩,
      Function.comp_apply, AffineMap.homothety_apply, AffineMap.lineMap_apply,
      AffineMap.lineMap_apply, vadd_vsub, smul_smul]

end BordismPresentation.StringNets
