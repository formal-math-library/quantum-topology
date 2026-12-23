/-
The open disc cut off by an arc with its ends on one boundary edge.
-/
import Canon.Bridge.Proofs.Export.Skein.ReturningArc.EdgeOrder
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlaneDiffeomorph
import Canon.Lemmas.Skein.TwoPunctures
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Skein.MullerBasis

/-!
# The open disc of a trivial arc

An arc that cuts off a topological half-disc inside an open set has its inner points in an open
subset of the interior diffeomorphic to the plane, and its ends on the boundary line of an
embedded oriented half-plane whose inner points lie in this plane.

## Main statement

* `Export.exists_plane_halfPlane`: the plane and the half-plane.
-/

noncomputable section

open Set Function Topology Filter
open Skein.HalfPlaneBoundary
open scoped Manifold ContDiff

namespace Export

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- A continuous injective map from the plane into a surface is an open map. -/
theorem isOpenMap_of_continuous_injective {γ : EuclideanSpace ℝ (Fin 2) → F} (hc : Continuous γ)
    (hi : Injective γ) : IsOpenMap γ := by
  intro U hU
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  set c := extChartAt (𝓡∂ 2) (γ v)
  set P := U ∩ γ ⁻¹' c.source
  have hP : IsOpen P := hU.inter ((isOpen_extChartAt_source (γ v)).preimage hc)
  have hW : IsOpen ((c ∘ γ) '' P) := Canon.isOpen_image_of_continuousOn_injOn hP
    ((continuousOn_extChartAt (γ v)).comp hc.continuousOn fun u hu => hu.2)
    fun u hu w hw huw => hi (c.injOn hu.2 hw.2 huw)
  refine mem_of_superset (((continuousOn_extChartAt (I := 𝓡∂ 2) (γ v)).isOpen_inter_preimage
    (isOpen_extChartAt_source (γ v)) hW).mem_nhds ⟨mem_extChartAt_source (γ v), ?_⟩) ?_
  · exact ⟨v, ⟨hv, mem_extChartAt_source (γ v)⟩, rfl⟩
  · rintro z ⟨hz, u, ⟨hu, hus⟩, huz⟩
    exact ⟨u, hu, c.injOn hus hz huz⟩

/-- The plane as the open rectangle `(0, 2) × (-2, 2)` of the half-plane. -/
def openBox (v : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 2 :=
  (𝓡∂ 2).symm !₂[2 * Real.sigmoid (v 0), 4 * Real.sigmoid (v 1) - 2]

/-- The coordinates of a point of the rectangle. -/
theorem openBox_val (v : EuclideanSpace ℝ (Fin 2)) :
    (openBox v).1 = !₂[2 * Real.sigmoid (v 0), 4 * Real.sigmoid (v 1) - 2] := by
  refine (𝓡∂ 2).right_inv ?_
  rw [range_modelWithCornersEuclideanHalfSpace]
  simpa using Real.sigmoid_nonneg (v 0)

/-- The rectangle is covered once. -/
theorem range_openBox : range openBox =
    {p | p.1 0 ∈ Ioo (0 : ℝ) 2 ∧ p.1 1 ∈ Ioo (-2 : ℝ) 2} := by
  ext p
  constructor
  · rintro ⟨v, rfl⟩
    simp only [mem_ofPred_eq, openBox_val, mem_Ioo, Matrix.cons_val_zero, Matrix.cons_val_one]
    have := Real.sigmoid_pos (v 0)
    have := Real.sigmoid_lt_one (v 0)
    have := Real.sigmoid_pos (v 1)
    have := Real.sigmoid_lt_one (v 1)
    constructor <;> constructor <;> linarith
  · rintro ⟨⟨h0, h0'⟩, ⟨h1, h1'⟩⟩
    obtain ⟨a, ha⟩ : p.1 0 / 2 ∈ range Real.sigmoid :=
      Real.range_sigmoid.symm ▸ ⟨by linarith, by linarith⟩
    obtain ⟨b, hb⟩ : (p.1 1 + 2) / 4 ∈ range Real.sigmoid :=
      Real.range_sigmoid.symm ▸ ⟨by linarith, by linarith⟩
    refine ⟨!₂[a, b], Subtype.ext ((openBox_val _).trans (PiLp.ext fun i => ?_))⟩
    fin_cases i <;> simp [ha, hb] <;> ring

/-- The rectangle is covered injectively. -/
theorem injective_openBox : Injective openBox := fun v w h => by
  have h' := congrArg Subtype.val h
  rw [openBox_val, openBox_val] at h'
  have h0 := congrFun (congrArg WithLp.ofLp h') 0
  have h1 := congrFun (congrArg WithLp.ofLp h') 1
  ext i
  fin_cases i
  · exact Real.sigmoid_injective (by simpa using h0)
  · exact Real.sigmoid_injective (by simpa using h1)

/-- The parametrisation of the rectangle is continuous. -/
theorem continuous_openBox : Continuous openBox :=
  (𝓡∂ 2).continuous_symm.comp (by fun_prop)

variable (o : Manifold.Orientation (𝓡∂ 2) F) {W : Set F} {x : ℝ → F}
  {ψ : EuclideanHalfSpace 2 → F}

/-- The inner points of an arc cutting off a half-disc inside an open set lie in a plane of the
interior, and its ends on the boundary line of a half-plane with inner points in this plane. -/
theorem exists_plane_halfPlane (hW : IsOpen W) (hx : ContinuousOn x (Icc 0 1))
    (hxb : ∀ t ∈ Icc (0 : ℝ) 1, (x t ∈ (𝓡∂ 2).boundary F ↔ t = 0 ∨ t = 1))
    (hψ : Continuous ψ) (hinj : InjOn ψ Skein.standardHalfDisc)
    (hψW : MapsTo ψ Skein.standardHalfDisc W)
    (hψb : ∀ p, ψ p ∈ (𝓡∂ 2).boundary F ↔ p.1 0 = 0)
    (hψx : ψ '' Skein.cornerCurve = x '' Icc 0 1) :
    ∃ (D : TopologicalSpace.Opens F) (f : EuclideanHalfSpace 2 → F),
      Nonempty (Diffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2)
        (EuclideanSpace ℝ (Fin 2)) D ∞) ∧
      (D : Set F) ⊆ W ∧ x '' Ioo 0 1 ⊆ D ∧
      Canon.Skein.IsPositiveHalfPlaneChart o.toOther f ∧ range f ⊆ W ∧
      x 0 ∈ range f ∧ x 1 ∈ range f ∧ ∀ p : EuclideanHalfSpace 2, 0 < p.1 0 → f p ∈ D := by
  -- the plane
  have hboxD : range openBox ⊆ Skein.standardHalfDisc := fun p hp k => by
    rw [range_openBox] at hp
    obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := hp
    fin_cases k <;> exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
  set γ := ψ ∘ openBox with hγdef
  have hγi : Injective γ := fun v w h => injective_openBox (hinj (hboxD (mem_range_self v))
    (hboxD (mem_range_self w)) h)
  have hγc : Continuous γ := hψ.comp continuous_openBox
  have hγo : IsOpenEmbedding γ :=
    .of_continuous_injective_isOpenMap hγc hγi (isOpenMap_of_continuous_injective hγc hγi)
  let D : TopologicalSpace.Opens F := ⟨range γ, hγo.isOpen_range⟩
  -- the closed rectangle and its outer sides
  set Q : Set (EuclideanHalfSpace 2) :=
    {p | p.1 0 ≤ 2 ∧ p.1 1 ∈ Icc (-2 : ℝ) 2}
  set C : Set (EuclideanHalfSpace 2) := Q ∩ {p | p.1 0 = 2 ∨ p.1 1 = -2 ∨ p.1 1 = 2}
  have hQD : Q ⊆ Skein.standardHalfDisc := fun p hp k => by
    have h0 : 0 ≤ p.1 0 := p.2
    obtain ⟨h0', h1, h1'⟩ := hp
    fin_cases k <;> exact abs_le.2 ⟨by simp; linarith, by simp; linarith⟩
  have hcoord : ∀ i, Continuous fun p : EuclideanHalfSpace 2 => p.1 i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  have hQc : IsCompact Q := Skein.TwoPunctures.isCompact_standardHalfDisc.of_isClosed_subset
    ((isClosed_le (hcoord 0) continuous_const).inter (isClosed_Icc.preimage (hcoord 1))) hQD
  have hψQ : IsClosed (ψ '' Q) := (hQc.image hψ).isClosed
  have hψC : IsClosed (ψ '' C) := ((hQc.inter_right ((isClosed_eq (hcoord 0) continuous_const).union
    ((isClosed_eq (hcoord 1) continuous_const).union
      (isClosed_eq (hcoord 1) continuous_const)))).image hψ).isClosed
  have hDQ : ∀ z ∈ W ∩ (𝓡∂ 2).interior F, z ∉ ψ '' C → z ∈ ψ '' Q → z ∈ D := by
    rintro z ⟨-, hz⟩ hzC ⟨p, hp, rfl⟩
    have h0 : p.1 0 ≠ 0 := fun h => (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left hz
      ((hψb p).2 h)
    have hmem : p ∈ range openBox := by
      rw [range_openBox]
      refine ⟨⟨p.2.lt_of_ne (Ne.symm h0), hp.1.lt_of_ne fun h => hzC ⟨p, ⟨hp, .inl h⟩, rfl⟩⟩,
        hp.2.1.lt_of_ne fun h => hzC ⟨p, ⟨hp, .inr (.inl h.symm)⟩, rfl⟩,
        hp.2.2.lt_of_ne fun h => hzC ⟨p, ⟨hp, .inr (.inr h)⟩, rfl⟩⟩
    obtain ⟨v, hv⟩ := hmem
    exact ⟨v, congrArg ψ hv⟩
  -- the arc
  have hcurve : ∀ p ∈ Skein.cornerCurve, p.1 0 ≤ 1 / 4 ∧ p.1 1 ∈ Icc (-1 : ℝ) 1 := fun p hp => by
    have h0 : 0 ≤ p.1 0 := p.2
    have hp' : 4 * p.1 0 = 1 - p.1 1 ^ 2 := hp
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hxD : x '' Ioo 0 1 ⊆ D := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨p, hp, hpx⟩ := hψx.symm.subset (mem_image_of_mem x (Ioo_subset_Icc_self ht))
    obtain ⟨h0, h1, h1'⟩ := hcurve p hp
    have hb : p.1 0 ≠ 0 := fun h => by
      rcases (hxb t (Ioo_subset_Icc_self ht)).1 (hpx ▸ (hψb p).2 h) with rfl | rfl
      exacts [lt_irrefl _ ht.1, lt_irrefl _ ht.2]
    obtain ⟨v, hv⟩ : p ∈ range openBox := by
      rw [range_openBox]
      exact ⟨⟨p.2.lt_of_ne (Ne.symm hb), by linarith⟩, by linarith, by linarith⟩
    exact ⟨v, (congrArg ψ hv).trans hpx⟩
  -- the half-plane along the segment between the ends
  have hbptQ : ∀ s ∈ Icc (-1 : ℝ) 1, bpt s ∈ Q ∧ bpt s ∉ C := fun s hs => by
    refine ⟨⟨by simp [bpt_val_zero], by simp [bpt_val_one]; exact ⟨by linarith [hs.1],
      by linarith [hs.2]⟩⟩, fun h => ?_⟩
    rcases h.2 with h | h | h <;> simp [bpt_val_zero, bpt_val_one] at h <;>
      linarith [hs.1, hs.2]
  set K : Set F := (fun s => ψ (bpt s)) '' Icc (-1) 1
  have hKU : K ⊆ W ∩ (ψ '' C)ᶜ ∩ (𝓡∂ 2).boundary F := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨⟨hψW (hQD (hbptQ s hs).1), ?_⟩, (hψb _).2 (bpt_val_zero s)⟩
    rintro ⟨p, hp, hps⟩
    exact (hbptQ s hs).2 (hinj (hQD hp.1) (hQD (hbptQ s hs).1) hps ▸ hp)
  have hend : ∀ t, t = (0 : ℝ) ∨ t = 1 → x t ∈ K := fun t ht => by
    have htI : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    obtain ⟨p, hp, hpx⟩ := hψx.symm.subset (mem_image_of_mem x htI)
    exact ⟨p.1 1, (hcurve p hp).2, by
      show ψ (bpt (p.1 1)) = x t
      rw [← eq_bpt ((hψb p).1 (hpx ▸ (hxb t htI).2 ht)), hpx]⟩
  obtain ⟨f, hf, hfU, hfA⟩ := exists_openEdgeChart o (hW.inter hψC.isOpen_compl)
    (hKU (hend 0 (.inl rfl))).2 (hKU (hend 0 (.inl rfl))).1 (toFinite {x 1})
    (isPreconnected_Icc.image _ (hψ.comp Skein.BoundaryDirection.continuous_bpt).continuousOn)
    hKU (hend 0 (.inl rfl)) (singleton_subset_iff.2 (hend 1 (.inr rfl)))
  refine ⟨D, f, Canon.nonempty_diffeomorph_plane ⟨hγo.isEmbedding.toHomeomorph.symm⟩, ?_, hxD, hf,
    fun z hz => (hfU hz).1, hfA (mem_insert _ _), hfA (mem_insert_of_mem _ rfl), fun p hp => ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact hψW (hboxD (mem_range_self v))
  -- the inner part of the half-plane is connected and meets the arc
  have hfint : ∀ p : EuclideanHalfSpace 2, 0 < p.1 0 → f p ∈ W ∩ (𝓡∂ 2).interior F :=
    fun p hp => ⟨(hfU (mem_range_self p)).1,
      ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb =>
        hp.ne' (hf.zero_of_isBoundaryPoint hb)⟩
  set H₀ : Set (EuclideanHalfSpace 2) := {p | 0 < p.1 0}
  have hH₀ : IsPreconnected H₀ := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    have e : Subtype.val '' H₀ = {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0} :=
      Set.ext fun v => ⟨fun ⟨p, hp, hpv⟩ => hpv ▸ hp, fun hv => ⟨⟨v, hv.le⟩, hv, rfl⟩⟩
    show IsPreconnected ((fun p : EuclideanHalfSpace 2 => p.1) '' H₀)
    rw [show (fun p : EuclideanHalfSpace 2 => p.1) '' H₀ = _ from e]
    exact (convex_halfSpace_gt (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.isLinear
      0).isPreconnected
  have hne : ∃ q ∈ H₀, f q ∈ D := by
    have h0 : Tendsto x (𝓝[Ioo 0 1] 0) (𝓝 (x 0)) :=
      (hx 0 (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self
    have : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioo_neBot zero_lt_one
    obtain ⟨t, ⟨q, hq⟩, ht⟩ :=
      ((h0.eventually (hf.1.isOpen_range.mem_nhds (hfA (mem_insert _ _)))).and
        self_mem_nhdsWithin).exists
    refine ⟨q, (q.2 : 0 ≤ q.1 0).lt_of_ne fun h => ?_, hq ▸ hxD (mem_image_of_mem x ht)⟩
    rcases (hxb t (Ioo_subset_Icc_self ht)).1 (hq ▸ hf.isBoundaryPoint h.symm) with rfl | rfl
    exacts [lt_irrefl _ ht.1, lt_irrefl _ ht.2]
  by_contra hpD
  obtain ⟨q, hq, hqD⟩ := hne
  obtain ⟨r, hr, hrD, hrQ⟩ := hH₀ (f ⁻¹' D) (f ⁻¹' (ψ '' Q)ᶜ) (D.isOpen.preimage hf.1.continuous)
    (hψQ.isOpen_compl.preimage hf.1.continuous)
    (fun r hr => (em (f r ∈ ψ '' Q)).imp
      (hDQ _ (hfint r hr) (hfU (mem_range_self r)).2) id)
    ⟨q, hq, hqD⟩ ⟨p, hp, fun h => hpD (hDQ _ (hfint p hp) (hfU (mem_range_self p)).2 h)⟩
  obtain ⟨v, hv⟩ := hrD
  refine hrQ ⟨openBox v, ?_, hv⟩
  have := mem_range_self (f := openBox) v
  rw [range_openBox] at this
  exact ⟨this.1.2.le, this.2.1.le, this.2.2.le⟩

end Export

end
