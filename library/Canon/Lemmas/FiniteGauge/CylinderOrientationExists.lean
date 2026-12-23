/-
A triangulated cylinder over a triangulated closed manifold has exactly one orientation.
-/
import Canon.Lemmas.FiniteGauge.CylinderDimension
import Canon.Lemmas.Triangulation.ClosedManifoldOrientation

/-!
# Triangulated cylinders are oriented

Let `T` be an oriented triangulation of a closed manifold.  Every triangulated cylinder over `T`,
however its interior is triangulated, has exactly one orientation whose boundary is the top end
minus the bottom end.

## Main results

* `TriangulationB.Cylinder.Orientation.nonempty_unique`: there is exactly one orientation.
-/

open AlgebraicTopology Module Set Topology TopManifold
open scoped Manifold

namespace TriangulationB

variable {d : ℕ} {X : Type} [TopologicalSpace X] {T : TriangulationB X}

/-- A simplex which meets the inner part of another one contains it. -/
theorem Simplex.subset_of_toSingular_eq {k n : ℕ} {t : T.Simplex k} {u : T.Simplex n}
    {b : stdSimplex ℝ (Fin (k + 1))} (hb : ∀ i, b i ≠ 0) {y : stdSimplex ℝ (Fin (n + 1))}
    (hy : u.toSingular y = t.toSingular b) : t.1 ⊆ u.1 := fun v hv => by
  obtain ⟨j, rfl⟩ : v ∈ range t.vertex :=
    (Finset.range_orderEmbOfFin t.1 t.2.2).symm ▸ Finset.mem_coe.2 hv
  by_contra hv'
  have h2 := congrFun (Simplex.map_vertex_eq_of_toSingular_eq hy) (t.vertex j)
  rw [t.map_vertex_apply, (AbstractSimplicialComplex.map_mem_closedFace u.vertex
    (Finset.orderEmbOfFin_mem _ _) y).2 _ hv'] at h2
  exact hb j h2.symm

namespace Cylinder

/-- Off the two ends a cylinder over a locally Euclidean space has charts. -/
private theorem exists_chart [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] {p : X × unitInterval}
    (hp : (p.2 : ℝ) ∈ Ioo 0 1) :
    ∃ e : OpenPartialHomeomorph (X × unitInterval) (EuclideanSpace ℝ (Fin d) × ℝ),
      p ∈ e.source := by
  let f : OpenPartialHomeomorph unitInterval ℝ :=
    { toFun := Subtype.val
      invFun := projIcc 0 1 zero_le_one
      source := Subtype.val ⁻¹' Ioo 0 1
      target := Ioo 0 1
      map_source' := fun _ h => h
      map_target' := fun t h => by
        rw [mem_preimage, projIcc_of_mem _ (Ioo_subset_Icc_self h)]
        exact h
      left_inv' := fun t _ => projIcc_val _ t
      right_inv' := fun t h => by rw [projIcc_of_mem _ (Ioo_subset_Icc_self h)]
      open_source := isOpen_Ioo.preimage continuous_subtype_val
      open_target := isOpen_Ioo
      continuousOn_toFun := continuous_subtype_val.continuousOn
      continuousOn_invFun := continuous_projIcc.continuousOn }
  exact ⟨(chartAt (EuclideanSpace ℝ (Fin d)) p.1).prod f, mem_chart_source _ p.1, hp⟩

/-- Inner points of the simplices of dimension `d + 1` lie off the ends. -/
private theorem toSingular_mem (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) (C : T.Cylinder)
    (Δ : C.toTriangulationB.Simplex (d + 1)) {b : stdSimplex ℝ (Fin (d + 2))}
    (hb : ∀ i, b i ≠ 0) : ((Δ.toSingular b).2 : ℝ) ∈ Ioo 0 1 := by
  obtain ⟨t, y, hy⟩ := T.exists_mem_range_toSingular (Δ.toSingular b).1
  have key : ∀ u : C.toTriangulationB.Simplex (t.1.card - 1), u.toSingular y ≠ Δ.toSingular b :=
    fun u hu => by
      have h := Finset.card_le_card (Simplex.subset_of_toSingular_eq hb hu)
      have h' := hT t.1 t.2
      rw [u.2.2, Δ.2.2] at h
      omega
  refine ⟨(Δ.toSingular b).2.2.1.lt_of_ne fun h => ?_, (Δ.toSingular b).2.2.2.lt_of_ne fun h => ?_⟩
  · exact key _ ((C.toSingular_bottom _ y).trans (Prod.ext hy (Subtype.ext h)))
  · exact key _ ((C.toSingular_top _ y).trans (Prod.ext hy (Subtype.ext h.symm)))

/-- The simplices of dimension `d + 1` are maximal. -/
private theorem eq_of_subset (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) (C : T.Cylinder)
    (Δ : C.toTriangulationB.Simplex (d + 1)) :
    ∀ t ∈ C.toTriangulationB.complex.faces, Δ.1 ⊆ t → t = Δ.1 := fun t ht h =>
  (Finset.eq_of_subset_of_card_le h ((C.card_le hT t ht).trans_eq Δ.2.2.symm)).symm

/-- The top copy of the fundamental cycle of the base minus its bottom copy. -/
private noncomputable def ends (C : T.Cylinder) (o : T.Orientation d) :
    C.toTriangulationB.Simplex d →₀ ℤ :=
  ∑ s : T.Simplex d, (Finsupp.single (s.map C.top C.top_mem) ((o.sign s : ℤˣ) : ℤ) -
    Finsupp.single (s.map C.bottom C.bottom_mem) ((o.sign s : ℤˣ) : ℤ))

/-- The ends are the same singular chain for all cylinders. -/
private theorem toSingularChain_ends (C C' : T.Cylinder) (o : T.Orientation d) :
    C.toTriangulationB.toSingularChain d (ends C o) =
      C'.toTriangulationB.toSingularChain d (ends C' o) := by
  have h : ∀ s : T.Simplex d, (s.map C.top C.top_mem).toSSet = (s.map C'.top C'.top_mem).toSSet ∧
      (s.map C.bottom C.bottom_mem).toSSet = (s.map C'.bottom C'.bottom_mem).toSSet := fun s =>
    ⟨congrArg _ (ContinuousMap.ext fun p =>
        (C.toSingular_top s p).trans (C'.toSingular_top s p).symm),
      congrArg _ (ContinuousMap.ext fun p =>
        (C.toSingular_bottom s p).trans (C'.toSingular_bottom s p).symm)⟩
  simp only [ends, toSingularChain, map_sum, map_sub, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, h]

/-- The ends miss the points between them. -/
private theorem toSingularChain_ends_mem (C : T.Cylinder) (o : T.Orientation d)
    {N : Set (X × unitInterval)} (hN : ∀ p ∈ N, (p.2 : ℝ) ∈ Ioo 0 1) :
    C.toTriangulationB.toSingularChain d (ends C o) ∈
      singularChainsIn (X × unitInterval) Nᶜ d := by
  simp only [ends, toSingularChain, map_sum, map_sub, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single]
  refine Submodule.sum_mem _ fun s _ => Submodule.sub_mem _ ?_ ?_ <;>
    refine single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _ <;>
    rw [Simplex.toMap_toSSet] at hy
  · rw [C.toSingular_top] at hy
    exact lt_irrefl _ (hN _ hy).2
  · rw [C.toSingular_bottom] at hy
    exact lt_irrefl _ (hN _ hy).1

/-- Signs are an orientation exactly if their chain has the ends as its boundary. -/
private theorem exists_sign_eq_iff (C : T.Cylinder) (o : T.Orientation d)
    (ε : C.toTriangulationB.Simplex (d + 1) → ℤˣ) :
    (∃ εC : C.Orientation o, εC.sign = ε) ↔ C.toTriangulationB.simplicialBoundary d
      (∑ s, Finsupp.single s ((ε s : ℤˣ) : ℤ)) = ends C o := by
  classical
  have h1 : ∀ t : C.toTriangulationB.Simplex d, C.toTriangulationB.simplicialBoundary d
      (∑ s, Finsupp.single s ((ε s : ℤˣ) : ℤ)) t =
        ∑ᶠ s : C.toTriangulationB.Simplex (d + 1), ∑ i : Fin (d + 2),
          (if s.1.erase (s.vertex i) = t.1 then (-1) ^ (i : ℕ) * ((ε s : ℤˣ) : ℤ) else 0) := by
    intro t
    rw [finsum_eq_sum_of_fintype]
    simp only [simplicialBoundary, map_sum, Finsupp.linearCombination_single, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : s.face i = t
    · rw [if_pos h, if_pos (show s.1.erase (s.vertex i) = t.1 from Subtype.ext_iff.1 h)]
      ring
    · rw [if_neg h, if_neg fun h' : s.1.erase (s.vertex i) = t.1 => h (Subtype.ext h')]
      ring
  have h2 : ∀ t : C.toTriangulationB.Simplex d, ends C o t = ∑ᶠ s : T.Simplex d,
      ((if s.1.map C.top.toEmbedding = t.1 then ((o.sign s : ℤˣ) : ℤ) else 0) -
        (if s.1.map C.bottom.toEmbedding = t.1 then ((o.sign s : ℤˣ) : ℤ) else 0)) := by
    intro t
    rw [finsum_eq_sum_of_fintype]
    simp only [ends, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_sub, Pi.sub_apply,
      Finsupp.single_apply, Subtype.ext_iff]
    rfl
  constructor
  · rintro ⟨εC, rfl⟩
    exact Finsupp.ext fun t => (h1 t).trans ((εC.boundary_eq t.1 t.2.1).trans (h2 t).symm)
  · refine fun h => ⟨⟨ε, fun t ht => ?_⟩, rfl⟩
    by_cases htc : t.card = d + 1
    · exact (h1 ⟨t, ht, htc⟩).symm.trans ((DFunLike.congr_fun h _).trans (h2 ⟨t, ht, htc⟩))
    · rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_eq_zero,
        Finset.sum_eq_zero]
      · intro s _
        have hs : ∀ φ : Fin T.numVertices ↪ Fin C.toTriangulationB.numVertices, s.1.map φ ≠ t :=
          fun φ h => htc (h ▸ (Finset.card_map φ).trans s.2.2)
        rw [if_neg (hs _), if_neg (hs _), sub_zero]
      · refine fun s _ => Finset.sum_eq_zero fun i _ => if_neg fun h => htc ?_
        rw [← h, Finset.card_erase_of_mem
          (show s.vertex i ∈ s.1 from Finset.orderEmbOfFin_mem _ _ i), s.2.2]
        rfl

/-- The chain of an orientation has the ends as its boundary. -/
private theorem singularBoundarySucc_sum {C : T.Cylinder} {o : T.Orientation d}
    (ε : C.Orientation o) : singularBoundarySucc (X × unitInterval) d
      (∑ s, Finsupp.single s.toSSet ((ε.sign s : ℤˣ) : ℤ)) =
        C.toTriangulationB.toSingularChain d (ends C o) := by
  rw [← (exists_sign_eq_iff C o ε.sign).1 ⟨ε, rfl⟩, toSingularChain_simplicialBoundary]
  simp only [toSingularChain, map_sum, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- Inner points of the simplices of dimension `d + 1` are dense between the ends. -/
private theorem exists_simplex_mem [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] (C : T.Cylinder)
    {p : X × unitInterval} (hp : (p.2 : ℝ) ∈ Ioo 0 1) {U : Set (X × unitInterval)}
    (hU : U ∈ 𝓝 p) : ∃ (s : C.toTriangulationB.Simplex (d + 1)) (b : stdSimplex ℝ (Fin (d + 2))),
      (∀ i, 0 < b i) ∧ s.toSingular b ∈ U := by
  have hI : ((𝓡 d).prod (𝓡∂ 1)).IsInteriorPoint p := by
    have h : p ∈ ((𝓡 d).prod (𝓡∂ 1)).interior (X × unitInterval) := by
      rw [ModelWithCorners.interior_prod]
      exact ⟨BoundarylessManifold.isInteriorPoint, Icc_isInteriorPoint_interior hp⟩
    exact h
  have h := exists_simplex_toSingular_mem (I := (𝓡 d).prod (𝓡∂ 1)) C.toTriangulationB hI hU
  rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at h
  exact h

/-- **The chain of an oriented cylinder.**  Off the ends the signed sum of the simplices of
dimension `d + 1` generates the local homology. -/
private theorem span_relChainClass [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] {C : T.Cylinder}
    {o : T.Orientation d} (ε : C.Orientation o) {p : X × unitInterval}
    (hp : (p.2 : ℝ) ∈ Ioo 0 1) : Submodule.span ℤ {relChainClass {p}ᶜ (d + 1)
      (∑ s, Finsupp.single s.toSSet ((ε.sign s : ℤˣ) : ℤ))} = ⊤ := by
  have hT : ∀ s ∈ T.faces, s.card ≤ d + 1 := fun _ hs => T.card_le_of_chartedSpace hs
  have : T2Space (X × unitInterval) := C.toTriangulationB.toHomeomorph.t2Space
  have hb : singularChainBoundary (X × unitInterval) (d + 1)
      (∑ s, Finsupp.single s.toSSet ((ε.sign s : ℤˣ) : ℤ)) =
        C.toTriangulationB.toSingularChain d (ends C o) := singularBoundarySucc_sum ε
  set G : Set (X × unitInterval) := {p | Submodule.span ℤ {relChainClass {p}ᶜ (d + 1)
    (∑ s, Finsupp.single s.toSSet ((ε.sign s : ℤˣ) : ℤ))} = ⊤}
  have hnear : ∀ p : X × unitInterval, (p.2 : ℝ) ∈ Ioo 0 1 →
      ∃ N ∈ 𝓝 p, ∀ y ∈ N, ∀ y' ∈ N, y ∈ G → y' ∈ G := by
    intro p hp
    obtain ⟨e, he⟩ := exists_chart (d := d) hp
    obtain ⟨N, hN, hNW, h⟩ := exists_nhds_relChainClass_of_mem_source e he
      (((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage
        (continuous_subtype_val.comp continuous_snd)).mem_nhds hp) (d + 1)
    exact ⟨N, hN, fun y hy y' hy' =>
      (h _ (hb ▸ toSingularChain_ends_mem C o fun q hq => hNW hq) y hy y' hy').2⟩
  obtain ⟨N, hN, h⟩ := hnear p hp
  obtain ⟨s, b, hb', hs⟩ := exists_simplex_mem (d := d) C hp hN
  refine h _ hs _ (mem_of_mem_nhds hN) ?_
  obtain ⟨b₀, hb₀, hgen⟩ := Simplex.exists_bijective_smul_ofSimplex.{0} d
  have hS : IsPreconnected {b : stdSimplex ℝ (Fin (d + 2)) | ∀ i, 0 < b i} := by
    rw [← IsInducing.subtypeVal.isPreconnected_image]
    refine Convex.isPreconnected ?_
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a c ha hc hac
    exact ⟨⟨a • x.1 + c • y.1, convex_stdSimplex ℝ _ x.2 y.2 ha hc hac⟩,
      fun i => convex_Ioi (0 : ℝ) (hx i) (hy i) ha hc hac, rfl⟩
  refine hS.induction₂' (fun x y => s.toSingular x ∈ G → s.toSingular y ∈ G) (fun x hx => ?_)
    (fun _ _ _ _ _ _ h h' => h' ∘ h) (fun i => (b₀.2.1 i).lt_of_ne' (hb₀ i)) hb' ?_
  · obtain ⟨N, hN, h⟩ := hnear _ (toSingular_mem hT C s fun i => (hx i).ne')
    filter_upwards [mem_nhdsWithin_of_mem_nhds (s.toSingular.continuous.continuousAt hN)]
      with y hy
    exact ⟨h _ (mem_of_mem_nhds hN) _ hy, h _ hy _ (mem_of_mem_nhds hN)⟩
  · show Submodule.span ℤ {_} = ⊤
    rw [relChainClass_sum_single_of_mem s hb₀ (hb ▸ toSingularChain_ends_mem C o
      (forall_eq.2 (toSingular_mem hT C s hb₀))), relChainClass_single s hb₀]
    exact (span_smul_eq_top_iff (hgen _ s (eq_of_subset hT C s))).2 (ε.sign s).isUnit

/-- **Triangulated cylinders are oriented.**  Let `T` be a triangulation of a closed manifold of
dimension `d`, oriented by `o`.  Every triangulated cylinder over `T`, however its interior is
triangulated, has exactly one orientation whose boundary is the top end minus the bottom end. -/
theorem Orientation.nonempty_unique [ChartedSpace (EuclideanSpace ℝ (Fin d)) X] (C : T.Cylinder)
    (o : T.Orientation d) : Nonempty (Unique (C.Orientation o)) := by
  have hT : ∀ s ∈ T.faces, s.card ≤ d + 1 := fun _ hs => T.card_le_of_chartedSpace hs
  have : T2Space (X × unitInterval) := C.toTriangulationB.toHomeomorph.t2Space
  have hsub := Orientation.subsingleton_of_chartedSpace C o
  suffices h : Nonempty (C.Orientation o) from
    let ⟨ε⟩ := h
    ⟨⟨⟨ε⟩, fun _ => Subsingleton.elim _ _⟩⟩
  -- the chain of the prism
  let ε₀ := T.prismOrientation o hT
  set c₀ : singularChain (X × unitInterval) (d + 1) :=
    ∑ s, Finsupp.single s.toSSet ((ε₀.sign s : ℤˣ) : ℤ)
  have hc₀ : singularBoundarySucc (X × unitInterval) d c₀ =
      C.toTriangulationB.toSingularChain d (ends C o) :=
    (singularBoundarySucc_sum ε₀).trans (toSingularChain_ends _ C o)
  -- a simplicial chain of the cylinder that is homologous to it
  obtain ⟨x₀, hx₀⟩ := C.toTriangulationB.exists_boundary_of_complexChain_eq_d (ends C o)
    ((singularChainLinearEquivFinsupp ℤ (X × unitInterval) (d + 1)).symm c₀) (by
      rw [complexChain, ← hc₀, singularBoundarySucc_apply, LinearEquiv.symm_apply_apply])
  obtain ⟨x₁, w, hx₁, hw⟩ := C.toTriangulationB.isHomologyIso_toSingularChain.surj d
    (c₀ - C.toTriangulationB.toSingularChain (d + 1) x₀) (by
      rw [map_sub, hc₀, hx₀, toSingularChain_simplicialBoundary, sub_self])
  have hx : C.toTriangulationB.simplicialBoundary d (x₀ + x₁) = ends C o := by
    rw [map_add, hx₁, add_zero, hx₀]
  have hchain : C.toTriangulationB.toSingularChain (d + 1) (x₀ + x₁) =
      ∑ s, Finsupp.single s.toSSet ((x₀ + x₁) s) :=
    (Finsupp.sum_fintype _ _ fun _ => Finsupp.single_zero _)
  have hunit : ∀ s, IsUnit ((x₀ + x₁) s) := by
    intro s
    obtain ⟨b₀, hb₀, hgen⟩ := Simplex.exists_bijective_smul_ofSimplex.{0} d
    have hp := toSingular_mem hT C s hb₀
    have hb : singularChainBoundary (X × unitInterval) (d + 1)
        (C.toTriangulationB.toSingularChain (d + 1) (x₀ + x₁)) ∈
          singularChainsIn (X × unitInterval) {s.toSingular b₀}ᶜ d := by
      have h := C.toTriangulationB.toSingularChain_simplicialBoundary d (x₀ + x₁)
      rw [hx] at h
      exact h ▸ toSingularChain_ends_mem C o (forall_eq.2 hp)
    have h := relChainClass_eq_of_homologousRel (n := d + 1) hb ⟨w, 0, Submodule.zero_mem _, by
      show singularBoundarySucc _ (d + 1) w = c₀ - _ - 0
      rw [map_add, sub_zero, ← sub_sub, hw, add_sub_cancel_left]⟩
    rw [hchain, relChainClass_sum_single_of_mem s hb₀ (hchain ▸ hb),
      relChainClass_single s hb₀] at h
    exact (span_smul_eq_top_iff (hgen _ s (eq_of_subset hT C s))).1 (h ▸ span_relChainClass ε₀ hp)
  obtain ⟨ε, -⟩ := (exists_sign_eq_iff C o fun s => (hunit s).unit).2 (by
    simp only [IsUnit.unit_spec, Finsupp.univ_sum_single]
    exact hx)
  exact ⟨ε⟩

end Cylinder

end TriangulationB
