import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Cell

/-!
# Cells around clusters

A straight map which is injective on a compact part of one member has one inverse near all of it:
the boxes around its points fit together.  If the part is relatively open in a compact set there,
coordinates around its values and parameters around its parameter can be taken so small that the
compact set misses the wall of the cell they give.

## Main results

* `CobordismGeneral.FramedFunctions.exists_straightBox_of_injOn`: boxes around compact sets.
* `CobordismGeneral.FramedFunctions.exists_straightCell`: cells around clusters.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Generic (IsChartBound)
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m N : ℕ} {k : Fin n → ℕ} {b : SimplexCategory} {D : FieldType n} {R : FrameReading D}
  {x : StructuredFamily (fieldStructure D) m k b}
  {W : Set (Coords n N × Canon.TopologicalSimplex b.len)}
  {ξ : Coords n N × Canon.TopologicalSimplex b.len → Fin n → ℝ}

/-- **Boxes around compact sets.** Around a compact set of points of the members in the domain on
which a straight map, with the parameter, is injective there is a box inside any given open
set. -/
theorem exists_straightBox_of_injOn (hN : IsChartBound x.family N) (hξ : IsStraightMap R x W ξ)
    {C : Set (Coords n N × Canon.TopologicalSimplex b.len)} (hC : IsCompact C)
    (hCW : C ⊆ inclPoint N ⁻¹' x.family.total ∩ W)
    (hinj : InjOn (fun p : Coords n N × Canon.TopologicalSimplex b.len ↦ (ξ p, p.2)) C)
    {O : Set (Coords n N × Canon.TopologicalSimplex b.len)} (hO : IsOpen O) (hCO : C ⊆ O) :
    ∃ B : StraightBox x W ξ, C ⊆ B.domain ∧ B.domain ⊆ O := by
  classical
  let S := inclPoint N ⁻¹' x.family.total ∩ W
  let Ψ : Coords n N × Canon.TopologicalSimplex b.len →
      (Fin n → ℝ) × Canon.TopologicalSimplex b.len := fun p ↦ (ξ p, p.2)
  have hΨ : ContinuousOn Ψ W := hξ.smooth.continuousOn.prodMk continuousOn_snd
  have hcont : ∀ p : S, ContinuousAt (Ψ ∘ Subtype.val) p := fun p ↦
    (hΨ.continuousAt (hξ.isOpen.mem_nhds p.2.2)).comp continuousAt_subtype_val
  have hsc : IsCompact (Subtype.val ⁻¹' C : Set S) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
    exact (inter_eq_right.2 hCW).symm ▸ hC
  have hloc : ∀ p : S, ∃ u ∈ 𝓝 p, InjOn (Ψ ∘ Subtype.val) u := fun p ↦ by
    obtain ⟨B, -, hp⟩ := exists_straightBox hN hξ (q := p.1) p.2.1 p.2.2 isOpen_univ (mem_univ _)
    refine ⟨Subtype.val ⁻¹' B.domain,
      (B.isOpen_domain.preimage continuous_subtype_val).mem_nhds hp, fun a ha a' ha' e ↦ ?_⟩
    have h := (B.chart_coord a.1 ha a.2.1).2
    have h' := (B.chart_coord a'.1 ha' a'.2.1).2
    have e' : (ξ a.1, a.1.2) = (ξ a'.1, a'.1.2) := e
    rw [e', h'] at h
    exact Subtype.ext (Prod.ext h.symm (congrArg Prod.snd e' :))
  obtain ⟨t, ht, hCt, hinjt⟩ := Set.InjOn.exists_isOpen_superset (f := Ψ ∘ Subtype.val)
    (fun a ha a' ha' e ↦ Subtype.ext (hinj ha ha' e)) hsc (fun p _ ↦ hcont p) fun p _ ↦ hloc p
  obtain ⟨T, hT, rfl⟩ := isOpen_induced_iff.1 ht
  let domain := T ∩ O ∩ W
  have hdom : IsOpen domain := (hT.inter hO).inter hξ.isOpen
  have huniq : ∀ p ∈ domain, inclPoint N p ∈ x.family.total →
      ∀ p' ∈ domain, inclPoint N p' ∈ x.family.total → Ψ p = Ψ p' → p = p' :=
    fun p hp hpx p' hp' hpx' e ↦ congrArg Subtype.val
      (hinjt (x₁ := ⟨p, hpx, hp.2⟩) hp.1.1 (x₂ := ⟨p', hpx', hp'.2⟩) hp'.1.1 e)
  let source := Ψ '' (inclPoint N ⁻¹' x.family.total ∩ domain)
  have hex : ∀ z : source, ∃ p, (inclPoint N p ∈ x.family.total ∧ p ∈ domain) ∧ Ψ p = z.1 :=
    fun z ↦ z.2
  choose pt hpt hptz using hex
  let chart : (Fin n → ℝ) × Canon.TopologicalSimplex b.len → Coords n N := fun z ↦
    if h : z ∈ source then (pt ⟨z, h⟩).1 else 0
  have hchart : ∀ p ∈ domain, inclPoint N p ∈ x.family.total →
      Ψ p ∈ source ∧ chart (Ψ p) = p.1 := fun p hp hpx ↦ by
    have h : Ψ p ∈ source := ⟨p, ⟨hpx, hp⟩, rfl⟩
    refine ⟨h, ?_⟩
    simp only [chart, dif_pos h]
    rw [huniq _ (hpt ⟨_, h⟩).2 (hpt ⟨_, h⟩).1 p hp hpx (hptz ⟨_, h⟩)]
  have hback : ∀ z ∈ source, (chart z, z.2) ∈ domain ∧
      inclPoint N (chart z, z.2) ∈ x.family.total ∧ ξ (chart z, z.2) = z.1 := fun z hz ↦ by
    obtain ⟨p, ⟨hpx, hp⟩, rfl⟩ := hz
    rw [(hchart p hp hpx).2]
    exact ⟨hp, hpx, rfl⟩
  -- near each value the chart is that of a box inside the domain
  have hbox : ∀ z ∈ source, ∃ V, IsOpen V ∧ z ∈ V ∧ V ⊆ source ∧
      IsSmoothAlongFibres chart V := by
    rintro _ ⟨p, ⟨hpx, hp⟩, rfl⟩
    obtain ⟨B, hBd, hpB⟩ := exists_straightBox hN hξ (q := p) hpx hp.2 hdom hp
    have he : ∀ z ∈ B.source, z ∈ source ∧ chart z = B.chart z := fun z hz ↦ by
      have h := hchart _ (hBd (B.mem_domain z hz)) (B.mem_total z hz)
      rwa [show Ψ (B.chart z, z.2) = z from Prod.ext (B.coord_chart z hz) rfl] at h
    exact ⟨_, B.isOpen_source, (B.chart_coord p hpB hpx).1, fun z hz ↦ (he z hz).1,
      B.isSmoothAlongFibres_chart.congr B.isOpen_source fun z hz ↦ (he z hz).2⟩
  refine ⟨{
    source := source
    isOpen_source := isOpen_iff_forall_mem_open.2 fun z hz ↦ by
      obtain ⟨V, hV, hzV, hVs, -⟩ := hbox z hz
      exact ⟨V, hVs, hV, hzV⟩
    chart := chart
    domain := domain
    isOpen_domain := hdom
    domain_subset := inter_subset_right
    isSmoothAlongFibres_chart := IsSmoothAlongFibres.of_local fun z hz ↦ by
      obtain ⟨V, hV, hzV, -, hs⟩ := hbox z hz
      exact ⟨V, hV, hzV, hs⟩
    mem_domain := fun z hz ↦ (hback z hz).1
    mem_total := fun z hz ↦ (hback z hz).2.1
    coord_chart := fun z hz ↦ (hback z hz).2.2
    chart_coord := hchart },
    fun p hp ↦ ⟨⟨hCt (a := ⟨p, hCW hp⟩) hp, hCO hp⟩, (hCW hp).2⟩, fun p hp ↦ hp.1.2⟩

/-- **Cells around clusters.** Let a compact set of points of the members in the domain of a
straight map be given and, over a parameter off the boundary, a compact part of it with compact
complement on which the map is injective.  The part lies in the core of a cell whose wall misses
the set. -/
theorem exists_straightCell (hN : IsChartBound x.family N) (hξ : IsStraightMap R x W ξ)
    {K : Set (Coords n N × Canon.TopologicalSimplex b.len)} (hK : IsCompact K)
    (hKsub : ∀ q ∈ K, inclPoint N q ∈ x.family.total ∧ q ∈ W)
    {t : Canon.TopologicalSimplex b.len} (ht : ∀ i, t i ≠ 0)
    {C : Set (Coords n N × Canon.TopologicalSimplex b.len)} (hC : IsCompact C)
    (hCK : C ⊆ K ∩ Prod.snd ⁻¹' {t}) (hrest : IsCompact ((K ∩ Prod.snd ⁻¹' {t}) \ C))
    (hinj : InjOn ξ C) :
    ∃ S : StraightCell x W ξ, C ⊆ S.core ∧ Disjoint K S.wall := by
  obtain ⟨O, O', hO, -, hCO, hrO', hOO'⟩ :=
    SeparatedNhds.of_isCompact_isCompact hC hrest disjoint_sdiff_right
  obtain ⟨B, hCB, hBO⟩ := exists_straightBox_of_injOn hN hξ hC
    (fun p hp ↦ hKsub p (hCK hp).1) (fun p hp p' hp' e ↦ hinj hp hp' (congrArg Prod.fst e))
    hO hCO
  -- coordinates around the values on the cluster
  have hval : ∀ p ∈ C, (ξ p, t) ∈ B.source := fun p hp ↦ by
    have h : p.2 = t := (hCK hp).2
    rw [← h]
    exact (B.chart_coord p (hCB hp) (hKsub p (hCK hp).1).1).1
  obtain ⟨A, hA, hCA, hclA, hAc⟩ := exists_open_between_and_isCompact_closure
    (hC.image_of_continuousOn (hξ.smooth.continuousOn.mono fun p hp ↦ (hKsub p (hCK hp).1).2))
    (B.isOpen_source.preimage (Continuous.prodMk_left t)) (image_subset_iff.2 hval)
  let P : (Fin n → ℝ) × Canon.TopologicalSimplex b.len →
      Coords n N × Canon.TopologicalSimplex b.len := fun z ↦ (B.chart z, z.2)
  have hP : IsOpen (B.source ∩ P ⁻¹' Kᶜ) :=
    (B.isSmoothAlongFibres_chart.continuousOn.prodMk continuousOn_snd).isOpen_inter_preimage
      B.isOpen_source hK.isClosed.isOpen_compl
  -- over the parameter the frontier of the coordinates avoids the set
  have hwall : frontier A ×ˢ {t} ⊆ B.source ∩ P ⁻¹' Kᶜ := by
    rintro ⟨e, s⟩ ⟨he, hs⟩
    obtain rfl : s = t := hs
    have hz : (e, s) ∈ B.source := hclA (frontier_subset_closure he)
    refine ⟨hz, fun hPK ↦ ?_⟩
    have hPC : P (e, s) ∈ C := by_contra fun h ↦
      Set.disjoint_left.1 hOO' (hBO (B.mem_domain _ hz)) (hrO' ⟨⟨hPK, rfl⟩, h⟩)
    have heA : e ∈ A := hCA ⟨_, hPC, B.coord_chart _ hz⟩
    exact (hA.frontier_eq ▸ he).2 heA
  obtain ⟨u₁, P₁, -, hP₁, hu₁, htP₁, hsub₁⟩ := generalized_tube_lemma hAc isCompact_singleton
    B.isOpen_source (show closure A ×ˢ {t} ⊆ B.source from by
      rintro ⟨e, s⟩ ⟨he, hs⟩
      obtain rfl : s = t := hs
      exact hclA he)
  obtain ⟨u₂, P₂, -, hP₂, hu₂, htP₂, hsub₂⟩ := generalized_tube_lemma
    (hAc.of_isClosed_subset isClosed_frontier frontier_subset_closure) isCompact_singleton hP
    hwall
  -- parameters so small that the set misses the wall
  have hne : IsOpen {s : Canon.TopologicalSimplex b.len | ∀ i, s i ≠ 0} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const
  obtain ⟨K₁, hK₁, htK₁, hK₁sub⟩ := exists_compact_subset ((hP₁.inter hP₂).inter hne)
    ⟨⟨htP₁ rfl, htP₂ rfl⟩, ht⟩
  obtain ⟨K₂, hK₂, htK₂, hK₂sub⟩ := exists_compact_subset isOpen_interior htK₁
  have hcl : closure (interior K₁) ⊆ P₁ ∩ P₂ ∩ {s | ∀ i, s i ≠ 0} :=
    (closure_minimal interior_subset hK₁.isClosed).trans hK₁sub
  refine ⟨{
    toStraightBox := B
    coords := A
    isOpen_coords := hA
    isCompact_closure_coords := hAc
    params := interior K₁
    isOpen_params := isOpen_interior
    coreParams := K₂
    isCompact_coreParams := hK₂
    coreParams_subset := hK₂sub
    closure_subset := fun z hz ↦ hsub₁ ⟨hu₁ hz.1, (hcl hz.2).1.1⟩
    ne_zero := fun s hs ↦ (hcl hs).2 }, fun p hp ↦ ⟨hCB hp, hCA ⟨p, hp, rfl⟩, ?_⟩, ?_⟩
  · change p.2 ∈ interior K₂
    rw [show p.2 = t from (hCK hp).2]
    exact htK₂
  · refine Set.disjoint_left.2 ?_
    rintro p hpK ⟨z, hz, rfl⟩
    exact (hsub₂ ⟨hu₂ hz.1, (hcl hz.2).1.2⟩).2 hpK

end CobordismGeneral.FramedFunctions
