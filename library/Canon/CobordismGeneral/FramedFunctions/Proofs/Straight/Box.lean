import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.Map

/-!
# Boxes of a straight map

Near each point of the members in the domain of a straight map the map has, over the parameters, an
inverse on an open set of coordinates: a box.  In a box the members are parametrised with the
frame as coordinate frame, and the map itself gives the coordinates on the ambient space.

## Main definitions

* `CobordismGeneral.FramedFunctions.StraightBox`.

## Main results

* `CobordismGeneral.FramedFunctions.exists_straightBox`: boxes exist around each point.
* `CobordismGeneral.FramedFunctions.StraightBox.fibreDeriv_chart`: the partial derivatives of the
  chart are the frame.
-/

open CategoryTheory Set Filter Canon.Bordism
open CobordismLow.Generic (IsChartBound)
open scoped Topology ContDiff

noncomputable section

namespace CobordismGeneral.FramedFunctions

variable {n m N : ℕ} {k : Fin n → ℕ} {b : SimplexCategory} {D : FieldType n} {R : FrameReading D}
  {x : StructuredFamily (fieldStructure D) m k b}
  {W : Set (Coords n N × Canon.TopologicalSimplex b.len)}
  {ξ : Coords n N × Canon.TopologicalSimplex b.len → Fin n → ℝ}

/-- An inverse of a map on an open set of coordinates over the parameters, with values on the
members, together with an open set of the ambient space meeting the members there only. -/
structure StraightBox (x : StructuredFamily (fieldStructure D) m k b)
    (W : Set (Coords n N × Canon.TopologicalSimplex b.len))
    (ξ : Coords n N × Canon.TopologicalSimplex b.len → Fin n → ℝ) where
  /-- The coordinates over the parameters. -/
  source : Set ((Fin n → ℝ) × Canon.TopologicalSimplex b.len)
  isOpen_source : IsOpen source
  /-- The chart. -/
  chart : (Fin n → ℝ) × Canon.TopologicalSimplex b.len → Coords n N
  /-- The open set meeting the members in the box. -/
  domain : Set (Coords n N × Canon.TopologicalSimplex b.len)
  isOpen_domain : IsOpen domain
  domain_subset : domain ⊆ W
  isSmoothAlongFibres_chart : IsSmoothAlongFibres chart source
  mem_domain : ∀ z ∈ source, (chart z, z.2) ∈ domain
  mem_total : ∀ z ∈ source, inclPoint N (chart z, z.2) ∈ x.family.total
  coord_chart : ∀ z ∈ source, ξ (chart z, z.2) = z.1
  chart_coord : ∀ p ∈ domain, inclPoint N p ∈ x.family.total →
    (ξ p, p.2) ∈ source ∧ chart (ξ p, p.2) = p.1

/-- **The partial derivatives of the chart are the vectors of the frame.** -/
theorem StraightBox.fibreDeriv_chart (B : StraightBox x W ξ) (hξ : IsStraightMap R x W ξ)
    (hN : IsChartBound x.family N) {z : (Fin n → ℝ) × Canon.TopologicalSimplex b.len}
    (hz : z ∈ B.source) (i : Fin n) :
    fibreDeriv B.chart z (Pi.single i 1) =
      frameVector R x N ⟨_, B.mem_total z hz⟩ i := by
  have hO : IsOpen B.source := B.isOpen_source
  have hqW : (B.chart z, z.2) ∈ W := B.domain_subset (B.mem_domain z hz)
  have hd : HasFDerivAt (fun w ↦ B.chart (w, z.2)) (fibreDeriv B.chart z) z.1 :=
    B.isSmoothAlongFibres_chart.hasFDerivAt hz
  have hmem : ∀ᶠ w in 𝓝 z.1, (w, z.2) ∈ B.source :=
    (hO.preimage (Continuous.prodMk_left z.2)).eventually_mem hz
  -- the map undoes the chart
  have hid : ∀ v, fibreDeriv ξ (B.chart z, z.2) (fibreDeriv B.chart z v) = v := fun v ↦ by
    have h₁ : HasFDerivAt (fun w ↦ ξ (B.chart (w, z.2), z.2))
        ((fibreDeriv ξ (B.chart z, z.2)).comp (fibreDeriv B.chart z)) z.1 :=
      HasFDerivAt.comp (g := fun e ↦ ξ (e, z.2)) z.1
        (hξ.smooth.hasFDerivAt (q := (B.chart z, z.2)) hqW) hd
    have h₂ : HasFDerivAt (fun w ↦ ξ (B.chart (w, z.2), z.2))
        (ContinuousLinearMap.id ℝ (Fin n → ℝ)) z.1 :=
      (hasFDerivAt_id z.1).congr_of_eventuallyEq
        (hmem.mono fun w hw ↦ B.coord_chart (w, z.2) hw)
    exact DFunLike.congr_fun (h₁.unique h₂) v
  -- and the chart goes along the member
  have hT : fibreDeriv B.chart z (Pi.single i 1) ∈ Submodule.span ℝ (tangentConeAt ℝ
      {v | (v, z.2) ∈ inclPoint N ⁻¹' x.family.total} (B.chart z)) := by
    refine Submodule.subset_span ?_
    have hw : (Pi.single i 1 : Fin n → ℝ) ∈
        tangentConeAt ℝ {w | (w, z.2) ∈ B.source} z.1 := by
      rw [tangentConeAt_of_mem_nhds hmem]
      trivial
    have hsub : (fun w ↦ B.chart (w, z.2)) ''
        {w | (w, z.2) ∈ B.source} ⊆
          {v | (v, z.2) ∈ inclPoint N ⁻¹' x.family.total} := by
      rintro _ ⟨w, hw, rfl⟩
      exact B.mem_total (w, z.2) hw
    exact tangentConeAt_mono hsub (hd.hasFDerivWithinAt.mapsTo_tangent_cone hw)
  rw [hξ.eq_frameVector hN (q := (B.chart z, z.2)) (B.mem_total z hz) hqW hT, hid]
  simp [Pi.single_apply]

/-- The differential of a straight map is bijective on the tangent space of a member, read through
a linear map onto that space. -/
theorem IsStraightMap.bijective_fibreDeriv_comp (hξ : IsStraightMap R x W ξ)
    (hN : IsChartBound x.family N) {q : Coords n N × Canon.TopologicalSimplex b.len}
    (hq : inclPoint N q ∈ x.family.total) (hqW : q ∈ W)
    {A : Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ inclPoint N ⁻¹' x.family.total} q.1)
      →L[ℝ] Coords n N}
    (hA : A.range =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ inclPoint N ⁻¹' x.family.total} q.1)) :
    Function.Bijective ((fibreDeriv ξ q).comp A).toLinearMap := by
  have hfin : Module.finrank ℝ (Submodule.span ℝ
      (tangentConeAt ℝ {e | (e, q.2) ∈ inclPoint N ⁻¹' x.family.total} q.1)) = n :=
    (congrArg (fun S : Submodule ℝ (Coords n N) ↦ Module.finrank ℝ S)
      (span_frameVector hN hq (R := R)).symm).trans
      ((finrank_span_eq_card (linearIndependent_frameVector hN hq)).trans (Fintype.card_fin n))
  have hsurj : Function.Surjective ((fibreDeriv ξ q).comp A).toLinearMap := by
    intro a
    have hv : ∑ i, a i • frameVector R x N ⟨_, hq⟩ i ∈ A.range := by
      rw [hA, ← span_frameVector hN hq (R := R)]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
    obtain ⟨u, hu⟩ := hv
    refine ⟨u, ?_⟩
    change fibreDeriv ξ q (A u) = a
    rw [show A u = _ from hu, hξ.fibreDeriv_sum hq hqW]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (hfin.trans (Module.finrank_fin_fun ℝ).symm)).2 hsurj, hsurj⟩

/-- A graph of the members over an open set of parameters, on which the map is inverted, gives a
box. -/
theorem exists_straightBox_of_graph {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (π : Coords n N →L[ℝ] T) {O₂ : Set (T × Canon.TopologicalSimplex b.len)} (hO₂ : IsOpen O₂)
    {sec : T × Canon.TopologicalSimplex b.len → Coords n N} (hsec : IsSmoothAlongFibres sec O₂)
    {X : Set (Coords n N × Canon.TopologicalSimplex b.len)} (hX : IsOpen X) (hXW : X ⊆ W)
    (hsecX : ∀ y ∈ O₂, (sec y, y.2) ∈ X)
    (hval : ∀ y ∈ O₂, inclPoint N (sec y, y.2) ∈ x.family.total ∧ π (sec y) = y.1)
    (huniq : ∀ p ∈ X, inclPoint N p ∈ x.family.total → sec (π p.1, p.2) = p.1)
    (G : OpenPartialHomeomorph (T × Canon.TopologicalSimplex b.len)
      ((Fin n → ℝ) × Canon.TopologicalSimplex b.len)) (hGO : G.source ⊆ O₂)
    (hG : ∀ y ∈ G.source, G y = (ξ (sec y, y.2), y.2))
    (hGs : IsSmoothAlongFibres (fun z ↦ (G.symm z).1) G.target) :
    ∃ B : StraightBox x W ξ, B.domain = X ∩ (fun p ↦ (π p.1, p.2)) ⁻¹' G.source := by
  have hsymm : ∀ z ∈ G.target,
      ((G.symm z).1, z.2) = G.symm z ∧ G.symm z ∈ O₂ ∧ ξ (sec (G.symm z), z.2) = z.1 :=
    fun z hz ↦ by
    have h := G.right_inv hz
    rw [hG _ (G.map_target hz)] at h
    have h₂ : (G.symm z).2 = z.2 := congrArg Prod.snd h
    refine ⟨Prod.ext rfl h₂.symm, hGO (G.map_target hz), ?_⟩
    have h₁ := congrArg Prod.fst h
    rwa [h₂] at h₁
  have hchart : ∀ z ∈ G.target, (sec ((G.symm z).1, z.2), z.2) ∈ X ∩
        (fun p ↦ (π p.1, p.2)) ⁻¹' G.source ∧
      inclPoint N (sec ((G.symm z).1, z.2), z.2) ∈ x.family.total ∧
      ξ (sec ((G.symm z).1, z.2), z.2) = z.1 := fun z hz ↦ by
    obtain ⟨he, hzO, hξz⟩ := hsymm z hz
    have h₂ : (G.symm z).2 = z.2 := (congrArg Prod.snd he).symm
    have h := hsecX _ hzO
    have hv := hval _ hzO
    rw [h₂] at h hv
    rw [he]
    refine ⟨⟨h, ?_⟩, hv.1, hξz⟩
    change (π (sec (G.symm z)), z.2) ∈ G.source
    rw [hv.2, he]
    exact G.map_target hz
  refine ⟨{
    source := G.target
    isOpen_source := G.open_target
    chart := fun z ↦ sec ((G.symm z).1, z.2)
    domain := X ∩ (fun p ↦ (π p.1, p.2)) ⁻¹' G.source
    isOpen_domain := hX.inter (G.open_source.preimage
      ((π.continuous.comp continuous_fst).prodMk continuous_snd))
    domain_subset := inter_subset_left.trans hXW
    isSmoothAlongFibres_chart := hsec.comp hGs G.open_target hO₂ fun z hz ↦ by
      change ((G.symm z).1, z.2) ∈ O₂
      rw [(hsymm z hz).1]
      exact (hsymm z hz).2.1
    mem_domain := fun z hz ↦ (hchart z hz).1
    mem_total := fun z hz ↦ (hchart z hz).2.1
    coord_chart := fun z hz ↦ (hchart z hz).2.2
    chart_coord := fun p hp hpx ↦ ?_ }, rfl⟩
  have hps := huniq p hp.1 hpx
  have hGp : G (π p.1, p.2) = (ξ p, p.2) := by rw [hG _ hp.2, hps]
  refine ⟨hGp ▸ G.map_source hp.2, ?_⟩
  change sec ((G.symm (ξ p, p.2)).1, p.2) = p.1
  rw [← hGp, G.left_inv hp.2]
  exact hps

/-- **Boxes exist** around each point of the members in the domain of a straight map, inside a
given open set. -/
theorem exists_straightBox (hN : IsChartBound x.family N) (hξ : IsStraightMap R x W ξ)
    {q : Coords n N × Canon.TopologicalSimplex b.len} (hq : inclPoint N q ∈ x.family.total)
    (hqW : q ∈ W) {O : Set (Coords n N × Canon.TopologicalSimplex b.len)} (hO : IsOpen O)
    (hqO : q ∈ O) :
    ∃ B : StraightBox x W ξ, B.domain ⊆ O ∧ q ∈ B.domain := by
  let T := Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ inclPoint N ⁻¹' x.family.total} q.1)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : Coords n N →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨O₁, W₁, sec, hO₁, hW₁, hqW₁, hsec, hval, huniq⟩ :=
    hN.total.exists_graph (p := q) hq rfl π hπ
  obtain ⟨hy₀, hsq⟩ := huniq q hqW₁ hq
  let y₀ : T × Canon.TopologicalSimplex b.len := (π q.1, q.2)
  let X := (W ∩ O) ∩ W₁
  have hX : IsOpen X := (hξ.isOpen.inter hO).inter hW₁
  let O₂ : Set (T × Canon.TopologicalSimplex b.len) := O₁ ∩ (fun y ↦ (sec y, y.2)) ⁻¹' X
  have hO₂ : IsOpen O₂ :=
    (hsec.continuousOn.prodMk continuousOn_snd).isOpen_inter_preimage hO₁ hX
  have hy₀₂ : y₀ ∈ O₂ := ⟨hy₀, by
    change (sec y₀, q.2) ∈ X
    rw [show sec y₀ = q.1 from hsq]
    exact ⟨⟨hqW, hqO⟩, hqW₁⟩⟩
  have hψ : IsSmoothAlongFibres (fun y : T × Canon.TopologicalSimplex b.len ↦ ξ (sec y, y.2)) O₂ :=
    hξ.smooth.comp (hsec.mono inter_subset_left) hO₂ hξ.isOpen fun y hy ↦ hy.2.1.1
  -- the derivative at the point is bijective
  have hd : fibreDeriv (fun y : T × Canon.TopologicalSimplex b.len ↦ ξ (sec y, y.2)) y₀ =
      (fibreDeriv ξ q).comp (fibreDeriv sec y₀) := by
    have h := hξ.smooth.hasFDerivAt (q := q) hqW
    rw [← show sec y₀ = q.1 from hsq] at h
    exact (HasFDerivAt.comp (g := fun e ↦ ξ (e, q.2)) y₀.1 h (hsec.hasFDerivAt hy₀)).fderiv
  have hbij := hξ.bijective_fibreDeriv_comp hN hq hqW (A := fibreDeriv sec y₀)
    (span_tangentConeAt_of_graph π hπ hO₁ hW₁ hsec hval huniq hqW₁ hq).symm
  obtain ⟨G, hy₀G, hGO, hG, hGs⟩ := hψ.exists_openPartialHomeomorph hO₂ hy₀₂
    (LinearEquiv.ofBijective _ hbij).toContinuousLinearEquiv
    (hd.symm ▸ ContinuousLinearMap.ext fun u ↦ rfl)
  obtain ⟨B, hB⟩ := exists_straightBox_of_graph (W := W) (ξ := ξ) π hO₂
    (hsec.mono inter_subset_left) hX (fun p hp ↦ hp.1.1) (fun y hy ↦ hy.2)
    (fun y hy ↦ hval y hy.1) (fun p hp hpx ↦ (huniq p hp.2 hpx).2) G hGO hG hGs
  exact ⟨B, hB ▸ fun p hp ↦ hp.1.1.2, hB ▸ ⟨⟨⟨hqW, hqO⟩, hqW₁⟩, hy₀G⟩⟩

end CobordismGeneral.FramedFunctions
