import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.BoxStep
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.Cover
import Canon.CobordismLow.DimensionTwo.Proofs.OrbitStage.GenericStep

/-!
# Families in position over all parameters

A family of labelled surfaces in position over the boundary of the simplex of parameters deforms,
fixing the boundary, to one in position over all parameters.  Boxes of orbits over parameters
inside cover the critical points which are not near those over the boundary, and one box after
another is made valid along orbits: the last time is first moved to have derivatives of finite
order along the orbits, and then changed, with the labels, by the engine.

## Main results

* `CobordismLow.DimensionTwo.Framed.exists_orbitStage`.
-/

open CategoryTheory Opposite Set Metric Filter Canon Canon.Bordism
open CobordismLow.Generic (Move IsChartBound)
open CobordismLow.Opens (value)
open scoped Topology ContDiff

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}

/-- The critical points lie in an open set which meets the members only in a compact set of valid
points, and in the cores of a number of boxes over parameters inside. -/
def HasOrbitCovering (N j : ℕ) (x : StructuredFamily (fieldStructure labelType) m k b) : Prop :=
  IsChartBound x.family N ∧
  ∃ (W : Set (Coords N × Canon.TopologicalSimplex b.len))
    (f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N)
    (S O : Set (Coords N × Canon.TopologicalSimplex b.len)) (B : Fin j → OrbitBox x W f),
    IsFrameExtension x W f ∧ IsCompact S ∧ S ⊆ W ∧ (∀ q ∈ S, inclPoint N q ∈ x.family.total) ∧
      (∀ q ∈ S, IsOrbitValidAt x f q) ∧ IsOpen O ∧
      (∀ q ∈ O, inclPoint N q ∈ x.family.total → q ∈ S) ∧
      (∀ i, ∀ s ∈ (B i).params, ∀ l, s l ≠ 0) ∧ criticalSet x N ⊆ O ∪ ⋃ i, (B i).core

/-- A family in position over the boundary has a covering. -/
theorem exists_hasOrbitCovering {x : StructuredFamily (fieldStructure labelType) m k b}
    (h : IsOrbitValidOver x N {s | ∃ j, s j = 0}) : ∃ j, HasOrbitCovering N j x := by
  obtain ⟨hN, W, f, hf, hW, hbd⟩ := h
  let inBox : Set (Coords N × Canon.TopologicalSimplex b.len) :=
    (fun q ↦ (q.1.2, q.2)) ⁻¹' x.family.intervals.box
  let good : Set (Coords N × Canon.TopologicalSimplex b.len) :=
    W ∩ inBox ∩ {q | IsOrbitValidAt x f q}
  have hinBox : IsOpen inBox := by
    have e : inBox = ⋂ i : Fin 2, {p | (x.family.intervals i).lo 0 p.2 < p.1.2 i ∧
        p.1.2 i < (x.family.intervals i).hi (Fin.last _) p.2} := by
      ext p
      simp only [mem_iInter]
      exact forall_congr' fun i ↦ Iff.rfl
    rw [e]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt (((x.family.intervals i).continuous_lo 0).comp continuous_snd) (by fun_prop)).inter
        (isOpen_lt (by fun_prop) (((x.family.intervals i).continuous_hi _).comp continuous_snd))
  obtain ⟨S, n, B, hS, hSgood, hB, hcov⟩ := exists_orbitCover hN hf hW (good := good)
    fun q hq hs ↦ by
      have hqbox : q ∈ inBox := fun i ↦ by
        simpa [inclPoint_eq, inclLinear, timeParam] using
          x.family.isBordismFamily_total.mem_box _ hq.1 i
      filter_upwards [(hf.1.inter hinBox).eventually_mem (show q ∈ W ∩ inBox from ⟨hW hq, hqbox⟩),
        eventually_isOrbitValidAt hf (hW hq) hq.1
          ((hf.isOrbitValidAt_iff hq (hW hq)).2 (hbd q hq hs))] with p hp hv using ⟨hp, hv⟩
  let Kt := (fun q : Coords N × Canon.TopologicalSimplex b.len ↦ (q.1.2, q.2)) '' S
  have hKt : IsCompact Kt := hS.image (by fun_prop)
  have hKtbox : Kt ⊆ x.family.intervals.box := by
    rintro _ ⟨q, hq, rfl⟩
    exact (hSgood hq).1.2
  refine ⟨n, hN, W, f, S ∩ inclPoint N ⁻¹' x.family.total, interior S, B, hf, ?_,
    fun q hq ↦ (hSgood hq.1).1.1, fun q hq ↦ hq.2, fun q hq ↦ (hSgood hq.1).2, isOpen_interior,
    fun q hq hqx ↦ ⟨interior_subset hq, hqx⟩, hB, hcov⟩
  have e : S ∩ inclPoint N ⁻¹' x.family.total = S ∩
      familyCoords N '' (x.family.total ∩ timeParam ⁻¹' Kt) := by
    refine Subset.antisymm (fun q hq ↦ ⟨hq.1, inclPoint N q, ⟨hq.2, q, hq.1, ?_⟩, ?_⟩) ?_
    · simp [timeParam, inclPoint_eq, inclLinear]
    · simp [familyCoords, inclPoint_eq, projLinear_inclLinear]
    · rintro _ ⟨hqS, p, hp, rfl⟩
      refine ⟨hqS, ?_⟩
      show inclPoint N (familyCoords N p) ∈ x.family.total
      rw [familyCoords, inclPoint_projLinear (hN.zero p hp.1)]
      exact hp.1
  rw [e]
  exact hS.inter_right
    (((x.family.isBordismFamily_total.proper Kt hKt hKtbox).image
      (((projLinear 2 N).continuous.comp continuous_fst).prodMk continuous_snd)).isClosed)

/-- One box of a covering is removed by a deformation fixing the boundary. -/
theorem exists_hasOrbitCovering_step {j : ℕ}
    {x : StructuredFamily (fieldStructure labelType) m k b} (h : HasOrbitCovering N (j + 1) x) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      G.FixesOver {s | ∃ l, s l = 0} ∧ HasOrbitCovering N j y := by
  obtain ⟨hN, W, f, S, O, B, hf, hS, hSW, hSx, hSv, hO, hOS, hB, hcov⟩ := h
  let B₀ := B 0
  obtain ⟨P₁, hP₁, hKP, hP₁B⟩ := exists_compact_between B₀.isCompact_coreParams
    B₀.isOpen_params B₀.coreParams_subset
  have hpos := B₀.radius_pos
  have hR : B₀.radius * (3 / 4) < B₀.radius := by linarith
  have hbd : ∀ s ∈ P₁, ∀ l, s l ≠ 0 := fun s hs ↦ hB 0 s (hP₁B hs)
  -- finite order
  obtain ⟨x₁, G₁, F₁, W₁, f₁, d, hG₁, hM₁, hcrit₁, hval₁, hord⟩ :=
    B₀.exists_finiteOrderStep hN hf hS hSW hSx hSv
      (hO.union (isOpen_iUnion fun i ↦ (B i).isOpen_core)) hcov hR hP₁ hP₁B hbd
  choose B₁ hrad₁ hpar₁ hcore₁ hchart₁ hmem₁ using fun i ↦ hM₁.exists_orbitBox (B i)
  let im₁ : Coords N × Canon.TopologicalSimplex b.len →
      Coords N × Canon.TopologicalSimplex b.len := fun q ↦ (F₁.chartMap q, q.2)
  have hU₁ : IsOpen (im₁ '' O ∪ ⋃ i, (B₁ i).core) :=
    (F₁.isOpenMap_chartMap_prod _ hO).union (isOpen_iUnion fun i ↦ (B₁ i).isOpen_core)
  have hcov₁ : criticalSet x₁ N ⊆ im₁ '' O ∪ ⋃ i, (B₁ i).core := fun q' hq' ↦ by
    obtain ⟨q, hq, rfl⟩ := hcrit₁ hq'
    exact hq.imp (mem_image_of_mem im₁) fun h ↦ by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, (hmem₁ i q).2 hi⟩
  -- the engine
  obtain ⟨x₂, G₂, F₂, W₂, f₂, hG₂, hM₂, hcrit₂, hval₂⟩ :=
    (B₁ 0).exists_boxStep hM₁.chartBound hM₁.extension (hS.image F₁.continuous_chartMap_prod)
      (by rintro _ ⟨q, hq, rfl⟩; exact (hM₁.mem_open q).2 (hSW hq))
      (by rintro _ ⟨q, hq, rfl⟩; exact (hM₁.mem_total q).2 (hSx q hq))
      (by rintro _ ⟨q, hq, rfl⟩; exact hval₁ q hq) hU₁ hcov₁ (r := B₀.radius / 2)
      (R := B₀.radius * (3 / 4)) (by linarith) (by linarith) (by rw [hrad₁]; exact hR) hP₁
      (by rw [hcore₁]; exact hKP) (by rw [hpar₁]; exact hP₁B) hbd (d := d) (by
        rintro _ ⟨q, hq, rfl⟩
        simp only [hchart₁]
        exact hord _ ⟨q, hq, rfl⟩)
  choose B₂ hrad₂ hpar₂ hcore₂ hchart₂ hmem₂ using fun i ↦ hM₂.exists_orbitBox (B₁ i)
  let im₂ : Coords N × Canon.TopologicalSimplex b.len →
      Coords N × Canon.TopologicalSimplex b.len := fun q ↦ (F₂.chartMap q, q.2)
  let S₂ := im₂ '' (im₁ '' S ∪ (B₁ 0).square (B₀.radius / 2) (B₁ 0).coreParams)
  obtain ⟨G, hG⟩ := Tower.exists_concatenation_fixesOver G₁ G₂ hG₁ hG₂
  have hsq : (B₁ 0).square (B₀.radius / 2) (B₁ 0).coreParams ⊆
      W₁ ∩ inclPoint N ⁻¹' x₁.family.total := by
    rintro _ ⟨q, hq, rfl⟩
    have hq' : q ∈ ball (0 : ℝ × ℝ) (B₁ 0).radius ×ˢ (B₁ 0).params :=
      ⟨closedBall_subset_ball (by rw [hrad₁]; linarith) hq.1, (B₁ 0).coreParams_subset hq.2⟩
    exact ⟨(B₁ 0).domain_subset ((B₁ 0).mem_domain q hq'), (B₁ 0).mem_total q hq'⟩
  refine ⟨x₂, G, hG, hM₂.chartBound, W₂, f₂, S₂, im₂ '' (im₁ '' O ∪ (B₁ 0).core),
    fun i ↦ B₂ i.succ, hM₂.extension, ?_, ?_, ?_, ?_,
    F₂.isOpenMap_chartMap_prod _ ((F₁.isOpenMap_chartMap_prod _ hO).union (B₁ 0).isOpen_core), ?_,
    fun i s hs ↦ hB i.succ s (by rwa [hpar₂, hpar₁] at hs), ?_⟩
  · exact IsCompact.image ((hS.image F₁.continuous_chartMap_prod).union
      ((B₁ 0).isCompact_square (by rw [hrad₁]; linarith) (B₁ 0).isCompact_coreParams
        (B₁ 0).coreParams_subset)) F₂.continuous_chartMap_prod
  · rintro _ ⟨q, hq, rfl⟩
    refine (hM₂.mem_open q).2 (hq.elim ?_ fun h ↦ (hsq h).1)
    rintro ⟨p, hp, rfl⟩
    exact (hM₁.mem_open p).2 (hSW hp)
  · rintro _ ⟨q, hq, rfl⟩
    refine (hM₂.mem_total q).2 (hq.elim ?_ fun h ↦ (hsq h).2)
    rintro ⟨p, hp, rfl⟩
    exact (hM₁.mem_total p).2 (hSx p hp)
  · rintro _ ⟨q, hq, rfl⟩
    exact hval₂ q hq
  · rintro _ ⟨q, hq, rfl⟩ hqx
    refine ⟨q, hq.imp ?_ fun hc ↦ ?_, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hOS p hp ((hM₁.mem_total p).1 ((hM₂.mem_total _).1 hqx)), rfl⟩
    · obtain ⟨h₁, -, h₃⟩ := (B₁ 0).chart_coord q hc.1.1 ((hM₂.mem_total q).1 hqx)
      have hc' : (B₁ 0).coord q ∈ ball (0 : ℝ × ℝ) ((B₁ 0).radius / 2) := hc.1.2
      rw [hrad₁ 0] at hc'
      exact ⟨((B₁ 0).coord q, q.2), ⟨ball_subset_closedBall hc', interior_subset hc.2⟩,
        Prod.ext h₃ rfl⟩
  · intro q' hq'
    obtain ⟨q, hq, rfl⟩ := hcrit₂ hq'
    rcases hq with hq | hq
    · exact .inl ⟨q, .inl hq, rfl⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      induction i using Fin.cases with
      | zero => exact .inl ⟨q, .inr hi, rfl⟩
      | succ i => exact .inr (mem_iUnion.2 ⟨i, (hmem₂ i.succ q).2 hi⟩)

/-- **A family in position over all parameters.** A family in position over the boundary deforms,
fixing it, to one in position over all parameters. -/
theorem exists_orbitStage (x : StructuredFamily (fieldStructure labelType) m k b)
    (h : IsOrbitValidOver x N {s | ∃ j, s j = 0}) :
    ∃ (y : StructuredFamily (fieldStructure labelType) m k b) (G : Tower.Deformation x y),
      G.FixesOver {s | ∃ j, s j = 0} ∧ IsOrbitValidOver y N univ := by
  obtain ⟨n, hn⟩ := exists_hasOrbitCovering h
  obtain ⟨y, G, hG, hN, W, f, S, O, B, hf, -, hSW, -, hSv, -, hOS, -, hcov⟩ :=
    Tower.exists_fixesOver_induction (P := HasOrbitCovering N)
      (fun _ _ h ↦ exists_hasOrbitCovering_step h) n x hn
  · have hsub : criticalSet y N ⊆ S := fun q hq ↦
      hOS q ((hcov hq).resolve_right fun h ↦ (mem_iUnion.1 h).choose.elim0) hq.1
    exact ⟨y, G, hG, hN, W, f, hf, hsub.trans hSW, fun q hq _ ↦
      (hf.isOrbitValidAt_iff hq (hSW (hsub hq))).1 (hSv q (hsub hq))⟩
end CobordismLow.DimensionTwo.Framed
