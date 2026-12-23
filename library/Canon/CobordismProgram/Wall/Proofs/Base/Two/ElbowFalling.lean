import Canon.CobordismProgram.Wall.Proofs.Base.Two.Elbow

/-!
# The leg off the wall

Below the cut the leg labelled zero stays off the wall, and its two intervals may be moved
together: so off the wall it is in the component of a degenerate edge.

## Main definitions

* `CobordismProgram.Walls.fallingPoint`: the point the leg off the wall shrinks to.

## Main results

* `CobordismProgram.Walls.π₀_mk_member`: families of one leg over a stage are in one component.
* `CobordismProgram.Walls.π₀_mk_fallingLeg`: the leg off the wall.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherCat
open CobordismLow (MovingGrid)
open CobordismLow.DimensionOne (Index vertexIndex labelsIndex)
open CobordismLow.Opens (value fieldBord fieldBord_map_apply)
open CobordismLow.Sites.BirthPath (share share_comp_map_zero share_comp_map_one)
open CobordismGeneral.Slices (slicedType)
open scoped unitInterval

noncomputable section

namespace CobordismProgram.Walls

/-- **The families of one leg over a stage are in one component.** -/
theorem π₀_mk_member {K : ℝ → (Fin 2 → ℝ) → Prop} (L : Legs 1 1)
    (hwall : ∀ i (t : Fin 1 → ℝ) (s : I), t ∈ L.grid.span s → L.height i (t 0, s) = 0 →
      (∀ j, t 0 ∉ Icc (L.grid.lo 0 j s) (L.grid.hi 0 j s)) ∧
        0 < L.scale i (t 0, s) * L.dir i (t 0, s) 0 * wallCoord (L.velocity i (t, s)))
    (hK : ∀ i (t : Fin 1 → ℝ) (s : I), t ∈ L.grid.span s →
      K (L.height i (t 0, s)) (L.dir i (t 0, s)))
    {x y : ((slicedWallSubOn K).toDiagram.obj (Index.mk 1 1)) _⦋0⦌}
    (hx : x.1 = L.member (a := ⦋0⦌) (ContinuousMap.const _ 0))
    (hy : y.1 = L.member (a := ⦋0⦌) (ContinuousMap.const _ 1)) :
    SSet.π₀.mk x = SSet.π₀.mk y := by
  let z : ((slicedWallSubOn K).toDiagram.obj (Index.mk 1 1)) _⦋1⦌ :=
    ⟨L.member (a := ⦋1⦌) share, L.member_mem (d := Index.mk 1 1) (l := op ⦋1⦌) (φ := some)
      (γ := fun _ ↦ OrderHom.id) share (StructuredFamily.reindex_id _).symm hwall hK⟩
  refine SSet.π₀.sound (SSet.Edge.mk (x₀ := x) (x₁ := y) z ?_ ?_)
  · refine Subtype.ext ((L.member_comp_map share _).symm.trans ?_)
    exact (congrArg (L.member (a := ⦋0⦌)) share_comp_map_zero).trans hx.symm
  · refine Subtype.ext ((L.member_comp_map share _).symm.trans ?_)
    exact (congrArg (L.member (a := ⦋0⦌)) share_comp_map_one).trans hy.symm

section Falling

/-- The intervals of the shrinking leg. -/
def shrinkIntervals : MovingGrid I fun _ : Fin 1 ↦ 1 where
  lo _ j := ⟨fun s ↦ ![-(1 / 2), 7 / 8 - 11 / 8 * (s : ℝ)] j, by
    fin_cases j <;> simp <;> fun_prop⟩
  hi _ j := ⟨fun s ↦ ![1 / 2 + 7 / 16 * (s : ℝ), 15 / 16] j, by
    fin_cases j <;> simp <;> fun_prop⟩
  lo_lt_hi _ j s := by
    have h₁ := s.2.1
    have h₂ := s.2.2
    fin_cases j <;> simp <;> linarith
  monotone_lo _ s i j h := by
    have h₂ := s.2.2
    fin_cases i <;> fin_cases j <;> simp at h ⊢
    linarith
  monotone_hi _ s i j h := by
    have h₂ := s.2.2
    fin_cases i <;> fin_cases j <;> simp at h ⊢
    linarith

/-- Its times are those of the legs. -/
theorem mem_span_shrinkIntervals {s : I} {t : Fin 1 → ℝ} :
    t ∈ shrinkIntervals.span s ↔ t 0 ∈ Ioo (-(1 / 2) : ℝ) (15 / 16) := by
  refine ⟨fun h ↦ ?_, fun h r ↦ ?_⟩
  · simpa [shrinkIntervals] using h 0
  · obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
    simpa [shrinkIntervals] using h

/-- The leg off the wall with shrinking intervals. -/
def shrinkGraph : Legs 1 1 where
  grid := shrinkIntervals
  span_subset s t ht :=
    ⟨(mem_span_shrinkIntervals.1 ht).1, (mem_span_shrinkIntervals.1 ht).2.trans (by norm_num)⟩
  height _ q := elbowGraphs.height 0 q
  contDiffOn_height _ := elbowGraphs.contDiffOn_height 0
  bounded_height _ := elbowGraphs.bounded_height 0
  injective_height _ _ _ _ _ := Subsingleton.elim _ _
  dir _ q := elbowGraphs.dir 0 q
  continuousOn_dir _ := elbowGraphs.continuousOn_dir 0
  dir_ne_zero _ q hq := elbowGraphs.dir_ne_zero 0 q hq
  scale _ q := elbowGraphs.scale 0 q
  continuousOn_scale _ := elbowGraphs.continuousOn_scale 0
  scale_ne_zero _ q hq := elbowGraphs.scale_ne_zero 0 q hq

/-- It does not meet the wall. -/
theorem height_shrinkGraph_pos {t : Fin 1 → ℝ} {s : I} (ht : t ∈ shrinkIntervals.span s)
    (i : Fin 1) : 0 < shrinkGraph.height i (t 0, s) := by
  have h := circleRoot_pos (shrinkGraph.span_subset s t ht)
  change 0 < 3 / 5 + legSide 0 * circleRoot (t 0)
  simp [legSide]
  linarith

/-- Its values are off the wall in both halves. -/
theorem inBothHalves_shrinkGraph (i : Fin 1) (t : Fin 1 → ℝ) (s : I)
    (ht : t ∈ shrinkIntervals.span s) :
    InBothHalves (k := 0) (shrinkGraph.height i (t 0, s)) (shrinkGraph.dir i (t 0, s)) :=
  ⟨(inWallHalf_iff _ _ _).2 (Or.inr (Or.inr ⟨(height_shrinkGraph_pos ht i).ne', mul_ne_zero
      (left_ne_zero_of_mul_eq_one (legSide_mul_self 0))
      (circleRoot_pos (shrinkGraph.span_subset s t ht)).ne'⟩)),
    Or.inl (height_shrinkGraph_pos ht i).ne'⟩

/-- The leg with both intervals shrunk to one. -/
def shrunkLeg : ((slicedWallSubOn (InBothHalves (k := 0))).toDiagram.obj (Index.mk 1 1)) _⦋0⦌ :=
  ⟨shrinkGraph.member (a := ⦋0⦌) (ContinuousMap.const _ 1),
    shrinkGraph.member_mem (d := Index.mk 1 1) (l := op ⦋0⦌) (φ := some)
      (γ := fun _ ↦ OrderHom.id) _ (StructuredFamily.reindex_id _).symm
      (fun i _ _ ht h0 ↦ absurd h0 (height_shrinkGraph_pos ht i).ne') inBothHalves_shrinkGraph⟩

/-- **The point the leg off the wall shrinks to.** -/
def fallingPoint : ((slicedWallSubOn (InBothHalves (k := 0))).toDiagram.obj (Index.mk 1 0)) _⦋0⦌ :=
  ((slicedWallSubOn (InBothHalves (k := 0))).toDiagram.map
    (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0))).app (op ⦋0⦌) shrunkLeg

/-- **The leg off the wall is in the component of a degenerate edge.** -/
theorem π₀_mk_fallingLeg :
    SSet.π₀.mk fallingLeg = SSet.π₀.mk
      (((slicedWallSubOn (InBothHalves (k := 0))).toDiagram.map
        (vertexIndex 1 (SimplexCategory.σ (0 : Fin 1)))).app (op ⦋0⦌) fallingPoint) := by
  refine π₀_mk_member shrinkGraph (fun i _ _ ht h0 ↦ absurd h0 (height_shrinkGraph_pos ht i).ne')
    inBothHalves_shrinkGraph ?_ ?_
  · refine (fieldBord_map_apply
      (labelsIndex (SegalGamma.segalMorphism 2 0) 1) elbowLegs.1).trans ?_
    refine StructuredFamily.eq_of_value_eq
      (BordismFamily.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
    · funext r
      obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
      refine IntervalFamily.ext (funext fun j ↦ funext fun x ↦ ?_)
        (funext fun j ↦ funext fun x ↦ ?_) <;>
      · change ![_, _] j = ![_, _] j
        fin_cases j <;> norm_num
    · obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) β 0
      refine mem_part_reindex_self.trans (Iff.trans ?_ (shrinkGraph.mem_part_member _).symm)
      constructor
      · rintro ⟨-, (i : Fin 2), hφ, hi⟩
        obtain rfl : i = 0 := by
          rw [Bridge.toCanonGamma_map_segalMorphism] at hφ
          by_contra hne
          exact Option.some_ne_none _ (hφ.symm.trans (if_neg hne))
        obtain ⟨ht, hx⟩ := (elbowGraphs.mem_part_member _).1 hi
        exact ⟨mem_span_shrinkIntervals.2 (mem_span_legsIntervals.1 ht), hx⟩
      · rintro ⟨ht, hx⟩
        have hb := mem_span_shrinkIntervals.1 ht
        refine ⟨mem_box_iff.2 hb, (0 : Fin 2), ?_,
          (elbowGraphs.mem_part_member _).2 ⟨mem_span_legsIntervals.2 hb, hx⟩⟩
        rw [Bridge.toCanonGamma_map_segalMorphism]
        rfl
    · obtain ⟨hu, i, hi⟩ := (shrinkGraph.mem_total_member _).1 hp'
      let y := CobordismLow.Opens.basePoint
        (elbowGraphs.member (a := ⦋0⦌) (ContinuousMap.const _ 0)) _ _ _ ⟨p, hp⟩
      refine (elbowGraphs.value_member _ y (i := 0) hi).trans
        (Eq.trans ?_ (shrinkGraph.value_member _ ⟨p, hp'⟩ hi).symm)
      have hu' := mem_span_legsIntervals (s := (0 : I)).2 (mem_span_shrinkIntervals.1 hu)
      have hd := wallCoord_velocity_elbowGraphs 0 hu'
      have hd' := shrinkGraph.wallCoord_velocity (i := i) (q := (p.1.2, (0 : I))) hu
        (((hasDerivAt_circleRoot (shrinkGraph.span_subset _ _ hu)).const_mul (legSide 0)).const_add
          (3 / 5))
      exact congrArg (fun v ↦ ((lineTuple (elbowGraphs.dir 0 (p.1.2 0, ((0 : I) : ℝ)))
          (elbowGraphs.scale 0 (p.1.2 0, ((0 : I) : ℝ))) v, nonzeroTimes
            (elbowGraphs.dir 0 (p.1.2 0, ((0 : I) : ℝ)))) : (slicedType 1).Value))
        ((velocity_eq_planePoint elbowGraphs (q := (p.1.2, (0 : I))) hu' hd).trans
          (velocity_eq_planePoint shrinkGraph hu hd').symm)
  · refine (fieldBord_map_apply (vertexIndex 1 (SimplexCategory.σ (0 : Fin 1)))
      fallingPoint.1).trans ?_
    refine (congrArg (fun ρ ↦ StructuredFamily.reindex ρ _ _ _) (fieldBord_map_apply
      (vertexIndex 1 (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) shrunkLeg.1)).trans
        ((StructuredFamily.reindex_reindex _ _ _ _ _ _ _).trans ?_)
    refine StructuredFamily.eq_of_value_eq
      (BordismFamily.ext ?_ (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ ?_
    · funext r
      obtain rfl : r = 0 := Subsingleton.elim (α := Fin 1) r 0
      refine IntervalFamily.ext (funext fun j ↦ funext fun x ↦ ?_)
        (funext fun j ↦ funext fun x ↦ ?_)
      · change ![(-(1 / 2) : ℝ), 7 / 8 - 11 / 8 * ((1 : I) : ℝ)] (0 : Fin 2) =
          ![(-(1 / 2) : ℝ), 7 / 8 - 11 / 8 * ((1 : I) : ℝ)] j
        fin_cases j <;> norm_num
      · change ![(1 / 2 : ℝ) + 7 / 16 * ((1 : I) : ℝ), 15 / 16] (0 : Fin 2) =
          ![(1 / 2 : ℝ) + 7 / 16 * ((1 : I) : ℝ), 15 / 16] j
        fin_cases j <;> norm_num
    · obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) β 0
      constructor
      · rintro ⟨-, β', -, hp⟩
        obtain rfl : β' = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) β' 0
        simp only [Category.id_comp, Canon.TopologicalSimplex.map_id] at hp
        exact hp
      · intro hp
        have hb := mem_span_shrinkIntervals.1 ((shrinkGraph.mem_part_member _).1 hp).1
        refine ⟨mem_box_iff.2 ?_, (0 : Fin 1), ?_, ?_⟩
        · change p.1.2 0 ∈ Ioo (![(-(1 / 2) : ℝ), 7 / 8 - 11 / 8 * ((1 : I) : ℝ)] 0)
            (![(1 / 2 : ℝ) + 7 / 16 * ((1 : I) : ℝ), 15 / 16] 0)
          norm_num
          exact hb
        · rfl
        · simp only [Category.id_comp, Canon.TopologicalSimplex.map_id]
          exact hp
    · obtain ⟨-, i, hi⟩ := (shrinkGraph.mem_total_member _).1 hp'
      refine Eq.trans ?_ (shrinkGraph.value_member _ ⟨p, hp'⟩ hi).symm
      exact shrinkGraph.value_member (ContinuousMap.const _ 1) (CobordismLow.Opens.basePoint
        (shrinkGraph.member (a := ⦋0⦌) (ContinuousMap.const _ 1)) _ _ _ ⟨p, hp⟩) hi

end Falling

end CobordismProgram.Walls
