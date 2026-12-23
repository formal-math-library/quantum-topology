import Canon.CobordismGeneral.DimensionZero.Proofs.Stages
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Suspension
import Canon.CobordismProgram.Wall.Proofs.Strands.Relabel

/-!
# Points as curves constant in time, and slices at the middle of the box

Labelled points in `ℝ^∞` give curves constant in time over unit intervals, with the frame of unit
time.  In the other direction a family increasing in time is sliced at the middle of its box, and
slicing the constant curves gives the points back.

## Main definitions

* `CobordismProgram.Strands.constCurves`: the constant curves of points.
* `CobordismProgram.Strands.middleSlice`: the slice at the middle of the box.

## Main results

* `CobordismProgram.Strands.mem_part_middleSlice_iff`, `middleSlice_constCurves`.
-/

open CategoryTheory Simplicial Opposite Set Filter Topology Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.fieldBord_map_apply)
open CobordismLow.Local (Index)
open CobordismGeneral.DimensionZero (Sect ofSects sects mem_sects exists_part_of_mem_sects pos
  exists_sect_of_mem_part sects_eq_of_eq simplex_ext bordDiagram)

noncomputable section

namespace CobordismProgram.Strands

variable {m m' : ℕ} {k k' : Fin 1 → ℕ} {k₀ k₀' : Fin 0 → ℕ} {a b : SimplexCategory}

/-- Unit intervals. -/
def unitGrid (k : Fin 1 → ℕ) (l : ℕ) : IntervalGrid k l :=
  fun i ↦ CobordismLow.Slices.unitIntervals (k i) l

/-- The span of unit intervals. -/
theorem mem_span_unitGrid {l : ℕ} {q : ℝ × TopologicalSimplex l} :
    q ∈ span (unitGrid k l) ↔ q.1 ∈ Ioo (0 : ℝ) 1 :=
  Iff.rfl

/-- The middle of unit intervals. -/
theorem centre_unitGrid {l : ℕ} (s : TopologicalSimplex l) : centre (unitGrid k l) s = 1 / 2 := by
  change ((0 : ℝ) + 1) / 2 = _
  norm_num

/-! ### Constant curves -/

section Const

variable (k) (x : StructuredFamily (framingStructure 0) m k₀ a)

/-- The graph of a point with its label. -/
def pointLabel (s : sects x) : Fin m :=
  (exists_part_of_mem_sects s.2).choose

/-- **The constant curves of labelled points.** -/
def constCurves : Curves m k a.len where
  Idx := sects x
  finite := inferInstance
  grid := unitGrid k a.len
  map s q := s.1.toFun q.2
  scale _ _ := 1
  label := pointLabel x
  isGraphData :=
    { exists_bound := by
        choose N hN using fun s : sects x ↦ s.1.exists_bound
        refine ⟨Finset.univ.sup N, fun s q _ j hj ↦
          hN s q.2 j ((Finset.le_sup (Finset.mem_univ s)).trans hj), fun s ↦ ?_⟩
        exact IsSmoothAlongFibres.of_contDiff_param
          (g := fun z : ℝ × (Fin (Finset.univ.sup N) → ℝ) ↦ z.2) contDiff_snd
          (φ := fun t j ↦ s.1.toFun t j)
          (continuous_pi fun j ↦ (continuous_apply _).comp s.1.toFun.continuous) _
      bounded := fun s j ↦ by
        have : CompactSpace (TopologicalSimplex a.len) :=
          isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
        refine (isCompact_range
          ((continuous_apply j).comp s.1.toFun.continuous)).isBounded.subset ?_
        rintro _ ⟨q, -, rfl⟩
        exact ⟨q.2, rfl⟩
      injective := fun q _ s s' e ↦ Subtype.ext (sects_eq_of_eq s.2 s'.2 e) }
  scale_pos _ _ _ := one_pos
  continuousOn_scale _ := continuousOn_const

/-- The parts of the constant curves. -/
theorem mem_part_constCurves_iff {β : Fin m} {p : Point 1 a.len} :
    p ∈ (constCurves k x).bordism.part β ↔
      p.1.2 0 ∈ Ioo (0 : ℝ) 1 ∧ pos p.1.1 p.2 ∈ x.family.part β := by
  constructor
  · intro hp
    obtain ⟨hq, s, hs, e⟩ := (constCurves k x).mem_part_iff.1 hp
    refine ⟨mem_span_unitGrid.1 hq, ?_⟩
    rw [← show s.1.toFun p.2 = p.1.1 from e, ← show pointLabel x s = β from hs]
    exact (exists_part_of_mem_sects s.2).choose_spec.1 p.2
  · rintro ⟨ht, hp⟩
    obtain ⟨s, hs, hsβ, e⟩ := exists_sect_of_mem_part hp
    exact (constCurves k x).mem_part_iff.2 ⟨mem_span_unitGrid.2 ht, ⟨s, hs⟩,
      ((exists_part_of_mem_sects hs).choose_spec.2 β hsβ).symm,
      CobordismGeneral.DimensionZero.Sect.mem_graph.1 e⟩

/-- The frame along constant curves is the unit time. -/
theorem frame_constCurves (p : (constCurves k x).bordism.total) :
    (constCurves k x).frame p = (0, fun _ ↦ 1) := by
  refine ((constCurves k x).frame_eq ((constCurves k x).map_index p)).trans ?_
  change (1 : ℝ) • liftVelocity _ _ = _
  rw [one_smul]
  exact Prod.ext (funext fun j ↦ by simp [liftVelocity, velocity, constCurves]) rfl

/-- The constant curves commute with reindexing. -/
theorem constCurves_reindex (x : StructuredFamily (framingStructure 0) m k₀ b)
    (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (g₀ : ∀ i, Fin (k₀' i + 1) →o Fin (k₀ i + 1)) (f : a ⟶ b) :
    (constCurves k x).family.reindex φ g f = (constCurves k' (x.reindex φ g₀ f)).family := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl
    (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ funext fun _ ↦ ?_
  · refine Iff.trans ?_ (mem_part_constCurves_iff k' (x.reindex φ g₀ f)).symm
    constructor
    · rintro ⟨hb, γ, hγ, hp⟩
      obtain ⟨ht, hp⟩ := (mem_part_constCurves_iff k x).1 hp
      exact ⟨ht, fun i ↦ i.elim0, γ, hγ, hp⟩
    · rintro ⟨ht, -, γ, hγ, hp⟩
      exact ⟨(timeParam_mem_box_iff _ p).2 (mem_span_unitGrid.2 ht), γ, hγ,
        (mem_part_constCurves_iff k x).2 ⟨ht, hp⟩⟩
  · exact (frame_constCurves k x
      (CobordismLow.Opens.basePoint (constCurves k x).family φ g f ⟨p, hp⟩)).trans
        (frame_constCurves k' (x.reindex φ g₀ f) ⟨p, hp'⟩).symm

end Const

/-! ### The slice at the middle of the box -/

section Middle

variable {σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a} (h : IsIncreasing σ)

/-- A sheet at the middle of the box. -/
def middleSect (f : Sheet σ) : Sect a.len where
  toFun := ⟨fun t ↦ onPlane f.1 (centre σ.family.intervals t, t),
    (continuousOn_onPlane f.1).comp_continuous ((continuous_centre _).prodMk continuous_id)
      fun t ↦ centre_mem_span _ t⟩
  exists_bound := by
    obtain ⟨N, hN, -⟩ := σ.family.isBordismFamily_total.exists_chart
    exact ⟨N, fun t j hj ↦ hN _ (f.2.sheetPoint_mem (centre_mem_span _ t)) j hj⟩

/-- An enumeration of the sheets. -/
def sheetEnum : Sheet σ ≃ Fin (Nat.card (Sheet σ)) :=
  haveI : Finite (Sheet σ) := (sheetCurves h).finite
  Finite.equivFin _

/-- **The slice at the middle of the box.** -/
def middleSlice (k₀ : Fin 0 → ℕ) : StructuredFamily (framingStructure 0) m k₀ a :=
  (ofSects k₀ (fun i ↦ middleSect ((sheetEnum h).symm i)) fun _ _ t e ↦
    (sheetEnum h).symm.injective (Sheet.eq_of_apply_eq h (centre_mem_span _ t) e)).reindex
      (fun i ↦ some (sheetLabel ((sheetEnum h).symm i))) (fun _ ↦ OrderHom.id) (𝟙 a)

/-- **The parts of the slice.** -/
theorem mem_part_middleSlice_iff {β : Fin m} {p : Point 0 a.len} :
    p ∈ (middleSlice h k₀).family.part β ↔
      sheetPoint (fun _ ↦ p.1.1) (centre σ.family.intervals p.2, p.2) ∈ σ.family.part β := by
  constructor
  · rintro ⟨-, i, hi, hp⟩
    simp only [TopologicalSimplex.map_id] at hp
    have hmem := sheetPoint_mem_part ((sheetEnum h).symm i)
      (centre_mem_span σ.family.intervals p.2)
    rw [Option.some_injective _ hi] at hmem
    have e := CobordismGeneral.DimensionZero.Sect.mem_graph.1 hp
    simp only [sheetPoint] at hmem ⊢
    exact e ▸ hmem
  · intro hp
    obtain ⟨f, e⟩ := exists_sheet h (σ.family.mem_total_of_mem_part hp)
    refine ⟨fun i ↦ i.elim0, sheetEnum h f, ?_, ?_⟩
    · refine congrArg some ?_
      rw [Equiv.symm_apply_apply]
      exact sheetLabel_eq f (q := (centre σ.family.intervals p.2, p.2)) (centre_mem_span _ _)
        (Set.mem_of_eq_of_mem (eq_sheetPoint (G := onPlane f.1) e).symm hp)
    · refine CobordismGeneral.DimensionZero.Sect.mem_graph.2 ?_
      simp only [Equiv.symm_apply_apply, TopologicalSimplex.map_id]
      exact e

/-- The slice commutes with changes of parameters. -/
theorem middleSlice_reindex {σ : StructuredFamily (fieldStructure (frameType 1 1)) m k b}
    (h : IsIncreasing σ) (f : a ⟶ b) (h' : IsIncreasing (σ.reindex some (fun _ ↦ OrderHom.id) f)) :
    (middleSlice h k₀).reindex some (fun _ ↦ OrderHom.id) f = middleSlice h' k₀ := by
  refine simplex_ext (funext fun β ↦ Set.ext fun p ↦ ?_)
  refine Iff.trans ?_ (mem_part_middleSlice_iff h').symm
  constructor
  · rintro ⟨-, γ, hγ, hp⟩
    refine ⟨(timeParam_mem_box_iff _ _).2 (centre_mem_span _ p.2), γ, hγ, ?_⟩
    exact (mem_part_middleSlice_iff h).1 hp
  · rintro ⟨-, γ, hγ, hp⟩
    exact ⟨fun i ↦ i.elim0, γ, hγ, (mem_part_middleSlice_iff h).2 hp⟩

/-- **Slicing constant curves gives the points back.** -/
theorem middleSlice_constCurves (x : StructuredFamily (framingStructure 0) m k₀ a) :
    middleSlice (Curves.isIncreasing_family (constCurves k x)) k₀ = x := by
  refine simplex_ext (funext fun β ↦ Set.ext fun p ↦ ?_)
  rw [mem_part_middleSlice_iff]
  refine (mem_part_constCurves_iff k x).trans ?_
  rw [show sheetPoint (fun _ ↦ p.1.1) (centre (constCurves k x).family.family.intervals p.2, p.2) =
    ((p.1.1, fun _ ↦ centre (unitGrid k a.len) p.2), p.2) from rfl]
  simp only [centre_unitGrid, CobordismGeneral.DimensionZero.pos_fst]
  exact and_iff_right (by norm_num)

end Middle

end CobordismProgram.Strands
