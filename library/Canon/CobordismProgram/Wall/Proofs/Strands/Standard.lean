import Canon.CobordismProgram.Wall.Proofs.Strands.Rising

/-!
# Standard strands

A point with a label and a class gives a straight strand over the intervals `[2 y, 2 y + 1]`: the
first coordinate is the time less the middle of the gap of the class, the others are the
coordinates of the point moved up by one.  These are families of strands with the given classes.

## Main definitions

* `CobordismProgram.Strands.stdGrid`, `stdGap`: the intervals and the middles of their gaps.
* `CobordismProgram.Strands.stdStrands x`: the standard strands of labelled points.
* `CobordismProgram.Strands.toStandard d`: the standard strands, at an index.

## Main results

* `CobordismProgram.Strands.isStrandFamily_stdStrands`.
-/

open CategoryTheory Simplicial Opposite Set Filter Topology Canon Canon.Bordism HigherCat
open CobordismLow.Local (Index)
open CobordismGeneral.DimensionZero (sects sects_eq_of_eq pos bordDiagram)

noncomputable section

namespace CobordismProgram.Strands

variable {l m : ℕ} {k : Fin 1 → ℕ} {k₀ : Fin 0 → ℕ} {a b : SimplexCategory}

/-- A new first coordinate. -/
def consCoord (y : ℝ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  Nat.casesOn j y x

@[simp]
theorem consCoord_zero (y : ℝ) (x : ℕ → ℝ) : consCoord y x 0 = y :=
  rfl

@[simp]
theorem consCoord_succ (y : ℝ) (x : ℕ → ℝ) (j : ℕ) : consCoord y x (j + 1) = x j :=
  rfl

/-- The new first coordinate and the old ones are determined. -/
theorem consCoord_inj {y y' : ℝ} {x x' : ℕ → ℝ} :
    consCoord y x = consCoord y' x' ↔ y = y' ∧ x = x' :=
  ⟨fun h ↦ ⟨congrFun h 0, funext fun j ↦ congrFun h (j + 1)⟩, fun h ↦ by rw [h.1, h.2]⟩

/-- The intervals `[2 y, 2 y + 1]`. -/
def stdGrid (k : Fin 1 → ℕ) (l : ℕ) : IntervalGrid k l := fun i ↦
  { lo := fun y _ ↦ 2 * (y : ℕ)
    hi := fun y _ ↦ 2 * (y : ℕ) + 1
    continuous_lo := fun _ ↦ continuous_const
    continuous_hi := fun _ ↦ continuous_const
    lo_lt_hi := fun _ _ ↦ by linarith
    monotone_lo := fun _ y y' h ↦ by
      have : ((y : ℕ) : ℝ) ≤ (y' : ℕ) := Nat.cast_le.2 (Fin.val_fin_le.2 h)
      change (2 : ℝ) * (y : ℕ) ≤ 2 * (y' : ℕ)
      linarith
    monotone_hi := fun _ y y' h ↦ by
      have : ((y : ℕ) : ℝ) ≤ (y' : ℕ) := Nat.cast_le.2 (Fin.val_fin_le.2 h)
      change (2 : ℝ) * (y : ℕ) + 1 ≤ 2 * (y' : ℕ) + 1
      linarith }

/-- The middle of the gap before the interval of a number. -/
def stdGap (c : ℕ) : ℝ :=
  2 * c - 1 / 2

/-- A gap is above the intervals before it and below the others. -/
theorem stdGap_spec (c : ℕ) (y : Fin (k 0 + 1)) (s : TopologicalSimplex l) :
    (y.val < c → (stdGrid k l 0).hi y s < stdGap c) ∧
      (c ≤ y.val → stdGap c < (stdGrid k l 0).lo y s) := by
  constructor <;> intro h <;> simp only [stdGrid, stdGap]
  · have : ((y : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast h
    linarith
  · have : (c : ℝ) ≤ (y : ℕ) := by exact_mod_cast h
    linarith

section Strands

variable (k) (x : StructuredFamily (framingStructure 0) (m * (k 0 + 2)) k₀ a)

/-- The class of a labelled point. -/
def pointClass (s : sects x) : Fin (k 0 + 2) :=
  (finProdFinEquiv.symm (pointLabel x s)).2

/-- **The standard strands of labelled points.** -/
def stdStrands : Curves m k a.len where
  Idx := sects x
  finite := inferInstance
  grid := stdGrid k a.len
  map s q := consCoord (q.1 - stdGap (pointClass k x s).val) (s.1.toFun q.2)
  scale _ _ := 1
  label s := (finProdFinEquiv.symm (pointLabel x s)).1
  isGraphData :=
    { exists_bound := by
        obtain ⟨N, hz, -⟩ := (constCurves k x).isGraphData.exists_bound
        have hz' : ∀ (s : sects x) (t : TopologicalSimplex a.len) j, N ≤ j → s.1.toFun t j = 0 :=
          fun s t j hj ↦ hz s (1 / 2, t) (mem_span_unitGrid.2 (by norm_num)) j hj
        refine ⟨N + 1, fun s q _ j hj ↦ ?_, fun s ↦ ?_⟩
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.lt_of_lt_of_le (Nat.succ_pos N) hj)
          exact hz' s q.2 j (Nat.le_of_succ_le_succ hj)
        · refine (IsSmoothAlongFibres.of_contDiff_param
            (g := fun z : ℝ × (ℝ × (Fin N → ℝ)) ↦
              (Fin.cons (z.1 - z.2.1) z.2.2 : Fin (N + 1) → ℝ))
            ?_ (φ := fun t ↦ (stdGap (pointClass k x s).val, fun j : Fin N ↦ s.1.toFun t j))
            (continuous_const.prodMk (continuous_pi fun j ↦
              (continuous_apply _).comp s.1.toFun.continuous)) _).congr (isOpen_span _)
                fun q _ ↦ funext fun j ↦ ?_
          · refine contDiff_pi.2 fun j ↦ ?_
            refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp only [Fin.cons_zero, Fin.cons_succ] <;>
              fun_prop
          · refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp
      bounded := fun s j ↦ by
        cases j with
        | zero =>
          refine (Metric.isBounded_Icc (0 - stdGap (pointClass k x s).val)
            (2 * (k 0 : ℕ) + 1 - stdGap (pointClass k x s).val)).subset ?_
          rintro _ ⟨q, ⟨h₁, h₂⟩, rfl⟩
          simp only [stdGrid, Fin.val_zero, Nat.cast_zero, mul_zero, Fin.val_last] at h₁ h₂
          simp only [consCoord_zero, mem_Icc]
          constructor <;> linarith
        | succ j =>
          have : CompactSpace (TopologicalSimplex a.len) :=
            isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
          refine (isCompact_range
            ((continuous_apply j).comp s.1.toFun.continuous)).isBounded.subset ?_
          rintro _ ⟨q, -, rfl⟩
          exact ⟨q.2, rfl⟩
      injective := fun q _ s s' e ↦
        Subtype.ext (sects_eq_of_eq s.2 s'.2 (consCoord_inj.1 e).2) }
  scale_pos _ _ _ := one_pos
  continuousOn_scale _ := continuousOn_const

/-- The parts of the standard strands. -/
theorem mem_part_stdStrands_iff {β : Fin m} {p : Point 1 a.len} :
    p ∈ (stdStrands k x).bordism.part β ↔ (p.1.2 0, p.2) ∈ span (stdGrid k a.len) ∧
      ∃ (c : Fin (k 0 + 2)) (e : ℕ → ℝ), pos e p.2 ∈ x.family.part (finProdFinEquiv (β, c)) ∧
        consCoord (p.1.2 0 - stdGap c.val) e = p.1.1 := by
  constructor
  · intro hp
    obtain ⟨hq, s, hs, e⟩ := (stdStrands k x).mem_part_iff.1 hp
    refine ⟨hq, pointClass k x s, s.1.toFun p.2, ?_, e⟩
    rw [← show (finProdFinEquiv.symm (pointLabel x s)).1 = β from hs,
      show finProdFinEquiv ((finProdFinEquiv.symm (pointLabel x s)).1, pointClass k x s) =
        pointLabel x s from Equiv.apply_symm_apply _ _]
    exact (CobordismGeneral.DimensionZero.exists_part_of_mem_sects s.2).choose_spec.1 p.2
  · rintro ⟨hq, c, e, hp, he⟩
    obtain ⟨s, hs, hsβ, hse⟩ := CobordismGeneral.DimensionZero.exists_sect_of_mem_part hp
    have hlab : pointLabel x ⟨s, hs⟩ = finProdFinEquiv (β, c) :=
      ((CobordismGeneral.DimensionZero.exists_part_of_mem_sects hs).choose_spec.2 _ hsβ).symm
    have hval : s.toFun p.2 = e := CobordismGeneral.DimensionZero.Sect.mem_graph.1 hse
    refine (stdStrands k x).mem_part_iff.2 ⟨hq, ⟨s, hs⟩, ?_, ?_⟩
    · change (finProdFinEquiv.symm (pointLabel x ⟨s, hs⟩)).1 = β
      rw [hlab, Equiv.symm_apply_apply]
    · change consCoord (p.1.2 0 - stdGap (pointClass k x ⟨s, hs⟩).val) (s.toFun p.2) = p.1.1
      rw [pointClass, hlab, Equiv.symm_apply_apply, hval]
      exact he

/-- The frame of the standard strands. -/
theorem frame_stdStrands (p : (stdStrands k x).bordism.total) :
    (stdStrands k x).frame p = (consCoord 1 0, fun _ ↦ 1) := by
  refine ((stdStrands k x).frame_eq ((stdStrands k x).map_index p)).trans ?_
  change (1 : ℝ) • liftVelocity _ _ = _
  rw [one_smul]
  refine Prod.ext (funext fun j ↦ ?_) rfl
  cases j <;> simp [liftVelocity, velocity, stdStrands]

/-- **The standard strands are strands.** -/
theorem isStrandFamily_stdStrands : IsStrandFamily (stdStrands k x).family where
  increasing := Curves.isIncreasing_family _
  inward p _ := by
    exact (one_pos (α := ℝ)).trans_eq (congrFun (congrArg Prod.fst (frame_stdStrands k x p)) 0).symm
  offCuts y p hy := by
    obtain ⟨hq, s, -, e⟩ := (stdStrands k x).total_bordism.le p.2
    rw [← show (stdStrands k x).map s (p.1.1.2 0, p.1.2) = p.1.1.1 from e]
    change p.1.1.2 0 - stdGap (pointClass k x s).val ≠ 0
    obtain ⟨h₁, h₂⟩ := stdGap_spec (k := k) (pointClass k x s).val y p.1.2
    rcases lt_or_ge y.val (pointClass k x s).val with h | h
    · exact sub_ne_zero.2 (hy.2.trans_lt (h₁ h)).ne
    · exact sub_ne_zero.2 ((h₂ h).trans_le hy.1).ne'

/-- The standard strands commute with changes of parameters. -/
theorem stdStrands_reindex (x : StructuredFamily (framingStructure 0) (m * (k 0 + 2)) k₀ b)
    (f : a ⟶ b) : (stdStrands k x).family.reindex some (fun _ ↦ OrderHom.id) f =
      (stdStrands k (x.reindex some (fun _ ↦ OrderHom.id) f)).family := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl
    (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ funext fun _ ↦ ?_
  · refine Iff.trans ?_ (mem_part_stdStrands_iff k (x.reindex some (fun _ ↦ OrderHom.id) f)).symm
    constructor
    · rintro ⟨hb, γ, hγ, hp⟩
      obtain rfl : γ = β := Option.some_injective _ hγ
      obtain ⟨-, c, e, hp, he⟩ := (mem_part_stdStrands_iff k x).1 hp
      exact ⟨(timeParam_mem_box_iff _ p).1 hb, c, e, ⟨fun i ↦ i.elim0, _, rfl, hp⟩, he⟩
    · rintro ⟨hq, c, e, ⟨-, γ, hγ, hp⟩, he⟩
      obtain rfl : γ = finProdFinEquiv (β, c) := Option.some_injective _ hγ
      exact ⟨(timeParam_mem_box_iff _ p).2 hq, β, rfl,
        (mem_part_stdStrands_iff k x).2 ⟨hq, c, e, hp, he⟩⟩
  · exact (frame_stdStrands k x
      (CobordismLow.Opens.basePoint (stdStrands k x).family some (fun _ ↦ OrderHom.id) f
        ⟨p, hp⟩)).trans (frame_stdStrands k _ ⟨p, hp'⟩).symm

end Strands

/-- The standard strands, at an index. -/
def toStandard (d : Index 1) : (classIndex ⋙ bordDiagram).obj d ⟶ strandSub.toDiagram.obj d where
  app L := ↾fun x ↦ ⟨(stdStrands (fun i ↦ (d.2.unop i).len) (a := L.unop) x).family,
    mem_strandSub_iff.2 (isStrandFamily_stdStrands _ _)⟩
  naturality L _ v := ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
    (stdStrands_reindex (fun i ↦ (d.2.unop i).len) (b := L.unop) x v.unop).symm

end CobordismProgram.Strands
