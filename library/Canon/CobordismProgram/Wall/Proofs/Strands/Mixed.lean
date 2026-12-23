import Canon.CobordismProgram.Wall.Proofs.Strands.CurveSheets
import Canon.CobordismProgram.Wall.Proofs.Strands.Standard

/-!
# Standard strands labelled by classes deform into constant curves

The standard strand of a point and the constant curve of the point are joined by the segments
between them, while the intervals go linearly to unit intervals.  So labelling standard strands by
their classes is homotopic to taking constant curves.

## Main definitions

* `CobordismProgram.Strands.mixedCurves x u`: the curves at a stage.

## Main results

* `CobordismProgram.Strands.toStandard_comp_toClasses_app`: the homotopy.
-/

open CategoryTheory Simplicial Opposite Set Filter Topology Canon Canon.Bordism HigherCat
open MonoidalCategory
open CobordismLow.Local (Index)
open CobordismGeneral.DimensionZero (sects sects_eq_of_eq pos bordDiagram)

noncomputable section

namespace CobordismProgram.Strands

variable {m : ℕ} {k : Fin 1 → ℕ} {k₀ : Fin 0 → ℕ} {a b : SimplexCategory}

/-- The interpolation between a point moved up by one and the point is injective. -/
theorem eq_of_mix {w y y' : ℝ} {x x' : ℕ → ℝ} {N : ℕ} (hx : ∀ j, N ≤ j → x j = 0)
    (hx' : ∀ j, N ≤ j → x' j = 0)
    (h : (1 - w) • consCoord y x + w • x = (1 - w) • consCoord y' x' + w • x') : x = x' := by
  have hs : ∀ j, (1 - w) * x j + w * x (j + 1) = (1 - w) * x' j + w * x' (j + 1) := fun j ↦ by
    simpa using congrFun h (j + 1)
  rcases eq_or_ne w 1 with hw | hw
  · subst hw
    funext j
    cases j with
    | zero => simpa using congrFun h 0
    | succ j => simpa using hs j
  · have key : ∀ d j, N ≤ j + d → x j = x' j := fun d ↦ by
      induction d with
      | zero => exact fun j hj ↦ (hx j hj).trans (hx' j hj).symm
      | succ d ih =>
        intro j hj
        have := hs j
        rw [ih (j + 1) (by omega)] at this
        exact mul_left_cancel₀ (sub_ne_zero.2 hw.symm) (by linarith)
    exact funext fun j ↦ key N j (Nat.le_add_left N j)

variable (k) (x : StructuredFamily (framingStructure 0) (m * (k 0 + 2)) k₀ a)
  (u : C(TopologicalSimplex a.len, unitInterval))

/-- The class of a point is that of its label. -/
theorem pointClass_eq {s : sects x} {γ : Fin (m * (k 0 + 2))} (h : pointLabel x s = γ) :
    pointClass k x s = (finProdFinEquiv.symm γ).2 := by
  subst h
  rfl

/-- **The curves between standard strands and constant curves.** -/
def mixedCurves : Curves (m * (k 0 + 2)) k a.len where
  Idx := sects x
  finite := inferInstance
  grid := mixGrid (stdGrid k a.len) (unitGrid k a.len) u
  map s q := (1 - (u q.2 : ℝ)) • consCoord (q.1 - stdGap (pointClass k x s).val) (s.1.toFun q.2) +
    (u q.2 : ℝ) • s.1.toFun q.2
  scale _ _ := 1
  label := pointLabel x
  isGraphData :=
    { exists_bound := by
        obtain ⟨N, hz, -⟩ := (constCurves k x).isGraphData.exists_bound
        have hz' : ∀ (s : sects x) (t : TopologicalSimplex a.len) j, N ≤ j → s.1.toFun t j = 0 :=
          fun s t j hj ↦ hz s (1 / 2, t) (mem_span_unitGrid.2 (by norm_num)) j hj
        refine ⟨N + 1, fun s q _ j hj ↦ ?_, fun s ↦ ?_⟩
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.lt_of_lt_of_le (Nat.succ_pos N) hj)
          simp [hz' s q.2 j (by omega), hz' s q.2 (j + 1) (by omega)]
        · refine (IsSmoothAlongFibres.of_contDiff_param
            (g := fun z : ℝ × (ℝ × ℝ × (Fin (N + 1) → ℝ)) ↦
              ((1 - z.2.1) • (Fin.cons (z.1 - z.2.2.1) fun j : Fin N ↦ z.2.2.2 j.castSucc) +
                z.2.1 • z.2.2.2 : Fin (N + 1) → ℝ))
            ?_ (φ := fun t ↦ ((u t : ℝ), stdGap (pointClass k x s).val,
              fun j : Fin (N + 1) ↦ s.1.toFun t j))
            ((continuous_subtype_val.comp u.continuous).prodMk (continuous_const.prodMk
              (continuous_pi fun j ↦ (continuous_apply _).comp s.1.toFun.continuous))) _).congr
                (isOpen_span _) fun q _ ↦ funext fun j ↦ ?_
          · refine contDiff_pi.2 fun j ↦ ?_
            refine Fin.cases ?_ (fun j ↦ ?_) j <;>
              simp only [Pi.add_apply, Pi.smul_apply, Fin.cons_zero, Fin.cons_succ] <;> fun_prop
          · refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp
      bounded := fun s j ↦ by
        have : CompactSpace (TopologicalSimplex a.len) :=
          isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
        have hc : Continuous fun q : ℝ × TopologicalSimplex a.len ↦
            ((1 - (u q.2 : ℝ)) • consCoord (q.1 - stdGap (pointClass k x s).val) (s.1.toFun q.2) +
              (u q.2 : ℝ) • s.1.toFun q.2) j := by
          cases j <;> simp only [Pi.add_apply, Pi.smul_apply, consCoord_zero, consCoord_succ,
            smul_eq_mul] <;> fun_prop
        refine (((isCompact_Icc (a := (0 : ℝ)) (b := 2 * (k 0 : ℕ) + 1)).prod
          isCompact_univ).image hc).isBounded.subset (Set.image_mono fun q hq ↦ ⟨?_, trivial⟩)
        obtain ⟨h₁, h₂⟩ := hq
        simp only [mixGrid, IntervalFamily.combine, stdGrid, unitGrid,
          CobordismLow.Slices.unitIntervals, Fin.val_zero, Nat.cast_zero, mul_zero, add_zero,
          Fin.val_last, mul_one] at h₁ h₂
        obtain ⟨hu₀, hu₁⟩ := (u q.2).2
        refine ⟨h₁.le, h₂.le.trans ?_⟩
        nlinarith [Nat.cast_nonneg (α := ℝ) (k 0), mul_nonneg hu₀ (Nat.cast_nonneg (α := ℝ) (k 0))]
      injective := fun q _ s s' e ↦ by
        obtain ⟨N, hz, -⟩ := (constCurves k x).isGraphData.exists_bound
        have hz' : ∀ (t : sects x) j, N ≤ j → t.1.toFun q.2 j = 0 := fun t j hj ↦
          hz t (1 / 2, q.2) (mem_span_unitGrid.2 (by norm_num)) j hj
        exact Subtype.ext (sects_eq_of_eq s.2 s'.2 (eq_of_mix (hz' s) (hz' s') e)) }
  scale_pos _ _ _ := one_pos
  continuousOn_scale _ := continuousOn_const

/-- The parts of the curves at a stage. -/
theorem mem_part_mixedCurves_iff {γ : Fin (m * (k 0 + 2))} {p : Point 1 a.len} :
    p ∈ (mixedCurves k x u).bordism.part γ ↔
      (p.1.2 0, p.2) ∈ span (mixGrid (stdGrid k a.len) (unitGrid k a.len) u) ∧
        ∃ e : ℕ → ℝ, pos e p.2 ∈ x.family.part γ ∧
          (1 - (u p.2 : ℝ)) • consCoord (p.1.2 0 - stdGap (finProdFinEquiv.symm γ).2.val) e +
            (u p.2 : ℝ) • e = p.1.1 := by
  constructor
  · intro hp
    obtain ⟨hq, s, hs, e⟩ := (mixedCurves k x u).mem_part_iff.1 hp
    refine ⟨hq, s.1.toFun p.2, ?_, ?_⟩
    · rw [← show pointLabel x s = γ from hs]
      exact (CobordismGeneral.DimensionZero.exists_part_of_mem_sects s.2).choose_spec.1 p.2
    · rw [← show pointLabel x s = γ from hs]
      exact e
  · rintro ⟨hq, e, hp, he⟩
    obtain ⟨s, hs, hsγ, hse⟩ := CobordismGeneral.DimensionZero.exists_sect_of_mem_part hp
    have hlab : pointLabel x ⟨s, hs⟩ = γ :=
      ((CobordismGeneral.DimensionZero.exists_part_of_mem_sects hs).choose_spec.2 _ hsγ).symm
    have hval : s.toFun p.2 = e := CobordismGeneral.DimensionZero.Sect.mem_graph.1 hse
    refine (mixedCurves k x u).mem_part_iff.2 ⟨hq, ⟨s, hs⟩, hlab, ?_⟩
    change (1 - (u p.2 : ℝ)) • consCoord (p.1.2 0 - stdGap (pointClass k x ⟨s, hs⟩).val)
        (s.toFun p.2) + (u p.2 : ℝ) • s.toFun p.2 = p.1.1
    rw [pointClass_eq k x hlab, hval]
    exact he

/-- The frame of the curves at a stage. -/
theorem frame_mixedCurves (p : (mixedCurves k x u).bordism.total) :
    (mixedCurves k x u).frame p = ((1 - (u p.1.2 : ℝ)) • consCoord 1 0, fun _ ↦ 1) := by
  refine ((mixedCurves k x u).frame_eq ((mixedCurves k x u).map_index p)).trans ?_
  change (1 : ℝ) • liftVelocity _ _ = _
  rw [one_smul]
  refine Prod.ext (funext fun j ↦ ?_) rfl
  cases j <;> simp [liftVelocity, velocity, mixedCurves]

/-- The stages commute with changes of parameters. -/
theorem mixedCurves_reindex (x : StructuredFamily (framingStructure 0) (m * (k 0 + 2)) k₀ b)
    (u : C(TopologicalSimplex b.len, unitInterval)) (f : a ⟶ b) :
    (mixedCurves k x u).family.reindex some (fun _ ↦ OrderHom.id) f =
      (mixedCurves k (x.reindex some (fun _ ↦ OrderHom.id) f)
        (u.comp (TopologicalSimplex.map f))).family := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl
    (funext fun γ ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ funext fun _ ↦ ?_
  · refine Iff.trans ?_ (mem_part_mixedCurves_iff k (x.reindex some (fun _ ↦ OrderHom.id) f)
      (u.comp (TopologicalSimplex.map f))).symm
    constructor
    · rintro ⟨hb, γ', hγ, hp⟩
      obtain rfl : γ' = γ := Option.some_injective _ hγ
      obtain ⟨-, e, hp, he⟩ := (mem_part_mixedCurves_iff k x u).1 hp
      exact ⟨(timeParam_mem_box_iff _ p).1 hb, e, ⟨fun i ↦ i.elim0, γ', rfl, hp⟩, he⟩
    · rintro ⟨hq, e, ⟨-, γ', hγ, hp⟩, he⟩
      obtain rfl : γ' = γ := Option.some_injective _ hγ
      have hq₁ : (p.1.2 0, p.2) ∈ span ((mixGrid (stdGrid k b.len) (unitGrid k b.len) u).reindex
        (fun _ ↦ OrderHom.id) f) := hq
      have h2 := @Curves.mapsTo_span_reindex _ _ _ _ (fun _ ↦ OrderHom.id) f
        (mixGrid (stdGrid k b.len) (unitGrid k b.len) u) (p.1.2 0, p.2) hq₁
      have hpart : (p.1, TopologicalSimplex.map f p.2) ∈ (mixedCurves k x u).bordism.part γ' :=
        (mem_part_mixedCurves_iff k x u).2 ⟨h2, e, hp, he⟩
      exact ⟨(timeParam_mem_box_iff _ p).2 hq₁, γ', rfl, hpart⟩
  · exact (frame_mixedCurves k x u
      (CobordismLow.Opens.basePoint (mixedCurves k x u).family some (fun _ ↦ OrderHom.id) f
        ⟨p, hp⟩)).trans (frame_mixedCurves k _ (u.comp (TopologicalSimplex.map f)) ⟨p, hp'⟩).symm

/-- The classes of standard strands. -/
theorem sheetClass_stdStrands (s : sects x) :
    sheetClass (stdStrands k x).family ((stdStrands k x).sheetOf s).1 = pointClass k x s := by
  refine (isStrandFamily_stdStrands k x).sheetClass_eq ((stdStrands k x).sheetOf s).2 fun j ↦ ?_
  set v : TopologicalSimplex a.len := stdSimplex.vertex 0
  have hq : ((stdGrid k a.len 0).mid j v, v) ∈ span (stdGrid k a.len) := mid_mem_span _ j v
  have hh : height (stdStrands k x).family ((stdStrands k x).sheetOf s).1
      ((stdGrid k a.len 0).mid j v) v =
        (stdGrid k a.len 0).mid j v - stdGap (pointClass k x s).val :=
    congrFun ((stdStrands k x).onPlane_sheetOf s hq) 0
  change height _ _ ((stdGrid k a.len 0).mid j v) v < 0 ↔ _
  rw [hh, sub_neg]
  obtain ⟨h₁, h₂⟩ := stdGap_spec (k := k) (pointClass k x s).val j v
  obtain ⟨hm₁, hm₂⟩ := (stdGrid k a.len 0).mid_mem_Ioo j v
  refine ⟨fun h ↦ not_le.1 fun hc ↦ ?_, fun h ↦ hm₂.trans (h₁ h)⟩
  exact lt_asymm h ((h₂ hc).trans hm₁)

/-- At the first stage: standard strands labelled by classes. -/
theorem family_mixedCurves_zero (hu : ∀ s, (u s : ℝ) = 0) :
    (mixedCurves k x u).family = (classCurves (isStrandFamily_stdStrands k x)).family := by
  refine Eq.trans ?_ (family_classCurves (isStrandFamily_stdStrands k x)
    (sheetClass_stdStrands k x)).symm
  refine Curves.family_congr ?_ id Function.surjective_id (fun s ↦ ?_) (fun s q _ ↦ ?_)
    fun _ _ _ ↦ rfl
  · funext i
    ext t s <;> simp [mixedCurves, Curves.relabel, stdStrands, mixGrid, IntervalFamily.combine, hu]
  · exact Equiv.apply_symm_apply finProdFinEquiv (pointLabel x s)
  · simp [mixedCurves, Curves.relabel, stdStrands, hu]; rfl

/-- At the last stage: constant curves. -/
theorem family_mixedCurves_one (hu : ∀ s, (u s : ℝ) = 1) :
    (mixedCurves k x u).family = (constCurves k x).family := by
  refine Curves.family_congr ?_ id Function.surjective_id (fun _ ↦ rfl) (fun s q _ ↦ ?_)
    fun _ _ _ ↦ rfl
  · funext i
    ext t s <;> simp [mixedCurves, constCurves, mixGrid, IntervalFamily.combine, hu]
  · simp [mixedCurves, constCurves, hu]; rfl

/-- The homotopy from standard strands labelled by classes to constant curves. -/
def mixHomotopy (d : Index 1) :
    (classIndex ⋙ bordDiagram).obj d ⊗ Δ[1] ⟶ (classLevels ⋙ risingSub.toDiagram).obj d where
  app L := ↾fun x ↦ ⟨(mixedCurves (fun i ↦ (d.2.unop i).len) (a := L.unop) x.1
    (edgeParam x.2)).family, Curves.isIncreasing_family _⟩
  naturality L L' v := ConcreteCategory.hom_ext _ _ fun x ↦ by
    refine Subtype.ext (Eq.trans ?_ (mixedCurves_reindex (fun i ↦ (d.2.unop i).len) (b := L.unop)
      x.1 (edgeParam x.2) v.unop).symm)
    change (mixedCurves (fun i ↦ (d.2.unop i).len) (a := L'.unop)
      (((classIndex ⋙ bordDiagram).obj d).map v x.1)
        (edgeParam ((Δ[1] : SSet.{0}).map v x.2))).family = _
    rw [edgeParam_map]
    rfl

/-- **Standard strands labelled by classes are homotopic to constant curves.** -/
theorem toStandard_comp_toClasses_app (d : Index 1) :
    HomotopyClass.mk (toStandard d ≫ toClasses.app d) = HomotopyClass.mk (toRising.app d) := by
  refine HomotopyClass.mk_eq_of_homotopy
    (f := toStandard d ≫ toClasses.app d) (g := toRising.app d)
    { h := mixHomotopy d
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }
  · exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
      (family_mixedCurves_zero (fun i ↦ (d.2.unop i).len) (a := L.unop) x
        (edgeParam ((SSet.ι₀ : (classIndex ⋙ bordDiagram).obj d ⟶ _).app L x).2)
        fun s ↦ edgeParam_ι₀ x s)
  · exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext
      (family_mixedCurves_one (fun i ↦ (d.2.unop i).len) (a := L.unop) x
        (edgeParam ((SSet.ι₁ : (classIndex ⋙ bordDiagram).obj d ⟶ _).app L x).2)
        fun s ↦ edgeParam_ι₁ x s)
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end CobordismProgram.Strands
