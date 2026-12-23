import Canon.CobordismProgram.Wall.Proofs.Strands.GraphFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TangentFields

/-!
# A family increasing in time is the family of its sheets

Where the time increases along the frame, each sheet lies in one part and the frame along it is a
positive multiple of its velocity.  So the family is the one of its labelled sheets, and the
sheets of a reindexed family are the sheets which keep a label, pulled back.

## Main definitions

* `CobordismProgram.Strands.Sheet σ`: the sheets.
* `CobordismProgram.Strands.sheetLabel f`: the label of a sheet.
* `CobordismProgram.Strands.sheetCurves h`: the sheets with their labels and scales.
* `CobordismProgram.Strands.pullSheet`: a sheet pulled back to a reindexed family.

## Main results

* `CobordismProgram.Strands.family_sheetCurves`: the sheets give the family back.
* `CobordismProgram.Strands.surjective_pullSheet`: the sheets of a reindexed family.
-/

open CategoryTheory Set Filter Topology Canon Canon.Bordism
open CobordismLow (Opens.value Opens.basePoint)

noncomputable section

namespace CobordismProgram.Strands

variable {m m' : ℕ} {k k' : Fin 1 → ℕ} {a b : SimplexCategory}
  {σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a}

/-- The sheets of a family with frames. -/
abbrev Sheet (σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a) : Type :=
  {f : C(span σ.family.intervals, ℕ → ℝ) // IsSheet σ.family.intervals σ.family.total f}

/-- The time increases along the frames of a family. -/
abbrev IsIncreasing (σ : StructuredFamily (fieldStructure (frameType 1 1)) m k a) : Prop :=
  ∀ p : σ.family.total, 0 < (frameVec σ p).2 0

/-- Where the time increases along the frame it is nowhere critical. -/
theorem IsIncreasing.isMoving (h : IsIncreasing σ) : IsMoving σ.family.total := fun p hp ↦
  ⟨_, ((σ.str : TangentField (frameType 1 1) σ.family.total).isAdmissible ⟨p, hp⟩).2 0,
    (h ⟨p, hp⟩).ne'⟩

/-- Increasing in time is kept by reindexing. -/
theorem IsIncreasing.reindex {σ : StructuredFamily (fieldStructure (frameType 1 1)) m k b}
    (h : IsIncreasing σ) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    IsIncreasing (σ.reindex φ g f) :=
  fun p ↦ h (Opens.basePoint σ φ g f p)

/-- Through each point goes a sheet. -/
theorem exists_sheet (h : IsIncreasing σ) {p : Point 1 a.len} (hp : p ∈ σ.family.total) :
    ∃ f : Sheet σ, onPlane f.1 (p.1.2 0, p.2) = p.1.1 := by
  obtain ⟨f, hf, e⟩ := exists_isSheet σ.family.isBordismFamily_total h.isMoving hp
  exact ⟨⟨f, hf⟩, (onPlane_apply f _).trans e⟩

/-- Sheets with a common point are equal. -/
theorem Sheet.eq_of_apply_eq (h : IsIncreasing σ) {f f' : Sheet σ}
    {q : ℝ × TopologicalSimplex a.len} (hq : q ∈ span σ.family.intervals)
    (e : onPlane f.1 q = onPlane f'.1 q) : f = f' :=
  Subtype.ext (f.2.eq_of_apply_eq σ.family.isBordismFamily_total h.isMoving f'.2 (q := ⟨q, hq⟩)
    (((onPlane_apply f.1 hq).symm.trans e).trans (onPlane_apply f'.1 hq)))

/-- A sheet lies in one part. -/
theorem exists_label (f : Sheet σ) : ∃ β, ∀ q ∈ span σ.family.intervals,
    sheetPoint (onPlane f.1) q ∈ σ.family.part β := by
  have := contractibleSpace_span σ.family.intervals
  let c : span σ.family.intervals → Point 1 a.len := fun q ↦ ((f.1 q, fun _ ↦ q.1.1), q.1.2)
  have hc : Continuous c := by fun_prop
  have hmem : ∀ q, ∃ β, c q ∈ σ.family.part β := fun q ↦ mem_iUnion.1 (f.2.mem q)
  let L : span σ.family.intervals → Fin m := fun q ↦ (hmem q).choose
  have hL : IsLocallyConstant L := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun q ↦ ?_
    have h := hc.continuousAt.eventually (IsBordismFamily.eventually_eq_or_notMem
      σ.family.isBordismFamily σ.family.disjoint (𝟙 a) (β := L q) (p := c q)
      (by simpa using (hmem q).choose_spec)
      (by simpa using (σ.family.isBordismFamily (L q)).mem_box _ (hmem q).choose_spec))
    filter_upwards [h] with q' hq'
    exact (hq' (L q')).resolve_right (by simpa using (hmem q').choose_spec)
  let q₀ : span σ.family.intervals := ⟨_, centre_mem_span _ (stdSimplex.vertex 0)⟩
  refine ⟨L q₀, fun q hq ↦ ?_⟩
  rw [sheetPoint, onPlane_apply f.1 hq, ← hL.apply_eq_of_preconnectedSpace ⟨q, hq⟩ q₀]
  exact (hmem ⟨q, hq⟩).choose_spec

/-- The label of a sheet. -/
def sheetLabel (f : Sheet σ) : Fin m :=
  (exists_label f).choose

/-- A sheet lies in the part of its label. -/
theorem sheetPoint_mem_part (f : Sheet σ) {q : ℝ × TopologicalSimplex a.len}
    (hq : q ∈ span σ.family.intervals) :
    sheetPoint (onPlane f.1) q ∈ σ.family.part (sheetLabel f) :=
  (exists_label f).choose_spec q hq

/-- The label of a sheet is that of the part of any of its points. -/
theorem sheetLabel_eq (f : Sheet σ) {q : ℝ × TopologicalSimplex a.len}
    (hq : q ∈ span σ.family.intervals) {β : Fin m}
    (hβ : sheetPoint (onPlane f.1) q ∈ σ.family.part β) : sheetLabel f = β :=
  by_contra fun hne ↦
    disjoint_left.1 (σ.family.disjoint hne) (sheetPoint_mem_part f hq) hβ

open scoped Classical in
/-- The time component of the frame along a sheet. -/
def sheetScale (f : Sheet σ) (q : ℝ × TopologicalSimplex a.len) : ℝ :=
  if hq : q ∈ span σ.family.intervals then
    (frameVec σ ⟨sheetPoint (onPlane f.1) q, f.2.sheetPoint_mem hq⟩).2 0
  else 1

/-- The time component of the frame along a sheet, over the box. -/
theorem sheetScale_of_mem (f : Sheet σ) {q : ℝ × TopologicalSimplex a.len}
    (hq : q ∈ span σ.family.intervals) :
    sheetScale f q = (frameVec σ ⟨sheetPoint (onPlane f.1) q, f.2.sheetPoint_mem hq⟩).2 0 :=
  dif_pos hq

/-- The time component of the frame varies continuously along a sheet. -/
theorem continuousOn_sheetScale (f : Sheet σ) :
    ContinuousOn (sheetScale f) (span σ.family.intervals) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have hv : Continuous (frameVec σ) := (continuous_apply (0 : Fin 1)).comp
    (σ.str : TangentField (frameType 1 1) σ.family.total).continuous_value
  have hc : Continuous fun q : span σ.family.intervals ↦
      (⟨((f.1 q, fun _ ↦ q.1.1), q.1.2), f.2.mem q⟩ : σ.family.total) := by fun_prop
  refine (((continuous_apply 0).comp continuous_snd).comp (hv.comp hc)).congr fun q ↦ ?_
  simp only [domRestrict_apply, sheetScale_of_mem f q.2, sheetPoint, onPlane_apply f.1 q.2]
  rfl

/-- **The sheets with their labels and scales.** -/
def sheetCurves (h : IsIncreasing σ) : Curves m k a.len where
  Idx := Sheet σ
  finite := (finite_setOf_isSheet σ.family.isBordismFamily_total h.isMoving).to_subtype
  grid := σ.family.intervals
  map f := onPlane f.1
  scale := sheetScale
  label := sheetLabel
  isGraphData :=
    { exists_bound := by
        obtain ⟨N, hN, hfam⟩ := σ.family.isBordismFamily_total.exists_chart
        exact ⟨N, fun f q hq ↦ hN _ (f.2.sheetPoint_mem hq),
          fun f ↦ f.2.exists_isSmoothAlongFibres h.isMoving hN hfam⟩
      bounded := fun f j ↦
        (Bornology.forall_isBounded_image_eval_iff.2 σ.family.isBordismFamily_total.bounded j
          |>.subset (by
            rintro _ ⟨q, hq, rfl⟩
            exact ⟨_, ⟨sheetPoint (onPlane f.1) q, f.2.sheetPoint_mem hq, rfl⟩, rfl⟩))
      injective := fun q hq f f' e ↦ Sheet.eq_of_apply_eq h hq e }
  scale_pos f q hq := by
    rw [sheetScale_of_mem f hq]
    exact h _
  continuousOn_scale := continuousOn_sheetScale

/-- **A family increasing in time is the family of its sheets.** -/
theorem family_sheetCurves (h : IsIncreasing σ) : (sheetCurves h).family = σ := by
  refine StructuredFamily.eq_of_value_eq (BordismFamily.ext rfl
    (funext fun β ↦ Set.ext fun p ↦ ?_)) fun p hp hp' ↦ funext fun e ↦ ?_
  · constructor
    · rintro ⟨hq, f, hf, e⟩
      have := sheetPoint_mem_part f hq
      rwa [← eq_sheetPoint (G := onPlane f.1) e, show sheetLabel f = β from hf] at this
    · intro hp
      have hq := (timeParam_mem_box_iff _ p).1 ((σ.family.isBordismFamily β).mem_box p hp)
      obtain ⟨f, e⟩ := exists_sheet h (σ.family.mem_total_of_mem_part hp)
      refine ⟨hq, f, sheetLabel_eq f hq ?_, e⟩
      rwa [← eq_sheetPoint e]
  · obtain rfl : e = 0 := Subsingleton.elim (α := Fin 1) e 0
    change (sheetCurves h).frame ⟨p, hp⟩ = frameVec σ ⟨p, hp'⟩
    have hq := (sheetCurves h).mem_span ⟨p, hp⟩
    obtain ⟨f, e⟩ := exists_sheet h hp'
    rw [(sheetCurves h).frame_eq (p := ⟨p, hp⟩) (i := f) e]
    have hp₂ : (⟨p, hp'⟩ : σ.family.total) =
        ⟨sheetPoint (onPlane f.1) (p.1.2 0, p.2), f.2.sheetPoint_mem hq⟩ :=
      Subtype.ext (eq_sheetPoint e)
    rw [hp₂, value_eq_smul_velocity σ h.isMoving f.2 hq]
    exact congrArg (· • _) (sheetScale_of_mem f hq)

section Pull

variable (σ : StructuredFamily (fieldStructure (frameType 1 1)) m k b)
  (φ : Fin m → Option (Fin m')) (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b)

/-- A sheet which keeps a label, pulled back to the reindexed family. -/
def pullSheet (x : {x : Sheet σ × Fin m' // φ (sheetLabel x.1) = some x.2}) :
    Sheet (σ.reindex φ g f) :=
  ⟨⟨fun q ↦ x.1.1.1 ⟨_, Curves.mapsTo_span_reindex g f (I := σ.family.intervals) q.2⟩,
    x.1.1.1.continuous.comp ((continuous_subtype_val.fst.prodMk
      ((TopologicalSimplex.map f).continuous.comp continuous_subtype_val.snd)).subtype_mk _)⟩,
    ⟨fun q ↦ mem_iUnion.2 ⟨x.1.2, (timeParam_mem_box_iff _ _).2 q.2, sheetLabel x.1.1, x.2, by
      have hq := Curves.mapsTo_span_reindex g f (I := σ.family.intervals) q.2
      have := sheetPoint_mem_part x.1.1 hq
      rw [sheetPoint, onPlane_apply x.1.1.1 hq] at this
      exact this⟩⟩⟩

/-- The pulled back sheet over the smaller box. -/
theorem onPlane_pullSheet (x : {x : Sheet σ × Fin m' // φ (sheetLabel x.1) = some x.2})
    {q : ℝ × TopologicalSimplex a.len} (hq : q ∈ span (σ.family.intervals.reindex g f)) :
    onPlane (pullSheet σ φ g f x).1 q = onPlane x.1.1.1 (q.1, TopologicalSimplex.map f q.2) :=
  (onPlane_apply _ hq).trans
    (onPlane_apply x.1.1.1 (Curves.mapsTo_span_reindex g f (I := σ.family.intervals) hq)).symm

/-- The points of a reindexed part. -/
theorem mem_part_reindex_iff {γ : Fin m'} {p : Point 1 a.len} :
    p ∈ (σ.reindex φ g f).family.part γ ↔
      timeParam p ∈ (σ.family.intervals.reindex g f).box ∧
        ∃ β, φ β = some γ ∧ (p.1, TopologicalSimplex.map f p.2) ∈ σ.family.part β :=
  Iff.rfl

/-- The label of a pulled back sheet. -/
theorem sheetLabel_pullSheet (x : {x : Sheet σ × Fin m' // φ (sheetLabel x.1) = some x.2}) :
    sheetLabel (pullSheet σ φ g f x) = x.1.2 := by
  have hq := centre_mem_span (σ.family.intervals.reindex g f) (stdSimplex.vertex 0)
  generalize (centre (σ.family.intervals.reindex g f) (stdSimplex.vertex 0),
    (stdSimplex.vertex 0 : TopologicalSimplex a.len)) = q at hq
  have hq' := Curves.mapsTo_span_reindex g f (I := σ.family.intervals) hq
  have hpart := sheetPoint_mem_part x.1.1 (q := (q.1, TopologicalSimplex.map f q.2)) hq'
  refine sheetLabel_eq (pullSheet σ φ g f x) (q := q) hq ?_
  refine (mem_part_reindex_iff σ φ g f).2 ⟨?_, sheetLabel x.1.1, x.2, ?_⟩
  · exact (timeParam_mem_box_iff _ _).2 hq
  · simp only [sheetPoint, onPlane_pullSheet σ φ g f x hq] at hpart ⊢
    exact hpart

variable {σ}

/-- **The sheets of a reindexed family are the sheets which keep a label, pulled back.** -/
theorem surjective_pullSheet (h : IsIncreasing σ) :
    Function.Surjective (pullSheet σ φ g f) := fun f' ↦ by
  have hq := centre_mem_span (σ.family.intervals.reindex g f) (stdSimplex.vertex 0)
  generalize (centre (σ.family.intervals.reindex g f) (stdSimplex.vertex 0),
    (stdSimplex.vertex 0 : TopologicalSimplex a.len)) = q at hq
  obtain ⟨γ, hγ⟩ := mem_iUnion.1 (f'.2.sheetPoint_mem hq)
  obtain ⟨-, β, hβ, hp⟩ := (mem_part_reindex_iff σ φ g f).1 hγ
  obtain ⟨f₀, hf₀⟩ := exists_sheet h (σ.family.mem_total_of_mem_part hp)
  have hlabel : sheetLabel f₀ = β :=
    sheetLabel_eq f₀ (Curves.mapsTo_span_reindex g f (I := σ.family.intervals) hq)
      (Set.mem_of_eq_of_mem (eq_sheetPoint (G := onPlane f₀.1) hf₀).symm hp)
  exact ⟨⟨(f₀, γ), (congrArg φ hlabel).trans hβ⟩, Sheet.eq_of_apply_eq (h.reindex φ g f) hq
    ((onPlane_pullSheet σ φ g f _ hq).trans hf₀)⟩

end Pull

end CobordismProgram.Strands
