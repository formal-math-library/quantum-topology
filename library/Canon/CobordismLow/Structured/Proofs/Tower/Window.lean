import Canon.CobordismLow.Structured.Proofs.Assembly.Compact
import Canon.CobordismLow.Structured.Proofs.Stage.Fields

/-!
# Windows of a family at one parameter

A family over a point is a window of a trimmed family at a parameter below a direction when it
consists of all points of the member in its box, with their values, and the trimmed intervals of
the directions below are intervals of it.  The slab between two slots of a chain valid on a window
is a window below the direction of the chain.  The closed windows of a family with boxes given by
continuous functions are compact.

## Main definitions

* `CobordismLow.Tower.pointIntervals`, `IsWindowAt`, `closedWindow`.

## Main results

* `CobordismLow.Tower.IsWindowAt.exists_slab`, `isCompact_closedWindow`.
-/

open CategoryTheory Opposite Set Filter Canon Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismLow.Tower

open Opens (fieldBord value)

variable {n m m' l : ℕ} {k k' : Fin n → ℕ} {a : SimplexCategory} {D : FieldType n}

/-- The intervals of a direction at one parameter, trimmed by a number. -/
def pointIntervals (I : IntervalGrid k l) (x : TopologicalSimplex l) (c : Scale 0) (i : Fin n) :
    IntervalFamily (k i) 0 :=
  trimIntervals c (DimensionOne.pullGrid (ContinuousMap.const (TopologicalSimplex 0) x) I i)

/-- A window below a direction of a family trimmed at a parameter: the whole member in the box,
with its values, and the trimmed intervals of the directions below among the intervals. -/
structure IsWindowAt (σ : StructuredFamily (fieldStructure D) m k a)
    (x : TopologicalSimplex a.len) (c : Scale 0) (j : ℕ)
    (ρ : StructuredFamily (fieldStructure D) m' k' (SimplexCategory.mk 0)) : Prop where
  mem_iff : ∀ q, q ∈ ρ.family.total ↔
    timeParam q ∈ ρ.family.intervals.box ∧ ((q.1, x) : Point n a.len) ∈ σ.family.total
  value_eq : ∀ q (hq : q ∈ ρ.family.total),
    value ρ ⟨q, hq⟩ = value σ ⟨(q.1, x), ((mem_iff q).1 hq).2⟩
  intervals : ∀ i : Fin n, (i : ℕ) < j → ∃ θ,
    Cuts.IsPullback (ρ.family.intervals i) (pointIntervals σ.family.intervals x c i) id θ

variable {σ : StructuredFamily (fieldStructure D) m k a} {x : TopologicalSimplex a.len}
  {c : Scale 0} {ρ : StructuredFamily (fieldStructure D) m' k' (SimplexCategory.mk 0)}

/-- The tangent spaces of a window are those of the family. -/
theorem IsWindowAt.verticalTangent_eq {j : ℕ} (h : IsWindowAt σ x c j ρ)
    {q : Point n 0} (hq : q ∈ ρ.family.total) :
    verticalTangent ρ.family.total q = verticalTangent σ.family.total (q.1, x) := by
  refine verticalTangent_eq_of_eventually (c := fun _ ↦ x) ?_
  filter_upwards [(ρ.family.intervals.isOpen_box.preimage continuous_timeParam).eventually_mem
    ((h.mem_iff q).1 hq).1] with p hp
  exact (h.mem_iff p).trans (and_iff_right hp)

/-- The slab between two slots of a valid chain on a window is a window below the direction,
with the span of the slots in the direction and the box of the window in the others. -/
theorem IsWindowAt.exists_slab {i : Fin n} {d : Local.Index n}
    {ρ : ((fieldBord D).obj d).obj (op (SimplexCategory.mk 0))} {Y : Local.Sub (fieldBord D)}
    {S : Cuts.CutChain}
    (hw : IsWindowAt σ x c ((i : ℕ) + 1) (ρ : StructuredFamily (fieldStructure D) _ _ _))
    (hS : Stage.IsValidChain Y i (ρ : StructuredFamily (fieldStructure D) _ _ _) S)
    {u v : Cuts.Slot ((StructuredFamily.family
      (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals i) S}
    (huv : Cuts.slotKey u ≤ Cuts.slotKey v)
    (hY : Stage.slabCondition Y i (ρ : StructuredFamily (fieldStructure D) _ _ _)
      (Cuts.slotLo u) (Cuts.slotHi v)) :
    ∃ (d' : Local.Index n) (ρ' : ((fieldBord D).obj d').obj (op (SimplexCategory.mk 0))),
      Y.Mem ρ' ∧ IsWindowAt σ x c i (ρ' : StructuredFamily (fieldStructure D) _ _ _) ∧
      (∀ p, ((StructuredFamily.family
          (ρ' : StructuredFamily (fieldStructure D) _ _ _)).intervals i).lo 0 p = Cuts.slotLo u p ∧
        ((StructuredFamily.family
          (ρ' : StructuredFamily (fieldStructure D) _ _ _)).intervals i).hi (Fin.last _) p =
            Cuts.slotHi v p) ∧
      ∀ j, j ≠ i → ∀ p, ((StructuredFamily.family
          (ρ' : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0 p =
          ((StructuredFamily.family
            (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals j).lo 0 p ∧
        ((StructuredFamily.family
          (ρ' : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _) p =
          ((StructuredFamily.family
            (ρ : StructuredFamily (fieldStructure D) _ _ _)).intervals j).hi (Fin.last _) p := by
  classical
  let ρs : StructuredFamily (fieldStructure D) _ _ _ := ρ
  let I := ρs.family.intervals i
  let ρi : StructuredFamily (fieldStructure D) _ _ _ :=
    Cuts.insertField ρs hS.isInsertable
  -- the numbers of the two slots after insertion
  obtain ⟨xu, yv, hxy, hlo, hhi⟩ :
      ∃ xu yv : Fin (Cuts.insertLevel ρs.family (Cuts.single i S) i + 1),
      xu ≤ yv ∧ (ρi.family.intervals i).lo xu = Cuts.slotLo u ∧
        (ρi.family.intervals i).hi yv = Cuts.slotHi v := by
    have key : ∀ {T : Cuts.CutChain}, T = S → ∀ hT : Cuts.IsPlacedChain I T,
        ∃ xu yv : Fin (Cuts.insertCount I T + 1), xu ≤ yv ∧
          (Cuts.insertedFamily hT).lo xu = Cuts.slotLo u ∧
          (Cuts.insertedFamily hT).hi yv = Cuts.slotHi v := by
      rintro _ rfl hT
      exact ⟨_, _, Cuts.insertEnum_symm_le.2 huv,
        congrArg Cuts.slotLo ((Cuts.insertEnum I _).apply_symm_apply u),
        congrArg Cuts.slotHi ((Cuts.insertEnum I _).apply_symm_apply v)⟩
    exact key (Cuts.single_self i S) (hS.isInsertable.placed i)
  let A := Cuts.insertLevel ρs.family (Cuts.single i S)
  obtain ⟨g, hg₀, hg₁, hgid⟩ := Stage.exists_clampLevels (k := A) i hxy
  let f : SimplexCategory.mk 0 ⟶ SimplexCategory.mk 0 := 𝟙 _
  let ρ' := StructuredFamily.reindex ρi some g f
  have hid : ∀ p, TopologicalSimplex.map f p = p := fun p ↦ by
    simp [f, TopologicalSimplex.map_id]
  have hends : ∀ j p, (ρ'.family.intervals j).lo 0 p = (ρi.family.intervals j).lo (g j 0) p ∧
      (ρ'.family.intervals j).hi (Fin.last _) p =
        (ρi.family.intervals j).hi (g j (Fin.last _)) p := by
    intro j p
    change (ρi.family.intervals j).lo (g j 0) (TopologicalSimplex.map f p) = _ ∧
      (ρi.family.intervals j).hi (g j (Fin.last _)) (TopologicalSimplex.map f p) = _
    rw [hid]
    exact ⟨rfl, rfl⟩
  let d' : Local.Index n := (d.1, op fun j ↦ SimplexCategory.mk (A j))
  have hpiece : Stage.IsPiece i ρs ρ' (ContinuousMap.id _) := by
    have e : ContinuousMap.id _ = TopologicalSimplex.map f :=
      ContinuousMap.ext fun p ↦ (hid p).symm
    have h₁ := Stage.isPiece_insertFam (σ := ρ) hS
    have h₂ := Stage.isPiece_reindex i ρi some g f
    rw [← e] at h₂
    exact h₁.trans h₂
  have hspan : ∀ p, (ρ'.family.intervals i).lo 0 p = Cuts.slotLo u p ∧
      (ρ'.family.intervals i).hi (Fin.last _) p = Cuts.slotHi v p := fun p ↦ by
    rw [(hends i p).1, (hends i p).2, hg₀, hg₁]
    simp [hlo, hhi]
  have hmem : ∀ q, q ∈ ρ'.family.total ↔
      timeParam q ∈ ρ'.family.intervals.box ∧ q ∈ ρs.family.total := fun q ↦ by
    have hq : ∀ β, ((q.1, TopologicalSimplex.map f q.2) ∈ ρi.family.part β ↔
        q ∈ ρs.family.part β) := fun β ↦ by
      rw [hid]
      rfl
    constructor
    · intro h
      obtain ⟨β', hbox, β, -, hβ⟩ := mem_iUnion.1 h
      exact ⟨hbox, mem_iUnion.2 ⟨β, (hq β).1 hβ⟩⟩
    · rintro ⟨hbox, h⟩
      obtain ⟨β, hβ⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨β, hbox, β, rfl, (hq β).2 hβ⟩
  refine ⟨d', ρ', ?_, ⟨fun q ↦ (hmem q).trans ?_, fun q hq ↦ ?_, fun j hj ↦ ?_⟩, hspan,
    fun j hj p ↦ ?_⟩
  · exact hY (d' := d') (L' := op (SimplexCategory.mk 0)) ρ' (ContinuousMap.id _) hpiece
      fun p ↦ ⟨(hspan p).1.ge, (hspan p).2.le⟩
  · refine and_congr_right fun hbox ↦ (hw.mem_iff q).trans (and_iff_right fun j ↦ ?_)
    exact ⟨(hpiece.span j q.2).1.trans_lt (hbox j).1, (hbox j).2.trans_le (hpiece.span j q.2).2⟩
  · exact (hpiece.value_eq q hq).trans (hw.value_eq q _)
  · obtain ⟨θ, hθ⟩ := hw.intervals j (hj.trans (Nat.lt_succ_self _))
    have hne : j ≠ i := fun e ↦ hj.ne (congrArg Fin.val e)
    have hdel := Cuts.isPullback_insertDelete (hS.isInsertable.placed j)
    refine ⟨(Cuts.deleteMap ρs.family (Cuts.single i S) j).comp θ, fun y p ↦ ?_⟩
    change _ = (ρi.family.intervals j).lo (g j _) (TopologicalSimplex.map f p) ∧
      _ = (ρi.family.intervals j).hi (g j _) (TopologicalSimplex.map f p)
    rw [hid, hgid j hne]
    exact ⟨(hθ y p).1.trans (hdel (θ y) p).1, (hθ y p).2.trans (hdel (θ y) p).2⟩
  · have h₀ := Cuts.isPullback_insertDelete (hS.isInsertable.placed j) 0 p
    have h₁ := Cuts.isPullback_insertDelete (hS.isInsertable.placed j) (Fin.last _) p
    rw [Cuts.insertDelete_zero] at h₀
    rw [Cuts.insertDelete_last] at h₁
    rw [(hends j p).1, (hends j p).2, hgid j hj]
    exact ⟨h₀.1.symm, h₁.2.symm⟩

/-- The points of a family over parameters with scale at most `c₀` whose times lie in the closed
trimmed box and, in the directions from `j` on, between the given functions. -/
def closedWindow (σ : StructuredFamily (fieldStructure D) m k a) (r : Scale a.len) (c₀ : ℝ)
    (j : ℕ) (lo hi : Fin n → C(TopologicalSimplex a.len, ℝ)) : Set (Point n a.len) :=
  {p | p ∈ σ.family.total ∧ timeParam p ∈ closedTimeBox (trimGrid r σ.family.intervals) ∧
    r.1 p.2 ≤ c₀ ∧ ∀ i : Fin n, j ≤ (i : ℕ) → lo i p.2 ≤ p.1.2 i ∧ p.1.2 i ≤ hi i p.2}

/-- A closed window is compact when the bound on the scale is below one. -/
theorem isCompact_closedWindow (σ : StructuredFamily (fieldStructure D) m k a) (r : Scale a.len)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ < 1) (j : ℕ)
    (lo hi : Fin n → C(TopologicalSimplex a.len, ℝ)) :
    IsCompact (closedWindow σ r c₀ j lo hi) := by
  let r' : Scale a.len := ⟨⟨fun s ↦ min (r.1 s) c₀, r.1.continuous.min continuous_const⟩,
    fun s ↦ ⟨lt_min (r.2 s).1 hc₀, (min_le_left _ _).trans (r.2 s).2⟩⟩
  let K : Set ((Fin n → ℝ) × TopologicalSimplex a.len) :=
    closedTimeBox (trimGrid r' σ.family.intervals) ∩ ({q | r.1 q.2 ≤ c₀} ∩
      ⋂ i : Fin n, ⋂ (_ : j ≤ (i : ℕ)), {q | lo i q.2 ≤ q.1 i ∧ q.1 i ≤ hi i q.2})
  have hK : IsCompact K := (isCompact_closedTimeBox _).inter_right
    ((isClosed_le (r.1.continuous.comp continuous_snd) continuous_const).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        (isClosed_le ((lo i).continuous.comp continuous_snd)
          ((continuous_apply i).comp continuous_fst)).inter
        (isClosed_le ((continuous_apply i).comp continuous_fst)
          ((hi i).continuous.comp continuous_snd))))
  have hKbox : K ⊆ σ.family.intervals.box := fun q hq ↦
    closedTimeBox_trimGrid_subset_box r' (fun s ↦ (min_le_right _ _).trans_lt hc₁) _ hq.1
  have hsame : ∀ q : (Fin n → ℝ) × TopologicalSimplex a.len, r.1 q.2 ≤ c₀ →
      (q ∈ closedTimeBox (trimGrid r σ.family.intervals) ↔
        q ∈ closedTimeBox (trimGrid r' σ.family.intervals)) := fun q hq ↦ by
    have e : r'.1 q.2 = r.1 q.2 := min_eq_left hq
    simp only [closedTimeBox, trimGrid, trimIntervals, mem_ofPred_eq, e]
  have he : closedWindow σ r c₀ j lo hi = σ.family.total ∩ timeParam ⁻¹' K := by
    ext p
    simp only [closedWindow, K, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_iInter]
    exact ⟨fun ⟨h, h', hr, hw⟩ ↦ ⟨h, (hsame _ hr).1 h', hr, hw⟩,
      fun ⟨h, h', hr, hw⟩ ↦ ⟨h, (hsame _ hr).2 h', hr, hw⟩⟩
  rw [he]
  exact σ.family.isBordismFamily_total.proper K hK hKbox

end CobordismLow.Tower
