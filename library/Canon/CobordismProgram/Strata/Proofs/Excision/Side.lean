import Canon.CobordismLow.DimensionTwo.Proofs.Small.PointConditions
import Canon.CobordismLow.DimensionTwo.Proofs.Small.Split
import Canon.CobordismLow.Structured.Proofs.Assembly.Glue

/-!
# Side conditions at all points and over the cuts

A side condition consists of a condition at all points of a family and, in each direction, a
condition at the points over its intervals in that direction; all of them only see the member
near the point and are open.  Bordisms cut by a wall are the families that satisfy such a
condition: the second part says that the cuts are transverse to the wall.  The families with a
side condition are kept by pieces whose intervals lie inside intervals of the family, but not by
pieces with new intervals: a new cut has to be transverse as well.

## Main definitions

* `CobordismProgram.Excision.Side D`: a side condition.
* `CobordismProgram.Excision.IsAdmissible S σ`: a family satisfies it.
* `CobordismProgram.Excision.IsAdmissibleCut S σ i q`: the points over a cut satisfy the condition
  of its direction.
* `CobordismProgram.Excision.sideSub S`: the families with a side condition.

## Main results

* `CobordismProgram.Excision.IsAdmissible.piece`, `isTrimClosed_sideSub`.
* `CobordismProgram.Excision.isLocalInParameter_sideSub`.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Opens.value)
open CobordismLow.Tower (PointProperty IsPointProperty)

noncomputable section

namespace CobordismProgram.Excision

open CobordismLow

variable {n : ℕ} (D : FieldType n)

/-- A condition at all points and one at the points over the cuts of each direction. -/
structure Side where
  /-- The condition at all points. -/
  everywhere : PointProperty D
  /-- The condition at the points over the cuts of a direction. -/
  overCut : Fin n → PointProperty D
  isPointProperty_everywhere : IsPointProperty everywhere
  isPointProperty_overCut : ∀ i, IsPointProperty (overCut i)

variable {D} {m m' : ℕ} {k k' : Fin n → ℕ} {a b : SimplexCategory} (S : Side D)

/-- A cut whose points satisfy the condition of its direction. -/
def IsAdmissibleCut (σ : StructuredFamily (fieldStructure D) m k a) (i : Fin n) (q : ℚ × ℚ) :
    Prop :=
  ∀ p : σ.family.total, p.1.1.2 i ∈ Icc (q.1 : ℝ) q.2 → S.overCut i σ p

/-- A family satisfies a side condition: at all its points and over all its intervals. -/
def IsAdmissible (σ : StructuredFamily (fieldStructure D) m k a) : Prop :=
  (∀ p, S.everywhere σ p) ∧ ∀ (i : Fin n) (y : Fin (k i + 1)) (p : σ.family.total),
    p.1.1.2 i ∈ Icc ((σ.family.intervals i).lo y p.1.2) ((σ.family.intervals i).hi y p.1.2) →
      S.overCut i σ p

variable {S} {σ : StructuredFamily (fieldStructure D) m k a}
  {τ : StructuredFamily (fieldStructure D) m' k' b}
  {c : C(TopologicalSimplex b.len, TopologicalSimplex a.len)}

/-- An admissible cut stays so on a piece. -/
theorem IsAdmissibleCut.piece {i : Fin n} {q : ℚ × ℚ} (hq : IsAdmissibleCut S σ i q) {j : ℕ}
    (h : Stage.IsPiece j σ τ c) : IsAdmissibleCut S τ i q := fun p hp ↦
  ((S.isPointProperty_overCut i).congr (Tower.isAlikeAt_of_isPiece h p)).2 (hq _ hp)

/-- A cut inside an admissible one is admissible. -/
theorem IsAdmissibleCut.mono {i : Fin n} {q q' : ℚ × ℚ} (hq : IsAdmissibleCut S σ i q)
    (h₁ : q.1 ≤ q'.1) (h₂ : q'.2 ≤ q.2) : IsAdmissibleCut S σ i q' := fun p hp ↦
  hq p ⟨(Rat.cast_le.2 h₁).trans hp.1, hp.2.trans (Rat.cast_le.2 h₂)⟩

/-- A piece each of whose intervals lies inside one of the family keeps the side condition. -/
theorem IsAdmissible.piece (hσ : IsAdmissible S σ) (h : Stage.IsPiece 0 σ τ c)
    (hin : ∀ (i : Fin n) (y' : Fin (k' i + 1)) (s : TopologicalSimplex b.len), ∃ y,
      (σ.family.intervals i).lo y (c s) ≤ (τ.family.intervals i).lo y' s ∧
        (τ.family.intervals i).hi y' s ≤ (σ.family.intervals i).hi y (c s)) :
    IsAdmissible S τ := by
  refine ⟨fun p ↦ S.isPointProperty_everywhere.forall_piece h hσ.1 p, fun i y' p hp ↦ ?_⟩
  obtain ⟨y, h₁, h₂⟩ := hin i y' p.1.2
  exact ((S.isPointProperty_overCut i).congr (Tower.isAlikeAt_of_isPiece h p)).2
    (hσ.2 i y _ ⟨h₁.trans hp.1, hp.2.trans h₂⟩)

/-- A piece from the last direction on, whose intervals are intervals of the family, keeps the
side condition. -/
theorem IsAdmissible.piece_top (hσ : IsAdmissible S σ) (h : Stage.IsPiece n σ τ c) :
    IsAdmissible S τ :=
  hσ.piece (h.mono (Nat.zero_le _)) fun i y' s ↦
    let ⟨θ, hθ⟩ := h.pullback i i.2
    ⟨θ y', (hθ y' s).1.ge, (hθ y' s).2.le⟩

variable (S)

/-- The families with a side condition. -/
def sideSub : Local.Sub (Opens.fieldBord D) :=
  Local.Sub.ofMem
    (fun {_ _} σ ↦ IsAdmissible S (σ : StructuredFamily (fieldStructure D) _ _ _))
    (fun f σ h ↦ h.piece_top (Stage.isPiece_simplicial n f σ))
    fun f _ σ h ↦ h.piece_top (Stage.isPiece_map n f σ)

/-- The families with a side condition are kept by pullbacks along maps of parameters. -/
theorem mem_pull_sideSub {d : Local.Index n} {l l' : ℕ}
    (u : C(TopologicalSimplex l', TopologicalSimplex l))
    {x : ((Opens.fieldBord D).obj d) _⦋l⦌} (h : (sideSub S).Mem x) :
    (sideSub S).Mem ((Stage.fieldPullbacks D).pull u x) :=
  IsAdmissible.piece_top h (Stage.isPiece_pullField n _ u)

/-- The families with a side condition are kept by trimming. -/
theorem isTrimClosed_sideSub : Tower.IsTrimClosed (sideSub S) := by
  intro d L r x hx
  let x' : StructuredFamily (fieldStructure D) _ _ _ := x
  refine IsAdmissible.piece hx (Tower.isPiece_trim r x') fun i y s ↦ ⟨y, ?_⟩
  have h := (x'.family.intervals i).lo_lt_hi y s
  change (x'.family.intervals i).lo y s ≤ (1 + r.1 s) / 2 * (x'.family.intervals i).lo y s +
      (1 - r.1 s) / 2 * (x'.family.intervals i).hi y s ∧
    (1 - r.1 s) / 2 * (x'.family.intervals i).lo y s +
      (1 + r.1 s) / 2 * (x'.family.intervals i).hi y s ≤ (x'.family.intervals i).hi y s
  constructor <;> nlinarith [(r.2 s).2]

/-- A side condition is decided near each parameter. -/
theorem isLocalInParameter_sideSub : Tower.IsLocalInParameter (sideSub S) := by
  intro d l x h
  let xs : StructuredFamily (fieldStructure D) _ _ (SimplexCategory.mk l) := x
  have key : ∀ p : xs.family.total, ∃ (y : StructuredFamily (fieldStructure D) _ _ ⦋0⦌)
      (q : y.family.total), Tower.IsAlikeAt xs p y q ∧ IsAdmissible S y ∧
        ∀ i j, (y.family.intervals i).lo j q.1.2 = (xs.family.intervals i).lo j p.1.2 ∧
          (y.family.intervals i).hi j q.1.2 = (xs.family.intervals i).hi j p.1.2 := fun p ↦ by
    obtain ⟨O, -, hs, hu⟩ := h p.1.2
    let u : C(TopologicalSimplex 0, TopologicalSimplex l) := ContinuousMap.const _ p.1.2
    let y := DimensionOne.pullField (a := SimplexCategory.mk 0) u xs
    have hq : ((p.1.1, (stdSimplex.vertex 0 : TopologicalSimplex 0)) : Point n 0) ∈
        y.family.total := by
      obtain ⟨β, hβ⟩ := mem_iUnion.1 p.2
      exact mem_iUnion.2 ⟨β, hβ⟩
    exact ⟨y, ⟨_, hq⟩, Tower.isAlikeAt_of_isPiece (Stage.isPiece_pullField 0 xs u) ⟨_, hq⟩,
      hu u (by rintro _ ⟨_, rfl⟩; exact hs), fun _ _ ↦ ⟨rfl, rfl⟩⟩
  refine ⟨fun p ↦ ?_, fun i j p hp ↦ ?_⟩ <;> obtain ⟨y, q, hq, hy, hI⟩ := key p
  · exact (S.isPointProperty_everywhere.congr hq).1 (hy.1 q)
  · refine ((S.isPointProperty_overCut i).congr hq).1 (hy.2 i j q ?_)
    rw [(hI i j).1, (hI i j).2, hq.fst_eq]
    exact hp

/-- A split family has the side condition of the family. -/
theorem IsAdmissible.splitField (hσ : IsAdmissible S σ) {N : ℕ} {col : σ.family.total → Fin N}
    (hcol : IsLocallyConstant col) : IsAdmissible S (Tower.splitField σ col hcol) :=
  hσ.piece (Tower.isPiece_splitField σ col hcol) fun _ y _ ↦ ⟨y, le_rfl, le_rfl⟩

end CobordismProgram.Excision
