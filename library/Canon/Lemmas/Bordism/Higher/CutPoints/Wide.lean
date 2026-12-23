import Canon.Lemmas.Bordism.Higher.CutPoints.Defs

/-!
# Framed bordisms cut transversally in a neighbourhood of the cut points

The closed framed manifolds with cut points that are cut transversally not only at the cut points
but within a fixed distance `w` of them, and are bounded in `ℝ^∞` over the box spanned by the cut
points with this margin, form a part of Lurie's framed bordisms.  Cut down to the box they are
bordisms in the model of Calaque and Scheimbauer.

## Main definitions

* `HigherBord.CutCondition.wide n d w`, `HigherBord.CutCondition.wideBoundary n d w`: the conditions
  on closed manifolds and on manifolds with boundary.
* `HigherBord.CutCondition.ofLE`: the inclusion for a condition that implies another one.
* `HigherBord.wideBord.inclusion n d w`: the inclusion of the closed manifolds.
-/

namespace HigherBord

open CategoryTheory Opposite Bundle Simplicial CobordismProgram CobordismProgram.Fold HigherCat

noncomputable section

variable {n d l l' m m' : ℕ} {k k' : Fin d → ℕ} {w : ℝ}

/-- The closed box spanned by the cut points, with a margin `w`. -/
def closedBox (w : ℝ) (t : ∀ i : Fin d, CutSimplex (k i) l) : Set ((Fin d → ℝ) × ExtSimplex l) :=
  {q | ∀ i, (t i).t 0 q.2 - w ≤ q.1 i ∧ q.1 i ≤ (t i).t (Fin.last (k i)) q.2 + w}

/-- The point lies in the closed box with margin `w`, and its coordinate `i` differs by at most `w`
from one of the cut points. -/
def NearCut (w : ℝ) (t : ∀ i : Fin d, CutSimplex (k i) l) (i : Fin d)
    (q : (Fin d → ℝ) × ExtSimplex l) : Prop :=
  q ∈ closedBox w t ∧ ∃ j, |q.1 i - (t i).t j q.2| ≤ w

/-- The closed box spanned by selected cut points is smaller. -/
theorem closedBox_reindex_subset (w : ℝ) (t : ∀ i : Fin d, CutSimplex (k i) l)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) :
    closedBox w (fun i => (t i).reindex (g i)) ⊆ closedBox w t := fun q hq i =>
  ⟨(sub_le_sub_right ((t i).mono _ _ (Fin.zero_le _) q.2) w).trans (hq i).1,
    (hq i).2.trans (add_le_add_left ((t i).mono _ _ (Fin.le_last _) q.2) w)⟩

/-- A point near a selected cut point is near a cut point. -/
theorem NearCut.of_reindex {t : ∀ i : Fin d, CutSimplex (k i) l}
    {g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)} {i : Fin d}
    {q : (Fin d → ℝ) × ExtSimplex l} (h : NearCut w (fun i => (t i).reindex (g i)) i q) :
    NearCut w t i q :=
  ⟨closedBox_reindex_subset w t g h.1, h.2.imp' (g i) fun _ h => h⟩

namespace CutData

variable {p q : CutData n d m k l}

/-- The manifolds are cut transversally within the distance `w` of the cut points, and bounded in
`ℝ^∞` over the closed box with this margin. -/
structure IsWide (w : ℝ) (p : CutData n d m k l) : Prop where
  isCutAt : ∀ β i, ∀ z ∈ p.graph β, NearCut w p.cut i z.1.1.2 →
    GraphInf.IsCutAt (p.graph β) i z.1.1
  bounded : ∃ C : ℝ, ∀ β, ∀ z ∈ p.graph β, z.1.1.2 ∈ closedBox w p.cut → ∀ a, |z.1.1.1 a| ≤ C

/-- The condition of width `w` at the hyperplane. -/
def IsWideAtWall (w : ℝ) (q : CutData n d m k l) : Prop :=
  ∀ β i, ∀ z ∈ q.graph β, z.1.1.1 0 = 0 → NearCut w q.cut i z.1.1.2 →
    GraphInf.IsCrossingAt (q.graph β) i z.1.1

theorem IsWide.spatial (h : p.IsWide w) (f : Fin (l' + 1) → Fin (l + 1)) :
    (p.spatial f).IsWide w where
  isCutAt β i z hz hi := (h.isCutAt β i (GraphInf.map f z) hz hi).preimage_map f
  bounded := h.bounded.imp fun _ h β z => h β (GraphInf.map f z)

theorem IsWide.reindex (h : p.IsWide w) (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) :
    (p.reindex g).IsWide w where
  isCutAt β i z hz hi := h.isCutAt β i z hz hi.of_reindex
  bounded := h.bounded.imp fun _ h β z hz hi => h β z hz (closedBox_reindex_subset w p.cut g hi)

theorem IsWide.gamma (h : p.IsWide w) (f : Fin (m + 1) → Fin (m' + 1)) : (p.gamma f).IsWide w where
  isCutAt j i z hz hi := by
    obtain ⟨β, hβ, hz⟩ := Set.mem_iUnion₂.1 hz
    exact (h.isCutAt β i z hz hi).mono (Set.subset_biUnion_of_mem (u := p.graph) hβ)
  bounded := h.bounded.imp fun _ h j z hz => by
    obtain ⟨β, -, hz⟩ := Set.mem_iUnion₂.1 hz
    exact h β z hz

theorem IsWideAtWall.spatial (h : q.IsWideAtWall w) (f : Fin (l' + 1) → Fin (l + 1)) :
    (q.spatial f).IsWideAtWall w :=
  fun β i z hz h0 hi => (h β i (GraphInf.map f z) hz h0 hi).preimage_map f

theorem IsWideAtWall.reindex (h : q.IsWideAtWall w)
    (g : ∀ i : Fin d, Fin (k' i + 1) →o Fin (k i + 1)) : (q.reindex g).IsWideAtWall w :=
  fun β i z hz h0 hi => h β i z hz h0 hi.of_reindex

theorem IsWideAtWall.gamma (h : q.IsWideAtWall w) (f : Fin (m + 1) → Fin (m' + 1)) :
    (q.gamma f).IsWideAtWall w := fun j i z hz h0 hi => by
  obtain ⟨β, hβ, hz⟩ := Set.mem_iUnion₂.1 hz
  exact (h β i z hz h0 hi).mono (Set.subset_biUnion_of_mem (u := q.graph) hβ)

/-- The manifolds with boundary have a continuation beyond the hyperplane that is cut transversally
within the distance `w` of the cut points, also on the hyperplane, and is bounded over the closed
box. -/
def HasWideBoundary (w : ℝ) (p : CutData n d m k l) : Prop :=
  (∃ q : CutData n d m k l, q.IsContinuation p ∧ q.IsWide w ∧ q.IsWideAtWall w) ∧
    ∀ β, GraphInf.IsInwardFramed (p.graph β)

end CutData

namespace CutCondition

variable (n d) in
/-- The condition on closed framed manifolds that are cut transversally within the distance `w` of
the cut points and bounded over the closed box with this margin. -/
def wide (w : ℝ) : CutCondition n d where
  Holds p := p.IsClosed ∧ p.IsWide w
  spatial f _ h := ⟨h.1.spatial f, h.2.spatial f⟩
  reindex g _ h := ⟨h.1.reindex g, h.2.reindex g⟩
  gamma f _ h := ⟨h.1.gamma f, h.2.gamma f⟩

variable (n d) in
/-- The condition on framed manifolds with boundary that are cut transversally within the distance
`w` of the cut points and bounded over the closed box with this margin, as are their continuations
beyond the hyperplane. -/
def wideBoundary (w : ℝ) : CutCondition n d where
  Holds p := p.HasWideBoundary w
  spatial f _ := fun ⟨⟨_, hq, h, h'⟩, hp⟩ =>
    ⟨⟨_, hq.spatial f, h.spatial f, h'.spatial f⟩, fun β z hz => hp β (GraphInf.map f z) hz⟩
  reindex g _ := fun ⟨⟨_, hq, h, h'⟩, hp⟩ => ⟨⟨_, hq.reindex g, h.reindex g, h'.reindex g⟩, hp⟩
  gamma f _ := fun ⟨⟨_, hq, h, h'⟩, hp⟩ => ⟨⟨_, hq.gamma f, h.gamma f, h'.gamma f⟩, fun j =>
    GraphInf.IsInwardFramed.biUnion hp {β | f β.succ = j.succ}⟩

/-- The inclusion for a condition that implies another one. -/
def ofLE {C C' : CutCondition n d}
    (h : ∀ {m : ℕ} {k : Fin d → ℕ} {l : ℕ} {p : CutData n d m k l}, C.Holds p → C'.Holds p) :
    C.bord ⟶ C'.bord where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun p => ⟨p.1, h p.2⟩
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  naturality _ _ _ := rfl

end CutCondition

variable (n d) in
/-- The closed manifolds cut transversally within the distance `w` of the cut points, among all. -/
def wideBord.ι (w : ℝ) : (CutCondition.wide n d w).bord ⟶ cutBord n d :=
  CutCondition.ofLE fun h => h.1

variable (n d) in
/-- The manifolds with boundary cut transversally within the distance `w` of the cut points, among
all. -/
def wideBdryBord.ι (w : ℝ) : (CutCondition.wideBoundary n d w).bord ⟶ cutBdryBord n d :=
  CutCondition.ofLE fun ⟨⟨q, hq, _⟩, hp⟩ => ⟨⟨q, hq⟩, hp⟩

namespace CutData

/-- Moved off the hyperplane, a closed manifold is bounded over the box if it was. -/
theorem IsWide.shift {p : CutData n d m k l} (h : p.IsWide w) : p.shift.IsWide w where
  isCutAt β i := by
    rintro _ ⟨z, hz, rfl⟩ hi u
    obtain ⟨z', hz', hzz, hu⟩ := h.isCutAt β i z hz hi u
    exact ⟨_, ⟨z', hz', rfl⟩, congrArg (fun x : TotalInf d l => (shiftInf 1 x.1, x.2)) hzz, hu⟩
  bounded := by
    obtain ⟨C, hC⟩ := h.bounded
    refine ⟨max 1 C, fun β => ?_⟩
    rintro _ ⟨z, hz, rfl⟩ hi a
    cases a with
    | zero => exact (abs_one (α := ℝ)).le.trans (le_max_left _ _)
    | succ a => exact (hC β z hz hi a).trans (le_max_right _ _)

end CutData

variable (n d) in
/-- The inclusion of the closed manifolds of width `w` among those with boundary. -/
def wideBord.inclusion (w : ℝ) :
    (CutCondition.wide n d w).bord ⟶ (CutCondition.wideBoundary n d w).bord where
  app _ :=
    { app := fun _ =>
        { app := fun _ => TypeCat.ofHom fun p => ⟨p.1.shift,
            ⟨⟨p.1.shift, p.2.1.isContinuation_shift, p.2.2.shift, fun β i z hz h0 =>
              absurd h0 (CutData.shift_fst_ne_zero p.1 β z hz)⟩, p.2.1.hasBoundary_shift.2⟩⟩
          naturality := fun L L' f => by
            ext p : 3
            refine Subtype.ext (CutData.ext rfl (funext fun β => ?_))
            exact (GraphInf.preimage_map_shift 1 f.unop.toOrderHom (p.1.graph β)).symm }
      naturality := fun _ _ _ => rfl }
  naturality M M' f := by
    ext K L p : 6
    refine Subtype.ext (CutData.ext rfl (funext fun j => ?_))
    exact Set.image_iUnion₂ _ _

variable (n d) in
/-- The inclusions commute with forgetting the width. -/
theorem wideBord.inclusion_ι (w : ℝ) :
    wideBord.inclusion n d w ≫ wideBdryBord.ι n d w = wideBord.ι n d w ≫ cutBord.inclusion n d :=
  rfl

end

end HigherBord
