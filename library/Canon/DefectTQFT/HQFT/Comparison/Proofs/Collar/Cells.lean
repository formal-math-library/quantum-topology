/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Pattern
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Dual.System

/-!
# The tetrahedra of the collar at two moving vertices

Over every corner at the first vertex stands a tetrahedron in which this vertex moves to its copy,
and above these, over every corner at the second vertex, one in which that vertex moves.  A point
of the collar is a point of the surface with a weight on the new vertices, at most the weight of
the point at the two vertices.

## Main definitions

* `FieldTheoryResults.PinchCollar.Pattern.Space`: the collar.
* `FieldTheoryResults.PinchCollar.Pattern.cell`: its tetrahedra.
* `FieldTheoryResults.PinchCollar.Pattern.mateCorner`: their gluing.

## Main results

* `FieldTheoryResults.PinchCollar.Pattern.mateCorner_cases`: the three kinds of glued faces.
* `FieldTheoryResults.PinchCollar.Pattern.cellPoint_face`: glued faces agree.
* `FieldTheoryResults.PinchCollar.Pattern.sign_direction`: the senses of the strands agree.
-/

open Set Function DefectTQFT
open FieldTheoryResults.Orbifold (edgeTransfer edgeTransfer_self edgeTransfer_trans freshPosition oldPosition
  liftPosition position_spec liftPosition_spec liftPosition_predAbove liftPosition_transfer
  collapse_apply_corner collapse_apply_other)

noncomputable section

namespace FieldTheoryResults.PinchCollar

namespace Pattern

variable {X : Type} [TopologicalSpace X] (P : Pattern X) (after : Bool → Bool)

/-- The corners at the marked vertices, one for each tetrahedron of the collar. -/
abbrev Corner : Type :=
  {c : Bool × Fin P.card × Fin 3 // P.corner c.1 c.2.1 = some c.2.2}

/-- The number of a corner. -/
def cornerIndex : P.Corner ≃ Fin (Fintype.card P.Corner) :=
  Fintype.equivFin _

/-- A triangle has one corner at each vertex at most. -/
theorem corner_ext {c d : P.Corner} (hv : c.1.1 = d.1.1) (hi : c.1.2.1 = d.1.2.1) : c = d := by
  obtain ⟨⟨v, i, k⟩, hk⟩ := c
  obtain ⟨⟨v', i', k'⟩, hk'⟩ := d
  obtain rfl : v = v' := hv
  obtain rfl : i = i' := hi
  obtain rfl : k = k' := Option.some.inj (hk.symm.trans hk')
  rfl

/-- The place of the new vertex in the tetrahedron of a corner. -/
def fresh (c : P.Corner) : Fin 4 :=
  freshPosition (after c.1.1) c.1.2.2

/-- The place of the old vertex. -/
def old (c : P.Corner) : Fin 4 :=
  oldPosition (after c.1.1) c.1.2.2

/-- The weight on the new vertices below the tetrahedron of a corner. -/
def base (c : P.Corner) (z : stdSimplex ℝ (Fin 3)) : ℝ :=
  cond c.1.1 (P.cornerValue false (c.1.2.1, z)) 0

/-- The weight on the new vertices at a point of the tetrahedron of a corner. -/
def height (c : P.Corner) (y : stdSimplex ℝ (Fin 4)) : ℝ :=
  P.base c (stdSimplex.map c.1.2.2.predAbove y) + y (P.fresh after c)

/-- The weight on the new vertices is continuous. -/
theorem continuous_height (c : P.Corner) : Continuous (P.height after c) := by
  refine Continuous.add ?_ ((continuous_apply _).comp continuous_subtype_val)
  obtain ⟨⟨v, i, k⟩, hk⟩ := c
  cases v with
  | false => exact continuous_const
  | true =>
    show Continuous fun y => P.cornerValue false (i, stdSimplex.map k.predAbove y)
    cases h : P.corner false i with
    | none =>
      simp only [cornerValue, h, Option.elim_none]
      exact continuous_const
    | some l =>
      simp only [cornerValue, h, Option.elim_some]
      exact ((continuous_apply l).comp continuous_subtype_val).comp
        (stdSimplex.continuous_map k.predAbove)

/-- The weight of the corner is divided among the two places. -/
theorem cornerValue_collapse (c : P.Corner) (y : stdSimplex ℝ (Fin 4)) :
    P.cornerValue c.1.1 (c.1.2.1, stdSimplex.map c.1.2.2.predAbove y) =
      y (P.old after c) + y (P.fresh after c) := by
  rw [P.cornerValue_of_corner c.2, collapse_apply_corner (after c.1.1)]
  rfl

/-- **The weight on the new vertices is at most the moved weight.** -/
theorem height_mem (c : P.Corner) (y : stdSimplex ℝ (Fin 4)) :
    P.height after c y ∈ Icc (0 : ℝ)
      (P.cornerValue false (c.1.2.1, stdSimplex.map c.1.2.2.predAbove y) +
        P.cornerValue true (c.1.2.1, stdSimplex.map c.1.2.2.predAbove y)) := by
  have e := P.cornerValue_collapse after c y
  have h₀ := stdSimplex.zero_le y (P.old after c)
  have h₁ := stdSimplex.zero_le y (P.fresh after c)
  have hv := fun v => P.cornerValue_nonneg v (c.1.2.1, stdSimplex.map c.1.2.2.predAbove y)
  obtain ⟨⟨v, i, k⟩, hk⟩ := c
  cases v <;> simp only [height, base, cond_true, cond_false, mem_Icc] <;> dsimp only at e hv ⊢ <;>
    constructor <;> linarith [hv false, hv true]

/-- The sign of the tetrahedron of a corner. -/
def cornerSign (c : P.Corner) : Bool :=
  !(P.positive c.1.2.1 == decide ((P.fresh after c : ℕ) % 2 = 1))

/-- The glued edge of an edge at the corner. -/
def neighbour (c : P.Corner) (p : Fin 3) (hp : c.1.2.2 ≠ p) : Fin P.card × Fin 3 :=
  (P.mate (c.1.2.1, p)).get ((P.isSome_mate_iff _ _).2 ⟨_, _, c.2, hp⟩)

/-- The glued edge is the mate. -/
theorem mate_eq_neighbour (c : P.Corner) {p : Fin 3} (hp : c.1.2.2 ≠ p) :
    P.mate (c.1.2.1, p) = some (P.neighbour c p hp) :=
  (Option.some_get _).symm

/-- The corner across an edge. -/
def across (c : P.Corner) (p : Fin 3) (hp : c.1.2.2 ≠ p) : P.Corner :=
  ⟨(c.1.1, (P.neighbour c p hp).1, edgeTransfer p (P.neighbour c p hp).2 c.1.2.2),
    P.corner_mate _ _ _ (P.mate_eq_neighbour c hp) _ _ c.2 hp⟩

/-- The triangle of a corner has one at the other vertex. -/
def HasTwin (c : P.Corner) : Prop :=
  (P.corner (!c.1.1) c.1.2.1).isSome = true

/-- The corner of the same triangle at the other vertex. -/
def twin (c : P.Corner) (h : P.HasTwin c) : P.Corner :=
  ⟨(!c.1.1, c.1.2.1, (P.corner (!c.1.1) c.1.2.1).get h), (Option.some_get h).symm⟩

/-- The twin of the twin. -/
theorem twin_twin (c : P.Corner) (h : P.HasTwin c) :
    ∃ h' : P.HasTwin (P.twin c h), P.twin (P.twin c h) h' = c := by
  have h' : P.HasTwin (P.twin c h) := by
    show (P.corner (!!c.1.1) c.1.2.1).isSome = true
    rw [Bool.not_not, c.2]
    rfl
  exact ⟨h', P.corner_ext (Bool.not_not _) rfl⟩

open scoped Classical in
/-- The gluing of the collar. -/
def mateCorner (a : P.Corner × Fin 4) : Option (P.Corner × Fin 4) :=
  if a.2 = P.fresh after a.1 then
    if h : a.1.1.1 = true ∧ P.HasTwin a.1 then
      some (P.twin a.1 h.2, P.old after (P.twin a.1 h.2))
    else none
  else if a.2 = P.old after a.1 then
    if h : a.1.1.1 = false ∧ P.HasTwin a.1 then
      some (P.twin a.1 h.2, P.fresh after (P.twin a.1 h.2))
    else none
  else if hp : a.1.1.2.2 ≠ a.1.1.2.2.predAbove a.2 then
    some (P.across a.1 _ hp, liftPosition (P.across a.1 _ hp).1.2.2 (P.neighbour a.1 _ hp).2)
  else none

/-- The gluing on numbered tetrahedra. -/
def collarMate (a : Fin (Fintype.card P.Corner) × Fin 4) :
    Option (Fin (Fintype.card P.Corner) × Fin 4) :=
  (P.mateCorner after (P.cornerIndex.symm a.1, a.2)).map fun b => (P.cornerIndex b.1, b.2)

/-- The two places are different. -/
theorem old_ne_fresh (c : P.Corner) : P.old after c ≠ P.fresh after c :=
  (position_spec _ _).1

/-- The upper face of a corner at the first vertex meets the lower one of its twin. -/
theorem mateCorner_old (c : P.Corner) (hv : c.1.1 = false) (h : P.HasTwin c) :
    P.mateCorner after (c, P.old after c) =
      some (P.twin c h, P.fresh after (P.twin c h)) := by
  simp [mateCorner, P.old_ne_fresh, hv, h]

/-- The lower face of a corner at the second vertex meets the upper one of its twin. -/
theorem mateCorner_fresh (c : P.Corner) (hv : c.1.1 = true) (h : P.HasTwin c) :
    P.mateCorner after (c, P.fresh after c) = some (P.twin c h, P.old after (P.twin c h)) := by
  simp [mateCorner, hv, h]

/-- The face over an edge at the corner meets that of the corner across. -/
theorem mateCorner_lift (c : P.Corner) {p : Fin 3} (hp : c.1.2.2 ≠ p) :
    P.mateCorner after (c, liftPosition c.1.2.2 p) =
      some (P.across c p hp, liftPosition (P.across c p hp).1.2.2 (P.neighbour c p hp).2) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := liftPosition_spec (after c.1.1) c.1.2.2 p (Ne.symm hp)
  simp [mateCorner, fresh, old, h₁, h₂, h₃, hp]

/-- **Every glued face is of one of three kinds.** -/
theorem mateCorner_cases {a b : P.Corner × Fin 4} (h : P.mateCorner after a = some b) :
    (∃ c, ∃ (_ : c.1.1 = false) (ht : P.HasTwin c), a = (c, P.old after c) ∧
        b = (P.twin c ht, P.fresh after (P.twin c ht))) ∨
      (∃ c, ∃ (_ : c.1.1 = false) (ht : P.HasTwin c), b = (c, P.old after c) ∧
        a = (P.twin c ht, P.fresh after (P.twin c ht))) ∨
      ∃ (c : P.Corner) (p : Fin 3) (hp : c.1.2.2 ≠ p), a = (c, liftPosition c.1.2.2 p) ∧
        b = (P.across c p hp, liftPosition (P.across c p hp).1.2.2 (P.neighbour c p hp).2) := by
  obtain ⟨c, l⟩ := a
  by_cases hl : l = P.fresh after c
  · subst hl
    by_cases hh : c.1.1 = true ∧ P.HasTwin c
    · rw [P.mateCorner_fresh after c hh.1 hh.2] at h
      obtain rfl := Option.some.inj h
      obtain ⟨h', e⟩ := P.twin_twin c hh.2
      have hv : (P.twin c hh.2).1.1 = false := by
        show (!c.1.1) = false
        rw [hh.1]
        rfl
      exact Or.inr (Or.inl ⟨_, hv, h', rfl, by rw [e]⟩)
    · simp [mateCorner, hh] at h
  by_cases hold : l = P.old after c
  · subst hold
    by_cases hh : c.1.1 = false ∧ P.HasTwin c
    · rw [P.mateCorner_old after c hh.1 hh.2] at h
      exact Or.inl ⟨c, hh.1, hh.2, rfl, (Option.some.inj h).symm⟩
    · simp [mateCorner, hl, hh] at h
  obtain ⟨hp, hlp⟩ := liftPosition_predAbove (after c.1.1) c.1.2.2 l hl hold
  rw [← hlp, P.mateCorner_lift after c (Ne.symm hp)] at h
  exact Or.inr (Or.inr ⟨c, _, Ne.symm hp, by rw [hlp], (Option.some.inj h).symm⟩)

/-- The gluing is mutual. -/
theorem mateCorner_symm {a b : P.Corner × Fin 4} (h : P.mateCorner after a = some b) :
    P.mateCorner after b = some a := by
  rcases P.mateCorner_cases after h with ⟨c, hv, ht, rfl, rfl⟩ | ⟨c, hv, ht, rfl, rfl⟩ |
    ⟨c, p, hp, rfl, rfl⟩
  · obtain ⟨h', e⟩ := P.twin_twin c ht
    have hv' : (P.twin c ht).1.1 = true := by
      show (!c.1.1) = true
      rw [hv]
      rfl
    rw [P.mateCorner_fresh after _ hv' h', e]
  · exact P.mateCorner_old after c hv ht
  · have hm := P.mate_symm _ _ (P.mate_eq_neighbour c hp)
    have hp' : (P.across c p hp).1.2.2 ≠ (P.neighbour c p hp).2 := fun e =>
      hp ((edgeTransfer p (P.neighbour c p hp).2).injective (e.trans (edgeTransfer_self _ _).symm))
    have en : P.neighbour (P.across c p hp) _ hp' = (c.1.2.1, p) :=
      Option.some.inj ((P.mate_eq_neighbour (P.across c p hp) hp').symm.trans hm)
    have ec : P.across (P.across c p hp) _ hp' = c :=
      P.corner_ext rfl (show (P.neighbour (P.across c p hp) _ hp').1 = c.1.2.1 by rw [en])
    rw [P.mateCorner_lift after _ hp', ec, en]

/-- No face is glued to itself. -/
theorem mateCorner_ne (a : P.Corner × Fin 4) : P.mateCorner after a ≠ some a := by
  intro h
  rcases P.mateCorner_cases after h with ⟨c, hv, ht, rfl, e⟩ | ⟨c, hv, ht, rfl, e⟩ |
    ⟨c, p, hp, rfl, e⟩
  · have : c.1.1 = !c.1.1 := congrArg (fun z : P.Corner × Fin 4 => z.1.1.1) e
    simp at this
  · have : c.1.1 = !c.1.1 := congrArg (fun z : P.Corner × Fin 4 => z.1.1.1) e
    simp at this
  · obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have hi : (P.neighbour c p hp).1 = c.1.2.1 := (congrArg (fun d : P.Corner => d.1.2.1) e₁).symm
    have hk : c.1.2.2 = (P.across c p hp).1.2.2 := congrArg (fun d : P.Corner => d.1.2.2) e₁
    have hp' : (P.neighbour c p hp).2 ≠ (P.across c p hp).1.2.2 := fun e =>
      hp ((edgeTransfer p (P.neighbour c p hp).2).injective
        (e.symm.trans (edgeTransfer_self _ _).symm))
    rw [← hk] at e₂ hp'
    have hp₂ := congrArg c.1.2.2.predAbove e₂
    rw [(liftPosition_spec false _ _ (Ne.symm hp)).2.2.1,
      (liftPosition_spec false _ _ hp').2.2.1] at hp₂
    exact P.mate_ne _ ((P.mate_eq_neighbour c hp).trans (congrArg some (Prod.ext hi hp₂.symm)))

/-- The face opposite one of the two places is the triangle. -/
theorem collapse_face (c : P.Corner) (q : stdSimplex ℝ (Fin 3)) :
    stdSimplex.map c.1.2.2.predAbove (stdSimplex.map (P.fresh after c).succAbove q) = q ∧
      stdSimplex.map c.1.2.2.predAbove (stdSimplex.map (P.old after c).succAbove q) = q := by
  obtain ⟨-, -, -, hm, hm', -⟩ := position_spec (after c.1.1) c.1.2.2
  constructor
  · rw [stdSimplex.map_comp_apply,
      show c.1.2.2.predAbove ∘ (P.fresh after c).succAbove = id from funext hm,
      stdSimplex.map_id_apply]
  · rw [stdSimplex.map_comp_apply,
      show c.1.2.2.predAbove ∘ (P.old after c).succAbove = id from funext hm',
      stdSimplex.map_id_apply]

/-- The lower face carries the base weight. -/
theorem height_fresh (c : P.Corner) (q : stdSimplex ℝ (Fin 3)) :
    P.height after c (stdSimplex.map (P.fresh after c).succAbove q) = P.base c q := by
  rw [height, (P.collapse_face after c q).1]
  exact (congrArg (P.base c q + ·)
    (stdSimplex.map_succAbove_apply_self (P.fresh after c) q)).trans (add_zero _)

/-- The upper face carries the weight of the corner more. -/
theorem height_old (c : P.Corner) (q : stdSimplex ℝ (Fin 3)) :
    P.height after c (stdSimplex.map (P.old after c).succAbove q) =
      P.base c q + P.cornerValue c.1.1 (c.1.2.1, q) := by
  have e := P.cornerValue_collapse after c (stdSimplex.map (P.old after c).succAbove q)
  rw [(P.collapse_face after c q).2] at e
  rw [height, (P.collapse_face after c q).2, e]
  have h0 : stdSimplex.map (P.old after c).succAbove q (P.old after c) = 0 :=
    stdSimplex.map_succAbove_apply_self _ q
  linarith

/-- A point of the face over an edge has no weight opposite that edge. -/
theorem collapse_lift_apply (c : P.Corner) {p : Fin 3} (hp : c.1.2.2 ≠ p)
    {y : stdSimplex ℝ (Fin 4)} :
    stdSimplex.map c.1.2.2.predAbove y p = y (liftPosition c.1.2.2 p) :=
  collapse_apply_other _ p (Ne.symm hp) y

/-- A point over an edge and its copy across: equal new weights and places that correspond. -/
theorem collapse_across (c : P.Corner) {p : Fin 3} (hp : c.1.2.2 ≠ p)
    (q : stdSimplex ℝ (Fin 3)) :
    stdSimplex.map (edgeTransfer p (P.neighbour c p hp).2) (stdSimplex.map c.1.2.2.predAbove
        (stdSimplex.map (liftPosition c.1.2.2 p).succAbove q)) =
      stdSimplex.map (P.across c p hp).1.2.2.predAbove (stdSimplex.map (liftPosition
        (P.across c p hp).1.2.2 (P.neighbour c p hp).2).succAbove q) ∧
      stdSimplex.map (liftPosition c.1.2.2 p).succAbove q (P.fresh after c) =
        stdSimplex.map (liftPosition (P.across c p hp).1.2.2 (P.neighbour c p hp).2).succAbove q
          (P.fresh after (P.across c p hp)) := by
  obtain ⟨-, hm, hf, -⟩ :=
    liftPosition_transfer (after c.1.1) c.1.2.2 p (P.neighbour c p hp).2 (Ne.symm hp)
  refine ⟨?_, ?_⟩
  · simp only [stdSimplex.map_comp_apply, across]
    exact congrArg (fun f => stdSimplex.map f q) (funext fun m => (hm m).symm)
  · obtain ⟨m, hm'⟩ := Fin.exists_succAbove_eq
      (liftPosition_spec (after c.1.1) c.1.2.2 p (Ne.symm hp)).1.symm
    refine (congrArg (stdSimplex.map (liftPosition c.1.2.2 p).succAbove q) hm'.symm).trans ?_
    refine (stdSimplex.map_succAbove_apply _ q m).trans ?_
    refine Eq.trans ?_ (congrArg (stdSimplex.map (liftPosition (P.across c p hp).1.2.2
      (P.neighbour c p hp).2).succAbove q) ((hf m).1 hm'.symm).symm)
    exact (stdSimplex.map_succAbove_apply _ q m).symm

/-- **The strand leaves one of two glued faces and enters the other.** -/
theorem sign_direction {a b : P.Corner × Fin 4} (h : P.mateCorner after a = some b) :
    (P.cornerSign after a.1 == DualModel.isUpper a.2) =
      !(P.cornerSign after b.1 == DualModel.isUpper b.2) := by
  have parity : ∀ l : Fin 4, DualModel.isUpper l = decide ((l : ℕ) % 2 = 1) := by decide
  have top : ∀ c : P.Corner,
      (P.cornerSign after c == DualModel.isUpper (P.old after c)) = P.positive c.1.2.1 ∧
        (P.cornerSign after c == DualModel.isUpper (P.fresh after c)) = !P.positive c.1.2.1 := by
    intro c
    rw [parity, parity]
    exact (by decide : ∀ A f u u' : Bool, f = u → u' = !u →
      ((!(A == f)) == u') = A ∧ ((!(A == f)) == u) = !A) _ _ _ _ rfl
        (position_spec (after c.1.1) c.1.2.2).2.2.2.2.2
  rcases P.mateCorner_cases after h with ⟨c, hv, ht, rfl, rfl⟩ | ⟨c, hv, ht, rfl, rfl⟩ |
    ⟨c, p, hp, rfl, rfl⟩
  · rw [(top c).1, (top _).2, Bool.not_not]
    rfl
  · rw [(top c).1, (top _).2]
    rfl
  · obtain ⟨-, -, -, h₁⟩ :=
      liftPosition_transfer (after c.1.1) c.1.2.2 p (P.neighbour c p hp).2 (Ne.symm hp)
    have h₂ := P.direction _ _ (P.mate_eq_neighbour c hp)
    simp only [cornerSign, parity, fresh, across,
      show ∀ r : Fin 3, (r == 1) = decide (r = 1) from fun _ => rfl] at h₁ h₂ ⊢
    exact (by decide : ∀ f f' u u' v v' A A' : Bool,
      ((f == u) == v) = ((f' == u') == v') → (A == v) = !(A' == v') →
        ((!(A == f)) == u) = !((!(A' == f')) == u')) _ _ _ _ _ _ _ _ h₁ h₂

variable [T2Space X]

/-- The collar: the points with their weight on the new vertices. -/
abbrev Space : Type :=
  {z : X × ℝ // z.2 ∈ Icc 0 (P.moved z.1)}

/-- A point of a tetrahedron lies in the collar. -/
theorem height_mem_moved (c : P.Corner) (y : stdSimplex ℝ (Fin 4)) :
    P.height after c y ∈
      Icc 0 (P.moved (P.tri c.1.2.1 (stdSimplex.map c.1.2.2.predAbove y))) := by
  rw [P.moved_tri]
  exact P.height_mem after c y

/-- The point of the tetrahedron of a corner. -/
def cellPoint (c : P.Corner) : C(stdSimplex ℝ (Fin 4), P.Space) where
  toFun y := ⟨(P.tri c.1.2.1 (stdSimplex.map c.1.2.2.predAbove y), P.height after c y),
    P.height_mem_moved after c y⟩
  continuous_toFun := (((P.tri c.1.2.1).continuous.comp
    (stdSimplex.continuous_map c.1.2.2.predAbove)).prodMk
      (P.continuous_height after c)).subtype_mk _

/-- The place and the weight of a point of a tetrahedron. -/
theorem cellPoint_coe (c : P.Corner) (y : stdSimplex ℝ (Fin 4)) :
    (P.cellPoint after c y).1 =
      (P.tri c.1.2.1 (stdSimplex.map c.1.2.2.predAbove y), P.height after c y) :=
  rfl

/-- The tetrahedra of the collar. -/
def cell (t : Fin (Fintype.card P.Corner)) : C(stdSimplex ℝ (Fin 4), P.Space) :=
  P.cellPoint after (P.cornerIndex.symm t)

/-- **Glued faces agree.** -/
theorem cellPoint_face {a b : P.Corner × Fin 4} (h : P.mateCorner after a = some b)
    (q : stdSimplex ℝ (Fin 3)) :
    P.cellPoint after a.1 (stdSimplex.map a.2.succAbove q) =
      P.cellPoint after b.1 (stdSimplex.map b.2.succAbove q) := by
  have mid : ∀ c : P.Corner, c.1.1 = false → ∀ ht : P.HasTwin c,
      P.cellPoint after c (stdSimplex.map (P.old after c).succAbove q) =
        P.cellPoint after (P.twin c ht)
          (stdSimplex.map (P.fresh after (P.twin c ht)).succAbove q) := by
    intro c hv ht
    refine Subtype.ext ?_
    rw [cellPoint_coe, cellPoint_coe, (P.collapse_face after c q).2,
      (P.collapse_face after _ q).1, P.height_old, P.height_fresh]
    refine Prod.ext rfl ?_
    simp [base, twin, hv]
  rcases P.mateCorner_cases after h with ⟨c, hv, ht, rfl, rfl⟩ | ⟨c, hv, ht, rfl, rfl⟩ |
    ⟨c, p, hp, rfl, rfl⟩
  · exact mid c hv ht
  · exact (mid c hv ht).symm
  · obtain ⟨hbase, hfresh⟩ := P.collapse_across after c hp q
    set z := stdSimplex.map c.1.2.2.predAbove
      (stdSimplex.map (liftPosition c.1.2.2 p).succAbove q) with hz
    have hz0 : z p = 0 :=
      (P.collapse_lift_apply c hp).trans (stdSimplex.map_succAbove_apply_self _ q)
    have hs := P.step_transfer (P.mate_eq_neighbour c hp) hz0
    refine Subtype.ext (Prod.ext ?_ ?_)
    · exact (P.tri_eq_of_step hs).trans (congrArg _ hbase)
    · show P.base c z + _ = P.base _ _ + _
      rw [hfresh, ← hbase]
      congr 1
      show cond c.1.1 _ _ = cond c.1.1 _ _
      rw [P.cornerValue_eq_of_step hs]
      rfl

end Pattern

end FieldTheoryResults.PinchCollar

end
