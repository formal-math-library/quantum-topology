/-
A layer of tetrahedra at one vertex of a pattern.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.LayerTetrahedron

/-!
# Layers at a vertex

Under every corner at one point of a pattern stands a tetrahedron with a new vertex; the old
system moves under the roof.  The result is again a system with the pattern at its top: the loop
of tetrahedra at the point is the layer.

## Main definitions

* `FieldTheoryResults.Orbifold.SurfacePattern.layerCell`: the tetrahedra around a layer.
* `FieldTheoryResults.Orbifold.SurfacePattern.layerMateSum`: their gluing.

## Main results

* `FieldTheoryResults.Orbifold.SurfacePattern.layerCellSum_face`: glued faces agree.
* `FieldTheoryResults.Orbifold.SurfacePattern.layerSign_direction`: the senses of the strands agree.
-/

open Set Function DefectTQFT
open scoped Manifold
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.Orbifold

namespace SurfacePattern

variable {S : BordismB.ClosedOrientedManifold 2} (P : SurfacePattern S) (x : S.carrier)

/-- The corners at a point. -/
abbrev CornersAt : Type :=
  {a : Fin P.card × Fin 3 // P.tri a.1 (stdSimplex.vertex a.2) = x}

/-- There are finitely many corners. -/
instance fintypeCornersAt : Fintype (P.CornersAt x) :=
  Fintype.ofFinite _

/-- A triangle has one corner at a point at most. -/
theorem cornersAt_eq {c c' : P.CornersAt x} (h : c.1.1 = c'.1.1) : c = c' := by
  obtain ⟨⟨i, k⟩, hk⟩ := c
  obtain ⟨⟨i', k'⟩, hk'⟩ := c'
  obtain rfl : i = i' := h
  obtain rfl : k = k' := P.vertex_injective i (hk.trans hk'.symm)
  rfl

variable {T : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)}
  {face : Fin P.card → Fin T.card × Fin 4}

/-- The corner across an edge. -/
def cornerAcross (c : P.CornersAt x) (p : Fin 3) (hp : p ≠ c.1.2) : P.CornersAt x :=
  ⟨((P.mate (c.1.1, p)).1, P.opposite (c.1.1, p) c.1.2), P.corner_transfer hp c.2⟩

/-- The number of an old tetrahedron or a corner. -/
def layerIndex : Fin T.card ⊕ P.CornersAt x ≃ Fin (T.card + Fintype.card (P.CornersAt x)) :=
  ((Equiv.refl _).sumCongr (Fintype.equivFin _)).trans finSumFinEquiv

/-- The gluing around a layer, the tetrahedra being old ones or corners. -/
def layerMateSum (face : Fin P.card → Fin T.card × Fin 4) (after : Bool) :
    (Fin T.card ⊕ P.CornersAt x) × Fin 4 → Option ((Fin T.card ⊕ P.CornersAt x) × Fin 4) :=
  open scoped Classical in
  fun a => match a.1 with
    | .inl b => match T.mate (b, a.2) with
      | some d => some (.inl d.1, d.2)
      | none => if h : ∃ c : P.CornersAt x, face c.1.1 = (b, a.2) then
          some (.inr h.choose, oldPosition after h.choose.1.2) else none
    | .inr c => if a.2 = freshPosition after c.1.2 then none
      else if a.2 = oldPosition after c.1.2 then some (.inl (face c.1.1).1, (face c.1.1).2)
      else if hp : c.1.2.predAbove a.2 ≠ c.1.2 then
        some (.inr (P.cornerAcross x c (c.1.2.predAbove a.2) hp),
          liftPosition (P.opposite (c.1.1, c.1.2.predAbove a.2) c.1.2)
            (P.mate (c.1.1, c.1.2.predAbove a.2)).2)
      else none

/-- The gluing around a layer. -/
def layerMate (face : Fin P.card → Fin T.card × Fin 4) (after : Bool)
    (a : Fin (T.card + Fintype.card (P.CornersAt x)) × Fin 4) :
    Option (Fin (T.card + Fintype.card (P.CornersAt x)) × Fin 4) :=
  (P.layerMateSum x face after ((P.layerIndex x).symm a.1, a.2)).map fun b =>
    (P.layerIndex x b.1, b.2)

/-- The tetrahedra around a layer. -/
def layerCell (after : Bool) (t : Fin (T.card + Fintype.card (P.CornersAt x))) :
    C(stdSimplex ℝ (Fin 4), (BordismB.cylinder S).carrier) :=
  ((P.layerIndex x).symm t).elim (fun b => (P.shrink x).comp (T.cell b))
    fun c => P.layerPoint after c.1

/-- The signs around a layer. -/
def layerSign (after : Bool) (t : Fin (T.card + Fintype.card (P.CornersAt x))) : Bool :=
  ((P.layerIndex x).symm t).elim (fun b => T.positive b)
    fun c => P.positive c.1.1 == decide ((freshPosition after c.1.2 : ℕ) % 2 = 1)

variable {x} {after : Bool}

/-- An old face keeps its partner. -/
theorem layerMateSum_inl {b : Fin T.card} {l : Fin 4} {d : Fin T.card × Fin 4}
    (h : T.mate (b, l) = some d) :
    P.layerMateSum x face after (.inl b, l) = some (.inl d.1, d.2) := by
  simp [layerMateSum, h]

variable (hT : P.IsTop T face)
include hT

/-- The old top at a corner gets the layer. -/
theorem layerMateSum_face (c : P.CornersAt x) :
    P.layerMateSum x face after (.inl (face c.1.1).1, (face c.1.1).2) =
      some (.inr c, oldPosition after c.1.2) := by
  classical
  have hn : T.mate ((face c.1.1).1, (face c.1.1).2) = none := hT.mate_eq_none c.1.1
  have hex : ∃ c' : P.CornersAt x, face c'.1.1 = ((face c.1.1).1, (face c.1.1).2) := ⟨c, rfl⟩
  simp only [layerMateSum, hn]
  rw [dif_pos hex, P.cornersAt_eq x (hT.injective hex.choose_spec)]

omit hT in
/-- The face opposite the new vertex is free. -/
theorem layerMateSum_fresh (c : P.CornersAt x) :
    P.layerMateSum x face after (.inr c, freshPosition after c.1.2) = none := by
  simp [layerMateSum]

omit hT in
/-- The face opposite the old vertex lies on the old top. -/
theorem layerMateSum_old (c : P.CornersAt x) :
    P.layerMateSum x face after (.inr c, oldPosition after c.1.2) =
      some (.inl (face c.1.1).1, (face c.1.1).2) := by
  simp [layerMateSum, (position_spec after c.1.2).1]

omit hT in
/-- The face over an edge at the corner is glued to that of the corner across. -/
theorem layerMateSum_lift (c : P.CornersAt x) {p : Fin 3} (hp : p ≠ c.1.2) :
    P.layerMateSum x face after (.inr c, liftPosition c.1.2 p) =
      some (.inr (P.cornerAcross x c p hp),
        liftPosition (P.opposite (c.1.1, p) c.1.2) (P.mate (c.1.1, p)).2) := by
  obtain ⟨h₁, h₂, h₃, -⟩ := liftPosition_spec after c.1.2 p hp
  simp [layerMateSum, h₁, h₂, h₃, hp]

omit hT in
/-- The free faces around a layer are old free faces not at the corners and those opposite the
new vertex. -/
theorem layerMateSum_eq_none {a : (Fin T.card ⊕ P.CornersAt x) × Fin 4}
    (h : P.layerMateSum x face after a = none) :
    (∃ b, a.1 = .inl b ∧ T.mate (b, a.2) = none ∧
      ∀ c : P.CornersAt x, face c.1.1 ≠ (b, a.2)) ∨
      ∃ c : P.CornersAt x, a = (.inr c, freshPosition after c.1.2) := by
  obtain ⟨b | c, l⟩ := a
  · refine Or.inl ⟨b, rfl, ?_⟩
    simp only [layerMateSum] at h
    split at h
    · exact absurd h (Option.some_ne_none _)
    · split_ifs at h with hex
      exact ⟨‹_›, fun c hc => hex ⟨c, hc⟩⟩
  · refine Or.inr ⟨c, Prod.ext rfl ?_⟩
    by_contra hl
    simp only [layerMateSum, hl, if_false] at h
    split_ifs at h with hold hp
    exact hp (liftPosition_predAbove after _ _ hl hold).1

omit hT in
/-- Every glued face is one of four kinds. -/
theorem layerMateSum_cases {a b : (Fin T.card ⊕ P.CornersAt x) × Fin 4}
    (h : P.layerMateSum x face after a = some b) :
    (∃ t l d, T.mate (t, l) = some d ∧ a = (.inl t, l) ∧ b = (.inl d.1, d.2)) ∨
      (∃ c : P.CornersAt x, a = (.inl (face c.1.1).1, (face c.1.1).2) ∧
        b = (.inr c, oldPosition after c.1.2)) ∨
      (∃ c : P.CornersAt x, b = (.inl (face c.1.1).1, (face c.1.1).2) ∧
        a = (.inr c, oldPosition after c.1.2)) ∨
      ∃ (c : P.CornersAt x) (p : Fin 3) (hp : p ≠ c.1.2),
        a = (.inr c, liftPosition c.1.2 p) ∧ b = (.inr (P.cornerAcross x c p hp),
          liftPosition (P.opposite (c.1.1, p) c.1.2) (P.mate (c.1.1, p)).2) := by
  classical
  obtain ⟨t | c, l⟩ := a
  · simp only [layerMateSum] at h
    split at h
    · exact Or.inl ⟨t, l, _, ‹_›, rfl, (Option.some.inj h).symm⟩
    · split_ifs at h with hex
      refine Or.inr (Or.inl ⟨hex.choose, ?_, (Option.some.inj h).symm⟩)
      rw [hex.choose_spec]
  · by_cases hl : l = freshPosition after c.1.2
    · rw [hl, P.layerMateSum_fresh c] at h
      exact absurd h.symm (Option.some_ne_none _)
    by_cases hold : l = oldPosition after c.1.2
    · rw [hold, P.layerMateSum_old c] at h
      exact Or.inr (Or.inr (Or.inl ⟨c, (Option.some.inj h).symm, by rw [hold]⟩))
    obtain ⟨hp, hlp⟩ := liftPosition_predAbove after c.1.2 l hl hold
    rw [← hlp, P.layerMateSum_lift c hp] at h
    exact Or.inr (Or.inr (Or.inr ⟨c, _, hp, by rw [hlp], (Option.some.inj h).symm⟩))

/-- The gluing around a layer is mutual. -/
theorem layerMateSum_symm {a b : (Fin T.card ⊕ P.CornersAt x) × Fin 4}
    (h : P.layerMateSum x face after a = some b) : P.layerMateSum x face after b = some a := by
  rcases P.layerMateSum_cases h with ⟨t, l, d, hd, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ |
    ⟨c, rfl, rfl⟩ | ⟨c, p, hp, rfl, rfl⟩
  · exact P.layerMateSum_inl (T.mate_symm _ _ hd)
  · exact P.layerMateSum_old c
  · exact P.layerMateSum_face hT c
  · have hp' := (liftPosition_transfer after c.1.2 p (P.mate (c.1.1, p)).2 hp).1.symm
    refine (P.layerMateSum_lift (P.cornerAcross x c p hp) hp').trans ?_
    obtain ⟨⟨i, k⟩, hk⟩ := c
    have e : P.mate ((P.mate (i, p)).1, (P.mate (i, p)).2) = (i, p) := P.mate_mate (i, p)
    have hback : P.opposite ((P.mate (i, p)).1, (P.mate (i, p)).2) (P.opposite (i, p) k) = k := by
      simp only [SurfacePattern.opposite, e]
      exact edgeTransfer_trans _ _ _
    refine congrArg some (Prod.ext (congrArg Sum.inr (Subtype.ext (Prod.ext ?_ hback))) ?_)
    · show (P.mate ((P.mate (i, p)).1, (P.mate (i, p)).2)).1 = i
      rw [e]
    · show liftPosition _ _ = liftPosition k p
      simp only [cornerAcross, hback, e]

omit hT in
/-- No face around a layer is glued to itself. -/
theorem layerMateSum_ne (a : (Fin T.card ⊕ P.CornersAt x) × Fin 4) :
    P.layerMateSum x face after a ≠ some a := by
  intro h
  rcases P.layerMateSum_cases h with ⟨t, l, d, hd, rfl, e⟩ | ⟨c, rfl, e⟩ | ⟨c, e, rfl⟩ |
    ⟨c, p, hp, rfl, e⟩
  · simp only [Prod.mk.injEq, Sum.inl.injEq] at e
    exact T.mate_ne (t, l) (hd.trans (congrArg some (Prod.ext e.1.symm e.2.symm)))
  · simp at e
  · simp at e
  · simp only [Prod.mk.injEq, Sum.inr.injEq] at e
    obtain ⟨e₁, e₂⟩ := e
    have hi : (P.mate (c.1.1, p)).1 = c.1.1 := (congrArg (fun c => c.1.1) e₁).symm
    have hk : P.opposite (c.1.1, p) c.1.2 = c.1.2 := (congrArg (fun c => c.1.2) e₁).symm
    rw [hk] at e₂
    refine P.mate_ne (c.1.1, p) (Prod.ext hi ?_)
    have hp' := (liftPosition_transfer after c.1.2 p (P.mate (c.1.1, p)).2 hp).1
    simp only [SurfacePattern.opposite] at hk
    rw [hk] at hp'
    have := congrArg (c.1.2.predAbove) e₂
    rw [(liftPosition_spec after _ _ hp).2.2.1,
      (liftPosition_spec after _ _ hp'.symm).2.2.1] at this
    exact this.symm

omit hT in
/-- The point on an edge at a corner and its copy across have equal new weights and the
places that correspond. -/
theorem collapse_across (c : P.CornersAt x) {p : Fin 3} (hp : p ≠ c.1.2)
    (q : stdSimplex ℝ (Fin 3)) :
    stdSimplex.map (P.opposite (c.1.1, p)) (stdSimplex.map c.1.2.predAbove
        (stdSimplex.map (liftPosition c.1.2 p).succAbove q)) =
      stdSimplex.map (P.cornerAcross x c p hp).1.2.predAbove (stdSimplex.map (liftPosition
        (P.opposite (c.1.1, p) c.1.2) (P.mate (c.1.1, p)).2).succAbove q) ∧
      stdSimplex.map (liftPosition c.1.2 p).succAbove q (freshPosition after c.1.2) =
        stdSimplex.map (liftPosition (P.opposite (c.1.1, p) c.1.2)
          (P.mate (c.1.1, p)).2).succAbove q
          (freshPosition after (P.cornerAcross x c p hp).1.2) := by
  obtain ⟨-, hm, hf, -⟩ := liftPosition_transfer after c.1.2 p (P.mate (c.1.1, p)).2 hp
  refine ⟨?_, ?_⟩
  · simp only [stdSimplex.map_comp_apply, cornerAcross, SurfacePattern.opposite]
    exact congrArg (fun f => stdSimplex.map f q) (funext fun m => (hm m).symm)
  · obtain ⟨m, hm'⟩ := Fin.exists_succAbove_eq (liftPosition_spec after c.1.2 p hp).1.symm
    have hm'' := (hf m).1 hm'.symm
    rw [← hm', coord_face]
    simp only [cornerAcross, SurfacePattern.opposite] at hm'' ⊢
    rw [hm'', coord_face]

/-- Glued faces around a layer agree. -/
theorem layerCellSum_face {a b : (Fin T.card ⊕ P.CornersAt x) × Fin 4}
    (h : P.layerMateSum x face after a = some b) (q : stdSimplex ℝ (Fin 3)) :
    P.layerCell x after (P.layerIndex x a.1) (stdSimplex.map a.2.succAbove q) =
      P.layerCell x after (P.layerIndex x b.1) (stdSimplex.map b.2.succAbove q) := by
  have old : ∀ c : P.CornersAt x,
      P.shrink x (T.cell (face c.1.1).1 (stdSimplex.map (face c.1.1).2.succAbove q)) =
        P.layerPoint after c.1 (stdSimplex.map (oldPosition after c.1.2).succAbove q) := by
    intro c
    obtain ⟨h₁, h₂⟩ := P.cylinderDiffeomorph_layerPoint after c.1
      (stdSimplex.map (oldPosition after c.1.2).succAbove q)
    rw [hT.cell_apply]
    obtain ⟨g₁, g₂⟩ := P.cylinderDiffeomorph_shrink x
      (cylinderLevel S (⟨1, right_mem_Icc.2 zero_le_one⟩, P.tri c.1.1 q))
    rw [cylinderDiffeomorph_level, one_mul] at g₁
    rw [cylinderDiffeomorph_level] at g₂
    obtain ⟨hne, -, hk, -, hm, -⟩ := position_spec after c.1.2
    have hz : stdSimplex.map c.1.2.predAbove
        (stdSimplex.map (oldPosition after c.1.2).succAbove q) = q := by
      rw [stdSimplex.map_comp_apply, show c.1.2.predAbove ∘ (oldPosition after c.1.2).succAbove = id
        from funext hm, stdSimplex.map_id_apply]
    refine (BordismB.cylinderDiffeomorph S).injective (Prod.ext (Subtype.ext ?_) ?_)
    · show ((BordismB.cylinderDiffeomorph S _).1 : ℝ) = ((BordismB.cylinderDiffeomorph S _).1 : ℝ)
      rw [g₁, h₁, roof, P.cornerWeight_of_corner c.2]
      have hq : q c.1.2 = stdSimplex.map (oldPosition after c.1.2).succAbove q
          (freshPosition after c.1.2) := by
        obtain ⟨m, hm'⟩ := Fin.exists_succAbove_eq hne.symm
        rw [← hm', coord_face]
        rw [← hm', hm] at hk
        rw [hk]
      rw [hq]
    · show (BordismB.cylinderDiffeomorph S _).2 = (BordismB.cylinderDiffeomorph S _).2
      rw [g₂, h₂, hz]
  rcases P.layerMateSum_cases h with ⟨t, l, d, hd, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ |
    ⟨c, rfl, rfl⟩ | ⟨c, p, hp, rfl, rfl⟩ <;>
    simp only [layerCell, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr,
      ContinuousMap.comp_apply]
  · rw [T.cell_face (t, l) d hd q]
  · exact old c
  · exact (old c).symm
  · obtain ⟨hbase, hfresh⟩ := P.collapse_across (after := after) c hp q
    obtain ⟨h₁, h₂⟩ := P.cylinderDiffeomorph_layerPoint after c.1
      (stdSimplex.map (liftPosition c.1.2 p).succAbove q)
    obtain ⟨h₁', h₂'⟩ := P.cylinderDiffeomorph_layerPoint after (P.cornerAcross x c p hp).1
      (stdSimplex.map (liftPosition (P.opposite (c.1.1, p) c.1.2)
        (P.mate (c.1.1, p)).2).succAbove q)
    refine (BordismB.cylinderDiffeomorph S).injective (Prod.ext (Subtype.ext ?_) ?_)
    · show ((BordismB.cylinderDiffeomorph S _).1 : ℝ) = ((BordismB.cylinderDiffeomorph S _).1 : ℝ)
      rw [h₁, h₁', hfresh]
    · show (BordismB.cylinderDiffeomorph S _).2 = (BordismB.cylinderDiffeomorph S _).2
      rw [h₂, h₂']
      have hz : stdSimplex.map c.1.2.predAbove
          (stdSimplex.map (liftPosition c.1.2 p).succAbove q) p = 0 := by
        rw [stdSimplex.map_comp_apply, map_coord]
        exact Finset.sum_eq_zero fun m _ =>
          if_neg ((liftPosition_spec after c.1.2 p hp).2.2.2 m)
      exact (P.tri_eq_of_step (P.step_transfer (i := c.1.1) hz)).trans (congrArg _ hbase)

/-- The strand leaves one of two glued faces around a layer and enters the other. -/
theorem layerSign_direction {a b : (Fin T.card ⊕ P.CornersAt x) × Fin 4}
    (h : P.layerMateSum x face after a = some b) :
    (P.layerSign x after (P.layerIndex (T := T) x a.1) == DualModel.isUpper a.2) =
      !(P.layerSign x after (P.layerIndex (T := T) x b.1) == DualModel.isUpper b.2) := by
  have old : ∀ c : P.CornersAt x,
      (T.positive (face c.1.1).1 == DualModel.isUpper (face c.1.1).2) =
        !((P.positive c.1.1 == decide ((freshPosition after c.1.2 : ℕ) % 2 = 1)) ==
          DualModel.isUpper (oldPosition after c.1.2)) := fun c => by
    rw [show (T.positive (face c.1.1).1 == DualModel.isUpper (face c.1.1).2) = P.positive c.1.1
      from hT.outgoing_eq c.1.1, isUpper_eq, (position_spec after c.1.2).2.2.2.2.2]
    generalize P.positive c.1.1 = A
    generalize decide ((freshPosition after c.1.2 : ℕ) % 2 = 1) = u
    revert A u
    decide
  rcases P.layerMateSum_cases h with ⟨t, l, d, hd, rfl, rfl⟩ | ⟨c, rfl, rfl⟩ |
    ⟨c, rfl, rfl⟩ | ⟨c, p, hp, rfl, rfl⟩ <;>
    simp only [layerSign, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  · exact T.direction _ _ hd
  · exact old c
  · rw [old c, Bool.not_not]
  · obtain ⟨-, -, -, h₁⟩ := liftPosition_transfer after c.1.2 p (P.mate (c.1.1, p)).2 hp
    have h₂ := P.direction (c.1.1, p)
    simp only [isUpper_eq, cornerAcross, SurfacePattern.opposite,
      show ∀ r : Fin 3, (r == 1) = decide (r = 1) from fun _ => rfl] at h₁ h₂ ⊢
    exact (by decide : ∀ f f' u u' v v' A A' : Bool,
      ((f == u) == v) = ((f' == u') == v') → (A == v) = !(A' == v') →
        ((A == f) == u) = !((A' == f') == u')) _ _ _ _ _ _ _ _ h₁ h₂

end SurfacePattern

end FieldTheoryResults.Orbifold
