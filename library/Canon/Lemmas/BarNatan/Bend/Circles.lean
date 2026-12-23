/-
Two smoothings joined along their boundary circles, one of them mirrored.
-/
import Canon.BarNatan.DottedKob
import Canon.Lemmas.BarNatan.Bend.Renumber
import Canon.Lemmas.BarNatan.PlanarMapId
import Canon.Lemmas.BarNatan.PlanarMapLabel

/-!
# Two smoothings joined along their boundary

`BarNatan.ArcDiagram.joining ρ` is the arc diagram with two holes, no marked points on the outer
circle, and an arc from every marked point `p` of the hole `0` to the marked point `ρ p` of the
hole `1`.  Place a smoothing `A` into the hole `0` and into the hole `1` a smoothing whose arcs and
loops are those of a smoothing `B`, renumbered by `ρ`.  The closed curves that appear are the
circles of the closed curve made of `B` at the bottom, `A` at the top and the vertical lines over
the boundary points, on the boundary of a cobordism from `B` to `A`:
`BarNatan.ArcDiagram.joinLoop` sends a port of such a cobordism to its closed curve, it is
surjective, and two ports are sent to one closed curve exactly when they lie on one circle.
-/

namespace BarNatan

namespace ArcDiagram

section Closed

variable {ι : Type} {ks : ι → ℕ}

/-- All curves of a diagram without marked points on the outer circle are closed. -/
theorem substSeam_ne (z : SubstEnd ι ks 0 (fun _ => Fin 0) (fun _ i => i.elim0)) :
    substSeam z ≠ z := fun h =>
  (exists_eq_inl_inl_of_substSeam_eq h).elim fun q _ => q.elim0

variable [Fintype ι] [DecidableEq ι]

/-- The closed curve through a marked point of a diagram without marked points on the outer
circle. -/
def curveThrough (D : ArcDiagram ι ks 0) (O : ∀ i, Smoothing (ks i)) (x : ArcEnd ι ks 0) :
    D.SubstLoop fun i => (O i).toArcDiagram :=
  ⟨Quotient.mk _ (Sum.inl x), fun z _ => substSeam_ne z⟩

variable (D : ArcDiagram ι ks 0) (O : ∀ i, Smoothing (ks i))

omit [Fintype ι] [DecidableEq ι] in
/-- A marked point of the pieces lies on the curve through its marked point in the diagram. -/
theorem curveThrough_seamEnd (z : SubstEnd ι ks 0 (fun _ => Fin 0) (fun _ i => i.elim0)) :
    (D.curveThrough O (seamEnd z)).1 = Quotient.mk _ z := by
  rcases z with x | ⟨i, p | y⟩
  · rfl
  · exact Quotient.sound (curveSetoid_apply_b _ _ _)
  · exact y.1.elim0

omit [Fintype ι] [DecidableEq ι] in
/-- The two ends of an arc of the diagram lie on one curve. -/
theorem curveThrough_pair (x : ArcEnd ι ks 0) :
    D.curveThrough O (D.pair x) = D.curveThrough O x :=
  Subtype.ext (Quotient.sound (Setoid.symm' _ (curveSetoid_apply_a
    (substArc_involutive D fun i => (O i).toArcDiagram) substSeam_involutive (Sum.inl x))))

omit [Fintype ι] [DecidableEq ι] in
/-- The two ends of an arc of a smoothing in a hole lie on one curve. -/
theorem curveThrough_smoothing_pair (i : ι) (p : Fin (ks i)) :
    D.curveThrough O (Sum.inr ⟨i, (O i).pair p⟩) = D.curveThrough O (Sum.inr ⟨i, p⟩) := by
  refine Subtype.ext ?_
  have h := D.curveThrough_seamEnd O (Sum.inr ⟨i, Sum.inl p⟩)
  have h' := D.curveThrough_seamEnd O (Sum.inr ⟨i, Sum.inl ((O i).pair p)⟩)
  refine h'.trans (Eq.trans ?_ h.symm)
  exact Quotient.sound (Setoid.symm' _ (curveSetoid_apply_a
    (substArc_involutive D fun i => (O i).toArcDiagram) substSeam_involutive
    (Sum.inr ⟨i, Sum.inl p⟩)))

omit [DecidableEq ι] in
/-- A labelling of the marked points that is constant along the arcs of the diagram and of the
smoothings in its holes is constant along the curves. -/
theorem eq_of_curveThrough_eq {L : Type*} (f : ArcEnd ι ks 0 → L) (h : ∀ x, f (D.pair x) = f x)
    (h' : ∀ i p, f (Sum.inr ⟨i, (O i).pair p⟩) = f (Sum.inr ⟨i, p⟩)) {x y : ArcEnd ι ks 0}
    (hxy : D.curveThrough O x = D.curveThrough O y) : f x = f y := by
  refine curveSetoid_eq_of_forall (substArc_involutive D fun i => (O i).toArcDiagram)
    substSeam_involutive (fun z => f (seamEnd z)) ?_ ?_ (Quotient.exact (congrArg Subtype.val hxy))
  · rintro (x | ⟨i, p | y⟩)
    · exact h x
    · exact h' i p
    · exact y.1.elim0
  · rintro ((q | ⟨i, p⟩) | ⟨i, p | y⟩)
    · rfl
    · rfl
    · rfl
    · exact y.1.elim0

end Closed

variable {ks : Fin 2 → ℕ}

/-- The marked point of the other hole that is joined to a marked point. -/
def joinPair (ρ : Fin (ks 0) ≃ Fin (ks 1)) : ArcEnd (Fin 2) ks 0 → ArcEnd (Fin 2) ks 0
  | Sum.inl q => q.elim0
  | Sum.inr ⟨0, p⟩ => Sum.inr ⟨1, ρ p⟩
  | Sum.inr ⟨1, p⟩ => Sum.inr ⟨0, ρ.symm p⟩

/-- The arc diagram with two holes and without marked points on the outer circle whose arcs join
the marked point `p` of the hole `0` to the marked point `ρ p` of the hole `1`. -/
def joining (ρ : Fin (ks 0) ≃ Fin (ks 1)) : ArcDiagram (Fin 2) ks 0 where
  pair := joinPair ρ
  pair_pair := by
    rintro (q | ⟨i, p⟩)
    · exact q.elim0
    · fin_cases i
      · exact congrArg (fun p => (Sum.inr ⟨0, p⟩ : ArcEnd (Fin 2) ks 0)) (ρ.symm_apply_apply p)
      · exact congrArg (fun p => (Sum.inr ⟨1, p⟩ : ArcEnd (Fin 2) ks 0)) (ρ.apply_symm_apply p)
  pair_ne := by
    rintro (q | ⟨i, p⟩) h
    · exact q.elim0
    · fin_cases i
      · exact one_ne_zero (congrArg Sigma.fst (Sum.inr_injective h))
      · exact zero_ne_one (congrArg Sigma.fst (Sum.inr_injective h))
  loops := 0

variable (ρ : Fin (ks 0) ≃ Fin (ks 1))

/-- The boundary point of the first smoothing at a marked point of two joined smoothings. -/
def joinPoint : ArcEnd (Fin 2) ks 0 → Fin (ks 0)
  | Sum.inl q => q.elim0
  | Sum.inr ⟨0, p⟩ => p
  | Sum.inr ⟨1, p⟩ => ρ.symm p

/-- The two ends of an arc between the holes have the same boundary point. -/
theorem joinPoint_pair (x : ArcEnd (Fin 2) ks 0) :
    joinPoint ρ ((joining ρ).pair x) = joinPoint ρ x := by
  rcases x with q | ⟨i, p⟩
  · exact q.elim0
  · fin_cases i
    · exact ρ.symm_apply_apply p
    · rfl

variable {ρ} {O : ∀ i, Smoothing (ks i)} {B : Smoothing (ks 0)} (m : B.Renumbering ρ (O 1))

/-- The closed curve of two joined smoothings that corresponds to a port of a cobordism from `B`
to `O 0`: the curve through a boundary point, a loop of the mirror image of `B`, or a loop of
`O 0`. -/
def joinLoop : Port B (O 0) → ((joining ρ).smoothing O).Loop
  | Sum.inl p => Sum.inr (Sum.inr ((joining ρ).curveThrough O (Sum.inr ⟨0, p⟩)))
  | Sum.inr (Sum.inl l) => Sum.inr (Sum.inl ⟨1, m.loop l⟩)
  | Sum.inr (Sum.inr l) => Sum.inr (Sum.inl ⟨0, l⟩)

/-- A marked point lies on the curve through its boundary point. -/
theorem curveThrough_joinPoint (x : ArcEnd (Fin 2) ks 0) :
    (joining ρ).curveThrough O (Sum.inr ⟨0, joinPoint ρ x⟩) = (joining ρ).curveThrough O x := by
  rcases x with q | ⟨i, p⟩
  · exact q.elim0
  · fin_cases i
    · rfl
    · exact (joining ρ).curveThrough_pair O (Sum.inr ⟨1, p⟩)

/-- Every closed curve of two joined smoothings corresponds to a port. -/
theorem joinLoop_surjective : Function.Surjective (joinLoop m) := by
  rintro (l | ⟨i, l⟩ | γ)
  · exact l.elim0
  · fin_cases i
    · exact ⟨Sum.inr (Sum.inr l), rfl⟩
    · exact ⟨Sum.inr (Sum.inl (m.loop.symm l)), congrArg (fun l => (Sum.inr (Sum.inl ⟨1, l⟩) :
        ((joining ρ).smoothing O).Loop)) (m.loop.apply_symm_apply l)⟩
  · obtain ⟨z, hz⟩ := Quotient.exists_rep γ.1
    refine ⟨Sum.inl (joinPoint ρ (seamEnd z)), congrArg (fun γ => Sum.inr (Sum.inr γ)) ?_⟩
    rw [curveThrough_joinPoint]
    exact Subtype.ext (((joining ρ).curveThrough_seamEnd O z).trans hz)

/-- Two ports correspond to one closed curve exactly when they lie on one circle of the closed
curve made of the two smoothings and the vertical lines. -/
theorem joinLoop_eq_iff (x y : Port B (O 0)) :
    joinLoop m x = joinLoop m y ↔ B.OnCircle (O 0) x y := by
  have hpair : ∀ p, (joining ρ).curveThrough O (Sum.inr ⟨0, B.pair p⟩) =
      (joining ρ).curveThrough O (Sum.inr ⟨0, p⟩) := fun p => by
    rw [← (joining ρ).curveThrough_pair O (Sum.inr ⟨0, B.pair p⟩),
      ← (joining ρ).curveThrough_pair O (Sum.inr ⟨0, p⟩)]
    change (joining ρ).curveThrough O (Sum.inr ⟨1, ρ (B.pair p)⟩) =
      (joining ρ).curveThrough O (Sum.inr ⟨1, ρ p⟩)
    rw [← m.pair_eq, (joining ρ).curveThrough_smoothing_pair O 1]
  have hpt : ∀ p q, (joining ρ).curveThrough O (Sum.inr ⟨0, p⟩) =
      (joining ρ).curveThrough O (Sum.inr ⟨0, q⟩) ↔ B.SameCircle (O 0) p q := by
    intro p q
    constructor
    · intro h
      let s : Setoid (Fin (ks 0)) := ⟨B.SameCircle (O 0), Smoothing.sameCircle_equivalence B (O 0)⟩
      refine Quotient.exact (s := s) ((joining ρ).eq_of_curveThrough_eq O
        (fun x => Quotient.mk s (joinPoint ρ x)) (fun x => ?_) (fun i p => ?_) h)
      · rw [joinPoint_pair]
      · fin_cases i
        · exact Quotient.sound (s := s) (s.symm (B.sameCircle_pair' (O 0) p))
        · refine Quotient.sound (s := s) (s.symm ?_)
          have h1 : ρ.symm ((O 1).pair p) = B.pair (ρ.symm p) := by
            rw [ρ.symm_apply_eq, ← m.pair_eq, ρ.apply_symm_apply]
          change B.SameCircle (O 0) (ρ.symm p) (ρ.symm ((O 1).pair p))
          rw [h1]
          exact B.sameCircle_pair (O 0) _
    · rintro ⟨n, hn⟩
      have key : ∀ n : ℕ, (joining ρ).curveThrough O (Sum.inr ⟨0, (B.turn (O 0))^[n] p⟩) =
          (joining ρ).curveThrough O (Sum.inr ⟨0, p⟩) := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', ← ih]
          exact ((joining ρ).curveThrough_smoothing_pair O 0 _).trans (hpair _)
      rcases hn with rfl | rfl
      · exact (key n).symm
      · exact ((hpair _).trans (key n)).symm
  rcases x with p | l | l <;> rcases y with q | l' | l'
  · rw [← show _ ↔ B.OnCircle (O 0) (Sum.inl p) (Sum.inl q) from hpt p q]
    exact ⟨fun h => Sum.inr_injective (Sum.inr_injective h), fun h =>
      congrArg (fun γ => Sum.inr (Sum.inr γ)) h⟩
  · exact ⟨fun h => (Sum.inr_ne_inl (Sum.inr_injective h)).elim, fun h => h.elim⟩
  · exact ⟨fun h => (Sum.inr_ne_inl (Sum.inr_injective h)).elim, fun h => h.elim⟩
  · exact ⟨fun h => (Sum.inl_ne_inr (Sum.inr_injective h)).elim, fun h => h.elim⟩
  · refine ⟨fun h => congrArg Sum.inl (m.loop.injective ?_), fun h => by
      rw [show l = l' from Sum.inl_injective h]⟩
    exact eq_of_heq (Sigma.mk.inj (Sum.inl_injective (Sum.inr_injective h))).2
  · refine ⟨fun h => ?_, fun h => (Sum.inl_ne_inr h).elim⟩
    exact (one_ne_zero (congrArg Sigma.fst (Sum.inl_injective (Sum.inr_injective h)))).elim
  · exact ⟨fun h => (Sum.inl_ne_inr (Sum.inr_injective h)).elim, fun h => h.elim⟩
  · refine ⟨fun h => ?_, fun h => (Sum.inr_ne_inl h).elim⟩
    exact (zero_ne_one (congrArg Sigma.fst (Sum.inl_injective (Sum.inr_injective h)))).elim
  · refine ⟨fun h => congrArg Sum.inr ?_, fun h => by rw [show l = l' from Sum.inr_injective h]⟩
    exact eq_of_heq (Sigma.mk.inj (Sum.inl_injective (Sum.inr_injective h))).2

end ArcDiagram

end BarNatan
