/-
Turns at intervals given by tables.
-/
import Canon.Lemmas.ClarkMorrisonWalker.SeamReconnect
import Canon.Lemmas.ClarkMorrisonWalker.LiesOn
import Canon.Lemmas.ClarkMorrisonWalker.TableLabels

/-!
# Turns at intervals given by tables

A surface between a state and itself whose seams and joins are those of a turn at an interval is
that turn, so a unit times it is the identity.

## Main results

* `ClarkMorrisonWalker.TableTurn.smul_ofSurface_eq_id`: the identity from a table of a turn.
-/

noncomputable section

namespace ClarkMorrisonWalker.TableTurn

open CategoryTheory Sum Function Relation Diagram Diagram.PD TableLabels

variable {D : PD} {o : D.Orientation} {s : D.State}

/-- The mark of the source of an interval. -/
abbrev sourceMark (x : {c // D.IsDisorientedAt o s c} × Bool) : D.StateMark o s := (x.1, false)

/-- The mark of the sink of an interval. -/
abbrev sinkMark (x : {c // D.IsDisorientedAt o s c} × Bool) : D.StateMark o s :=
  ((D.stateInterval o s x).1, true)

/-- The dart after so many steps along the strand from the side at which an interval starts. -/
def walk (x : {c // D.IsDisorientedAt o s c} × Bool) : ℕ → D.Dart
  | 0 => (D.markDart o s ((x.1, false), x.2)).1
  | n + 1 => if n % 2 = 0 then D.edge (walk x n) else D.markStop o s (walk x n)

/-- Every dart of the walk lies on the interval. -/
theorem liesOn_walk (x : {c // D.IsDisorientedAt o s c} × Bool) :
    ∀ n, D.LiesOnPiece o s (inl (walk x n)) (inr x)
  | 0 => .refl _
  | n + 1 => by
    refine (liesOn_walk x n).trans _ _ _ (.rel _ _ ?_)
    by_cases h : n % 2 = 0 <;> simp [walk, StrandStep, h]

/-- A set of darts closed along the strand that is covered by the walk is the interval. -/
theorem liesOn_iff_of_walk {x : {c // D.IsDisorientedAt o s c} × Bool} (P : D.Dart → Bool)
    (hclosed : ∀ u, P (D.edge u) = P u ∧ P (D.markStop o s u) = P u) (h0 : P (walk x 0) = true)
    (hcover : ∀ u, P u = true → ∃ i : Fin 12, walk x i.val = u) (u : D.Dart) :
    D.LiesOnPiece o s (inl u) (inr x) ↔ P u = true := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key : ∀ {a b}, EqvGen (D.StrandStep o s) a b → P a = P b := by
      intro a b hab
      induction hab with
      | rel a b hs =>
        rcases hs with rfl | rfl
        exacts [(hclosed a).1.symm, (hclosed a).2.symm]
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih ih' => exact ih.trans ih'
    exact (key h).symm.trans h0
  · obtain ⟨i, rfl⟩ := hcover u h
    exact liesOn_walk x i

/-- A pairing of the marks given as that of a turn is the pairing of the turn. -/
theorem stateMate_eq_turnMate (x : {c // D.IsDisorientedAt o s c} × Bool)
    {mate : D.StateMark o s ⊕ D.StateMark o s → D.StateMark o s ⊕ D.StateMark o s}
    (hmate : ∀ m,
      mate (inl m) = (if m = sourceMark x then inl (sinkMark x)
        else if m = sinkMark x then inl (sourceMark x) else inr m) ∧
      mate (inr m) = (if m = sourceMark x then inr (sinkMark x)
        else if m = sinkMark x then inr (sourceMark x) else inl m))
    (m : EndMark (D.disorientedSmoothing o s) (D.disorientedSmoothing o s))
        : stateMate mate m = SeamTurn.turnMate (S := D.disorientedSmoothing o s) x m := by
  obtain ⟨n, rfl⟩ : ∃ n, Sum.map (D.markEquiv o s) (D.markEquiv o s) n = m :=
    ⟨Sum.map (D.markEquiv o s).symm (D.markEquiv o s).symm m, by simp [Sum.map_map]⟩
  have e₁ : D.markEquiv o s (sourceMark x) = inl x.1 := rfl
  have e₂ : D.markEquiv o s (sinkMark x) = inr (SeamTurn.snk (S := D.disorientedSmoothing o s) x)
      := rfl
  have hm : stateMate mate (Sum.map (D.markEquiv o s) (D.markEquiv o s) n) =
      Sum.map (D.markEquiv o s) (D.markEquiv o s) (mate n) := by
    simp [stateMate, Sum.map_map]
  rw [hm]
  have h₁ := fun m => (D.markEquiv o s).injective.eq_iff (a := m) (b := sourceMark x)
  have h₂ := fun m => (D.markEquiv o s).injective.eq_iff (a := m) (b := sinkMark x)
  simp only [e₁] at h₁
  simp only [e₂] at h₂
  rcases n with m | m
  · rw [(hmate m).1, Sum.map_inl]; simp only [SeamTurn.turnMate]
    by_cases hm₁ : m = sourceMark x
    · rw [if_pos hm₁]
      exact (congrArg inl e₂).trans (if_pos ((h₁ m).2 hm₁)).symm
    · rw [if_neg hm₁]
      refine Eq.trans ?_ (if_neg (mt (h₁ m).1 hm₁)).symm
      by_cases hm₂ : m = sinkMark x
      · rw [if_pos hm₂]
        exact (congrArg inl e₁).trans (if_pos ((h₂ m).2 hm₂)).symm
      · rw [if_neg hm₂]
        exact (if_neg (mt (h₂ m).1 hm₂)).symm
  · rw [(hmate m).2, Sum.map_inr]; simp only [SeamTurn.turnMate]
    by_cases hm₁ : m = sourceMark x
    · rw [if_pos hm₁]
      exact (congrArg inr e₂).trans (if_pos ((h₁ m).2 hm₁)).symm
    · rw [if_neg hm₁]
      refine Eq.trans ?_ (if_neg (mt (h₁ m).1 hm₁)).symm
      by_cases hm₂ : m = sinkMark x
      · rw [if_pos hm₂]
        exact (congrArg inr e₁).trans (if_pos ((h₂ m).2 hm₂)).symm
      · rw [if_neg hm₂]
        exact (if_neg (mt (h₂ m).1 hm₂)).symm

/-- **A table of a turn is a unit times the identity.** -/
theorem smul_ofSurface_eq_id (hl : D.loops = 0) (x : {c // D.IsDisorientedAt o s c} × Bool)
    (hx : (D.stateInterval o s x).2 = x.2)
    {mate : D.StateMark o s ⊕ D.StateMark o s → D.StateMark o s ⊕ D.StateMark o s}
    (h : IsSeamPairing (stateMate mate))
    (hmate : ∀ m,
      mate (inl m) = (if m = sourceMark x then inl (sinkMark x)
        else if m = sinkMark x then inl (sourceMark x) else inr m) ∧
      mate (inr m) = (if m = sourceMark x then inr (sinkMark x)
        else if m = sinkMark x then inr (sourceMark x) else inl m))
    (P : D.Dart → Bool) (hclosed : ∀ u, P (D.edge u) = P u ∧ P (D.markStop o s u) = P u)
    (h0 : P (walk x 0) = true) (hcover : ∀ u, P u = true → ∃ i : Fin 12, walk x i.val = u)
    (J : D.Dart → D.Dart → Bool) (hJ : ∀ u v, J u v = (u == v && !P u))
    {R : Type} [CommRing R] {ω : Rˣ} :
    ((if x.2 then ω⁻¹ else ω : Rˣ) : R) • DisCob.ofSurface (stateSurface h (dartJoin J)) =
      𝟙 (DisCob.of (D.disorientedSmoothing o s) : DisCob R ω) := by
  refine (congrArg (((if x.2 then ω⁻¹ else ω : Rˣ) : R) • ·) ?_).trans
    (SeamTurn.id_eq_smul_turn (R := R) (ω := ω) (S := D.disorientedSmoothing o s) x hx).symm
  refine congrArg DisCob.ofCobordism (Quotient.sound ?_)
  refine SeamTurn.ofJoins_isHomeomorphic_turn (S := D.disorientedSmoothing o s) x hx h
    (stateMate_eq_turnMate x hmate) fun a b => ?_
  constructor
  · rintro ⟨_, _, ⟨u, v, rfl, rfl, huv⟩, ha, hb⟩
    rw [hJ, Bool.and_eq_true, beq_iff_eq] at huv
    obtain ⟨rfl, hu⟩ := huv
    cases ha with
    | inl ha =>
      cases hb with
      | inr hb =>
        obtain rfl := liesOn_unique ha hb
        refine ⟨_, fun e => ?_, rfl, rfl⟩
        rw [(liesOn_iff_of_walk P hclosed h0 hcover u).1 (e ▸ ha)] at hu
        exact absurd hu (by simp)
  · rintro ⟨p, hp, rfl, rfl⟩
    obtain ⟨u | l, hu⟩ := exists_liesOn_piece p
    · refine ⟨_, _, ⟨u, u, rfl, rfl, ?_⟩, .inl hu, .inr hu⟩
      rw [hJ, Bool.and_eq_true, beq_iff_eq]
      refine ⟨rfl, ?_⟩
      by_contra hP
      refine hp (liesOn_unique hu ((liesOn_iff_of_walk P hclosed h0 hcover u).2 ?_))
      simpa using hP
    · exact (Fin.cast hl l).elim0

end ClarkMorrisonWalker.TableTurn

end
