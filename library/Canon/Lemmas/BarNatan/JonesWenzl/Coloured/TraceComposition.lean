/-
Composites of partial traces.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.StrandDiagrams
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CurlComplex
import Canon.Lemmas.BarNatan.JonesWenzl.StackComplexUnits

/-!
# Composites of partial traces

Tracing the last strand and then the `l` strands before it is tracing `l + 1` strands, and tracing
no strand does nothing.

## Main results

* `BarNatan.traceCompIso`, `BarNatan.traceZeroIso`: on shifted smoothings.
* `BarNatan.nonempty_traceComplex_succ`, `BarNatan.nonempty_traceComplex_zero`: on complexes.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open ArcDiagram

attribute [local instance] additive_mapMat

variable (a b l : ℕ)

/-- Points on one curve of the two traces give related points. -/
theorem traceJoinRel
    (y z : ArcEnd (Σ _ : Fin 1, Fin 1) (fun _ => ((a + l) + 1) + ((b + l) + 1)) (a + b))
    (hr : SubstRel (traceArcs a b l) (fun _ => traceArcs (a + l) (b + l) 1) (substIncl y)
      (substIncl z)) :
    JoinRel (traceArcs a b l) (fun _ => traceArcs (a + l) (b + l) 1) oneSlot (fun _ => rfl)
      (oneJoin y) (oneJoin z) :=
  JoinRel.of (ls := fun _ (_ : Fin 1) => ((a + l) + 1) + ((b + l) + 1)) y z hr

/-- Two traces, one after the other, have the arcs of one trace. -/
theorem traceArcs_succ_pair (x) :
    (traceArcs a b (l + 1)).pair (oneJoin x) =
      oneJoin (((traceArcs a b l).subst fun _ => traceArcs (a + l) (b + l) 1).pair x) := by
  refine joinEnd_pair_of_joinRel (ls := fun _ (_ : Fin 1) => ((a + l) + 1) + ((b + l) + 1))
    (fun w => ?_) x
  have r₁ := fun i : Fin a => traceJoinRel a b l
    (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv ((a + l) + 1) ((b + l) + 1)
      (Sum.inl ((i.castAdd l).castAdd 1))⟩)
    (Sum.inl (boundaryEquiv a b (Sum.inl i)))
    ((substRel_arc (0 : Fin 1) (traceArcs_pair_open_bottom (a + l) (b + l) 1 _)).trans
      (substRel_rim_out (traceArcs_pair_open_bottom a b l i)))
  have r₂ := fun j : Fin b => traceJoinRel a b l
    (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv ((a + l) + 1) ((b + l) + 1)
      (Sum.inr ((j.castAdd l).castAdd 1))⟩)
    (Sum.inl (boundaryEquiv a b (Sum.inr j)))
    ((substRel_arc (0 : Fin 1) (traceArcs_pair_open_top (a + l) (b + l) 1 _)).trans
      (substRel_rim_out (traceArcs_pair_open_top a b l j)))
  have r₃ := fun t : Fin l => traceJoinRel a b l
    (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv ((a + l) + 1) ((b + l) + 1)
      (Sum.inl ((t.natAdd a).castAdd 1))⟩)
    (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv ((a + l) + 1) ((b + l) + 1)
      (Sum.inr ((t.natAdd b).castAdd 1))⟩)
    ((substRel_arc (0 : Fin 1) (traceArcs_pair_open_bottom (a + l) (b + l) 1 _)).trans
      ((substRel_rim_rim (traceArcs_pair_closed a b l t)).trans
        (substRel_arc (0 : Fin 1) (traceArcs_pair_open_top (a + l) (b + l) 1 _)).symm))
  have r₄ := traceJoinRel a b l
    (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv ((a + l) + 1) ((b + l) + 1)
      (Sum.inl ((0 : Fin 1).natAdd (a + l)))⟩)
    (Sum.inr ⟨⟨0, 0⟩, boundaryEquiv ((a + l) + 1) ((b + l) + 1)
      (Sum.inr ((0 : Fin 1).natAdd (b + l)))⟩)
    (substRel_arc (0 : Fin 1) (traceArcs_pair_closed (a + l) (b + l) 1 0))
  rcases w with q | ⟨c, p⟩
  · obtain ⟨i | j, rfl⟩ := (boundaryEquiv a b).surjective q
    · exact ⟨_, _, Or.inr rfl, r₁ i, traceArcs_pair_open_bottom a b (l + 1) i⟩
    · exact ⟨_, _, Or.inr rfl, r₂ j, traceArcs_pair_open_top a b (l + 1) j⟩
  · obtain rfl : c = 0 := Subsingleton.elim _ _
    obtain ⟨u | v, rfl⟩ := (boundaryEquiv (a + (l + 1)) (b + (l + 1))).surjective p
    · obtain ⟨i | t, rfl⟩ := finSumFinEquiv.surjective u
      · exact ⟨_, _, Or.inl rfl, r₁ i, traceArcs_pair_open_bottom a b (l + 1) i⟩
      · induction t using Fin.lastCases with
        | last => exact ⟨_, _, Or.inl rfl, r₄, traceArcs_pair_closed a b (l + 1) (Fin.last l)⟩
        | cast t => exact ⟨_, _, Or.inl rfl, r₃ t, traceArcs_pair_closed a b (l + 1) t.castSucc⟩
    · obtain ⟨j | t, rfl⟩ := finSumFinEquiv.surjective v
      · exact ⟨_, _, Or.inl rfl, r₂ j, traceArcs_pair_open_top a b (l + 1) j⟩
      · induction t using Fin.lastCases with
        | last => exact ⟨_, _, Or.inr rfl, r₄, traceArcs_pair_closed a b (l + 1) (Fin.last l)⟩
        | cast t => exact ⟨_, _, Or.inr rfl, r₃ t, traceArcs_pair_closed a b (l + 1) t.castSucc⟩

/-- Two traces, one after the other, close no curve. -/
theorem traceArcs_succ_loops :
    (traceArcs a b (l + 1)).loops =
      ((traceArcs a b l).subst fun _ => traceArcs (a + l) (b + l) 1).loops := by
  rw [subst_loops_of_forall_exists_inner fun _ q => ?_]
  · rfl
  · obtain ⟨i | j, rfl⟩ := (boundaryEquiv (a + l) (b + l)).surjective q
    · exact ⟨_, traceArcs_pair_outer_bottom (a + l) (b + l) 1 i⟩
    · exact ⟨_, traceArcs_pair_outer_top (a + l) (b + l) 1 j⟩

variable (R : Type) [CommRing R]

/-- **Tracing the last strand and then `l` more is tracing `l + 1`.** -/
def traceCompIso :
    traceFunctor (a + l) (b + l) 1 R ⋙ traceFunctor a b l R ≅ traceFunctor a b (l + 1) R :=
  oneHoleCompIso (R := R) (isDrawable_traceArcs (a + l) (b + l) 1) (isDrawable_traceArcs a b l)
    (isDrawable_traceArcs a b (l + 1)) (traceArcs_succ_pair a b l) (traceArcs_succ_loops a b l)

/-- Tracing no strand has the arcs of the radial diagram. -/
theorem traceArcs_zero : traceArcs a b 0 = radial (a + b) := by
  refine eq_of_pair_eq (fun x => traceKey_injective a b 0 ?_) rfl
  rw [show (traceArcs a b 0).pair x = tracePair a b 0 x from rfl, traceKey_tracePair]
  rcases x with q | ⟨i, p⟩
  · by_cases h : (q : ℕ) < a <;> simp [traceKey, radial, h]
  · by_cases h : (p : ℕ) < a <;> simp [traceKey, radial, h]

/-- The operations of equal diagrams are isomorphic. -/
def oneHoleOpCongr {u k : ℕ} {D D' : ArcDiagram (Fin 1) (fun _ => u) k} (e : D = D')
    (h : D.IsDrawable) : oneHoleOp (R := R) D h ≅ oneHoleOp (R := R) D' (e ▸ h) :=
  eqToIso (by subst e; rfl)

/-- **Tracing no strand does nothing.** -/
def traceZeroIso : traceFunctor a b 0 R ≅ 𝟭 (ShiftedDotted R (a + b)) :=
  oneHoleOpCongr R (traceArcs_zero a b) (isDrawable_traceArcs a b 0) ≪≫
    oneHoleRadialIso R (a + b) _

variable {R a b l} {sh : ComplexShape ℤ}

/-- **A complex traced over the last strand and then over `l` more** is traced over `l + 1`. -/
theorem nonempty_traceComplex_succ
    (K : HomologicalComplex (Mat_ (ShiftedDotted R (((a + l) + 1) + ((b + l) + 1)))) sh) :
    Nonempty (traceComplex (a := a) (b := b) (l := l + 1) K ≅
      traceComplex (a := a) (b := b) (l := l)
        (traceComplex (a := a + l) (b := b + l) (l := 1) K)) :=
  ⟨mapSummandsIso (F := traceFunctor a b (l + 1) R)
      (G := traceFunctor (a + l) (b + l) 1 R ⋙ traceFunctor a b l R)
      (traceCompIso a b l R).symm K ≪≫
    HomologicalComplex.isoOfSummandEquiv (fun _ => Equiv.refl _) (fun _ _ => Iso.refl _)
      fun _ _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩

/-- **A complex traced over no strand** is itself. -/
theorem nonempty_traceComplex_zero
    (K : HomologicalComplex (Mat_ (ShiftedDotted R ((a + 0) + (b + 0)))) sh) :
    Nonempty (traceComplex (a := a) (b := b) (l := 0) K ≅ K) :=
  ⟨mapSummandsIso (F := traceFunctor a b 0 R) (G := 𝟭 _) (traceZeroIso a b R) K ≪≫
    mapSummandsIdIso K⟩

end BarNatan

end
