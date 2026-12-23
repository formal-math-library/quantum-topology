/-
Tests for categorified projectors.
-/
import Canon.BarNatan.DottedShifted.Sanity
import Canon.Khovanov.JonesWenzlProjector.UniversalProjector
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand
import Canon.Lemmas.BarNatan.JonesWenzl.StackDiagrams
import Canon.Lemmas.BarNatan.JonesWenzl.AboveFunctoriality
import Canon.Lemmas.BarNatan.JonesWenzl.BarComplex
import Canon.Lemmas.BarNatan.JonesWenzl.CapFactorisation
import Canon.Lemmas.BarNatan.JonesWenzl.CooperKrushkal
import Canon.Lemmas.BarNatan.JonesWenzl.Uniqueness
import Canon.Lemmas.BarNatan.JonesWenzl.StraightStrands
import Canon.Lemmas.BarNatan.SkeinTrace
import Canon.Lemmas.Checks.Khovanov.ProjectorBraids
import Canon.Lemmas.TemperleyLieb.BoxOperations
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram
import Canon.TemperleyLieb.Encircle

/-!
# Tests for categorified projectors

On at most one strand the identity tangle is a categorified projector; on two strands it is not, as
a cap on it is not contractible; the zero complex, shifted identities and turnbacks are none.  A
projector with a cancelling pair of turnbacks beside it is none, by the shift of the pair alone or
by its summand in degree `0` alone.
-/

namespace BarNatan

open CategoryTheory

namespace UniversalProjectorSanity

variable {R : Type} [CommRing R] {n a b d : ℕ} {c : ComplexShape ℤ}

/-- The only diagram without turnback is the identity. -/
theorem hasTurnback_iff (D : TemperleyLiebB.Diagram n n) :
    HasTurnback D ↔ D ≠ TemperleyLiebB.Diagram.id n := by
  refine ⟨?_, fun h => ?_⟩
  · rintro (⟨i, j, h⟩ | ⟨i, j, h⟩) rfl
    · exact Sum.inr_ne_inl h
    · exact Sum.inl_ne_inr h
  · obtain ⟨i, hi, h'⟩ := TemperleyLiebB.Diagram.exists_inr_succ_of_ne_id h
    exact Or.inr ⟨_, _, h'⟩

/-- The cap joins the two bottom points at its places and nothing on top. -/
theorem capDiagram_spec :
    (capDiagram 4 1 (by decide)).1 (Sum.inl 1) = Sum.inl 2 ∧
      (capDiagram 4 1 (by decide)).1 (Sum.inl 0) = Sum.inr 0 ∧
      (cupDiagram 4 1 (by decide)).1 (Sum.inr 1) = Sum.inr 2 := by
  decide

/-- The cup stacked on the cap is the turnback. -/
theorem cup_comp_cap :
    (capDiagram 4 1 (by decide)).comp (cupDiagram 4 1 (by decide)) =
      TemperleyLiebB.Diagram.cupCap (n := 4) 1 (by decide) := by
  decide

/-- The cap at the first two places of four joins the first two bottom points and carries the
other two, in order, to the two top points; the cup there is its mirror image. -/
theorem capDiagram_first :
    (capDiagram 4 0 (by decide)).1 (Sum.inl 0) = Sum.inl 1 ∧
      (capDiagram 4 0 (by decide)).1 (Sum.inl 2) = Sum.inr 0 ∧
      (capDiagram 4 0 (by decide)).1 (Sum.inl 3) = Sum.inr 1 ∧
      (cupDiagram 4 0 (by decide)).1 (Sum.inr 0) = Sum.inr 1 ∧
      (cupDiagram 4 0 (by decide)).1 (Sum.inr 2) = Sum.inl 0 ∧
      (cupDiagram 4 0 (by decide)).1 (Sum.inr 3) = Sum.inl 1 := by
  decide

/-- The cap at `i` and `i + 1` joins these two bottom points, the cup these two top points. -/
theorem capDiagram_joins (i : ℕ) (h : i + 1 < n) :
    (capDiagram n i h).1 (Sum.inl ⟨i, by omega⟩) = Sum.inl ⟨i + 1, h⟩ ∧
      (cupDiagram n i h).1 (Sum.inr ⟨i, by omega⟩) = Sum.inr ⟨i + 1, h⟩ := by
  obtain _ | _ | n := n
  · omega
  · omega
  · exact ⟨TemperleyLiebB.capAtPartner_inl_left (by omega),
      congrArg Sum.swap (TemperleyLiebB.capAtPartner_inl_left (n := n) (j := i) (by omega))⟩

/-- Every bottom point off the cap runs up to the top point that has its number among them. -/
theorem capDiagram_through (i : ℕ) (h : i + 1 < n) (j : Fin n) :
    ((j : ℕ) < i → ∃ k : Fin (n - 2), (k : ℕ) = j ∧ (capDiagram n i h).1 (Sum.inl j) = Sum.inr k) ∧
      (i + 1 < (j : ℕ) →
        ∃ k : Fin (n - 2), (k : ℕ) + 2 = j ∧ (capDiagram n i h).1 (Sum.inl j) = Sum.inr k) := by
  obtain _ | _ | n := n
  · omega
  · omega
  · refine ⟨fun hj => ?_, fun hj => ?_⟩ <;>
      obtain ⟨k, hk⟩ := TemperleyLiebB.exists_skipTwo_eq (n := n) (j := i) (k := j) (by omega)
        (by omega) (by omega) <;>
      refine ⟨k, ?_, hk ▸ TemperleyLiebB.capAtPartner_inl_skipTwo (by omega) k⟩ <;>
      have hv := congrArg Fin.val hk <;> rw [TemperleyLiebB.skipTwo_val] at hv <;>
      split at hv <;> omega

/-- The cup stacked on the cap is the turnback on any number of strands, and closes no loop. -/
theorem cup_comp_cap_eq_cupCap (i : ℕ) (h : i + 1 < n) :
    (capDiagram n i h).comp (cupDiagram n i h) = TemperleyLiebB.Diagram.cupCap i h ∧
      (capDiagram n i h).loops (cupDiagram n i h) = 0 := by
  obtain _ | _ | n := n
  · omega
  · omega
  · exact TemperleyLiebB.Diagram.capAt_comp_cupAt i (by omega)

/-- The cap and the cup, point by point: the two places are joined, every other point goes straight
through, those beyond the places two further to the left. -/
theorem capDiagram_values :
    (∀ p : Fin 5, (capDiagram 5 0 (by decide)).1 (Sum.inl p) =
      (![Sum.inl 1, Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2] : Fin 5 → Fin 5 ⊕ Fin 3) p) ∧
    (∀ p : Fin 5, (capDiagram 5 3 (by decide)).1 (Sum.inl p) =
      (![Sum.inr 0, Sum.inr 1, Sum.inr 2, Sum.inl 4, Sum.inl 3] : Fin 5 → Fin 5 ⊕ Fin 3) p) ∧
    (∀ p : Fin 5, (cupDiagram 5 3 (by decide)).1 (Sum.inr p) =
      (![Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr 4, Sum.inr 3] : Fin 5 → Fin 3 ⊕ Fin 5) p) ∧
    ∀ i j : Fin 4, capDiagram 5 i (by omega) = capDiagram 5 j (by omega) → i = j := by
  decide +kernel

/-- A cup below a cap at the same places closes one circle and leaves straight strands; at
neighbouring places the strand straightens without a circle. -/
theorem cap_cup_relations :
    (∀ i : Fin 4, (cupDiagram 5 i (by omega)).comp (capDiagram 5 i (by omega)) =
        TemperleyLiebB.Diagram.id 3 ∧
      (cupDiagram 5 i (by omega)).loops (capDiagram 5 i (by omega)) = 1) ∧
    ∀ i : Fin 3, (cupDiagram 5 i (by omega)).comp (capDiagram 5 (i + 1) (by omega)) =
        TemperleyLiebB.Diagram.id 3 ∧
      (cupDiagram 5 i (by omega)).loops (capDiagram 5 (i + 1) (by omega)) = 0 ∧
      (cupDiagram 5 (i + 1) (by omega)).comp (capDiagram 5 i (by omega)) =
        TemperleyLiebB.Diagram.id 3 := by
  decide +kernel

/-- A cap and a cup turn back. -/
theorem hasTurnback_cap_cup (n i : ℕ) (h : i + 1 < n + 2) :
    HasTurnback (capDiagram (n + 2) i h) ∧ HasTurnback (cupDiagram (n + 2) i h) := by
  refine ⟨Or.inl ⟨⟨i, by omega⟩, ⟨i + 1, by omega⟩, ?_⟩,
    Or.inr ⟨⟨i, by omega⟩, ⟨i + 1, by omega⟩, ?_⟩⟩ <;>
    simp [capDiagram, cupDiagram, TemperleyLiebB.Diagram.capAt, TemperleyLiebB.Diagram.flip,
      TemperleyLiebB.flipPartner, TemperleyLiebB.capAtPartner]

/-! ### Contractible complexes -/

/-- Contractible means homotopy equivalent to a zero complex. -/
theorem isContractibleComplex_iff {V : Type*} [Category V] [Preadditive V] {ι : Type*}
    {c : ComplexShape ι} (K Z : HomologicalComplex V c) (hZ : Limits.IsZero Z) :
    IsContractibleComplex K ↔ Nonempty (HomotopyEquiv K Z) := by
  constructor
  · rintro ⟨h⟩
    exact ⟨⟨0, 0, Homotopy.ofEq Limits.zero_comp |>.trans h.symm,
      Homotopy.ofEq (hZ.eq_of_src _ _)⟩⟩
  · rintro ⟨e⟩
    exact ⟨e.homotopyHomInvId.symm.trans
      (Homotopy.ofEq (by rw [hZ.eq_of_src e.inv 0, Limits.comp_zero]))⟩

/-- A zero complex is contractible. -/
theorem isContractibleComplex_of_isZero {V : Type*} [Category V] [Preadditive V] {ι : Type*}
    {c : ComplexShape ι} {K : HomologicalComplex V c} (h : Limits.IsZero K) :
    IsContractibleComplex K :=
  ⟨Homotopy.ofEq (h.eq_of_src _ _)⟩

/-- The cone of an identity is contractible, and it is not a zero complex when the object is not
zero: two copies of an object in neighbouring degrees, joined by the identity. -/
theorem isContractibleComplex_double_id {V : Type*} [Category V] [Preadditive V]
    [Limits.HasZeroObject V] {ι : Type*} [DecidableEq ι] {c : ComplexShape ι} {a b : ι}
    (hab : c.Rel a b) (hne : a ≠ b) (X : V) (hX : 𝟙 X ≠ 0) :
    IsContractibleComplex (HomologicalComplex.double (𝟙 X) hab) ∧
      ¬ Limits.IsZero (HomologicalComplex.double (𝟙 X) hab) := by
  classical
  let d := HomologicalComplex.double (c := c) (𝟙 X) hab
  let h : ∀ p q, d.X p ⟶ d.X q := fun p q =>
    if hh : p = b ∧ q = a then
      eqToHom (congrArg d.X hh.1) ≫ (HomologicalComplex.doubleXIso₁ (𝟙 X) hab hne).hom ≫
        (HomologicalComplex.doubleXIso₀ (𝟙 X) hab).inv ≫ eqToHom (congrArg d.X hh.2.symm)
    else 0
  have hzero : ∀ p q, ¬ c.Rel q p → h p q = 0 := fun p q hpq =>
    dif_neg fun hh => hpq (by rw [hh.1, hh.2]; exact hab)
  have e : Homotopy.nullHomotopicMap h = 𝟙 d := by
    refine HomologicalComplex.from_double_hom_ext ?_ ?_
    · rw [HomologicalComplex.nullHomotopicMap_f_apply, HomologicalComplex.id_f,
        c.next_eq' hab, HomologicalComplex.double_d_eq_zero₁ _ _ _ a hne, Limits.comp_zero,
        add_zero]
      simp [h, d, HomologicalComplex.double_d (hi₀₁ := hab) (h := hne)]
    · rw [HomologicalComplex.nullHomotopicMap_f_apply, HomologicalComplex.id_f,
        c.prev_eq' hab, HomologicalComplex.double_d_eq_zero₀ _ _ b _ hne.symm, Limits.zero_comp,
        zero_add]
      simp [h, d, HomologicalComplex.double_d (hi₀₁ := hab) (h := hne)]
  refine ⟨⟨(Homotopy.ofEq e.symm).trans (Homotopy.nullHomotopy h hzero)⟩, fun hz => hX ?_⟩
  exact ((Functor.map_isZero (HomologicalComplex.eval V c a) hz).of_iso
    (HomologicalComplex.doubleXIso₀ (𝟙 X) hab).symm).eq_of_src _ _

/-- Two copies of the identity tangle in neighbouring degrees, joined by the identity, form a
contractible complex, though none of the two terms is zero. -/
theorem isContractibleComplex_double_identityTangle :
    let X := (Mat_.embedding (ShiftedDotted ℤ (n + n))).obj
      (ShiftedDotted.of ℤ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) 0)
    let K : ChainComplex (Mat_ (ShiftedDotted ℤ (n + n))) ℤ :=
      HomologicalComplex.double (𝟙 X) (show (ComplexShape.down ℤ).Rel 0 (-1) by simp)
    IsContractibleComplex K ∧ ¬ Limits.IsZero K ∧ 𝟙 X ≠ 0 := by
  intro X K
  have hX : 𝟙 X ≠ 0 := fun h => id_shiftedDotted_ne_zero _
    ((Mat_.embedding _).map_injective ((CategoryTheory.Functor.map_id _ _).trans (h.trans
      (Functor.map_zero _ _ _).symm)))
  obtain ⟨h1, h2⟩ := isContractibleComplex_double_id
    (show (ComplexShape.down ℤ).Rel 0 (-1) by simp) (by decide) X hX
  exact ⟨h1, h2, hX⟩

/-- An object alone in one degree with nonzero identity is not contractible. -/
theorem not_isContractibleComplex_oneSummand (r : ℤ) {X : ShiftedDotted R n} (h : 𝟙 X ≠ 0) :
    ¬ IsContractibleComplex (oneSummand c r X) := by
  rintro ⟨H⟩
  refine h ?_
  have e := H.comm r
  rw [HomologicalComplex.id_f] at e
  simp only [HomologicalComplex.zero_f, add_zero, dNext, prevD, AddMonoidHom.mk'_apply] at e
  have e' : 𝟙 ((oneSummand c r X).X r) = 0 := by
    rw [e]
    exact (congrArg₂ (· + ·) Limits.zero_comp Limits.comp_zero).trans (add_zero 0)
  exact (Mat_.id_apply_self ((oneSummand c r X).X r) ⟨rfl⟩).symm.trans
    (congrFun (congrFun e' ⟨rfl⟩) ⟨rfl⟩)

/-- A tangle alone is not contractible over a nonzero ring. -/
theorem not_isContractibleComplex_diagramComplex [Nontrivial R] (O : Smoothing n) :
    ¬ IsContractibleComplex (diagramComplex R c O) := by
  rintro ⟨H⟩
  refine not_isContractibleComplex_oneSummand (c := c) 0
    (id_shiftedDotted_ne_zero (ShiftedDotted.of R O 0)) ?_
  have e := diagramIsoOneSummand (R := R) (sh := c) O
  exact ⟨(Homotopy.ofEq (by simp)).trans
    ((((H.compRight e.hom).compLeft e.inv)).trans (Homotopy.ofEq (by simp)))⟩

/-! ### The identity tangle and the turnbacks -/

/-- The identity tangle with any shift is an identity tangle. -/
theorem isIdentityTangle_id (s : ℤ) :
    IsIdentityTangle
      (ShiftedDotted.of R (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) s) :=
  ⟨Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _⟩

/-- A turnback is not the identity tangle. -/
theorem not_isIdentityTangle_cupCap (i : ℕ) (h : i + 1 < n) (s : ℤ) :
    ¬ IsIdentityTangle
      (ShiftedDotted.of R (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i h)) s) :=
  fun hid => TemperleyLiebB.Diagram.cupCap_ne_id i h
    ((Smoothing.toDiagram_ofDiagram _).symm.trans hid.1)

/-- The vertical strands with a circle beside them are not the identity tangle. -/
theorem not_isIdentityTangle_circle (X : ShiftedDotted R (n + n))
    (h : X.smoothing.loopCount = 1) : ¬ IsIdentityTangle X :=
  fun hid => one_ne_zero (h.symm.trans hid.2)

/-- Every tangle that is an identity tangle is isomorphic to the identity with its shift. -/
theorem nonempty_iso_of_isIdentityTangle {X : ShiftedDotted R (n + n)} (h : IsIdentityTangle X) :
    Nonempty (X ≅ ShiftedDotted.of R (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
      X.shift) :=
  ⟨ShiftedDotted.isoOfDiagram _ _ (h.1.trans (Smoothing.toDiagram_ofDiagram _).symm)
    (h.2.trans (Smoothing.loopCount_ofDiagram _).symm) rfl⟩

/-- The turnback complex has one summand: in degree `0`, without shift and circle, joining the
bottom points `i`, `i + 1` and the top points `i`, `i + 1`. -/
theorem turnbackComplex_summand (sh : ComplexShape ℤ) (i : ℕ) (h : i + 1 < n) :
    ∃ x : Σ p, ((turnbackComplex ℤ sh i h).X p).ι, (∀ y, y = x) ∧ x.1 = 0 ∧
      (((turnbackComplex ℤ sh i h).X x.1).X x.2).shift = 0 ∧
      (((turnbackComplex ℤ sh i h).X x.1).X x.2).smoothing.loopCount = 0 ∧
      (((turnbackComplex ℤ sh i h).X x.1).X x.2).smoothing.toDiagram.1
          (Sum.inl ⟨i, by omega⟩) = Sum.inl ⟨i + 1, h⟩ ∧
      (((turnbackComplex ℤ sh i h).X x.1).X x.2).smoothing.toDiagram.1
          (Sum.inr ⟨i, by omega⟩) = Sum.inr ⟨i + 1, h⟩ ∧
      ∀ j : Fin n, (j : ℕ) ≠ i → (j : ℕ) ≠ i + 1 →
        (((turnbackComplex ℤ sh i h).X x.1).X x.2).smoothing.toDiagram.1 (Sum.inl j) =
          Sum.inr j := by
  obtain ⟨x, h0, hX, hx⟩ := diagramComplex_summands (R := ℤ) sh
    (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i h))
  have hd : (((turnbackComplex ℤ sh i h).X x.1).X x.2).smoothing.toDiagram =
      TemperleyLiebB.Diagram.cupCap i h :=
    (congrArg (fun Z : ShiftedDotted ℤ (n + n) => Z.smoothing.toDiagram) hX).trans
      (Smoothing.toDiagram_ofDiagram _)
  refine ⟨x, hx, h0, congrArg ShiftedDotted.shift hX, ?_, ?_, ?_, fun j h1 h2 => ?_⟩
  · exact (congrArg (fun Z : ShiftedDotted ℤ (n + n) => Z.smoothing.loopCount) hX).trans
      (Smoothing.loopCount_ofDiagram _)
  all_goals rw [hd]; simp [TemperleyLiebB.Diagram.cupCap, TemperleyLiebB.cupCapPartner]
  simp [h1, h2]

/-! ### Projectors -/

/-- Two tangles alone, stacked, are their stack alone. -/
theorem nonempty_stack_diagramComplex_iso (hc : StepsByOne c) (O : Smoothing (b + d))
    (O' : Smoothing (a + b)) :
    Nonempty (stackComplex hc (diagramComplex R c O) (diagramComplex R c O')
      (boundedAbove_diagramComplex R c O) (boundedAbove_diagramComplex R c O') ≅
        oneSummand c 0 (stackObj (ShiftedDotted.of R O 0) (ShiftedDotted.of R O' 0))) := by
  obtain ⟨e⟩ := nonempty_stack_oneSummand hc 0 0 (ShiftedDotted.of R O 0) (ShiftedDotted.of R O' 0)
  let α : ∀ i, stackFamily (diagramComplex R c O) (diagramComplex R c O') i ≅
      stackFamily (oneSummand c 0 (ShiftedDotted.of R O 0))
        (oneSummand c 0 (ShiftedDotted.of R O' 0)) i := fun
    | ⟨0, _⟩ => diagramIsoOneSummand O
    | ⟨1, _⟩ => diagramIsoOneSummand O'
  exact ⟨boundedAboveMapIso (hF := isSlotAdditive_stackOp) (hc := hc) _ _ α ≪≫ e⟩

/-- Stacked tangles alone are not contractible. -/
theorem not_isContractibleComplex_stack [Nontrivial R] (hc : StepsByOne c) (O : Smoothing (b + d))
    (O' : Smoothing (a + b)) :
    ¬ IsContractibleComplex (stackComplex hc (diagramComplex R c O) (diagramComplex R c O')
      (boundedAbove_diagramComplex R c O) (boundedAbove_diagramComplex R c O')) := by
  rintro ⟨H⟩
  obtain ⟨e⟩ := nonempty_stack_diagramComplex_iso (R := R) hc O O'
  exact not_isContractibleComplex_oneSummand 0 (id_shiftedDotted_ne_zero _)
    ⟨(Homotopy.ofEq (by simp)).trans
      ((((H.compRight e.hom).compLeft e.inv)).trans (Homotopy.ofEq (by simp)))⟩

/-- On at most one strand the identity tangle is a categorified projector. -/
theorem isCategorifiedProjector_id (hc : StepsByOne c) (hn : n ≤ 1) :
    IsCategorifiedProjector (R := ℤ) hc
      (diagramComplex ℤ c (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))) where
  isZero_of_pos p hp := HomologicalComplex.isZero_single_obj_X c 0 _ p hp.ne'
  subsingleton_zero := by
    obtain ⟨x, -, -, hx⟩ := diagramComplex_summands (R := ℤ) c
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
    exact ⟨fun i j => eq_of_heq (Sigma.mk.inj ((hx ⟨0, i⟩).trans (hx ⟨0, j⟩).symm)).2⟩
  exists_identity := by
    obtain ⟨x, h0, hX, hx⟩ := diagramComplex_summands (R := ℤ) c
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
    refine ⟨x, h0, congrArg ShiftedDotted.shift hX, ?_, fun y hy => absurd (hx y) hy⟩
    rw [hX]
    exact isIdentityTangle_id 0
  shift_nonneg _ y := by
    obtain ⟨x, -, hX, hx⟩ := diagramComplex_summands (R := ℤ) c
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
    obtain rfl : y = x := hx y
    exact (congrArg ShiftedDotted.shift hX).ge
  shift_nonpos _ y := by
    obtain ⟨x, -, hX, hx⟩ := diagramComplex_summands (R := ℤ) c
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))
    obtain rfl : y = x := hx y
    exact (congrArg ShiftedDotted.shift hX).le
  cap_contractible i h := absurd h (by omega)
  cup_contractible i h := absurd h (by omega)

/-- On at most one strand the identity tangle is contractible under turnbacks, there being
none. -/
theorem isContractibleUnderTurnbacks_id (hc : StepsByOne c) (hn : n ≤ 1) :
    IsContractibleUnderTurnbacks (R := ℤ) hc
      (diagramComplex ℤ c (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)))
      (boundedAbove_diagramComplex ℤ c _) :=
  ⟨fun i h => absurd h (by omega), fun i h => absurd h (by omega)⟩

/-- On two or more strands the identity tangle alone is no projector: caps do not kill it. -/
theorem not_isCategorifiedProjector_id (hc : StepsByOne c) (hn : 2 ≤ n) :
    ¬ IsCategorifiedProjector (R := ℤ) hc
      (diagramComplex ℤ c (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n))) := fun h =>
  not_isContractibleComplex_stack hc _ _ (h.cap_contractible 0 (by omega))

/-- On two or more strands the identity tangle is not contractible under turnbacks, though it is
idempotent: caps do not kill it. -/
theorem not_isContractibleUnderTurnbacks_id (hc : StepsByOne c) (hn : 2 ≤ n) :
    ¬ IsContractibleUnderTurnbacks (R := ℤ) hc
      (diagramComplex ℤ c (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)))
      (boundedAbove_diagramComplex ℤ c _) := fun h =>
  not_isContractibleComplex_stack hc _ _ (h.1 0 (by omega))

/-- A turnback is not contractible under turnbacks: a cap on it leaves a diagram. -/
theorem not_isContractibleUnderTurnbacks_turnback (hc : StepsByOne c) (i : ℕ) (h : i + 1 < n) :
    ¬ IsContractibleUnderTurnbacks (R := ℤ) hc (turnbackComplex ℤ c i h)
      (boundedAbove_turnbackComplex c i h) := fun hk =>
  not_isContractibleComplex_stack hc _ _ (hk.1 i h)

/-- A projector has a summand, so no zero complex over a nonzero ring is one. -/
theorem not_isCategorifiedProjector_of_isZero [Nontrivial R] (hc : StepsByOne c)
    (C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c)
    (hC : ∀ p, Limits.IsZero (C.X p)) : ¬ IsCategorifiedProjector hc C := fun h => by
  obtain ⟨x, -⟩ := h.exists_identity
  exact not_isZero_of_summand x.2 (hC x.1)

/-- A turnback alone is no projector. -/
theorem not_isCategorifiedProjector_turnback (hc : StepsByOne c) (i : ℕ) (h : i + 1 < n) :
    ¬ IsCategorifiedProjector (R := ℤ) hc (turnbackComplex ℤ c i h) := fun hP => by
  obtain ⟨x, -, -, hid, -⟩ := hP.exists_identity
  obtain ⟨y, -, hY, hy⟩ := diagramComplex_summands (R := ℤ) c
    (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i h))
  obtain rfl : x = y := hy x
  exact not_isIdentityTangle_cupCap (R := ℤ) i h 0 (hY ▸ hid)

/-- An identity tangle in another degree or with another shift is no projector. -/
theorem not_isCategorifiedProjector_shifted (hc : StepsByOne c) (r s : ℤ) (h : r ≠ 0 ∨ s ≠ 0) :
    ¬ IsCategorifiedProjector (R := ℤ) hc
      (oneSummand c r
        (ShiftedDotted.of ℤ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) s)) := fun hP => by
  obtain ⟨⟨p, u⟩, hp, hs, -⟩ := hP.exists_identity
  rcases h with h | h
  · exact h (u.down.symm.trans hp)
  · exact h hs

/-- Degree `0` of a projector is the unshifted identity alone and all other summands are turnbacks
in negative degrees. -/
theorem eq_identity_or_turnback [Nontrivial R] {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hC : IsCategorifiedProjector hc C) (y : Σ p, (C.X p).ι) :
    (y.1 = 0 ∧ ((C.X y.1).X y.2).shift = 0 ∧ IsIdentityTangle ((C.X y.1).X y.2)) ∨
      (y.1 < 0 ∧ HasTurnback ((C.X y.1).X y.2).smoothing.toDiagram) := by
  obtain ⟨⟨p, i⟩, hx0, hxs, hxi, hx⟩ := hC.exists_identity
  obtain rfl : p = 0 := hx0
  by_cases hy : y = ⟨0, i⟩
  · subst hy
    exact Or.inl ⟨rfl, hxs, hxi⟩
  · refine Or.inr ⟨?_, hx y hy⟩
    obtain ⟨q, j⟩ := y
    rcases lt_trichotomy q 0 with hq | rfl | hq
    · exact hq
    · exact absurd (congrArg (Sigma.mk (0 : ℤ)) (hC.subsingleton_zero.elim j i)) hy
    · exact (not_isZero_of_summand j (hC.isZero_of_pos q hq)).elim

/-- A categorified projector is a complex zero in positive degrees with the unshifted identity
once, in degree `0` and alone there, all other summands turning back, contractible under turnbacks,
with shifts of the sign that goes with the direction of its differentials. -/
theorem isCategorifiedProjector_iff {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c} :
    IsCategorifiedProjector hc C ↔
      (∃ hpos : ∀ p : ℤ, 0 < p → Limits.IsZero (C.X p),
        IsContractibleUnderTurnbacks hc C ⟨0, hpos⟩) ∧
      (∃ x : Σ p, (C.X p).ι, x.1 = 0 ∧ ((C.X x.1).X x.2).shift = 0 ∧
        IsIdentityTangle ((C.X x.1).X x.2) ∧
        ∀ y : Σ p, (C.X p).ι, y ≠ x → IsTurnbackTangle ((C.X y.1).X y.2)) ∧
      Subsingleton (C.X 0).ι ∧
      ∀ x : Σ p, (C.X p).ι, (c.Rel 0 (-1) → 0 ≤ ((C.X x.1).X x.2).shift) ∧
        (c.Rel (-1) 0 → ((C.X x.1).X x.2).shift ≤ 0) :=
  ⟨fun h => ⟨⟨h.isZero_of_pos, h.isContractibleUnderTurnbacks⟩, h.exists_identity,
      h.subsingleton_zero, fun x => ⟨fun h' => h.shift_nonneg h' x, fun h' => h.shift_nonpos h' x⟩⟩,
    fun ⟨⟨hpos, hk⟩, hid, hs, hq⟩ => ⟨hpos, hs, hid, fun h' x => (hq x).1 h',
      fun h' x => (hq x).2 h', hk.1, hk.2⟩⟩

/-- A complex with turnbacks beside the identity in degree `0` and shifts of any sign, contractible
under turnbacks, is homotopy equivalent to a categorified projector, for differentials of either
direction. -/
theorem exists_strict {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hpos : ∀ p : ℤ, 0 < p → Limits.IsZero (C.X p))
    (hid : ∃ x : Σ p, (C.X p).ι, x.1 = 0 ∧ ((C.X x.1).X x.2).shift = 0 ∧
      IsIdentityTangle ((C.X x.1).X x.2) ∧
      ∀ y : Σ p, (C.X p).ι, y ≠ x → IsTurnbackTangle ((C.X y.1).X y.2))
    (hk : IsContractibleUnderTurnbacks hc C ⟨0, hpos⟩) :
    ∃ P : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c,
      IsCategorifiedProjector hc P ∧ Nonempty (HomotopyEquiv C P) := by
  rcases hc with rfl | rfl
  · obtain ⟨P, hP, -⟩ := exists_isCategorifiedProjector_cochain R n
    exact ⟨P, hP, hk.nonempty_homotopyEquiv hpos hP.isZero_of_pos
      hP.isContractibleUnderTurnbacks hid hP.exists_identity⟩
  · obtain ⟨P, hP, -⟩ := exists_isCategorifiedProjector_chain R n
    exact ⟨P, hP, hk.nonempty_homotopyEquiv hpos hP.isZero_of_pos
      hP.isContractibleUnderTurnbacks hid hP.exists_identity⟩

/-- On two or more strands a complex with degree `0` as its only degree is no projector. -/
theorem exists_ne_zero [Nontrivial R] {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hC : IsCategorifiedProjector hc C) (hn : 2 ≤ n) : ∃ x : Σ p, (C.X p).ι, x.1 ≠ 0 := by
  by_contra hall
  push Not at hall
  obtain ⟨H⟩ := hC.cap_contractible 0 (by omega)
  obtain ⟨z, -⟩ := hC.exists_identity_zero
  obtain ⟨u, hu, -⟩ := diagramComplex_summands (R := R) c
    (Smoothing.ofDiagram (capDiagram n 0 (by omega)))
  obtain ⟨p, u⟩ := u
  subst hu
  let S := stackComplex hc (diagramComplex R c (Smoothing.ofDiagram (capDiagram n 0 (by omega)))) C
    (boundedAbove_diagramComplex R c _) ⟨0, hC.isZero_of_pos⟩
  have hS : ∀ q : ℤ, q ≠ 0 → Limits.IsZero (S.X q) := fun q hq =>
    haveI : IsEmpty (S.X q).ι := ⟨fun w => by
      obtain ⟨w, hw⟩ := w
      rw [Fin.sum_univ_two] at hw
      obtain ⟨v, hv, -, huniq⟩ := diagramComplex_summands (R := R) c
        (Smoothing.ofDiagram (capDiagram n 0 (by omega : 0 + 1 < n)))
      have h0 : ((w 0).1 : ℤ) = 0 := (congrArg Sigma.fst (huniq ⟨((w 0).1 : ℤ), (w 0).2⟩)).trans hv
      have h1 : ((w 1).1 : ℤ) = 0 := hall ⟨((w 1).1 : ℤ), (w 1).2⟩
      omega⟩
    isZero_mat_of_isEmpty _
  have h : 𝟙 (S.X 0) = 0 := by
    have e := H.comm 0
    rw [HomologicalComplex.id_f] at e
    simp only [HomologicalComplex.zero_f, add_zero, dNext, prevD, AddMonoidHom.mk'_apply] at e
    rw [e]
    rcases hc with rfl | rfl
    · rw [(hS ((ComplexShape.up ℤ).next 0) (by simp)).eq_of_tgt (S.d 0 _) 0,
        (hS ((ComplexShape.up ℤ).prev 0) (by simp)).eq_of_tgt (H.hom 0 _) 0]
      simp
    · rw [(hS ((ComplexShape.down ℤ).next 0) (by simp)).eq_of_tgt (S.d 0 _) 0,
        (hS ((ComplexShape.down ℤ).prev 0) (by simp)).eq_of_tgt (H.hom 0 _) 0]
      simp
  refine (isEmpty_of_isZero ((Limits.IsZero.iff_id_eq_zero _).2 h)).false
    ⟨(fun | ⟨0, _⟩ => ⟨⟨0, not_isZero_of_summand u⟩, u⟩
          | ⟨1, _⟩ => ⟨⟨0, not_isZero_of_summand z⟩, z⟩), ?_⟩
  rw [Fin.sum_univ_two]
  rfl

/-- The shifts grow with differentials that lower the degree: some projector on two strands has a
positive one. -/
theorem exists_shift_pos :
    ∃ P : ChainComplex (Mat_ (ShiftedDotted ℤ (2 + 2))) ℤ,
      IsCategorifiedProjector (Or.inr rfl) P ∧
        ∃ x : Σ p, (P.X p).ι, 0 < ((P.X x.1).X x.2).shift := by
  obtain ⟨P, hP, -, hs⟩ := exists_isCategorifiedProjector_chain ℤ 2
  obtain ⟨x, hx⟩ := exists_ne_zero hP le_rfl
  exact ⟨P, hP, x, hs x hx⟩

/-- They fall with differentials that raise it: some projector on two strands has a negative
one. -/
theorem exists_shift_neg :
    ∃ P : CochainComplex (Mat_ (ShiftedDotted ℤ (2 + 2))) ℤ,
      IsCategorifiedProjector (Or.inl rfl) P ∧
        ∃ x : Σ p, (P.X p).ι, ((P.X x.1).X x.2).shift < 0 := by
  obtain ⟨P, hP, -, hs⟩ := exists_isCategorifiedProjector_cochain ℤ 2
  obtain ⟨x, hx⟩ := exists_ne_zero hP le_rfl
  exact ⟨P, hP, x, hs x hx⟩

/-- A projector is idempotent, as the source derives from its axioms. -/
theorem idempotent_of_isCategorifiedProjector {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hC : IsCategorifiedProjector hc C) :
    Nonempty (HomotopyEquiv (stackComplex hc C C hC.boundedAbove hC.boundedAbove) C) :=
  hC.idempotent

/-- The identity is the only summand of a projector without a turnback. -/
theorem existsUnique_identity {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hC : IsCategorifiedProjector hc C) :
    ∃! x : Σ p, (C.X p).ι, IsIdentityTangle ((C.X x.1).X x.2) := by
  obtain ⟨x, -, -, hxi, hx⟩ := hC.exists_identity
  refine ⟨x, hxi, fun y hy => ?_⟩
  by_contra hne
  exact (hasTurnback_iff _).1 (hx y hne) hy.1

/-- Caps and cups kill a projector exactly as far as the turnbacks of the sources do: a turnback
above or below makes it contractible. -/
theorem turnbackComplex_contractible {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hC : IsCategorifiedProjector hc C) (i : ℕ) (h : i + 1 < n) :
    IsContractibleComplex (stackComplex hc (turnbackComplex R c i h) C
        (boundedAbove_turnbackComplex c i h) hC.boundedAbove) ∧
      IsContractibleComplex (stackComplex hc C (turnbackComplex R c i h) hC.boundedAbove
        (boundedAbove_turnbackComplex c i h)) :=
  hC.turnback_contractible i h

/-- The degree `0` term of a projector is isomorphic to the unshifted identity tangle, as one
summand. -/
theorem nonempty_iso_identity_zero {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hC : IsCategorifiedProjector hc C) :
    Nonempty (C.X 0 ≅ (Mat_.embedding (ShiftedDotted R (n + n))).obj
      (ShiftedDotted.of R (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) 0)) := by
  obtain ⟨z, hs, hz, -⟩ := hC.exists_identity_zero
  obtain ⟨e⟩ := nonempty_iso_id hz hs
  have := hC.subsingleton_zero
  exact ⟨{ hom := fun x _ => eqToHom (congrArg (C.X 0).X (Subsingleton.elim x z)) ≫ e.hom
           inv := fun _ y => e.inv ≫ eqToHom (congrArg (C.X 0).X (Subsingleton.elim z y))
           hom_inv_id := by
             funext x y
             obtain rfl : x = z := Subsingleton.elim x z
             obtain rfl : y = x := Subsingleton.elim y x
             change ∑ w : PUnit, _ = _
             simp
             exact (congrArg (· ≫ _) (Category.id_comp e.hom)).trans
               ((congrArg (e.hom ≫ ·) (Category.comp_id e.inv)).trans e.hom_inv_id)
           inv_hom_id := by
             funext x y
             obtain rfl : x = y := Subsingleton.elim (α := PUnit) x y
             refine ((Fintype.sum_subsingleton (fun w : (C.X 0).ι =>
               (e.inv ≫ eqToHom (congrArg (C.X 0).X (Subsingleton.elim z w))) ≫
                 eqToHom (congrArg (C.X 0).X (Subsingleton.elim w z)) ≫ e.hom) z).trans ?_)
             simp
             rfl }⟩

/-- Two projectors are homotopy equivalent. -/
theorem homotopyEquiv_of_isCategorifiedProjector {hc : StepsByOne c}
    {C C' : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hC : IsCategorifiedProjector hc C) (hC' : IsCategorifiedProjector hc C') :
    Nonempty (HomotopyEquiv C C') :=
  hC.nonempty_homotopyEquiv hC'

/-- A complex contractible under turnbacks is killed by every `e_i` on either side. -/
theorem turnbackComplex_kills {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c} {hb : boundedAbove C}
    (hk : IsContractibleUnderTurnbacks hc C hb) (i : ℕ) (h : i + 1 < n) :
    IsContractibleComplex (stackComplex hc (turnbackComplex R c i h) C
        (boundedAbove_turnbackComplex c i h) hb) ∧
      IsContractibleComplex (stackComplex hc C (turnbackComplex R c i h) hb
        (boundedAbove_turnbackComplex c i h)) :=
  hk.turnback_contractible i h

/-- Conversely, a complex killed by every `e_i` on either side is contractible under turnbacks:
a cap is a retract of the cap on `e_i`, and a cup of `e_i` on the cup. -/
theorem isContractibleUnderTurnbacks_iff_kills {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c} {hb : boundedAbove C} :
    IsContractibleUnderTurnbacks hc C hb ↔ ∀ (i : ℕ) (h : i + 1 < n),
      IsContractibleComplex (stackComplex hc (turnbackComplex R c i h) C
          (boundedAbove_turnbackComplex c i h) hb) ∧
        IsContractibleComplex (stackComplex hc C (turnbackComplex R c i h) hb
          (boundedAbove_turnbackComplex c i h)) :=
  isContractibleUnderTurnbacks_iff

/-- The zero complex is contractible under turnbacks. -/
theorem isContractibleUnderTurnbacks_of_isZero {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c} (hC : ∀ p, Limits.IsZero (C.X p))
    (hb : boundedAbove C) : IsContractibleUnderTurnbacks hc C hb :=
  ⟨fun i h => ⟨Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun q =>
      haveI : IsEmpty ((stackComplex hc (diagramComplex R c
          (Smoothing.ofDiagram (capDiagram n i h))) C
          (boundedAbove_diagramComplex R c _) hb).X q).ι :=
        ⟨fun w => (w.1 1).1.2 (hC _)⟩
      (isZero_mat_of_isEmpty _).eq_of_src _ _)⟩,
    fun i h => ⟨Homotopy.ofEq (HomologicalComplex.hom_ext _ _ fun q =>
      haveI : IsEmpty ((stackComplex hc C (diagramComplex R c
          (Smoothing.ofDiagram (cupDiagram n i h))) hb
          (boundedAbove_diagramComplex R c _)).X q).ι :=
        ⟨fun w => (w.1 0).1.2 (hC _)⟩
      (isZero_mat_of_isEmpty _).eq_of_src _ _)⟩⟩

/-- A turnback of any shift, with or without circles, has a turnback. -/
theorem isTurnbackTangle_cupCap (i : ℕ) (h : i + 1 < n) (s : ℤ) :
    IsTurnbackTangle (ShiftedDotted.of R (Smoothing.ofDiagram
      (TemperleyLiebB.Diagram.cupCap i h)) s) :=
  Or.inl ⟨⟨i, by omega⟩, ⟨i + 1, h⟩, by
    rw [ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram]
    simp [TemperleyLiebB.Diagram.cupCap, TemperleyLiebB.cupCapPartner]⟩

/-- A cup alone has a turnback, though no two of its bottom points are joined. -/
theorem isTurnbackTangle_cup :
    IsTurnbackTangle (m := 0) (n := 2) (ShiftedDotted.of R (Smoothing.ofDiagram
      (TemperleyLiebB.Diagram.capAt 0 (le_refl 0) : TemperleyLiebB.Diagram 2 0).flip) 0) :=
  Or.inr ⟨0, 1, by
    rw [ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram]
    decide⟩

/-- A cap alone has a turnback, though there are no top points. -/
theorem isTurnbackTangle_cap :
    IsTurnbackTangle (m := 2) (n := 0) (ShiftedDotted.of R (Smoothing.ofDiagram
      (TemperleyLiebB.Diagram.capAt 0 (le_refl 0) : TemperleyLiebB.Diagram 2 0)) 0) :=
  Or.inl ⟨0, 1, by
    rw [ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram]
    decide⟩

/-- The identity tangle has no turnback, and neither has the identity with circles: these are all
smoothings without one. -/
theorem isTurnbackTangle_iff (X : ShiftedDotted R (n + n)) :
    IsTurnbackTangle X ↔ X.smoothing.toDiagram ≠ TemperleyLiebB.Diagram.id n :=
  hasTurnback_iff _

/-- An identity tangle has no turnback. -/
theorem not_isTurnbackTangle_of_isIdentityTangle {X : ShiftedDotted R (n + n)}
    (h : IsIdentityTangle X) : ¬ IsTurnbackTangle X := fun hX =>
  (isTurnbackTangle_iff X).1 hX h.1

/-- A complex with the identity once, unshifted, in degree `0`, and all else turning back is
contractible under turnbacks exactly when it is homotopy equivalent to a universal projector. -/
theorem isContractibleUnderTurnbacks_iff_homotopyEquiv {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hpos : ∀ p : ℤ, 0 < p → Limits.IsZero (C.X p))
    (hid : ∃ x : Σ p, (C.X p).ι, x.1 = 0 ∧ ((C.X x.1).X x.2).shift = 0 ∧
      IsIdentityTangle ((C.X x.1).X x.2) ∧
      ∀ y : Σ p, (C.X p).ι, y ≠ x → IsTurnbackTangle ((C.X y.1).X y.2)) :
    IsContractibleUnderTurnbacks hc C ⟨0, hpos⟩ ↔
      ∃ P : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c,
        IsCategorifiedProjector hc P ∧ Nonempty (HomotopyEquiv C P) := by
  refine ⟨exists_strict hpos hid, ?_⟩
  rintro ⟨P, hP, ⟨e⟩⟩
  refine ⟨fun i h => ?_, fun i h => ?_⟩
  · obtain ⟨E⟩ := nonempty_homotopyEquiv_stackComplex (hc := hc)
      (hX := boundedAbove_diagramComplex R _ _) (hY := hP.boundedAbove)
      (boundedAbove_diagramComplex R _ (Smoothing.ofDiagram (capDiagram n i h))) ⟨0, hpos⟩
      ⟨HomotopyEquiv.refl _⟩ ⟨e.symm⟩
    obtain ⟨H⟩ := hP.cap_contractible i h
    exact ((HomologicalComplex.IsContractibleOn.of_homotopy H Set.univ).of_homotopyEquiv
      E).nonempty_homotopy
  · exact cup_contractible_of_homotopyEquiv _ ⟨0, hpos⟩ hP.boundedAbove ⟨e.symm⟩ _
      (hP.cup_contractible i h)

/-- A complex with the identity once, unshifted, in degree `0`, and all else turning back is
idempotent when turnbacks make it contractible: stacked on itself it is homotopy equivalent to
itself. -/
theorem idempotent_of_isContractibleUnderTurnbacks {hc : StepsByOne c}
    {C : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
    (hpos : ∀ p : ℤ, 0 < p → Limits.IsZero (C.X p))
    (hid : ∃ x : Σ p, (C.X p).ι, x.1 = 0 ∧ ((C.X x.1).X x.2).shift = 0 ∧
      IsIdentityTangle ((C.X x.1).X x.2) ∧
      ∀ y : Σ p, (C.X p).ι, y ≠ x → IsTurnbackTangle ((C.X y.1).X y.2))
    (h : IsContractibleUnderTurnbacks hc C ⟨0, hpos⟩) (hb : boundedAbove C) :
    Nonempty (HomotopyEquiv (stackComplex hc C C hb hb) C) := by
  obtain ⟨⟨p, z⟩, hp, hz⟩ := hid
  subst hp
  exact nonempty_homotopyEquiv_stack_of_cup hc hb h.2 hb hpos ⟨z, hz⟩

/-- A complex that turnbacks make contractible absorbs braids: stacked with any word in the
crossings of both kinds, on either side, it is homotopy equivalent to itself. -/
theorem stack_signedWord_of_isContractibleUnderTurnbacks [Nontrivial R]
    {C : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ} {hb : boundedAbove C}
    (h : IsContractibleUnderTurnbacks (Or.inl rfl) C hb) (w : List (Fin (n - 1) × Bool)) :
    Nonempty (HomotopyEquiv (stackComplex (Or.inl rfl) C (signedWord R w).1 hb
        (signedWord R w).2) C) ∧
      Nonempty (HomotopyEquiv (stackComplex (Or.inl rfl) (signedWord R w).1 C (signedWord R w).2
        hb) C) :=
  Checks.ProjectorBraids.nonempty_homotopyEquiv_stack h w

/-! ### Complexes equivalent to a projector that are none -/

/-- A projector on two strands with a cancelling pair of turnbacks of shift `s` beside it, in the
degrees `a` and `a - 1`: it is contractible under turnbacks, and its one summand that does not turn
back is the unshifted identity in degree `0`. -/
theorem exists_projector_beside_turnbacks (a s : ℤ) (ha : a ≤ 0) :
    ∃ (C : ChainComplex (Mat_ (ShiftedDotted ℤ (2 + 2))) ℤ)
      (hpos : ∀ p : ℤ, 0 < p → Limits.IsZero (C.X p)),
      (∃ x : Σ p, (C.X p).ι, x.1 = 0 ∧ ((C.X x.1).X x.2).shift = 0 ∧
        IsIdentityTangle ((C.X x.1).X x.2) ∧
        ∀ y : Σ p, (C.X p).ι, y ≠ x → IsTurnbackTangle ((C.X y.1).X y.2)) ∧
      IsContractibleUnderTurnbacks (Or.inr rfl) C ⟨0, hpos⟩ ∧
      (∀ x : Σ p, (C.X p).ι, ((C.X x.1).X x.2).shift = s ∨ 0 ≤ ((C.X x.1).X x.2).shift) ∧
      (∃ x : Σ p, (C.X p).ι, ((C.X x.1).X x.2).shift = s) ∧
      (Subsingleton (C.X 0).ι ↔ a ≠ 0) := by
  classical
  obtain ⟨P, hP, -, -⟩ := exists_isCategorifiedProjector_chain ℤ 2
  let X : ShiftedDotted ℤ (2 + 2) :=
    ShiftedDotted.of ℤ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap 0 (by decide))) s
  let E := (Mat_.embedding (ShiftedDotted ℤ (2 + 2))).obj X
  have hE : 𝟙 E ≠ 0 := fun h => id_shiftedDotted_ne_zero X
    ((Mat_.embedding _).map_injective ((CategoryTheory.Functor.map_id _ _).trans (h.trans
      (Functor.map_zero _ _ _).symm)))
  have hrel : (ComplexShape.down ℤ).Rel a (a - 1) := by simp
  let B : ChainComplex (Mat_ (ShiftedDotted ℤ (2 + 2))) ℤ := HomologicalComplex.double (𝟙 E) hrel
  obtain ⟨H⟩ := (isContractibleComplex_double_id hrel (by omega) E hE).1
  have hB : ∀ y : Σ p, (B.X p).ι,
      y.1 ≤ a ∧ IsTurnbackTangle ((B.X y.1).X y.2) ∧ ((B.X y.1).X y.2).shift = s := by
    rintro ⟨p, j⟩
    have key : ∀ {M : Mat_ (ShiftedDotted ℤ (2 + 2))}, M = E → ∀ j : M.ι, M.X j = X := by
      rintro M rfl j
      rfl
    dsimp only
    have hp : p = a ∨ p = a - 1 := by
      by_contra hp
      exact (isEmpty_of_isZero (HomologicalComplex.isZero_double_X _ hrel p
        (fun e => hp (Or.inl e)) (fun e => hp (Or.inr e)))).false j
    have hX : (B.X p).X j = X := by
      rcases hp with rfl | rfl
      · exact key (if_pos rfl) j
      · exact key ((if_neg (by omega)).trans (if_pos rfl)) j
    rw [hX]
    exact ⟨by omega, isTurnbackTangle_cupCap 0 (by decide) s, rfl⟩
  let t : TwistedSum.Twist P B := ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ => by simp⟩
  let C := TwistedSum.twistedSum t
  let π : C ⟶ P :=
    { f := fun i => fun x y => Sum.rec
        (motive := fun x => (TwistedSum.sumObj (P.X i) (B.X i)).X x ⟶ (P.X i).X y)
        (fun x => (𝟙 (P.X i) : Mat_.Hom _ _) x y) (fun _ => 0) x
      comm' := fun i j _ => by
        ext x y
        change ∑ w : (P.X i).ι, _ = ∑ w : (P.X j).ι ⊕ (B.X j).ι, _
        rw [Fintype.sum_sum_type]
        rcases x with x | x
        · refine ((congrFun (congrFun (Category.id_comp (P.d i j)) x) y).trans
            (congrFun (congrFun (Category.comp_id (P.d i j)) x) y).symm).trans ?_
          exact ((add_zero _).symm.trans (congrArg (_ + ·)
            (Finset.sum_eq_zero fun w _ => Limits.comp_zero).symm))
        · exact (Finset.sum_eq_zero fun w _ => Limits.zero_comp).trans
            ((add_zero _).symm.trans (congrArg₂ (· + ·)
              (Finset.sum_eq_zero fun w _ => Limits.zero_comp).symm
              (Finset.sum_eq_zero fun w _ => Limits.comp_zero).symm)) }
  have h₁ : TwistedSum.incl t ≫ π = 𝟙 P := by
    ext i x y
    change ∑ w : (P.X i).ι ⊕ (B.X i).ι, _ = _
    rw [Fintype.sum_sum_type]
    exact (congrArg₂ (· + ·) (congrFun (congrFun (Category.id_comp (𝟙 (P.X i))) x) y)
      (Finset.sum_eq_zero fun w _ => Limits.zero_comp)).trans (add_zero _)
  have h₂ : ∀ i, (π ≫ TwistedSum.incl t).f i =
      TwistedSum.triHom (𝟙 (P.X i)) 0 (0 : B.X i ⟶ B.X i) := by
    intro i
    ext x y
    change ∑ w : (P.X i).ι, _ = _
    rcases x with x | x <;> rcases y with y | y
    · exact congrFun (congrFun (Category.id_comp (𝟙 (P.X i))) x) y
    all_goals refine Finset.sum_eq_zero fun w _ => ?_
    · show _ ≫ (0 : _ ⟶ _) = _
      exact Limits.comp_zero
    all_goals
      show (0 : _ ⟶ _) ≫ _ = _
      exact Limits.zero_comp
  let K : Homotopy (π ≫ TwistedSum.incl t) (𝟙 C) :=
    { hom := fun i j => TwistedSum.triHom 0 0 (H.symm.hom i j)
      zero := fun i j h => by rw [H.symm.zero i j h]; exact TwistedSum.triHom_zero
      comm := fun i => by
        have e : (0 : B.X i ⟶ B.X i) ≫ (0 : B.X i ⟶ B.X i) =
            dNext i H.symm.hom + prevD i H.symm.hom + 𝟙 (B.X i) := by
          rw [Limits.comp_zero]
          exact H.symm.comm i
        have := TwistedSum.triHom_homotopy (a := 𝟙 (P.X i)) (a' := 𝟙 (P.X i))
          (b := (0 : B.X i ⟶ P.X i)) (b' := (0 : B.X i ⟶ P.X i))
          (d₁ := P.d i ((ComplexShape.down ℤ).next i)) (θ₁ := 0)
          (e₁ := B.d i ((ComplexShape.down ℤ).next i)) (h₁ := 0) (k₁ := 0)
          (l₁ := H.symm.hom ((ComplexShape.down ℤ).next i) i) (h₂ := 0) (k₂ := 0)
          (l₂ := H.symm.hom i ((ComplexShape.down ℤ).prev i))
          (d₂ := P.d ((ComplexShape.down ℤ).prev i) i) (θ₂ := 0)
          (e₂ := B.d ((ComplexShape.down ℤ).prev i) i) (by simp) (by simp) e
        rw [TwistedSum.triHom_comp] at this
        refine (h₂ i).trans (Eq.trans ?_ this)
        exact TwistedSum.triHom_congr (by simp) (by simp) (by simp) }
  let e : HomotopyEquiv C P := ⟨π, TwistedSum.incl t, K, Homotopy.ofEq h₁⟩
  have hpos : ∀ p : ℤ, 0 < p → Limits.IsZero (C.X p) := fun p hp => by
    have : IsEmpty (C.X p).ι := ⟨fun
      | Sum.inl x => (isEmpty_of_isZero (hP.isZero_of_pos p hp)).false x
      | Sum.inr y => by have := (hB ⟨p, y⟩).1; dsimp only at this; omega⟩
    exact isZero_mat_of_isEmpty _
  have hne : Nonempty (B.X a).ι := by
    rw [show B.X a = E from if_pos rfl]
    exact ⟨PUnit.unit⟩
  obtain ⟨j⟩ := hne
  refine ⟨C, hpos, ?_, ⟨fun i h => ?_, fun i h => ?_⟩, ?_, ⟨⟨a, Sum.inr j⟩, (hB ⟨a, j⟩).2.2⟩,
    fun hs h => ?_, fun h => ?_⟩
  · obtain ⟨⟨p, z⟩, hp, hs, hz, hy⟩ := hP.exists_identity
    refine ⟨⟨p, Sum.inl z⟩, hp, hs, hz, ?_⟩
    rintro ⟨q, w | w⟩ hne
    · exact hy ⟨q, w⟩ fun e => hne (by cases e; rfl)
    · exact (hB ⟨q, w⟩).2.1
  · obtain ⟨E'⟩ := nonempty_homotopyEquiv_stackComplex (hc := Or.inr rfl)
      (hX := boundedAbove_diagramComplex ℤ _ _) (hY := hP.boundedAbove)
      (boundedAbove_diagramComplex ℤ _ (Smoothing.ofDiagram (capDiagram 2 i h))) ⟨0, hpos⟩
      ⟨HomotopyEquiv.refl _⟩ ⟨e.symm⟩
    obtain ⟨H'⟩ := hP.cap_contractible i h
    exact ((HomologicalComplex.IsContractibleOn.of_homotopy H' Set.univ).of_homotopyEquiv
      E').nonempty_homotopy
  · exact cup_contractible_of_homotopyEquiv _ ⟨0, hpos⟩ hP.boundedAbove ⟨e.symm⟩ _
      (hP.cup_contractible i h)
  · rintro ⟨p, x | y⟩
    · exact Or.inr (hP.shift_nonneg (by simp) ⟨p, x⟩)
    · exact Or.inl (hB ⟨p, y⟩).2.2
  · subst h
    obtain ⟨z, -⟩ := hP.exists_identity_zero
    exact Sum.inl_ne_inr (hs.elim (Sum.inl z : (P.X 0).ι ⊕ (B.X 0).ι) (Sum.inr j))
  · have := hP.subsingleton_zero
    have : IsEmpty (B.X 0).ι := ⟨fun y => h (ha.antisymm (hB ⟨0, y⟩).1)⟩
    exact (Equiv.sumEmpty (P.X 0).ι (B.X 0).ι).subsingleton

/-- A projector on two strands with a cancelling pair of turnbacks of negative shift beside it is no
categorified projector, as degree `0` has a second summand and this one a negative shift.  It is
contractible under turnbacks all the same, and its one summand that does not turn back is the
unshifted identity in degree `0`. -/
theorem exists_isContractibleUnderTurnbacks_not_isCategorifiedProjector :
    ∃ (C : ChainComplex (Mat_ (ShiftedDotted ℤ (2 + 2))) ℤ)
      (hpos : ∀ p : ℤ, 0 < p → Limits.IsZero (C.X p)),
      (∃ x : Σ p, (C.X p).ι, x.1 = 0 ∧ ((C.X x.1).X x.2).shift = 0 ∧
        IsIdentityTangle ((C.X x.1).X x.2) ∧
        ∀ y : Σ p, (C.X p).ι, y ≠ x → IsTurnbackTangle ((C.X y.1).X y.2)) ∧
      IsContractibleUnderTurnbacks (Or.inr rfl) C ⟨0, hpos⟩ ∧
      ¬ IsCategorifiedProjector (Or.inr rfl) C ∧ ¬ Subsingleton (C.X 0).ι ∧
      ∃ x : Σ p, (C.X p).ι, ((C.X x.1).X x.2).shift < 0 := by
  obtain ⟨C, hpos, hx, hC, -, ⟨x, hx'⟩, hs⟩ := exists_projector_beside_turnbacks 0 (-1) le_rfl
  exact ⟨C, hpos, hx, hC, fun h => hs.1 h.subsingleton_zero rfl, fun h => hs.1 h rfl, x,
    hx'.trans_lt (by decide)⟩

/-- The bound on the shifts is no consequence of the other conditions: with a cancelling pair of
turnbacks of negative shift in the degrees `-1` and `-2` all others hold. -/
theorem exists_not_isCategorifiedProjector_of_shift :
    ∃ (C : ChainComplex (Mat_ (ShiftedDotted ℤ (2 + 2))) ℤ)
      (hpos : ∀ p : ℤ, 0 < p → Limits.IsZero (C.X p)), Subsingleton (C.X 0).ι ∧
      (∃ x : Σ p, (C.X p).ι, x.1 = 0 ∧ ((C.X x.1).X x.2).shift = 0 ∧
        IsIdentityTangle ((C.X x.1).X x.2) ∧
        ∀ y : Σ p, (C.X p).ι, y ≠ x → IsTurnbackTangle ((C.X y.1).X y.2)) ∧
      IsContractibleUnderTurnbacks (Or.inr rfl) C ⟨0, hpos⟩ ∧
      ¬ IsCategorifiedProjector (Or.inr rfl) C := by
  obtain ⟨C, hpos, hx, hC, -, ⟨x, hx'⟩, hs⟩ :=
    exists_projector_beside_turnbacks (-1) (-1) (by decide)
  exact ⟨C, hpos, hs.2 (by decide), hx, hC, fun h => absurd (h.shift_nonneg (by simp) x)
    (hx'.trans_lt (by decide)).not_ge⟩

/-- That there is one summand in degree `0` is no consequence of the other conditions: with a
cancelling pair of turnbacks of positive shift in the degrees `0` and `-1` all others hold. -/
theorem exists_not_isCategorifiedProjector_of_summand :
    ∃ (C : ChainComplex (Mat_ (ShiftedDotted ℤ (2 + 2))) ℤ)
      (hpos : ∀ p : ℤ, 0 < p → Limits.IsZero (C.X p)),
      (∀ x : Σ p, (C.X p).ι, 0 ≤ ((C.X x.1).X x.2).shift) ∧
      (∃ x : Σ p, (C.X p).ι, x.1 = 0 ∧ ((C.X x.1).X x.2).shift = 0 ∧
        IsIdentityTangle ((C.X x.1).X x.2) ∧
        ∀ y : Σ p, (C.X p).ι, y ≠ x → IsTurnbackTangle ((C.X y.1).X y.2)) ∧
      IsContractibleUnderTurnbacks (Or.inr rfl) C ⟨0, hpos⟩ ∧
      ¬ IsCategorifiedProjector (Or.inr rfl) C := by
  obtain ⟨C, hpos, hx, hC, h, -, hs⟩ := exists_projector_beside_turnbacks 0 1 le_rfl
  exact ⟨C, hpos, fun x => (h x).elim (fun e => e ▸ zero_le_one) id, hx, hC,
    fun h => hs.1 h.subsingleton_zero rfl⟩

/-! ### The relations of the Temperley–Lieb algebra for turnbacks -/

/-- A complex of one summand, moved. -/
noncomputable def oneSummandHom {X Y : ShiftedDotted R a} (f : X ⟶ Y) :
    oneSummand c 0 X ⟶ oneSummand c 0 Y where
  f _ := fun _ _ => f
  comm' _ _ _ := Limits.comp_zero.trans Limits.zero_comp.symm

/-- Moving a complex of one summand respects composition. -/
theorem oneSummandHom_comp {X Y Z : ShiftedDotted R a} (f : X ⟶ Y) (g : Y ⟶ Z) :
    oneSummandHom (c := c) f ≫ oneSummandHom g = oneSummandHom (f ≫ g) := by
  ext i u w
  exact Fintype.sum_subsingleton (fun _ : PLift (i = 0) => f ≫ g) u

/-- Moving by an identity is the identity. -/
theorem oneSummandHom_id (X : ShiftedDotted R a) : oneSummandHom (c := c) (𝟙 X) = 𝟙 _ := by
  ext i u w
  obtain rfl : u = w := Subsingleton.elim (α := PLift (i = 0)) _ _
  exact (Mat_.id_apply_self ((oneSummand c 0 X).X i) u).symm

/-- A turnback with a shift is one tangle in degree `0`. -/
noncomputable def shiftedTurnback (sh : ComplexShape ℤ) (i : ℕ) (h : i + 1 < n) (t : ℤ) :
    HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) sh :=
  oneSummand sh 0
    (ShiftedDotted.of R (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i h)) t)

/-- Stacks of one-summand complexes, up to isomorphism of the factors. -/
theorem nonempty_stack_iso_oneSummand (hc : StepsByOne c)
    {K : HomologicalComplex (Mat_ (ShiftedDotted R (b + d))) c}
    {L : HomologicalComplex (Mat_ (ShiftedDotted R (a + b))) c} (hK : boundedAbove K)
    (hL : boundedAbove L) {X : ShiftedDotted R (b + d)} {Y : ShiftedDotted R (a + b)}
    (eK : K ≅ oneSummand c 0 X) (eL : L ≅ oneSummand c 0 Y) :
    Nonempty (stackComplex hc K L hK hL ≅ oneSummand c 0 (stackObj X Y)) := by
  obtain ⟨e⟩ := nonempty_stack_oneSummand hc 0 0 X Y
  let α : ∀ i, stackFamily K L i ≅ stackFamily (oneSummand c 0 X) (oneSummand c 0 Y) i := fun
    | ⟨0, _⟩ => eK
    | ⟨1, _⟩ => eL
  exact ⟨boundedAboveMapIso (hF := isSlotAdditive_stackOp) (hc := hc) _ _ α ≪≫ e⟩

/-- The diagrams of a word of three generators. -/
theorem toDiagram_stack_three (i j k : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) (hk : k + 1 < n) :
    let e : ∀ u : ℕ, u + 1 < n → ShiftedDotted R (n + n) := fun u hu =>
      ShiftedDotted.of R (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap u hu)) 0
    let Z := stackObj (e i hi) (stackObj (e j hj) (e k hk))
    let D := TemperleyLiebB.Diagram.cupCap (n := n)
    Z.smoothing.toDiagram = ((D k hk).comp (D j hj)).comp (D i hi) ∧
      Z.smoothing.loopCount =
        (D k hk).loops (D j hj) + ((D k hk).comp (D j hj)).loops (D i hi) ∧
      Z.shift = 0 := by
  simp [toDiagram_stackObj, loopCount_stackObj, shift_stackObj, ShiftedDotted.smoothing_of,
    ShiftedDotted.shift_of, Smoothing.toDiagram_ofDiagram, Smoothing.loopCount_ofDiagram]

/-- `eᵢ eᵢ±₁ eᵢ = eᵢ` among the generator diagrams, without a circle. -/
theorem cupCap_braid (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) (hij : i + 1 = j ∨ j + 1 = i) :
    let D := TemperleyLiebB.Diagram.cupCap (n := n)
    ((D i hi).comp (D j hj)).comp (D i hi) = D i hi ∧
      (D i hi).loops (D j hj) + ((D i hi).comp (D j hj)).loops (D i hi) = 0 := by
  have hu := TemperleyLiebB.isPairing_cupCapPartner i hi
  have hv := TemperleyLiebB.isPairing_cupCapPartner j hj
  have cu := TemperleyLiebB.isCupCapAt_cupCapPartner i hi
  have cv := TemperleyLiebB.isCupCapAt_cupCapPartner j hj
  have B : (TemperleyLiebB.stack (TemperleyLiebB.cupCapPartner i hi)
        (TemperleyLiebB.cupCapPartner j hj)).2 = 0 ∧
      TemperleyLiebB.stack (TemperleyLiebB.stack (TemperleyLiebB.cupCapPartner i hi)
        (TemperleyLiebB.cupCapPartner j hj)).1 (TemperleyLiebB.cupCapPartner i hi) =
        (TemperleyLiebB.cupCapPartner i hi, 0) := by
    rcases hij with rfl | rfl
    · exact (TemperleyLiebB.stack_cupCap_braid_general hv hu cv cu).2
    · exact (TemperleyLiebB.stack_cupCap_braid_general hu hv cu cv).1
  exact ⟨TemperleyLiebB.Diagram.ext (congrArg Prod.fst B.2),
    (congrArg₂ (· + ·) B.1 (congrArg Prod.snd B.2)).trans rfl⟩

/-- `eᵢ eⱼ = eⱼ eᵢ` for far places among the generator diagrams. -/
theorem cupCap_far (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) (hij : i + 1 < j) :
    let D := TemperleyLiebB.Diagram.cupCap (n := n)
    (D j hj).comp (D i hi) = (D i hi).comp (D j hj) ∧
      (D j hj).loops (D i hi) = (D i hi).loops (D j hj) := by
  obtain ⟨b, rfl⟩ : ∃ b, n = j + 1 + 1 + b := ⟨n - (j + 1 + 1), by omega⟩
  have hf := TemperleyLiebB.isPairing_cupCapPartner (n := j) i hij
  have h1 := TemperleyLiebB.isPairing_idPartner 1
  have hIb := TemperleyLiebB.isPairing_idPartner b
  have hw := TemperleyLiebB.isPairing_cupCapPartner (n := j + 1 + 1) j (by omega)
  have hU :=
    TemperleyLiebB.isPairing_tensorPartner (TemperleyLiebB.isPairing_tensorPartner hf h1) h1
  obtain ⟨c1, c2⟩ := TemperleyLiebB.stack_cupCap_comm hf hw
    (TemperleyLiebB.isCupCapAt_cupCapPartner j (by omega))
  have eU : TemperleyLiebB.cupCapPartner i hi = TemperleyLiebB.tensorPartner
      (TemperleyLiebB.tensorPartner (TemperleyLiebB.tensorPartner
        (TemperleyLiebB.cupCapPartner i hij) (TemperleyLiebB.idPartner 1))
        (TemperleyLiebB.idPartner 1)) (TemperleyLiebB.idPartner b) :=
    TemperleyLiebB.IsCupCapAt.eq (TemperleyLiebB.isPairing_cupCapPartner i hi)
      (TemperleyLiebB.isPairing_tensorPartner hU hIb) (TemperleyLiebB.isCupCapAt_cupCapPartner i hi)
      ((((TemperleyLiebB.isCupCapAt_cupCapPartner i hij).tensorPartner_idPartner
        1).tensorPartner_idPartner 1).tensorPartner_idPartner b)
  have eV : TemperleyLiebB.cupCapPartner j hj = TemperleyLiebB.tensorPartner
      (TemperleyLiebB.cupCapPartner (n := j + 1 + 1) j (by omega)) (TemperleyLiebB.idPartner b) :=
    TemperleyLiebB.IsCupCapAt.eq (TemperleyLiebB.isPairing_cupCapPartner j hj)
      (TemperleyLiebB.isPairing_tensorPartner hw hIb) (TemperleyLiebB.isCupCapAt_cupCapPartner j hj)
      ((TemperleyLiebB.isCupCapAt_cupCapPartner j (by omega)).tensorPartner_idPartner b)
  obtain ⟨a1, a2⟩ := TemperleyLiebB.stack_tensorPartner hU hw hIb hIb
  obtain ⟨b1, b2⟩ := TemperleyLiebB.stack_tensorPartner hw hU hIb hIb
  rw [c1] at a1 a2
  rw [c2] at b1 b2
  have e : TemperleyLiebB.stack (TemperleyLiebB.cupCapPartner j hj)
      (TemperleyLiebB.cupCapPartner i hi) = TemperleyLiebB.stack
      (TemperleyLiebB.cupCapPartner i hi) (TemperleyLiebB.cupCapPartner j hj) := by
    rw [eU, eV]
    exact Prod.ext (b2.trans a2.symm) (b1.trans a1.symm)
  exact ⟨TemperleyLiebB.Diagram.ext (congrArg Prod.fst e), congrArg Prod.snd e⟩

/-- **`eᵢ eᵢ±₁ eᵢ ≅ eᵢ`**, on any number of strands. -/
theorem turnbackComplex_braid_relation (hc : StepsByOne c) (i j : ℕ) (hi : i + 1 < n)
    (hj : j + 1 < n) (hij : i + 1 = j ∨ j + 1 = i) :
    Nonempty (stackComplex hc (turnbackComplex R (n := n) c i hi)
        (stackComplex hc (turnbackComplex R (n := n) c j hj) (turnbackComplex R (n := n) c i hi)
          (boundedAbove_turnbackComplex c _ _) (boundedAbove_turnbackComplex c _ _))
        (boundedAbove_turnbackComplex c _ _) (boundedAbove_stackComplex _ _ _) ≅
      turnbackComplex R (n := n) c i hi) := by
  obtain ⟨e₁⟩ := nonempty_stack_iso_oneSummand hc (boundedAbove_turnbackComplex (R := R) c j hj)
    (boundedAbove_turnbackComplex (R := R) c i hi)
    (diagramIsoOneSummand (R := R) (sh := c)
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap j hj)))
    (diagramIsoOneSummand (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i hi)))
  obtain ⟨e₂⟩ := nonempty_stack_iso_oneSummand hc (boundedAbove_turnbackComplex (R := R) c i hi)
    (boundedAbove_stackComplex _ _ _)
    (diagramIsoOneSummand (R := R) (sh := c)
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i hi))) e₁
  obtain ⟨h1, h2, h3⟩ := toDiagram_stack_three (R := R) i j i hi hj hi
  obtain ⟨k1, k2⟩ := cupCap_braid i j hi hj hij
  exact ⟨e₂ ≪≫ oneSummandMapIso 0 (ShiftedDotted.isoOfDiagram _ _
    ((h1.trans k1).trans (Smoothing.toDiagram_ofDiagram _).symm)
    (by rw [h2, k2, ShiftedDotted.smoothing_of, Smoothing.loopCount_ofDiagram])
    (h3.trans (ShiftedDotted.shift_of _ _).symm)) ≪≫
    (diagramIsoOneSummand _).symm⟩

/-- **Far turnbacks commute**, on any number of strands. -/
theorem turnbackComplex_far (hc : StepsByOne c) (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n)
    (hij : i + 1 < j) :
    Nonempty (stackComplex hc (turnbackComplex R (n := n) c i hi)
        (turnbackComplex R (n := n) c j hj)
        (boundedAbove_turnbackComplex c _ _) (boundedAbove_turnbackComplex c _ _) ≅
      stackComplex hc (turnbackComplex R (n := n) c j hj) (turnbackComplex R (n := n) c i hi)
        (boundedAbove_turnbackComplex c _ _) (boundedAbove_turnbackComplex c _ _)) := by
  obtain ⟨e₁⟩ := nonempty_stack_iso_oneSummand hc (boundedAbove_turnbackComplex (R := R) c i hi)
    (boundedAbove_turnbackComplex (R := R) c j hj)
    (diagramIsoOneSummand (R := R) (sh := c)
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i hi)))
    (diagramIsoOneSummand (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap j hj)))
  obtain ⟨e₂⟩ := nonempty_stack_iso_oneSummand hc (boundedAbove_turnbackComplex (R := R) c j hj)
    (boundedAbove_turnbackComplex (R := R) c i hi)
    (diagramIsoOneSummand (R := R) (sh := c)
      (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap j hj)))
    (diagramIsoOneSummand (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap i hi)))
  obtain ⟨k1, k2⟩ := cupCap_far i j hi hj hij
  refine ⟨e₁ ≪≫ oneSummandMapIso 0 (ShiftedDotted.isoOfDiagram _ _ ?_ ?_ ?_) ≪≫ e₂.symm⟩
  · simpa [toDiagram_stackObj, ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram] using k1
  · simpa [loopCount_stackObj, ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram,
      Smoothing.loopCount_ofDiagram] using k2
  · simp [shift_stackObj, ShiftedDotted.shift_of]

/-- **`eᵢ² ≅ eᵢ{1} ⊕ eᵢ{-1}`**: the square of a turnback is the direct sum of the turnback shifted
by `1` and by `-1`, its circle split off by delooping. -/
theorem turnbackComplex_square (hc : StepsByOne c) (i : ℕ) (h : i + 1 < n) :
    ∃ (p₁ : stackComplex hc (turnbackComplex R c i h) (turnbackComplex R c i h)
          (boundedAbove_turnbackComplex c i h) (boundedAbove_turnbackComplex c i h) ⟶
        shiftedTurnback c i h 1)
      (p₂ : stackComplex hc (turnbackComplex R c i h) (turnbackComplex R c i h)
          (boundedAbove_turnbackComplex c i h) (boundedAbove_turnbackComplex c i h) ⟶
        shiftedTurnback c i h (-1))
      (i₁ : shiftedTurnback c i h 1 ⟶
        stackComplex hc (turnbackComplex R c i h) (turnbackComplex R c i h)
          (boundedAbove_turnbackComplex c i h) (boundedAbove_turnbackComplex c i h))
      (i₂ : shiftedTurnback c i h (-1) ⟶
        stackComplex hc (turnbackComplex R c i h) (turnbackComplex R c i h)
          (boundedAbove_turnbackComplex c i h) (boundedAbove_turnbackComplex c i h)),
      i₁ ≫ p₁ = 𝟙 _ ∧ i₂ ≫ p₂ = 𝟙 _ ∧ i₁ ≫ p₂ = 0 ∧ i₂ ≫ p₁ = 0 ∧
        p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 _ := by
  let D := TemperleyLiebB.Diagram.cupCap i h
  let O := Smoothing.ofDiagram D
  let X : ShiftedDotted R (n + n) := ShiftedDotted.of R O 0
  let G : ShiftedDotted R 0 ⥤ ShiftedDotted R (n + n) :=
    oneHoleOp O.holeDiagram O.holeDiagram_isDrawable
  obtain ⟨a, b, a', b', -, e1, e2, e3, e4, e5⟩ :=
    DottedShiftedSanity.exists_delooping R (0 : ℤ)
  have hobj : ∀ (Q : Smoothing 0) (t : ℤ),
      (G.obj (ShiftedDotted.of R Q t)).smoothing.toDiagram = D ∧
        (G.obj (ShiftedDotted.of R Q t)).smoothing.loopCount = Q.loopCount ∧
        (G.obj (ShiftedDotted.of R Q t)).shift = t := by
    intro Q t
    refine ⟨?_, ?_, Fin.sum_univ_one fun _ => t⟩
    · have hp := funext (O.holeDiagram_smoothing_pair Q)
      refine Eq.trans (Subtype.ext (funext fun x => ?_)) (Smoothing.toDiagram_ofDiagram D)
      exact congrArg (boundaryEquiv n n).symm (congrFun hp _)
    · refine (O.card_loop_holeDiagram_smoothing Q).trans ?_
      rw [show Fintype.card O.Loop = 0 from Smoothing.loopCount_ofDiagram D, Nat.zero_add]
      rfl
  obtain ⟨e₀⟩ := nonempty_stack_iso_oneSummand hc (boundedAbove_turnbackComplex (R := R) c i h)
    (boundedAbove_turnbackComplex (R := R) c i h) (diagramIsoOneSummand (R := R) (sh := c) O)
    (diagramIsoOneSummand O)
  have harc : D.1 (Sum.inl ⟨i, Nat.lt_of_succ_lt h⟩) = Sum.inl ⟨i + 1, h⟩ :=
    TemperleyLiebB.cupCapPartner_inl_left i h
  let eS : stackObj X X ≅ G.obj (ShiftedDotted.of R (Smoothing.circles 1) 0) :=
    ShiftedDotted.isoOfDiagram _ _
      (by
        rw [toDiagram_stackObj, (hobj _ 0).1]
        simp only [X, ShiftedDotted.smoothing_of, O, Smoothing.toDiagram_ofDiagram]
        exact TemperleyLiebB.Diagram.cupCap_comp_of_bottom_arc i h D harc)
      (by
        rw [loopCount_stackObj, (hobj _ 0).2.1]
        simp only [X, ShiftedDotted.smoothing_of, O, Smoothing.toDiagram_ofDiagram,
          Smoothing.loopCount_ofDiagram, Nat.zero_add]
        exact (TemperleyLiebB.Diagram.cupCap_loops_of_bottom_arc i h D harc).trans
          (Fintype.card_fin 1).symm)
      (by rw [shift_stackObj, (hobj _ 0).2.2]; rfl)
  let eT : ∀ t t' : ℤ, t = t' → (G.obj (ShiftedDotted.of R (Smoothing.circles 0) t) ≅
      ShiftedDotted.of R O t') := fun t t' ht =>
    ShiftedDotted.isoOfDiagram _ _
      ((hobj _ t).1.trans (Smoothing.toDiagram_ofDiagram D).symm)
      ((hobj _ t).2.1.trans ((Fintype.card_fin 0).trans (Smoothing.loopCount_ofDiagram D).symm))
      ((hobj _ t).2.2.trans ht)
  let E := e₀ ≪≫ oneSummandMapIso 0 eS
  have key : ∀ {U V : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
      (f : U ⟶ oneSummand c 0 (G.obj (ShiftedDotted.of R (Smoothing.circles 1) 0)))
      (g : oneSummand c 0 (G.obj (ShiftedDotted.of R (Smoothing.circles 1) 0)) ⟶ V),
      (f ≫ E.inv) ≫ E.hom ≫ g = f ≫ g := fun f g => by
    rw [Category.assoc, E.inv_hom_id_assoc]
  refine ⟨E.hom ≫ oneSummandHom (G.map a ≫ (eT _ 1 (zero_add 1)).hom),
    E.hom ≫ oneSummandHom (G.map b ≫ (eT _ (-1) (zero_sub 1)).hom),
    oneSummandHom ((eT _ 1 (zero_add 1)).inv ≫ G.map a') ≫ E.inv,
    oneSummandHom ((eT _ (-1) (zero_sub 1)).inv ≫ G.map b') ≫ E.inv, ?_, ?_, ?_, ?_, ?_⟩
  · refine (key _ _).trans ((oneSummandHom_comp _ _).trans ?_)
    rw [Category.assoc, ← G.map_comp_assoc, e1, G.map_id, Category.id_comp,
      Iso.inv_hom_id, oneSummandHom_id]
    rfl
  · refine (key _ _).trans ((oneSummandHom_comp _ _).trans ?_)
    rw [Category.assoc, ← G.map_comp_assoc, e2, G.map_id, Category.id_comp,
      Iso.inv_hom_id, oneSummandHom_id]
    rfl
  · refine (key _ _).trans ((oneSummandHom_comp _ _).trans ?_)
    rw [Category.assoc, ← G.map_comp_assoc, e3, G.map_zero,
      Limits.zero_comp, Limits.comp_zero]
    rfl
  · refine (key _ _).trans ((oneSummandHom_comp _ _).trans ?_)
    rw [Category.assoc, ← G.map_comp_assoc, e4, G.map_zero,
      Limits.zero_comp, Limits.comp_zero]
    rfl
  · have hA : ∀ {U : HomologicalComplex (Mat_ (ShiftedDotted R (n + n))) c}
        (f : oneSummand c 0 (G.obj (ShiftedDotted.of R (Smoothing.circles 1) 0)) ⟶ U)
        (g : U ⟶ oneSummand c 0 (G.obj (ShiftedDotted.of R (Smoothing.circles 1) 0))),
        (E.hom ≫ f) ≫ g ≫ E.inv = E.hom ≫ (f ≫ g) ≫ E.inv :=
      fun f g => by simp only [Category.assoc]
    have hadd : ∀ (f g : G.obj (ShiftedDotted.of R (Smoothing.circles 1) 0) ⟶
        G.obj (ShiftedDotted.of R (Smoothing.circles 1) 0)),
        oneSummandHom (c := c) f + oneSummandHom g = oneSummandHom (f + g) := fun f g => rfl
    refine (congrArg₂ (· + ·) (hA _ _) (hA _ _)).trans ?_
    refine (Preadditive.comp_add _ _ _ _ _ _).symm.trans ?_
    refine (congrArg (E.hom ≫ ·) (Preadditive.add_comp _ _ _ _ _ _).symm).trans ?_
    refine (congrArg (fun f => E.hom ≫ f ≫ E.inv)
      ((congrArg₂ (· + ·) (oneSummandHom_comp _ _) (oneSummandHom_comp _ _)).trans
        (hadd _ _))).trans ?_
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← G.map_comp, ← G.map_add]
    rw [e5, G.map_id, oneSummandHom_id]
    exact (congrArg _ (Category.id_comp _)).trans E.hom_inv_id

/-- **A turnback closes a circle with the cap at its own places and with no other.** -/
theorem turnbackComplex_cap_circle (i j : Fin 4)
    (x : Σ p, ((turnbackComplex ℤ (ComplexShape.down ℤ) (n := 5) (i : ℕ) (by omega)).X p).ι) :
    (((turnbackComplex ℤ (ComplexShape.down ℤ) (n := 5) (i : ℕ) (by omega)).X x.1).X
        x.2).smoothing.toDiagram.loops (capDiagram 5 j (by omega)) =
      if i = j then 1 else 0 := by
  obtain ⟨y, -, hY, hy⟩ := diagramComplex_summands (R := ℤ) (ComplexShape.down ℤ)
    (Smoothing.ofDiagram (TemperleyLiebB.Diagram.cupCap (n := 5) (i : ℕ) (by omega)))
  obtain rfl : x = y := hy x
  refine (congrArg (fun Z : ShiftedDotted ℤ (5 + 5) =>
    Z.smoothing.toDiagram.loops (capDiagram 5 j (by omega))) hY).trans ?_
  rw [ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram]
  exact (show ∀ i j : Fin 4, (TemperleyLiebB.Diagram.cupCap (n := 5) (i : ℕ) (by omega)).loops
    (capDiagram 5 j (by omega)) = if i = j then 1 else 0 by decide +kernel) i j

end UniversalProjectorSanity

end BarNatan

/-! ### Caps among all tangles -/

namespace Supplements.UniversalProjectorSanity

open BarNatan TemperleyLiebB

variable {n : ℕ}

/-- **Every crossingless tangle is a product of caps followed by a product of cups**, as many as
caps: the tangle determines their number, which is half the number of its bottom points that are
joined to bottom points, and no circle is closed. -/
theorem exists_caps_comp_cups (D : Diagram n n) :
    ∃ (k d : ℕ) (A : Diagram n k) (B : Diagram k n), IsCapProduct n d A ∧ IsCupProduct n d B ∧
      D = A.comp B ∧ A.loops B = 0 ∧ turningPoints D = 2 * d :=
  exists_isCapProduct_isCupProduct_self D

/-- **The caps are all the tangles** with `n` bottom points and `n - 2` top points in which no two
top points are joined, and the tangle determines the place of the cap. -/
theorem existsUnique_eq_capDiagram (hn : 2 ≤ n) (D : Diagram n (n - 2))
    (hD : ∀ i j, D.1 (Sum.inr i) ≠ Sum.inr j) :
    ∃! i : Fin (n - 1), D = capDiagram n i (by omega) := by
  have hb : ∃ i j, D.1 (Sum.inl i) = Sum.inl j := by
    by_contra hb
    push Not at hb
    have hr : ∀ i, ∃ j, D.1 (Sum.inl i) = Sum.inr j := fun i => by
      rcases h : D.1 (Sum.inl i) with j | j
      · exact absurd h (hb i j)
      · exact ⟨j, rfl⟩
    choose f hf using hr
    have hinj : Function.Injective f := fun i j hij => Sum.inl_injective <| by
      rw [← D.2.1 (Sum.inl i), ← D.2.1 (Sum.inl j), hf, hf, hij]
    have := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨i, hi, E, rfl, -⟩ := exists_comp_capDiagram hb
  have hE : E = Diagram.id (n - 2) := by
    by_contra hE
    obtain ⟨j, hj, h⟩ := Diagram.exists_inr_succ_of_ne_id hE
    exact hD _ _ (stack_inr_of_inr _ _ h)
  subst hE
  rw [Diagram.comp_id]
  refine ⟨⟨i, by omega⟩, rfl, fun j hj => Fin.ext ?_⟩
  have h1 := (BarNatan.UniversalProjectorSanity.capDiagram_joins i hi).1
  have h2 := (BarNatan.UniversalProjectorSanity.capDiagram_joins (n := n) j (by omega)).1
  obtain ⟨h3, h4⟩ := BarNatan.UniversalProjectorSanity.capDiagram_through i hi ⟨j, by omega⟩
  rw [← hj] at h2
  by_contra hij
  by_cases hk : (j : ℕ) = i + 1
  · have h5 := congrArg (capDiagram n i hi).1 h1
    rw [(capDiagram n i hi).2.1] at h5
    have h6 : (⟨j, by omega⟩ : Fin n) = ⟨i + 1, hi⟩ := Fin.ext hk
    rw [h6, ← h5] at h2
    have := congrArg Fin.val (Sum.inl_injective h2)
    simp only at this
    omega
  · rcases lt_or_gt_of_ne (a := (j : ℕ)) (b := i) hij with h | h
    · obtain ⟨k, -, hk⟩ := h3 h
      exact Sum.inl_ne_inr (h2.symm.trans hk)
    · obtain ⟨k, -, hk⟩ := h4 (by simp only; omega)
      exact Sum.inl_ne_inr (h2.symm.trans hk)

/-- **The cap as the source draws it**: `i` vertical strands, an arc over two points and `r`
vertical strands, side by side. -/
theorem capDiagram_eq_tensor (i r : ℕ) :
    capDiagram (i + r + 2) i (by omega) =
      ((Diagram.id i).tensor (Diagram.arcDown.tensor (Diagram.id r))).cast (by omega)
        (by omega) := by
  have h := single_capAt_eq_castLin (k := ℤ) (p := i) (q := 0) (m := i + r) (j := 0) (by omega)
    le_rfl
  rw [tensorLin_single_single, mul_one, tensorLin_single_single, mul_one, castLin_single] at h
  have h := Finsupp.single_left_injective (one_ne_zero (α := ℤ)) h
  have hA : (Diagram.arcDown : Diagram 2 0) = Diagram.capAt 0 le_rfl := by decide
  have key : ∀ (s : ℕ) (_ : s = i + r - i) (e₁ : i + (2 + s) = i + r + 2)
      (e₂ : i + (0 + s) = i + r), capDiagram (i + r + 2) i (by omega) =
        ((Diagram.id i).tensor (Diagram.arcDown.tensor (Diagram.id s))).cast e₁ e₂ := by
    rintro _ rfl _ _
    rw [hA]
    exact h.symm
  exact key r (by omega) _ _

end Supplements.UniversalProjectorSanity
