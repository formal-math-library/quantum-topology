/-
The crossing of the last two strands traced over the last one.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.StrandDiagrams
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.Trace
import Canon.Lemmas.BarNatan.JonesWenzl.CrossingFamilies
import Canon.Lemmas.BarNatan.JonesWenzl.StraightStrands

/-!
# The kink under a partial trace

Closing the last strand of a crossing with its neighbour leaves straight strands, next to one
circle for the smoothing into vertical strands.  So the trace over the last strand of the
crossing is homotopy equivalent to the straight strands shifted.

## Main results

* `BarNatan.traceArcs_smoothing_id`, `BarNatan.traceArcs_smoothing_cupCap`: the two smoothings.
* `BarNatan.nonempty_homotopyEquiv_traceKink`: the kink, for a crossing of either kind.
* `BarNatan.nonempty_homotopyEquiv_traceComplex_crossingComplex`: for the crossings of the twist
  complexes, the strands shifted by `1` in degree `0`.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)
open ArcDiagram (SubstRel substRel_arc substRel_rim_out substRel_rim_rim substIncl SubstEnd)
open ShiftedDotted (IsSaddleHom)

variable {R : Type} [CommRing R] {N : ℕ} {sh : ComplexShape ℤ}

/-- The arcs of a smoothing on the points of the edges are those of its diagram. -/
theorem Smoothing.pair_boundaryEquiv_of_toDiagram {m n : ℕ} {O : Smoothing (m + n)}
    {D : Diagram m n} (h : O.toDiagram = D) (x : Fin m ⊕ Fin n) :
    O.pair (boundaryEquiv m n x) = boundaryEquiv m n (D.1 x) := by
  subst h
  exact ((boundaryEquiv m n).apply_symm_apply _).symm

section Smoothings

variable {O : Fin 1 → Smoothing ((N + 1) + (N + 1))}

variable (O) in
/-- A point of the hole on the rim of the smoothing placed into it. -/
abbrev rimPoint (x : Fin (N + 1) ⊕ Fin (N + 1)) :
    SubstEnd (Fin 1) (traceSizes N N 1) (N + N) (fun _ : Fin 1 => Fin 0) (fun _ i => i.elim0) :=
  Sum.inr ⟨0, Sum.inl (boundaryEquiv (N + 1) (N + 1) x)⟩

/-- An arc of the smoothing joins two points of the rim on one curve. -/
theorem substRel_rimPoint {D : Diagram (N + 1) (N + 1)} (h : (O 0).toDiagram = D)
    {x y : Fin (N + 1) ⊕ Fin (N + 1)} (hxy : D.1 x = y) :
    SubstRel (traceArcs N N 1) (fun i => (O i).toArcDiagram) (rimPoint x) (rimPoint y) :=
  substRel_arc 0 (congrArg Sum.inl
    ((Smoothing.pair_boundaryEquiv_of_toDiagram h x).trans (congrArg _ hxy)))

/-- An open bottom point of the rim is on the curve of the bottom point of the square. -/
theorem substRel_rimPoint_bottom (u : Fin N) :
    SubstRel (traceArcs N N 1) (fun i => (O i).toArcDiagram)
      (rimPoint (Sum.inl (u.castAdd 1))) (substIncl (Sum.inl (boundaryEquiv N N (Sum.inl u)))) :=
  substRel_rim_out (traceArcs_pair_open_bottom N N 1 u)

/-- An open top point of the rim is on the curve of the top point of the square. -/
theorem substRel_rimPoint_top (u : Fin N) :
    SubstRel (traceArcs N N 1) (fun i => (O i).toArcDiagram)
      (rimPoint (Sum.inr (u.castAdd 1))) (substIncl (Sum.inl (boundaryEquiv N N (Sum.inr u)))) :=
  substRel_rim_out (traceArcs_pair_open_top N N 1 u)

/-- The two closed points of the rim are on one curve. -/
theorem substRel_rimPoint_closed :
    SubstRel (traceArcs N N 1) (fun i => (O i).toArcDiagram)
      (rimPoint (Sum.inl (Fin.last N))) (rimPoint (Sum.inr (Fin.last N))) :=
  substRel_rim_rim (traceArcs_pair_closed N N 1 0)

/-- A place among `N + 1` is open or the closed one. -/
theorem exists_castAdd_or_eq_last (j : Fin (N + 1)) :
    (∃ u : Fin N, j = u.castAdd 1) ∨ j = Fin.last N := by
  by_cases h : (j : ℕ) < N
  · exact Or.inl ⟨⟨j, h⟩, rfl⟩
  · exact Or.inr (Fin.ext (by simp only [Fin.val_last]; omega))

variable (O) in
/-- The traced smoothing joins as the substituted diagram does. -/
theorem toDiagram_traceArcs_smoothing
    (h : ∀ u : Fin N, SubstRel (traceArcs N N 1) (fun i => (O i).toArcDiagram)
      (substIncl (Sum.inl (boundaryEquiv N N (Sum.inl u))))
      (substIncl (Sum.inl (boundaryEquiv N N (Sum.inr u))))) :
    Smoothing.toDiagram (m := N) (n := N) ((traceArcs N N 1).smoothing O) = Diagram.id N := by
  have : IsEmpty (Σ _ : Fin 1, Fin 0) := isEmpty_sigma.2 fun _ => inferInstance
  refine Subtype.ext (funext fun x => ?_)
  change (boundaryEquiv N N).symm (((traceArcs N N 1).smoothing O).pair (boundaryEquiv N N x)) = _
  rw [Equiv.symm_apply_eq, (isDrawable_traceArcs N N 1).smoothing_pair]
  refine Sum.inl_injective (β := Σ y : Σ _ : Fin 1, Fin 0, Fin y.2.elim0) ?_
  refine (((traceArcs N N 1).subst fun i => (O i).toArcDiagram).inl_outerPair _).trans ?_
  change _ = Sum.inl (boundaryEquiv N N x.swap)
  refine ArcDiagram.subst_pair_eq_of_rel (fun e => ?_) ?_
  · have e' := (boundaryEquiv N N).injective (Sum.inl_injective e)
    rcases x with u | u <;> cases e'
  · rcases x with u | u
    · exact h u
    · exact (h u).symm

/-- The circles of a traced smoothing without circles are the closed curves. -/
theorem loopCount_traceArcs_smoothing (hl : (O 0).loopCount = 0) :
    Smoothing.loopCount ((traceArcs N N 1).smoothing O) =
      Fintype.card ((traceArcs N N 1).SubstLoop fun i => (O i).toArcDiagram) := by
  have : IsEmpty (Σ i, (O i).Loop) := isEmpty_sigma.2 fun i => by
    rw [Subsingleton.elim i 0]
    exact Fintype.card_eq_zero_iff.1 hl
  have : IsEmpty (Fin (traceArcs N N 1).loops) := inferInstanceAs (IsEmpty (Fin 0))
  exact Fintype.card_congr ((Equiv.emptySum _ _).trans (Equiv.emptySum _ _))

/-- **The straight strands traced over the last one**: straight strands and one circle. -/
theorem traceArcs_smoothing_id (h : (O 0).toDiagram = Diagram.id (N + 1))
    (hl : (O 0).loopCount = 0) :
    Smoothing.toDiagram (m := N) (n := N) ((traceArcs N N 1).smoothing O) = Diagram.id N ∧
      Smoothing.loopCount ((traceArcs N N 1).smoothing O) = 1 := by
  refine ⟨toDiagram_traceArcs_smoothing O fun u => ((substRel_rimPoint_bottom u).symm.trans
    (substRel_rimPoint h rfl)).trans (substRel_rimPoint_top u), ?_⟩
  rw [loopCount_traceArcs_smoothing hl]
  set D := traceArcs N N 1
  set E := fun i => (O i).toArcDiagram
  -- membership in the closed strand is constant on every curve
  let last : Fin ((N + 1) + (N + 1)) → Bool := fun p =>
    ((boundaryEquiv (N + 1) (N + 1)).symm p).elim (fun j => decide (j = Fin.last N))
      fun j => decide (j = Fin.last N)
  let Φ : SubstEnd (Fin 1) (traceSizes N N 1) (N + N) (fun _ : Fin 1 => Fin 0)
      (fun _ i => i.elim0) → Bool
    | Sum.inl (Sum.inl _) => false
    | Sum.inl (Sum.inr ⟨_, p⟩) => last p
    | Sum.inr ⟨_, Sum.inl p⟩ => last p
    | Sum.inr ⟨_, Sum.inr y⟩ => y.1.elim0
  have hlast : ∀ x, last (boundaryEquiv (N + 1) (N + 1) x) =
      x.elim (fun j => decide (j = Fin.last N)) fun j => decide (j = Fin.last N) := fun x => by
    simp only [last, Equiv.symm_apply_apply]
  have hopen : ∀ u : Fin N, u.castAdd 1 ≠ Fin.last N := fun u e => by
    have := congrArg Fin.val e
    simp only [Fin.val_castAdd, Fin.val_last] at this
    omega
  have hseam : ∀ z, Φ (ArcDiagram.substSeam z) = Φ z := by
    rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩)
    · rfl
    · rfl
    · rfl
    · exact y.1.elim0
  have harc : ∀ z, Φ (ArcDiagram.substArc D E z) = Φ z := by
    rintro ((q | ⟨i, p⟩) | ⟨i, (p | y)⟩)
    · obtain ⟨x, rfl⟩ := (boundaryEquiv N N).surjective q
      rcases x with u | u
      · rw [ArcDiagram.substArc, Sum.map_inl, traceArcs_pair_outer_bottom]
        exact (hlast (Sum.inl (u.castAdd 1))).trans (decide_eq_false (hopen u))
      · rw [ArcDiagram.substArc, Sum.map_inl, traceArcs_pair_outer_top]
        exact (hlast (Sum.inr (u.castAdd 1))).trans (decide_eq_false (hopen u))
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨x, rfl⟩ := (boundaryEquiv (N + 1) (N + 1)).surjective p
      rw [ArcDiagram.substArc, Sum.map_inl]
      rcases x with j | j <;> rcases exists_castAdd_or_eq_last j with ⟨u, rfl⟩ | rfl
      · rw [traceArcs_pair_open_bottom]
        exact ((hlast (Sum.inl (u.castAdd 1))).trans (decide_eq_false (hopen u))).symm
      · rw [show (Fin.last N : Fin (N + 1)) = (0 : Fin 1).natAdd N from rfl,
          traceArcs_pair_closed]
        exact (hlast (Sum.inr (Fin.last N))).trans (hlast (Sum.inl (Fin.last N))).symm
      · rw [traceArcs_pair_open_top]
        exact ((hlast (Sum.inr (u.castAdd 1))).trans (decide_eq_false (hopen u))).symm
      · rw [show (Fin.last N : Fin (N + 1)) = (0 : Fin 1).natAdd N from rfl,
          traceArcs_pair_closed']
        exact (hlast (Sum.inl (Fin.last N))).trans (hlast (Sum.inr (Fin.last N))).symm
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨x, rfl⟩ := (boundaryEquiv (N + 1) (N + 1)).surjective p
      change last ((O 0).pair (boundaryEquiv (N + 1) (N + 1) x)) = last (boundaryEquiv _ _ x)
      rw [Smoothing.pair_boundaryEquiv_of_toDiagram h, hlast, hlast]
      rcases x with j | j <;> rfl
    · exact y.1.elim0
  let w := rimPoint (N := N) (Sum.inl (Fin.last N))
  refine Fintype.card_eq_one_iff.2 ⟨⟨Quotient.mk _ w, fun x hx hfix => ?_⟩, fun c => ?_⟩
  · have hΦ : Φ x = Φ w := apply_eq_of_curveSetoid (ArcDiagram.substArc_involutive D E)
      ArcDiagram.substSeam_involutive Φ harc hseam (Quotient.exact hx)
    rw [show Φ w = true from (hlast _).trans (decide_eq_true rfl)] at hΦ
    rcases x with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
    · exact Bool.false_ne_true hΦ
    · exact Sum.inr_ne_inl hfix
    · exact Sum.inl_ne_inr hfix
    · exact y.1.elim0
  · obtain ⟨c, hc⟩ := c
    induction c using Quotient.inductionOn with
    | _ z =>
      refine Subtype.ext (Quotient.sound ?_)
      obtain ⟨x, hx⟩ : ∃ x, SubstRel D E z (rimPoint x) := by
        rcases z with (q | ⟨i, p⟩) | ⟨i, (p | y)⟩
        · exact absurd rfl (hc _ rfl)
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          obtain ⟨x, rfl⟩ := (boundaryEquiv (N + 1) (N + 1)).surjective p
          exact ⟨x, curveSetoid_apply_seam (ArcDiagram.substArc_involutive D E)
            ArcDiagram.substSeam_involutive _⟩
        · obtain rfl : i = 0 := Subsingleton.elim _ _
          obtain ⟨x, rfl⟩ := (boundaryEquiv (N + 1) (N + 1)).surjective p
          exact ⟨x, (curveSetoid _ _).refl' _⟩
        · exact y.1.elim0
      have hno : ∀ q, ¬ SubstRel D E z (substIncl (Sum.inl q)) := fun q hq =>
        hc (substIncl (Sum.inl q)) (Quotient.sound hq.symm)
          (ArcDiagram.substSeam_substIncl _)
      rcases x with j | j <;> rcases exists_castAdd_or_eq_last j with ⟨u, rfl⟩ | rfl
      · exact absurd (hx.trans (substRel_rimPoint_bottom u)) (hno _)
      · exact hx
      · exact absurd (hx.trans (substRel_rimPoint_top u)) (hno _)
      · exact hx.trans substRel_rimPoint_closed.symm

/-- **The generator at the last two strands traced over the last one**: straight strands. -/
theorem traceArcs_smoothing_cupCap {i : ℕ} (hi : i + 1 = N)
    (h : (O 0).toDiagram = Diagram.cupCap i (by omega)) (hl : (O 0).loopCount = 0) :
    Smoothing.toDiagram (m := N) (n := N) ((traceArcs N N 1).smoothing O) = Diagram.id N ∧
      Smoothing.loopCount ((traceArcs N N 1).smoothing O) = 0 := by
  have arc := fun {x y} => substRel_rimPoint (O := O) h (x := x) (y := y)
  let j : Fin N := ⟨i, by omega⟩
  have hj : (Diagram.cupCap (n := N + 1) i (by omega)).1 (Sum.inl (j.castAdd 1)) =
        Sum.inl (Fin.last N) ∧
      (Diagram.cupCap (n := N + 1) i (by omega)).1 (Sum.inr (Fin.last N)) =
        Sum.inr (j.castAdd 1) := by
    constructor <;>
      simp [Diagram.cupCap, TemperleyLiebB.cupCapPartner, j, Fin.ext_iff, hi]
  have hu : ∀ u : Fin N, (u : ℕ) ≠ i →
      (Diagram.cupCap (n := N + 1) i (by omega)).1 (Sum.inl (u.castAdd 1)) =
        Sum.inr (u.castAdd 1) := fun u hu => by
    simp [Diagram.cupCap, TemperleyLiebB.cupCapPartner, hu, hi, u.isLt.ne]
  refine ⟨toDiagram_traceArcs_smoothing O fun u => (substRel_rimPoint_bottom u).symm.trans
    (SubstRel.trans ?_ (substRel_rimPoint_top u)), ?_⟩
  · by_cases h' : (u : ℕ) = i
    · obtain rfl : u = j := Fin.ext h'
      exact ((arc hj.1).trans substRel_rimPoint_closed).trans (arc hj.2)
    · exact arc (hu u h')
  have hex : ∀ x : Fin (N + 1) ⊕ Fin (N + 1), ∃ q, SubstRel (traceArcs N N 1)
      (fun i => (O i).toArcDiagram) (rimPoint x) (substIncl (Sum.inl q)) := by
    rintro (v | v) <;> rcases exists_castAdd_or_eq_last v with ⟨u, rfl⟩ | rfl
    · exact ⟨_, substRel_rimPoint_bottom u⟩
    · exact ⟨_, ((arc hj.1).symm).trans (substRel_rimPoint_bottom j)⟩
    · exact ⟨_, substRel_rimPoint_top u⟩
    · exact ⟨_, (arc hj.2).trans (substRel_rimPoint_top j)⟩
  rw [loopCount_traceArcs_smoothing hl]
  refine Fintype.card_eq_zero_iff.2 ⟨fun ⟨c, hc⟩ => ?_⟩
  induction c using Quotient.inductionOn with
  | _ z =>
    obtain ⟨q, hq⟩ : ∃ q, SubstRel (traceArcs N N 1) (fun i => (O i).toArcDiagram) z
        (substIncl (Sum.inl q)) := by
      rcases z with (q | ⟨k, p⟩) | ⟨k, (p | y)⟩
      · exact ⟨q, (curveSetoid _ _).refl' _⟩
      · obtain rfl : k = 0 := Subsingleton.elim _ _
        obtain ⟨x, rfl⟩ := (boundaryEquiv (N + 1) (N + 1)).surjective p
        obtain ⟨q, hq⟩ := hex x
        exact ⟨q, (show SubstRel _ _ _ (rimPoint x) from curveSetoid_apply_seam
          (ArcDiagram.substArc_involutive _ _) ArcDiagram.substSeam_involutive _).trans hq⟩
      · obtain rfl : k = 0 := Subsingleton.elim _ _
        obtain ⟨x, rfl⟩ := (boundaryEquiv (N + 1) (N + 1)).surjective p
        exact hex x
      · exact y.1.elim0
    exact hc _ (Quotient.sound hq.symm) (ArcDiagram.substSeam_substIncl _)

end Smoothings

section Kink

variable (hc : StepsByOne sh) (o : Bool) (s : ℤ) {p q : ℤ} (hpq : sh.Rel p q)

/-- The traced smoothing of a crossing of the last two strands. -/
theorem traceFunctor_crossingObj {i : ℕ} (hi : i + 1 = N) (b : Bool) (t : ℤ) :
    Smoothing.toDiagram (m := N) (n := N)
        ((traceFunctor N N 1 R).obj (crossingObj R i (by omega) o b t)).smoothing = Diagram.id N ∧
      ((traceFunctor N N 1 R).obj (crossingObj R i (by omega) o b t)).smoothing.loopCount =
        (bif o == b then 1 else 0) ∧
      ((traceFunctor N N 1 R).obj (crossingObj R i (by omega) o b t)).shift = t := by
  have hd := toDiagram_crossingObj (R := R) (n := N + 1) i (by omega) o b t
  have hl := loopCount_crossingObj (R := R) (n := N + 1) i (by omega) o b t
  rw [crossingDiagram] at hd
  refine ⟨?_, ?_, (Fin.sum_univ_one fun _ : Fin 1 =>
    (crossingObj R i (by omega : i + 1 < N + 1) o b t).shift).trans
      (shift_crossingObj i (by omega) o b t)⟩ <;>
    cases hob : o == b <;> rw [hob] at hd
  · exact (traceArcs_smoothing_cupCap (O := fun _ => _) hi hd hl).1
  · exact (traceArcs_smoothing_id (O := fun _ => _) hd hl).1
  · exact (traceArcs_smoothing_cupCap (O := fun _ => _) hi hd hl).2
  · exact (traceArcs_smoothing_id (O := fun _ => _) hd hl).2

/-- The saddle of a crossing of the last two strands stays a saddle under the trace. -/
theorem isSaddleHom_traceFunctor_crossingEdge {i : ℕ} (hi : i + 1 = N) :
    IsSaddleHom ((traceFunctor N N 1 R).map (crossingEdge R i (by omega) o s)) := by
  refine ShiftedDotted.IsSaddle.map (traceArcs N N 1) (isDrawable_traceArcs N N 1) (0 : Fin 1)
    (P := fun _ => (crossingObj R i (by omega : i + 1 < N + 1) o false s).smoothing)
    (P' := fun _ => (crossingObj R i (by omega : i + 1 < N + 1) o true (s + 1)).smoothing)
    (a := fun _ => (crossingObj R i (by omega : i + 1 < N + 1) o false s).shift)
    (a' := fun _ => (crossingObj R i (by omega : i + 1 < N + 1) o true (s + 1)).shift)
    (fun _ => crossingEdge R i (by omega : i + 1 < N + 1) o s)
    (ShiftedDotted.isSaddleHom_crossingEdge i (by omega) o s)
    (fun j hj => absurd (Subsingleton.elim j 0) hj) ?_
  have hd := fun b t => toDiagram_crossingObj (R := R) (n := N + 1) i (by omega) o b t
  have hl := fun b t => loopCount_crossingObj (R := R) (n := N + 1) i (by omega) o b t
  cases o
  · exact Or.inr (Fintype.card_eq_zero_iff.1
      (traceArcs_smoothing_cupCap (O := fun _ => _) hi (hd true (s + 1)) (hl true (s + 1))).2)
  · exact Or.inl (Fintype.card_eq_zero_iff.1
      (traceArcs_smoothing_cupCap (O := fun _ => _) hi (hd false s) (hl false s)).2)

include hc in
/-- **The kink under a partial trace.** -/
theorem nonempty_homotopyEquiv_traceKink {i : ℕ} (hi : i + 1 = N) :
    Nonempty (HomotopyEquiv
      (traceComplex (a := N) (b := N) (l := 1)
        (signedCrossing R i (by omega : i + 1 < N + 1) o s hpq))
      (oneSummand sh (bif o then q else p) (ShiftedDotted.of R
        (Smoothing.ofDiagram (Diagram.id N)) (bif o then s + 2 else s - 1)))) := by
  have : (traceFunctor N N 1 R).mapMat_.Additive := additive_mapMat _
  have hg : ∀ t : ℤ, Smoothing.toDiagram (m := N) (n := N)
      (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id N)) t).smoothing = Diagram.id N ∧
      (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id N)) t).smoothing.loopCount = 0 :=
    fun t => ⟨Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _⟩
  have eG := mapTwoTermIso (traceFunctor N N 1 R)
    (crossingEdge R i (by omega : i + 1 < N + 1) o s) hpq (hc.ne_of_rel hpq)
  have hsad := isSaddleHom_traceFunctor_crossingEdge (R := R) o s hi
  obtain ⟨h₀, l₀, s₀⟩ := traceFunctor_crossingObj (R := R) o hi false s
  obtain ⟨h₁, l₁, s₁⟩ := traceFunctor_crossingObj (R := R) o hi true (s + 1)
  have fin : ∀ {X : ShiftedDotted R (N + N)} {d t : ℤ},
      Nonempty (HomotopyEquiv (twoTermOf ((traceFunctor N N 1 R).map
          (crossingEdge R i (by omega : i + 1 < N + 1) o s)) hpq)
        ((HomologicalComplex.single _ sh d).obj ((Mat_.embedding _).obj X))) →
      Smoothing.toDiagram (m := N) (n := N) X.smoothing = Diagram.id N ∧
        X.smoothing.loopCount = 0 → X.shift = t →
      Nonempty (HomotopyEquiv
        (traceComplex (a := N) (b := N) (l := 1)
          (signedCrossing R i (by omega : i + 1 < N + 1) o s hpq))
        (oneSummand sh d (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id N)) t))) := by
    rintro X d t ⟨E⟩ hX ht
    exact (nonempty_homotopyEquiv_single_of_diagram eG E hX (hg t)
      (ht.trans (ShiftedDotted.shift_of _ _).symm)).map
      (·.trans (HomotopyEquiv.ofIso (singleIsoOneSummand _ _)))
  cases o
  · obtain ⟨W, hW⟩ := exists_twoSummands_snd _ hsad _ ⟨h₁, l₁⟩ ⟨h₀, l₀⟩
      (by rw [s₀, s₁])
    exact fin (nonempty_homotopyEquiv_twoTerm_snd hc _ hpq W hW)
      ⟨by rw [ShiftedDotted.smoothing_of]; exact h₁, by rw [ShiftedDotted.smoothing_of]; exact l₁⟩
      (by rw [ShiftedDotted.shift_of, s₀]; rfl)
  · obtain ⟨W, hW⟩ := exists_twoSummands_inl _ hsad _ ⟨h₀, l₀⟩ ⟨h₁, l₁⟩
      (by rw [s₀, s₁])
    exact fin (nonempty_homotopyEquiv_twoTerm_inl hc _ hpq W hW)
      ⟨by rw [ShiftedDotted.smoothing_of]; exact h₀, by rw [ShiftedDotted.smoothing_of]; exact l₀⟩
      (by rw [ShiftedDotted.shift_of, s₁]; simp; ring)

/-- **The crossing of a twist complex under a partial trace**: straight strands shifted by `1`
in degree `0`. -/
theorem nonempty_homotopyEquiv_traceComplex_crossingComplex {i : ℕ} (hi : i + 1 = N) :
    Nonempty (HomotopyEquiv
      (traceComplex (a := N) (b := N) (l := 1) (crossingComplex R i (by omega : i + 1 < N + 1)))
      (oneSummand (ComplexShape.up ℤ) 0
        (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id N)) 1))) :=
  nonempty_homotopyEquiv_traceKink (R := R) (Or.inl rfl) true (-1)
    (show (ComplexShape.up ℤ).Rel (-1) 0 by simp) hi

end Kink

end BarNatan

end
