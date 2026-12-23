import Canon.FiniteTypeFoundations.QTangleIntegral.Integral
import Canon.Lemmas.FiniteTypeFoundations.LMOFunctor.ClosedExtrema
import Canon.Lemmas.FiniteTypeFoundations.QTangle.LowDegree
import Canon.Lemmas.FiniteTypeFoundations.QTangle.OfLink
import Canon.Lemmas.Kontsevich.Combinatorial.GroupLike
import Canon.Lemmas.StrandChord.ClosedPlat.TurnAll
import Canon.Lemmas.StrandChord.ClosuresBeads
import Canon.Lemmas.StrandChord.PlatHump
import Canon.Lemmas.StrandChord.PullComp

/-!
# The chord diagrams on circles of a closed q-tangle diagram

The strands of a chord diagram are read upwards as Jacobi diagrams and downwards in the closures
to circles. So each strand is turned over and closed by itself. For the diagram of a link the
composite value gives in this way the combinatorial integral, and the series `ν` gives the
inverse of the value at the hump.

## Main definitions and results

* `FiniteTypeFoundations.circleChords R y`: every strand of `y` turned over and closed to a circle.
* `FiniteTypeFoundations.circleChords_compositeValue_of_parenthesized`.
* `FiniteTypeFoundations.circleChords_withNu_of_parenthesized`.
-/

open StrandChord ChordDiagram
open StrandChord.CompletedChordAlgebra (pull glue component_glue)

noncomputable section

namespace FiniteTypeFoundations

variable (R : Type*) [CommRing R] {ι : Type*} [DecidableEq ι] {k : ℕ}

/-- A series of chord diagrams on `k` strands as a series on `k` circles: every strand is turned
over, so that it runs downwards, and closed to a circle. -/
def circleChords (y : CompletedChordAlgebra R (Fin k)) : Space.Completed R k :=
  (ChordAlgebra.exists_series_closures R id (fun i => [i])
    (glue R (fun a => (a, 0)) (fun _ => true) y)).choose

/-- Its terms. -/
theorem circleChords_apply (y : CompletedChordAlgebra R (Fin k)) (d : ℕ) :
    (circleChords R y d : Space R k) = ChordAlgebra.closures R id (fun i => [i])
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin k)) d
        (glue R (fun a => (a, 0)) (fun _ => true) y)) :=
  (ChordAlgebra.exists_series_closures R id (fun i => [i])
    (glue R (fun a => (a, 0)) (fun _ => true) y)).choose_spec d

/-- On one strand it is the closure of the strand turned over. -/
theorem circleChords_one_strand (y : CompletedChordAlgebra R (Fin 1)) :
    circleChords R y = circleClosure R (glue R (fun a => (a, 0)) (fun _ => true) y) := by
  funext d
  apply Subtype.ext
  rw [circleChords_apply, circleClosure_apply,
    ChordAlgebra.closures_eq_closure R (o := fun i => [i]) fun s =>
      List.mem_singleton.2 (Subsingleton.elim _ _)]

/-- Of glued strands it is the closure of the pieces along the circles, those of a piece running
upwards turned over. -/
theorem circleChords_glue {p : ι → Fin k × ℕ} (hp : Function.Injective p) {o : Fin k → List ι}
    (ho : ∀ s, s ∈ o (p s).1)
    (horder : ∀ a b, (p a).1 = (p b).1 →
      (o (p a).1).idxOf a < (o (p a).1).idxOf b → (p a).2 < (p b).2)
    (r : ι → Bool) (x : CompletedChordAlgebra R ι) (d : ℕ) :
    (circleChords R (glue R p r x) d : Space R k) = ChordAlgebra.closures R (fun s => (p s).1) o
      (GradedCompletion.component (ChordAlgebra.degreePart R ι) d
        (glue R (fun s => (s, 0)) (fun s => !r s) x)) := by
  have hq : Function.Injective (ChordAlgebra.circlePiece (fun s => (p s).1) o) :=
    ChordAlgebra.circlePiece_injective ho
  rw [circleChords_apply, CompletedChordAlgebra.glue_glue R hp (fun _ _ h => (Prod.mk.inj h).1)
      r (fun _ => true) hq (t := fun s => !r s) (fun _ => rfl) (fun a b hab hlt => Or.inr ?_)
      (fun a => by cases r a <;> rfl),
    component_glue, component_glue, ChordAlgebra.closures_glue_circlePiece R ho]
  change (p a).1 = (p b).1 at hab
  change (o (p a).1).length - (o (p a).1).idxOf a <
    (o (p b).1).length - (o (p b).1).idxOf b at hlt
  rw [← hab] at hlt
  refine ⟨hab, ?_⟩
  rw [if_pos rfl]
  refine horder b a hab.symm ?_
  rw [← hab]
  omega

/-- A series on one of the strands becomes a connected sum on that circle. -/
theorem circleChords_pull_beadOn_mul (x : Fin k) (b : CompletedChordAlgebra R (Fin 1))
    (y : CompletedChordAlgebra R (Fin k)) :
    circleChords R (pull R (beadOn x) b * y) =
      Space.Completed.connectedSum x (circleChords R b) (circleChords R y) := by
  funext d
  apply Subtype.ext
  rw [circleChords_apply, CompletedChordAlgebra.glue_turnAll_mul,
    CompletedChordAlgebra.glue_turnAll_pull, circleChords_one_strand]
  exact closures_component_mul_pull_beadOn R (comp := id) (o := fun i => [i])
    (fun s i => by simp) (fun _ => List.nodup_singleton _) x _ _ _
    (circleChords_apply R y) d

/-- Series on the strands of a list become connected sums on their circles. -/
theorem circleChords_prod_beadOn_mul (l : List (Fin k))
    (b : Fin k → CompletedChordAlgebra R (Fin 1)) (y : CompletedChordAlgebra R (Fin k)) :
    circleChords R ((l.map fun x => pull R (beadOn x) (b x)).prod * y) =
      l.foldr (fun x z => Space.Completed.connectedSum x (circleChords R (b x)) z)
        (circleChords R y) := by
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, one_mul, List.foldr_nil]
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc, circleChords_pull_beadOn_mul, ih,
      List.foldr_cons]

/-- On one strand it is multiplicative. -/
def circleChordsHom : CompletedChordAlgebra R (Fin 1) →* Space.Completed R 1 where
  toFun := circleChords R
  map_one' := by
    rw [circleChords_one_strand, CompletedChordAlgebra.glue_turnAll_one, circleClosure_one]
  map_mul' x y := by
    rw [circleChords_one_strand, circleChords_one_strand, circleChords_one_strand,
      CompletedChordAlgebra.glue_turnAll_mul, circleClosure_mul, mul_comm]

section Diagrams

variable {R : Type*} [CommRing R] [Algebra ℚ R] (Φ : CompletedChordAlgebra R (Fin 3))

open Kontsevich (ParenthesizedDiagram)

/-- The three strands of the move of the zigzag. -/
def zigzagMove : Fin 3 → QTangleDecomposition.zigzag.Strand :=
  ![⟨(1, 0), by decide⟩, ⟨(1, 1), by decide⟩, ⟨(1, 2), by decide⟩]

/-- The three strands of the move of the hump. -/
def humpMove : Fin 3 → ParenthesizedDiagram.hump.Strand :=
  ![⟨(2, 1), by decide⟩, ⟨(2, 2), by decide⟩, ⟨(2, 3), by decide⟩]

/-- **The zigzag closes to the value at the hump.** -/
theorem circleChords_zigzag :
    circleChords R (QTangleDecomposition.zigzag.compositeValue Φ) =
      ParenthesizedDiagram.humpValue Φ := by
  funext d
  apply Subtype.ext
  obtain ⟨f, hf, hz⟩ : ∃ f : QTangleDecomposition.zigzag.Strand → Option (Fin 3),
      (∀ s i, f s = some i ↔ zigzagMove i = s) ∧
        (List.ofFn (QTangleDecomposition.zigzag.levelValue Φ)).prod = pull R f Φ := by
    refine ⟨fun s => if h : s.1.1 = 1 then some ⟨s.1.2 % 3, Nat.mod_lt _ (by norm_num)⟩
      else none, by unfold zigzagMove; decide +kernel, ?_⟩
    have h1 : ∀ j : Fin QTangleDecomposition.zigzag.levels.length,
        Kontsevich.Level.Shape.value Φ (QTangleDecomposition.zigzag.levels[j]).shape = 1 →
          QTangleDecomposition.zigzag.levelValue Φ j = 1 := fun j h => by
      unfold QTangleDecomposition.levelValue
      rw [h, map_one]
    refine (show _ = QTangleDecomposition.zigzag.levelValue Φ ⟨0, by decide⟩ *
      (QTangleDecomposition.zigzag.levelValue Φ ⟨1, by decide⟩ *
        (QTangleDecomposition.zigzag.levelValue Φ ⟨2, by decide⟩ * 1)) from rfl).trans ?_
    rw [h1 ⟨0, by decide⟩ rfl, h1 ⟨2, by decide⟩ rfl, one_mul, mul_one, mul_one]
    refine (CompletedChordAlgebra.pull_pull R (Kontsevich.Level.Shape.cabling 0 1 1 1) _ Φ).trans
      (congrArg (fun f => pull R f Φ) (funext fun s => ?_))
    revert s
    decide +kernel
  obtain ⟨g, hg, hh⟩ : ∃ g : ParenthesizedDiagram.hump.Strand → Option (Fin 3),
      (∀ s i, g s = some i ↔ humpMove i = s) ∧
        (List.ofFn (ParenthesizedDiagram.hump.levelValue Φ)).prod = pull R g Φ := by
    refine ⟨fun s => if h : s.1.1 = 2 ∧ 0 < s.1.2 then
      some ⟨(s.1.2 - 1) % 3, Nat.mod_lt _ (by norm_num)⟩ else none,
      by unfold humpMove; decide +kernel, ?_⟩
    have h1 : ∀ j : Fin ParenthesizedDiagram.hump.levels.length,
        Kontsevich.Level.Shape.value Φ ParenthesizedDiagram.hump.levels[j] = 1 →
          ParenthesizedDiagram.hump.levelValue Φ j = 1 := fun j h => by
      unfold ParenthesizedDiagram.levelValue
      rw [h, map_one]
    refine (show _ = ParenthesizedDiagram.hump.levelValue Φ ⟨0, by decide⟩ *
      (ParenthesizedDiagram.hump.levelValue Φ ⟨1, by decide⟩ *
        (ParenthesizedDiagram.hump.levelValue Φ ⟨2, by decide⟩ *
          (ParenthesizedDiagram.hump.levelValue Φ ⟨3, by decide⟩ *
            (ParenthesizedDiagram.hump.levelValue Φ ⟨4, by decide⟩ * 1)))) from rfl).trans ?_
    rw [h1 ⟨0, by decide⟩ rfl, h1 ⟨1, by decide⟩ rfl, h1 ⟨3, by decide⟩ rfl,
      h1 ⟨4, by decide⟩ rfl]
    simp only [one_mul, mul_one]
    refine (CompletedChordAlgebra.pull_pull R (Kontsevich.Level.Shape.cabling 1 1 1 1) _ Φ).trans
      (congrArg (fun f => pull R f Φ) (funext fun s => ?_))
    revert s
    decide +kernel
  have hpiece : ∀ s : QTangleDecomposition.zigzag.Strand, QTangleDecomposition.zigzag.piece s =
      ((0 : Fin 1), (QTangleDecomposition.zigzag.walk 0).idxOf s.1) := fun s => by
    rw [QTangleDecomposition.piece, Subsingleton.elim (QTangleDecomposition.zigzag.componentOf s) 0]
  have hq : Function.Injective fun s : QTangleDecomposition.zigzag.Strand =>
      ((0 : Fin 1), (QTangleDecomposition.zigzag.walk 0).idxOf s.1) := by
    unfold Function.Injective
    decide +kernel
  rw [QTangleDecomposition.compositeValue, funext hpiece, hz,
    CompletedChordAlgebra.glue_pull_of_injective hf hq,
    circleChords_glue R (o := fun _ => [0, 1, 2]) (by unfold zigzagMove; decide +kernel)
      (by decide) (by unfold zigzagMove; decide +kernel),
    component_glue]
  show _ = ChordAlgebra.closures R ParenthesizedDiagram.hump.componentOf
    ParenthesizedDiagram.hump.strandsAlong
      (GradedCompletion.component _ d (ParenthesizedDiagram.hump.composite Φ))
  rw [ParenthesizedDiagram.composite, hh,
    CompletedChordAlgebra.glue_pull_of_injective hg (fun _ _ h => (Prod.mk.inj h).1),
    component_glue,
    ChordAlgebra.closures_glue R (comp := fun _ : Fin 3 => (0 : Fin 1))
      (o := fun _ => [0, 1, 2]) (by decide)
      (fun s => (ParenthesizedDiagram.hump.mem_strandsAlong_iff s _).2 rfl)
      (by unfold humpMove; decide +kernel) _ (fun _ => Subsingleton.elim _ _)
      (by unfold humpMove; decide +kernel)]
  congr 3
  funext s
  revert s
  unfold zigzagMove humpMove
  decide +kernel

/-- The series `ν` closes to the inverse of the value at the hump. -/
theorem circleChords_nu
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1) :
    circleChords R (nu Φ) = Ring.inverse (ParenthesizedDiagram.humpValue Φ) := by
  have h := congrArg (circleChordsHom R) (QTangleDecomposition.nu_mul_zigzag Φ h0)
  rw [map_mul, map_one] at h
  change circleChords R (nu Φ) * circleChords R (QTangleDecomposition.zigzag.compositeValue Φ) = 1 at h
  rw [circleChords_zigzag, mul_comm] at h
  exact left_inv_eq_right_inv
    (Ring.inverse_mul_cancel _ (IsUnit.of_mul_eq_one _ h)) h |>.symm

variable {E : QTangleDecomposition (Fin k)} {P : ParenthesizedDiagram k}

/-- **The composite value of the diagram of a link gives its combinatorial integral.** -/
theorem circleChords_compositeValue_of_parenthesized (hl : E.levels = P.slices)
    (ht : E.top = 1) (hw : E.walk = P.walk) :
    circleChords R (E.compositeValue Φ) = P.combinatorialIntegral Φ := by
  have hpts : QTangle.points E.top E.levels = Kontsevich.Level.cutPoints P.dirs P.levels.length := by
    rw [ht, hl, points_eq_of_parenthesized]
  have hup : ∀ s, E.isUp s = P.isUp s := fun s => by
    unfold QTangleDecomposition.isUp QTangle.isUp ParenthesizedDiagram.isUp
    rw [ht, hl, dirs_eq_of_parenthesized]
  let φ : P.Strand → E.Strand := fun s => ⟨s.1, (congrArg (s.1 ∈ ·) hpts).mpr s.2⟩
  let φ' : E.Strand → Option P.Strand := fun s =>
    some ⟨s.1, (congrArg (s.1 ∈ ·) hpts).mp s.2⟩
  have hφ : ∀ t s, φ' t = some s ↔ φ s = t := fun t s => by
    simp only [φ', Option.some.injEq, Subtype.ext_iff, φ]
    exact eq_comm
  have hcomp : ∀ s, E.componentOf (φ s) = P.componentOf s := fun s => by
    rw [QTangleDecomposition.componentOf_eq_iff, hw]
    exact (P.componentOf_eq_iff s _).1 rfl
  have hlen : E.levels.length = P.levels.length := by
    rw [hl]
    exact (List.length_map _).symm
  have hlev : List.ofFn (E.levelValue Φ) =
      (List.ofFn (P.levelValue Φ)).map (pull R φ') := by
    rw [List.map_ofFn, List.ofFn_congr hlen]
    congr 1
    funext j
    simp only [Function.comp_apply, QTangleDecomposition.levelValue, ParenthesizedDiagram.levelValue,
      CompletedChordAlgebra.pull_pull, φ', Option.bind_some]
    have key : ∀ (A : Kontsevich.Level.Shape) (B : Kontsevich.Level.Shape), A = B →
        pull R (fun s : E.Strand => if h : s.1.1 = (j : ℕ) ∧ s.1.2 < A.width
          then some (⟨s.1.2, h.2⟩ : Fin A.width) else none)
            (Kontsevich.Level.Shape.value Φ A) =
          pull R (fun s : E.Strand => if h : s.1.1 = (j : ℕ) ∧ s.1.2 < B.width
            then some (⟨s.1.2, h.2⟩ : Fin B.width) else none)
            (Kontsevich.Level.Shape.value Φ B) := by
      rintro A B rfl
      rfl
    refine key _ _ ?_
    show (E.levels[(j : ℕ)]'(j.isLt.trans_eq hlen.symm)).shape = P.levels[(j : ℕ)]
    simp only [ParenthesizedDiagram.levels, Kontsevich.Level.shapes, List.getElem_map, hl]
  funext d
  apply Subtype.ext
  have hinj : Function.Injective E.piece := fun a b h => by
    have h1 := (Prod.mk.inj h).1
    have h2 := (Prod.mk.inj h).2
    rw [← h1] at h2
    exact Subtype.ext ((List.idxOf_inj ((E.componentOf_eq_iff a _).1 rfl)).1 h2)
  rw [QTangleDecomposition.compositeValue, hlev, ← map_list_prod,
    CompletedChordAlgebra.glue_pull_of_injective hφ hinj,
    circleChords_glue R (p := fun s : P.Strand => E.piece (φ s)) (o := P.strandsAlong)
      (fun a b h => Subtype.ext (congrArg Subtype.val (hinj h) :))
      (fun s => (P.mem_strandsAlong_iff s _).2 (hcomp s).symm) (fun a b hab hlt => ?_)]
  · show _ = ChordAlgebra.closures R P.componentOf P.strandsAlong
      (GradedCompletion.component _ d (glue R (fun s => (s, 0)) (fun s => P.isUp s.1) _))
    have e1 : (fun s => (E.piece (φ s)).1) = P.componentOf := funext hcomp
    have e2 : (fun s => !!E.isUp (φ s).1) = fun s : P.Strand => P.isUp s.1 :=
      funext fun s => by rw [Bool.not_not, hup]
    rw [e1, e2]
  · have hb' : (E.piece (φ b)).1 = (E.piece (φ a)).1 := hab.symm
    show (E.walk (E.componentOf (φ a))).idxOf a.1 < (E.walk (E.componentOf (φ b))).idxOf b.1
    rw [show E.componentOf (φ b) = E.componentOf (φ a) from hb', hw]
    set c := E.componentOf (φ a)
    have hmem : ∀ t : P.Strand, E.componentOf (φ t) = c → t ∈ P.strandsAlong c := fun t ht =>
      (P.mem_strandsAlong_iff t c).2 ((hcomp t).symm.trans ht)
    have key : ∀ (i : ℕ) (h : i < (P.strandsAlong c).length) (h' : i < (P.walk c).length),
        ((P.strandsAlong c)[i]).1 = (P.walk c)[i] := fun i h h' => by
      simp [ParenthesizedDiagram.strandsAlong]
    obtain ⟨i, hi, hia⟩ := List.getElem_of_mem (hmem a rfl)
    obtain ⟨i', hi', hib⟩ := List.getElem_of_mem (hmem b hb')
    have hlen' : (P.strandsAlong c).length = (P.walk c).length := by
      simp [ParenthesizedDiagram.strandsAlong]
    rw [← hia, ← hib, key i hi (hlen' ▸ hi), key i' hi' (hlen' ▸ hi'),
      (P.nodup_walk c).idxOf_getElem, (P.nodup_walk c).idxOf_getElem]
    rw [show (E.piece (φ a)).1 = c from rfl] at hlt
    rw [← hia, ← hib] at hlt
    have gen : ∀ (d : DecidableEq P.Strand) (l : List P.Strand) (_ : l.Nodup) (j : ℕ)
        (h : j < l.length), @List.idxOf _ (@instBEqOfDecidableEq _ d) l[j] l = j :=
      fun d l hn j h =>
        @List.Nodup.idxOf_getElem _ (@instBEqOfDecidableEq _ d) inferInstance l hn j h
    rwa [gen _ _ (P.nodup_strandsAlong c), gen _ _ (P.nodup_strandsAlong c)] at hlt

/-- Its numbers of minima are the numbers of maxima. -/
theorem numMinima_eq_numMaxima_of_parenthesized (hl : E.levels = P.slices)
    (hw : E.walk = P.walk) (c : Fin k) : E.numMinima c = P.numMaxima c := by
  rw [← P.countP_cup_eq_numMaxima c]
  have hlen : E.levels.length = P.levels.length := by
    rw [hl]
    exact (List.length_map _).symm
  let g : ℕ → Bool := fun j => match (E.levels[j]?).map Kontsevich.Level.shape with
    | some (.cup _ i) => decide ((j, i) ∈ P.walk c)
    | _ => false
  have hP : ∀ j : ℕ, (P.levels[j]?) = (E.levels[j]?).map Kontsevich.Level.shape := fun j => by
    simp [ParenthesizedDiagram.levels, Kontsevich.Level.shapes, hl]
  calc E.numMinima c = (List.range E.levels.length).countP g := by
        rw [QTangleDecomposition.numMinima, ← List.map_coe_finRange_eq_range, List.countP_map]
        refine List.countP_congr fun j _ => ?_
        simp only [Function.comp_apply, g, List.getElem?_eq_getElem j.isLt, Option.map_some,
          Fin.getElem_fin, hw]
        cases E.levels[(j : ℕ)].shape <;> simp
    _ = (List.range P.levels.length).countP g := by rw [hlen]
    _ = _ := by
        rw [← List.map_coe_finRange_eq_range, List.countP_map]
        refine List.countP_congr fun j _ => ?_
        simp only [Function.comp_apply, g, ← hP, List.getElem?_eq_getElem j.isLt,
          Fin.getElem_fin]
        cases P.levels[(j : ℕ)] <;> simp

/-- **The value with `ν` on the components** of the diagram of a link: the combinatorial integral
with the powers of the inverse of the value at the hump joined to the circles. -/
theorem circleChords_withNu_of_parenthesized (hl : E.levels = P.slices) (ht : E.top = 1)
    (hw : E.walk = P.walk)
    (h0 : GradedCompletion.component (ChordAlgebra.degreePart R (Fin 3)) 0 Φ = 1)
    (m : Fin k → ℕ) :
    circleChords R (E.withNu Φ fun x => E.numMinima x + m x) =
      (List.finRange k).foldr (fun c z => Space.Completed.connectedSum c
          (Ring.inverse (ParenthesizedDiagram.humpValue Φ) ^ m c) z)
        (P.normalizedCombinatorialIntegral Φ) := by
  unfold QTangleDecomposition.withNu
  refine (circleChords_prod_beadOn_mul R Finset.univ.toList
    (fun x => nu Φ ^ (E.numMinima x + m x)) (E.compositeValue Φ)).trans ?_
  rw [circleChords_compositeValue_of_parenthesized Φ hl ht hw]
  refine (List.Perm.foldr_eq' (l₂ := List.finRange k)
      (f := fun x z => Space.Completed.connectedSum x
        (circleChords R (nu Φ ^ (E.numMinima x + m x))) z)
      ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange k)).2
        fun x => by simp)
      (fun i _ j _ z => Space.Completed.connectedSum_connectedSum_comm j i _ _ z) _).trans ?_
  rw [ParenthesizedDiagram.normalizedCombinatorialIntegral,
    ← Space.Completed.foldr_connectedSum_mul]
  refine congrArg (fun f => (List.finRange k).foldr f _) (funext fun c => funext fun z => ?_)
  have hpow : circleChords R (nu Φ ^ (E.numMinima c + m c)) =
      circleChords R (nu Φ) ^ (E.numMinima c + m c) := map_pow (circleChordsHom R) _ _
  rw [hpow, circleChords_nu Φ h0, numMinima_eq_numMaxima_of_parenthesized hl hw,
    Nat.add_comm, pow_add]

end Diagrams

end FiniteTypeFoundations

end
