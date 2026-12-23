/-
Tests for third Reidemeister moves as steps of movies.
-/
import Canon.BarNatan.Movie.Sanity
import Canon.BarNatan.MovieCode
import Canon.ClarkMorrisonWalker.StepMap
import Canon.Export.LinkHom.ThirdMove
import Canon.Lemmas.BarNatan.MovieDegree
import Canon.Lemmas.BarNatan.RegionSubstExists
import Canon.Lemmas.Export.LinkHom.ClosedTriangle
import Mathlib.GroupTheory.Perm.Sign

namespace Export.ThirdMoveSanity

open BarNatan CategoryTheory ClosedTriangle

/-- The heights at which a step slides strands, if it does. -/
def slidHeights : ∀ {X Y : OrientedTangleDiagram []}, MovieStep X Y →
    Option (Equiv.Perm (Fin 3))
  | _, _, .act _ (.r3 h _ _ _) _ _ _ _ _ _ _ => some h
  | _, _, .act _ (.r3Inv h _ _ _) _ _ _ _ _ _ _ => some h
  | _, _, _ => none

/-- Whether a step slides strands starting with the triangle left of the lowest one. -/
def startsLeft : ∀ {X Y : OrientedTangleDiagram []}, MovieStep X Y → Bool
  | _, _, .act _ (.r3 h a b c) _ _ _ _ _ _ _ => triangleLeftOfLowest h a b c
  | _, _, .act _ (.r3Inv h a b c) _ _ _ _ _ _ _ => !triangleLeftOfLowest h a b c
  | _, _, _ => false

/-- Read off the picture: some side of the triangle, the region `6`, is a piece of a strand that
passes under at both its crossings and runs with the triangle on its left.  A strand leaving a
crossing at the dart `p` has on its left the region just after `p` counterclockwise. -/
def TriangleLeftOfUnder {s : List Bool} (T : OrientedTangleDiagram s) : Prop :=
  ∃ (c : Fin T.numCrossings) (p : Fin 4),
    (T.region (Sum.inr ⟨c, p + 1⟩) : ℕ) = 6 ∧ T.start (Sum.inr ⟨c, p⟩) = true ∧
      T.oddOver c = decide (p = 0 ∨ p = 2) ∧
      ((T.arcs.pair (Sum.inr ⟨c, p⟩)).elim (fun _ => false)
        fun q => T.oddOver q.1 == decide (q.2 = 0 ∨ q.2 = 2)) = true

instance {s : List Bool} (T : OrientedTangleDiagram s) : Decidable (TriangleLeftOfUnder T) :=
  inferInstanceAs (Decidable (∃ _, _))

/-- The side of the lowest strand is the one that the pictures show. -/
theorem triangleLeftOfLowest_iff : ∀ (h : Equiv.Perm (Fin 3)) (a b c : Bool),
    (triangleLeftOfLowest h a b c = true ↔
      TriangleLeftOfUnder (OrientedTangleDiagram.triangle h a b c)) ∧
    (triangleLeftOfLowest h a b c = true ↔
      ¬ TriangleLeftOfUnder (OrientedTangleDiagram.triangle' h a b c)) := by
  decide +kernel

/-- Every choice of heights occurs: the closed triangle slides at it and slides back. -/
theorem exists_closedTriangle (h : Equiv.Perm (Fin 3)) :
    ∃ (X Y : OrientedTangleDiagram []) (σ : MovieStep X Y) (τ : MovieStep Y X),
      IsThirdMove h σ τ ∧ slidHeights σ = some h ∧ slidHeights τ = some h ∧
        σ.toKnot.kind = .reidemeister ∧ τ.toKnot.kind = .reidemeister ∧
        X.numCrossings = 3 ∧ Y.numCrossings = 3 := by
  obtain ⟨_, J, ν, hJ⟩ := exists_numbering (OrientedTangleDiagram.triangle h true true true)
  obtain ⟨_, J', ν', hJ'⟩ := exists_numbering (OrientedTangleDiagram.triangle' h true true true)
  cases hs : triangleLeftOfLowest h true true true
  · exact ⟨_, _, .act code (.r3Inv h true true true) others J' ν' hJ' J ν hJ,
      .act code (.r3 h true true true) others J ν hJ J' ν' hJ',
      .slideBack true true true hs code others J ν hJ J' ν' hJ', rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨_, _, .act code (.r3 h true true true) others J ν hJ J' ν' hJ',
      .act code (.r3Inv h true true true) others J' ν' hJ' J ν hJ,
      .slide true true true hs code others J ν hJ J' ν' hJ', rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- On the closed triangle with all strands starting at the ends `0`, `1`, `2` the slide is the
move at the heights `h` if the strand `1` is the lowest, and otherwise the slide back is. -/
theorem closedTriangle_slide : ∀ (h : Equiv.Perm (Fin 3)) {m : ℕ}
    (J : code.PieceRegion (withActive (OrientedTangleDiagram.triangle h true true true) others) →
      Fin m)
    (ν : Fin (Fintype.card (code.SeamLoop
        (withActive (OrientedTangleDiagram.triangle h true true true) others))) ≃
      code.SeamLoop (withActive (OrientedTangleDiagram.triangle h true true true) others))
    (hJ : code.IsRegionGluing
      (withActive (OrientedTangleDiagram.triangle h true true true) others) J) {m' : ℕ}
    (J' : code.PieceRegion (withActive (OrientedTangleDiagram.triangle' h true true true) others) →
      Fin m')
    (ν' : Fin (Fintype.card (code.SeamLoop
        (withActive (OrientedTangleDiagram.triangle' h true true true) others))) ≃
      code.SeamLoop (withActive (OrientedTangleDiagram.triangle' h true true true) others))
    (hJ' : code.IsRegionGluing
      (withActive (OrientedTangleDiagram.triangle' h true true true) others) J'),
    if h 1 = 0 then
      IsThirdMove h (.act code (.r3 h true true true) others J ν hJ J' ν' hJ')
        (.act code (.r3Inv h true true true) others J' ν' hJ' J ν hJ)
    else
      IsThirdMove h (.act code (.r3Inv h true true true) others J' ν' hJ' J ν hJ)
        (.act code (.r3 h true true true) others J ν hJ J' ν' hJ') := by
  intro h m J ν hJ m' J' ν' hJ'
  have key : ∀ g : Equiv.Perm (Fin 3),
      triangleLeftOfLowest g true true true = decide (g 1 = 0) := by decide
  split_ifs with h1
  · exact .slide true true true (by rw [key]; exact decide_eq_true h1) code others J ν hJ J' ν' hJ'
  · exact .slideBack true true true (by rw [key]; exact decide_eq_false h1) code others J ν hJ J' ν'
      hJ'

/-- The heights are determined by the step, so a move at one height is not a move at another. -/
theorem heights_unique {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y}
    {τ τ' : MovieStep Y X} {h h' : Equiv.Perm (Fin 3)} (H : IsThirdMove h σ τ)
    (H' : IsThirdMove h' σ τ') : h = h' := by
  have key : ∀ {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y} {τ : MovieStep Y X}
      {h : Equiv.Perm (Fin 3)}, IsThirdMove h σ τ → slidHeights σ = some h := by
    intro _ _ _ _ _ H
    cases H <;> rfl
  exact Option.some_injective _ ((key H).symm.trans (key H'))

/-- A renumbering is no third move, and a birth is none either. -/
theorem not_of_slidHeights_none {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y}
    (hσ : slidHeights σ = none) (τ : MovieStep Y X) (h : Equiv.Perm (Fin 3)) :
    ¬ IsThirdMove h σ τ := by
  intro H
  cases H <;> exact Option.some_ne_none _ hσ

/-- A renumbering of a diagram is no third move. -/
theorem not_relabel {X Y : OrientedTangleDiagram []} (e : Fin X.numCrossings ≃ Fin Y.numCrossings)
    (r : Fin X.numCrossings → Fin 4) (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops)
    (hr : X.IsRelabelling Y e r π) (τ : MovieStep Y X) (h : Equiv.Perm (Fin 3)) :
    ¬ IsThirdMove h (.relabel e r π hr) τ :=
  not_of_slidHeights_none rfl τ h

/-- A move starts with the triangle left of the lowest strand and the step undoing it does not. -/
theorem startsLeft_eq {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y} {τ : MovieStep Y X}
    {h : Equiv.Perm (Fin 3)} (H : IsThirdMove h σ τ) :
    startsLeft σ = true ∧ startsLeft τ = false := by
  cases H with
  | slide a b c hs => exact ⟨hs, congrArg (!·) hs⟩
  | slideBack a b c hs => exact ⟨congrArg (!·) hs, hs⟩

/-- The step undoing a move is no move, so the two steps cannot be exchanged. -/
theorem not_swapped {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y} {τ : MovieStep Y X}
    {h h' : Equiv.Perm (Fin 3)} (H : IsThirdMove h σ τ) : ¬ IsThirdMove h' τ σ :=
  fun H' => Bool.false_ne_true ((startsLeft_eq H).2.symm.trans (startsLeft_eq H').1)

/-- The crossings of a diagram are counted disk by disk. -/
theorem sum_numCrossings {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
    {L L' : OrientedTangleDiagram s₀} (h : L.numCrossings = L'.numCrossings)
    (T : ∀ j, OrientedTangleDiagram (ss j)) :
    ∑ i, (withActive L T i).numCrossings = ∑ i, (withActive L' T i).numCrossings := by
  refine Fintype.sum_congr _ _ fun i => ?_
  induction i using Fin.cases with
  | zero => exact h
  | succ j => rfl

/-- Both sides of the slide have three crossings. -/
theorem numCrossings_triangle (h : Equiv.Perm (Fin 3)) (a b c : Bool) :
    (OrientedTangleDiagram.triangle h a b c).numCrossings = 3 ∧
      (OrientedTangleDiagram.triangle' h a b c).numCrossings = 3 :=
  ⟨rfl, rfl⟩

/-- A third move keeps the number of crossings and both steps are Reidemeister moves. -/
theorem numCrossings_eq {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y} {τ : MovieStep Y X}
    {h : Equiv.Perm (Fin 3)} (H : IsThirdMove h σ τ) :
    X.numCrossings = Y.numCrossings ∧ σ.toKnot.kind = .reidemeister ∧
      τ.toKnot.kind = .reidemeister := by
  cases H with
  | slide a b c hs D T =>
    obtain ⟨h₁, h₂⟩ := numCrossings_triangle h a b c
    exact ⟨sum_numCrossings (h₁.trans h₂.symm) T, rfl, rfl⟩
  | slideBack a b c hs D T =>
    obtain ⟨h₁, h₂⟩ := numCrossings_triangle h a b c
    exact ⟨sum_numCrossings (h₂.trans h₁.symm) T, rfl, rfl⟩

/-- The two diagrams of a third move draw the same oriented tangle, and so have equally many closed
components. -/
theorem mk_eq_mk {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y} {τ : MovieStep Y X}
    {h : Equiv.Perm (Fin 3)} (H : IsThirdMove h σ τ) :
    OrientedTangle.mk X = OrientedTangle.mk Y ∧
      X.toTangleDiagram.numClosed = Y.toTangleDiagram.numClosed := by
  have e : OrientedTangle.mk X = OrientedTangle.mk Y :=
    MovieSanity.mk_eq_of_movieStep σ (by cases H <;> rfl)
  exact ⟨e, congrArg OrientedTangle.numClosed e⟩

/-- A third move keeps the numbers of positive and of negative crossings. -/
theorem numPositive_eq {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y} {τ : MovieStep Y X}
    {h : Equiv.Perm (Fin 3)} (H : IsThirdMove h σ τ) :
    X.numPositive = Y.numPositive ∧ X.numNegative = Y.numNegative := by
  have hp : ∀ (g : Equiv.Perm (Fin 3)) (a b c : Bool),
      (OrientedTangleDiagram.triangle g a b c).numPositive =
        (OrientedTangleDiagram.triangle' g a b c).numPositive := by decide
  have hn : ∀ (g : Equiv.Perm (Fin 3)) (a b c : Bool),
      (OrientedTangleDiagram.triangle g a b c).numNegative =
        (OrientedTangleDiagram.triangle' g a b c).numNegative := by decide
  cases H with
  | slide a b c hs D T =>
    rw [numPositive_composite_withActive, numPositive_composite_withActive,
      D.numNegative_composite_withActive, D.numNegative_composite_withActive, hp, hn]
    exact ⟨rfl, rfl⟩
  | slideBack a b c hs D T =>
    rw [numPositive_composite_withActive, numPositive_composite_withActive,
      D.numNegative_composite_withActive, D.numNegative_composite_withActive, hp, hn]
    exact ⟨rfl, rfl⟩

/-- A homotopy equivalence that is a map of a move has a homotopy inverse that is a map of the
step undoing it. -/
theorem isStepMap_back {R : Type} [CommRing R] {ω : Rˣ} {X Y : OrientedTangleDiagram []}
    {σ : MovieStep X Y} {τ : MovieStep Y X} {h : Equiv.Perm (Fin 3)} (H : IsThirdMove h σ τ)
    (e : HomotopyEquiv (ClarkMorrisonWalker.recordComplex R ω X)
      (ClarkMorrisonWalker.recordComplex R ω Y))
    (he : ClarkMorrisonWalker.IsStepMap σ e.hom) :
    ∃ e' : HomotopyEquiv (ClarkMorrisonWalker.recordComplex R ω X)
        (ClarkMorrisonWalker.recordComplex R ω Y),
      e'.hom = e.hom ∧ ClarkMorrisonWalker.IsStepMap τ e'.inv := by
  cases H
  · obtain ⟨hω, hi⟩ := he
    exact ⟨e, rfl, hω, e.symm, rfl, hi⟩
  · obtain ⟨hω, e', he', hi⟩ := he
    exact ⟨e', he', hω, hi⟩

/-- The two configurations are told apart by the sign of the heights: at an even one the layer
orthogonal to the lowest strand is the one in which the apex is `1`-smoothed, so comes last. -/
theorem sign_eq_one_iff : ∀ h : Equiv.Perm (Fin 3), Equiv.Perm.sign h = 1 ↔
    ∀ v : Fin 3 → Bool, ClarkMorrisonWalker.Triangle.IsOrthogonal h v ↔
      v (ClarkMorrisonWalker.Triangle.apex h) = true := by
  unfold ClarkMorrisonWalker.Triangle.IsOrthogonal
  decide

/-- Reversing the heights gives the mirror image of the triangle and exchanges even with odd. -/
theorem mirror_heights : ∀ h : Equiv.Perm (Fin 3),
    (∀ i, (OrientedTangleDiagram.triangle (h.trans Fin.revPerm) true true true).oddOver i =
      !(OrientedTangleDiagram.triangle h true true true).oddOver i) ∧
    (Equiv.Perm.sign (h.trans Fin.revPerm) = 1 ↔ ¬ Equiv.Perm.sign h = 1) := by
  decide

/-- The record of the same diagram in which the crossing `e c` of `X` has the number `c`. -/
def renumbered {s : List Bool} (X : OrientedTangleDiagram s) (e : Equiv.Perm (Fin X.numCrossings)) :
    OrientedTangleDiagram s where
  numCrossings := X.numCrossings
  arcs := X.arcs.reindex e.symm
  oddOver c := X.oddOver (e c)
  regions := X.regions
  region x := X.region (ArcDiagram.reindexEndSymm e.symm x)
  base c := X.base (c.map e)
  sides := X.sides
  isRegions := ((PlanarArcCode.mk X.arcs X.regions X.region X.base X.sides
    X.isRegions).reindex e.symm).isRegions
  start x := X.start (ArcDiagram.reindexEndSymm e.symm x)
  start_pair x := by
    change X.start (ArcDiagram.reindexEndSymm e.symm
      (ArcDiagram.reindexEnd e.symm (X.arcs.pair _))) = _
    rw [ArcDiagram.reindexEndSymm_reindexEnd, X.start_pair]
  start_opp c p := X.start_opp (e c) p
  start_outer q := X.start_outer q
  left := X.left
  left_mem := X.left_mem

/-- A renumbered record is relabelled to the record itself, and the record to it. -/
theorem isRelabelling_renumbered {s : List Bool} (X : OrientedTangleDiagram s)
    (e : Equiv.Perm (Fin X.numCrossings)) :
    (renumbered X e).IsRelabelling X e (fun _ => 0) (Equiv.refl _) ∧
      X.IsRelabelling (renumbered X e) e.symm (fun _ => 0) (Equiv.refl _) := by
  have key : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) s.length,
      TangleDiagram.relabel e (fun _ => 0) x = ArcDiagram.reindexEndSymm e.symm x := by
    rintro (q | ⟨c, p⟩)
    · rfl
    · exact congrArg (fun p => (Sum.inr ⟨e c, p⟩ : ArcEnd (Fin X.numCrossings) (fun _ => 4)
        s.length)) (add_zero p)
  have key' : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) s.length,
      TangleDiagram.relabel e.symm (fun _ => 0) x =
      ArcDiagram.reindexEnd (ks := fun _ => 4) e.symm x := by
    rintro (q | ⟨c, p⟩)
    · rfl
    · exact congrArg (fun p => (Sum.inr ⟨e.symm c, p⟩ : ArcEnd (Fin X.numCrossings) (fun _ => 4)
        s.length)) (add_zero p)
  have back : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) s.length,
      ArcDiagram.reindexEndSymm e.symm (ArcDiagram.reindexEnd (ks := fun _ => 4) e.symm x) = x :=
    ArcDiagram.reindexEndSymm_reindexEnd e.symm
  have back' : ∀ x : ArcEnd (Fin X.numCrossings) (fun _ => 4) s.length,
      ArcDiagram.reindexEndSymm e.symm (TangleDiagram.relabel e.symm (fun _ => 0) x) = x := fun x =>
    (congrArg (ArcDiagram.reindexEndSymm e.symm) (key' x)).trans (back x)
  constructor
  · exact ⟨fun x => (congrArg X.arcs.pair (key x)).trans ((back _).symm.trans (key _).symm),
      fun c => (Bool.xor_false _).symm, fun x => congrArg X.start (key x), Equiv.refl _,
      fun x => congrArg X.region (key x), rfl, fun l => (congrFun Sym2.map_id _).symm, fun l => rfl⟩
  · exact ⟨fun x => (congrArg (fun y => ArcDiagram.reindexEnd (ks := fun _ => 4) e.symm
        (X.arcs.pair y)) (back' x)).trans (key' _).symm,
      fun c => (congrArg X.oddOver (e.apply_symm_apply c)).trans (Bool.xor_false _).symm,
      fun x => congrArg X.start (back' x), Equiv.refl _, fun x => congrArg X.region (back' x), rfl,
      fun l => (congrFun Sym2.map_id _).symm, fun l => rfl⟩

/-- The low, the middle and the high crossing of a triangle, numbered `0`, `1`, `2`: those of the
lowest strand with the middle one and with the highest one, and that of the two upper strands. -/
def crossingAt (h : Equiv.Perm (Fin 3)) (r : Fin 3) : Fin 3 := Fin.rev (h.symm (Fin.rev r))

/-- The strands at the crossings `0`, `1`, `2` of the triangle are `0`, `1` and `0`, `2` and `1`,
`2`; the heights of those at the low, middle and high crossing add up to one, two and three. -/
theorem heights_crossingAt : ∀ (h : Equiv.Perm (Fin 3)) (r : Fin 3),
    (h (![0, 0, 1] (crossingAt h r)) : ℕ) + h (![1, 2, 2] (crossingAt h r)) = r + 1 := by
  decide

/-- **The order of the source.**  Between two renumberings of the crossings every third move is the
move of the source: before it the crossings of the triangle come in the order middle, low, high and
after it in the order low, middle, high. -/
theorem exists_sourceOrder {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y}
    {τ : MovieStep Y X} {h : Equiv.Perm (Fin 3)} (H : IsThirdMove h σ τ) :
    ∃ (hX : 3 ≤ X.numCrossings) (hY : 3 ≤ Y.numCrossings) (X₀ Y₀ : OrientedTangleDiagram [])
      (e : Fin X₀.numCrossings ≃ Fin X.numCrossings) (e' : Fin Y.numCrossings ≃ Fin Y₀.numCrossings)
      (π : Fin X₀.arcs.loops ≃ Fin X.arcs.loops) (π' : Fin Y.arcs.loops ≃ Fin Y₀.arcs.loops),
      X₀.IsRelabelling X e (fun _ => 0) π ∧ Y.IsRelabelling Y₀ e' (fun _ => 0) π' ∧
        (∀ n, (e.symm (Fin.castLE hX (crossingAt h (![1, 0, 2] n))) : ℕ) = n) ∧
        ∀ n, (e' (Fin.castLE hY (crossingAt h n)) : ℕ) = n := by
  have three : ∀ {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool} (L : OrientedTangleDiagram s₀)
      (T : ∀ j, OrientedTangleDiagram (ss j)), L.numCrossings = 3 →
      3 ≤ ∑ i, (withActive L T i).numCrossings := fun L T hL => by
    rw [Fin.sum_univ_succ]
    exact hL.symm.le.trans (Nat.le_add_right _ _)
  have hXY : 3 ≤ X.numCrossings ∧ 3 ≤ Y.numCrossings := by
    cases H <;> exact ⟨three _ _ rfl, three _ _ rfl⟩
  obtain ⟨hX, hY⟩ := hXY
  let rank : Equiv.Perm (Fin 3) := Fin.revPerm.trans (h.symm.trans Fin.revPerm)
  let f : Equiv.Perm (Fin X.numCrossings) :=
    Equiv.Perm.extendDomain ((Equiv.swap 0 1).trans rank) (Fin.castLEquiv hX)
  let g : Equiv.Perm (Fin Y.numCrossings) := Equiv.Perm.extendDomain rank (Fin.castLEquiv hY)
  have hf : ∀ n, f (Fin.castLE hX n) = Fin.castLE hX (crossingAt h (Equiv.swap 0 1 n)) := fun n =>
    Equiv.Perm.extendDomain_apply_image _ (Fin.castLEquiv hX) n
  have hg : ∀ n, g (Fin.castLE hY n) = Fin.castLE hY (crossingAt h n) := fun n =>
    Equiv.Perm.extendDomain_apply_image _ (Fin.castLEquiv hY) n
  have hs : ∀ n : Fin 3, ![1, 0, 2] n = Equiv.swap 0 1 n := by decide
  refine ⟨hX, hY, renumbered X f, renumbered Y g, f, g.symm, Equiv.refl _, Equiv.refl _,
    (isRelabelling_renumbered X f).1, (isRelabelling_renumbered Y g).2, fun n => ?_, fun n => ?_⟩
  · rw [hs, ← hf]
    exact congrArg Fin.val (f.symm_apply_apply _)
  · rw [← hg]
    exact congrArg Fin.val (g.symm_apply_apply _)

end Export.ThirdMoveSanity
