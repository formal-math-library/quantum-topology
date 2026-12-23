/-
Records of two link diagrams side by side.
-/
import Canon.BarNatan.LinkCode
import Canon.BarNatan.Movie
import Canon.Lemmas.BarNatan.Splitting
import Canon.Lemmas.BarNatan.TangleComposite
import Canon.Lemmas.Knot.Beside.Frame

/-!
# Records side by side

A record of a link diagram is the union of the records of two link diagrams when its crossings
and its closed curves are those of the two, and its regions are theirs with the two outer regions
made one.  A union always exists, and two unions of the same records differ by a relabelling.

## Main definitions

* `BarNatan.OrientedTangleDiagram.Union`: a record is the union of two records.
* `BarNatan.OrientedTangleDiagram.Union.splitting`: its arcs split.
* `BarNatan.OrientedTangleDiagram.Union.toCodeUnion`: its code is the union of the codes.

## Main results

* `BarNatan.OrientedTangleDiagram.Union.isRelabelling`: unions of relabelled records differ by a
  relabelling.
* `BarNatan.OrientedTangleDiagram.exists_union`: any two records have a union.
-/

noncomputable section

namespace BarNatan

/-- The marked points of a diagram without ends, when its crossings are among those of another. -/
def crossingPoint {n m : ℕ} (f : Fin n → Fin m) (x : ArcEnd (Fin n) (fun _ => 4) 0) :
    ArcEnd (Fin m) (fun _ => 4) 0 :=
  Sum.map id (fun y => ⟨f y.1, y.2⟩) x

namespace OrientedTangleDiagram

/-- The record `Z` is the union of the records `X` and `Y`: its crossings and closed curves are
those of the two, with the same arcs, over strands and directions, and its regions are those of
the two, of which only the outer ones are made one. -/
structure Union (X Y Z : OrientedTangleDiagram []) where
  /-- The crossings of the union. -/
  crossing : Fin X.numCrossings ⊕ Fin Y.numCrossings ≃ Fin Z.numCrossings
  /-- The closed curves without crossings of the union. -/
  loop : Fin X.arcs.loops ⊕ Fin Y.arcs.loops ≃ Fin Z.arcs.loops
  /-- The regions of the first record. -/
  regionLeft : Fin X.regions → Fin Z.regions
  /-- The regions of the second record. -/
  regionRight : Fin Y.regions → Fin Z.regions
  regionLeft_injective : Function.Injective regionLeft
  regionRight_injective : Function.Injective regionRight
  region_eq_iff : ∀ a b, regionLeft a = regionRight b ↔ a = X.base none ∧ b = Y.base none
  region_surjective : ∀ c, (∃ a, regionLeft a = c) ∨ ∃ b, regionRight b = c
  base_eq : Z.base none = regionLeft (X.base none)
  pair_left : ∀ x, Z.arcs.pair (crossingPoint (crossing ∘ Sum.inl) x) =
    crossingPoint (crossing ∘ Sum.inl) (X.arcs.pair x)
  pair_right : ∀ x, Z.arcs.pair (crossingPoint (crossing ∘ Sum.inr) x) =
    crossingPoint (crossing ∘ Sum.inr) (Y.arcs.pair x)
  oddOver_left : ∀ c, Z.oddOver (crossing (Sum.inl c)) = X.oddOver c
  oddOver_right : ∀ c, Z.oddOver (crossing (Sum.inr c)) = Y.oddOver c
  start_left : ∀ x, Z.start (crossingPoint (crossing ∘ Sum.inl) x) = X.start x
  start_right : ∀ x, Z.start (crossingPoint (crossing ∘ Sum.inr) x) = Y.start x
  region_left : ∀ x, Z.region (crossingPoint (crossing ∘ Sum.inl) x) = regionLeft (X.region x)
  region_right : ∀ x, Z.region (crossingPoint (crossing ∘ Sum.inr) x) = regionRight (Y.region x)
  sides_left : ∀ l, Z.sides (loop (Sum.inl l)) = (X.sides l).map regionLeft
  sides_right : ∀ l, Z.sides (loop (Sum.inr l)) = (Y.sides l).map regionRight
  left_left : ∀ l, Z.left (loop (Sum.inl l)) = regionLeft (X.left l)
  left_right : ∀ l, Z.left (loop (Sum.inr l)) = regionRight (Y.left l)

namespace Union

variable {X Y Z X' Y' Z' : OrientedTangleDiagram []} (u : Union X Y Z)

/-- The outer regions are one. -/
theorem regionRight_base : u.regionRight (Y.base none) = Z.base none := by
  rw [u.base_eq, (u.region_eq_iff _ _).2 ⟨rfl, rfl⟩]

/-- The arcs of a union split. -/
def splitting : ArcDiagram.Splitting Z.arcs X.arcs Y.arcs where
  hole := u.crossing
  left _ := Equiv.refl _
  right _ := Equiv.refl _
  pair_eq := by
    rintro ((q | ⟨c, p⟩) | (q | ⟨c, p⟩))
    · exact q.elim0
    · refine (u.pair_left (Sum.inr ⟨c, p⟩)).trans ?_
      rcases hx : X.arcs.pair (Sum.inr ⟨c, p⟩) with q | ⟨c', p'⟩
      · exact q.elim0
      · simp only [Sum.map_inl, hx]
        rfl
    · exact q.elim0
    · refine (u.pair_right (Sum.inr ⟨c, p⟩)).trans ?_
      rcases hy : Y.arcs.pair (Sum.inr ⟨c, p⟩) with q | ⟨c', p'⟩
      · exact q.elim0
      · simp only [Sum.map_inr, hy]
        rfl
  loop := u.loop

/-- The union with the parts exchanged. -/
def swap : Union Y X Z where
  crossing := (Equiv.sumComm _ _).trans u.crossing
  loop := (Equiv.sumComm _ _).trans u.loop
  regionLeft := u.regionRight
  regionRight := u.regionLeft
  regionLeft_injective := u.regionRight_injective
  regionRight_injective := u.regionLeft_injective
  region_eq_iff a b := by rw [eq_comm, u.region_eq_iff, and_comm]
  region_surjective c := (u.region_surjective c).symm
  base_eq := u.regionRight_base.symm
  pair_left := u.pair_right
  pair_right := u.pair_left
  oddOver_left := u.oddOver_right
  oddOver_right := u.oddOver_left
  start_left := u.start_right
  start_right := u.start_left
  region_left := u.region_right
  region_right := u.region_left
  sides_left := u.sides_right
  sides_right := u.sides_left
  left_left := u.left_right
  left_right := u.left_left

theorem sign_left (c : Fin X.numCrossings) : Z.sign (u.crossing (Sum.inl c)) = X.sign c := by
  rw [sign, sign, u.oddOver_left, show Z.start (Sum.inr ⟨u.crossing (Sum.inl c), 0⟩) = _ from
    u.start_left (Sum.inr ⟨c, 0⟩), show Z.start (Sum.inr ⟨u.crossing (Sum.inl c), 1⟩) = _ from
    u.start_left (Sum.inr ⟨c, 1⟩)]

theorem sign_right (c : Fin Y.numCrossings) : Z.sign (u.crossing (Sum.inr c)) = Y.sign c :=
  u.swap.sign_left c

include u in
/-- Negative crossings add. -/
theorem numNegative_eq : Z.numNegative = X.numNegative + Y.numNegative := by
  simp only [numNegative, Finset.card_filter]
  rw [← u.crossing.sum_comp, Fintype.sum_sum_type]
  simp only [u.sign_left, u.sign_right]

include u in
/-- Positive crossings add. -/
theorem numPositive_eq : Z.numPositive = X.numPositive + Y.numPositive := by
  simp only [numPositive, Finset.card_filter]
  rw [← u.crossing.sum_comp, Fintype.sum_sum_type]
  simp only [u.sign_left, u.sign_right]

/-- The code of a union is the union of the codes. -/
def toCodeUnion : Knot.CodeUnion X.toCode Y.toCode Z.toCode where
  crossing := u.crossing
  loop := u.loop
  edge_inl c i := by
    refine (congrArg dartOf (u.pair_left (Sum.inr ⟨c, i⟩))).trans ?_
    change dartOf (crossingPoint _ _) =
      (u.crossing (Sum.inl (dartOf (X.arcs.pair (Sum.inr ⟨c, i⟩))).1),
        (dartOf (X.arcs.pair (Sum.inr ⟨c, i⟩))).2)
    rcases X.arcs.pair (Sum.inr ⟨c, i⟩) with q | ⟨c', p⟩
    · exact q.elim0
    · rfl
  edge_inr c i := by
    refine (congrArg dartOf (u.pair_right (Sum.inr ⟨c, i⟩))).trans ?_
    change dartOf (crossingPoint _ _) =
      (u.crossing (Sum.inr (dartOf (Y.arcs.pair (Sum.inr ⟨c, i⟩))).1),
        (dartOf (Y.arcs.pair (Sum.inr ⟨c, i⟩))).2)
    rcases Y.arcs.pair (Sum.inr ⟨c, i⟩) with q | ⟨c', p⟩
    · exact q.elim0
    · rfl
  isOver_inl c i := congrArg (decide (i = 1 ∨ i = 3) == ·) (u.oddOver_left c)
  isOver_inr c i := congrArg (decide (i = 1 ∨ i = 3) == ·) (u.oddOver_right c)
  out_inl c i := u.start_left (Sum.inr ⟨c, i⟩)
  out_inr c i := u.start_right (Sum.inr ⟨c, i⟩)

/-! ### Unions of relabelled records -/

/-- The renumbering of the crossings of unions of two records with renumbered crossings. -/
def crossingMap (v : Union X' Y' Z') (e : Fin X.numCrossings ≃ Fin X'.numCrossings)
    (f : Fin Y.numCrossings ≃ Fin Y'.numCrossings) :
    Fin Z.numCrossings ≃ Fin Z'.numCrossings :=
  (u.crossing.symm.trans (e.sumCongr f)).trans v.crossing

/-- The renumbering of the closed curves of unions of two records with renumbered curves. -/
def loopMap (v : Union X' Y' Z') (π : Fin X.arcs.loops ≃ Fin X'.arcs.loops)
    (ρ : Fin Y.arcs.loops ≃ Fin Y'.arcs.loops) : Fin Z.arcs.loops ≃ Fin Z'.arcs.loops :=
  (u.loop.symm.trans (π.sumCongr ρ)).trans v.loop

/-- The turn of the darts at the crossings of a union, from the turns on the parts. -/
def turnMap (r : Fin X.numCrossings → Fin 4) (s : Fin Y.numCrossings → Fin 4)
    (c : Fin Z.numCrossings) : Fin 4 :=
  Sum.elim r s (u.crossing.symm c)

theorem relabel_left (v : Union X' Y' Z') (e : Fin X.numCrossings ≃ Fin X'.numCrossings)
    (f : Fin Y.numCrossings ≃ Fin Y'.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (s : Fin Y.numCrossings → Fin 4) (x : ArcEnd (Fin X.numCrossings) (fun _ => 4) 0) :
    TangleDiagram.relabel (u.crossingMap v e f) (u.turnMap r s)
        (crossingPoint (u.crossing ∘ Sum.inl) x) =
      crossingPoint (v.crossing ∘ Sum.inl) (TangleDiagram.relabel e r x) := by
  rcases x with q | ⟨c, p⟩
  · exact q.elim0
  · simp [TangleDiagram.relabel, crossingPoint, crossingMap, turnMap]

theorem relabel_right (v : Union X' Y' Z') (e : Fin X.numCrossings ≃ Fin X'.numCrossings)
    (f : Fin Y.numCrossings ≃ Fin Y'.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (s : Fin Y.numCrossings → Fin 4) (x : ArcEnd (Fin Y.numCrossings) (fun _ => 4) 0) :
    TangleDiagram.relabel (u.crossingMap v e f) (u.turnMap r s)
        (crossingPoint (u.crossing ∘ Sum.inr) x) =
      crossingPoint (v.crossing ∘ Sum.inr) (TangleDiagram.relabel f s x) := by
  rcases x with q | ⟨c, p⟩
  · exact q.elim0
  · simp [TangleDiagram.relabel, crossingPoint, crossingMap, turnMap]

/-- Every marked point of a union is one of a part. -/
theorem exists_crossingPoint (x : ArcEnd (Fin Z.numCrossings) (fun _ => 4) 0) :
    (∃ y, x = crossingPoint (u.crossing ∘ Sum.inl) y) ∨
      ∃ y, x = crossingPoint (u.crossing ∘ Sum.inr) y := by
  rcases x with q | ⟨c, p⟩
  · exact q.elim0
  · obtain ⟨c | c, rfl⟩ := u.crossing.surjective c
    · exact .inl ⟨Sum.inr ⟨c, p⟩, rfl⟩
    · exact .inr ⟨Sum.inr ⟨c, p⟩, rfl⟩

/-- **Unions of relabelled records differ by a relabelling.** -/
theorem isRelabelling (v : Union X' Y' Z') {e : Fin X.numCrossings ≃ Fin X'.numCrossings}
    {r : Fin X.numCrossings → Fin 4} {π : Fin X.arcs.loops ≃ Fin X'.arcs.loops}
    {f : Fin Y.numCrossings ≃ Fin Y'.numCrossings} {s : Fin Y.numCrossings → Fin 4}
    {ρ : Fin Y.arcs.loops ≃ Fin Y'.arcs.loops} (hX : X.IsRelabelling X' e r π)
    (hY : Y.IsRelabelling Y' f s ρ) :
    Z.IsRelabelling Z' (u.crossingMap v e f) (u.turnMap r s) (u.loopMap v π ρ) := by
  classical
  obtain ⟨h1, h2, h3, eX, h4, h5, h6, h7⟩ := hX
  obtain ⟨k1, k2, k3, eY, k4, k5, k6, k7⟩ := hY
  have hbase : ∀ b, v.regionLeft (eX (X.base none)) = v.regionRight (eY b) ↔ b = Y.base none := by
    intro b
    rw [v.region_eq_iff, ← h5, ← eY.apply_eq_iff_eq, k5]
    simp
  -- the map of regions
  let G : Fin Z.regions → Fin Z'.regions := fun c =>
    if h : ∃ a, u.regionLeft a = c then v.regionLeft (eX h.choose)
    else v.regionRight (eY ((u.region_surjective c).resolve_left h).choose)
  have hG₁ : ∀ a, G (u.regionLeft a) = v.regionLeft (eX a) := by
    intro a
    have h : ∃ a', u.regionLeft a' = u.regionLeft a := ⟨a, rfl⟩
    simp only [G, dif_pos h]
    rw [u.regionLeft_injective h.choose_spec]
  have hG₂ : ∀ b, G (u.regionRight b) = v.regionRight (eY b) := by
    intro b
    by_cases h : ∃ a, u.regionLeft a = u.regionRight b
    · obtain ⟨ha, hb⟩ := (u.region_eq_iff _ _).1 h.choose_spec
      simp only [G, dif_pos h]
      rw [ha]
      exact (hbase b).2 hb
    · simp only [G, dif_neg h]
      rw [u.regionRight_injective ((u.region_surjective _).resolve_left h).choose_spec]
  have hbij : Function.Bijective G := by
    refine ⟨fun c c' hcc => ?_, fun d => ?_⟩
    · have mixed : ∀ a b, v.regionLeft (eX a) = v.regionRight (eY b) →
          u.regionLeft a = u.regionRight b := by
        intro a b hab
        obtain ⟨ha, hb⟩ := (v.region_eq_iff _ _).1 hab
        rw [h5] at ha
        rw [k5] at hb
        exact (u.region_eq_iff _ _).2 ⟨eX.injective ha, eY.injective hb⟩
      rcases u.region_surjective c with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
        rcases u.region_surjective c' with ⟨a', rfl⟩ | ⟨b', rfl⟩ <;>
          simp only [hG₁, hG₂] at hcc
      · rw [eX.injective (v.regionLeft_injective hcc)]
      · exact mixed _ _ hcc
      · exact (mixed _ _ hcc.symm).symm
      · rw [eY.injective (v.regionRight_injective hcc)]
    · rcases v.region_surjective d with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨u.regionLeft (eX.symm a), by rw [hG₁, Equiv.apply_symm_apply]⟩
      · exact ⟨u.regionRight (eY.symm b), by rw [hG₂, Equiv.apply_symm_apply]⟩
  refine ⟨fun x => ?_, fun c => ?_, fun x => ?_, Equiv.ofBijective G hbij, fun x => ?_, ?_,
    fun l => ?_, fun l => ?_⟩
  · rcases u.exists_crossingPoint x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [u.relabel_left v, v.pair_left, h1, u.pair_left, u.relabel_left v]
    · rw [u.relabel_right v, v.pair_right, k1, u.pair_right, u.relabel_right v]
  · obtain ⟨c | c, rfl⟩ := u.crossing.surjective c
    · simpa [crossingMap, turnMap, v.oddOver_left, u.oddOver_left] using h2 c
    · simpa [crossingMap, turnMap, v.oddOver_right, u.oddOver_right] using k2 c
  · rcases u.exists_crossingPoint x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [u.relabel_left v, v.start_left, h3, u.start_left]
    · rw [u.relabel_right v, v.start_right, k3, u.start_right]
  · rw [Equiv.ofBijective_apply]
    rcases u.exists_crossingPoint x with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [u.relabel_left v, v.region_left, h4, u.region_left, hG₁]
    · rw [u.relabel_right v, v.region_right, k4, u.region_right, hG₂]
  · rw [Equiv.ofBijective_apply, v.base_eq, u.base_eq, hG₁, h5]
  · obtain ⟨l | l, rfl⟩ := u.loop.surjective l
    · simp only [loopMap, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inl, v.sides_left, u.sides_left, h6, Sym2.map_map]
      exact Sym2.map_congr fun a _ => (hG₁ a).symm
    · simp only [loopMap, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply,
        Sum.map_inr, v.sides_right, u.sides_right, k6, Sym2.map_map]
      exact Sym2.map_congr fun b _ => (hG₂ b).symm
  · obtain ⟨l | l, rfl⟩ := u.loop.surjective l
    · simp [loopMap, v.left_left, u.left_left, h7, hG₁]
    · simp [loopMap, v.left_right, u.left_right, k7, hG₂]

end Union

/-! ### Existence -/

/-- The disk with two holes and no arcs. -/
def twoHoles : OrientedPlanarArcCode (Fin 2) (fun _ => ([] : List Bool)) [] :=
  OrientedPlanarArcCode.mk
    (PlanarArcCode.mk
      { pair := fun x => x
        pair_pair := fun _ => rfl
        pair_ne := fun x => Sum.elim (fun q : Fin 0 => q.elim0) (fun y => y.2.elim0) x
        loops := 0 }
      1 (fun _ => 0) (fun _ => 0) Fin.elim0)
    Fin.elim0 (fun l => l.elim0)

/-- Two families over the two indices, as one family. -/
def sumFinTwo (f : Fin 2 → ℕ) : Fin (f 0) ⊕ Fin (f 1) ≃ Fin (∑ i, f i) :=
  (Equiv.ofBijective
    (Sum.elim (fun x => (⟨0, x⟩ : Σ i, Fin (f i))) fun y => ⟨1, y⟩)
    ⟨by rintro (a | a) (b | b) h <;> simp at h ⊢ <;> exact h,
      by rintro ⟨i, x⟩; fin_cases i; exacts [⟨.inl x, rfl⟩, ⟨.inr x, rfl⟩]⟩).trans finSigmaFinEquiv

theorem sumFinTwo_symm_inl (f : Fin 2 → ℕ) (x : Fin (f 0)) :
    finSigmaFinEquiv.symm (sumFinTwo f (.inl x)) = ⟨0, x⟩ :=
  finSigmaFinEquiv.symm_apply_apply _

theorem sumFinTwo_symm_inr (f : Fin 2 → ℕ) (y : Fin (f 1)) :
    finSigmaFinEquiv.symm (sumFinTwo f (.inr y)) = ⟨1, y⟩ :=
  finSigmaFinEquiv.symm_apply_apply _

section Composite

open OrientedPlanarArcCode

variable (X Y : OrientedTangleDiagram [])

/-- The two records, placed into the two holes. -/
abbrev sides₂ : Fin 2 → OrientedTangleDiagram [] := ![X, Y]

instance : IsEmpty (twoHoles.SeamLoop (sides₂ X Y)) := by
  refine ⟨fun γ => ?_⟩
  obtain ⟨q, hq⟩ := γ
  induction q using Quotient.inductionOn with
  | _ z =>
    refine hq z rfl ?_
    rcases z with (q | ⟨i, p⟩) | ⟨i, p | y⟩ <;> first | exact q.elim0 | exact p.elim0 | rfl

theorem pair_composite {i : Fin 2} {m : ℕ} {J : twoHoles.PieceRegion (sides₂ X Y) → Fin m}
    (hJ : twoHoles.IsRegionGluing (sides₂ X Y) J) (ν) (c : Fin (sides₂ X Y i).numCrossings)
    (p : Fin 4) {c' : Fin (sides₂ X Y i).numCrossings} {p' : Fin 4}
    (h : (sides₂ X Y i).arcs.pair (Sum.inr ⟨c, p⟩) = Sum.inr ⟨c', p'⟩) :
    (twoHoles.composite (sides₂ X Y) J ν hJ).arcs.pair (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩) =
      Sum.inr ⟨finSigmaFinEquiv ⟨i, c'⟩, p'⟩ := by
  have hsymm : ArcDiagram.reindexEndSymm (ks := fun _ => 4) (k := 0) finSigmaFinEquiv
      (Sum.inr ⟨finSigmaFinEquiv ⟨i, c⟩, p⟩) =
        Sum.inr ⟨(⟨i, c⟩ : Σ i, Fin (sides₂ X Y i).numCrossings), p⟩ := by
    simp [ArcDiagram.reindexEndSymm]
  change ArcDiagram.reindexEnd _ ((twoHoles.toPlanarArcCode.toArcDiagram.subst
    fun i => (sides₂ X Y i).arcs).pair (ArcDiagram.reindexEndSymm _ _)) = _
  erw [hsymm]
  change ArcDiagram.reindexEnd _ (ArcDiagram.substProj _ (through _ _ _)) = _
  rw [through]
  have hz : ArcDiagram.substArc twoHoles.toPlanarArcCode.toArcDiagram
      (fun i => (sides₂ X Y i).arcs) (Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩) =
        Sum.inr ⟨i, Sum.inr ⟨c', p'⟩⟩ :=
    congrArg (fun w => Sum.inr (Sigma.mk i w)) h
  erw [hz, iterate_throughStep_fixed rfl]
  rfl

/-- The closed curves of the two records, among those of the composite. -/
def loopTwo (ν : Fin (Fintype.card (twoHoles.SeamLoop (sides₂ X Y))) ≃
      twoHoles.SeamLoop (sides₂ X Y)) :
    Fin (sides₂ X Y 0).arcs.loops ⊕ Fin (sides₂ X Y 1).arcs.loops ≃
    Fin (twoHoles.toPlanarArcCode.toArcDiagram.subst fun i => (sides₂ X Y i).arcs).loops :=
  (((sumFinTwo fun i => (sides₂ X Y i).arcs.loops).trans finSigmaFinEquiv.symm).trans
    ((Equiv.emptySum (Fin 0) _).symm.trans
      (Equiv.sumEmpty _ (twoHoles.SeamLoop (sides₂ X Y))).symm)).trans
    (twoHoles.loopKind (sides₂ X Y) ν).symm

theorem loopKind_loopTwo_inl (ν) (l : Fin (sides₂ X Y 0).arcs.loops) :
    loopTwo X Y ν (.inl l) = (twoHoles.loopKind (sides₂ X Y) ν).symm (.inl (.inr ⟨0, l⟩)) :=
  congrArg (fun y => (twoHoles.loopKind (sides₂ X Y) ν).symm (.inl (.inr y)))
    (sumFinTwo_symm_inl (fun i => (sides₂ X Y i).arcs.loops) l)

theorem loopKind_loopTwo_inr (ν) (l : Fin (sides₂ X Y 1).arcs.loops) :
    loopTwo X Y ν (.inr l) = (twoHoles.loopKind (sides₂ X Y) ν).symm (.inl (.inr ⟨1, l⟩)) :=
  congrArg (fun y => (twoHoles.loopKind (sides₂ X Y) ν).symm (.inl (.inr y)))
    (sumFinTwo_symm_inr (fun i => (sides₂ X Y i).arcs.loops) l)

/-- **Any two records have a union.** -/
theorem exists_union : ∃ Z, Nonempty (Union X Y Z) := by
  classical
  obtain ⟨m, J, hJ⟩ := twoHoles.exists_isRegionGluing (sides₂ X Y)
  have key : ∀ i a j b, J (Sum.inr ⟨i, a⟩) = J (Sum.inr ⟨j, b⟩) →
      (⟨i, a⟩ : Σ i, Fin (sides₂ X Y i).regions) = ⟨j, b⟩ ∨
        a = (sides₂ X Y i).base none ∧ b = (sides₂ X Y j).base none := by
    intro i a j b h
    by_cases ha : a = (sides₂ X Y i).base none
    · by_cases hb : b = (sides₂ X Y j).base none
      · exact .inr ⟨ha, hb⟩
      · have := hJ.2.2.2 (fun w => decide (w = Sum.inr ⟨j, b⟩)) (fun _ p => p.elim0)
          (fun k => by
            simp only [decide_eq_decide, reduceCtorEq, false_iff]
            intro e
            obtain ⟨rfl, e'⟩ := Sigma.mk.inj (Sum.inr_injective e)
            exact hb (eq_of_heq e').symm) _ _ h
        exact .inl (Sum.inr_injective (of_decide_eq_true (this.trans (decide_eq_true rfl))))
    · have := hJ.2.2.2 (fun w => decide (w = Sum.inr ⟨i, a⟩)) (fun _ p => p.elim0)
        (fun k => by
          simp only [decide_eq_decide, reduceCtorEq, false_iff]
          intro e
          obtain ⟨rfl, e'⟩ := Sigma.mk.inj (Sum.inr_injective e)
          exact ha (eq_of_heq e').symm) _ _ h
      exact .inl (Sum.inr_injective (of_decide_eq_true (this.symm.trans (decide_eq_true rfl)))).symm
  have hbase : ∀ i, J (Sum.inr ⟨i, (sides₂ X Y i).base none⟩) =
      J (Sum.inl (twoHoles.toPlanarArcCode.base none)) := fun i => (hJ.2.2.1 i).symm
  have hl := sumFinTwo_symm_inl fun i => (sides₂ X Y i).numCrossings
  have hr := sumFinTwo_symm_inr fun i => (sides₂ X Y i).numCrossings
  let ν := (Fintype.equivFin (twoHoles.SeamLoop (sides₂ X Y))).symm
  refine ⟨twoHoles.composite (sides₂ X Y) J ν hJ, ⟨{
    crossing := sumFinTwo fun i => (sides₂ X Y i).numCrossings
    loop := loopTwo X Y ν
    regionLeft := fun a => J (Sum.inr ⟨0, a⟩)
    regionRight := fun b => J (Sum.inr ⟨1, b⟩)
    regionLeft_injective := fun a a' h => ?_
    regionRight_injective := fun a a' h => ?_
    region_eq_iff := fun a b => ⟨fun h => ?_, ?_⟩
    region_surjective := fun c => ?_
    base_eq := (hbase 0).symm
    pair_left := ?_, pair_right := ?_
    oddOver_left := fun c => ?_, oddOver_right := fun c => ?_
    start_left := ?_, start_right := ?_
    region_left := ?_, region_right := ?_
    sides_left := fun l => ?_, sides_right := fun l => ?_
    left_left := fun l => ?_, left_right := fun l => ?_ }⟩⟩
  · rcases key 0 a 0 a' h with e | ⟨rfl, rfl⟩
    exacts [eq_of_heq (Sigma.mk.inj e).2, rfl]
  · rcases key 1 a 1 a' h with e | ⟨rfl, rfl⟩
    exacts [eq_of_heq (Sigma.mk.inj e).2, rfl]
  · exact (key 0 a 1 b h).resolve_left fun e => absurd (Sigma.mk.inj e).1 (by decide)
  · rintro ⟨rfl, rfl⟩
    exact (hbase 0).trans (hbase 1).symm
  · obtain ⟨w | ⟨i, a⟩, rfl⟩ := hJ.1 c
    · refine .inl ⟨X.base none, (hbase 0).trans (congrArg _ (congrArg Sum.inl ?_))⟩
      exact Subsingleton.elim (α := Fin 1) _ _
    · fin_cases i
      exacts [.inl ⟨a, rfl⟩, .inr ⟨a, rfl⟩]
  · rintro (q | ⟨c, p⟩)
    · exact q.elim0
    rcases h : X.arcs.pair (Sum.inr ⟨c, p⟩) with q | ⟨c', p'⟩
    · exact q.elim0
    exact pair_composite X Y (i := 0) hJ ν c p h
  · rintro (q | ⟨c, p⟩)
    · exact q.elim0
    rcases h : Y.arcs.pair (Sum.inr ⟨c, p⟩) with q | ⟨c', p'⟩
    · exact q.elim0
    exact pair_composite X Y (i := 1) hJ ν c p h
  · exact congrArg (fun y : Σ i, Fin (sides₂ X Y i).numCrossings =>
      (sides₂ X Y y.1).oddOver y.2) (hl c)
  · exact congrArg (fun y : Σ i, Fin (sides₂ X Y i).numCrossings =>
      (sides₂ X Y y.1).oddOver y.2) (hr c)
  · rintro (q | ⟨c, p⟩)
    · exact q.elim0
    exact congrArg (fun y : Σ i, Fin (sides₂ X Y i).numCrossings =>
      (sides₂ X Y y.1).start (Sum.inr ⟨y.2, p⟩)) (hl c)
  · rintro (q | ⟨c, p⟩)
    · exact q.elim0
    exact congrArg (fun y : Σ i, Fin (sides₂ X Y i).numCrossings =>
      (sides₂ X Y y.1).start (Sum.inr ⟨y.2, p⟩)) (hr c)
  · rintro (q | ⟨c, p⟩)
    · exact q.elim0
    exact congrArg (fun y : Σ i, Fin (sides₂ X Y i).numCrossings =>
      J (Sum.inr ⟨y.1, (sides₂ X Y y.1).region (Sum.inr ⟨y.2, p⟩)⟩)) (hl c)
  · rintro (q | ⟨c, p⟩)
    · exact q.elim0
    exact congrArg (fun y : Σ i, Fin (sides₂ X Y i).numCrossings =>
      J (Sum.inr ⟨y.1, (sides₂ X Y y.1).region (Sum.inr ⟨y.2, p⟩)⟩)) (hr c)
  · exact (congrArg (compositeSides hJ ν) (loopKind_loopTwo_inl X Y ν l)).trans
      (compositeSides_symm hJ ν (Sum.inl (Sum.inr _)))
  · exact (congrArg (compositeSides hJ ν) (loopKind_loopTwo_inr X Y ν l)).trans
      (compositeSides_symm hJ ν (Sum.inl (Sum.inr _)))
  · exact (congrArg (compositeLeft hJ ν) (loopKind_loopTwo_inl X Y ν l)).trans
      (compositeLeft_symm hJ ν (Sum.inl (Sum.inr _)))
  · exact (congrArg (compositeLeft hJ ν) (loopKind_loopTwo_inr X Y ν l)).trans
      (compositeLeft_symm hJ ν (Sum.inl (Sum.inr _)))

end Composite

end OrientedTangleDiagram

end BarNatan

end
