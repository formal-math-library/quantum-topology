/-
The surfaces of the entries of a third move, as surfaces of links between marked points.
-/
import Canon.Bridge.Proofs.BarNatan.TriangleTables
import Canon.Bridge.Proofs.BarNatan.TriangleStep
import Canon.Bridge.Proofs.BarNatan.TransferLinks
import Canon.Bridge.Proofs.BarNatan.HoleSigns
import Canon.Bridge.Proofs.BarNatan.ActLabelled

/-!
# The surfaces at the triangle of a third move

The entries that the retractions and the identification of a third move have outside the
contracted states are disks in the hole.  In the composites these span the surfaces of four
families of links: the two tables of darts, the identity off the circle of the triangle, and the
table with the bigon followed by the points off that circle of the second triangle.

## Main definitions and results

* `BarNatan.ArcDiagram.IsTracedTo`: a dart is followed along a smoothing to an end;
* `BarNatan.Smoothing.JoinsArcs`: the disks between two smoothings join no more than their arcs;
* `BarNatan.OrientedPlanarArcCode.codeEntry_headEntry_disks`: such disks, read on the codes;
* `BarNatan.OrientedPlanarArcCode.linksKinds_bigon`, `linksKinds_isotopy`, `linksKinds_circle`,
  `linksKinds_throughCircle`: the four families;
* `BarNatan.OrientedPlanarArcCode.codeEntry_disks_bigon` and the following: their surfaces.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace BarNatan

open CategoryTheory ArcDiagram

namespace ArcDiagram

variable {n k : ℕ}

/-- The other dart on the arc at a crossing in a smoothing. -/
def turnDart (O : Fin n → Smoothing 4) (x : Σ _ : Fin n, Fin 4) : Σ _ : Fin n, Fin 4 :=
  ⟨x.1, (O x.1).pair x.2⟩

/-- One step along a curve: the arc of the diagram, then that at the crossing reached. -/
def arcStep (P : Fin k ⊕ (Σ _ : Fin n, Fin 4) → Fin k ⊕ (Σ _ : Fin n, Fin 4))
    (O : Fin n → Smoothing 4) (x : Σ _ : Fin n, Fin 4) : Σ _ : Fin n, Fin 4 :=
  match P (Sum.inr x) with
  | Sum.inl _ => x
  | Sum.inr y => turnDart O y

/-- In at most two steps to one of the two sides the curve of the dart comes to the end. -/
abbrev IsTracedTo (P : Fin k ⊕ (Σ _ : Fin n, Fin 4) → Fin k ⊕ (Σ _ : Fin n, Fin 4))
    (O : Fin n → Smoothing 4) (x : Σ _ : Fin n, Fin 4) (q : Fin k) : Prop :=
  P (Sum.inr ((arcStep P O)^[2] x)) = Sum.inl q ∨
    P (Sum.inr ((arcStep P O)^[2] (turnDart O x))) = Sum.inl q

variable (A : ArcDiagram (Fin n) (fun _ => 4) k) (O : Fin n → Smoothing 4)

/-- A dart and the other one on its arc at the crossing lie on one curve. -/
theorem smoothingCurve_turnDart (x : Σ _ : Fin n, Fin 4) :
    (A.smoothingCurve O).r (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inr (turnDart O x))) :=
  (curveSetoid_iff_eqvGen _ _ _ _).2
    (.trans _ (Sum.inr ⟨x.1, Sum.inl x.2⟩) _ (.rel _ _ (.inr rfl))
      (.trans _ (Sum.inr ⟨x.1, Sum.inl ((O x.1).pair x.2)⟩) _ (.rel _ _ (.inl rfl))
        (.rel _ _ (.inr rfl))))

/-- A dart and the point at the other end of its arc lie on one curve. -/
theorem smoothingCurve_arc {x : Σ _ : Fin n, Fin 4} {w : Fin k ⊕ (Σ _ : Fin n, Fin 4)}
    (h : A.pair (Sum.inr x) = w) : (A.smoothingCurve O).r (Sum.inl (Sum.inr x)) (Sum.inl w) :=
  (curveSetoid_iff_eqvGen _ _ _ _).2 (.rel _ _ (.inl (congrArg Sum.inl h.symm)))

/-- Steps stay on the curve. -/
theorem smoothingCurve_arcStep (x : Σ _ : Fin n, Fin 4) (m : ℕ) :
    (A.smoothingCurve O).r (Sum.inl (Sum.inr x))
      (Sum.inl (Sum.inr ((arcStep A.pair O)^[m] x))) := by
  induction m with
  | zero => exact (A.smoothingCurve O).refl _
  | succ m ih =>
    refine (A.smoothingCurve O).trans ih ?_
    rw [Function.iterate_succ_apply']
    generalize (arcStep A.pair O)^[m] x = y
    rcases e : A.pair (Sum.inr y) with q | z
    · rw [show arcStep A.pair O y = y by simp only [arcStep, e]]
    · rw [show arcStep A.pair O y = turnDart O z by simp only [arcStep, e]]
      exact (A.smoothingCurve O).trans (A.smoothingCurve_arc O e) (A.smoothingCurve_turnDart O z)

/-- The end that the curve of the dart comes to in at most two steps to one of the two sides. -/
def tracedEnd (P : Fin k ⊕ (Σ _ : Fin n, Fin 4) → Fin k ⊕ (Σ _ : Fin n, Fin 4))
    (O : Fin n → Smoothing 4) (x : Σ _ : Fin n, Fin 4) : Option (Fin k) :=
  match P (Sum.inr ((arcStep P O)^[2] x)) with
  | .inl q => some q
  | .inr _ =>
    match P (Sum.inr ((arcStep P O)^[2] (turnDart O x))) with
    | .inl q => some q
    | .inr _ => none

omit A in
/-- The end that is found is one that the dart is traced to. -/
theorem isTracedTo_of_tracedEnd
    {P : Fin k ⊕ (Σ _ : Fin n, Fin 4) → Fin k ⊕ (Σ _ : Fin n, Fin 4)} {x : Σ _ : Fin n, Fin 4}
    {q : Fin k} (h : tracedEnd P O x = some q) : IsTracedTo P O x q := by
  rcases e : P (Sum.inr ((arcStep P O)^[2] x)) with q' | y
  · simp only [tracedEnd, e, Option.some.injEq] at h
    exact .inl (e.trans (congrArg Sum.inl h))
  · rcases e' : P (Sum.inr ((arcStep P O)^[2] (turnDart O x))) with q' | z
    · simp only [tracedEnd, e, e', Option.some.injEq] at h
      exact .inr (e'.trans (congrArg Sum.inl h))
    · simp only [tracedEnd, e, e', reduceCtorEq] at h

/-- A dart that is followed to an end lies on its curve. -/
theorem smoothingCurve_of_isTracedTo {x : Σ _ : Fin n, Fin 4} {q : Fin k}
    (h : IsTracedTo A.pair O x q) :
    (A.smoothingCurve O).r (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inl q)) := by
  rcases h with h | h
  · exact (A.smoothingCurve O).trans (A.smoothingCurve_arcStep O x 2) (A.smoothingCurve_arc O h)
  · exact (A.smoothingCurve O).trans (A.smoothingCurve_turnDart O x)
      ((A.smoothingCurve O).trans (A.smoothingCurve_arcStep O _ 2) (A.smoothingCurve_arc O h))

/-- The curves through a set of darts closed under arcs and turns have no end. -/
theorem not_smoothingCurve_of_closed {S : (Σ _ : Fin n, Fin 4) → Prop}
    (hturn : ∀ x, S x → S (turnDart O x))
    (harc : ∀ x, S x → ∃ y, A.pair (Sum.inr x) = Sum.inr y ∧ S y) {x : Σ _ : Fin n, Fin 4}
    (hx : S x) (q : Fin k) :
    ¬ (A.smoothingCurve O).r (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inl q)) := by
  intro h
  let In : SubstEnd (Fin n) (fun _ => 4) k (fun _ => Fin 0) (fun _ i => i.elim0) → Prop := fun w =>
    (∃ y, w = Sum.inl (Sum.inr y) ∧ S y) ∨ ∃ y, w = Sum.inr ⟨y.1, Sum.inl y.2⟩ ∧ S y
  have ha : ∀ w, In w → In (substArc A (fun c => (O c).toArcDiagram) w) := by
    rintro w (⟨y, rfl, hy⟩ | ⟨y, rfl, hy⟩)
    · obtain ⟨z, e, hz⟩ := harc y hy
      exact .inl ⟨z, congrArg Sum.inl e, hz⟩
    · exact .inr ⟨turnDart O y, rfl, hturn y hy⟩
  have hb : ∀ w, In w → In (substSeam w) := by
    rintro w (⟨y, rfl, hy⟩ | ⟨y, rfl, hy⟩)
    · exact .inr ⟨y, rfl, hy⟩
    · exact .inl ⟨y, rfl, hy⟩
  have key : ∀ u v, (A.smoothingCurve O).r u v → (In u ↔ In v) := fun u v huv => by
    have h' := (curveSetoid_iff_eqvGen _ _ _ _).1 huv
    clear huv
    induction h' with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact ⟨ha u, fun hv => by simpa only [substArc_involutive _ _ u] using ha _ hv⟩
      · exact ⟨hb u, fun hv => by simpa only [substSeam_involutive u] using hb _ hv⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rcases (key _ _ h).1 (.inl ⟨x, rfl, hx⟩) with ⟨y, e, -⟩ | ⟨y, e, -⟩
  · exact Sum.inl_ne_inr (Sum.inl_injective e)
  · exact Sum.inl_ne_inr e

end ArcDiagram

namespace Smoothing

/-- The disks between the smoothings have the degree of disks and join only what their arcs
do. -/
abbrev JoinsArcs {k : ℕ} (O O' : Smoothing k) : Prop :=
  (Fintype.card (O.Loop ⊕ O'.Loop) : ℤ) ≤ (Cobordism.disks O O').degree + 1 ∧
    ∀ i, O'.pair (O.pair i) = O.pair (O'.pair i)

/-- Ports on one disk are joined by the arcs. -/
theorem JoinsArcs.rel_cases {k : ℕ} {O O' : Smoothing k} (h : O.JoinsArcs O')
    {x y : Port O O'} (hxy : (Cobordism.disks O O').rel.r x y) :
    x = y ∨ ∃ q q', x = Sum.inl q ∧ y = Sum.inl q' ∧
      (q' = q ∨ q' = O.pair q ∨ q' = O'.pair q ∨ q' = O.pair (O'.pair q)) := by
  rcases x with i | l
  · rcases y with j | l
    · refine .inr ⟨i, j, rfl, rfl, ?_⟩
      obtain ⟨n, hn⟩ := Smoothing.sameCircle_of_circleStart_eq (Sum.inl_injective hxy)
      have ht : ∀ m, (O.turn O')^[m] i = i ∨ (O.turn O')^[m] i = O.pair (O'.pair i) := by
        intro m
        induction m with
        | zero => exact .inl rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply']
          rcases ih with e | e <;> rw [e]
          · exact .inr (h.2 i)
          · refine .inl ?_
            show O'.pair (O.pair (O.pair (O'.pair i))) = i
            rw [O.pair_pair, O'.pair_pair]
      rcases hn with rfl | rfl <;> rcases ht n with e | e <;> rw [e]
      · exact .inl rfl
      · exact .inr (.inr (.inr rfl))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl (O.pair_pair _)))
    · exact absurd hxy Sum.inl_ne_inr
  · rcases y with j | l'
    · exact absurd hxy Sum.inr_ne_inl
    · exact .inl (congrArg Sum.inr (Sum.inr_injective hxy))

/-- The condition depends on the models only. -/
theorem joinsArcs_of_isModel {k : ℕ} {T T' : TangleDiagram k} {V : T.State → Smoothing k}
    {V' : T'.State → Smoothing k} (hV : T.IsModel V) (hV' : T'.IsModel V') {s : T.State}
    {t : T'.State} (h : (V (T.overState s)).JoinsArcs (V' (T'.overState t))) :
    (T.smoothing s).JoinsArcs (T'.smoothing t) := by
  rw [T.smoothing_eq_overState s, T'.smoothing_eq_overState t]
  refine ⟨?_, fun i => ?_⟩
  · have hd := Cobordism.degree_transport (hV.iso (T.overState s)) (hV'.iso (T'.overState t))
      (Cobordism.disks _ _)
    have hdisks : (Cobordism.disks _ _).transport (hV.iso (T.overState s))
        (hV'.iso (T'.overState t)) = Cobordism.disks _ _ := Cobordism.transport_disksOfGenus _ _ 0
    rw [hdisks] at hd
    rw [Fintype.card_sum, (hV _).2, (hV' _).2, ← Fintype.card_sum, ← hd]
    exact h.1
  · rw [(hV' _).1, (hV _).1, (hV _).1, (hV' _).1]
    exact h.2 i

end Smoothing

namespace TangleDiagram

variable {k : ℕ} {T : TangleDiagram k} {V : T.State → Smoothing k} (hV : T.IsModel V)

include hV in
/-- A smoothing has the arcs of its model. -/
theorem IsModel.pair_smoothing (s : T.State) (q : Fin k) :
    (T.smoothing s).pair q = (V (T.overState s)).pair q := by
  rw [T.smoothing_eq_overState s]
  exact (hV _).1 q

include hV in
/-- A smoothing has as many loops as its model. -/
theorem IsModel.isEmpty_loop (s : T.State) (h : Fintype.card (V (T.overState s)).Loop = 0) :
    IsEmpty (T.smoothing s).Loop := by
  rw [T.smoothing_eq_overState s]
  exact Fintype.card_eq_zero_iff.1 ((hV _).2.trans h)

end TangleDiagram

namespace OrientedTangleDiagram

open TriangleEntryValues (oddOver_cases)

variable (o : Fin 3 → Bool)

/-- The smoothings at the three crossings in a state. -/
abbrev cornerSmoothings (u : Fin 3 → Bool) : Fin 3 → Smoothing 4 :=
  fun c => crossingSmoothing (o c) (u c)

/-- The six darts at the ends of the sides. -/
abbrev IsSideDart (x : Σ _ : Fin 3, Fin 4) : Prop :=
  ∃ i, x = frameLeave o i ∨ x = frameEnd o i

/-- A table sends every dart to one on the arc to one end, at every end. -/
abbrev KeepsEnds (f : (Σ _ : Fin 3, Fin 4) → Σ _ : Fin 3, Fin 4) (u t : Fin 3 → Bool) : Prop :=
  (∀ x, ∃ q, IsTracedTo firstArc (cornerSmoothings o u) x q ∧
      IsTracedTo secondArc (cornerSmoothings o t) (f x) q) ∧
    ∀ q, ∃ x, IsTracedTo firstArc (cornerSmoothings o u) x q ∧
      IsTracedTo secondArc (cornerSmoothings o t) (f x) q

/-- A set of darts is the circle through one of them in a smoothing, and the other darts reach
the same ends in another one. -/
abbrev IsCircleAt (P : Fin 6 ⊕ (Σ _ : Fin 3, Fin 4) → Fin 6 ⊕ (Σ _ : Fin 3, Fin 4))
    (S : (Σ _ : Fin 3, Fin 4) → Prop) (x₀ : Σ _ : Fin 3, Fin 4) (u t : Fin 3 → Bool) : Prop :=
  (∀ x, S x → S (turnDart (cornerSmoothings o u) x) ∧ ∃ y, P (Sum.inr x) = Sum.inr y ∧ S y) ∧
    S x₀ ∧
    (∀ x, S x → ∃ m : Fin 5, (arcStep P (cornerSmoothings o u))^[m] x₀ = x ∨
      (arcStep P (cornerSmoothings o u))^[m] (turnDart (cornerSmoothings o u) x₀) = x) ∧
    ∀ x, S x ∨ ∃ q, IsTracedTo P (cornerSmoothings o t) x q ∧
      IsTracedTo P (cornerSmoothings o u) x q

/-- A table keeps the ends once the end found for each dart is one of its image, and at every
end the dart there and its image are traced to that end. -/
theorem keepsEnds_of_tracedEnd {f : (Σ _ : Fin 3, Fin 4) → Σ _ : Fin 3, Fin 4}
    {u t : Fin 3 → Bool}
    (h : ∀ x, (tracedEnd firstArc (cornerSmoothings o u) x).elim false
      (fun q => decide (IsTracedTo secondArc (cornerSmoothings o t) (f x) q)) = true)
    (h' : ∀ q, (firstArc (Sum.inl q)).elim (fun _ => false)
      (fun x => decide (IsTracedTo firstArc (cornerSmoothings o u) x q ∧
        IsTracedTo secondArc (cornerSmoothings o t) (f x) q)) = true) :
    KeepsEnds o f u t := by
  refine ⟨fun x => ?_, fun q => ?_⟩
  · have hx := h x
    rcases e : tracedEnd firstArc (cornerSmoothings o u) x with _ | q <;>
      simp only [e, Option.elim] at hx
    · exact absurd hx Bool.false_ne_true
    · exact ⟨q, isTracedTo_of_tracedEnd _ e, of_decide_eq_true hx⟩
  · have hq := h' q
    rcases e : firstArc (Sum.inl q) with _ | x <;> simp only [e, Sum.elim_inl, Sum.elim_inr] at hq
    · exact absurd hq Bool.false_ne_true
    · exact ⟨x, of_decide_eq_true hq⟩

variable {o}

/-- The arcs of the first diagram as a table. -/
def firstTable : Fin 6 ⊕ (Σ _ : Fin 3, Fin 4) → Fin 6 ⊕ (Σ _ : Fin 3, Fin 4) :=
  Sum.elim (fun q => Sum.inr (![⟨1, 0⟩, ⟨2, 0⟩, ⟨2, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 3⟩] q))
    fun x => (![![.inr ⟨1, 2⟩, .inr ⟨2, 2⟩, .inl 3, .inl 4],
      ![.inl 0, .inr ⟨2, 3⟩, .inr ⟨0, 0⟩, .inl 5], ![.inl 1, .inl 2, .inr ⟨0, 1⟩, .inr ⟨1, 1⟩]] :
        Fin 3 → Fin 4 → Fin 6 ⊕ (Σ _ : Fin 3, Fin 4)) x.1 x.2

/-- The arcs of the second diagram as a table. -/
def secondTable : Fin 6 ⊕ (Σ _ : Fin 3, Fin 4) → Fin 6 ⊕ (Σ _ : Fin 3, Fin 4) :=
  Sum.elim (fun q => Sum.inr (![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 2⟩, ⟨2, 3⟩] q))
    fun x => (![![.inl 0, .inl 1, .inr ⟨1, 0⟩, .inr ⟨2, 0⟩],
      ![.inr ⟨0, 2⟩, .inl 2, .inl 3, .inr ⟨2, 1⟩], ![.inr ⟨0, 3⟩, .inr ⟨1, 3⟩, .inl 4, .inl 5]] :
        Fin 3 → Fin 4 → Fin 6 ⊕ (Σ _ : Fin 3, Fin 4)) x.1 x.2

/-- The arcs of the first diagram are those of the table. -/
theorem firstArc_eq : firstArc = firstTable :=
  funext (by decide +kernel : ∀ z, firstArc z = firstTable z)

/-- The arcs of the second diagram are those of the table. -/
theorem secondArc_eq : secondArc = secondTable :=
  funext (by decide +kernel : ∀ z, secondArc z = secondTable z)

set_option maxRecDepth 100000 in
/-- The table with the bigon at the state opposite to the circle. -/
theorem keepsEnds_bigonDart (hv : o 0 = o 1 ∨ o 1 = o 2) :
    KeepsEnds o (bigonDart o) (triangleOpposite o) (triangleOpposite o) := by
  refine keepsEnds_of_tracedEnd o ?_ ?_ <;>
    (rw [firstArc_eq]; rw [secondArc_eq]
     revert o; decide +kernel)

set_option maxRecDepth 100000 in
/-- The other table where the apex has the smoothing other than in the state with the circle. -/
theorem keepsEnds_isotopyDart (hv : o 0 = o 1 ∨ o 1 = o 2) (u : Fin 3 → Bool)
    (hu : u (triangleApex o) ≠ triangleCircle o (triangleApex o)) :
    KeepsEnds o (isotopyDart o) u (triangleIdent o u) := by
  refine keepsEnds_of_tracedEnd o ?_ ?_ <;>
    (rw [firstArc_eq]; rw [secondArc_eq]
     revert o u; decide +kernel)

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 1024 in
/-- The circle of the first triangle. -/
theorem isCircleAt_first (hv : o 0 = o 1 ∨ o 1 = o 2) :
    IsCircleAt o firstArc (IsSideDart o) (frameEnd o 1) (triangleCircle o)
      (triangleOpposite o) := by
  rw [firstArc_eq]
  revert o
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxSize 1024 in
/-- The circle of the second triangle. -/
theorem isCircleAt_second (hv : o 0 = o 1 ∨ o 1 = o 2) :
    IsCircleAt o secondArc (fun x => IsSideDart o (triangleFlip x))
      (triangleFlip (frameEnd o 1)) (triangleCircle o) (triangleOpposite o) := by
  rw [secondArc_eq]
  revert o
  decide +kernel

set_option maxRecDepth 100000 in
/-- The disks at the state with the circle, on the models. -/
theorem joinsArcs_models_circle (hv : o 0 = o 1 ∨ o 1 = o 2) :
    let p := fun c => triangleOpposite o c == o c
    let s := fun c => triangleCircle o c == o c
    (triModelL p).JoinsArcs (triModelL s) ∧ (triModelL s).JoinsArcs (triModelL p) ∧
      (triModelL p).JoinsArcs (triModelR s) ∧ (triModelR s).JoinsArcs (triModelL p) := by
  -- two pairs of states of the models occur
  have key : ∀ a b : Bool, a = b →
      (triModelLB true a b).JoinsArcs (triModelLB false true false) ∧
        (triModelLB false true false).JoinsArcs (triModelLB true a b) ∧
        (triModelLB true a b).JoinsArcs (triModelRB false true false) ∧
        (triModelRB false true false).JoinsArcs (triModelLB true a b) := by
    decide +kernel
  have hp : ∃ a, (triangleOpposite o 0 == o 0, triangleOpposite o 1 == o 1,
      triangleOpposite o 2 == o 2) = (true, a, a) ∧ (triangleCircle o 0 == o 0,
        triangleCircle o 1 == o 1, triangleCircle o 2 == o 2) = (false, true, false) := by
    clear key
    revert o
    decide +kernel
  obtain ⟨a, h, h'⟩ := hp
  simp only [Prod.mk.injEq] at h h'
  simp only [triModelL, triModelR, h, h']
  exact key a a rfl

set_option maxRecDepth 100000 in
/-- The disks of the identification, on the models. -/
theorem joinsArcs_models_ident (hv : o 0 = o 1 ∨ o 1 = o 2) (u : Fin 3 → Bool)
    (hu : ¬ IsContractedState o u) :
    let p := fun c => u c == o c
    let t := fun c => triangleIdent o u c == o c
    (triModelL p).JoinsArcs (triModelR t) ∧ (triModelR t).JoinsArcs (triModelL p) ∧
      (∀ q, (triModelL p).pair q = (triModelR t).pair q) ∧
      Fintype.card (triModelL p).Loop = 0 ∧ Fintype.card (triModelR t).Loop = 0 := by
  intro p t
  -- seven pairs of states of the models occur
  have key : ∀ a b c a' b' c' : Bool, ((a, b, c), (a', b', c')) ∈
      [((true, true, true), (true, true, true)), ((true, false, true), (false, true, true)),
        ((true, false, false), (true, false, false)), ((false, true, true), (true, false, true)),
        ((false, false, true), (false, false, true)), ((true, false, true), (false, false, false)),
        ((false, false, false), (true, false, true))] →
      (triModelLB a b c).JoinsArcs (triModelRB a' b' c') ∧
        (triModelRB a' b' c').JoinsArcs (triModelLB a b c) ∧
        (∀ q, (triModelLB a b c).pair q = (triModelRB a' b' c').pair q) ∧
        Fintype.card (triModelLB a b c).Loop = 0 ∧
        Fintype.card (triModelRB a' b' c').Loop = 0 := by
    decide +kernel
  refine key _ _ _ _ _ _ ?_
  simp only [p, t]
  clear p t key
  revert o u
  decide +kernel

end OrientedTangleDiagram

namespace OrientedPlanarArcCode

open OrientedTangleDiagram (codeEntry triangle triangle' frameEnd bigonDart isotopyDart
  triangleFlip triangleTransfer loops_triangle loops_triangle' cornerSmoothings IsCircleAt
  KeepsEnds)
open TriangleEntryValues (oddOver_cases)
open Canon.LinkHomology (MarkedPoint pointSurface)
open Canon.UnorientedVirtualTangleDiagram (closedCircleOf)

section Hole

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  {L L' : OrientedTangleDiagram s₀} (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive L T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (hJ : D.IsRegionGluing (withActive L T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive L' T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (s : (D.composite (withActive L T) J ν hJ).State)
  (hX : (D.composite (withActive L T) J ν hJ).linkTangle.IsPlanar)
  (t : (D.composite (withActive L' T) J' ν' hJ').State)
  (hY : (D.composite (withActive L' T) J' ν' hJ').linkTangle.IsPlanar)

variable {s t} in
/-- Agreement outside the hole is symmetric. -/
theorem agreeOutside_symm (hst : D.AgreeOutside T J ν hJ J' ν' hJ' s t) :
    D.AgreeOutside T J' ν' hJ' J ν hJ t s :=
  fun j => (hst j).symm

/-- **Disks in the hole that join no more than arcs**, read on the codes, are the surface of
links of counterparts. -/
theorem codeEntry_headEntry_disks (hst : D.AgreeOutside T J ν hJ J' ν' hJ' s t)
    (hd : (L.smoothing (pieceState (withActive L T) s 0)).JoinsArcs
      (L'.smoothing (pieceState (withActive L' T) t 0)))
    {P : MarkedPoint (D.composite (withActive L T) J ν hJ).linkCode.toUnorientedDiagram →
      MarkedPoint (D.composite (withActive L' T) J' ν' hJ').linkCode.toUnorientedDiagram → Prop}
    (hP : D.LinksKinds T J ν hJ s hX J' ν' hJ' t hY P) :
    codeEntry hX hY (D.headEntry T J ν hJ J' ν' hJ' s t
        (Cob3l.homMk (D.holeDisks T J ν hJ J' ν' hJ' s t))) =
      pointSurface ℤ (D := (D.composite (withActive L T) J ν hJ).linkCode)
        (D' := (D.composite (withActive L' T) J' ν' hJ').linkCode) hX hY
        ((D.composite (withActive L T) J ν hJ).stateSet s)
        ((D.composite (withActive L' T) J' ν' hJ').stateSet t) P :=
  D.codeEntry_disks_of_linksKinds T J ν hJ s hX J' ν' hJ' t hY hst hd.1
    (fun _ _ hxy => hd.rel_cases hxy) hP

/-- Darts on one curve in the hole have one circle. -/
theorem closedCircleOf_holePoint_congr {x y : Σ _ : Fin L.numCrossings, Fin 4}
    (h : (L.arcs.smoothingCurve fun c =>
      crossingSmoothing (L.oddOver c) (pieceState (withActive L T) s 0 c)).r
        (Sum.inl (Sum.inr x)) (Sum.inl (Sum.inr y))) :
    closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet s)
        (D.holePoint T J ν hJ x) =
      closedCircleOf hX ((D.composite (withActive L T) J ν hJ).stateSet s)
        (D.holePoint T J ν hJ y) := by
  refine (D.closedCircleOf_placePoint_dart (withActive L T) J ν hJ hX s 0 x.1 x.2).symm.trans
    (Eq.trans ?_ (D.closedCircleOf_placePoint_dart (withActive L T) J ν hJ hX s 0 y.1 y.2))
  rw [← D.loopCircleEquiv_placeLoop, ← D.loopCircleEquiv_placeLoop]
  exact congrArg _ (D.placeLoop_smoothingCurve (withActive L T) J ν hJ s 0 h)

end Hole

variable {d : ℕ} {ss : Fin d → List Bool} {h : Equiv.Perm (Fin 3)} {a b c : Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, b, c, !a, !b, !c] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (triangle h a b c) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (triangle h a b c) T))) ≃
    D.SeamLoop (withActive (triangle h a b c) T))
  (hJ : D.IsRegionGluing (withActive (triangle h a b c) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (triangle' h a b c) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (triangle' h a b c) T))) ≃
    D.SeamLoop (withActive (triangle' h a b c) T))
  (hJ' : D.IsRegionGluing (withActive (triangle' h a b c) T) J')
  (hX : (firstRecord D T J ν hJ).linkTangle.IsPlanar)
  (hY : (secondRecord D T J' ν' hJ').linkTangle.IsPlanar)
  {s s' : (firstRecord D T J ν hJ).State} {t t' : (secondRecord D T J' ν' hJ').State}

/-- A table that keeps ends links counterparts. -/
theorem linksKinds_table (f : (Σ _ : Fin 3, Fin 4) → Σ _ : Fin 3, Fin 4)
    (hk : KeepsEnds (heightBits h) f (pieceState (withActive (triangle h a b c) T) s 0)
      (pieceState (withActive (triangle' h a b c) T) t 0)) :
    D.LinksKinds T J ν hJ s hX J' ν' hJ' t hY fun p q =>
      q = D.actPoint (triangleTransfer h a b c) (L := triangle h a b c) (L' := triangle' h a b c)
        f T J ν hJ J' ν' hJ' p := by
  refine D.linksKinds_actPoint (triangleTransfer h a b c) f T J ν hJ J' ν' hJ' s hX t hY
    (loops_triangle h a b c) (fun x => ?_) fun q => ?_
  · obtain ⟨q, h₁, h₂⟩ := hk.1 x
    exact ⟨q, (triangle h a b c).arcs.smoothingCurve_of_isTracedTo _ h₁,
      (triangle' h a b c).arcs.smoothingCurve_of_isTracedTo _ h₂⟩
  · obtain ⟨x, h₁, h₂⟩ := hk.2 q
    exact ⟨x, (triangle h a b c).arcs.smoothingCurve_of_isTracedTo _ h₁,
      (triangle' h a b c).arcs.smoothingCurve_of_isTracedTo _ h₂⟩

section Bigon

variable (hs : pieceState (withActive (triangle h a b c) T) s 0 = triangleOpposite (heightBits h))
  (ht : pieceState (withActive (triangle' h a b c) T) t 0 = triangleOpposite (heightBits h))

include hs ht

/-- The table with the bigon at the states opposite to the circles. -/
theorem linksKinds_bigon :
    D.LinksKinds T J ν hJ s hX J' ν' hJ' t hY fun p q =>
      q = D.actPoint (triangleTransfer h a b c) (L := triangle h a b c) (L' := triangle' h a b c)
        (bigonDart (heightBits h)) T J ν hJ J' ν' hJ' p :=
  D.linksKinds_table T J ν hJ J' ν' hJ' hX hY _ (by
    rw [hs, ht]
    exact OrientedTangleDiagram.keepsEnds_bigonDart (oddOver_cases h))

/-- The smoothings opposite to the two circles are the same. -/
theorem sameSmoothing_opposite
    (hst : D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ'
      s t) :
    SameSmoothing D T J ν hJ J' ν' hJ' s t := by
  obtain ⟨-, -, hp, h₁, h₂⟩ := OrientedTangleDiagram.joinsArcs_models_ident (oddOver_cases h) _
    (TriangleEntryValues.face (heightBits h) (oddOver_cases h)).2.2.2.2.2.2.2
  rw [TriangleEntryValues.ident_opposite _ (oddOver_cases h)] at hp h₂
  refine ⟨hst, fun q => ?_, ?_, ?_⟩
  · rw [hs, ht]
    exact ((BarNatan.triangle_isModel h).pair_smoothing _ q).trans ((hp q).trans
      ((BarNatan.triangle'_isModel h).pair_smoothing _ q).symm)
  · rw [hs]
    exact (BarNatan.triangle_isModel h).isEmpty_loop _ h₁
  · rw [ht]
    exact (BarNatan.triangle'_isModel h).isEmpty_loop _ h₂

end Bigon

/-- The other table where the apex is not smoothed as in the circle. -/
theorem linksKinds_isotopy
    (hs : pieceState (withActive (triangle h a b c) T) s 0 (triangleApex (heightBits h)) ≠
      triangleCircle (heightBits h) (triangleApex (heightBits h)))
    (ht : pieceState (withActive (triangle' h a b c) T) t 0 =
      triangleIdent (heightBits h) (pieceState (withActive (triangle h a b c) T) s 0)) :
    D.LinksKinds T J ν hJ s hX J' ν' hJ' t hY fun p q =>
      q = D.actPoint (triangleTransfer h a b c) (L := triangle h a b c) (L' := triangle' h a b c)
        (isotopyDart (heightBits h)) T J ν hJ J' ν' hJ' p :=
  D.linksKinds_table T J ν hJ J' ν' hJ' hX hY _ (by
    rw [ht]
    exact OrientedTangleDiagram.keepsEnds_isotopyDart (oddOver_cases h) _ hs)

/-- The identity off the circle of the first triangle. -/
theorem linksKinds_circle
    (hs : pieceState (withActive (triangle h a b c) T) s 0 = triangleOpposite (heightBits h))
    (hs' : pieceState (withActive (triangle h a b c) T) s' 0 = triangleCircle (heightBits h)) :
    D.LinksKinds T J ν hJ s hX J ν hJ s' hX fun p q => q = p ∧
      closedCircleOf hX ((firstRecord D T J ν hJ).stateSet s') p ≠
        closedCircleOf hX ((firstRecord D T J ν hJ).stateSet s')
          (D.holePoint (L := triangle h a b c) T J ν hJ (frameEnd (heightBits h) 1)) := by
  obtain ⟨hclosed, hx₀, horbit, hoff⟩ :=
    OrientedTangleDiagram.isCircleAt_first (o := heightBits h) (oddOver_cases h)
  refine D.linksKinds_ne T J ν hJ s hX s' _ (loops_triangle h a b c) (fun q => ?_) fun x => ?_
  · unfold ReachesEnd
    rw [hs']
    exact (triangle h a b c).arcs.not_smoothingCurve_of_closed _ (fun y hy => (hclosed y hy).1)
      (fun y hy => (hclosed y hy).2) hx₀ q
  · rcases hoff x with hx | ⟨q, h₁, h₂⟩
    · refine .inl (D.closedCircleOf_holePoint_congr T J ν hJ s' hX ?_).symm
      rw [hs']
      obtain ⟨n, rfl | rfl⟩ := horbit x hx
      · exact (triangle h a b c).arcs.smoothingCurve_arcStep _ _ n
      · exact ((triangle h a b c).arcs.smoothingCurve _).trans
          ((triangle h a b c).arcs.smoothingCurve_turnDart _ _)
          ((triangle h a b c).arcs.smoothingCurve_arcStep _ _ n)
    · refine .inr ⟨q, ?_, ?_⟩ <;> unfold ReachesEnd
      · rw [hs]
        exact (triangle h a b c).arcs.smoothingCurve_of_isTracedTo _ h₁
      · rw [hs']
        exact (triangle h a b c).arcs.smoothingCurve_of_isTracedTo _ h₂

/-- The table with the bigon followed by the points off the circle of the second triangle. -/
theorem linksKinds_throughCircle
    (hst : D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ'
      s t)
    (hs : pieceState (withActive (triangle h a b c) T) s 0 = triangleOpposite (heightBits h))
    (ht : pieceState (withActive (triangle' h a b c) T) t 0 = triangleOpposite (heightBits h))
    (ht' : pieceState (withActive (triangle' h a b c) T) t' 0 = triangleCircle (heightBits h)) :
    D.LinksKinds T J ν hJ s hX J' ν' hJ' t' hY fun p q =>
      closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t)
          (D.actPoint (triangleTransfer h a b c) (L := triangle h a b c)
            (L' := triangle' h a b c) (bigonDart (heightBits h)) T J ν hJ J' ν' hJ' p) =
        closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t) q ∧
      closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t') q ≠
        closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t')
          (D.holePoint (L := triangle' h a b c) T J' ν' hJ'
            (triangleFlip (frameEnd (heightBits h) 1))) := by
  obtain ⟨hclosed, hx₀, horbit, hoff⟩ :=
    OrientedTangleDiagram.isCircleAt_second (o := heightBits h) (oddOver_cases h)
  refine D.linksKinds_through T J ν hJ J' ν' hJ' s hX t hY t' _ _ (loops_triangle' h a b c)
    (D.sameSmoothing_opposite T J ν hJ J' ν' hJ' hs ht hst)
    (D.linksKinds_bigon T J ν hJ J' ν' hJ' hX hY hs ht) (fun q => ?_) fun y => ?_
  · unfold ReachesEnd
    rw [ht']
    exact (triangle' h a b c).arcs.not_smoothingCurve_of_closed _ (fun y hy => (hclosed y hy).1)
      (fun y hy => (hclosed y hy).2) hx₀ q
  · rcases hoff y with hy | ⟨q, h₁, h₂⟩
    · refine .inl (D.closedCircleOf_holePoint_congr T J' ν' hJ' t' hY ?_).symm
      rw [ht']
      obtain ⟨n, rfl | rfl⟩ := horbit y hy
      · exact (triangle' h a b c).arcs.smoothingCurve_arcStep _ _ n
      · exact ((triangle' h a b c).arcs.smoothingCurve _).trans
          ((triangle' h a b c).arcs.smoothingCurve_turnDart _ _)
          ((triangle' h a b c).arcs.smoothingCurve_arcStep _ _ n)
    · refine .inr ⟨q, ?_, ?_⟩ <;> unfold ReachesEnd
      · rw [ht]
        exact (triangle' h a b c).arcs.smoothingCurve_of_isTracedTo _ h₁
      · rw [ht']
        exact (triangle' h a b c).arcs.smoothingCurve_of_isTracedTo _ h₂

/-! ### The surfaces -/

/-- Disks of the identification join no more than arcs. -/
theorem joinsArcs_ident {u : Fin 3 → Bool} (hu : ¬ IsContractedState (heightBits h) u) :
    ((triangle h a b c).smoothing u).JoinsArcs
        ((triangle' h a b c).smoothing (triangleIdent (heightBits h) u)) ∧
      ((triangle' h a b c).smoothing (triangleIdent (heightBits h) u)).JoinsArcs
        ((triangle h a b c).smoothing u) :=
  have e := OrientedTangleDiagram.joinsArcs_models_ident (oddOver_cases h) u hu
  ⟨Smoothing.joinsArcs_of_isModel (BarNatan.triangle_isModel h)
      (BarNatan.triangle'_isModel h) e.1,
    Smoothing.joinsArcs_of_isModel (BarNatan.triangle'_isModel h)
      (BarNatan.triangle_isModel h) e.2.1⟩

/-- A state with the apex smoothed other than in the circle is not contracted. -/
theorem not_isContractedState_of_apex {o u : Fin 3 → Bool}
    (hu : u (triangleApex o) ≠ triangleCircle o (triangleApex o)) : ¬ IsContractedState o u := by
  rintro (rfl | rfl | rfl) <;> exact hu (by simp [triangleEdge])

section

variable (hst : D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ'
  s t)
include hst

/-- **The identification at the state opposite to the circle**, in both directions. -/
theorem codeEntry_disks_bigon
    (hs : pieceState (withActive (triangle h a b c) T) s 0 = triangleOpposite (heightBits h))
    (ht : pieceState (withActive (triangle' h a b c) T) t 0 = triangleOpposite (heightBits h)) :
    codeEntry hX hY (D.headEntry T J ν hJ J' ν' hJ' s t
        (Cob3l.homMk (D.holeDisks T J ν hJ J' ν' hJ' s t))) =
        pointSurface ℤ (D := (firstRecord D T J ν hJ).linkCode)
          (D' := (secondRecord D T J' ν' hJ').linkCode) hX hY
          ((firstRecord D T J ν hJ).stateSet s) ((secondRecord D T J' ν' hJ').stateSet t)
          (fun p q => q = D.actPoint (triangleTransfer h a b c) (L := triangle h a b c)
            (L' := triangle' h a b c) (bigonDart (heightBits h)) T J ν hJ J' ν' hJ' p) ∧
      codeEntry hY hX (D.headEntry T J' ν' hJ' J ν hJ t s
        (Cob3l.homMk (D.holeDisks T J' ν' hJ' J ν hJ t s))) =
        pointSurface ℤ (D := (secondRecord D T J' ν' hJ').linkCode)
          (D' := (firstRecord D T J ν hJ).linkCode) hY hX
          ((secondRecord D T J' ν' hJ').stateSet t) ((firstRecord D T J ν hJ).stateSet s)
          (fun q p => q = D.actPoint (triangleTransfer h a b c) (L := triangle h a b c)
            (L' := triangle' h a b c) (bigonDart (heightBits h)) T J ν hJ J' ν' hJ' p) := by
  have hL := D.linksKinds_bigon T J ν hJ J' ν' hJ' hX hY hs ht
  have hd := joinsArcs_ident (h := h) (a := a) (b := b) (c := c)
    (TriangleEntryValues.face (heightBits h) (oddOver_cases h)).2.2.2.2.2.2.2
  rw [TriangleEntryValues.ident_opposite _ (oddOver_cases h)] at hd
  refine ⟨D.codeEntry_headEntry_disks T J ν hJ J' ν' hJ' s hX t hY hst ?_ hL,
    D.codeEntry_headEntry_disks T J' ν' hJ' J ν hJ t hY s hX
      (D.agreeOutside_symm T J ν hJ J' ν' hJ' hst) ?_
      hL.swap⟩
  · rw [hs, ht]
    exact hd.1
  · rw [hs, ht]
    exact hd.2

/-- **The identification where the apex is not smoothed as in the circle**, in both directions. -/
theorem codeEntry_disks_isotopy
    (hs : pieceState (withActive (triangle h a b c) T) s 0 (triangleApex (heightBits h)) ≠
      triangleCircle (heightBits h) (triangleApex (heightBits h)))
    (ht : pieceState (withActive (triangle' h a b c) T) t 0 =
      triangleIdent (heightBits h) (pieceState (withActive (triangle h a b c) T) s 0)) :
    codeEntry hX hY (D.headEntry T J ν hJ J' ν' hJ' s t
        (Cob3l.homMk (D.holeDisks T J ν hJ J' ν' hJ' s t))) =
        pointSurface ℤ (D := (firstRecord D T J ν hJ).linkCode)
          (D' := (secondRecord D T J' ν' hJ').linkCode) hX hY
          ((firstRecord D T J ν hJ).stateSet s) ((secondRecord D T J' ν' hJ').stateSet t)
          (fun p q => q = D.actPoint (triangleTransfer h a b c) (L := triangle h a b c)
            (L' := triangle' h a b c) (isotopyDart (heightBits h)) T J ν hJ J' ν' hJ' p) ∧
      codeEntry hY hX (D.headEntry T J' ν' hJ' J ν hJ t s
        (Cob3l.homMk (D.holeDisks T J' ν' hJ' J ν hJ t s))) =
        pointSurface ℤ (D := (secondRecord D T J' ν' hJ').linkCode)
          (D' := (firstRecord D T J ν hJ).linkCode) hY hX
          ((secondRecord D T J' ν' hJ').stateSet t) ((firstRecord D T J ν hJ).stateSet s)
          (fun q p => q = D.actPoint (triangleTransfer h a b c) (L := triangle h a b c)
            (L' := triangle' h a b c) (isotopyDart (heightBits h)) T J ν hJ J' ν' hJ' p) := by
  have hL := D.linksKinds_isotopy T J ν hJ J' ν' hJ' hX hY hs ht
  have hd := joinsArcs_ident (h := h) (a := a) (b := b) (c := c)
    (not_isContractedState_of_apex hs)
  refine ⟨D.codeEntry_headEntry_disks T J ν hJ J' ν' hJ' s hX t hY hst ?_ hL,
    D.codeEntry_headEntry_disks T J' ν' hJ' J ν hJ t hY s hX
      (D.agreeOutside_symm T J ν hJ J' ν' hJ' hst) ?_
      hL.swap⟩
  · rw [ht]
    exact hd.1
  · rw [ht]
    exact hd.2

end

/-- **The disks between the circle of the first triangle and the state opposite to it**, in both
directions. -/
theorem codeEntry_disks_circle
    (hss : D.AgreeOutside (L := triangle h a b c) (L' := triangle h a b c) T J ν hJ J ν hJ s s')
    (hs : pieceState (withActive (triangle h a b c) T) s 0 = triangleOpposite (heightBits h))
    (hs' : pieceState (withActive (triangle h a b c) T) s' 0 = triangleCircle (heightBits h)) :
    codeEntry hX hX (D.headEntry T J ν hJ J ν hJ s s'
        (Cob3l.homMk (D.holeDisks T J ν hJ J ν hJ s s'))) =
        pointSurface ℤ (D := (firstRecord D T J ν hJ).linkCode)
          (D' := (firstRecord D T J ν hJ).linkCode) hX hX
          ((firstRecord D T J ν hJ).stateSet s) ((firstRecord D T J ν hJ).stateSet s')
          (fun p q => q = p ∧ closedCircleOf hX ((firstRecord D T J ν hJ).stateSet s') p ≠
            closedCircleOf hX ((firstRecord D T J ν hJ).stateSet s')
              (D.holePoint (L := triangle h a b c) T J ν hJ (frameEnd (heightBits h) 1))) ∧
      codeEntry hX hX (D.headEntry T J ν hJ J ν hJ s' s
        (Cob3l.homMk (D.holeDisks T J ν hJ J ν hJ s' s))) =
        pointSurface ℤ (D := (firstRecord D T J ν hJ).linkCode)
          (D' := (firstRecord D T J ν hJ).linkCode) hX hX
          ((firstRecord D T J ν hJ).stateSet s') ((firstRecord D T J ν hJ).stateSet s)
          (fun q p => q = p ∧ closedCircleOf hX ((firstRecord D T J ν hJ).stateSet s') p ≠
            closedCircleOf hX ((firstRecord D T J ν hJ).stateSet s')
              (D.holePoint (L := triangle h a b c) T J ν hJ (frameEnd (heightBits h) 1))) := by
  have hL := D.linksKinds_circle T J ν hJ hX hs hs'
  have e := OrientedTangleDiagram.joinsArcs_models_circle (oddOver_cases h)
  refine ⟨D.codeEntry_headEntry_disks T J ν hJ J ν hJ s hX s' hX hss ?_ hL,
    D.codeEntry_headEntry_disks T J ν hJ J ν hJ s' hX s hX
      (D.agreeOutside_symm T J ν hJ J ν hJ hss) ?_
      hL.swap⟩
  · rw [hs, hs']
    exact Smoothing.joinsArcs_of_isModel (BarNatan.triangle_isModel h)
      (BarNatan.triangle_isModel h) e.1
  · rw [hs, hs']
    exact Smoothing.joinsArcs_of_isModel (BarNatan.triangle_isModel h)
      (BarNatan.triangle_isModel h) e.2.1

/-- **The disks between the circle of the second triangle and the state opposite to that of the
first**, in both directions. -/
theorem codeEntry_disks_through
    (hst : D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ'
      s t)
    (hst' : D.AgreeOutside (L := triangle h a b c) (L' := triangle' h a b c) T J ν hJ J' ν' hJ'
      s t')
    (hs : pieceState (withActive (triangle h a b c) T) s 0 = triangleOpposite (heightBits h))
    (ht : pieceState (withActive (triangle' h a b c) T) t 0 = triangleOpposite (heightBits h))
    (ht' : pieceState (withActive (triangle' h a b c) T) t' 0 = triangleCircle (heightBits h)) :
    codeEntry hX hY (D.headEntry T J ν hJ J' ν' hJ' s t'
        (Cob3l.homMk (D.holeDisks T J ν hJ J' ν' hJ' s t'))) =
        pointSurface ℤ (D := (firstRecord D T J ν hJ).linkCode)
          (D' := (secondRecord D T J' ν' hJ').linkCode) hX hY
          ((firstRecord D T J ν hJ).stateSet s) ((secondRecord D T J' ν' hJ').stateSet t')
          (fun p q => closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t)
              (D.actPoint (triangleTransfer h a b c) (L := triangle h a b c)
                (L' := triangle' h a b c) (bigonDart (heightBits h)) T J ν hJ J' ν' hJ' p) =
              closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t) q ∧
            closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t') q ≠
              closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t')
                (D.holePoint (L := triangle' h a b c) T J' ν' hJ'
                  (triangleFlip (frameEnd (heightBits h) 1)))) ∧
      codeEntry hY hX (D.headEntry T J' ν' hJ' J ν hJ t' s
        (Cob3l.homMk (D.holeDisks T J' ν' hJ' J ν hJ t' s))) =
        pointSurface ℤ (D := (secondRecord D T J' ν' hJ').linkCode)
          (D' := (firstRecord D T J ν hJ).linkCode) hY hX
          ((secondRecord D T J' ν' hJ').stateSet t') ((firstRecord D T J ν hJ).stateSet s)
          (fun q p => closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t)
              (D.actPoint (triangleTransfer h a b c) (L := triangle h a b c)
                (L' := triangle' h a b c) (bigonDart (heightBits h)) T J ν hJ J' ν' hJ' p) =
              closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t) q ∧
            closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t') q ≠
              closedCircleOf hY ((secondRecord D T J' ν' hJ').stateSet t')
                (D.holePoint (L := triangle' h a b c) T J' ν' hJ'
                  (triangleFlip (frameEnd (heightBits h) 1)))) := by
  have hL := D.linksKinds_throughCircle T J ν hJ J' ν' hJ' hX hY hst hs ht ht'
  have e := OrientedTangleDiagram.joinsArcs_models_circle (oddOver_cases h)
  refine ⟨D.codeEntry_headEntry_disks T J ν hJ J' ν' hJ' s hX t' hY hst' ?_ hL,
    D.codeEntry_headEntry_disks T J' ν' hJ' J ν hJ t' hY s hX
      (D.agreeOutside_symm T J ν hJ J' ν' hJ' hst') ?_
      hL.swap⟩
  · rw [hs, ht']
    exact Smoothing.joinsArcs_of_isModel (BarNatan.triangle_isModel h)
      (BarNatan.triangle'_isModel h) e.2.2.1
  · rw [hs, ht']
    exact Smoothing.joinsArcs_of_isModel (BarNatan.triangle'_isModel h)
      (BarNatan.triangle_isModel h) e.2.2.2

end OrientedPlanarArcCode

end BarNatan

end
