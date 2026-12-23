/-
The record of an abstract cobordism between smoothings.
-/
import Canon.Lemmas.BarNatan.Genus
import Canon.Lemmas.OpenClosedTFT.Marked.DatumTransport
import Canon.Lemmas.OpenClosedTFT.Marked.GluingBoundary
import Canon.Lemmas.OpenClosedTFT.Marked.Pieces

/-!
# Abstract cobordisms between smoothings and their records

An un-embedded cobordism between two smoothings `O` and `O'` with `k` boundary points is a compact
oriented surface `W` whose boundary is the closed curve made of `O`, of `O'` and of a vertical line
over every boundary point.  Here `W` is an open-closed cobordism between two curves drawn as `O`
and `O'` prescribe, whose free boundary consists of these lines.  The record of `W` is the value
of `BarNatan.Cobordism O O'` that lists which parts of the boundary lie on one component, the
genus of every component, and the genera of the closed components.

## Main definitions

* `Checks.AbstractCobordism.Drawing`: a smoothing as an oriented curve.
* `Checks.AbstractCobordism.HasSides`: the free boundary is made of the vertical lines.
* `Checks.AbstractCobordism.IsRecord`: the record of a surface.
* `Checks.AbstractCobordism.Describes`: the record and the datum of the marked surface.

## Main result

* `Checks.AbstractCobordism.hasSides_and_isRecord_iff`: the record is read off from the datum.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Checks.AbstractCobordism

open BarNatan OpenClosedTFT

variable {k : ℕ} {O O' : Smoothing k} {X Y : CompactOrientedCurve}

/-! ### Smoothings as curves -/

/-- The boundary points at which the arcs of a smoothing start: those of even number. -/
abbrev Start (k : ℕ) : Type := {i : Fin k // Even (i : ℕ)}

/-- The arc of a smoothing at a boundary point, named after its end of even number. -/
def arcAt (O : Smoothing k) (i : Fin k) : Start k :=
  if h : Even (i : ℕ) then ⟨i, h⟩ else ⟨O.pair i, (O.even_pair_iff i).2 h⟩

/-- An arc starts at the boundary point after which it is named. -/
theorem arcAt_coe (O : Smoothing k) (a : Start k) : arcAt O a = a := dif_pos a.2

/-- The arc at an odd boundary point starts at the other end. -/
theorem arcAt_of_not_even (O : Smoothing k) {i : Fin k} (h : ¬ Even (i : ℕ)) :
    (arcAt O i : Fin k) = O.pair i := by
  rw [arcAt, dif_neg h]

/-- The two ends of an arc name the same arc. -/
theorem arcAt_pair (O : Smoothing k) (i : Fin k) : arcAt O (O.pair i) = arcAt O i := by
  by_cases h : Even (i : ℕ)
  · have h' : ¬ Even (O.pair i : ℕ) := fun h' => (O.even_pair_iff i).1 h' h
    exact Subtype.ext ((arcAt_of_not_even O h').trans
      ((O.pair_pair i).trans (congrArg Subtype.val (arcAt_coe O ⟨i, h⟩)).symm))
  · refine Subtype.ext (Eq.trans ?_ (arcAt_of_not_even O h).symm)
    exact congrArg Subtype.val (arcAt_coe O ⟨O.pair i, (O.even_pair_iff i).2 h⟩)

/-- The oriented curve `X` is drawn as the smoothing `O` prescribes: it is made of an interval for
every arc of `O`, which runs from the end of even number to the end of odd number, and of a circle
for every loop of `O`. -/
abbrev Drawing (O : Smoothing k) (X : CompactOrientedCurve) : Type :=
  CurvePieces X.orientation O.Loop (Start k)

/-- The boundary point of number `i` on a curve. -/
def Drawing.point (P : Drawing O X) (i : Fin k) : X.carrier :=
  P.interval (arcAt O i) (if Even (i : ℕ) then 0 else 1)

/-- A point on the loop `l` of a curve. -/
def Drawing.loopPoint (P : Drawing O X) (l : O.Loop) : X.carrier :=
  P.circle l (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1)

/-! ### Surfaces and their records -/

/-- The boundary of the surface `W` is that of a cobordism from `O` to `O'`: besides the two ends
it consists of a line over every boundary point, which joins the bottom and the top point of that
number. -/
def HasSides (W : OpenClosedBordism X Y) (P : Drawing O X) (Q : Drawing O' Y) : Prop :=
  ∃ side : Fin k ≃ ConnectedComponents W.freeBoundary, ∀ i,
    (∃ h, side i = ConnectedComponents.mk ⟨W.inEnd (P.point i), h⟩) ∧
      ∃ h, side i = ConnectedComponents.mk ⟨W.outEnd (Q.point i), h⟩

/-- A point of the surface `W` on the vertical line, or on the loop, which a port stands for. -/
def portPoint (W : OpenClosedBordism X Y) (P : Drawing O X) (Q : Drawing O' Y) :
    Port O O' → W.carrier
  | Sum.inl i => W.inEnd (P.point i)
  | Sum.inr (Sum.inl l) => W.inEnd (P.loopPoint l)
  | Sum.inr (Sum.inr l) => W.outEnd (Q.loopPoint l)

/-- The component `p` of the surface `W` has genus `g`: its Euler characteristic is `2 - 2 * g`
minus the number of its boundary circles. -/
def HasGenus (W : OpenClosedBordism X Y) (p : ConnectedComponents W.carrier) (g : ℕ) : Prop :=
  AlgebraicTopology.eulerCharacteristic (ConnectedComponents.mk ⁻¹' {p} : Set W.carrier) =
    2 - 2 * (g : ℤ) - Nat.card
      {c : ConnectedComponents (Manifold.quarterPlane.boundary W.carrier) //
        Continuous.connectedComponentsMap continuous_subtype_val c = p}

/-- The cobordism `C` is the record of the surface `W`: two ports are related when they lie on one
component, the genus at a port is that of its component, and `closed` lists the genera of the
components without boundary. -/
structure IsRecord (W : OpenClosedBordism X Y) (P : Drawing O X) (Q : Drawing O' Y)
    (C : Cobordism O O') : Prop where
  rel_iff : ∀ x y, C.rel.r x y ↔
    ConnectedComponents.mk (portPoint W P Q x) = ConnectedComponents.mk (portPoint W P Q y)
  genus : ∀ x, HasGenus W (ConnectedComponents.mk (portPoint W P Q x)) (C.genus x)
  closed : ∀ g, C.closed.count g = Nat.card {p : ConnectedComponents W.carrier //
    (∀ w ∈ Manifold.quarterPlane.boundary W.carrier, ConnectedComponents.mk w ≠ p) ∧
      HasGenus W p g}

/-- A component has one genus at most. -/
theorem HasGenus.unique {W : OpenClosedBordism X Y} {p : ConnectedComponents W.carrier} {g g' : ℕ}
    (h : HasGenus W p g) (h' : HasGenus W p g') : g = g' := by
  have := h.symm.trans h'
  omega

/-- **A surface has one record at most.** -/
theorem IsRecord.unique {W : OpenClosedBordism X Y} {P : Drawing O X} {Q : Drawing O' Y}
    {C D : Cobordism O O'} (hC : IsRecord W P Q C) (hD : IsRecord W P Q D) : C = D :=
  Cobordism.ext' (fun x y => (hC.rel_iff x y).trans (hD.rel_iff x y).symm)
    (fun x => (hC.genus x).unique (hD.genus x))
    (Multiset.ext.2 fun g => (hC.closed g).trans (hD.closed g).symm)

/-! ### The record and the datum of the marked surface -/

/-- Along the boundary of a cobordism from `O` to `O'`: the arc of `O` that starts at `a` is
followed by the vertical line over its other end and by the arc of `O'` there, read backwards, and
this arc is followed by the vertical line over its end of even number. -/
def sideSucc (O O' : Smoothing k) : Equiv.Perm (Start k ⊕ Start k) where
  toFun := Sum.elim (fun a => .inr ⟨O'.pair (O.pair a),
    (O'.even_pair_iff _).2 fun h => (O.even_pair_iff _).1 h a.2⟩) .inl
  invFun := Sum.elim .inr fun a => .inl ⟨O.pair (O'.pair a),
    (O.even_pair_iff _).2 fun h => (O'.even_pair_iff _).1 h a.2⟩
  left_inv := by
    rintro (a | a)
    · exact congrArg Sum.inl (Subtype.ext (by simp [O.pair_pair, O'.pair_pair]))
    · rfl
  right_inv := by
    rintro (a | a)
    · rfl
    · exact congrArg Sum.inr (Subtype.ext (by simp [O.pair_pair, O'.pair_pair]))

/-- The data of the surfaces whose marks are the arcs and the loops of `O` and of `O'`. -/
abbrev Datum (O O' : Smoothing k) : Type 1 :=
  SurfaceDatum.{0, 0, 0} (O.Loop ⊕ O'.Loop) (Start k ⊕ Start k)

/-- The component of a datum at a port. -/
def portComp (d : Datum O O') : Port O O' → d.Comp :=
  Sum.elim (fun i => d.intv (.inl (arcAt O i))) d.circ

/-- The datum `d` is the one that the record `C` stands for. -/
structure Describes (C : Cobordism O O') (d : Datum O O') : Prop where
  succ_eq : d.succ = sideSucc O O'
  windows_eq : ∀ p, d.windows p = 0
  rel_iff : ∀ x y, C.rel.r x y ↔ portComp d x = portComp d y
  genus_eq : ∀ x, d.genus (portComp d x) = C.genus x
  closed_eq : ∀ g, C.closed.count g =
    Nat.card {p : d.Comp // p ∉ range (portComp d) ∧ d.genus p = g}

section Datum

variable {W : OpenClosedBordism X Y} {P : Drawing O X} {Q : Drawing O' Y} {d : Datum O O'}

/-- Read backwards, the intervals of a curve end where they started. -/
theorem reverse_interval (Q : Drawing O' Y) (a : Start k) :
    Q.reverse.interval a 0 = Q.interval a 1 ∧ Q.reverse.interval a 1 = Q.interval a 0 := by
  have h0 : BordismB.intervalFlip 0 = 1 := Subtype.ext (by rw [BordismB.coe_intervalFlip]; simp)
  have h1 : BordismB.intervalFlip 1 = 0 := Subtype.ext (by rw [BordismB.coe_intervalFlip]; simp)
  exact ⟨congrArg (Q.interval a) h0, congrArg (Q.interval a) h1⟩

/-- The number of boundary circles of a component is that of the datum. -/
theorem natCard_boundary {γ α : Type} [Finite γ] [Finite α] {M : MarkedSurface γ α}
    {d : SurfaceDatum.{0, 0, 0} γ α} {e : d.Comp ≃ ConnectedComponents M.carrier}
    {A : BoundaryArcs M.free α} (hs : ∀ a, (A.start a : M.carrier) = M.intervalEnd a 0)
    (hf : ∀ a, (A.finish a : M.carrier) = M.intervalEnd a 1) (hsucc : A.succ = d.succ)
    (hc : ∀ c z, ConnectedComponents.mk (M.circleEnd c z) = e (d.circ c))
    (hi : ∀ a s, ConnectedComponents.mk (M.intervalEnd a s) = e (d.intv a)) {p : d.Comp}
    (hw : d.windows p = Nat.card {w : A.Window // M.freeComponent w.1 = e p}) :
    Nat.card {c : ConnectedComponents M.edge // M.edgeComponent c = e p} = d.boundaryCount p := by
  obtain ⟨B, hBs, hBf, -, circ, intv, hBc, hBi, -, hcount⟩ := M.exists_boundaryCount
  obtain rfl : B = A := MarkedSurface.boundaryArcs_ext
    (fun a => Subtype.ext ((hBs a).trans (hs a).symm))
    fun a => Subtype.ext ((hBf a).trans (hf a).symm)
  rw [hcount (e p), SurfaceDatum.boundaryCount, hsucc, hw,
    show circ ⁻¹' {e p} = d.circ ⁻¹' {p} from Set.ext fun c => ?_,
    show intv ⁻¹' {e p} = d.intv ⁻¹' {p} from Set.ext fun a => ?_]
  · rw [mem_preimage, mem_singleton_iff, mem_preimage, mem_singleton_iff,
      ← hBi a 0, hi a 0, e.apply_eq_iff_eq]
  · rw [mem_preimage, mem_singleton_iff, mem_preimage, mem_singleton_iff,
      ← hBc c (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1), hc, e.apply_eq_iff_eq]

/-- The port points are points of marked arcs and loops. -/
theorem portPoint_eq (x : Port O O') :
    (∃ a s, portPoint W P Q x = (MarkedSurface.ofBordism W P Q.reverse).intervalEnd a s ∧
        ∀ d : Datum O O', portComp d x = d.intv a) ∨
      ∃ c z, portPoint W P Q x = (MarkedSurface.ofBordism W P Q.reverse).circleEnd c z ∧
        ∀ d : Datum O O', portComp d x = d.circ c := by
  rcases x with i | l | l
  · exact Or.inl ⟨.inl (arcAt O i), _,
      (MarkedSurface.intervalEnd_ofBordism_inl W P Q.reverse _ _).symm, fun _ => rfl⟩
  · exact Or.inr ⟨.inl l, _, (MarkedSurface.circleEnd_ofBordism_inl W P Q.reverse _ _).symm,
      fun _ => rfl⟩
  · refine Or.inr ⟨.inr l, circleFlip (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞ 1), ?_,
      fun _ => rfl⟩
    refine Eq.trans ?_ (MarkedSurface.circleEnd_ofBordism_inr W P Q.reverse l _).symm
    exact congrArg (W.outEnd ∘ Q.circle l) (circleFlip_circleFlip _).symm

/-- The port points lie in the boundary. -/
theorem portPoint_mem_boundary (x : Port O O') :
    portPoint W P Q x ∈ Manifold.quarterPlane.boundary W.carrier := by
  rcases portPoint_eq (W := W) (P := P) (Q := Q) x with ⟨a, s, h, -⟩ | ⟨c, z, h, -⟩
  · rw [h]
    exact (MarkedSurface.ofBordism W P Q.reverse).intervalEnd_mem_edge a s
  · rw [h]
    exact (MarkedSurface.ofBordism W P Q.reverse).circleEnd_mem_edge c z

/-- The arc of `O` at an odd boundary point is followed by the arc of `O'` there. -/
theorem sideSucc_arcAt {i : Fin k} (h : ¬ Even (i : ℕ)) :
    sideSucc O O' (.inl (arcAt O i)) = .inr (arcAt O' i) :=
  congrArg Sum.inr (Subtype.ext (((congrArg (fun j => O'.pair (O.pair j))
    (arcAt_of_not_even O h)).trans (congrArg O'.pair (O.pair_pair _))).trans
      (arcAt_of_not_even O' h).symm))

/-- **The vertical lines and the datum.**  The free boundary is made of the vertical lines exactly
when the successor of the datum follows the arcs and the lines, and there are no windows. -/
theorem hasSides_iff (h : (MarkedSurface.ofBordism W P Q.reverse).HasDatum d) :
    HasSides W P Q ↔ d.succ = sideSucc O O' ∧ ∀ p, d.windows p = 0 := by
  set M := MarkedSurface.ofBordism W P Q.reverse with hM
  obtain ⟨e, A, hs, hf, hsucc, hc, hi, hp⟩ := h
  have hin : ∀ a s, M.intervalEnd (.inl a) s = W.inEnd (P.interval a s) :=
    MarkedSurface.intervalEnd_ofBordism_inl W P Q.reverse
  have hout : ∀ a s, M.intervalEnd (.inr a) s = W.outEnd (Q.reverse.interval a s) :=
    MarkedSurface.intervalEnd_ofBordism_inr W P Q.reverse
  -- the bottom and the top points of the vertical lines
  let b : Fin k → M.free := fun i =>
    if Even (i : ℕ) then A.start (.inl (arcAt O i)) else A.finish (.inl (arcAt O i))
  let t : Fin k → M.free := fun i =>
    if Even (i : ℕ) then A.finish (.inr (arcAt O' i)) else A.start (.inr (arcAt O' i))
  have hb : ∀ i, (b i : M.carrier) = W.inEnd (P.point i) := fun i => by
    by_cases h : Even (i : ℕ) <;> simp only [b, h, if_true, if_false, Drawing.point]
    · exact (hs _).trans (hin _ _)
    · exact (hf _).trans (hin _ _)
  have ht : ∀ i, (t i : M.carrier) = W.outEnd (Q.point i) := fun i => by
    by_cases h : Even (i : ℕ) <;> simp only [t, h, if_true, if_false, Drawing.point]
    · exact (hf _).trans ((hout _ _).trans (congrArg W.outEnd (reverse_interval Q _).2))
    · exact (hs _).trans ((hout _ _).trans (congrArg W.outEnd (reverse_interval Q _).1))
  have hsides : HasSides W P Q ↔ ∃ side : Fin k ≃ ConnectedComponents M.free, ∀ i,
      side i = ConnectedComponents.mk (b i) ∧ side i = ConnectedComponents.mk (t i) := by
    unfold HasSides
    rw [← MarkedSurface.free_ofBordism W P Q.reverse]
    refine exists_congr fun side => forall_congr' fun i => and_congr ?_ ?_
    · exact ⟨fun ⟨h, e⟩ => e.trans (congrArg _ (Subtype.ext (hb i).symm)),
        fun e => ⟨hb i ▸ (b i).2, e.trans (congrArg _ (Subtype.ext (hb i)))⟩⟩
    · exact ⟨fun ⟨h, e⟩ => e.trans (congrArg _ (Subtype.ext (ht i).symm)),
        fun e => ⟨ht i ▸ (t i).2, e.trans (congrArg _ (Subtype.ext (ht i)))⟩⟩
  -- the lines join the points exactly when the successor follows them
  have hjoin : (∀ i, ConnectedComponents.mk (b i) = ConnectedComponents.mk (t i)) ↔
      d.succ = sideSucc O O' := by
    rw [← hsucc]
    have heven : ∀ i : Fin k, ∀ h : Even (i : ℕ), (ConnectedComponents.mk (b i) =
        ConnectedComponents.mk (t i) ↔ A.succ (.inr ⟨i, h⟩) = .inl ⟨i, h⟩) := fun i h => by
      simp only [b, t, h, if_true, arcAt_coe O ⟨i, h⟩, arcAt_coe O' ⟨i, h⟩]
      rw [BoundaryArcs.succ_eq_iff]
      exact eq_comm
    have hodd : ∀ i : Fin k, ¬ Even (i : ℕ) → (ConnectedComponents.mk (b i) =
        ConnectedComponents.mk (t i) ↔ A.succ (.inl (arcAt O i)) = .inr (arcAt O' i)) :=
      fun i h => by
        simp only [b, t, h, if_false]
        rw [BoundaryArcs.succ_eq_iff]
    constructor
    · intro h
      refine Equiv.ext ?_
      rintro (a | a)
      · have ha : ¬ Even (O.pair a : ℕ) := fun h' => (O.even_pair_iff a).1 h' a.2
        have h1 := (hodd _ ha).1 (h _)
        rw [← sideSucc_arcAt ha, arcAt_pair, arcAt_coe] at h1
        exact h1
      · exact (heven a a.2).1 (h a)
    · intro h i
      by_cases hi : Even (i : ℕ)
      · rw [heven i hi, h]
        rfl
      · rw [hodd i hi, h, sideSucc_arcAt hi]
  -- every line ends at the last point of an arc
  let num : Fin k → Start k ⊕ Start k := fun i =>
    if h : Even (i : ℕ) then .inr ⟨i, h⟩ else .inl (arcAt O i)
  have hnum : (∀ i, ConnectedComponents.mk (b i) = ConnectedComponents.mk (t i)) →
      ∀ i, ConnectedComponents.mk (b i) = ConnectedComponents.mk (A.finish (num i)) := by
    intro h i
    by_cases hi : Even (i : ℕ)
    · rw [h i]
      simp only [t, num, hi, if_true, dif_pos, arcAt_coe O' ⟨i, hi⟩]
    · simp only [b, num, hi, if_false, dif_neg, not_false_eq_true]
  have hbij : Bijective num := by
    refine ⟨fun i j hij => ?_, ?_⟩
    · by_cases hi : Even (i : ℕ) <;> by_cases hj : Even (j : ℕ) <;>
        simp only [num, hi, hj, dif_pos, dif_neg, not_false_eq_true, reduceCtorEq,
          Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq] at hij
      · exact hij
      · have := congrArg (fun a : Start k => O.pair a) hij
        simpa only [arcAt_of_not_even O hi, arcAt_of_not_even O hj, O.pair_pair] using this
    · rintro (a | a)
      · have ha : ¬ Even (O.pair a : ℕ) := fun h' => (O.even_pair_iff a).1 h' a.2
        exact ⟨O.pair a, by simp only [num, ha, dif_neg, not_false_eq_true, arcAt_pair, arcAt_coe]⟩
      · exact ⟨a, by simp only [num, a.2, dif_pos]⟩
  rw [hsides]
  constructor
  · rintro ⟨side, h⟩
    have h' := fun i => (h i).1.symm.trans (h i).2
    refine ⟨hjoin.1 h', fun p => (hp p).1.trans ?_⟩
    have : IsEmpty A.Window := ⟨fun ⟨c, hc⟩ => by
      obtain ⟨i, rfl⟩ := side.surjective c
      exact hc ⟨num i, ((h i).1.trans (hnum h' i)).symm⟩⟩
    exact Nat.card_of_isEmpty
  · rintro ⟨h, hw⟩
    have h' := hjoin.2 h
    have := M.finite_connectedComponents_free
    have := A.finite_window
    have hempty : IsEmpty A.Window := ⟨fun w => by
      have h0 := (hp (e.symm (M.freeComponent w.1))).1.symm.trans (hw _)
      rw [Nat.card_eq_zero, or_iff_left (not_infinite_iff_finite.2 inferInstance)] at h0
      exact h0.elim ⟨w, (e.apply_symm_apply _).symm⟩⟩
    refine ⟨Equiv.ofBijective (fun i => ConnectedComponents.mk (b i)) ⟨fun i j hij => ?_,
      fun c => ?_⟩, fun i => ⟨rfl, h' i⟩⟩
    · exact hbij.1 (A.injective_mk_finish
        ((hnum h' i).symm.trans ((show _ = _ from hij).trans (hnum h' j))))
    · obtain ⟨x | w, rfl⟩ := A.componentsEquiv.surjective c
      · obtain ⟨i, rfl⟩ := hbij.2 x
        exact ⟨i, (hnum h' i).trans (A.componentsEquiv_inl _).symm⟩
      · exact hempty.elim w

/-- If the successor follows the arcs and the lines, the arcs of `O'` lie on the components of the
ports too. -/
theorem intv_mem_range (h : d.succ = sideSucc O O') (a : Start k ⊕ Start k) :
    d.intv a ∈ range (portComp d) := by
  rcases a with a | a
  · exact ⟨.inl a, congrArg (fun b => d.intv (.inl b)) (arcAt_coe O a)⟩
  · refine ⟨.inl a, (congrArg (fun b => d.intv (.inl b)) (arcAt_coe O a)).trans ?_⟩
    rw [← d.intv_succ (.inr a), h]
    rfl

section Named

variable {e : d.Comp ≃ ConnectedComponents W.carrier}
  (h : (MarkedSurface.ofBordism W P Q.reverse).HasNamedDatum d e)

include h

/-- The component of a port is the one that the datum names. -/
theorem mk_portPoint (x : Port O O') :
    ConnectedComponents.mk (portPoint W P Q x) = e (portComp d x) := by
  obtain ⟨-, -, -, -, hc, hi, -⟩ := h
  rcases portPoint_eq (W := W) (P := P) (Q := Q) x with ⟨a, s, h, h'⟩ | ⟨c, z, h, h'⟩
  · exact (congrArg ConnectedComponents.mk h).trans ((hi a s).trans (congrArg e (h' d).symm))
  · exact (congrArg ConnectedComponents.mk h).trans ((hc c z).trans (congrArg e (h' d).symm))

/-- The genus of a component is that of the datum. -/
theorem hasGenus_iff (p : d.Comp) (g : ℕ) : HasGenus W (e p) g ↔ d.genus p = g := by
  obtain ⟨A, hs, hf, hsucc, hc, hi, hp⟩ := h
  refine (Iff.of_eq (congrArg₂ (fun (a : ℤ) (n : ℕ) => a = 2 - 2 * (g : ℤ) - n) (hp p).2
    (natCard_boundary hs hf hsucc hc hi (hp p).1))).trans ?_
  rw [SurfaceDatum.eulerChar]
  omega

/-- In a cobordism between smoothings the components without boundary are those of no port. -/
theorem forall_boundary_ne_iff (h1 : d.succ = sideSucc O O') (h2 : ∀ p, d.windows p = 0)
    (p : d.Comp) :
    (∀ w ∈ Manifold.quarterPlane.boundary W.carrier, ConnectedComponents.mk w ≠ e p) ↔
      p ∉ range (portComp d) := by
  have hport := mk_portPoint h
  obtain ⟨A, hs, hf, -, hc, hi, hp⟩ := h
  constructor
  · rintro h ⟨x, rfl⟩
    exact h _ (portPoint_mem_boundary x) (hport x)
  · intro h w hw he
    by_cases hwf : w ∈ (MarkedSurface.ofBordism W P Q.reverse).free
    · have := (MarkedSurface.ofBordism W P Q.reverse).finite_connectedComponents_free
      have := A.finite_window
      obtain ⟨x | v, hx⟩ := A.componentsEquiv.surjective (ConnectedComponents.mk ⟨w, hwf⟩)
      · rw [A.componentsEquiv_inl] at hx
        have h3 := (congrArg (MarkedSurface.ofBordism W P Q.reverse).freeComponent hx).symm.trans
          ((congrArg ConnectedComponents.mk (hf x)).trans (hi x 1))
        exact h ((e.injective (he.symm.trans h3)) ▸ intv_mem_range h1 x)
      · have h0 := (hp p).1.symm.trans (h2 p)
        rw [Nat.card_eq_zero, or_iff_left (not_infinite_iff_finite.2 inferInstance)] at h0
        refine h0.elim ⟨v, ?_⟩
        rw [A.componentsEquiv_inr] at hx
        exact (congrArg (MarkedSurface.ofBordism W P Q.reverse).freeComponent hx).trans he
    · rcases not_and_or.1 (mt (MarkedSurface.mem_free_iff _).2 hwf) with h' | h'
      · exact h' hw
      rw [not_and_or] at h'
      push Not at h'
      rcases h' with ⟨c, z, hz⟩ | ⟨a, s, -, hz⟩
      · exact h ⟨.inr c, e.injective
          ((hc c z).symm.trans ((congrArg ConnectedComponents.mk hz).trans he))⟩
      · exact h (e.injective ((hi a s).symm.trans
          ((congrArg ConnectedComponents.mk hz).trans he)) ▸ intv_mem_range h1 a)

end Named

/-- **The record and the datum.**  The surface `W` is a cobordism from `O` to `O'` with record `C`
exactly when `C` describes the datum of its marked surface. -/
theorem hasSides_and_isRecord_iff (h : (MarkedSurface.ofBordism W P Q.reverse).HasDatum d)
    {C : Cobordism O O'} : HasSides W P Q ∧ IsRecord W P Q C ↔ Describes C d := by
  have hsides := hasSides_iff h
  obtain ⟨e, h⟩ := h
  have hport := mk_portPoint h
  have hgen := hasGenus_iff h
  have hcount : d.succ = sideSucc O O' → (∀ p, d.windows p = 0) → ∀ g,
      Nat.card {p : ConnectedComponents W.carrier //
        (∀ w ∈ Manifold.quarterPlane.boundary W.carrier, ConnectedComponents.mk w ≠ p) ∧
          HasGenus W p g} = Nat.card {p : d.Comp // p ∉ range (portComp d) ∧ d.genus p = g} :=
    fun h1 h2 g => (Nat.card_congr (e.subtypeEquiv fun p =>
      (and_congr (forall_boundary_ne_iff h h1 h2 p) (hgen p g)).symm)).symm
  constructor
  · rintro ⟨hW, hC⟩
    obtain ⟨h1, h2⟩ := hsides.1 hW
    refine ⟨h1, h2, fun x y => (hC.rel_iff x y).trans ?_, fun x => (hgen _ _).1 ?_,
      fun g => (hC.closed g).trans (hcount h1 h2 g)⟩
    · rw [hport, hport]
      exact e.apply_eq_iff_eq
    · rw [← hport]
      exact hC.genus x
  · intro hC
    refine ⟨hsides.2 ⟨hC.succ_eq, hC.windows_eq⟩, fun x y => (hC.rel_iff x y).trans ?_, fun x => ?_,
      fun g => (hC.closed_eq g).trans (hcount hC.succ_eq hC.windows_eq g).symm⟩
    · rw [hport, hport]
      exact e.apply_eq_iff_eq.symm
    · rw [hport]
      exact (hgen _ _).2 (hC.genus_eq x)

end Datum

end Checks.AbstractCobordism
