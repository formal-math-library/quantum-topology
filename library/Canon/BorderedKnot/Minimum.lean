/-
The type DA bimodule of a minimum.
-/
import Canon.BorderedKnot.Crossing
import Canon.BorderedKnot.Maximum

/-!
# The bimodule of a minimum

A minimum joins the incoming points `c` and `c + 1`.  For `c = 1` the operations are read off
from a graph: a sequence of inputs acts when the weights at the two positions spell a path of
the graph between its two boundary vertices.  For larger `c` the bimodule is the product of the
one at `c - 1` with two positive crossings.  Cancelling pairs joined by unit arrows gives a
homotopy equivalent model whose generators are the partial Kauffman states.

## Main definitions

* `BorderedKnot.MinimumVertex`: the vertices of the operation graph.
* `BorderedKnot.minimum`: the bimodule.
* `BorderedKnot.reducedMinimumOver`: its model on partial Kauffman states.
* `BorderedKnot.minimumArcs`: its one-manifold.
-/

namespace BorderedKnot

/-- A preferred state above a minimum at `c`: the interval `c` is free, and one of its two
neighbours is occupied.

See more: ozsvath-szabo-kauffman-states-bordered p.89
Convention: for every `c`, the partial Kauffman states of the minimum; there are none unless `1 ≤ c` and `c + 1 ≤ m`. -/
def IsPreferred (m c : ℕ) (z : Finset ℕ) : Prop :=
  (1 ≤ c ∧ c + 1 ≤ m) ∧ c ∉ z ∧ (c - 1 ∈ z ∨ c + 1 ∈ z)

/-- The state below a minimum that a preferred state above it determines: one of the occupied
neighbours of the cup is dropped and the others are moved.

See more: ozsvath-szabo-kauffman-states-bordered p.89 -/
def belowMinimum {m k c : ℕ} (z : IdemState m k) (h : IsPreferred m c z.1) :
    IdemState (m - 2) (k - 1) :=
  ⟨(z.1.erase (if c + 1 ∈ z.1 then c + 1 else c - 1)).image (mergeInterval c), by
    have hc := h.1
    refine Finset.mem_powersetCard.2 ⟨fun t ht => ?_, ?_⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
      have := z.le a (Finset.mem_of_mem_erase ha)
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (mergeInterval_le (by omega) (by omega)))
    · rw [Finset.card_image_of_injOn, Finset.card_erase_of_mem, z.card]
      · split
        · assumption
        · exact h.2.2.resolve_right ‹_›
      · refine mergeInterval_injOn hc.1 (fun e => ?_) fun e => h.2.1 (Finset.mem_of_mem_erase e)
        split at e
        · exact (Finset.ne_of_mem_erase e.2) rfl
        · exact ‹¬ _› (Finset.mem_of_mem_erase e.2)⟩

/-- The upward points `Υ₂` below a minimum at `c`, from those above it, `Υ₁`: the points that the
insertion `φ_c = shiftUp c` sends into `Υ₁`, so that `Υ₁` is `φ_c(Υ₂)` together with one of the
two ends.

See more: ozsvath-szabo-kauffman-states-bordered p.88 -/
def minimumPoints (c : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (S.sup id + 1)).filter fun t => shiftUp c t ∈ S

/-- The points below a minimum are those above it other than the two ends, moved. -/
theorem minimumPoints_eq_image (c : ℕ) (S : Finset ℕ) :
    minimumPoints c S = ((S.erase c).erase (c + 1)).image fun t => if t < c then t else t - 2 := by
  ext t
  simp only [minimumPoints, Finset.mem_filter, Finset.mem_range, Finset.mem_image,
    Finset.mem_erase]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨shiftUp c t, ⟨?_, ?_, h⟩, ?_⟩ <;> unfold shiftUp <;> split_ifs <;> omega
  · rintro ⟨a, ⟨h1, h2, ha⟩, rfl⟩
    have hle : a ≤ S.sup id := Finset.le_sup (f := id) ha
    have e : shiftUp c (if a < c then a else a - 2) = a := by
      unfold shiftUp; split_ifs <;> omega
    exact ⟨by split_ifs <;> omega, e.symm ▸ ha⟩

/-- The vertices of the operation graph of a minimum at `c = 1`, named as for an upward right
leg: `boundaryR` is `R_2`, `boundaryLC` is `L_1 C_2`, `innerC` is `C_2`, `power t` is `U_1 ^ t`
and `leftPower t` is `L_1 U_1 ^ t`.

See more: ozsvath-szabo-kauffman-states-bordered p.89 -/
inductive MinimumVertex : Type
  | boundaryR
  | boundaryLC
  | innerC
  | power (t : ℕ)
  | leftPower (t : ℕ)
  deriving DecidableEq

namespace MinimumVertex

/-- Whether paths may begin and end at the vertex. -/
def IsBoundary : MinimumVertex → Prop
  | boundaryR => True
  | boundaryLC => True
  | _ => False

/-- The boundary vertex of a preferred state `z`; `rightUp` says whether the right leg of the
minimum is upward. -/
def ofState (rightUp : Bool) (z : Finset ℕ) : MinimumVertex :=
  if decide (0 ∈ z) = rightUp then boundaryLC else boundaryR

/-- The edge of the operation graph out of a vertex with the given label: `p` is twice the
exponent at the downward leg, `q` twice that at the upward leg, and `hasC` says whether the
exterior generator of the upward leg divides the label.

See more: ozsvath-szabo-kauffman-states-bordered p.89
See more: ozsvath-szabo-kauffman-states-bordered p.91
Convention: where the figure differs from the list, the figure decides, as the samples of p.91 need: `C_2` leads from `L_1` to `L_1 C_2`; `U_1^n L_1` from `C_2` to `L_1 U_1^(n-1)`, as `U_1 L_1` to `L_1` there. The loops labelled `1` are `BorderedKnot.MinimumVertex.IsLoop`. -/
def edge (p q : ℕ) (hasC : Bool) : MinimumVertex → Option MinimumVertex
  | boundaryR => if p = 0 ∧ q = 1 ∧ hasC = false then some innerC else none
  | boundaryLC =>
    if q ≠ 0 ∨ hasC = true then none
    else if p % 2 = 1 then some (power (p / 2))
    else if 0 < p then some (leftPower (p / 2 - 1)) else none
  | innerC =>
    if q ≠ 0 ∨ hasC = true then none
    else if p = 1 then some boundaryLC
    else if p % 2 = 1 then some (leftPower ((p - 1) / 2 - 1))
    else if 0 < p then some (power (p / 2 - 1)) else none
  | power t =>
    if hasC = false then
      if t = 0 ∧ p = 0 ∧ q = 2 then some innerC
      else if t = 0 ∧ p = 0 ∧ q = 1 then some boundaryR else none
    else if q ≠ 0 then none
    else if p % 2 = 0 then
      if 0 < t + p / 2 then some (power (t + p / 2 - 1)) else none
    else if 0 < t + p / 2 then some (leftPower (t + p / 2 - 1)) else some boundaryLC
  | leftPower t =>
    if hasC = false ∨ q ≠ 0 then none
    else if p % 2 = 1 then some (power (t + p / 2))
    else if 0 < t + p / 2 then some (leftPower (t + p / 2 - 1)) else some boundaryLC

variable {m k : ℕ} {S : Finset ℕ}

/-- The edge with the label of a pure element at the positions `1` and `2`. -/
def edgeOf (rightUp : Bool) (a : PureElement m k S) (v : MinimumVertex) : Option MinimumVertex :=
  if rightUp then edge (a.weight 1) (a.weight 2) (decide (2 ∈ a.gens)) v
  else edge (a.weight 2) (a.weight 1) (decide (1 ∈ a.gens)) v

/-- The inputs spell a path from `v` to `w` with no boundary vertex inside. -/
def IsPath (rightUp : Bool) : MinimumVertex → List (PureElement m k S) → MinimumVertex → Prop
  | _, [], _ => False
  | v, [a], w => edgeOf rightUp a v = some w ∧ w.IsBoundary
  | v, a :: b :: as, w =>
    ∃ u, edgeOf rightUp a v = some u ∧ ¬ u.IsBoundary ∧ IsPath rightUp u (b :: as) w

/-- The single input is a loop labelled `1` at a boundary vertex. -/
def IsLoop (rightUp : Bool) (v : MinimumVertex) (as : List (PureElement m k S))
    (w : MinimumVertex) : Prop :=
  ∃ a, as = [a] ∧ v = w ∧ a.weight 1 = 0 ∧ a.weight 2 = 0 ∧
    (if rightUp then 2 else 1) ∉ a.gens

end MinimumVertex

open SliceAlgebra

open Classical in
/-- The operations of a minimum at `c = 1`: on inputs that spell a path of the graph, of which no
exterior generator away from the minimum occurs twice, the output is the rest of the inputs
moved two places to the left. -/
noncomputable def minimumFirstOp {m k : ℕ} {S : Finset ℕ} (S₂ : Finset ℕ)
    (x : {z : IdemState m k // IsPreferred m 1 z.1}) (as : List (PureElement m k S))
    (y : {z : IdemState m k // IsPreferred m 1 z.1}) : SliceAlgebra (m - 2) (k - 1) S₂ :=
  let rightUp := decide (2 ∈ S)
  if DAOperations.Composable x.1 as y.1 ∧
      (as.Pairwise fun (a b : PureElement m k S) => ∀ j ∈ a.gens, 2 < j → j ∉ b.gens) ∧
      (MinimumVertex.IsLoop rightUp (.ofState rightUp x.1.1) as (.ofState rightUp y.1.1) ∨
        MinimumVertex.IsPath rightUp (.ofState rightUp x.1.1) as (.ofState rightUp y.1.1)) then
    pureOf (belowMinimum x.1 x.2) (belowMinimum y.1 y.2)
      (fun t => if t = 0 then 0 else (DAOperations.inputWeight as (t + 2) : ℤ))
      (((as.map fun a : PureElement m k S => a.gens).foldr (· ∪ ·) ∅).filter (2 < ·) |>.image (· - 2))
  else 0

/-- The bimodule with one generator for each preferred state at `c`, zero gradings and the given
operations. -/
noncomputable def minimumOf (m k : ℕ) (S S₂ : Finset ℕ) (c : ℕ)
    (f : {z : IdemState m k // IsPreferred m c z.1} → List (PureElement m k S) →
      {z : IdemState m k // IsPreferred m c z.1} → SliceAlgebra (m - 2) (k - 1) S₂) :
    DAOperations (m - 2) (k - 1) S₂ m k S where
  Gen := {z : IdemState m k // IsPreferred m c z.1}
  fintype := by classical exact Subtype.fintype _
  left z := belowMinimum z.1 z.2
  right z := z.1
  maslov _ := 0
  alexander _ := 0
  op := f

/-- The pairs cancelled in the product of a minimum at `i` with the crossings `P^{i+1}` and
`P^i`: west over east with north over south, and west over west with south over south, when the
states on the two sides agree. -/
def minimumPair {m₂ k₂ : ℕ} {S₂ : Finset ℕ} {m k i : ℕ} {S : Finset ℕ}
    (M : DAOperations m₂ k₂ S₂ m k
      ((S.image (Equiv.swap i (i + 1))).image (Equiv.swap (i + 1) (i + 1 + 1))))
    (g h : ((M.box (positiveCrossing m k (S.image (Equiv.swap i (i + 1))) (i + 1))).box
      (positiveCrossing m k S i)).Gen) : Prop :=
  let corners := fun (g : ((M.box (positiveCrossing m k (S.image (Equiv.swap i (i + 1)))
      (i + 1))).box (positiveCrossing m k S i)).Gen) => (g.1.1.1.2.corner, g.1.2.corner)
  ((corners g = (Corner.west, Corner.east) ∧ corners h = (Corner.north, Corner.south)) ∨
      (corners g = (Corner.west, Corner.west) ∧ corners h = (Corner.south, Corner.south))) ∧
    g.1.2.upper = h.1.2.upper ∧ M.left g.1.1.1.1 = M.left h.1.1.1.1

/-- The iterated product that gives a minimum at `c`, over the upward points `S₂` below it: at
`c = 1` the operation graph, beyond it the minimum at `c - 1` below the crossing `P^c`, below the
crossing `P^{c-1}`. -/
noncomputable def minimumOver (m k : ℕ) (S₂ : Finset ℕ) :
    (c : ℕ) → (S : Finset ℕ) → DAOperations (m - 2) (k - 1) S₂ m k S
  | 0, S => minimumOf m k S S₂ 0 fun _ _ _ => 0
  | 1, S => minimumOf m k S S₂ 1 (minimumFirstOp S₂)
  | i + 2, S =>
    ((minimumOver m k S₂ (i + 1)
        ((S.image (Equiv.swap (i + 1) (i + 2))).image (Equiv.swap (i + 2) (i + 2 + 1)))).box
      (positiveCrossing m k (S.image (Equiv.swap (i + 1) (i + 2))) (i + 2))).box
        (positiveCrossing m k S (i + 1))

/-- The type DA bimodule `Min^c` of a minimum whose ends are the incoming points `c` and `c + 1`,
with upward points `S` above it and `minimumPoints c S = φ_c⁻¹(S)` below it.  For `c = 1` it is
given by the operation graph; for larger `c` it is, by recursion, the box tensor product
`Min^{c-1} ⊠ P^c ⊠ P^{c-1}`, with the upward points between the factors moved by the exchanges of
the crossings.

See more: ozsvath-szabo-kauffman-states-bordered p.90
See more: ozsvath-szabo-kauffman-states-bordered p.95
See more: ozsvath-szabo-kauffman-states-bordered p.100
Convention: `minimumPoints c S` is `Υ₂ = φ_c⁻¹(S)`; the domain is `1 ≤ c`, `c + 1 ≤ m`, one of `c`, `c + 1` in `S`, so `S = φ_c(Υ₂)` with that end; other arguments are unused defaults, without generators outside these bounds on `c`. Products are bracketed from the left. -/
noncomputable def minimum (m k c : ℕ) (S : Finset ℕ) :
    DAOperations (m - 2) (k - 1) (minimumPoints c S) m k S :=
  minimumOver m k (minimumPoints c S) c S

/-! ### The model on partial Kauffman states -/

/-- Of the generators of the product of a minimum at `i` with `P^{i+1}` and `P^i`, those in no
cancelled pair are west of the crossing at `i + 1` over north of that at `i`, where the interval
`i` above is occupied, and east over south elsewhere. -/
def remainingCorners (i : ℕ) (y : Finset ℕ) : Corner × Corner :=
  if i ∈ y then (.west, .north) else (.east, .south)

/-- The remaining corners fit above a state preferred at `i + 1`, and lead to one preferred at
`i`. -/
theorem remainingCorners_spec {m i : ℕ} {y : Finset ℕ} (hi : 1 ≤ i)
    (hy : IsPreferred m (i + 1) y) :
    (remainingCorners i y).2.Fits i y ∧
      (remainingCorners i y).1.Fits (i + 1) ((remainingCorners i y).2.lowerState i y) ∧
      IsPreferred m i ((remainingCorners i y).1.lowerState (i + 1)
        ((remainingCorners i y).2.lowerState i y)) := by
  obtain ⟨⟨-, hm⟩, h1, h2⟩ := hy
  unfold remainingCorners
  split <;> rename_i h <;>
    simp only [Corner.Fits, Corner.lowerState, IsPreferred, Finset.mem_insert, Finset.mem_erase,
      Nat.add_sub_cancel] at h1 h2 ⊢ <;> grind

/-- The remaining generator above a state preferred at `i + 2`. -/
def remainingGen {m k i : ℕ} {S S₂ : Finset ℕ}
    {f : {z : IdemState m k // IsPreferred m (i + 1) z.1} →
      List (PureElement m k
        ((S.image (Equiv.swap (i + 1) (i + 2))).image (Equiv.swap (i + 2) (i + 2 + 1)))) →
      {z : IdemState m k // IsPreferred m (i + 1) z.1} → SliceAlgebra (m - 2) (k - 1) S₂}
    (x : {z : IdemState m k // IsPreferred m (i + 2) z.1}) :
    (((minimumOf m k _ S₂ (i + 1) f).box
        (positiveCrossing m k (S.image (Equiv.swap (i + 1) (i + 2))) (i + 2))).box
      (positiveCrossing m k S (i + 1))).Gen :=
  have h := remainingCorners_spec (by omega : 1 ≤ i + 1) x.2
  have hm : i + 2 + 1 ≤ m := by have := x.2.1.2; omega
  let B : CrossingState m k (i + 1) :=
    ⟨((remainingCorners (i + 1) x.1.1).2, x.1), ⟨by omega, by omega⟩, h.1⟩
  let A : CrossingState m k (i + 2) :=
    ⟨((remainingCorners (i + 1) x.1.1).1, B.lower), ⟨by omega, hm⟩, h.2.1⟩
  ⟨(⟨(⟨A.lower, h.2.2⟩, A), rfl⟩, B), rfl⟩

/-- The remaining generators lie in no cancelled pair. -/
theorem remainingGen_unpaired {m k i : ℕ} {S S₂ : Finset ℕ}
    {f : {z : IdemState m k // IsPreferred m (i + 1) z.1} →
      List (PureElement m k
        ((S.image (Equiv.swap (i + 1) (i + 2))).image (Equiv.swap (i + 2) (i + 2 + 1)))) →
      {z : IdemState m k // IsPreferred m (i + 1) z.1} → SliceAlgebra (m - 2) (k - 1) S₂}
    (x : {z : IdemState m k // IsPreferred m (i + 2) z.1}) :
    DAOperations.IsUnpaired
      (minimumPair (i := i + 1) (S := S) (minimumOf m k _ S₂ (i + 1) f))
      (remainingGen (f := f) x) := by
  intro h
  constructor <;> rintro ⟨hc, -⟩ <;>
    rcases hc with ⟨e, e'⟩ | ⟨e, e'⟩ <;>
    simp only [remainingGen, CrossingState.corner, remainingCorners, Prod.ext_iff] at e e' <;>
    split at * <;> simp_all

/-- The operations of the model of a minimum: at `c = 1` those of the operation graph; beyond,
those left between the remaining generators when the pairs are cancelled in the product of the
model at `c - 1` with the two crossings. -/
noncomputable def reducedMinimumOp (m k : ℕ) (S₂ : Finset ℕ) :
    (c : ℕ) → (S : Finset ℕ) → {z : IdemState m k // IsPreferred m c z.1} →
      List (PureElement m k S) → {z : IdemState m k // IsPreferred m c z.1} →
        SliceAlgebra (m - 2) (k - 1) S₂
  | 0, _ => fun _ _ _ => 0
  | 1, _ => minimumFirstOp S₂
  | i + 2, S => fun x as y =>
    let M := minimumOf m k _ S₂ (i + 1) (reducedMinimumOp m k S₂ (i + 1)
      ((S.image (Equiv.swap (i + 1) (i + 2))).image (Equiv.swap (i + 2) (i + 2 + 1))))
    (((M.box (positiveCrossing m k (S.image (Equiv.swap (i + 1) (i + 2))) (i + 2))).box
      (positiveCrossing m k S (i + 1))).cancel (minimumPair (i := i + 1) (S := S) M)).op
      ⟨remainingGen x, remainingGen_unpaired x⟩ as ⟨remainingGen y, remainingGen_unpaired y⟩

/-- The model of a minimum over given upward points below it. -/
noncomputable def reducedMinimumOver (m k : ℕ) (S₂ : Finset ℕ) (c : ℕ) (S : Finset ℕ) :
    DAOperations (m - 2) (k - 1) S₂ m k S :=
  minimumOf m k S S₂ c (reducedMinimumOp m k S₂ c S)

/-- The one-manifold of a minimum at `c`: its two ends are joined, every other incoming point is
joined to the point below it.

See more: ozsvath-szabo-kauffman-states-bordered p.91 -/
def minimumArcs (c : ℕ) : ℕ ⊕ ℕ → ℕ ⊕ ℕ :=
  Sum.elim (fun t => Sum.inr (shiftUp c t)) fun t =>
    if t = c then Sum.inr (c + 1) else if t = c + 1 then Sum.inr c
    else Sum.inl (if t < c then t else t - 2)

end BorderedKnot
