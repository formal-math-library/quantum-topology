/-
The bracket of a cable as a band sum of strands of colour `1`.
-/
import Canon.Lemmas.ColoredJones.Tail.CableTurning
import Canon.Lemmas.ColoredJones.Tail.StrandStates
import Canon.Lemmas.ColoredJones.Tail.VertexBase

/-!
# The bracket of a cable

The six-vertex model of a cable gives every tail of an arc a bit.  For bands of strands of
colour `1`, an assignment gives such bits to the arcs of every copy and the kernels of the
crossings those of the segments in their grids; at a crossing where a component is removed the
bits do not change.  Both sums are over the bits of the tails of the cable.

## Main results

* `Diagram.PD.bracketAt_cable_eq_bandSum`: the bracket of the cable with `m i` copies of the
  component `i` is the band sum of `m i` strands of colour `1` on each.
-/

open Finset PowerSeries CombinatorialMapB

namespace Diagram

namespace PD

variable (D : PD) (o : D.Orientation) (m : D.Component → ℕ)
variable {R : Type*} [CommRing R] (η A : Rˣ) (φ : PowerSeries ℤ →+* R)

/-- A product of powers of a unit. -/
theorem prod_coe_zpow {ι : Type*} (s : Finset ι) (u : Rˣ) (g : ι → ℤ) :
    ∏ e ∈ s, ((u ^ g e : Rˣ) : R) = ((u ^ ∑ e ∈ s, g e : Rˣ) : R) := by
  rw [← Units.coe_prod]
  congr 1
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [sum_cons, prod_cons, zpow_add, ih]

/-- The arcs of all components are the leaving darts. -/
theorem sum_sum_componentArc {M : Type*} [AddCommMonoid M] (g : D.Dart → M) :
    ∑ i, ∑ e : D.ComponentArc o i, g e.1 = ∑ d : {d : D.Dart // o.out d = true}, g d.1 := by
  refine (Fintype.sum_sigma fun p : (i : D.Component) × D.ComponentArc o i => g p.2.1).symm.trans ?_
  exact Equiv.sum_comp
    ({ toFun := fun p => ⟨p.2.1, p.2.2.1⟩
       invFun := fun d => ⟨D.componentOf d.1, d.1, d.2, rfl⟩
       left_inv := by rintro ⟨i, d, hd, rfl⟩; rfl
       right_inv := fun _ => rfl } :
      ((i : D.Component) × D.ComponentArc o i) ≃ {d : D.Dart // o.out d = true})
    fun d => g d.1

/-- The exponent of `η` of a state of the tails of a cable. -/
def slotExponent (τ : D.Dart → ℤ) (f : D.CableSlot o m → Fin 2) : ℤ :=
  ∑ z : D.CableSlot o m, (if (z.2.2 : ℕ) = 0 then D.pathTurn m τ z.1.1 else 0) * bitSign (f z)

/-- The crossings of the grid over a crossing, in a state of the tails of a cable. -/
noncomputable def gridProduct (f : D.CableSlot o m → Fin 2) (c : D.Crossing) : R :=
  ∏ p : Fin (D.strandMult m (D.outUnder o c)), ∏ q : Fin (D.strandMult m (D.outOver o c)),
    crossingKernel η A φ (D.crossingKind o c) 1 1
      (D.cellValue o m f (D.outUnder o c) p
        (gridDepth (D.crossingKind o c) (D.strandMult m (D.outOver o c)) q + 1) : ℕ)
      (D.cellValue o m f (D.outOver o c) q
        (gridDepth (!D.crossingKind o c) (D.strandMult m (D.outUnder o c)) p + 1) : ℕ)
      (D.cellValue o m f (D.outUnder o c) p
        (gridDepth (D.crossingKind o c) (D.strandMult m (D.outOver o c)) q) : ℕ)
      (D.cellValue o m f (D.outOver o c) q
        (gridDepth (!D.crossingKind o c) (D.strandMult m (D.outUnder o c)) p) : ℕ)

/-- The six-vertex model of a cable, on the names of its tails. -/
theorem bandSum_cable (τ : D.Dart → ℤ) :
    (D.cable m).bandSum (D.cableOrientation o m) η A φ (D.cableTurn m τ) (fun _ => [1]) =
      (∑ f : D.CableSlot o m → Fin 2,
        ((η ^ D.slotExponent o m τ f : Rˣ) : R) * ∏ c, D.gridProduct o m η A φ f c) *
        loopWeight η 1 ^ (D.cable m).loops := by
  classical
  let o' := D.cableOrientation o m
  let E := Equiv.ofBijective _ (D.cableTail_bijective o m)
  let assign : (D.CableSlot o m → Fin 2) ≃ (D.cable m).BandAssignment o' (fun _ => [1]) :=
    { toFun := fun f _ e => (f (E ⟨e.1, e.2.1⟩), ())
      invFun := fun s z => (s _ ⟨(E.symm z).1, (E.symm z).2, rfl⟩).1
      left_inv := fun f => funext fun z => congrArg f (E.apply_symm_apply z)
      right_inv := fun s => by
        funext i e
        obtain ⟨d, hd, rfl⟩ := e
        refine Prod.ext ?_ rfl
        change (s _ ⟨(E.symm (E ⟨d, hd⟩)).1, (E.symm (E ⟨d, hd⟩)).2, rfl⟩).1 = _
        rw [E.symm_apply_apply] }
  have hloop : ∏ _k : Fin (D.cable m).loops, (([1] : List ℕ).map (loopWeight η)).prod =
      (loopWeight η 1 : R) ^ (D.cable m).loops := by simp
  rw [bandSum, hloop]
  congr 1
  refine (Fintype.sum_equiv assign _ _ fun f => ?_).symm
  rw [bandWeight]
  congr 1
  · rw [bandTurn]
    have hcharge : ∀ i (e : (D.cable m).ComponentArc o' i),
        bandCharge [1] (assign f i e) = bitSign (f (E ⟨e.1, e.2.1⟩)) :=
      fun i e => add_zero _
    simp only [hcharge, prod_coe_zpow]
    congr 2
    rw [slotExponent, ← E.sum_comp]
    let g : (D.cable m).Dart → ℤ := fun x => if h : o'.out x = true then
      D.cableTurn m τ x * bitSign (f (E ⟨x, h⟩)) else 0
    refine (sum_congr rfl fun x _ => ?_).trans
      ((((D.cable m).sum_sum_componentArc o' g).symm).trans (sum_congr rfl fun i _ =>
        sum_congr rfl fun e _ => dif_pos e.2.1))
    exact (dif_pos x.2 : g x.1 = _).symm
  · symm
    let G : ((c : D.Crossing) × Fin (D.strandMult m (D.outUnder o c)) ×
        Fin (D.strandMult m (D.outOver o c))) → R := fun w =>
      crossingKernel η A φ (D.crossingKind o w.1) 1 1
        (D.cellValue o m f (D.outUnder o w.1) w.2.1
          (gridDepth (D.crossingKind o w.1) (D.strandMult m (D.outOver o w.1)) w.2.2 + 1) : ℕ)
        (D.cellValue o m f (D.outOver o w.1) w.2.2
          (gridDepth (!D.crossingKind o w.1) (D.strandMult m (D.outUnder o w.1)) w.2.1 + 1) : ℕ)
        (D.cellValue o m f (D.outUnder o w.1) w.2.1
          (gridDepth (D.crossingKind o w.1) (D.strandMult m (D.outOver o w.1)) w.2.2) : ℕ)
        (D.cellValue o m f (D.outOver o w.1) w.2.2
          (gridDepth (!D.crossingKind o w.1) (D.strandMult m (D.outUnder o w.1)) w.2.1) : ℕ)
    refine ((prod_congr rfl fun z _ => ?_).trans ((D.cableCell_bijective o m).prod_comp G)).trans ?_
    swap
    · rw [Fintype.prod_sigma]
      exact prod_congr rfl fun c _ => Fintype.prod_prod_type _
    obtain ⟨hkind, hu, hv, hsu, hsv⟩ := D.cableCell_spec o m z
    have hout : ∀ x (hx : o'.out x = true), (f (E ⟨x, hx⟩) : ℕ) =
        (D.cellValue o m f (D.cableCoord m x).1 (D.leftIndex m (D.cableCoord m x))
          (D.cableCoord m x).2.2 : ℕ) := fun x hx => by
      rw [cellValue, if_pos (D.cableCoord_lt m x).2]
      exact congrArg Fin.val (D.apply_cableTail o m f ⟨x, hx⟩)
    have hin : ∀ x (hx : o'.out ((D.cable m).edge ((D.cable m).opp x)) = true),
        (f (E ⟨_, hx⟩) : ℕ) =
          (D.cellValue o m f (D.cableCoord m x).1 (D.leftIndex m (D.cableCoord m x))
            ((D.cableCoord m x).2.2 + 1) : ℕ) :=
      fun x hx => congrArg Fin.val (D.cableTail_arriving o m f x hx)
    rw [bandCrossing, bandKernel_singleton, hkind]
    change crossingKernel η A φ _ 1 1 (f (E ⟨(D.cable m).inUnder o' z, _⟩) : ℕ)
        (f (E ⟨(D.cable m).inOver o' z, _⟩) : ℕ) (f (E ⟨(D.cable m).outUnder o' z, _⟩) : ℕ)
        (f (E ⟨(D.cable m).outOver o' z, _⟩) : ℕ) = _
    simp only [inUnder, inOver, hin, hout]
    rw [hu, hv, hsu, hsv]
    rfl

/-- A bit for every arc of every copy of every component. -/
abbrev BandBitState : Type :=
  (i : D.Component) → Fin (m i) → D.ComponentArc o i → Fin 2

/-- The bit of a copy at a leaving dart, elsewhere `0`. -/
def bandValue (g : D.BandBitState o m) (d : D.Dart) (k : ℕ) : Fin 2 :=
  if h : o.out d = true ∧ k < D.strandMult m d then
    g (D.componentOf d) ⟨k, h.2⟩ ⟨d, h.1, rfl⟩
  else 0

/-- At the dart of an arc the band value is the bit of that arc and strand. -/
theorem bandValue_arc (g : D.BandBitState o m) (i : D.Component) (k : Fin (m i))
    (e : D.ComponentArc o i) : D.bandValue o m g e.1 k = g i k e := by
  obtain ⟨d, hd, rfl⟩ := e
  exact dif_pos ⟨hd, k.2⟩

/-- The states of bands of colour `1` as bits. -/
def bandBitStateEquiv :
    D.BandBitState o m ≃ D.BandAssignment o (fun i => List.replicate (m i) 1) where
  toFun g i e := bandBits (m i) fun k => D.bandValue o m g e.1 k
  invFun s i k e := bandBit (m i) (s i e) k
  left_inv g := by
    funext i k e
    dsimp only
    rw [bandBit_bandBits _ k.2, bandValue_arc]
  right_inv s := by
    funext i e
    refine (bandBits_inj.2 fun k => ?_).trans (bandBits_bandBit (m i) (s i e))
    exact D.bandValue_arc o m (fun i k e => bandBit (m i) (s i e) k) i k e

/-- A state of the tails of a cable, grid by grid. -/
def slotPartsEquiv : (D.CableSlot o m → Fin 2) ≃ ∀ c : D.Crossing,
    (Fin (D.strandMult m (D.outUnder o c)) → Fin (D.strandMult m (D.outOver o c)) → Fin 2) ×
      (Fin (D.strandMult m (D.outOver o c)) → Fin (D.strandMult m (D.outUnder o c)) → Fin 2) where
  toFun f c := (fun p j => D.slotValue o m f (D.outUnder o c) p j,
    fun q j => D.slotValue o m f (D.outOver o c) q j)
  invFun u z :=
    if D.isOver z.1.1 then withEntry (fun q => withEntry ((u z.1.1.1).2 q) 0 z.2.2) 0 z.2.1
    else withEntry (fun p => withEntry ((u z.1.1.1).1 p) 0 z.2.2) 0 z.2.1
  left_inv f := by
    funext ⟨⟨d, hd⟩, k, j⟩
    have hd' := D.eq_outDart o hd
    have hk : (k : ℕ) < D.strandMult m d := k.2
    have hj : (j : ℕ) < D.strandMult m (D.rot d) := j.2
    have hz : D.slotValue o m f d k j = f ⟨⟨d, hd⟩, k, j⟩ := dif_pos ⟨hd, hk, hj⟩
    dsimp only
    cases hb : D.isOver d <;> rw [hb] at hd'
    · have hk' : (k : ℕ) < D.strandMult m (D.outUnder o d.1) :=
        hk.trans_eq (congrArg (D.strandMult m) hd')
      have hj' : (j : ℕ) < D.strandMult m (D.outOver o d.1) :=
        (hj.trans_eq (congrArg (fun x => D.strandMult m (D.rot x)) hd')).trans_eq
          (D.strandMult_rot_outDart o m false d.1)
      rw [if_neg (by simp), withEntry_of_lt _ _ hk', withEntry_of_lt _ _ hj', ← hz]
      exact congrArg (fun x => D.slotValue o m f x k j) hd'.symm
    · have hk' : (k : ℕ) < D.strandMult m (D.outOver o d.1) :=
        hk.trans_eq (congrArg (D.strandMult m) hd')
      have hj' : (j : ℕ) < D.strandMult m (D.outUnder o d.1) :=
        (hj.trans_eq (congrArg (fun x => D.strandMult m (D.rot x)) hd')).trans_eq
          (D.strandMult_rot_outDart o m true d.1)
      rw [if_pos rfl, withEntry_of_lt _ _ hk', withEntry_of_lt _ _ hj', ← hz]
      exact congrArg (fun x => D.slotValue o m f x k j) hd'.symm
  right_inv u := by
    funext c
    have key : ∀ b, (D.outDart o b c).1 = c ∧ D.isOver (D.outDart o b c) = b :=
      fun b => ⟨D.outDart_fst o b c, D.isOver_outDart o b c⟩
    refine Prod.ext (funext fun p => funext fun j => ?_) (funext fun q => funext fun j => ?_)
    · have h : o.out (D.outUnder o c) = true ∧ (p : ℕ) < D.strandMult m (D.outUnder o c) ∧
          (j : ℕ) < D.strandMult m (D.rot (D.outUnder o c)) :=
        ⟨D.out_outDart o false c, p.2, j.2.trans_eq (D.strandMult_rot_outDart o m false c).symm⟩
      dsimp only
      rw [slotValue, dif_pos h]
      dsimp only
      rw [if_neg (show ¬ D.isOver (D.outUnder o c) = true from Bool.eq_false_iff.1 (key false).2),
        show (D.outUnder o c).1 = c from (key false).1]
      rw [withEntry_of_lt _ _ p.2, withEntry_of_lt _ _ j.2]
    · have h : o.out (D.outOver o c) = true ∧ (q : ℕ) < D.strandMult m (D.outOver o c) ∧
          (j : ℕ) < D.strandMult m (D.rot (D.outOver o c)) :=
        ⟨D.out_outDart o true c, q.2, j.2.trans_eq (D.strandMult_rot_outDart o m true c).symm⟩
      dsimp only
      rw [slotValue, dif_pos h]
      dsimp only
      rw [if_pos (show D.isOver (D.outOver o c) = true from (key true).2),
        show (D.outOver o c).1 = c from (key true).1]
      rw [withEntry_of_lt _ _ q.2, withEntry_of_lt _ _ j.2]

/-- The values on a copy through a crossing: the tails of the cable inside the grid, and the bit
of the arriving arc beyond it. -/
def lineValue (f : D.CableSlot o m → Fin 2) (g : D.BandBitState o m) (d : D.Dart) (k j : ℕ) :
    Fin 2 :=
  if j < D.strandMult m (D.rot d) then D.slotValue o m f d k j
  else D.bandValue o m g (D.edge (D.opp d)) k

/-- The bits of the copies agree with the tails of the cable at the sides of the grids. -/
def Agrees (f : D.CableSlot o m → Fin 2) (g : D.BandBitState o m) : Prop :=
  ∀ i (k : Fin (m i)) (e : D.ComponentArc o i),
    (if D.InCable m e.1.1 then D.slotValue o m f e.1 k 0 else g i k (D.prevArc o e)) = g i k e

instance (f : D.CableSlot o m → Fin 2) (g : D.BandBitState o m) : Decidable (D.Agrees o m f g) :=
  inferInstanceAs (Decidable (∀ i, ∀ k : Fin (m i), ∀ e : D.ComponentArc o i, _ = g i k e))

/-- Agreement, read at the crossings. -/
theorem agrees_iff (f : D.CableSlot o m → Fin 2) (g : D.BandBitState o m) :
    D.Agrees o m f g ↔ ∀ c,
      (∀ p : Fin (D.strandMult m (D.outUnder o c)),
        D.lineValue o m f g (D.outUnder o c) p 0 = D.bandValue o m g (D.outUnder o c) p) ∧
      ∀ q : Fin (D.strandMult m (D.outOver o c)),
        D.lineValue o m f g (D.outOver o c) q 0 = D.bandValue o m g (D.outOver o c) q := by
  have key : ∀ d (hd : o.out d = true) (k : ℕ) (hk : k < D.strandMult m d),
      D.lineValue o m f g d k 0 =
        if D.InCable m d.1 then D.slotValue o m f d k 0
        else g (D.componentOf d) ⟨k, hk⟩ (D.prevArc o ⟨d, hd, rfl⟩) := by
    intro d hd k hk
    rw [lineValue, ← D.bandValue_arc o m g _ ⟨k, hk⟩ (D.prevArc o _)]
    exact if_congr (D.inCable_iff_of_pos m (by omega)).symm rfl rfl
  constructor
  · intro h c
    exact ⟨fun p => by
        rw [key (D.outUnder o c) (D.out_outDart o false c) p p.2]
        exact (h _ ⟨p, p.2⟩ ⟨D.outUnder o c, D.out_outDart o false c, rfl⟩).trans
          (D.bandValue_arc o m g _ ⟨p, p.2⟩ _).symm,
      fun q => by
        rw [key (D.outOver o c) (D.out_outDart o true c) q q.2]
        exact (h _ ⟨q, q.2⟩ ⟨D.outOver o c, D.out_outDart o true c, rfl⟩).trans
          (D.bandValue_arc o m g _ ⟨q, q.2⟩ _).symm⟩
  · intro h i k e
    obtain ⟨d, hd, rfl⟩ := e
    have hd' := D.eq_outDart o hd
    rw [← D.bandValue_arc o m g _ k ⟨d, hd, rfl⟩, ← key d hd k k.2]
    have hk : (k : ℕ) < D.strandMult m d := k.2
    cases hb : D.isOver d <;> rw [hb] at hd'
    · have hk' : (k : ℕ) < D.strandMult m (D.outUnder o d.1) :=
        hk.trans_eq (congrArg (D.strandMult m) hd')
      have h1 := (h d.1).1 ⟨k, hk'⟩
      dsimp only at h1
      rwa [show D.outUnder o d.1 = d from hd'.symm] at h1
    · have hk' : (k : ℕ) < D.strandMult m (D.outOver o d.1) :=
        hk.trans_eq (congrArg (D.strandMult m) hd')
      have h1 := (h d.1).2 ⟨k, hk'⟩
      dsimp only at h1
      rwa [show D.outOver o d.1 = d from hd'.symm] at h1

/-- Where the bits agree, a copy carries through a grid the bits of the tails of the cable. -/
theorem lineValue_eq_cellValue {f : D.CableSlot o m → Fin 2} {g : D.BandBitState o m}
    (h : D.Agrees o m f g) {d : D.Dart} (hd : o.out d = true) {k : ℕ} (hk : k < D.strandMult m d)
    (hpos : 0 < D.strandMult m (D.rot d)) (j : ℕ) :
    D.lineValue o m f g d k j = D.cellValue o m f d k j := by
  rw [lineValue, cellValue]
  split_ifs
  · rfl
  have hin := (D.inCable_iff_of_pos m (Nat.zero_lt_of_lt hk)).2 hpos
  have h1 := D.strandState_eq o m (fun x => D.slotValue o m f x k 0)
    (g (D.componentOf d) ⟨k, hk⟩) (h (D.componentOf d) ⟨k, hk⟩) ⟨d, hd, rfl⟩ hin
    (D.prevArc o ⟨d, hd, rfl⟩)
  rw [← D.bandValue_arc o m g _ ⟨k, hk⟩] at h1
  refine h1.trans ?_
  change D.slotValue o m f (D.nextInCable m (D.edge (D.edge (D.opp d)))) k 0 = _
  rw [D.edge_edge]

/-- The crossings of bands of colour `1`, in the bits of the tails of the cable. -/
theorem prod_bandCrossing_bandBitStateEquiv (g : D.BandBitState o m) :
    ∏ c, D.bandCrossing o η A φ (fun i => List.replicate (m i) 1)
      (D.bandBitStateEquiv o m g) (D.bandBitStateEquiv o m g) c =
      ∑ f : D.CableSlot o m → Fin 2,
        if D.Agrees o m f g then ∏ c, D.gridProduct o m η A φ f c else 0 := by
  classical
  have hcross : ∀ c, D.bandCrossing o η A φ (fun i => List.replicate (m i) 1)
      (D.bandBitStateEquiv o m g) (D.bandBitStateEquiv o m g) c =
      ∑ H : (Fin (D.strandMult m (D.outUnder o c)) → Fin (D.strandMult m (D.outOver o c)) → Fin 2) ×
          (Fin (D.strandMult m (D.outOver o c)) → Fin (D.strandMult m (D.outUnder o c)) → Fin 2),
        if (∀ p : Fin (D.strandMult m (D.outUnder o c)),
              withEntry (H.1 p) (D.bandValue o m g (D.inUnder o c) p) 0 =
                D.bandValue o m g (D.outUnder o c) p) ∧
            ∀ q : Fin (D.strandMult m (D.outOver o c)),
              withEntry (H.2 q) (D.bandValue o m g (D.inOver o c) q) 0 =
                D.bandValue o m g (D.outOver o c) q then
          ∏ p : Fin (D.strandMult m (D.outUnder o c)),
            ∏ q : Fin (D.strandMult m (D.outOver o c)),
              crossingKernel η A φ (D.crossingKind o c) 1 1
              ((withEntry (H.1 p) (D.bandValue o m g (D.inUnder o c) p)
                (gridDepth (D.crossingKind o c) (D.strandMult m (D.outOver o c)) q + 1) :
                  Fin 2) : ℕ)
              ((withEntry (H.2 q) (D.bandValue o m g (D.inOver o c) q)
                (gridDepth (!D.crossingKind o c) (D.strandMult m (D.outUnder o c)) p + 1) :
                  Fin 2) : ℕ)
              ((withEntry (H.1 p) (D.bandValue o m g (D.inUnder o c) p)
                (gridDepth (D.crossingKind o c) (D.strandMult m (D.outOver o c)) q) : Fin 2) : ℕ)
              ((withEntry (H.2 q) (D.bandValue o m g (D.inOver o c) q)
                (gridDepth (!D.crossingKind o c) (D.strandMult m (D.outUnder o c)) p) : Fin 2) : ℕ)
        else 0 := fun c => by
    rw [bandCrossing, Fintype.sum_prod_type]
    exact bandKernel_replicate _ _ _ (fun k => D.bandValue o m g (D.inUnder o c) k)
      (fun k => D.bandValue o m g (D.inOver o c) k) (fun k => D.bandValue o m g (D.outUnder o c) k)
      (fun k => D.bandValue o m g (D.outOver o c) k)
  simp only [hcross, Fintype.prod_sum, Fintype.prod_ite_zero]
  rw [← (D.slotPartsEquiv o m).sum_comp]
  refine sum_congr rfl fun f _ => ?_
  have hU : ∀ c p j, withEntry ((D.slotPartsEquiv o m f c).1 p)
      (D.bandValue o m g (D.inUnder o c) p) j = D.lineValue o m f g (D.outUnder o c) p j := by
    intro c p j
    have h : D.strandMult m (D.rot (D.outUnder o c)) = D.strandMult m (D.outOver o c) :=
      D.strandMult_rot_outDart o m false c
    rw [lineValue]
    split_ifs with hj
    · exact withEntry_of_lt _ _ (hj.trans_eq h)
    · exact withEntry_of_le _ _ (by omega)
  have hO : ∀ c q j, withEntry ((D.slotPartsEquiv o m f c).2 q)
      (D.bandValue o m g (D.inOver o c) q) j = D.lineValue o m f g (D.outOver o c) q j := by
    intro c q j
    have h : D.strandMult m (D.rot (D.outOver o c)) = D.strandMult m (D.outUnder o c) :=
      D.strandMult_rot_outDart o m true c
    rw [lineValue]
    split_ifs with hj
    · exact withEntry_of_lt _ _ (hj.trans_eq h)
    · exact withEntry_of_le _ _ (by omega)
  simp only [hU, hO, ← D.agrees_iff o m f g]
  split_ifs with h
  · refine prod_congr rfl fun c _ => prod_congr rfl fun p _ => prod_congr rfl fun q _ => ?_
    have hpos : ∀ b, 0 < D.strandMult m (D.outDart o (!b) c) →
        0 < D.strandMult m (D.rot (D.outDart o b c)) :=
      fun b hb => hb.trans_eq (D.strandMult_rot_outDart o m b c).symm
    simp only [D.lineValue_eq_cellValue o m h (d := D.outUnder o c) (D.out_outDart o false c) p.2
        (hpos false ((Nat.zero_le _).trans_lt q.2)),
      D.lineValue_eq_cellValue o m h (d := D.outOver o c) (D.out_outDart o true c) q.2
        (hpos true ((Nat.zero_le _).trans_lt p.2))]
  · rfl

/-- The turning of the states of the bands, path by path. -/
theorem sum_agrees_turn {τ : D.Dart → ℤ} (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ)
    (f : D.CableSlot o m → Fin 2) :
    (∑ g : D.BandBitState o m, if D.Agrees o m f g then
      ((η ^ ∑ i, ∑ k : Fin (m i), ∑ e : D.ComponentArc o i, τ e.1 * bitSign (g i k e) : Rˣ) : R)
        else 0) =
      ((η ^ D.slotExponent o m τ f : Rˣ) : R) * loopWeight η 1 ^
        (∑ i, if (univ : Finset (D.ComponentArc o i)).Nonempty ∧
          ∀ e : D.ComponentArc o i, ¬ D.InCable m e.1.1 then m i else 0) := by
  classical
  calc _ = ∑ g : D.BandBitState o m, ∏ i, ∏ k : Fin (m i),
        (if ∀ e, (if D.InCable m e.1.1 then D.slotValue o m f e.1 k 0
            else g i k (D.prevArc o e)) = g i k e then
          ((η ^ ∑ e : D.ComponentArc o i, τ e.1 * bitSign (g i k e) : Rˣ) : R) else 0) := by
        refine sum_congr rfl fun g _ => ?_
        simp only [Fintype.prod_ite_zero, prod_coe_zpow]
        exact if_congr Iff.rfl rfl rfl
    _ = ∏ i, ∏ k : Fin (m i), ∑ g : D.ComponentArc o i → Fin 2,
        (if ∀ e, (if D.InCable m e.1.1 then D.slotValue o m f e.1 k 0
            else g (D.prevArc o e)) = g e then
          ((η ^ ∑ e : D.ComponentArc o i, τ e.1 * bitSign (g e) : Rˣ) : R) else 0) := by
        simp only [Fintype.prod_sum]
    _ = _ := by
      rw [prod_congr rfl fun i _ => prod_congr rfl fun (k : Fin (m i)) _ =>
        D.sum_strandStates o m η hτ (show 0 < m i from (Nat.zero_le _).trans_lt k.2)
          fun x => D.slotValue o m f x (k : ℕ) 0]
      simp only [prod_mul_distrib, prod_coe_zpow, prod_const, card_univ, Fintype.card_fin]
      congr 1
      · congr 2
        let F : D.Dart → ℤ := fun d => if D.InCable m d.1 then
          D.pathTurn m τ d * ∑ k : Fin (D.strandMult m d), bitSign (D.slotValue o m f d k 0)
          else 0
        have hF : ∀ i, ∑ k : Fin (m i), ∑ e : D.ComponentArc o i,
            (if D.InCable m e.1.1 then
              D.pathTurn m τ e.1 * bitSign (D.slotValue o m f e.1 k 0) else 0) =
            ∑ e : D.ComponentArc o i, F e.1 := fun i => by
          rw [sum_comm]
          refine sum_congr rfl ?_
          rintro ⟨d, hd, rfl⟩ -
          by_cases hin : D.InCable m d.1
          · simp only [F, if_pos hin, mul_sum]
            rfl
          · simp only [F, if_neg hin, sum_const_zero]
        rw [sum_congr rfl fun i _ => hF i, D.sum_sum_componentArc o F, slotExponent,
          Fintype.sum_sigma]
        refine sum_congr rfl ?_
        rintro ⟨d, hd⟩ -
        rw [Fintype.sum_prod_type]
        by_cases hin : D.InCable m d.1
        · simp only [F, if_pos hin, mul_sum]
          refine sum_congr rfl fun k _ => ?_
          have h0 : 0 < D.strandMult m (D.rot d) := InCable.strandMult_pos hin _
          rw [sum_eq_single_of_mem (⟨0, h0⟩ : Fin (D.strandMult m (D.rot d))) (mem_univ _)
            fun j _ hj => by rw [if_neg fun h => hj (Fin.ext h), zero_mul]]
          rw [if_pos rfl, slotValue, dif_pos ⟨hd, k.2, h0⟩]
        · simp only [F, if_neg hin]
          refine (sum_eq_zero fun k _ => sum_eq_zero fun j _ => absurd ?_ hin).symm
          exact (D.inCable_iff_of_pos m ((Nat.zero_le _).trans_lt k.2)).2
            ((Nat.zero_le _).trans_lt j.2)
      · rw [← prod_pow_eq_pow_sum]
        refine prod_congr rfl fun i _ => ?_
        split_ifs <;> simp

/-- The components of the cable without crossings are the copies of the circles and of the
components without kept crossings. -/
theorem sum_free_add_loops :
    (∑ i, if (univ : Finset (D.ComponentArc o i)).Nonempty ∧
        ∀ e : D.ComponentArc o i, ¬ D.InCable m e.1.1 then m i else 0) +
      ∑ k : Fin D.loops, m (D.loopComponent k) = (D.cable m).loops := by
  classical
  change _ = ∑ i : D.Component,
    if ∀ d : D.Dart, D.componentOf d = i → ¬ D.InCable m d.1 then m i else 0
  have harc : ∀ d, (univ : Finset (D.ComponentArc o (D.componentOf d))).Nonempty := fun d => by
    refine univ_nonempty_iff.2 ?_
    cases ho : o.out d
    · exact ⟨⟨D.opp d, by rw [o.out_opp, ho]; rfl, D.componentOf_opp d⟩⟩
    · exact ⟨⟨d, ho, rfl⟩⟩
  have hcircle : ∑ k : Fin D.loops, m (D.loopComponent k) =
      ∑ i with ¬ (univ : Finset (D.ComponentArc o i)).Nonempty, m i := by
    refine (sum_image D.loopComponent_injective.injOn).symm.trans (sum_congr ?_ fun _ _ => rfl)
    ext i
    simp only [mem_image, mem_univ, true_and, mem_filter]
    rcases D.exists_eq_componentOf_or_loopComponent i with ⟨d, rfl⟩ | ⟨k, rfl⟩
    · exact iff_of_false (fun ⟨k, hk⟩ => D.componentOf_ne_loopComponent d k hk.symm)
        (fun h => h (harc d))
    · exact iff_of_true ⟨k, rfl⟩
        (fun ⟨e, _⟩ => D.componentOf_ne_loopComponent e.1 k e.2.2)
  rw [hcircle, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hiff : (∀ e : D.ComponentArc o i, ¬ D.InCable m e.1.1) ↔
      ∀ d : D.Dart, D.componentOf d = i → ¬ D.InCable m d.1 := by
    refine ⟨fun h d hd => ?_, fun h e => h e.1 e.2.2⟩
    cases ho : o.out d
    · exact h ⟨D.opp d, by rw [o.out_opp, ho]; rfl, (D.componentOf_opp d).trans hd⟩
    · exact h ⟨d, ho, hd⟩
  by_cases hne : (univ : Finset (D.ComponentArc o i)).Nonempty
  · simp only [hne, hiff, true_and, not_true_eq_false, if_false, add_zero]
  · simp only [hne, false_and, not_false_eq_true, if_false, if_true, zero_add]
    rw [if_pos]
    exact hiff.1 fun e => absurd ⟨e, mem_univ e⟩ hne

/-- The band sum of strands of colour `1`, in the bits of the tails of the cable. -/
theorem bandSum_replicate {τ : D.Dart → ℤ}
    (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) :
    D.bandSum o η A φ τ (fun i => List.replicate (m i) 1) =
      (∑ f : D.CableSlot o m → Fin 2,
        ((η ^ D.slotExponent o m τ f : Rˣ) : R) * ∏ c, D.gridProduct o m η A φ f c) *
        loopWeight η 1 ^ (D.cable m).loops := by
  classical
  have hturn : ∀ g, D.bandTurn o η τ (fun i => List.replicate (m i) 1)
      (D.bandBitStateEquiv o m g) =
      ((η ^ ∑ i, ∑ k : Fin (m i), ∑ e : D.ComponentArc o i, τ e.1 * bitSign (g i k e) : Rˣ) :
        R) := by
    intro g
    rw [bandTurn]
    simp only [prod_coe_zpow]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (γ := Fin (m i))]
    refine sum_congr rfl fun e _ => ?_
    rw [← mul_sum]
    refine congrArg (τ e.1 * ·) ((bandCharge_bandBits _ _).trans (sum_congr rfl fun k _ => ?_))
    rw [bandValue_arc]
    rfl
  have hloops : ∏ k : Fin D.loops,
      ((List.replicate (m (D.loopComponent k)) 1).map (loopWeight η)).prod =
      (loopWeight η 1 : R) ^ ∑ k : Fin D.loops, m (D.loopComponent k) := by
    simp [List.map_replicate, prod_pow_eq_pow_sum]
  have hweight : ∀ g, D.bandWeight o η A φ τ (fun i => List.replicate (m i) 1)
      (D.bandBitStateEquiv o m g) = ∑ f : D.CableSlot o m → Fin 2,
        (if D.Agrees o m f g then
          ((η ^ ∑ i, ∑ k : Fin (m i), ∑ e : D.ComponentArc o i, τ e.1 * bitSign (g i k e) : Rˣ) : R)
          else 0) * ∏ c, D.gridProduct o m η A φ f c := by
    intro g
    rw [bandWeight, hturn, D.prod_bandCrossing_bandBitStateEquiv o m η A φ, mul_sum]
    exact sum_congr rfl fun f _ => by rw [mul_ite, mul_zero, ite_mul, zero_mul]
  rw [bandSum, hloops, ← (D.bandBitStateEquiv o m).sum_comp]
  rw [sum_congr rfl fun g _ => hweight g, sum_comm]
  rw [sum_congr rfl fun f _ => (sum_mul _ _ _).symm]
  rw [sum_congr rfl fun f _ => congrArg (· * _) (D.sum_agrees_turn o m η hτ f)]
  rw [← D.sum_free_add_loops o m, pow_add, sum_mul, sum_mul]
  exact sum_congr rfl fun f _ => by ring

/-- **The bracket of a cable is the band sum of strands of colour `1`.** -/
theorem bracketAt_cable_eq_bandSum (hη : η ^ 4 = -A ^ 2)
    (hφ : φ X = ((A ^ (-4 : ℤ) : Rˣ) : R)) (o : D.Orientation) {τ : D.Dart → ℤ}
    (hτ : IsTurning D.rotPerm D.edgePerm (fun _ => -1) τ) (m : D.Component → ℕ) :
    LinkPoly.bracketAt A (D.cable m) =
      D.bandSum o η A φ τ (fun i => List.replicate (m i) 1) := by
  rw [(D.cable m).bracketAt_eq_vertexSum_one η A hη φ hφ (D.isStateTurning_cableTurn m hτ),
    ← (D.cable m).bandSum_singleton (D.cableOrientation o m) η A φ (D.cableTurn_edge m hτ.odd) 1,
    bandSum_cable, D.bandSum_replicate o m η A φ hτ]

end PD

end Diagram
