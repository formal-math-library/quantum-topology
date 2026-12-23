/-
A split surface with both sides of its seam on one region vanishes at `ω ^ 2 = -1`.
-/
import Canon.ClarkMorrisonWalker.Category
import Canon.Lemmas.ClarkMorrisonWalker.PointClasses

/-!
# A split surface across a seam

Let `S` be one circle without marks and `T` a circle with one source and one sink.  The surface
from `S` to `T` with one seam and one region of genus zero is cut by neck cutting into two surfaces
that differ by a dot moved across the seam.  A dot moves across an open seam at the cost of a sign
when `ω ^ 2 = -1`: a small closed seam beside it carries the dot over, and reconnecting removes it.
So the surface vanishes.

## Main results

* `ClarkMorrisonWalker.SplitSlide.ofSurface_oneRegion`: that surface is zero.
-/

noncomputable section

open scoped Classical

namespace ClarkMorrisonWalker

open CategoryTheory Sum Function Relation LocalPicture

variable {S T U : DisorientedSmoothing}

namespace DisorientedSurface

/-- The surface with given seams and with regions of genus zero given by colouring the pieces of
boundary. -/
def ofColouring {Z K : Type} [Finite Z] [Finite K] (seamOf : EndMark S T → Z)
    (regionOf : BoundaryPiece S T Z → K)
    (hstep : ∀ p q, IntervalStep seamOf p q → regionOf p = regionOf q)
    (hends : ∀ z, (∀ m, seamOf m ≠ z) ∨ ∃ a b : EndMark S T,
      a.isEntry = true ∧ b.isEntry = false ∧ ∀ m, seamOf m = z ↔ m = a ∨ m = b) :
    DisorientedSurface S T where
  Seam := Z
  Region := K
  seamOf := seamOf
  regionOf := regionOf
  regionOf_step := hstep
  euler r := 2 - Nat.card (BoundaryCurveOf seamOf regionOf r)
  dots _ := 0
  seam_ends := hends
  exists_genus _ := ⟨0, by simp⟩

/-- Boundary curves counted by a labelling of the pieces of boundary. -/
theorem natCard_curves {Z K C : Type} {seamOf : EndMark S T → Z}
    {regionOf : BoundaryPiece S T Z → K}
    (hstep : ∀ p q, IntervalStep seamOf p q → regionOf p = regionOf q)
    (κ : BoundaryPiece S T Z → C) (rep : C → BoundaryPiece S T Z)
    (hκ : ∀ p q, IntervalStep seamOf p q → κ p = κ q) (hrep : ∀ c, κ (rep c) = c)
    (hconn : ∀ p, EqvGen (IntervalStep seamOf) p (rep (κ p))) (r : K) :
    Nat.card (BoundaryCurveOf seamOf regionOf r) =
      Nat.card {c // regionOf (rep c) = r} := by
  refine (Diagram.PD.natCard_quot_fibre regionOf hstep r).trans (Nat.card_congr ?_)
  refine Equiv.subtypeEquiv (Equiv.ofBijective (Quot.lift κ hκ) ⟨?_, fun c =>
    ⟨Quot.mk _ (rep c), hrep c⟩⟩) (Quot.ind fun p => ?_)
  · rintro ⟨p⟩ ⟨q⟩ (e : κ p = κ q)
    exact (Quot.eqvGen_sound (hconn p)).trans
      ((congrArg (fun c => Quot.mk _ (rep c)) e).trans (Quot.eqvGen_sound (hconn q)).symm)
  · show regionOf p = r ↔ regionOf (rep (κ p)) = r
    rw [show regionOf p = regionOf (rep (κ p)) from
      congrArg (Quot.lift regionOf hstep) (Quot.eqvGen_sound (hconn p))]

/-- A glued surface is a given one if seams and regions of the two pieces map onto its seams and
regions as the gluing identifies them, and Euler characteristics and dots add up. -/
theorem comp_isHomeomorphic_of {f : DisorientedSurface S T} {g : DisorientedSurface T U}
    {M : DisorientedSurface S U} [Fintype f.Region] [Fintype g.Region]
    [Fintype (T.Source × Bool)] (φ : f.Seam ⊕ g.Seam → M.Seam) (φ' : M.Seam → f.Seam ⊕ g.Seam)
    (ψ : f.Region ⊕ g.Region → M.Region) (ψ' : M.Region → f.Region ⊕ g.Region)
    (hseam : ∀ m : T.Mark, φ (inl (f.seamOf (inr m))) = φ (inr (g.seamOf (inl m))))
    (hcircle : ∀ c, ψ (inl (f.regionOf (inr (inl c)))) = ψ (inr (g.regionOf (inl c))))
    (hside : ∀ (m : T.Mark) i, ψ (inl (f.regionOf (sidePiece f.seamOf (inr m) i))) =
      ψ (inr (g.regionOf (sidePiece g.seamOf (inl m) i))))
    (hφ : ∀ z, φ (φ' z) = z) (hψ : ∀ r, ψ (ψ' r) = r)
    (hφ' : ∀ a, Quot.mk (f.SeamJoined g) a = Quot.mk _ (φ' (φ a)))
    (hψ' : ∀ a, Quot.mk (f.RegionJoined g) a = Quot.mk _ (ψ' (ψ a)))
    (hbot : ∀ m, φ (inl (f.seamOf (inl m))) = M.seamOf (inl m))
    (htop : ∀ m, φ (inr (g.seamOf (inr m))) = M.seamOf (inr m))
    (hcbot : ∀ c, ψ (inl (f.regionOf (inl c))) = M.regionOf (inl c))
    (hctop : ∀ c, ψ (inr (g.regionOf (inr (inl c)))) = M.regionOf (inr (inl c)))
    (hleft : ∀ z i, ψ (inl (f.regionOf (inr (inr (z, i))))) =
      M.regionOf (inr (inr (φ (inl z), i))))
    (hright : ∀ z i, ψ (inr (g.regionOf (inr (inr (z, i))))) =
      M.regionOf (inr (inr (φ (inr z), i))))
    (heuler : ∀ r, M.euler r = (∑ a, if ψ (inl a) = r then f.euler a else 0) +
      (∑ a, if ψ (inr a) = r then g.euler a else 0) -
        ∑ x : T.Source × Bool,
          if ψ (inl (f.regionOf (sidePiece f.seamOf (inr (inl x.1)) x.2))) = r then 1 else 0)
    (hdots : ∀ r, M.dots r = (∑ a, if ψ (inl a) = r then f.dots a else 0) +
      ∑ a, if ψ (inr a) = r then g.dots a else 0) :
    (f.comp g).IsHomeomorphic M := by
  let eZ : Quot (f.SeamJoined g) ≃ M.Seam :=
    { toFun := Quot.lift φ (by rintro _ _ ⟨m, rfl, rfl⟩; exact hseam m)
      invFun := fun z => Quot.mk _ (φ' z)
      left_inv := Quot.ind fun a => (hφ' a).symm
      right_inv := hφ }
  let eR : Quot (f.RegionJoined g) ≃ M.Region :=
    { toFun := Quot.lift ψ (by
        rintro _ _ (⟨c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
        exacts [hcircle c, hside m i])
      invFun := fun r => Quot.mk _ (ψ' r)
      left_inv := Quot.ind fun a => (hψ' a).symm
      right_inv := hψ }
  have hC : ∀ (C : Quot (f.RegionJoined g)) a, Quot.mk _ a = C ↔ ψ a = eR C := fun C a =>
    eR.injective.eq_iff.symm
  refine ⟨eZ, eR, ?_, ?_, fun C => ?_, fun C => ?_⟩
  · rintro (m | m)
    exacts [hbot m, htop m]
  · rintro (c | c | ⟨z, i⟩)
    · exact hcbot c
    · exact hctop c
    · induction z using Quot.ind with
      | mk z =>
        rcases z with z | z
        exacts [hleft z i, hright z i]
  · refine (heuler (eR C)).trans ?_
    show _ = f.glueEuler g C
    unfold glueEuler fiberSum
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;>
      exact Finset.sum_congr rfl fun a _ => (if_congr (hC C _) rfl rfl).symm
  · refine (hdots (eR C)).trans ?_
    show _ = fiberSum (Sum.elim f.dots g.dots) _ _
    unfold fiberSum
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun a _ => (if_congr (hC C _) rfl rfl).symm)
      (Finset.sum_congr rfl fun a _ => (if_congr (hC C _) rfl rfl).symm)

end DisorientedSurface

namespace SplitSlide

open DisorientedSurface

variable [Unique S.Circle] [IsEmpty S.Source] [IsEmpty S.Sink]
  [IsEmpty T.Circle] [Unique T.Source] [Unique T.Sink]
  (hT : ∀ x : T.Source × Bool, (T.interval x).2 = x.2)

omit [IsEmpty T.Circle] [Unique T.Source] [Unique T.Sink] in
include hT in
/-- An interval of the top end keeps the side. -/
theorem interval_symm_snd (t : T.Sink) (b : Bool) : (T.interval.symm (t, b)).2 = b := by
  have h := hT (T.interval.symm (t, b))
  rwa [Equiv.apply_symm_apply, eq_comm] at h

omit [Unique S.Circle] [IsEmpty T.Circle] in
/-- One seam from the sink at the top to the source there. -/
theorem seam_ends_unit (z : Unit) : (∀ _m : EndMark S T, () ≠ z) ∨ ∃ a b : EndMark S T,
    a.isEntry = true ∧ b.isEntry = false ∧ ∀ m, () = z ↔ m = a ∨ m = b := by
  refine .inr ⟨inr (inl default), inr (inr default), rfl, rfl, fun m => iff_of_true rfl ?_⟩
  rcases m with (s | t) | (s | t)
  exacts [isEmptyElim s, isEmptyElim t, .inl (by rw [Unique.eq_default s]),
    .inr (by rw [Unique.eq_default t])]

variable (S T) in
/-- The surface with one seam and one region: the circle split off across the seam. -/
def oneRegion : DisorientedSurface S T :=
  ofColouring (Z := Unit) (K := Unit) (fun _ => ()) (fun _ => ()) (fun _ _ _ => rfl) seam_ends_unit

omit [Unique S.Circle] [IsEmpty T.Circle] in
/-- A surface with one seam and one region of Euler characteristic `-1` without dots is
`oneRegion`. -/
theorem isHomeomorphic_oneRegion (Y : DisorientedSurface S T) [Unique Y.Seam] [Unique Y.Region]
    (heuler : ∀ r, Y.euler r = (oneRegion S T).euler ()) (hdots : ∀ r, Y.dots r = 0) :
    Y.IsHomeomorphic (oneRegion S T) :=
  ⟨Equiv.ofUnique _ Unit, Equiv.ofUnique _ Unit, fun _ => rfl, fun _ => rfl,
    fun r => (heuler r).symm, fun r => (hdots r).symm⟩

/-- The colour of a piece with the circle on the fringe side of the seam. -/
def twoColour {Z : Type} : BoundaryPiece S T Z → Bool
  | inl _ => true
  | inr (inl c) => isEmptyElim c
  | inr (inr (_, b)) => b

omit [Unique S.Circle] [IsEmpty S.Sink] [Unique T.Source] [Unique T.Sink] in
include hT in
/-- The two ends of an interval have one colour. -/
theorem twoColour_step (p q : BoundaryPiece S T Unit)
    (h : IntervalStep (fun _ : EndMark S T => ()) p q) : twoColour p = twoColour q := by
  rcases h with ⟨x, -, -⟩ | ⟨x, rfl, rfl⟩
  exacts [isEmptyElim x.1, (hT x).symm]

/-- The surface with one seam between two regions, the circle on the fringe side. -/
def twoRegions : DisorientedSurface S T :=
  ofColouring (Z := Unit) (K := Bool) (fun _ => ()) twoColour (twoColour_step hT) seam_ends_unit

/-- The colours of a surface with the open seam `true` and a small closed seam `false` on its
fringe side, the fringe of that pointing out of the small disc `2`. -/
def threeColour : BoundaryPiece S T Bool → Fin 3
  | inl _ => 1
  | inr (inl c) => isEmptyElim c
  | inr (inr (z, b)) => if b then 1 else if z then 0 else 2

/-- The open seam and a small closed seam beside it. -/
def threeRegions : DisorientedSurface S T :=
  ofColouring (Z := Bool) (K := Fin 3) (fun _ => true) threeColour
    (fun p q h => by
      rcases h with ⟨x, -, -⟩ | ⟨x, rfl, rfl⟩
      · exact isEmptyElim x.1
      · simp [threeColour, sidePiece, hT x])
    (fun z => by
      cases z
      · exact .inl fun _ => Bool.noConfusion
      · refine .inr ⟨inr (inl default), inr (inr default), rfl, rfl, fun m => iff_of_true rfl ?_⟩
        rcases m with (s | t) | (s | t)
        exacts [isEmptyElim s, isEmptyElim t, .inl (by rw [Unique.eq_default s]),
          .inr (by rw [Unique.eq_default t])])

omit [Unique S.Circle] [IsEmpty S.Sink] [IsEmpty T.Circle] [Unique T.Source] [Unique T.Sink] in
include hT in
/-- Where every piece is a curve of its own, a region has as many curves as pieces. -/
theorem natCard_curves_self {Z K : Type} (seamOf : EndMark S T → Z)
    (regionOf : BoundaryPiece S T Z → K)
    (hstep : ∀ p q, IntervalStep seamOf p q → regionOf p = regionOf q)
    (hseam : ∀ m m', seamOf m = seamOf m') (r : K) :
    Nat.card (BoundaryCurveOf seamOf regionOf r) = Nat.card {p // regionOf p = r} := by
  have hsame : ∀ p q, IntervalStep seamOf p q → p = q := by
    rintro p q (⟨x, -, -⟩ | ⟨x, rfl, rfl⟩)
    · exact isEmptyElim x.1
    · rw [sidePiece, sidePiece, hT x, hseam]
  exact natCard_curves hstep id id hsame (fun _ => rfl) (fun _ => .refl _) r

/-- The pieces of boundary by circle and seam sides. -/
def pieceEquiv (Z : Type) : BoundaryPiece S T Z ≃ Unit ⊕ Z × Bool :=
  (Equiv.sumCongr (Equiv.ofUnique S.Circle Unit) (Equiv.emptySum T.Circle (Z × Bool)))

include hT in
/-- Euler characteristics of the models. -/
theorem euler_models :
    (∀ r, (oneRegion S T).euler r = -1) ∧
      (∀ r : Bool, (twoRegions hT (S := S)).euler r = if r then 0 else 1) ∧
      ∀ r : Fin 3, (threeRegions hT (S := S)).euler r = if r = 1 then -1 else 1 := by
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_⟩
  · show (2 : ℤ) - Nat.card (BoundaryCurveOf _ _ r) = _
    erw [natCard_curves_self hT (S := S) (fun _ => ()) (fun _ => ()) (fun _ _ _ => rfl)
      (fun _ _ => rfl)]
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv (p := fun _ => () = r) fun _ => rfl),
      Nat.card_congr (pieceEquiv Unit)]
    simp
  · show (2 : ℤ) - Nat.card (BoundaryCurveOf _ _ r) = _
    rw [natCard_curves_self hT _ _ (twoColour_step hT) (fun _ _ => rfl),
      Nat.card_congr ((pieceEquiv (S := S) (T := T) Unit).subtypeEquiv
        (q := fun x => Sum.elim (fun _ => true) Prod.snd x = r) fun p => by
          rcases p with c | c | x
          exacts [Iff.rfl, isEmptyElim c, Iff.rfl]), Nat.card_eq_fintype_card]
    revert r
    decide
  · show (2 : ℤ) - Nat.card (BoundaryCurveOf _ _ r) = _
    rw [natCard_curves_self hT (fun _ => true) threeColour
        (fun p q h => (threeRegions hT (S := S)).regionOf_step p q h) (fun _ _ => rfl),
      Nat.card_congr ((pieceEquiv (S := S) (T := T) Bool).subtypeEquiv
        (q := fun x => Sum.elim (fun _ => (1 : Fin 3))
          (fun y => if y.2 then 1 else if y.1 then 0 else 2) x = r) fun p => by
          rcases p with c | c | x
          exacts [Iff.rfl, isEmptyElim c, Iff.rfl]), Nat.card_eq_fintype_card]
    revert r
    decide

section beside

variable {M : DisorientedSmoothing}

/-- The seam at the top mark of `T`, beside circles. -/
def besideSeamOf [IsEmpty M.Source] [IsEmpty M.Sink] : EndMark S (T.disjointUnion M) → Unit :=
  fun _ => ()

variable [IsEmpty M.Source] [IsEmpty M.Sink]

/-- Colours with circles beside the top: `true` is the fringe side. -/
def besideColour (col : M.Circle → Bool) : BoundaryPiece S (T.disjointUnion M) Unit → Bool
  | inl _ => true
  | inr (inl (inl c)) => isEmptyElim c
  | inr (inl (inr c)) => col c
  | inr (inr (_, b)) => b

/-- The split surface with holes on circles of given colours. -/
def besideCircles (col : M.Circle → Bool) : DisorientedSurface S (T.disjointUnion M) :=
  ofColouring (Z := Unit) (K := Bool) besideSeamOf (besideColour col)
    (fun p q h => by
      rcases h with ⟨x, -, -⟩ | ⟨⟨s | s, b⟩, rfl, rfl⟩
      exacts [isEmptyElim x.1, (hT (s, b)).symm, isEmptyElim s])
    (fun z => by
      refine .inr ⟨inr (inl (inl default)), inr (inr (inl default)), rfl, rfl,
        fun m => iff_of_true rfl ?_⟩
      rcases m with (s | t) | ((s | s) | (t | t))
      exacts [isEmptyElim s, isEmptyElim t, .inl (by rw [Unique.eq_default s]), isEmptyElim s,
        .inr (by rw [Unique.eq_default t]), isEmptyElim t])

include hT in
/-- The Euler characteristics with holes. -/
theorem euler_besideCircles (col : M.Circle → Bool) (r : Bool) :
    (besideCircles hT col (S := S)).euler r =
      (if r then 0 else 1) - (Nat.card {c // col c = r} : ℤ) := by
  have := Fintype.ofFinite M.Circle
  let hs := (besideCircles hT col (S := S)).regionOf_step
  show (2 : ℤ) - Nat.card (BoundaryCurveOf _ _ r) = _
  rw [natCard_curves (seamOf := besideSeamOf) (regionOf := besideColour col) hs id id
      (by
        rintro p q (⟨x, -, -⟩ | ⟨⟨s | s, b⟩, rfl, rfl⟩)
        · exact isEmptyElim x.1
        · exact congrArg (fun i => inr (inr ((), i))) (hT (s, b)).symm
        · exact isEmptyElim s)
      (fun _ => rfl) (fun _ => .refl _)]
  let e : BoundaryPiece S (T.disjointUnion M) Unit ≃ (Unit ⊕ Bool) ⊕ M.Circle :=
    { toFun := fun
        | inl _ => inl (inl ())
        | inr (inl (inl c)) => isEmptyElim c
        | inr (inl (inr c)) => inr c
        | inr (inr (_, b)) => inl (inr b)
      invFun := fun
        | inl (inl _) => inl default
        | inl (inr b) => inr (inr ((), b))
        | inr c => inr (inl (inr c))
      left_inv := by
        rintro (c | (c | c) | ⟨z, b⟩)
        exacts [congrArg inl (Unique.default_eq c), isEmptyElim c, rfl, rfl]
      right_inv := by rintro ((c | b) | c) <;> rfl }
  rw [Nat.card_congr (e.subtypeEquiv (q := fun x =>
    Sum.elim (Sum.elim (fun _ => true) id) col x = r) fun p => by
      rcases p with c | (c | c) | x
      exacts [Iff.rfl, isEmptyElim c, Iff.rfl, Iff.rfl]), Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Finset.card_filter,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  cases r <;> simp <;> rw [Finset.card_filter, Nat.cast_sum] <;> ring_nf <;> congr!

end beside

/-- The colours with four marks on the fringe side: `2` is the small disc. -/
def marksColour : BoundaryPiece S (T.disjointUnion fourMarks) (Fin 3) → Fin 3
  | inl _ => 1
  | inr (inl (inl c)) => isEmptyElim c
  | inr (inl (inr c)) => c.elim
  | inr (inr (z, b)) => if b then 1 else if z = 2 then 2 else 0

/-- The seams with four marks: two from the top to them, one between them. -/
def marksSeamOf : EndMark S (T.disjointUnion fourMarks) → Fin 3
  | inl m => m.elim isEmptyElim isEmptyElim
  | inr (inl (inl _)) => 0
  | inr (inr (inl _)) => 1
  | inr (inl (inr s)) => if s then 1 else 2
  | inr (inr (inr t)) => if t then 2 else 0

/-- The split surface outside a disc crossed by its seam and by the small closed seam. -/
def besideMarks : DisorientedSurface S (T.disjointUnion fourMarks) :=
  ofColouring (Z := Fin 3) (K := Fin 3) marksSeamOf marksColour
    (fun p q h => by
      rcases h with ⟨x, -, -⟩ | ⟨⟨s | s, b⟩, rfl, rfl⟩
      · exact isEmptyElim x.1
      · show (if b then (1 : Fin 3) else if (0 : Fin 3) = 2 then 2 else 0) =
          if (T.interval (s, b)).2 then 1 else if (1 : Fin 3) = 2 then 2 else 0
        rw [hT (s, b)]
        cases b <;> rfl
      · cases b <;> cases s <;> rfl)
    (fun z => by
      fin_cases z
      · refine .inr ⟨inr (inl (inl default)), inr (inr (inr false)), rfl, rfl, fun m => ?_⟩
        rcases m with (s | t) | ((s | s) | (t | t))
        exacts [isEmptyElim s, isEmptyElim t,
          by simp [marksSeamOf, DisorientedSmoothing.disjointUnion, Unique.eq_default s],
          by cases s <;> simp [marksSeamOf, DisorientedSmoothing.disjointUnion],
          by simp [marksSeamOf, DisorientedSmoothing.disjointUnion],
          by cases t <;> simp [marksSeamOf, DisorientedSmoothing.disjointUnion]]
      · refine .inr ⟨inr (inl (inr true)), inr (inr (inl default)), rfl, rfl, fun m => ?_⟩
        rcases m with (s | t) | ((s | s) | (t | t))
        exacts [isEmptyElim s, isEmptyElim t,
          by simp [marksSeamOf, DisorientedSmoothing.disjointUnion],
          by cases s <;> simp [marksSeamOf, DisorientedSmoothing.disjointUnion],
          by simp [marksSeamOf, DisorientedSmoothing.disjointUnion, Unique.eq_default t],
          by cases t <;> simp [marksSeamOf, DisorientedSmoothing.disjointUnion]]
      · refine .inr ⟨inr (inl (inr false)), inr (inr (inr true)), rfl, rfl, fun m => ?_⟩
        rcases m with (s | t) | ((s | s) | (t | t))
        exacts [isEmptyElim s, isEmptyElim t,
          by simp [marksSeamOf, DisorientedSmoothing.disjointUnion],
          by cases s <;> simp [marksSeamOf, DisorientedSmoothing.disjointUnion],
          by simp [marksSeamOf, DisorientedSmoothing.disjointUnion],
          by cases t <;> simp [marksSeamOf, DisorientedSmoothing.disjointUnion]])

include hT in
/-- The Euler characteristics beside the four marks. -/
theorem euler_besideMarks (r : Fin 3) :
    (besideMarks hT (S := S)).euler r = if r = 1 then 0 else 1 := by
  have hκ : ∀ p q, IntervalStep (marksSeamOf (S := S) (T := T)) p q →
      (match p with
        | inl _ => (3 : Fin 4)
        | inr (inl _) => 3
        | inr (inr (z, b)) => if b then 1 else if z = 2 then 2 else 0) =
      match q with
        | inl _ => (3 : Fin 4)
        | inr (inl _) => 3
        | inr (inr (z, b)) => if b then 1 else if z = 2 then 2 else 0 := by
    rintro p q (⟨x, -, -⟩ | ⟨⟨s | s, b⟩, rfl, rfl⟩)
    · exact isEmptyElim x.1
    · show (if b then (1 : Fin 4) else if (0 : Fin 3) = 2 then 2 else 0) =
          if (T.interval (s, b)).2 then 1 else if (1 : Fin 3) = 2 then 2 else 0
      rw [hT (s, b)]
      cases b <;> rfl
    · cases b <;> cases s <;> rfl
  show (2 : ℤ) - Nat.card (BoundaryCurveOf _ _ r) = _
  rw [natCard_curves (seamOf := marksSeamOf) (regionOf := marksColour)
    (fun p q h => (besideMarks hT (S := S)).regionOf_step p q h) _
    ![inr (inr (0, false)), inr (inr (0, true)), inr (inr (2, false)), inl default] hκ
    (fun c => by fin_cases c <;> rfl) (fun p => ?_)]
  · rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    revert r
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    refine ⟨?_, ?_, ?_⟩ <;> rfl
  · have first : ∀ b, EqvGen (IntervalStep (marksSeamOf (S := S) (T := T)))
        (inr (inr (1, b))) (inr (inr (0, b))) := fun b =>
      .symm _ _ (.rel _ _ (.inr ⟨(inl default, b), rfl, by
        show (inr (inr ((1 : Fin 3), b)) :
            BoundaryPiece S (T.disjointUnion fourMarks) (Fin 3)) =
          inr (inr ((1 : Fin 3), (T.interval (default, b)).2))
        rw [hT (default, b)]⟩))
    have second : EqvGen (IntervalStep (marksSeamOf (S := S) (T := T)))
        (inr (inr (2, true))) (inr (inr (0, true))) :=
      .rel _ _ (.inr ⟨(inr false, true), rfl, rfl⟩)
    rcases p with c | (c | c) | ⟨z, b⟩
    · rw [Unique.eq_default c]
      exact .refl _
    · exact isEmptyElim c
    · exact c.elim
    · fin_cases z <;> cases b
      exacts [.refl _, .refl _, first false, first true, .refl _, second]

section glue

local instance : Fintype T.Circle := Fintype.ofIsEmpty

/-- The circles of `ofCircles` are finitely many. -/
local instance (C : Type) [Fintype C] : Fintype (DisorientedSmoothing.ofCircles C).Circle :=
  inferInstanceAs (Fintype C)

local instance (C : Type) [Finite C] : IsEmpty (DisorientedSmoothing.ofCircles C).Source :=
  inferInstanceAs (IsEmpty PEmpty)

local instance (C : Type) [Finite C] : IsEmpty (DisorientedSmoothing.ofCircles C).Sink :=
  inferInstanceAs (IsEmpty PEmpty)

local instance (C : Type) [Finite C] : Fintype (DisorientedSmoothing.ofCircles C).Source :=
  inferInstanceAs (Fintype PEmpty)

include hT in
/-- With a hole on each side. -/
theorem euler_besideNot (b : Bool) :
    (besideCircles hT (S := S) (M := DisorientedSmoothing.ofCircles Bool) (!·)).euler b =
      if b then -1 else 0 := by
  rw [euler_besideCircles hT, Nat.card_eq_one_iff_exists.2
    ⟨⟨!b, Bool.not_not b⟩, fun ⟨c, hc⟩ => Subtype.ext (hc ▸ (Bool.not_not c).symm)⟩]
  cases b <;> simp

include hT in
/-- A tube between the two sides puts them on one region. -/
theorem tube_isHomeomorphic :
    ((besideCircles hT (S := S) (M := DisorientedSmoothing.ofCircles Bool) (!·)).comp
      (tube.insertPicture T)).IsHomeomorphic (oneRegion S T) := by
  let : Fintype (tube.insertPicture T).Region :=
    (inferInstance : Fintype ((T.Circle ⊕ T.Source × Bool) ⊕ Unit))
  let : Fintype
      (besideCircles hT (S := S) (M := DisorientedSmoothing.ofCircles Bool) (!·)).Region :=
    (inferInstance : Fintype Bool)
  let : Fintype ((T.disjointUnion (DisorientedSmoothing.ofCircles Bool)).Source × Bool) :=
    (inferInstance : Fintype ((T.Source ⊕ (DisorientedSmoothing.ofCircles Bool).Source) × Bool))
  let g := tube.insertPicture T
  let f := besideCircles hT (S := S) (M := DisorientedSmoothing.ofCircles Bool) (!·)
  refine comp_isHomeomorphic_of (fun _ => ()) (fun _ => inl ()) (fun _ => ())
    (fun _ => inr (inr ())) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) ?_ ?_ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun c => isEmptyElim c)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_ ?_
  · rintro (⟨⟩ | m | z)
    · rfl
    · rcases m with s | t
      exacts [(Quot.sound ⟨inl (inl s), rfl, rfl⟩).symm, (Quot.sound ⟨inr (inl t), rfl, rfl⟩).symm]
    · exact z.elim
  · have hr : ∀ b : Bool, Quot.mk (f.RegionJoined g) (inl b) =
        Quot.mk _ (inr (inr ())) := fun b =>
      Quot.sound (.inl ⟨inr (!b), by cases b <;> rfl, rfl⟩)
    rintro (b | (c | ⟨s, b⟩) | u)
    · exact hr b
    · exact isEmptyElim c
    · exact (Quot.sound (.inr ⟨inl (inl s), b, rfl, rfl⟩)).symm.trans (hr b)
    · rfl
  · intro r
    rw [(euler_models hT).1 r]
    show (-1 : ℤ) = (∑ a : Bool, if () = r then f.euler a else 0) +
      (∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ Unit, if () = r then g.euler a else 0) -
      ∑ x : (T.Source ⊕ (DisorientedSmoothing.ofCircles Bool).Source) × Bool,
        if () = r then 1 else 0
    rw [Fintype.sum_bool, euler_besideNot hT, euler_besideNot hT]
    simp [Fintype.sum_sum_type, g, DisorientedSurface.insertPicture, DisorientedSurface.product,
      tube]
    cases r
    simp
  · intro r
    show 0 = (∑ a : Bool, if () = r then 0 else 0) +
      ∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ Unit, if () = r then _ else 0
    simp [DisorientedSurface.insertPicture, DisorientedSurface.product, tube]

include hT in
/-- Two discs on the circles leave a seam between two regions, with the dots of the discs. -/
theorem discPair_isHomeomorphic (d : Bool → ℕ) :
    ((besideCircles hT (S := S) (M := DisorientedSmoothing.ofCircles Bool) (!·)).comp
      ((discPair.withDots d).insertPicture T)).IsHomeomorphic
        ((twoRegions hT (S := S)).withDots fun r : Bool => d (!r)) := by
  let : Fintype ((discPair.withDots d).insertPicture T).Region :=
    (inferInstance : Fintype ((T.Circle ⊕ T.Source × Bool) ⊕ Bool))
  let : Fintype
      (besideCircles hT (S := S) (M := DisorientedSmoothing.ofCircles Bool) (!·)).Region :=
    (inferInstance : Fintype Bool)
  let : Fintype ((T.disjointUnion (DisorientedSmoothing.ofCircles Bool)).Source × Bool) :=
    (inferInstance : Fintype ((T.Source ⊕ (DisorientedSmoothing.ofCircles Bool).Source) × Bool))
  let g := (discPair.withDots d).insertPicture T
  let f := besideCircles hT (S := S) (M := DisorientedSmoothing.ofCircles Bool) (!·)
  let ψ : Bool ⊕ (T.Circle ⊕ T.Source × Bool) ⊕ Bool → Bool
    | inl b => b
    | inr (inl (inl c)) => isEmptyElim c
    | inr (inl (inr x)) => x.2
    | inr (inr x) => !x
  refine comp_isHomeomorphic_of (fun _ => ()) (fun _ => inl ()) ψ
    (fun r => inl r) (fun _ => rfl) ?_ ?_ (fun _ => rfl) (fun _ => rfl) ?_ ?_ (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) (fun c => isEmptyElim c) (fun _ _ => rfl) ?_ ?_ ?_
  · rintro (c | x)
    exacts [isEmptyElim c, rfl]
  · rintro ((s | s) | (t | t)) i
    exacts [rfl, isEmptyElim s, (interval_symm_snd hT t i).symm, isEmptyElim t]
  · rintro (⟨⟩ | m | z)
    · rfl
    · rcases m with s | t
      exacts [(Quot.sound ⟨inl (inl s), rfl, rfl⟩).symm, (Quot.sound ⟨inr (inl t), rfl, rfl⟩).symm]
    · exact z.elim
  · rintro (b | (c | ⟨s, b⟩) | x)
    · rfl
    · exact isEmptyElim c
    · exact (Quot.sound (.inr ⟨inl (inl s), b, rfl, rfl⟩)).symm
    · exact (Quot.sound (.inl ⟨inr x, rfl, rfl⟩)).symm
  · rintro ((s | t) | z) i
    exacts [rfl, interval_symm_snd hT t i, z.elim]
  · intro r
    show (twoRegions hT (S := S)).euler r = (∑ a : Bool, if a = r then f.euler a else 0) +
      (∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ Bool, if ψ (inr a) = r then g.euler a else 0) -
      ∑ x : (T.Source ⊕ (DisorientedSmoothing.ofCircles Bool).Source) × Bool,
        if ψ (inl (f.regionOf (sidePiece f.seamOf (inr (inl x.1)) x.2))) = r then 1 else 0
    rw [(euler_models hT).2.1 r, Fintype.sum_bool, euler_besideNot hT, euler_besideNot hT]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool,
      Fintype.sum_empty]
    have hmid : ∀ b, ψ (inl (f.regionOf (sidePiece f.seamOf (inr (inl (inl default))) b))) = b :=
      fun _ => rfl
    erw [hmid, hmid]
    cases r <;> simp <;> rfl
  · intro r
    show d (!r) = (∑ a : Bool, if a = r then 0 else 0) +
      ∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ Bool, if ψ (inr a) = r then g.dots a else 0
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    simp [ψ, g, DisorientedSurface.insertPicture, DisorientedSurface.product, discPair, discs,
      DisorientedSurface.withDots]
    cases r <;> simp

/-- The colour beside one circle on the fringe side. -/
abbrev besideOne : DisorientedSurface S (T.disjointUnion (DisorientedSmoothing.ofCircles Unit)) :=
  besideCircles hT (M := DisorientedSmoothing.ofCircles Unit) fun _ => true

include hT in
/-- With one hole on the fringe side. -/
theorem euler_besideOne (b : Bool) : (besideOne hT (S := S)).euler b = if b then -1 else 1 := by
  rw [euler_besideCircles hT]
  cases b
  · rw [Nat.card_eq_zero.2 (.inl ⟨fun c => Bool.noConfusion c.2⟩)]
    simp
  · rw [Nat.card_eq_one_iff_exists.2 ⟨⟨(), rfl⟩, fun _ => rfl⟩]
    simp

include hT in
/-- A disc with a small closed seam on the hole puts that seam beside the open one. -/
theorem seamDisc_isHomeomorphic (d : Bool → ℕ) :
    ((besideOne hT (S := S)).comp (((seamDisc false).withDots d).insertPicture T)).IsHomeomorphic
      ((threeRegions hT (S := S)).withDots ![0, d false, d true]) := by
  let : Fintype (((seamDisc false).withDots d).insertPicture T).Region :=
    (inferInstance : Fintype ((T.Circle ⊕ T.Source × Bool) ⊕ Bool))
  let : Fintype (besideOne hT (S := S)).Region := (inferInstance : Fintype Bool)
  let : Fintype ((T.disjointUnion (DisorientedSmoothing.ofCircles Unit)).Source × Bool) :=
    (inferInstance : Fintype ((T.Source ⊕ (DisorientedSmoothing.ofCircles Unit).Source) × Bool))
  let g := ((seamDisc false).withDots d).insertPicture T
  let f := besideOne hT (S := S)
  let φ : Unit ⊕ T.Mark ⊕ Unit → Bool :=
    Sum.elim (fun _ => true) (Sum.elim (fun _ => true) fun _ => false)
  let ψ : Bool ⊕ (T.Circle ⊕ T.Source × Bool) ⊕ Bool → Fin 3
    | inl b => if b then 1 else 0
    | inr (inl (inl c)) => isEmptyElim c
    | inr (inl (inr x)) => if x.2 then 1 else 0
    | inr (inr r) => if r then 2 else 1
  refine comp_isHomeomorphic_of φ (fun z : Bool => if z then inl () else inr (inr ())) ψ
    ![inl false, inl true, inr (inr true)] ?_ ?_ ?_ (Bool.forall_bool.2 ⟨rfl, rfl⟩)
    (fun r => by change Fin 3 at r; fin_cases r <;> rfl) ?_ ?_ (fun m => by
      rcases m with s | t
      exacts [isEmptyElim s, isEmptyElim t]) (fun m => by rcases m with s | t <;> rfl)
    (fun _ => rfl) (fun c => isEmptyElim c) ?_ ?_ ?_ ?_
  · rintro ((s | s) | (t | t))
    exacts [rfl, isEmptyElim s, rfl, isEmptyElim t]
  · rintro (c | x)
    exacts [isEmptyElim c, rfl]
  · rintro ((s | s) | (t | t)) i
    · rfl
    · exact isEmptyElim s
    · show (if i then (1 : Fin 3) else 0) = if (T.interval.symm (t, i)).2 then 1 else 0
      rw [interval_symm_snd hT t i]
    · exact isEmptyElim t
  · rintro (⟨⟩ | m | ⟨⟩)
    · rfl
    · rcases m with s | t
      exacts [(Quot.sound ⟨inl (inl s), rfl, rfl⟩).symm, (Quot.sound ⟨inr (inl t), rfl, rfl⟩).symm]
    · rfl
  · rintro (b | (c | ⟨s, b⟩) | x)
    · cases b <;> rfl
    · exact isEmptyElim c
    · cases b <;> exact (Quot.sound (.inr ⟨inl (inl s), _, rfl, rfl⟩)).symm
    · cases x
      exacts [(Quot.sound (.inl ⟨inr (), rfl, rfl⟩)).symm, rfl]
  · intro z i
    cases i <;> rfl
  · rintro ((s | t) | ⟨⟩) i
    · cases i <;> rfl
    · show (if (T.interval.symm (t, i)).2 then (1 : Fin 3) else 0) = _
      rw [interval_symm_snd hT t i]
      cases i <;> rfl
    · cases i <;> rfl
  · intro r
    show (threeRegions hT (S := S)).euler r = (∑ a : Bool, if ψ (inl a) = r then f.euler a else 0) +
      (∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ Bool, if ψ (inr a) = r then g.euler a else 0) -
      ∑ x : (T.Source ⊕ (DisorientedSmoothing.ofCircles Unit).Source) × Bool,
        if ψ (inl (f.regionOf (sidePiece f.seamOf (inr (inl x.1)) x.2))) = r then 1 else 0
    rw [(euler_models hT).2.2 r, Fintype.sum_bool, euler_besideOne hT, euler_besideOne hT]
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, Fintype.sum_bool,
      Fintype.sum_empty]
    have hmid : ∀ b, ψ (inl (f.regionOf (sidePiece f.seamOf (inr (inl (inl default))) b))) =
        if b then 1 else 0 := fun _ => rfl
    erw [hmid, hmid]
    change Fin 3 at r
    fin_cases r <;> simp [ψ] <;> rfl
  · intro r
    show ![0, d false, d true] r = (∑ a : Bool, if ψ (inl a) = r then 0 else 0) +
      ∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ Bool, if ψ (inr a) = r then g.dots a else 0
    rw [Fintype.sum_sum_type, Fintype.sum_bool]
    change Fin 3 at r
    fin_cases r <;> simp [ψ, g, DisorientedSurface.insertPicture, DisorientedSurface.product,
      seamDisc, DisorientedSurface.withDots]

/-- The seams beside the four marks, upright seams put in. -/
def uprightMap : Fin 3 ⊕ T.Mark ⊕ Bool → Bool :=
  Sum.elim (fun z => decide (z ≠ 2)) (Sum.elim (fun _ => true) id)

/-- The regions beside the four marks, upright seams put in. -/
def uprightRegion : Fin 3 ⊕ (T.Circle ⊕ T.Source × Bool) ⊕ Option Bool → Fin 3
  | inl r => r
  | inr (inl (inl c)) => isEmptyElim c
  | inr (inl (inr x)) => if x.2 then 1 else 0
  | inr (inr none) => 1
  | inr (inr (some z)) => if z then 0 else 2

include hT in
/-- Upright seams in the four marks give the open seam and the small closed one beside it. -/
theorem facingSeams_isHomeomorphic (d : Fin 3 → ℕ) :
    (((besideMarks hT (S := S)).withDots d).comp (facingSeams.insertPicture T)).IsHomeomorphic
      ((threeRegions hT (S := S)).withDots d) := by
  let : Fintype (facingSeams.insertPicture T).Region :=
    (inferInstance : Fintype ((T.Circle ⊕ T.Source × Bool) ⊕ Option Bool))
  let : Fintype ((besideMarks hT (S := S)).withDots d).Region := (inferInstance : Fintype (Fin 3))
  let : Fintype ((T.disjointUnion fourMarks).Source × Bool) :=
    (inferInstance : Fintype ((T.Source ⊕ Bool) × Bool))
  let g := facingSeams.insertPicture T
  let f := (besideMarks hT (S := S)).withDots d
  refine comp_isHomeomorphic_of uprightMap
    (fun z : Bool => if z then inl (0 : Fin 3) else inl (2 : Fin 3))
    uprightRegion inl ?_ ?_ ?_ (Bool.forall_bool.2 ⟨rfl, rfl⟩) (fun _ => rfl) ?_ ?_
    (fun m => by rcases m with s | t; exacts [isEmptyElim s, isEmptyElim t])
    (fun m => by rcases m with s | t <;> rfl) (fun _ => rfl) (fun c => isEmptyElim c) ?_ ?_ ?_ ?_
  · rintro ((s | s) | (t | t))
    exacts [rfl, by cases s <;> rfl, rfl, by cases t <;> rfl]
  · rintro (c | x)
    exacts [isEmptyElim c, x.elim]
  · rintro ((s | s) | (t | t)) i
    · cases i <;> rfl
    · cases s <;> cases i <;> rfl
    · show (if i then (1 : Fin 3) else if (1 : Fin 3) = 2 then 2 else 0) =
        if (T.interval.symm (t, i)).2 then 1 else 0
      rw [interval_symm_snd hT t i]
      cases i <;> rfl
    · cases t <;> cases i <;> rfl
  · have h₀ : Quot.mk (f.SeamJoined g) (inr (inr true)) = Quot.mk _ (inl (0 : Fin 3)) :=
      (Quot.sound ⟨inr (inr false), rfl, rfl⟩).symm
    have h₁ : Quot.mk (f.SeamJoined g) (inl (1 : Fin 3)) = Quot.mk _ (inl (0 : Fin 3)) :=
      (Quot.sound ⟨inl (inr true), rfl, rfl⟩).trans h₀
    rintro (z | m | z)
    · change Fin 3 at z
      fin_cases z
      exacts [rfl, h₁, rfl]
    · rcases m with s | t
      exacts [(Quot.sound ⟨inl (inl s), rfl, rfl⟩).symm,
        (Quot.sound ⟨inr (inl t), rfl, rfl⟩).symm.trans h₁]
    · change Bool at z
      cases z
      exacts [(Quot.sound ⟨inl (inr false), rfl, rfl⟩).symm, h₀]
  · rintro (r | (c | ⟨s, b⟩) | r)
    · rfl
    · exact isEmptyElim c
    · cases b <;> exact (Quot.sound (.inr ⟨inl (inl s), _, rfl, rfl⟩)).symm
    · change Option Bool at r
      rcases r with _ | (_ | _)
      exacts [(Quot.sound (.inr ⟨inl (inr true), true, rfl, rfl⟩)).symm,
        (Quot.sound (.inr ⟨inl (inr false), false, rfl, rfl⟩)).symm,
        (Quot.sound (.inr ⟨inl (inr true), false, rfl, rfl⟩)).symm]
  · intro z i
    change Fin 3 at z
    fin_cases z <;> cases i <;> rfl
  · rintro ((s | t) | z) i
    · cases i <;> rfl
    · show (if (T.interval.symm (t, i)).2 then (1 : Fin 3) else 0) = _
      rw [interval_symm_snd hT t i]
      cases i <;> rfl
    · change Bool at z
      cases z <;> cases i <;> rfl
  · intro r
    show (threeRegions hT (S := S)).euler r =
      (∑ a : Fin 3, if a = r then (besideMarks hT (S := S)).euler a else 0) +
      (∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ Option Bool,
        if uprightRegion (inr a) = r then g.euler a else 0) -
      ∑ x : (T.Source ⊕ Bool) × Bool,
        if uprightRegion (inl (f.regionOf (sidePiece f.seamOf (inr (inl x.1)) x.2))) = r then 1
          else 0
    rw [(euler_models hT).2.2 r]
    simp only [euler_besideMarks hT, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_unique, Fintype.sum_bool, Fintype.sum_empty, Fintype.sum_option,
      Fin.sum_univ_three]
    change Fin 3 at r
    fin_cases r <;> simp [uprightRegion, marksColour, marksSeamOf, sidePiece, f, besideMarks,
      ofColouring, DisorientedSurface.withDots] <;> rfl
  · intro r
    show d r = (∑ a : Fin 3, if a = r then d a else 0) +
      ∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ Option Bool, if uprightRegion (inr a) = r then g.dots a
        else 0
    rw [Finset.sum_eq_zero
      (s := (Finset.univ : Finset ((T.Circle ⊕ T.Source × Bool) ⊕ Option Bool)))
      fun a _ => by rcases a with (c | x) | z <;> exact ite_self 0]
    change Fin 3 at r
    fin_cases r <;> simp [Fin.sum_univ_three]

/-- The regions beside the four marks, turned seams put in: `true` is the fringe side. -/
def turnedRegion : Fin 3 ⊕ (T.Circle ⊕ T.Source × Bool) ⊕ Option Bool → Bool
  | inl r => decide (r = 1)
  | inr (inl (inl c)) => isEmptyElim c
  | inr (inl (inr x)) => x.2
  | inr (inr r) => r.isSome

include hT in
/-- Turned seams in the four marks give one seam, the small disc joined to the far side. -/
theorem turnedSeams_isHomeomorphic (d : Fin 3 → ℕ) :
    (((besideMarks hT (S := S)).withDots d).comp (turnedSeams.insertPicture T)).IsHomeomorphic
      ((twoRegions hT (S := S)).withDots fun b : Bool => if b then d 1 else d 0 + d 2) := by
  let : Fintype (turnedSeams.insertPicture T).Region :=
    (inferInstance : Fintype ((T.Circle ⊕ T.Source × Bool) ⊕ Option Bool))
  let : Fintype ((besideMarks hT (S := S)).withDots d).Region := (inferInstance : Fintype (Fin 3))
  let : Fintype ((T.disjointUnion fourMarks).Source × Bool) :=
    (inferInstance : Fintype ((T.Source ⊕ Bool) × Bool))
  let g := turnedSeams.insertPicture T
  let f := (besideMarks hT (S := S)).withDots d
  refine comp_isHomeomorphic_of (fun _ => ()) (fun _ => inl (0 : Fin 3)) turnedRegion
    (fun b : Bool => if b then inl (1 : Fin 3) else inl (0 : Fin 3)) (fun _ => rfl) ?_ ?_
    (fun _ => rfl) (Bool.forall_bool.2 ⟨rfl, rfl⟩) ?_ ?_
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun c => isEmptyElim c) ?_ ?_ ?_ ?_
  · rintro (c | x)
    exacts [isEmptyElim c, x.elim]
  · rintro ((s | s) | (t | t)) i
    · cases i <;> rfl
    · cases s <;> cases i <;> rfl
    · show turnedRegion (inl (if i then (1 : Fin 3) else if (1 : Fin 3) = 2 then 2 else 0)) =
        (T.interval.symm (t, i)).2
      rw [interval_symm_snd hT t i]
      cases i <;> rfl
    · cases t <;> cases i <;> rfl
  · have hbot : Quot.mk (f.SeamJoined g) (inr (inr false)) = Quot.mk _ (inl (0 : Fin 3)) :=
      (Quot.sound ⟨inr (inr false), rfl, rfl⟩).symm
    have h₂ : Quot.mk (f.SeamJoined g) (inl (2 : Fin 3)) = Quot.mk _ (inl (0 : Fin 3)) :=
      (Quot.sound ⟨inl (inr false), rfl, rfl⟩).trans hbot
    have htop : Quot.mk (f.SeamJoined g) (inr (inr true)) = Quot.mk _ (inl (0 : Fin 3)) :=
      (Quot.sound ⟨inr (inr true), rfl, rfl⟩).symm.trans h₂
    have h₁ : Quot.mk (f.SeamJoined g) (inl (1 : Fin 3)) = Quot.mk _ (inl (0 : Fin 3)) :=
      (Quot.sound ⟨inl (inr true), rfl, rfl⟩).trans htop
    rintro (z | m | z)
    · change Fin 3 at z
      fin_cases z
      exacts [rfl, h₁, h₂]
    · rcases m with s | t
      exacts [(Quot.sound ⟨inl (inl s), rfl, rfl⟩).symm,
        (Quot.sound ⟨inr (inl t), rfl, rfl⟩).symm.trans h₁]
    · change Bool at z
      cases z
      exacts [hbot, htop]
  · have hmid : Quot.mk (f.RegionJoined g) (inr (inr none)) = Quot.mk _ (inl (0 : Fin 3)) :=
      (Quot.sound (.inr ⟨inl (inr true), false, rfl, rfl⟩)).symm
    rintro (r | (c | ⟨s, b⟩) | r)
    · change Fin 3 at r
      fin_cases r
      exacts [rfl, rfl, (Quot.sound (.inr ⟨inl (inr false), false, rfl, rfl⟩)).trans hmid]
    · exact isEmptyElim c
    · cases b <;> exact (Quot.sound (.inr ⟨inl (inl s), _, rfl, rfl⟩)).symm
    · change Option Bool at r
      rcases r with _ | (_ | _)
      exacts [hmid, (Quot.sound (.inr ⟨inl (inr false), true, rfl, rfl⟩)).symm,
        (Quot.sound (.inr ⟨inl (inr true), true, rfl, rfl⟩)).symm]
  · intro z i
    change Fin 3 at z
    fin_cases z <;> cases i <;> rfl
  · rintro ((s | t) | z) i
    · cases i <;> rfl
    · show (T.interval.symm (t, i)).2 = _
      rw [interval_symm_snd hT t i]
      rfl
    · change Bool at z
      cases z <;> cases i <;> rfl
  · intro r
    show (twoRegions hT (S := S)).euler r =
      (∑ a : Fin 3, if turnedRegion (inl a) = r then (besideMarks hT (S := S)).euler a else 0) +
      (∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ Option Bool,
        if turnedRegion (inr a) = r then g.euler a else 0) -
      ∑ x : (T.Source ⊕ Bool) × Bool,
        if turnedRegion (inl (f.regionOf (sidePiece f.seamOf (inr (inl x.1)) x.2))) = r then 1
          else 0
    rw [(euler_models hT).2.1 r]
    simp only [euler_besideMarks hT, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_unique, Fintype.sum_bool, Fintype.sum_empty, Fintype.sum_option,
      Fin.sum_univ_three]
    cases r <;> simp [turnedRegion, marksColour, marksSeamOf, sidePiece, f, besideMarks,
      ofColouring, DisorientedSurface.withDots] <;> rfl
  · intro r
    change Bool at r
    show (if r = true then d 1 else d 0 + d 2) =
      (∑ a : Fin 3,
        @ite ℕ (turnedRegion (T := T) (inl a) = r) (Classical.propDecidable _) (d a) 0) +
      ∑ a : (T.Circle ⊕ T.Source × Bool) ⊕ Option Bool,
        @ite ℕ (turnedRegion (inr a) = r) (Classical.propDecidable _) (g.dots a) 0
    rw [Finset.sum_eq_zero
      (s := (Finset.univ : Finset ((T.Circle ⊕ T.Source × Bool) ⊕ Option Bool)))
      fun a _ => by rcases a with (c | x) | z <;> exact ite_self 0]
    cases r <;> simp [Fin.sum_univ_three, turnedRegion]

section relation

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- A combination of two pictures that is a relation identifies the two, put into any ball. -/
theorem ofSurface_insertPicture_eq {M : DisorientedSmoothing}
    {P Q : DisorientedSurface M DisorientedSmoothing.empty} {a : R}
    (h : (⟨M, Finsupp.single P 1 - Finsupp.single Q a⟩ : LocalCombination R) ∈ localRelations R ω)
    (U : DisorientedSmoothing) :
    (DisCob.ofSurface (P.insertPicture U) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of U) =
      a • DisCob.ofSurface (Q.insertPicture U) := by
  have hz : (DisCob.classFunctor R ω).map (glueRelation U
      (⟨M, Finsupp.single P 1 - Finsupp.single Q a⟩ : LocalCombination R)) = 0 := by
    rw [← Functor.map_zero (DisCob.classFunctor R ω)]
    apply CategoryTheory.Quotient.sound
    show _ - 0 ∈ _
    rw [sub_zero]
    exact Submodule.subset_span ⟨_, h, U, 𝟙 _, 𝟙 _, by simp⟩
  have hsum : glueRelation U (⟨M, Finsupp.single P 1 - Finsupp.single Q a⟩ : LocalCombination R) =
      Finsupp.single (DisorientedCobordism.mk (P.insertPicture U)) (1 : R) -
        a • Finsupp.single (DisorientedCobordism.mk (Q.insertPicture U)) (1 : R) := by
    simp only [glueRelation, sub_eq_add_neg, Finsupp.smul_single', mul_one, ← Finsupp.single_neg]
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, Finsupp.mapDomain_single]
    rfl
  rw [hsum] at hz
  erw [(DisCob.classFunctor R ω).map_sub] at hz
  exact sub_eq_zero.1 hz

/-- Neck cutting, put into any ball. -/
theorem tube_insertPicture_eq (U : DisorientedSmoothing) :
    (DisCob.ofSurface (tube.insertPicture U) : (DisCob.of _ : DisCob R ω) ⟶ DisCob.of U) =
      DisCob.ofSurface ((discPair.withDots fun r : Bool => if r then 1 else 0).insertPicture U) +
        DisCob.ofSurface
          ((discPair.withDots fun r : Bool => if r then 0 else 1).insertPicture U) := by
  let A : DisorientedSurface _ DisorientedSmoothing.empty :=
    discPair.withDots fun r : Bool => if r then 1 else 0
  let B : DisorientedSurface _ DisorientedSmoothing.empty :=
    discPair.withDots fun r : Bool => if r then 0 else 1
  let r : LocalCombination R := ⟨DisorientedSmoothing.ofCircles Bool,
    Finsupp.single tube 1 - Finsupp.single A 1 - Finsupp.single B 1⟩
  have hz : (DisCob.classFunctor R ω).map (glueRelation U r) = 0 := by
    rw [← Functor.map_zero (DisCob.classFunctor R ω)]
    apply CategoryTheory.Quotient.sound
    show _ - 0 ∈ _
    rw [sub_zero]
    exact Submodule.subset_span ⟨r, by simp [localRelations, r, A, B], U, 𝟙 _, 𝟙 _, by simp⟩
  have hsum : glueRelation U r =
      Finsupp.single (DisorientedCobordism.mk (tube.insertPicture U)) (1 : R) -
        Finsupp.single (DisorientedCobordism.mk (A.insertPicture U)) 1 -
        Finsupp.single (DisorientedCobordism.mk (B.insertPicture U)) 1 := by
    simp only [glueRelation, r, Finsupp.mapDomain_sub, Finsupp.mapDomain_single]
    rfl
  rw [hsum] at hz
  erw [(DisCob.classFunctor R ω).map_sub, (DisCob.classFunctor R ω).map_sub] at hz
  exact sub_eq_zero.1 ((sub_sub _ _ _).symm.trans hz)

omit [Unique S.Circle] [IsEmpty S.Source] [IsEmpty S.Sink] [IsEmpty T.Circle] [Unique T.Source]
  [Unique T.Sink] in
/-- Surfaces glue in the quotient as their homeomorphism classes do. -/
theorem ofSurface_comp {U V : DisorientedSmoothing} {f : DisorientedSurface S U}
    {g : DisorientedSurface U V} {M : DisorientedSurface S V}
    (h : (f.comp g).IsHomeomorphic M) :
    (DisCob.ofSurface f : (DisCob.of S : DisCob R ω) ⟶ DisCob.of U) ≫ DisCob.ofSurface g =
      DisCob.ofSurface M :=
  (DisCob.ofCobordism_comp _ _).trans (congrArg DisCob.ofCobordism (Quotient.sound h))

include hT in
/-- A seam with a small closed seam beside it is `ω⁻¹` times the seam alone, with the dots of the
small disc on the far side. -/
theorem ofSurface_threeRegions (d : Fin 3 → ℕ) :
    (DisCob.ofSurface ((threeRegions hT (S := S)).withDots d) :
        (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      ((ω⁻¹ : Rˣ) : R) • DisCob.ofSurface
        ((twoRegions hT (S := S)).withDots fun b : Bool => if b then d 1 else d 0 + d 2) := by
  rw [← ofSurface_comp (facingSeams_isHomeomorphic hT d),
    ← ofSurface_comp (turnedSeams_isHomeomorphic hT d),
    ofSurface_insertPicture_eq (Q := turnedSeams) (a := ((ω⁻¹ : Rˣ) : R))
      (by simp [localRelations])]
  exact Linear.comp_smul _ _ _ _ _ _

include hT in
/-- At `ω ^ 2 = -1` the surface with one seam and both of its sides on one region vanishes. -/
theorem ofSurface_oneRegion (hω : (ω : R) ^ 2 = -1) :
    (DisCob.ofSurface (oneRegion S T) : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) = 0 := by
  have hω' : (((ω⁻¹ : Rˣ) : R)) ^ 2 = -1 := by
    have h1 : ((ω⁻¹ : Rˣ) : R) ^ 2 * (ω : R) ^ 2 = 1 := by
      rw [← mul_pow, ω.inv_mul, one_pow]
    rw [hω] at h1
    rw [mul_neg_one] at h1
    exact neg_eq_iff_eq_neg.1 h1
  let Y : (Bool → ℕ) → ((DisCob.of S : DisCob R ω) ⟶ DisCob.of T) := fun d =>
    DisCob.ofSurface ((twoRegions hT (S := S)).withDots d)
  have hY : ∀ d : Bool → ℕ, Y d = DisCob.ofSurface
      (besideCircles hT (S := S) (M := DisorientedSmoothing.ofCircles Bool) (!·)) ≫
        DisCob.ofSurface ((discPair.withDots fun r : Bool => d (!r)).insertPicture T) := fun d => by
    rw [ofSurface_comp (discPair_isHomeomorphic hT fun r : Bool => d (!r))]
    refine congrArg (fun d => DisCob.ofSurface ((twoRegions hT (S := S)).withDots d)) (funext ?_)
    exact fun r => congrArg d (Bool.not_not r).symm
  let f : Bool → ℕ := fun r => if r then 0 else 1
  let t : Bool → ℕ := fun r => if r then 1 else 0
  have hsum : (DisCob.ofSurface (oneRegion S T) : (DisCob.of S : DisCob R ω) ⟶ DisCob.of T) =
      Y f + Y t := by
    rw [← ofSurface_comp (tube_isHomeomorphic hT), tube_insertPicture_eq, Preadditive.comp_add,
      hY, hY]
    have h₁ : (fun r : Bool => f (!r)) = t := funext fun r => by cases r <;> rfl
    have h₂ : (fun r : Bool => t (!r)) = f := funext fun r => by cases r <;> rfl
    rw [h₁, h₂]
  have hslide : Y t = -Y f := by
    have h := congrArg
      (fun z => DisCob.ofSurface (besideOne hT (S := S)) ≫ z)
      (ofSurface_insertPicture_eq (ω := ω)
        (P := (seamDisc false).withDots f) (Q := (seamDisc false).withDots t)
        (a := ((ω⁻¹ : Rˣ) : R) ^ 2) (by simp [localRelations, f, t]) T)
    simp only [hω', neg_smul, one_smul] at h
    rw [Preadditive.comp_neg, ofSurface_comp (seamDisc_isHomeomorphic hT f),
      ofSurface_comp (seamDisc_isHomeomorphic hT t), ofSurface_threeRegions hT,
      ofSurface_threeRegions hT] at h
    have hf : (fun b : Bool => if b then ![0, f false, f true] 1
        else ![0, f false, f true] 0 + ![0, f false, f true] 2) = t :=
      funext fun b => by cases b <;> rfl
    have ht : (fun b : Bool => if b then ![0, t false, t true] 1
        else ![0, t false, t true] 0 + ![0, t false, t true] 2) = f :=
      funext fun b => by cases b <;> rfl
    erw [hf, ht] at h
    have h' := congrArg (fun z => (ω : R) • z) h
    simp only [smul_neg, smul_smul, Units.mul_inv, one_smul] at h'
    exact h'
  rw [hsum, hslide, add_neg_cancel]

end relation

end glue

end SplitSlide

end ClarkMorrisonWalker

end
