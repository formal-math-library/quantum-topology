/-
Disoriented surfaces with strips over fixed end points.
-/
import Canon.ClarkMorrisonWalker.Composition

/-!
# Disoriented surfaces with end points

A disoriented one-manifold in a disc may have end points on its boundary, at each of which an
interval starts or ends, and the surfaces between two of them have a strip over each end point.
Such surfaces are stacked in the cylinder over the disc.  Two of them, one in the cylinder and one
around it, are glued along the strips to a surface without end points, in which the strips have
become seams.  Stacking then becomes the gluing of disoriented surfaces.

## Main definitions

* `ClarkMorrisonWalker.EndPoints.Smoothing`, `EndPoints.Surface`: the objects and the surfaces.
* `ClarkMorrisonWalker.EndPoints.Surface.product`, `Surface.stack`: cylinders and stacking.
* `ClarkMorrisonWalker.EndPoints.Smoothing.close`, `Surface.beside`: gluing along the end points.

## Main results

* `ClarkMorrisonWalker.EndPoints.product_beside`: cylinders are glued to cylinders.
* `ClarkMorrisonWalker.EndPoints.stack_beside`: stacking is gluing.
-/

namespace ClarkMorrisonWalker.EndPoints

open Sum

variable {In Out : Type}

/-- A disoriented one-manifold in a disc.  Its intervals lead from the sides of sources and the end
points `In` to the sides of sinks and the end points `Out`. -/
structure Smoothing (In Out : Type) where
  /-- The circles without marks. -/
  Circle : Type
  /-- The marks at which both adjacent intervals start. -/
  Source : Type
  /-- The marks at which both adjacent intervals end. -/
  Sink : Type
  [finite_circle : Finite Circle]
  [finite_source : Finite Source]
  [finite_sink : Finite Sink]
  /-- From where an interval starts to where it ends. -/
  interval : Source × Bool ⊕ In ≃ Sink × Bool ⊕ Out

namespace Smoothing

variable (A : Smoothing In Out)

instance : Finite A.Circle := A.finite_circle

instance : Finite A.Source := A.finite_source

instance : Finite A.Sink := A.finite_sink

/-- The marks. -/
abbrev Mark : Type := A.Source ⊕ A.Sink

/-- The place at which an interval starts, among sides of marks and end points. -/
def start : A.Source × Bool ⊕ In → A.Mark × Bool ⊕ (In ⊕ Out) :=
  Sum.map (Prod.map inl id) inl

/-- The place at which an interval ends. -/
def finish : A.Sink × Bool ⊕ Out → A.Mark × Bool ⊕ (In ⊕ Out) :=
  Sum.map (Prod.map inr id) inr

/-- The interval at a side of a mark or at an end point, named by its start. -/
def arcAt : A.Mark × Bool ⊕ (In ⊕ Out) → A.Source × Bool ⊕ In
  | inl (inl s, i) => inl (s, i)
  | inl (inr t, i) => A.interval.symm (inl (t, i))
  | inr (inl p) => inr p
  | inr (inr q) => A.interval.symm (inr q)

theorem arcAt_start (x : A.Source × Bool ⊕ In) : A.arcAt (A.start x) = x := by
  rcases x with ⟨s, i⟩ | p <;> rfl

theorem arcAt_finish (y : A.Sink × Bool ⊕ Out) : A.arcAt (A.finish y) = A.interval.symm y := by
  rcases y with ⟨s, i⟩ | p <;> rfl

end Smoothing

section surfaces

variable (A B C : Smoothing In Out)

/-- What a region of a surface between `A` and `B` can have on its boundary: circles without marks
of either end, sides of seams, and strips over end points. -/
abbrev Piece (Z : Type) : Type := A.Circle ⊕ B.Circle ⊕ (Z × Bool ⊕ (In ⊕ Out))

variable {A B C}

/-- The piece over a side of a mark, whose seam is given, or over an end point. -/
def pieceAt {M Z : Type} (f : M → Z) (x : M × Bool ⊕ (In ⊕ Out)) : Piece A B Z :=
  inr (inr (Sum.map (Prod.map f id) id x))

/-- An interval of either end leads from the first piece to the second. -/
def Step {Z : Type} (seamOf : A.Mark ⊕ B.Mark → Z) (p q : Piece A B Z) : Prop :=
  (∃ x, p = pieceAt (seamOf ∘ inl) (A.start x) ∧
      q = pieceAt (seamOf ∘ inl) (A.finish (A.interval x))) ∨
    ∃ x, p = pieceAt (seamOf ∘ inr) (B.start x) ∧
      q = pieceAt (seamOf ∘ inr) (B.finish (B.interval x))

variable (A B) in
/-- A disoriented surface from `A` to `B` in the cylinder over the disc: its boundary consists of
the two ends and of a strip over each end point. -/
structure Surface where
  /-- The seams. -/
  Seam : Type
  /-- The regions. -/
  Region : Type
  [finite_seam : Finite Seam]
  [finite_region : Finite Region]
  /-- The seam that ends at a mark. -/
  seamOf : A.Mark ⊕ B.Mark → Seam
  /-- The region at a circle, at a side of a seam or at a strip. -/
  regionOf : Piece A B Seam → Region
  /-- The two ends of an interval lie in one region. -/
  regionOf_step : ∀ p q, Step seamOf p q → regionOf p = regionOf q
  /-- The Euler characteristic of a region. -/
  euler : Region → ℤ
  /-- The number of dots on a region. -/
  dots : Region → ℕ
  /-- A seam has no ends, or an entry, a lower sink or an upper source, and an exit. -/
  seam_ends : ∀ z, (∀ m, seamOf m ≠ z) ∨ ∃ a b : A.Mark ⊕ B.Mark,
    Sum.elim isRight isLeft a = true ∧ Sum.elim isRight isLeft b = false ∧
      ∀ m, seamOf m = z ↔ m = a ∨ m = b
  /-- A region is a connected oriented surface of some genus. -/
  exists_genus : ∀ r, ∃ g : ℕ, euler r =
    2 - 2 * (g : ℤ) - Nat.card (Quot fun p q : {p // regionOf p = r} => Step seamOf p.1 q.1)

instance (Y : Surface A B) : Finite Y.Seam := Y.finite_seam

instance (Y : Surface A B) : Finite Y.Region := Y.finite_region

section stack

variable (Y : Surface A B) (Z : Surface B C)

/-- A lower and an upper seam end at one middle mark. -/
def SeamMeet (a b : Y.Seam ⊕ Z.Seam) : Prop :=
  ∃ m : B.Mark, a = inl (Y.seamOf (inr m)) ∧ b = inr (Z.seamOf (inl m))

/-- A lower and an upper region contain one middle circle, or lie at one side of a middle mark, or
contain the two strips over one end point. -/
def RegionMeet (a b : Y.Region ⊕ Z.Region) : Prop :=
  (∃ c : B.Circle, a = inl (Y.regionOf (inr (inl c))) ∧ b = inr (Z.regionOf (inl c))) ∨
    ∃ x : B.Mark × Bool ⊕ (In ⊕ Out), a = inl (Y.regionOf (pieceAt (Y.seamOf ∘ inr) x)) ∧
      b = inr (Z.regionOf (pieceAt (Z.seamOf ∘ inl) x))

/-- The stacked seam at a mark. -/
def stackSeamOf : A.Mark ⊕ C.Mark → Quot (SeamMeet Y Z) :=
  Sum.elim (fun m => Quot.mk _ (inl (Y.seamOf (inl m)))) fun m => Quot.mk _ (inr (Z.seamOf (inr m)))

/-- The stacked region at a piece of its boundary. -/
def stackRegionOf : Piece A C (Quot (SeamMeet Y Z)) → Quot (RegionMeet Y Z)
  | inl c => Quot.mk _ (inl (Y.regionOf (inl c)))
  | inr (inl c) => Quot.mk _ (inr (Z.regionOf (inr (inl c))))
  | inr (inr (inl (z, i))) => Quot.lift
      (Sum.elim (fun z => Quot.mk _ (inl (Y.regionOf (inr (inr (inl (z, i)))))))
        fun z => Quot.mk _ (inr (Z.regionOf (inr (inr (inl (z, i)))))))
      (by rintro _ _ ⟨m, rfl, rfl⟩; exact Quot.sound (.inr ⟨inl (m, i), rfl, rfl⟩)) z
  | inr (inr (inr p)) => Quot.mk _ (inl (Y.regionOf (inr (inr (inr p)))))

theorem stackRegionOf_step (p q : Piece A C (Quot (SeamMeet Y Z)))
    (h : Step (stackSeamOf Y Z) p q) : stackRegionOf Y Z p = stackRegionOf Y Z q := by
  have low : ∀ x : A.Mark × Bool ⊕ (In ⊕ Out),
      stackRegionOf Y Z (pieceAt (stackSeamOf Y Z ∘ inl) x) =
        Quot.mk _ (inl (Y.regionOf (pieceAt (Y.seamOf ∘ inl) x))) := by
    rintro (⟨m, i⟩ | p) <;> rfl
  have upp : ∀ x : C.Mark × Bool ⊕ (In ⊕ Out),
      stackRegionOf Y Z (pieceAt (stackSeamOf Y Z ∘ inr) x) =
        Quot.mk _ (inr (Z.regionOf (pieceAt (Z.seamOf ∘ inr) x))) := by
    rintro (⟨m, i⟩ | p)
    exacts [rfl, Quot.sound (.inr ⟨inr p, rfl, rfl⟩)]
  rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩
  · rw [low, low, Y.regionOf_step _ _ (.inl ⟨x, rfl, rfl⟩)]
  · rw [upp, upp, Z.regionOf_step _ _ (.inr ⟨x, rfl, rfl⟩)]

/-- The Euler characteristic of a stacked region: the sum over its pieces less one for each middle
interval in it. -/
noncomputable def stackEuler (D : Quot (RegionMeet Y Z)) : ℤ :=
  fiberSum (Sum.elim Y.euler Z.euler) (Quot.mk _) D -
    fiberSum (fun _ => (1 : ℤ)) (fun x => Quot.mk (RegionMeet Y Z)
      (inl (Y.regionOf (pieceAt (Y.seamOf ∘ inr) (B.start x))))) D

end stack

variable (A) in
/-- The region of the cylinder over `A` at a piece of its boundary. -/
def productRegionAt : Piece A A A.Mark → A.Circle ⊕ (A.Source × Bool ⊕ In)
  | inl c => inl c
  | inr (inl c) => inl c
  | inr (inr x) => inr (A.arcAt x)

theorem productRegionAt_pieceAt (x : A.Mark × Bool ⊕ (In ⊕ Out)) :
    productRegionAt A (pieceAt id x) = inr (A.arcAt x) := by
  rcases x with x | x <;> rfl

end surfaces

/-! ### Gluing along the end points -/

/-- The sides of marks inside, outside and on the boundary of the disc lie inside or outside, the
fringe of a mark on the boundary pointing out. -/
def sides (X Y P : Type) : ((X ⊕ Y) ⊕ P) × Bool ≃ (X × Bool ⊕ P) ⊕ (Y × Bool ⊕ P) where
  toFun
    | (inl (inl x), i) => inl (inl (x, i))
    | (inl (inr y), i) => inr (inl (y, i))
    | (inr p, false) => inl (inr p)
    | (inr p, true) => inr (inr p)
  invFun
    | inl (inl (x, i)) => (inl (inl x), i)
    | inr (inl (y, i)) => (inl (inr y), i)
    | inl (inr p) => (inr p, false)
    | inr (inr p) => (inr p, true)
  left_inv := by rintro ⟨(x | y) | p, i⟩ <;> cases i <;> rfl
  right_inv := by rintro ((⟨x, i⟩ | p) | (⟨y, i⟩ | p)) <;> rfl

variable [Finite In] [Finite Out]

namespace Smoothing

variable (A R : Smoothing In Out)

/-- The closed smoothing made of `A` in the disc and `R` outside it, each end point becoming a mark
whose fringe points out. -/
def close : DisorientedSmoothing where
  Circle := A.Circle ⊕ R.Circle
  Source := (A.Source ⊕ R.Source) ⊕ In
  Sink := (A.Sink ⊕ R.Sink) ⊕ Out
  interval := (sides _ _ _).trans ((A.interval.sumCongr R.interval).trans (sides _ _ _).symm)

theorem close_interval (y : (A.Source × Bool ⊕ In) ⊕ (R.Source × Bool ⊕ In)) :
    (A.close R).interval ((sides _ _ _).symm y) =
      (sides _ _ _).symm (Sum.map A.interval R.interval y) :=
  congrArg (fun y => (sides _ _ _).symm (Sum.map A.interval R.interval y))
    ((sides _ _ _).apply_symm_apply y)

/-- The marks of the closed smoothing: inside, outside, and the end points. -/
def marks : (A.close R).Mark ≃ A.Mark ⊕ R.Mark ⊕ (In ⊕ Out) where
  toFun
    | inl (inl (inl s)) => inl (inl s)
    | inl (inl (inr s)) => inr (inl (inl s))
    | inl (inr p) => inr (inr (inl p))
    | inr (inl (inl t)) => inl (inr t)
    | inr (inl (inr t)) => inr (inl (inr t))
    | inr (inr q) => inr (inr (inr q))
  invFun
    | inl (inl s) => inl (inl (inl s))
    | inr (inl (inl s)) => inl (inl (inr s))
    | inr (inr (inl p)) => inl (inr p)
    | inl (inr t) => inr (inl (inl t))
    | inr (inl (inr t)) => inr (inl (inr t))
    | inr (inr (inr q)) => inr (inr q)
  left_inv := by rintro (((s | s) | p) | ((t | t) | q)) <;> rfl
  right_inv := by rintro ((s | t) | (s | t) | (p | q)) <;> rfl

end Smoothing

section beside

variable {A B A' B' : Smoothing In Out} {Z Z' Q Q' : Type}
  (f : A.Mark ⊕ B.Mark → Z) (f' : A'.Mark ⊕ B'.Mark → Z') (ρ : Piece A B Z → Q)
  (ρ' : Piece A' B' Z' → Q')

/-- The seam at a mark of two surfaces glued along the strips. -/
def besideSeamOf : EndMark (A.close A') (B.close B') → Z ⊕ Z' ⊕ (In ⊕ Out) :=
  Sum.elim (fun m => Sum.map (f ∘ inl) (Sum.map (f' ∘ inl) id) (A.marks A' m))
    fun m => Sum.map (f ∘ inr) (Sum.map (f' ∘ inr) id) (B.marks B' m)

variable (A B A' B' Z Z') in
/-- The pieces of boundary lie inside or outside. -/
def splitPiece : BoundaryPiece (A.close A') (B.close B') (Z ⊕ Z' ⊕ (In ⊕ Out)) ≃
    Piece A B Z ⊕ Piece A' B' Z' where
  toFun
    | inl (inl c) => inl (inl c)
    | inl (inr c) => inr (inl c)
    | inr (inl (inl c)) => inl (inr (inl c))
    | inr (inl (inr c)) => inr (inr (inl c))
    | inr (inr (inl z, i)) => inl (inr (inr (inl (z, i))))
    | inr (inr (inr (inl z), i)) => inr (inr (inr (inl (z, i))))
    | inr (inr (inr (inr p), false)) => inl (inr (inr (inr p)))
    | inr (inr (inr (inr p), true)) => inr (inr (inr (inr p)))
  invFun
    | inl (inl c) => inl (inl c)
    | inr (inl c) => inl (inr c)
    | inl (inr (inl c)) => inr (inl (inl c))
    | inr (inr (inl c)) => inr (inl (inr c))
    | inl (inr (inr (inl (z, i)))) => inr (inr (inl z, i))
    | inr (inr (inr (inl (z, i)))) => inr (inr (inr (inl z), i))
    | inl (inr (inr (inr p))) => inr (inr (inr (inr p), false))
    | inr (inr (inr (inr p))) => inr (inr (inr (inr p), true))
  left_inv := by
    rintro ((c | c) | (c | c) | ⟨z | z | p, i⟩) <;> first | rfl | (cases i <;> rfl)
  right_inv := by
    rintro ((c | c | ⟨z, i⟩ | p) | (c | c | ⟨z, i⟩ | p)) <;> rfl

/-- The region at a piece of the boundary of two surfaces glued along the strips. -/
def besideRegionOf (p : BoundaryPiece (A.close A') (B.close B') (Z ⊕ Z' ⊕ (In ⊕ Out))) : Q ⊕ Q' :=
  Sum.map ρ ρ' (splitPiece A B A' B' Z Z' p)

/-- Intervals lead from pieces inside to pieces inside, and from outside to outside. -/
theorem intervalStep_iff (p q : BoundaryPiece (A.close A') (B.close B') (Z ⊕ Z' ⊕ (In ⊕ Out))) :
    IntervalStep (besideSeamOf f f') p q ↔
      LiftRel (Step f) (Step f') (splitPiece A B A' B' Z Z' p) (splitPiece A B A' B' Z Z' q) := by
  have lowStart : ∀ y : (A.Source × Bool ⊕ In) ⊕ (A'.Source × Bool ⊕ In),
      splitPiece A B A' B' Z Z' (sidePiece (besideSeamOf f f')
        (inl (inl ((sides _ _ _).symm y).1)) ((sides _ _ _).symm y).2) =
      Sum.map (fun x => pieceAt (f ∘ inl) (A.start x))
        (fun x => pieceAt (f' ∘ inl) (A'.start x)) y := by
    rintro ((⟨x, i⟩ | p) | (⟨y, i⟩ | p)) <;> rfl
  have lowFinish : ∀ y : (A.Source × Bool ⊕ In) ⊕ (A'.Source × Bool ⊕ In),
      splitPiece A B A' B' Z Z' (sidePiece (besideSeamOf f f')
        (inl (inr ((A.close A').interval ((sides _ _ _).symm y)).1))
          ((A.close A').interval ((sides _ _ _).symm y)).2) =
      Sum.map (fun x => pieceAt (f ∘ inl) (A.finish (A.interval x)))
        (fun x => pieceAt (f' ∘ inl) (A'.finish (A'.interval x))) y := by
    intro y
    erw [Smoothing.close_interval]
    rcases y with y | y
    · rcases h : A.interval y with ⟨x, i⟩ | p <;> simp only [Sum.map_inl, h] <;> rfl
    · rcases h : A'.interval y with ⟨x, i⟩ | p <;> simp only [Sum.map_inr, h] <;> rfl
  have uppStart : ∀ y : (B.Source × Bool ⊕ In) ⊕ (B'.Source × Bool ⊕ In),
      splitPiece A B A' B' Z Z' (sidePiece (besideSeamOf f f')
        (inr (inl ((sides _ _ _).symm y).1)) ((sides _ _ _).symm y).2) =
      Sum.map (fun x => pieceAt (f ∘ inr) (B.start x))
        (fun x => pieceAt (f' ∘ inr) (B'.start x)) y := by
    rintro ((⟨x, i⟩ | p) | (⟨y, i⟩ | p)) <;> rfl
  have uppFinish : ∀ y : (B.Source × Bool ⊕ In) ⊕ (B'.Source × Bool ⊕ In),
      splitPiece A B A' B' Z Z' (sidePiece (besideSeamOf f f')
        (inr (inr ((B.close B').interval ((sides _ _ _).symm y)).1))
          ((B.close B').interval ((sides _ _ _).symm y)).2) =
      Sum.map (fun x => pieceAt (f ∘ inr) (B.finish (B.interval x)))
        (fun x => pieceAt (f' ∘ inr) (B'.finish (B'.interval x))) y := by
    intro y
    erw [Smoothing.close_interval]
    rcases y with y | y
    · rcases h : B.interval y with ⟨x, i⟩ | p <;> simp only [Sum.map_inl, h] <;> rfl
    · rcases h : B'.interval y with ⟨x, i⟩ | p <;> simp only [Sum.map_inr, h] <;> rfl
  constructor
  · rintro (⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩)
    · obtain ⟨y, rfl⟩ := (sides A.Source A'.Source In).symm.surjective x
      erw [lowStart, lowFinish]
      rcases y with y | y
      exacts [.inl (.inl ⟨y, rfl, rfl⟩), .inr (.inl ⟨y, rfl, rfl⟩)]
    · obtain ⟨y, rfl⟩ := (sides B.Source B'.Source In).symm.surjective x
      erw [uppStart, uppFinish]
      rcases y with y | y
      exacts [.inl (.inr ⟨y, rfl, rfl⟩), .inr (.inr ⟨y, rfl, rfl⟩)]
  · have inj := (splitPiece A B A' B' Z Z').injective
    have key : ∀ y y', splitPiece A B A' B' Z Z' p = y → splitPiece A B A' B' Z Z' q = y' →
        LiftRel (Step f) (Step f') y y' → IntervalStep (besideSeamOf f f') p q := by
      rintro _ _ hp hq (⟨⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩⟩ | ⟨⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩⟩)
      · exact .inl ⟨(sides _ _ _).symm (inl x), inj (hp.trans (lowStart (inl x)).symm),
          inj (hq.trans (lowFinish (inl x)).symm)⟩
      · exact .inr ⟨(sides _ _ _).symm (inl x), inj (hp.trans (uppStart (inl x)).symm),
          inj (hq.trans (uppFinish (inl x)).symm)⟩
      · exact .inl ⟨(sides _ _ _).symm (inr x), inj (hp.trans (lowStart (inr x)).symm),
          inj (hq.trans (lowFinish (inr x)).symm)⟩
      · exact .inr ⟨(sides _ _ _).symm (inr x), inj (hp.trans (uppStart (inr x)).symm),
          inj (hq.trans (uppFinish (inr x)).symm)⟩
    exact key _ _ rfl rfl

/-- Gluing along the strips keeps the boundary curves of the regions inside. -/
theorem natCard_inside (r : Q) :
    Nat.card (BoundaryCurveOf (besideSeamOf f f') (besideRegionOf ρ ρ') (inl r)) =
      Nat.card (Quot fun p q : {p // ρ p = r} => Step f p.1 q.1) := by
  let ι : {p // ρ p = r} → {p // besideRegionOf ρ ρ' p = inl r} := fun p =>
    ⟨(splitPiece A B A' B' Z Z').symm (inl p.1), by simp [besideRegionOf, p.2]⟩
  have hι : Function.Bijective ι := by
    refine ⟨fun p q h => Subtype.ext (inl.inj ((splitPiece A B A' B' Z Z').symm.injective
      (congrArg Subtype.val h))), ?_⟩
    rintro ⟨p, hp⟩
    obtain ⟨a | b, rfl⟩ := (splitPiece A B A' B' Z Z').symm.surjective p <;>
      simp [besideRegionOf] at hp
    exact ⟨⟨a, hp⟩, rfl⟩
  refine (Nat.card_congr (Quot.congr (Equiv.ofBijective ι hι) fun p q => ?_)).symm
  simp [ι, intervalStep_iff]

/-- Gluing along the strips keeps the boundary curves of the regions outside. -/
theorem natCard_outside (r : Q') :
    Nat.card (BoundaryCurveOf (besideSeamOf f f') (besideRegionOf ρ ρ') (inr r)) =
      Nat.card (Quot fun p q : {p // ρ' p = r} => Step f' p.1 q.1) := by
  let ι : {p // ρ' p = r} → {p // besideRegionOf ρ ρ' p = inr r} := fun p =>
    ⟨(splitPiece A B A' B' Z Z').symm (inr p.1), by simp [besideRegionOf, p.2]⟩
  have hι : Function.Bijective ι := by
    refine ⟨fun p q h => Subtype.ext (inr.inj ((splitPiece A B A' B' Z Z').symm.injective
      (congrArg Subtype.val h))), ?_⟩
    rintro ⟨p, hp⟩
    obtain ⟨a | b, rfl⟩ := (splitPiece A B A' B' Z Z').symm.surjective p <;>
      simp [besideRegionOf] at hp
    exact ⟨⟨b, hp⟩, rfl⟩
  refine (Nat.card_congr (Quot.congr (Equiv.ofBijective ι hι) fun p q => ?_)).symm
  simp [ι, intervalStep_iff]

end beside

/-! ### The ends of seams -/

section ends

variable {X X' Z Z' : Type} {e : X → Bool} {e' : X' → Bool} {s : X → Z} {s' : X' → Z'} {z : Z}

/-- A seam has no ends, or an entry and an exit. -/
def EndsPair {X Z : Type} (entry : X → Bool) (s : X → Z) (z : Z) : Prop :=
  (∀ m, s m ≠ z) ∨ ∃ a b, entry a = true ∧ entry b = false ∧ ∀ m, s m = z ↔ m = a ∨ m = b

theorem endsPair_inl_iff : EndsPair (Sum.elim e e') (Sum.map s s') (inl z) ↔ EndsPair e s z := by
  constructor
  · rintro (h | ⟨a, b, ha, hb, h⟩)
    · exact .inl fun m hm => h (inl m) (congrArg inl hm)
    · have h1 := (h a).2 (.inl rfl)
      have h2 := (h b).2 (.inr rfl)
      rcases a with a | a <;> rcases b with b | b <;> simp at h1 h2
      exact .inr ⟨a, b, ha, hb, fun m => by simpa using h (inl m)⟩
  · rintro (h | ⟨a, b, ha, hb, h⟩)
    · exact .inl (by rintro (m | m) <;> simp [h])
    · exact .inr ⟨inl a, inl b, ha, hb, by rintro (m | m) <;> simp [h]⟩

theorem endsPair_inr {z : Z'} (h : EndsPair e' s' z) :
    EndsPair (Sum.elim e e') (Sum.map s s') (inr z) := by
  rcases h with h | ⟨a, b, ha, hb, h⟩
  · exact .inl (by rintro (m | m) <;> simp [h])
  · exact .inr ⟨inr a, inr b, ha, hb, by rintro (m | m) <;> simp [h]⟩

theorem endsPair_comp_iff (i : X' ≃ X) : EndsPair (e ∘ i) (s ∘ i) z ↔ EndsPair e s z := by
  constructor
  · rintro (h | ⟨a, b, ha, hb, h⟩)
    · exact .inl fun m hm => h (i.symm m) (by simpa using hm)
    · exact .inr ⟨i a, i b, ha, hb, fun m => by simpa [Equiv.symm_apply_eq] using h (i.symm m)⟩
  · rintro (h | ⟨a, b, ha, hb, h⟩)
    · exact .inl fun m => h _
    · exact .inr ⟨i.symm a, i.symm b, by simp [ha], by simp [hb], fun m => by
        simp [h, Equiv.eq_symm_apply]⟩

theorem endsPair_of_injective {E : Z → Z'} (hE : Function.Injective E) {t : X → Z'}
    (ht : ∀ m, E (s m) = t m) (h : EndsPair e t (E z)) : EndsPair e s z := by
  obtain rfl : t = E ∘ s := (funext ht).symm
  rcases h with h | ⟨a, b, ha, hb, h⟩
  · exact .inl fun m hm => h m (congrArg E hm)
  · exact .inr ⟨a, b, ha, hb, fun m => hE.eq_iff.symm.trans (h m)⟩

end ends

section glue

variable {A B C A' B' C' : Smoothing In Out}

variable (A B A' B') in
/-- The marks at both ends: inside, outside and at the end points. -/
def endMarks : EndMark (A.close A') (B.close B') ≃
    (A.Mark ⊕ B.Mark) ⊕ (A'.Mark ⊕ B'.Mark) ⊕ ((In ⊕ Out) ⊕ (In ⊕ Out)) :=
  ((A.marks A').sumCongr (B.marks B')).trans ((Equiv.sumSumSumComm _ _ _ _).trans
    ((Equiv.refl _).sumCongr (Equiv.sumSumSumComm _ _ _ _)))

theorem besideSeamOf_eq {Z Z' : Type} (f : A.Mark ⊕ B.Mark → Z) (f' : A'.Mark ⊕ B'.Mark → Z') :
    besideSeamOf f f' = Sum.map f (Sum.map f' (Sum.elim id id)) ∘ endMarks A B A' B' := by
  funext m
  rcases m with (((s | s) | p) | ((t | t) | q)) | (((s | s) | p) | ((t | t) | q)) <;> rfl

theorem isEntry_eq : (EndMark.isEntry : EndMark (A.close A') (B.close B') → Bool) =
    Sum.elim (Sum.elim isRight isLeft) (Sum.elim (Sum.elim isRight isLeft)
      (Sum.elim isRight isLeft)) ∘ endMarks A B A' B' := by
  funext m
  rcases m with (((s | s) | p) | ((t | t) | q)) | (((s | s) | p) | ((t | t) | q)) <;> rfl

/-- Two surfaces with strips over the same end points, one in the cylinder over the disc and one
around it, **glued along the strips**: each strip becomes a seam whose fringe points out. -/
def Surface.beside (Y : Surface A B) (Y' : Surface A' B') :
    DisorientedSurface (A.close A') (B.close B') where
  Seam := Y.Seam ⊕ Y'.Seam ⊕ (In ⊕ Out)
  Region := Y.Region ⊕ Y'.Region
  seamOf := besideSeamOf Y.seamOf Y'.seamOf
  regionOf := besideRegionOf Y.regionOf Y'.regionOf
  regionOf_step p q h := by
    have h' := (intervalStep_iff _ _ _ _).1 h
    unfold besideRegionOf
    generalize splitPiece A B A' B' Y.Seam Y'.Seam p = a at h'
    generalize splitPiece A B A' B' Y.Seam Y'.Seam q = b at h'
    rcases h' with h' | h'
    exacts [congrArg inl (Y.regionOf_step _ _ h'), congrArg inr (Y'.regionOf_step _ _ h')]
  euler := Sum.elim Y.euler Y'.euler
  dots := Sum.elim Y.dots Y'.dots
  seam_ends z := by
    show EndsPair EndMark.isEntry (besideSeamOf Y.seamOf Y'.seamOf) z
    rw [besideSeamOf_eq, isEntry_eq, endsPair_comp_iff]
    rcases z with z | z | (p | q)
    · exact endsPair_inl_iff.2 (Y.seam_ends z)
    · exact endsPair_inr (endsPair_inl_iff.2 (Y'.seam_ends z))
    · refine endsPair_inr (endsPair_inr (.inr ⟨inr (inl p), inl (inl p), rfl, rfl, fun m => ?_⟩))
      rcases m with (m | m) | (m | m) <;> simp
    · refine endsPair_inr (endsPair_inr (.inr ⟨inl (inr q), inr (inr q), rfl, rfl, fun m => ?_⟩))
      rcases m with (m | m) | (m | m) <;> simp
  exists_genus r := by
    rcases r with r | r
    · obtain ⟨g, hg⟩ := Y.exists_genus r
      exact ⟨g, by rw [natCard_inside]; exact hg⟩
    · obtain ⟨g, hg⟩ := Y'.exists_genus r
      exact ⟨g, by rw [natCard_outside]; exact hg⟩

end glue

/-- Bijections of seams and regions that keep the boundary keep the numbers of boundary curves. -/
theorem natCard_boundaryCurve_congr {S T : DisorientedSmoothing} {Z Z' Q Q' : Type} (E : Z ≃ Z')
    (F : Q ≃ Q') {f : EndMark S T → Z} {f' : EndMark S T → Z'} {ρ : BoundaryPiece S T Z → Q}
    {ρ' : BoundaryPiece S T Z' → Q'} (hf : ∀ m, E (f m) = f' m)
    (hρ : ∀ p, F (ρ p) = ρ' (Sum.map id (Sum.map id (Prod.map E id)) p)) (r : Q) :
    Nat.card (BoundaryCurveOf f' ρ' (F r)) = Nat.card (BoundaryCurveOf f ρ r) := by
  let ι : BoundaryPiece S T Z ≃ BoundaryPiece S T Z' :=
    (Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr (E.prodCongr (Equiv.refl _)))
  have hι : ∀ p, ι p = Sum.map id (Sum.map id (Prod.map E id)) p := fun _ => rfl
  have side : ∀ m i, ι (sidePiece f m i) = sidePiece f' m i := fun m i =>
    congrArg (fun z => inr (inr (z, i))) (hf m)
  refine (Nat.card_congr (Quot.congr (ι.subtypeEquiv fun p => ?_) fun p q => ?_)).symm
  · rw [hι, ← hρ, F.injective.eq_iff]
  · show _ ↔ IntervalStep f' (ι p.1) (ι q.1)
    constructor
    · rintro (⟨x, hp, hq⟩ | ⟨x, hp, hq⟩)
      exacts [.inl ⟨x, by rw [hp, side], by rw [hq, side]⟩,
        .inr ⟨x, by rw [hp, side], by rw [hq, side]⟩]
    · rintro (⟨x, hp, hq⟩ | ⟨x, hp, hq⟩)
      exacts [.inl ⟨x, ι.injective (by rw [hp, side]), ι.injective (by rw [hq, side])⟩,
        .inr ⟨x, ι.injective (by rw [hp, side]), ι.injective (by rw [hq, side])⟩]

/-! ### Cylinders -/

section product

variable (A R : Smoothing In Out)

/-- The circles and intervals of a closed smoothing lie inside or outside. -/
def closeRegions : (A.close R).Circle ⊕ (A.close R).Source × Bool ≃
    (A.Circle ⊕ (A.Source × Bool ⊕ In)) ⊕ (R.Circle ⊕ (R.Source × Bool ⊕ In)) :=
  ((Equiv.refl _).sumCongr (sides _ _ _)).trans (Equiv.sumSumSumComm _ _ _ _)

theorem closeRegions_start (x : (A.Source × Bool ⊕ In) ⊕ (R.Source × Bool ⊕ In)) :
    closeRegions A R (inr ((sides _ _ _).symm x)) = Sum.map inr inr x := by
  rcases x with (x | p) | (x | p) <;> rfl

theorem closeRegions_apply (p : BoundaryPiece (A.close R) (A.close R) (A.close R).Mark) :
    closeRegions A R (productRegionOf (A.close R) p) =
      besideRegionOf (productRegionAt A) (productRegionAt R)
        (Sum.map id (Sum.map id (Prod.map (A.marks R) id)) p) := by
  have sink : ∀ y : (A.Sink × Bool ⊕ Out) ⊕ (R.Sink × Bool ⊕ Out),
      closeRegions A R (inr ((A.close R).interval.symm ((sides _ _ _).symm y))) =
        Sum.map (fun y => inr (A.interval.symm y)) (fun y => inr (R.interval.symm y)) y := fun y =>
    (congrArg (fun y => closeRegions A R (inr ((sides _ _ _).symm
      (Sum.map A.interval.symm R.interval.symm y)))) ((sides _ _ _).apply_symm_apply y)).trans
      ((closeRegions_start A R _).trans (by rcases y with y | y <;> rfl))
  rcases p with (c | c) | (c | c) | ⟨((s | s) | p) | ((t | t) | q), i⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · cases i <;> rfl
  · exact sink (inl (inl (t, i)))
  · exact sink (inr (inl (t, i)))
  · cases i
    exacts [sink (inl (inr q)), sink (inr (inr q))]

theorem marks_apply (m : EndMark (A.close R) (A.close R)) :
    A.marks R (Sum.elim id id m) = besideSeamOf (Sum.elim id id) (Sum.elim id id) m := by
  rcases m with (((s | s) | p) | ((t | t) | q)) | (((s | s) | p) | ((t | t) | q)) <;> rfl

/-- An annulus has two boundary curves and a strip has one. -/
theorem natCard_productCurve (r : A.Circle ⊕ (A.Source × Bool ⊕ In)) :
    Nat.card (Quot fun p q : {p // productRegionAt A p = r} =>
      Step (Sum.elim id id : A.Mark ⊕ A.Mark → A.Mark) p.1 q.1) =
        Sum.elim (fun _ => 2) (fun _ => 1) r := by
  have key : ∀ r₀ r, closeRegions A A r₀ = inl r →
      Nat.card (Quot fun p q : {p // productRegionAt A p = r} =>
        Step (Sum.elim id id : A.Mark ⊕ A.Mark → A.Mark) p.1 q.1) =
      Nat.card (BoundaryCurveOf (Sum.elim id id) (productRegionOf (A.close A)) r₀) := by
    intro r₀ r h
    rw [← natCard_inside (Sum.elim id id) (Sum.elim id id) (productRegionAt A)
      (productRegionAt A) r, ← h]
    exact natCard_boundaryCurve_congr (A.marks A) (closeRegions A A) (marks_apply A A)
      (closeRegions_apply A A) r₀
  rcases r with c | x
  · exact (key (inl (inl c)) _ rfl).trans (natCard_boundaryCurve_annulus _ _)
  · exact (key _ _ (closeRegions_start A A (inl x))).trans (natCard_boundaryCurve_strip _ _)

/-- The **cylinder** over a smoothing with end points. -/
def Surface.product : Surface A A where
  Seam := A.Mark
  Region := A.Circle ⊕ (A.Source × Bool ⊕ In)
  seamOf := Sum.elim id id
  regionOf := productRegionAt A
  regionOf_step p q h := by
    rcases h with ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ <;>
      exact (productRegionAt_pieceAt _).trans ((congrArg inr ((A.arcAt_start x).trans
        ((A.interval.symm_apply_apply x).symm.trans (A.arcAt_finish _).symm))).trans
        (productRegionAt_pieceAt _).symm)
  euler := Sum.elim (fun _ => 0) fun _ => 1
  dots _ := 0
  seam_ends z := by
    rcases z with s | t
    · refine .inr ⟨inr (inl s), inl (inl s), rfl, rfl, fun m => ?_⟩
      rcases m with m | m <;> simp
    · refine .inr ⟨inl (inr t), inr (inr t), rfl, rfl, fun m => ?_⟩
      rcases m with m | m <;> simp
  exists_genus r := by
    refine ⟨0, ?_⟩
    rw [natCard_productCurve]
    rcases r with c | x <;> rfl

/-- Cylinders glued along the strips are the cylinder over the closed smoothing. -/
theorem product_beside : (DisorientedSurface.product (A.close R)).IsHomeomorphic
    ((Surface.product A).beside (Surface.product R)) := by
  refine ⟨A.marks R, closeRegions A R, marks_apply A R, closeRegions_apply A R, ?_, ?_⟩
  · rintro ((c | c) | ⟨(s | s) | p, i⟩) <;> first | rfl | (cases i <;> rfl)
  · rintro ((c | c) | ⟨(s | s) | p, i⟩) <;> first | rfl | (cases i <;> rfl)

end product

/-! ### Stacking -/

section stack

variable {A B C A' B' C' : Smoothing In Out} (Y : Surface A B) (Z : Surface B C)
  (Y' : Surface A' B') (Z' : Surface B' C')

/-- Stacking and gluing along the strips: the seams. -/
def stackSeam : Quot (SeamMeet Y Z) ⊕ Quot (SeamMeet Y' Z') ⊕ (In ⊕ Out) ≃
    Quot ((Y.beside Y').SeamJoined (Z.beside Z')) where
  toFun := Sum.elim
    (Quot.lift (fun z => Quot.mk _ (Sum.map inl inl z)) (by
      rintro _ _ ⟨m, rfl, rfl⟩
      refine Quot.sound ⟨(B.marks B').symm (inl m), ?_, ?_⟩ <;>
        simp [Surface.beside, besideSeamOf]))
    (Sum.elim
      (Quot.lift (fun z => Quot.mk _ (Sum.map (fun z => inr (inl z)) (fun z => inr (inl z)) z)) (by
        rintro _ _ ⟨m, rfl, rfl⟩
        refine Quot.sound ⟨(B.marks B').symm (inr (inl m)), ?_, ?_⟩ <;>
          simp [Surface.beside, besideSeamOf]))
      fun p => Quot.mk _ (inl (inr (inr p))))
  invFun := Quot.lift
    (Sum.elim
      (Sum.elim (fun z => inl (Quot.mk _ (inl z)))
        (Sum.elim (fun z => inr (inl (Quot.mk _ (inl z)))) fun p => inr (inr p)))
      (Sum.elim (fun z => inl (Quot.mk _ (inr z)))
        (Sum.elim (fun z => inr (inl (Quot.mk _ (inr z)))) fun p => inr (inr p))))
    (by
      rintro _ _ ⟨m, rfl, rfl⟩
      obtain ⟨m | m | p, rfl⟩ := (B.marks B').symm.surjective m
      · simpa [Surface.beside, besideSeamOf] using Quot.sound ⟨m, rfl, rfl⟩
      · simpa [Surface.beside, besideSeamOf] using Quot.sound ⟨m, rfl, rfl⟩
      · simp [Surface.beside, besideSeamOf])
  left_inv := by
    rintro (z | z | p)
    · induction z using Quot.ind with
      | mk z => rcases z with z | z <;> rfl
    · induction z using Quot.ind with
      | mk z => rcases z with z | z <;> rfl
    · rfl
  right_inv z := by
    induction z using Quot.ind with
    | mk z =>
      rcases z with (z | z | p) | (z | z | p)
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · refine Quot.sound ⟨(B.marks B').symm (inr (inr p)), ?_, ?_⟩ <;>
          simp [Surface.beside, besideSeamOf]

/-- The region below a side of a middle mark lies inside or outside. -/
theorem beside_regionOf_low (m : B.Mark ⊕ B'.Mark ⊕ (In ⊕ Out)) (i : Bool) :
    (Y.beside Y').regionOf (sidePiece (Y.beside Y').seamOf (inr ((B.marks B').symm m)) i) =
      match m with
      | inl m => inl (Y.regionOf (pieceAt (Y.seamOf ∘ inr) (inl (m, i))))
      | inr (inl m) => inr (Y'.regionOf (pieceAt (Y'.seamOf ∘ inr) (inl (m, i))))
      | inr (inr p) => if i then inr (Y'.regionOf (pieceAt (Y'.seamOf ∘ inr) (inr p))) else
          inl (Y.regionOf (pieceAt (Y.seamOf ∘ inr) (inr p))) := by
  rcases m with (m | m) | (m | m) | (m | m) <;> cases i <;> rfl

/-- The region above a side of a middle mark lies inside or outside. -/
theorem beside_regionOf_upp (m : B.Mark ⊕ B'.Mark ⊕ (In ⊕ Out)) (i : Bool) :
    (Z.beside Z').regionOf (sidePiece (Z.beside Z').seamOf (inl ((B.marks B').symm m)) i) =
      match m with
      | inl m => inl (Z.regionOf (pieceAt (Z.seamOf ∘ inl) (inl (m, i))))
      | inr (inl m) => inr (Z'.regionOf (pieceAt (Z'.seamOf ∘ inl) (inl (m, i))))
      | inr (inr p) => if i then inr (Z'.regionOf (pieceAt (Z'.seamOf ∘ inl) (inr p))) else
          inl (Z.regionOf (pieceAt (Z.seamOf ∘ inl) (inr p))) := by
  rcases m with (m | m) | (m | m) | (m | m) <;> cases i <;> rfl

/-- Stacking and gluing along the strips: the regions. -/
def stackRegion : Quot (RegionMeet Y Z) ⊕ Quot (RegionMeet Y' Z') ≃
    Quot ((Y.beside Y').RegionJoined (Z.beside Z')) where
  toFun := Sum.elim
    (Quot.lift (fun r => Quot.mk _ (Sum.map inl inl r)) (by
      rintro _ _ (⟨c, rfl, rfl⟩ | ⟨⟨m, i⟩ | p, rfl, rfl⟩)
      · exact Quot.sound (.inl ⟨inl c, rfl, rfl⟩)
      · exact Quot.sound (.inr ⟨(B.marks B').symm (inl m), i,
          congrArg inl (beside_regionOf_low Y Y' (inl m) i).symm,
          congrArg inr (beside_regionOf_upp Z Z' (inl m) i).symm⟩)
      · exact Quot.sound (.inr ⟨(B.marks B').symm (inr (inr p)), false,
          congrArg inl (beside_regionOf_low Y Y' (inr (inr p)) false).symm,
          congrArg inr (beside_regionOf_upp Z Z' (inr (inr p)) false).symm⟩)))
    (Quot.lift (fun r => Quot.mk _ (Sum.map inr inr r)) (by
      rintro _ _ (⟨c, rfl, rfl⟩ | ⟨⟨m, i⟩ | p, rfl, rfl⟩)
      · exact Quot.sound (.inl ⟨inr c, rfl, rfl⟩)
      · exact Quot.sound (.inr ⟨(B.marks B').symm (inr (inl m)), i,
          congrArg inl (beside_regionOf_low Y Y' (inr (inl m)) i).symm,
          congrArg inr (beside_regionOf_upp Z Z' (inr (inl m)) i).symm⟩)
      · exact Quot.sound (.inr ⟨(B.marks B').symm (inr (inr p)), true,
          congrArg inl (beside_regionOf_low Y Y' (inr (inr p)) true).symm,
          congrArg inr (beside_regionOf_upp Z Z' (inr (inr p)) true).symm⟩)))
  invFun := Quot.lift
    (Sum.elim (Sum.map (fun r => Quot.mk _ (inl r)) fun r => Quot.mk _ (inl r))
      (Sum.map (fun r => Quot.mk _ (inr r)) fun r => Quot.mk _ (inr r)))
    (by
      rintro _ _ (⟨c | c, rfl, rfl⟩ | ⟨m, i, rfl, rfl⟩)
      · exact congrArg inl (Quot.sound (.inl ⟨c, rfl, rfl⟩))
      · exact congrArg inr (Quot.sound (.inl ⟨c, rfl, rfl⟩))
      · obtain ⟨m, rfl⟩ := (B.marks B').symm.surjective m
        refine (congrArg (Sum.map (fun r => Quot.mk (RegionMeet Y Z) (inl r)) fun r =>
            Quot.mk (RegionMeet Y' Z') (inl r)) (beside_regionOf_low Y Y' m i)).trans (Eq.trans ?_
          (congrArg (Sum.map (fun r => Quot.mk (RegionMeet Y Z) (inr r)) fun r =>
            Quot.mk (RegionMeet Y' Z') (inr r)) (beside_regionOf_upp Z Z' m i)).symm)
        rcases m with m | m | p
        · exact congrArg inl (Quot.sound (.inr ⟨inl (m, i), rfl, rfl⟩))
        · exact congrArg inr (Quot.sound (.inr ⟨inl (m, i), rfl, rfl⟩))
        · cases i
          · exact congrArg inl (Quot.sound (.inr ⟨inr p, rfl, rfl⟩))
          · exact congrArg inr (Quot.sound (.inr ⟨inr p, rfl, rfl⟩)))
  left_inv := by
    rintro (r | r) <;> induction r using Quot.ind with
    | mk r => rcases r with r | r <;> rfl
  right_inv r := by
    induction r using Quot.ind with
    | mk r => rcases r with (r | r) | (r | r) <;> rfl

theorem stackSeam_apply (m : EndMark (A.close A') (C.close C')) :
    stackSeam Y Z Y' Z' (besideSeamOf (stackSeamOf Y Z) (stackSeamOf Y' Z') m) =
      ((Y.beside Y').comp (Z.beside Z')).seamOf m := by
  have strip : ∀ p,
      (Quot.mk _ (inl (inr (inr p))) : Quot ((Y.beside Y').SeamJoined (Z.beside Z'))) =
        Quot.mk _ (inr (inr (inr p))) := fun p =>
    Quot.sound ⟨(B.marks B').symm (inr (inr p)), by simp [Surface.beside, besideSeamOf],
      by simp [Surface.beside, besideSeamOf]⟩
  rcases m with (((s | s) | p) | ((t | t) | q)) | (((s | s) | p) | ((t | t) | q)) <;>
    first | rfl | exact strip _

theorem stackRegion_apply (p : BoundaryPiece (A.close A') (C.close C')
    (Quot (SeamMeet Y Z) ⊕ Quot (SeamMeet Y' Z') ⊕ (In ⊕ Out))) :
    stackRegion Y Z Y' Z' (besideRegionOf (stackRegionOf Y Z) (stackRegionOf Y' Z') p) =
      ((Y.beside Y').comp (Z.beside Z')).regionOf
        (Sum.map id (Sum.map id (Prod.map (stackSeam Y Z Y' Z') id)) p) := by
  rcases p with (c | c) | (c | c) | ⟨z | z | p, i⟩
  · rfl
  · rfl
  · rfl
  · rfl
  · induction z using Quot.ind with
    | mk z => rcases z with z | z <;> rfl
  · induction z using Quot.ind with
    | mk z => rcases z with z | z <;> rfl
  · cases i <;> rfl

section sums

variable {α β β' M : Type*} [AddCommMonoid M] (e : α → M)

theorem fiberSum_inl (φ : α → β) (c : β) :
    fiberSum e (fun a => (inl (φ a) : β ⊕ β')) (inl c) = fiberSum e φ c :=
  finsum_congr fun a => by by_cases h : φ a = c <;> simp [h]

theorem fiberSum_inr (φ : α → β') (c : β') :
    fiberSum e (fun a => (inr (φ a) : β ⊕ β')) (inr c) = fiberSum e φ c :=
  finsum_congr fun a => by by_cases h : φ a = c <;> simp [h]

theorem fiberSum_inl_inr (φ : α → β) (c : β') :
    fiberSum e (fun a => (inl (φ a) : β ⊕ β')) (inr c) = 0 := by
  simp [fiberSum]

theorem fiberSum_inr_inl (φ : α → β') (c : β) :
    fiberSum e (fun a => (inr (φ a) : β ⊕ β')) (inl c) = 0 := by
  simp [fiberSum]

end sums

open DisorientedSurface

/-- Sums over the pieces of a glued region are sums over pieces inside or outside. -/
theorem fiberSum_stackRegion {M : Type*} [AddCommMonoid M] (e : Y.Region → M) (e' : Y'.Region → M)
    (h : Z.Region → M) (h' : Z'.Region → M) (r : Quot (RegionMeet Y Z) ⊕ Quot (RegionMeet Y' Z')) :
    fiberSum (Sum.elim (Sum.elim e e') (Sum.elim h h'))
        (Quot.mk ((Y.beside Y').RegionJoined (Z.beside Z'))) (stackRegion Y Z Y' Z' r) =
      Sum.elim (fiberSum (Sum.elim e h) (Quot.mk _)) (fiberSum (Sum.elim e' h') (Quot.mk _)) r := by
  erw [fiberSum_read (stackRegion Y Z Y' Z') (Sum.elim (Sum.elim e e') (Sum.elim h h')) (Quot.mk _)
    (Sum.elim (Sum.map (fun r => Quot.mk _ (inl r)) fun r => Quot.mk _ (inl r))
      (Sum.map (fun r => Quot.mk _ (inr r)) fun r => Quot.mk _ (inr r)))
    (by rintro ((r | r) | (r | r)) <;> rfl)]
  rw [fiberSum_elim, fiberSum_elim, fiberSum_elim]
  rcases r with r | r
  · erw [fiberSum_inl, fiberSum_inr_inl, fiberSum_inl, fiberSum_inr_inl]
    simp [fiberSum_elim]
    rfl
  · erw [fiberSum_inl_inr, fiberSum_inr, fiberSum_inl_inr, fiberSum_inr]
    simp [fiberSum_elim]
    rfl

theorem stackEuler_apply (r : Quot (RegionMeet Y Z) ⊕ Quot (RegionMeet Y' Z')) :
    ((Y.beside Y').comp (Z.beside Z')).euler (stackRegion Y Z Y' Z' r) =
      Sum.elim (stackEuler Y Z) (stackEuler Y' Z') r := by
  have hm : fiberSum (fun _ => (1 : ℤ)) ((Y.beside Y').middleRegion (Z.beside Z'))
      (stackRegion Y Z Y' Z' r) = Sum.elim
        (fiberSum (fun _ => (1 : ℤ)) fun x => Quot.mk (RegionMeet Y Z)
          (inl (Y.regionOf (pieceAt (Y.seamOf ∘ inr) (B.start x)))))
        (fiberSum (fun _ => (1 : ℤ)) fun x => Quot.mk (RegionMeet Y' Z')
          (inl (Y'.regionOf (pieceAt (Y'.seamOf ∘ inr) (B'.start x))))) r := by
    refine (fiberSum_equiv (sides B.Source B'.Source In).symm (stackRegion Y Z Y' Z')
      (fun _ => (1 : ℤ)) ((Y.beside Y').middleRegion (Z.beside Z')) (Sum.elim
        (fun x => inl (Quot.mk _ (inl (Y.regionOf (pieceAt (Y.seamOf ∘ inr) (B.start x))))))
        fun x => inr (Quot.mk _ (inl (Y'.regionOf (pieceAt (Y'.seamOf ∘ inr) (B'.start x))))))
      (by rintro ((⟨x, i⟩ | p) | (⟨x, i⟩ | p)) <;> rfl) r).symm.trans ?_
    rw [show (fun _ => (1 : ℤ)) ∘ (sides B.Source B'.Source In).symm =
      Sum.elim (fun _ => 1) fun _ => 1 by funext x; rcases x with x | x <;> rfl, fiberSum_elim]
    rcases r with r | r
    · erw [fiberSum_inl, fiberSum_inr_inl, add_zero]
      rfl
    · erw [fiberSum_inl_inr, fiberSum_inr, zero_add]
      rfl
  show fiberSum (Sum.elim (Sum.elim Y.euler Y'.euler) (Sum.elim Z.euler Z'.euler)) _ _ -
    fiberSum _ _ _ = _
  rw [fiberSum_stackRegion, hm]
  rcases r with r | r <;> rfl

/-- Two surfaces **stacked** in the cylinder: seams are joined at the middle marks, regions along
the middle circles and intervals, and the two strips over an end point make one. -/
noncomputable def Surface.stack : Surface A C where
  Seam := Quot (SeamMeet Y Z)
  Region := Quot (RegionMeet Y Z)
  seamOf := stackSeamOf Y Z
  regionOf := stackRegionOf Y Z
  regionOf_step := stackRegionOf_step Y Z
  euler := stackEuler Y Z
  dots := fiberSum (Sum.elim Y.dots Z.dots) (Quot.mk _)
  seam_ends z := by
    have h := endsPair_of_injective (stackSeam Y Z Y Z).injective (z := inl z)
      (stackSeam_apply Y Z Y Z) (((Y.beside Y).comp (Z.beside Z)).seam_ends _)
    rw [besideSeamOf_eq, isEntry_eq, endsPair_comp_iff] at h
    exact endsPair_inl_iff.1 h
  exists_genus r := by
    obtain ⟨g, hg⟩ := ((Y.beside Y).comp (Z.beside Z)).exists_genus (stackRegion Y Z Y Z (inl r))
    refine ⟨g, ?_⟩
    rw [stackEuler_apply] at hg
    refine hg.trans (congrArg (fun n : ℕ => 2 - 2 * (g : ℤ) - n) ?_)
    exact (natCard_boundaryCurve_congr (stackSeam Y Z Y Z) (stackRegion Y Z Y Z)
      (stackSeam_apply Y Z Y Z) (stackRegion_apply Y Z Y Z) (inl r)).trans
        (natCard_inside _ _ _ _ r)

/-- **Stacking is gluing**: surfaces with strips over fixed end points, stacked in the cylinder and
around it, become glued surfaces when they are glued along the strips. -/
theorem stack_beside :
    ((Y.stack Z).beside (Y'.stack Z')).IsHomeomorphic ((Y.beside Y').comp (Z.beside Z')) :=
  ⟨stackSeam Y Z Y' Z', stackRegion Y Z Y' Z', stackSeam_apply Y Z Y' Z',
    stackRegion_apply Y Z Y' Z', stackEuler_apply Y Z Y' Z',
    fiberSum_stackRegion Y Z Y' Z' Y.dots Y'.dots Z.dots Z'.dots⟩

end stack

end ClarkMorrisonWalker.EndPoints
