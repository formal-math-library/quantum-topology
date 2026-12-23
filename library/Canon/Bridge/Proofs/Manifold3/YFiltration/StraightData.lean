import Canon.Bridge.Proofs.Manifold3.YFiltration.RationalArcs

/-!
# The certificate for the straight move of the mirrored cores

Eight vectors divide the circle into arcs.  At the start of the straight move the coordinates of the
curves are polynomials in the cosine, the sine and `√3`, at the end they are linear.  For most pairs
of arcs of two curves one of the planes listed here separates them at both ends of the move and
hence throughout it; neighbouring arcs of one curve lie on a longer arc along which a linear form
increases.  The square root is replaced by a rational bound on either side.

## Main definitions and results

* `Clasper.StraightMove.coordNum`, `Clasper.StraightMove.speedNum`: the coordinates and their
  derivatives.
* `Clasper.StraightMove.Plane.above`: whether an arc of a curve lies above a plane.
* `Clasper.StraightMove.check_apart`, `Clasper.StraightMove.check_rising`,
  `Clasper.StraightMove.check_line`: the checks succeed.
-/

noncomputable section

namespace Clasper.StraightMove

open RationalArcs

/-! ### The coordinates -/

section

variable {R : Type*} [Add R] [Sub R] [Mul R] [IntCast R]

/-- `20 d ^ 3` times the height of a mirrored core of the node (`b = false`) or of a leaf. -/
def heightNum (b : Bool) (p : ArcPoint R) : R := match b with
  | false => (5 : ℤ) * p.s * ((4 : ℤ) * (p.s * p.s) - (3 : ℤ) * (p.d * p.d))
  | true => (-26 : ℤ) * p.s * (p.d * p.d)

/-- `10000 d` times the first coordinate of a mirrored core in its plane, after `n` third turns; `r`
is `1000 √3`. -/
def planeNum (b : Bool) (n : Fin 3) (r : R) (p : ArcPoint R) : R :=
  let x : R := match b with
    | false => (5 : ℤ) * p.d + (10 : ℤ) * p.c
    | true => (21 : ℤ) * p.d - (10 : ℤ) * p.c
  match n with
  | 0 => (2000 : ℤ) * x
  | 1 => (-1000 : ℤ) * x - (10 : ℤ) * r * p.s
  | 2 => (-1000 : ℤ) * x + (10 : ℤ) * r * p.s

/-- The `m`th coordinate, counted from the slot, of a curve at the start (`e = false`) or at the end
of the straight move, times `weight`. -/
def coordNum (e b : Bool) (m : Fin 3) (r : R) (p : ArcPoint R) : R := match e with
  | false =>
    (26000 : ℤ) * p.d * ((3 : ℤ) * heightNum b p + (280 : ℤ) * (p.d * p.d * p.d)) +
      (196 : ℤ) * (p.d * p.d * p.d) * planeNum b (-m) r p +
      (3 : ℤ) * (heightNum b p + (28 : ℤ) * (p.d * p.d * p.d)) * planeNum b (1 - m) r p
  | true => match b, m with
    | false, 0 => (60 : ℤ) * p.c - (32 : ℤ) * p.s
    | false, 1 => (16 : ℤ) * p.c + (30 : ℤ) * p.s
    | true, 0 => (68 : ℤ) * p.d - (17 : ℤ) * p.c
    | true, 2 => (-17 : ℤ) * p.s
    | _, _ => (0 : ℤ)

/-- The denominator of the coordinates. -/
def weight (e : Bool) (p : ArcPoint R) : R := match e with
  | false => (6552000 : ℤ) * (p.d * p.d * p.d * p.d)
  | true => (34 : ℤ) * p.d

/-- The derivative of a point of the circle by the angle. -/
def velocity (p : ArcPoint R) : ArcPoint R := ⟨(-1 : ℤ) * p.s, p.c, (0 : ℤ)⟩

/-- The derivative of `heightNum` by the angle. -/
def heightSpeed (b : Bool) (p : ArcPoint R) : R := match b with
  | false => (15 : ℤ) * p.c * ((4 : ℤ) * (p.s * p.s) - p.d * p.d)
  | true => (-26 : ℤ) * p.c * (p.d * p.d)

/-- The derivative of a coordinate by the angle, times `weight`. -/
def speedNum (e b : Bool) (m : Fin 3) (r : R) (p : ArcPoint R) : R := match e with
  | false =>
    (78000 : ℤ) * p.d * heightSpeed b p +
      (196 : ℤ) * (p.d * p.d * p.d) * planeNum b (-m) r (velocity p) +
      (3 : ℤ) * heightSpeed b p * planeNum b (1 - m) r p +
      (3 : ℤ) * (heightNum b p + (28 : ℤ) * (p.d * p.d * p.d)) * planeNum b (1 - m) r (velocity p)
  | true => coordNum true b m r (velocity p)

end

/-! ### Planes -/

/-- A plane which moves parallel to itself: the points with `60 (x p₀ + y p₁ + z p₂)` equal to `l`
at the start and to `m` at the end. -/
structure Plane where
  /-- The first coefficient. -/
  x : ℤ
  /-- The second coefficient. -/
  y : ℤ
  /-- The third coefficient. -/
  z : ℤ
  /-- The level at the start. -/
  l : ℤ
  /-- The level at the end. -/
  m : ℤ

namespace Plane

/-- The same plane with its sides exchanged. -/
def neg (f : Plane) : Plane := ⟨-f.x, -f.y, -f.z, -f.l, -f.m⟩

variable {R : Type*} [Add R] [Sub R] [Mul R] [IntCast R]

/-- The height above a plane of a curve at slot `k`. -/
def value (f : Plane) (e b : Bool) (k : Fin 3) (r : R) (p : ArcPoint R) : R :=
  (60 : ℤ) * (f.x * coordNum e b (0 - k) r p + f.y * coordNum e b (1 - k) r p +
    f.z * coordNum e b (2 - k) r p) - (bif e then f.m else f.l : ℤ) * weight e p

/-- The speed at which a curve at slot `0` rises. -/
def speed (f : Plane) (e b : Bool) (r : R) (p : ArcPoint R) : R :=
  f.x * speedNum e b 0 r p + f.y * speedNum e b 1 r p + f.z * speedNum e b 2 r p

/-- The start with a number below or above `1000 √3`, and the end. -/
def ends : List (Bool × ℤ) := [(false, 1732), (false, 1733), (true, 0)]

/-- Whether a curve at slot `k` lies above a plane over the arc from `v` to `w`. -/
def above (f : Plane) (b : Bool) (k : Fin 3) (v w : ℤ × ℤ) : Bool :=
  ends.all fun e => Sized.isPositive (f.value e.1 b k e.2 (arcPoint v w Sized.X))
    (f.value e.1 b k e.2 (arcPoint v w (2 ^ 200)))

/-- Whether a curve at slot `0` rises over the arc from `v` to `w`. -/
def rising (f : Plane) (b : Bool) (v w : ℤ × ℤ) : Bool :=
  ends.all fun e => Sized.isPositive (f.speed e.1 b e.2 (arcPoint v w Sized.X))
    (f.speed e.1 b e.2 (arcPoint v w (2 ^ 200)))

end Plane

/-! ### The certificate -/

/-- Vectors that go around half a turn, and one more. -/
def node : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | 1 => (3, 4)
  | 2 => (4, 4)
  | 3 => (4, 1)
  | 4 => (3, -1)
  | 5 => (3, -2)
  | 6 => (3, -3)
  | 7 => (1, -4)
  | 8 => (0, -1)
  | _ => (-3, -4)

/-- Planes that separate a curve at slot `0` from one at slot `k`. -/
def separators : Bool → Bool → Fin 3 → List Plane
  | false, false, 0 =>
    [⟨3, 1, 1, 358, -20⟩, ⟨-1, 2, -1, -20, -50⟩, ⟨1, 0, 0, 78, 0⟩, ⟨1, 2, 0, 220, 0⟩]
  | false, false, 1 =>
    [⟨2, 1, 1, 277, 5⟩, ⟨2, 0, 1, 238, 20⟩, ⟨1, 1, 2, 275, -106⟩, ⟨2, -2, 3, 53, -220⟩,
      ⟨1, 2, -2, -2, -200⟩, ⟨1, -2, 3, -15, -200⟩, ⟨2, 2, -3, -18, -220⟩, ⟨-2, 3, 2, 180, -80⟩,
      ⟨1, 1, 0, 165, 20⟩, ⟨0, -2, -3, -390, -20⟩, ⟨0, -1, -3, -280, -100⟩, ⟨-3, 1, 3, -35, -100⟩]
  | false, true, 0 =>
    [⟨-1, 0, 0, -90, -80⟩, ⟨1, 0, -1, 70, 100⟩, ⟨2, 0, 1, 240, 211⟩, ⟨-1, 0, -2, -196, -121⟩,
      ⟨1, 3, 0, 290, 150⟩, ⟨-3, 0, 1, -320, -362⟩, ⟨-2, 0, -1, -277, -250⟩, ⟨-2, 2, -3, -180, -160⟩,
      ⟨1, -3, 1, -20, 110⟩, ⟨0, -3, -1, -242, -10⟩]
  | false, true, 1 => [⟨0, -1, -1, -150, -80⟩]
  | false, true, 2 => [⟨0, 0, -1, -90, -50⟩]
  | true, true, 0 =>
    [⟨3, -2, -1, 290, 365⟩, ⟨1, 2, 2, 305, 120⟩, ⟨1, -1, -1, 70, 120⟩, ⟨2, 0, 1, 276, 250⟩]
  | true, true, 1 => [⟨1, 0, 0, 50, 50⟩]
  | _, _, _ => []

/-- Whether one of the planes separates two arcs. -/
def apart (a b : Bool) (k : Fin 3) (i j : ℕ) : Bool :=
  (separators a b k).any fun f => f.above a 0 (node i) (node (i + 1)) &&
    f.neg.above b k (node j) (node (j + 1))

/-- Whether two arcs are equal or next to each other. -/
def near (i j : ℕ) : Bool := (List.range 8).any fun l =>
  within (node i) (node (i + 1)) (node l) (node (l + 2)) &&
    within (node j) (node (j + 1)) (node l) (node (l + 2))

/-- Arcs of two curves are apart, unless they are neighbouring arcs of one curve. -/
theorem check_apart : ∀ (a b : Bool) (k : Fin 3), ∀ i < 8, ∀ j < 8,
    apart a b k i j = true ∨ apart b a (-k) j i = true ∨ (a = b ∧ k = 0 ∧ near i j = true) := by
  decide +kernel

/-- Linear forms which rise along two neighbouring arcs. -/
def risingForm : Bool → ℕ → Plane
  | false, 0 => ⟨-1, 0, 0, 0, 0⟩
  | false, 1 => ⟨-1, 0, 0, 0, 0⟩
  | false, 2 => ⟨0, -1, 0, 0, 0⟩
  | false, 3 => ⟨1, -1, 0, 0, 0⟩
  | false, 4 => ⟨1, 0, 0, 0, 0⟩
  | false, 5 => ⟨1, 0, -1, 0, 0⟩
  | false, 6 => ⟨0, 1, -1, 0, 0⟩
  | false, _ => ⟨-1, 1, 0, 0, 0⟩
  | true, 0 => ⟨0, 0, -1, 0, 0⟩
  | true, 1 => ⟨1, 0, 0, 0, 0⟩
  | true, 2 => ⟨1, 0, 1, 0, 0⟩
  | true, 3 => ⟨0, 0, 1, 0, 0⟩
  | true, 4 => ⟨0, 0, 1, 0, 0⟩
  | true, 5 => ⟨-1, 0, 0, 0, 0⟩
  | true, 6 => ⟨-1, 0, 0, 0, 0⟩
  | true, _ => ⟨0, 0, -1, 0, 0⟩

theorem check_rising : ∀ b, ∀ i < 8,
    (risingForm b i).rising b (node i) (node (i + 2)) = true ∧ 0 < det (node i) (node (i + 2)) := by
  decide +kernel

/-- The form `x (p_j - 7/3) + y p_{j + 2}`, which vanishes on a line. -/
def lineForm (j : Fin 3) (x y : ℤ) : Plane := match j with
  | 0 => ⟨x, 0, y, 140 * x, 140 * x⟩
  | 1 => ⟨y, x, 0, 140 * x, 140 * x⟩
  | 2 => ⟨0, y, x, 140 * x, 140 * x⟩

/-- Over every arc one of these forms keeps a curve off a line. -/
theorem check_line : ∀ (b : Bool) (j : Fin 3), ∀ i < 8,
    ∃ f ∈ [(-1, 0), (-1, -1), (-1, 1), (1, 0), (0, 1), (0, -1), (1, 1), (1, -1)],
      (lineForm j f.1 f.2).above b 0 (node i) (node (i + 1)) = true := by
  decide +kernel

end Clasper.StraightMove
