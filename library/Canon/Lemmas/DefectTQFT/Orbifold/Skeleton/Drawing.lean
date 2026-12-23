/-
Skeleta of the discs dual to a triangulation and the ribbon graphs drawn with them.
-/
import Canon.DefectTQFT.Orbifold.DualGraph.Ribbonisation
import Canon.Lemmas.DefectTQFT.Orbifold.Skeleton.Turned
import Canon.FurtherTheorems.GeneralisedOrbifolds.Calculus

/-!
# The ribbonisation of a dual foam by skeleta

A skeleton of a disc of a foam divides it into discs: its lines meet in threes and end on the lines
around the disc.  The ribbonisation of the foam by such skeleta consists of its lines and points and
of the lines of the skeleta, as `A`-ribbons, with coupons for the product or the coproduct of `A`
where they meet and for the action or the coaction where they end on a line of the foam.

Here the foam is dual to an ordered triangulation, with one point on every disc.  One goes round a
disc, beside the lines and past the points around it, with the disc on the right.  The lines of the
skeleton become strands beside this way, numbered from it, and are cut where the way crosses a
triangle.  Every skeleton may be drawn like this, with strands that begin only on a line of the foam
or on another strand: since its faces are discs, all its parts are joined to the boundary, and one
draws them in the order in which they are reached from there.  Its lines are directed along the way.
Other directions give the same by graphical calculus, since `A` is symmetric: the cups and caps of a
reversed strand are the copairing and the pairing of `A` (`DefectTQFT.coevaluation_eq_copairing`).
So on the left of a line, where the way runs down, a strand that begins is an action of `A`, read
upwards, and one that ends is a coaction (`DefectTQFT.turnedStrand_start`,
`DefectTQFT.turnedStrand_stop`).

## Main definitions

* `DefectTQFT.SkeletonPart m n`: parts of a skeleton beside a line, from `m` to `n` strands.
* `DefectTQFT.SkeletonPart.draw`: a part of a skeleton beside a line on which `A` acts.
* `DefectTQFT.DiscSkeleton t e`: skeleta of the disc dual to the edge `e` of `t`.
* `DefectTQFT.DiscSkeleton.IsAdmissible`: those that ribbonise the foam dual to `t`.
* `DefectTQFT.SpecialOrbifoldDatum.IsRibbonisationBy`: the ribbonisation by given skeleta.
* `DefectTQFT.IsPointLabel`: the labels of the points of the foam.
-/

open BordismB CategoryTheory ComonObj MonoidalCategory MonObj TensorCat
open FurtherTheorems.GeneralisedOrbifolds

noncomputable section

universe w v u

namespace DefectTQFT

/-- A **part of a skeleton** beside a line, with `m` strands where it begins and `n` where it ends,
numbered from the line. -/
inductive SkeletonPart : ℕ → ℕ → Type
  /-- Strands beside the line. -/
  | strands (n : ℕ) : SkeletonPart n n
  /-- A strand begins on the line, as the new first one. -/
  | start (n : ℕ) : SkeletonPart n (n + 1)
  /-- The first strand ends on the line. -/
  | stop (n : ℕ) : SkeletonPart (n + 1) n
  /-- The first two strands are the ends of one line that turns round. -/
  | turn (n : ℕ) : SkeletonPart (n + 2) n
  /-- The first strand runs through the point of the disc. -/
  | point (n : ℕ) : SkeletonPart (n + 1) (n + 1)
  /-- A part of a skeleton beside the first strand instead of the line: strands that begin or end on
  this strand meet it in a point of the skeleton. -/
  | beside {m n : ℕ} (P : SkeletonPart m n) : SkeletonPart (m + 1) (n + 1)
  /-- One part after another. -/
  | comp {l m n : ℕ} (P : SkeletonPart l m) (Q : SkeletonPart m n) : SkeletonPart l n

/-- The number of points of the disc on a part of a skeleton. -/
def SkeletonPart.points : ∀ {m n : ℕ}, SkeletonPart m n → ℕ
  | _, _, .point _ => 1
  | _, _, .beside P => P.points
  | _, _, .comp P Q => P.points + Q.points
  | _, _, _ => 0

/-- A skeleton near a corner of its disc, where the way round the disc goes on from one line past a
point to the next line: the parts beside the two lines, and the number of strands in between. -/
structure SkeletonCorner (m n : ℕ) where
  /-- The number of strands that pass the point. -/
  passing : ℕ
  /-- The part beside the first line. -/
  first : SkeletonPart m passing
  /-- The part beside the second line. -/
  second : SkeletonPart passing n

/-- The number of points of the disc near a corner. -/
def SkeletonCorner.points {m n : ℕ} (c : SkeletonCorner m n) : ℕ :=
  c.first.points + c.second.points

/-- A skeleton near a corner between two lines, where the way goes from the first line to the second
one if `positive` and back otherwise. -/
abbrev SkeletonCorner.Between (positive : Bool) (m n : ℕ) : Type :=
  SkeletonCorner (bif positive then m else n) (bif positive then n else m)

/-- The skeleta of the six discs near the point dual to a tetrahedron `0 < 1 < 2 < 3`.  The face
without the vertex `i` is crossed by `x i j` strands on the disc dual to the edge that is left of it
without its `j`-th vertex.  The way round the discs depends on the sign of the tetrahedron. -/
structure SkeletonCorners (positive : Bool) (x : Fin 4 → Fin 3 → ℕ) where
  /-- The disc between the faces `013` and `012`. -/
  at01 : SkeletonCorner.Between positive (x 2 2) (x 3 2)
  /-- The disc between the faces `012` and `023`. -/
  at02 : SkeletonCorner.Between positive (x 3 1) (x 1 2)
  /-- The disc between the faces `023` and `013`. -/
  at03 : SkeletonCorner.Between positive (x 1 1) (x 2 1)
  /-- The disc between the faces `123` and `012`. -/
  at12 : SkeletonCorner.Between positive (x 0 2) (x 3 0)
  /-- The disc between the faces `013` and `123`. -/
  at13 : SkeletonCorner.Between positive (x 2 0) (x 0 1)
  /-- The disc between the faces `123` and `023`. -/
  at23 : SkeletonCorner.Between positive (x 0 0) (x 1 0)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of `n` copies of `A`. -/
abbrev strandRow (A : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => A ⊗ strandRow A n

/-- A part of a skeleton on the right of a line `M`, on which `A` acts by `r`: strands begin on the
line by the coaction and end on it by the action, they part by the coproduct and meet by the
product, and the point of the disc is the coupon `γ`. -/
def SkeletonPart.draw {A : C} [FrobeniusObj A] (γ : A ⟶ A) : ∀ {m n : ℕ}, SkeletonPart m n →
    ∀ {M : C} (_ : M ⊗ A ⟶ M), (M ⊗ strandRow A m ⟶ M ⊗ strandRow A n)
  | _, _, .strands _, _, _ => 𝟙 _
  | _, _, .start n, M, r => coRight r ▷ strandRow A n ≫ (α_ M A (strandRow A n)).hom
  | _, _, .stop n, M, r => (α_ M A (strandRow A n)).inv ≫ r ▷ strandRow A n
  | _, _, .turn n, M, _ =>
    M ◁ ((α_ A A (strandRow A n)).inv ≫ (μ[A] ≫ ε[A]) ▷ strandRow A n ≫ (λ_ _).hom)
  | _, _, .point n, M, _ => M ◁ (γ ▷ strandRow A n)
  | _, _, .beside P, M, _ => M ◁ P.draw γ μ[A]
  | _, _, .comp P Q, _, r => P.draw γ r ≫ Q.draw γ r

/-- The line `M` with `n` strands on its right, and `M` itself without strands. -/
abbrev withRight (A M : C) : ℕ → C
  | 0 => M
  | n + 1 => M ⊗ strandRow A (n + 1)

/-- A line with strands on its right as a product. -/
def withRightIso (A M : C) : ∀ n, withRight A M n ≅ M ⊗ strandRow A n
  | 0 => (ρ_ M).symm
  | _ + 1 => Iso.refl _

/-- A line `X` on which `A` acts for each of three discs: one on the left and two on the right, one
behind the other. -/
structure ActedLine (A : C) where
  /-- The colour of the line. -/
  X : C
  /-- The action for the disc on the left. -/
  left : A ⊗ X ⟶ X
  /-- The actions for the discs on the right: that in front (`true`) and that behind (`false`). -/
  right (front : Bool) : X ⊗ A ⟶ X

section Braided

variable [BraidedCategory C] {A : C}

/-- The line `L` together with `n` strands on its right.  The disc in front lies before the strands,
that behind lies behind them. -/
def ActedLine.add (L : ActedLine A) (n : ℕ) : ActedLine A where
  X := withRight A L.X n
  left := A ◁ (withRightIso A L.X n).hom ≫ actFirstLeft L.left (strandRow A n) ≫
    (withRightIso A L.X n).inv
  right front := (withRightIso A L.X n).hom ▷ A ≫
    actFirstRight front (L.right front) (strandRow A n) ≫ (withRightIso A L.X n).inv

variable [RightRigidCategory C]

/-- The line `M` with `n` strands on its left that run down, and `M` itself without strands. -/
abbrev withLeft (A M : C) : ℕ → C
  | 0 => M
  | n + 1 => ((strandRow A (n + 1))ᘁ : C) ⊗ M

/-- A line with strands on its left as a product. -/
def withLeftIso (A M : C) : ∀ n, withLeft A M n ≅ ((strandRow A n)ᘁ : C) ⊗ M
  | 0 => (λ_ M).symm ≪≫ whiskerRightIso (rightDualIso exactPairingUnit
      (RightRigidCategory.rightDual (strandRow A 0)).exact) M
  | _ + 1 => Iso.refl _

/-- The colour of a line with `x 2` and `x 0` strands on its right, the latter in front, and `x 1`
strands on its left. -/
def ActedLine.colour (L : ActedLine A) (x : Fin 3 → ℕ) : C :=
  withLeft A ((L.add (x 2)).add (x 0)).X (x 1)

variable [FrobeniusObj A]

/-- The morphism `f` is a label of the point dual to a positive tetrahedron with the lines `L i` to
its faces without the vertex `i`: it is linear for each of the six discs there. -/
structure IsPositiveLabel (L : Fin 4 → ActedLine A)
    (f : (L 2).X ⊗ (L 0).X ⟶ (L 1).X ⊗ (L 3).X) : Prop where
  at01 : actFirstRight false ((L 2).right false) (L 0).X ≫ f =
    f ▷ A ≫ actSecondRight ((L 3).right false) (L 1).X
  at02 : f ≫ coRight ((L 1).right false) ▷ (L 3).X ≫ (α_ _ _ _).hom =
    f ≫ (L 1).X ◁ coLeft (L 3).left
  at03 : actFirstLeft (L 2).left (L 0).X ≫ f = A ◁ f ≫ actFirstLeft (L 1).left (L 3).X
  at12 : actSecondRight ((L 0).right false) (L 2).X ≫ f =
    f ▷ A ≫ actSecondRight ((L 3).right true) (L 1).X
  at13 : IsBalancedPairing ((L 2).right true) (L 0).left f
  at23 : actSecondRight ((L 0).right true) (L 2).X ≫ f =
    f ▷ A ≫ actFirstRight true ((L 1).right true) (L 3).X

/-- The morphism `f` is a label of the point dual to a negative tetrahedron with the lines `L i` to
its faces without the vertex `i`: it is linear for each of the six discs there. -/
structure IsNegativeLabel (L : Fin 4 → ActedLine A)
    (f : (L 1).X ⊗ (L 3).X ⟶ (L 2).X ⊗ (L 0).X) : Prop where
  at01 : actSecondRight ((L 3).right false) (L 1).X ≫ f =
    f ▷ A ≫ actFirstRight false ((L 2).right false) (L 0).X
  at02 : IsBalancedPairing ((L 1).right false) (L 3).left f
  at03 : actFirstLeft (L 1).left (L 3).X ≫ f = A ◁ f ≫ actFirstLeft (L 2).left (L 0).X
  at12 : actSecondRight ((L 3).right true) (L 1).X ≫ f =
    f ▷ A ≫ actSecondRight ((L 0).right false) (L 2).X
  at13 : f ≫ coRight ((L 2).right true) ▷ (L 0).X ≫ (α_ _ _ _).hom =
    f ≫ (L 2).X ◁ coLeft (L 0).left
  at23 : actFirstRight true ((L 1).right true) (L 3).X ≫ f =
    f ▷ A ≫ actSecondRight ((L 0).right true) (L 2).X

variable (θ : 𝟭 C ≅ 𝟭 C) (γ : A ⟶ A) {m n : ℕ} {M : C}

/-- A part of a skeleton on the right of a line, from its first end to a point of the foam. -/
def SkeletonPart.inRight (P : SkeletonPart m n) (r : M ⊗ A ⟶ M) :
    withRight A M m ⟶ M ⊗ strandRow A n :=
  (withRightIso A M m).hom ≫ P.draw γ r

/-- A part of a skeleton on the right of a line, from a point of the foam to its second end. -/
def SkeletonPart.outRight (P : SkeletonPart m n) (r : M ⊗ A ⟶ M) :
    M ⊗ strandRow A m ⟶ withRight A M n :=
  P.draw γ r ≫ (withRightIso A M n).inv

/-- A part of a skeleton as a morphism of its strands: it is drawn beside a strand that begins at
its start and leaves it at its end to act on the line. -/
def SkeletonPart.strip (P : SkeletonPart m n) : strandRow A m ⟶ A ⊗ strandRow A n :=
  (λ_ _).inv ≫ η[A] ▷ strandRow A m ≫ P.draw γ μ[A]

/-- A part of a skeleton on the left of a line, where it runs down, from its first end to a point of
the foam. -/
def SkeletonPart.inLeft (P : SkeletonPart m n) (l : A ⊗ M ⟶ M) :
    ((strandRow A n)ᘁ : C) ⊗ M ⟶ withLeft A M m :=
  stripLeft l (turnedStrip θ (P.strip γ)) ≫ (withLeftIso A M m).inv

/-- A part of a skeleton on the left of a line, where it runs down, from a point of the foam to its
second end. -/
def SkeletonPart.outLeft (P : SkeletonPart m n) (l : A ⊗ M ⟶ M) :
    withLeft A M n ⟶ ((strandRow A m)ᘁ : C) ⊗ M :=
  (withLeftIso A M n).hom ≫ stripLeft l (turnedStrip θ (P.strip γ))

namespace SkeletonCorner

variable (c : SkeletonCorner m n) (ov : Bool) {M₁ M₂ N₁ N₂ Z : C}

/-- The coupon `f` with a skeleton from the first line below to the second line above: its strands
pass over the second line below if `ov` and under it otherwise. -/
def up (r : M₁ ⊗ A ⟶ M₁) (r' : N₂ ⊗ A ⟶ N₂) (f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂) :
    withRight A M₁ m ⊗ M₂ ⟶ N₁ ⊗ withRight A N₂ n :=
  c.first.inRight γ r ▷ M₂ ≫ passUp ov (strandRow A c.passing) f ≫ N₁ ◁ c.second.outRight γ r'

/-- The coupon `f` with a skeleton from the second line below to the first line above: its strands
pass over the second line above if `ov` and under it otherwise. -/
def down (r : M₂ ⊗ A ⟶ M₂) (r' : N₁ ⊗ A ⟶ N₁) (f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂) :
    M₁ ⊗ withRight A M₂ m ⟶ withRight A N₁ n ⊗ N₂ :=
  M₁ ◁ c.first.inRight γ r ≫ passDown ov (strandRow A c.passing) f ≫ c.second.outRight γ r' ▷ N₂

/-- The coupon `f` with a skeleton on its right, from the line below to the line above. -/
def right (r : M₂ ⊗ A ⟶ M₂) (r' : N₂ ⊗ A ⟶ N₂) (f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂) :
    M₁ ⊗ withRight A M₂ m ⟶ N₁ ⊗ withRight A N₂ n :=
  M₁ ◁ c.first.inRight γ r ≫ passRight (strandRow A c.passing) f ≫ N₁ ◁ c.second.outRight γ r'

/-- The coupon `f` with a skeleton on its left, from the line above to the line below. -/
def left (l : A ⊗ N₁ ⟶ N₁) (l' : A ⊗ M₁ ⟶ M₁) (f : M₁ ⊗ M₂ ⟶ N₁ ⊗ N₂) :
    withLeft A M₁ n ⊗ M₂ ⟶ withLeft A N₁ m ⊗ N₂ :=
  c.second.outLeft θ γ l' ▷ M₂ ≫ passLeft (strandRow A c.passing)ᘁ f ≫
    c.first.inLeft θ γ l ▷ N₂

/-- The coupon `f` with a skeleton from the first line below to the second line below. -/
def below (r : M₁ ⊗ A ⟶ M₁) (l : A ⊗ M₂ ⟶ M₂) (f : M₁ ⊗ M₂ ⟶ Z) :
    withRight A M₁ m ⊗ withLeft A M₂ n ⟶ Z :=
  (c.first.inRight γ r ⊗ₘ c.second.outLeft θ γ l) ≫
    passBelow (evaluationTwisted θ (strandRow A c.passing)) f

/-- The coupon `f` with a skeleton from the second line above to the first line above. -/
def above (l : A ⊗ N₂ ⟶ N₂) (r : N₁ ⊗ A ⟶ N₁) (f : Z ⟶ N₁ ⊗ N₂) :
    Z ⟶ withRight A N₁ n ⊗ withLeft A N₂ m :=
  passAbove (η_ (strandRow A c.passing) (strandRow A c.passing)ᘁ) f ≫
    (c.second.outRight γ r ⊗ₘ c.first.inLeft θ γ l)

end SkeletonCorner

variable {x : Fin 4 → Fin 3 → ℕ} (β : Fin 4 → Fin 4 → (A ⟶ A)) (L : Fin 4 → ActedLine A)

/-- The coupon at the point dual to a positive tetrahedron, with the label `f` of this point and the
skeleta of the six discs there, drawn one after the other. -/
def SkeletonCorners.drawPositive (c : SkeletonCorners true x)
    (f : (L 2).X ⊗ (L 0).X ⟶ (L 1).X ⊗ (L 3).X) :
    (L 2).colour (x 2) ⊗ (L 0).colour (x 0) ⟶ (L 1).colour (x 1) ⊗ (L 3).colour (x 3) :=
  let L' i := (L i).add (x i 2)
  let L'' i := (L' i).add (x i 0)
  let f01 : (L' 2).X ⊗ (L 0).X ⟶ (L 1).X ⊗ (L' 3).X :=
    c.at01.up (β 0 1) false ((L 2).right false) ((L 3).right false) f
  let f12 : (L' 2).X ⊗ (L' 0).X ⟶ (L 1).X ⊗ (L'' 3).X :=
    c.at12.right (β 1 2) ((L 0).right false) ((L' 3).right true) f01
  let f02 : (L' 2).X ⊗ (L' 0).X ⟶ (L' 1).X ⊗ (L 3).colour (x 3) :=
    c.at02.above θ (β 0 2) (L'' 3).left ((L 1).right false) f12
  let f23 : (L' 2).X ⊗ (L'' 0).X ⟶ (L'' 1).X ⊗ (L 3).colour (x 3) :=
    c.at23.down (β 2 3) true ((L' 0).right true) ((L' 1).right true) f02
  let f13 : (L'' 2).X ⊗ (L 0).colour (x 0) ⟶ (L'' 1).X ⊗ (L 3).colour (x 3) :=
    c.at13.below θ (β 1 3) ((L' 2).right true) (L'' 0).left f23
  c.at03.left θ (β 0 3) (L'' 1).left (L'' 2).left f13

/-- The coupon at the point dual to a negative tetrahedron, with the label `f` of this point and the
skeleta of the six discs there, drawn one after the other. -/
def SkeletonCorners.drawNegative (c : SkeletonCorners false x)
    (f : (L 1).X ⊗ (L 3).X ⟶ (L 2).X ⊗ (L 0).X) :
    (L 1).colour (x 1) ⊗ (L 3).colour (x 3) ⟶ (L 2).colour (x 2) ⊗ (L 0).colour (x 0) :=
  let L' i := (L i).add (x i 2)
  let L'' i := (L' i).add (x i 0)
  let f01 : (L 1).X ⊗ (L' 3).X ⟶ (L' 2).X ⊗ (L 0).X :=
    c.at01.down (β 0 1) false ((L 3).right false) ((L 2).right false) f
  let f12 : (L 1).X ⊗ (L'' 3).X ⟶ (L' 2).X ⊗ (L' 0).X :=
    c.at12.right (β 1 2) ((L' 3).right true) ((L 0).right false) f01
  let f02 : (L' 1).X ⊗ (L 3).colour (x 3) ⟶ (L' 2).X ⊗ (L' 0).X :=
    c.at02.below θ (β 0 2) ((L 1).right false) (L'' 3).left f12
  let f23 : (L'' 1).X ⊗ (L 3).colour (x 3) ⟶ (L' 2).X ⊗ (L'' 0).X :=
    c.at23.up (β 2 3) true ((L' 1).right true) ((L' 0).right true) f02
  let f13 : (L'' 1).X ⊗ (L 3).colour (x 3) ⟶ (L'' 2).X ⊗ (L 0).colour (x 0) :=
    c.at13.above θ (β 1 3) (L'' 0).left ((L' 2).right true) f23
  c.at03.left θ (β 0 3) (L'' 2).left (L'' 1).left f13

/-- The product of the colours of the lines on one side of the point dual to a tetrahedron, from
left to right: the lines dual to the faces `023` and `012`, or `013` and `123`. -/
def lineProduct (M : Fin 4 → C) (side : Bool) : C :=
  bif side then M 1 ⊗ M 3 else M 2 ⊗ M 0

/-- The morphism `f` is a label of the point dual to a tetrahedron with the lines `L i` to its faces
without the vertex `i`: it is linear for each of the six discs there. -/
def IsPointLabel (L : Fin 4 → ActedLine A) : ∀ {positive : Bool},
    (lineProduct (fun i => (L i).X) (!positive) ⟶ lineProduct (fun i => (L i).X) positive) → Prop
  | true, f => IsPositiveLabel L f
  | false, f => IsNegativeLabel L f

/-- The coupon at the point dual to a tetrahedron, with the label `f` of this point and the skeleta
of the six discs there. -/
def SkeletonCorners.draw : ∀ {positive : Bool}, SkeletonCorners positive x →
    (lineProduct (fun i => (L i).X) (!positive) ⟶ lineProduct (fun i => (L i).X) positive) →
    (lineProduct (fun i => (L i).colour (x i)) (!positive) ⟶
      lineProduct (fun i => (L i).colour (x i)) positive)
  | true, c, f => c.drawPositive θ β L f
  | false, c, f => c.drawNegative θ β L f

end Braided

section Triangulation

/-- In a positive tetrahedron `0 < 1 < 2 < 3` the way round the disc dual to the edge `ij` goes from
the face without the vertex `faceBefore i j` to the face without the vertex `faceBefore j i`: the
numbers `i, j, faceBefore i j, faceBefore j i` are an even permutation of `0, 1, 2, 3`. -/
def faceBefore : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 2, 3, 1], ![3, 1, 0, 2], ![1, 3, 2, 0], ![2, 0, 1, 3]]

variable {X Y : ClosedOrientedManifold 2} {W : BordismB X Y} {τ : OrderedTriangulation X}
  {τ' : OrderedTriangulation Y} {t : BordismTriangulation W τ τ'}

variable (t) in
/-- A **skeleton** of the disc dual to the edge `e` of the triangulation `t`, drawn beside the
boundary of the disc.

See more: cmrss-reshetikhin-turaev-tqfts p.16
Convention: up to isotopy; the lines are directed along the way round the disc, not by a local order (by graphical calculus this is the same); the point of the disc lies on one of them. -/
structure DiscSkeleton (e : t.toTriangulation.Simplex 1) where
  /-- The number of strands that cross the triangle `F` at the edge. -/
  strands (F : t.toTriangulation.Simplex 2) : ℕ
  /-- The skeleton near the point dual to a tetrahedron `s` at the edge. -/
  corner (s : t.toTriangulation.Simplex 3) (i j : Fin 4) (h : i < j) (he : s.edge i j h = e) :
    SkeletonCorner.Between (decide (t.sign s = 1)) (strands (s.face (faceBefore i j)))
      (strands (s.face (faceBefore j i)))

/-- The skeleton of a disc is one of those that ribbonise the foam dual to `t`: it leaves free a way
from the boundary of the disc to the centre, runs through the point of the disc once and has no ends
at the two ends of the bordism. -/
structure DiscSkeleton.IsAdmissible {e : t.toTriangulation.Simplex 1} (S : DiscSkeleton t e) :
    Prop where
  exists_strands_eq_zero : ∃ F : t.toTriangulation.Simplex 2, e.1 ⊆ F.1 ∧ S.strands F = 0
  exists_points_eq_one : ∃ s₀ : t.toTriangulation.Simplex 3, e.1 ⊆ s₀.1 ∧ ∀ s i j h he,
    (s = s₀ → (S.corner s i j h he).points = 1) ∧ (s ≠ s₀ → (S.corner s i j h he).points = 0)
  strands_eq_zero (F : t.toTriangulation.Simplex 2)
    (hF : (∃ s ∈ τ.toTriangulation.faces, s.image t.inVertex = F.1) ∨
      ∃ s ∈ τ'.toTriangulation.faces, s.image t.outVertex = F.1) : S.strands F = 0

/-- The edge that is left of the face without the vertex `i` of a tetrahedron without the `j`-th
vertex of this face. -/
def faceEdge (s : t.toTriangulation.Simplex 3) : Fin 4 → Fin 3 → t.toTriangulation.Simplex 1 :=
  let e (i j : Fin 4) (h : i < j := by decide) := s.edge i j h
  ![![e 2 3, e 1 3, e 1 2], ![e 2 3, e 0 3, e 0 2], ![e 1 3, e 0 3, e 0 1], ![e 1 2, e 0 2, e 0 1]]

/-- The skeleta of the discs near the point dual to a tetrahedron. -/
def skeletonCorners (S : ∀ e, DiscSkeleton t e) (s : t.toTriangulation.Simplex 3) :
    SkeletonCorners (decide (t.sign s = 1)) fun i j => (S (faceEdge s i j)).strands (s.face i) where
  at01 := (S _).corner s 0 1 (by decide) rfl
  at02 := (S _).corner s 0 2 (by decide) rfl
  at03 := (S _).corner s 0 3 (by decide) rfl
  at12 := (S _).corner s 1 2 (by decide) rfl
  at13 := (S _).corner s 1 3 (by decide) rfl
  at23 := (S _).corner s 2 3 (by decide) rfl

end Triangulation

section Ribbonisation

variable [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C]
  [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

namespace SpecialOrbifoldDatum

variable (D : SpecialOrbifoldDatum k θ)

/-- The line dual to a triangle `a < b < c`, with the label `M`: the disc dual to `ac` lies on its
left, those of `ab` and `bc` on its right, the latter in front. -/
def actedLine (M : D.LineLabel) : ActedLine D.A where
  X := M.1
  left := M.2.actLeft
  right front := bif front then actFactorSnd M.2.actRight else actFactorFst M.2.actRight

variable {R R' : DGGPR.DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}

open scoped Classical in
/-- The ribbon graph `G` in the bordism is the **ribbonisation** of the foam dual to the
triangulation `t` **by the skeleta** `S` of its discs.  The discs have the label `A`, with a point
`γ e` on the disc dual to `e`; `m F` and `a s` are the labels of the lines and of the other points.

By graphical calculus `G` is the following graph: the strands of the skeleta that cross a triangle
are parts of the line dual to it, and what is left of the skeleta is part of the coupons.

See more: cmrss-reshetikhin-turaev-tqfts p.17
Convention: up to graphical calculus; each disc has a point, through which its skeleton passes, as on p.19 of the source; for the empty 0-skeleta at the ends of the bordism. -/
def IsRibbonisationBy (t : BordismTriangulation W τ τ') (S : ∀ e, DiscSkeleton t e)
    (m : t.toTriangulation.Simplex 2 → D.LineLabel)
    (γ : t.toTriangulation.Simplex 1 → (D.A ⟶ D.A))
    (a : ∀ s : t.toTriangulation.Simplex 3,
      lineProduct (fun i => (m (s.face i)).1) (!decide (t.sign s = 1)) ⟶
        lineProduct (fun i => (m (s.face i)).1) (decide (t.sign s = 1)))
    (G : DGGPR.CobordismGraph (S := R) (S' := R') W) : Prop :=
  ∃ (G' : DGGPR.CobordismGraph (S := R) (S' := R') W)
    (line : Fin G'.diagram.graph.ribbons ≃ t.toTriangulation.Simplex 2)
    (point : Fin G'.diagram.graph.coupons ≃ t.toTriangulation.Simplex 3),
    IsAlongDual t G' line point ∧
    (∀ ρ, G'.diagram.colouring.ribbon ρ =
      (D.actedLine (m (line ρ))).colour fun j => (S ((line ρ).face j)).strands (line ρ)) ∧
    (∀ c, let s := point c
      Arrow.mk (G'.diagram.colouring.coupon c) = Arrow.mk ((skeletonCorners S s).draw θ
        (fun i j => if h : i < j then γ (s.edge i j h) else 𝟙 _)
        (fun i => D.actedLine (m (s.face i))) (a s))) ∧
    IsEqualInCalculus k θ ⟨W, G, 0⟩ ⟨W, G', 0⟩

end SpecialOrbifoldDatum

end Ribbonisation

end DefectTQFT

end
