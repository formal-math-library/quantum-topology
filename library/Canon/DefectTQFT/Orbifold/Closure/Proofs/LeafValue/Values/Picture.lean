/-
The picture of two layers round a region that the motions of the cube reach.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerRuns
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.RunPiece
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.BandCrossings
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.MiddleValue
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.LayerFigure.LayerExponents

/-!
# Two layers seen from the front

A diagram over the strands of a region, seen from the front below and above a middle slab, shows
there the runs of an outer and an inner layer: a birth on the right and one step for each strand,
and back the steps and a death.  A step is a band with the coupon of the crossing when the strand
is that of a triangle on the side of the layer, and a crossing of the two lines otherwise, the
upper layer passing before, the lower behind.  In the middle slab the sides of the layers are
straight lines.

## Main definitions

* `FurtherProofs.Orbifold.IsCrossingStep`, `IsBandStep`, `IsBirthStep`, `IsDeathStep`: a step.
* `FurtherProofs.Orbifold.IsRunBelow`, `IsRunAbove`: a run.
* `FurtherProofs.Orbifold.IsStraightMiddle`: the middle slab.
* `FurtherProofs.Orbifold.IsLayerPicture`: the whole picture.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonGraphB.Diagram
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum FieldTheoryResults.Orbifold
open DefectTQFT.FrobeniusNetwork (IsPiece)

universe w v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {A B : Boundary V}

/-- **A crossing step**: in a germ on the slab the letters `y`, `t` between the words `Lc` and `Rc`
change places once, `f` saying that the second is nearer the viewer. -/
def IsCrossingStep (E : Diagram A B) (p q : ℝ) (f : Bool) (Lc : List (V × Bool))
    (y t : V × Bool) (Rc : List (V × Bool)) : Prop :=
  ∃ (ι : Type) (G : Germ E p q ι) (l r : List ι) (i j : ι),
    G.IsRow p (l ++ ([i, j] ++ r)) ∧ G.IsRow q (l ++ ([j, i] ++ r)) ∧
      G.CrossOnce p q l i j r f ∧ (∀ k, (G.branch k).bottom < q ∧ p < (G.branch k).top) ∧
      G.leftWord ++ l.map G.letter = Lc ∧ r.map G.letter ++ G.rightWord = Rc ∧
      G.letter i = y ∧ G.letter j = t

/-- The legs that turn in a band of a step: none at an upward letter, those of one diagonal at a
downward one. -/
def stepBent (up σ : Bool) (k : Bool × Bool) : Bool :=
  !up && turnBent σ k

/-- **A coupon step**: the slab is a band with the coupon `g` on the line `T`, clear of the
windows. -/
def IsBandStep (E : Diagram A B) (W : Finset (ℝ × ℝ)) (p q : ℝ) (bent : Bool × Bool → Bool)
    (T : V) (Lc Rc : List (V × Bool)) (g : T ⊗ T ⟶ T ⊗ T) : Prop :=
  ∃ S : CrossingBand E p q bent, (∀ x ∈ Icc p q, ∀ w ∈ W, x ∉ Icc w.1 w.2) ∧
    (∀ k, S.colour k = T) ∧ S.leftWord = Lc ∧ S.rightWord = Rc ∧
      Arrow.mk g = Arrow.mk (E.colouring.coupon S.coupon)

/-- **A birth step**: in a germ on the slab the line `T` and its dual are born between the words
`Lc` and `Rc`. -/
def IsBirthStep (E : Diagram A B) (W : Finset (ℝ × ℝ)) (p q : ℝ) (T : V)
    (Lc Rc : List (V × Bool)) : Prop :=
  ∃ (ι : Type) (G : Germ E p q ι) (l r : List ι) (i j : ι) (c : ℝ),
    G.IsRow p (l ++ r) ∧ G.IsRow q (l ++ ([i, j] ++ r)) ∧ G.Joins p q i j c ∧
      (deriv (E.strand (G.branch i).ribbon) c).2.2 = 0 ∧
      (∀ k, (G.branch k).bottom < q ∧ p < (G.branch k).top) ∧
      (∀ x ∈ Icc p q, ∀ w ∈ W, x ∉ Icc w.1 w.2) ∧
      (∀ d, ∀ x ∈ unitSquare, (E.plaque d x).2.2 ∉ Icc p q) ∧
      G.leftWord ++ l.map G.letter = Lc ∧ r.map G.letter ++ G.rightWord = Rc ∧
      G.letter i = (T, true) ∧ G.letter j = (T, false)

/-- **A death step**: in a germ on the slab the line `T` and its dual die between the words `Lc`
and `Rc`. -/
def IsDeathStep (E : Diagram A B) (W : Finset (ℝ × ℝ)) (p q : ℝ) (T : V)
    (Lc Rc : List (V × Bool)) : Prop :=
  ∃ (ι : Type) (G : Germ E p q ι) (l r : List ι) (i j : ι) (c : ℝ),
    G.IsRow p (l ++ ([i, j] ++ r)) ∧ G.IsRow q (l ++ r) ∧ G.Joins p q i j c ∧
      (deriv (E.strand (G.branch i).ribbon) c).2.2 = 0 ∧
      (∀ k, (G.branch k).bottom < q ∧ p < (G.branch k).top) ∧
      (∀ x ∈ Icc p q, ∀ w ∈ W, x ∉ Icc w.1 w.2) ∧
      (∀ d, ∀ x ∈ unitSquare, (E.plaque d x).2.2 ∉ Icc p q) ∧
      G.leftWord ++ l.map G.letter = Lc ∧ r.map G.letter ++ G.rightWord = Rc ∧
      G.letter i = (T, true) ∧ G.letter j = (T, false)

variable [BraidedCategory V] {k : Type w} [Field k] [Preadditive V] [Linear k V]
  [MonoidalPreadditive V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}
  (D : SpecialOrbifoldDatum k θ) {g : ℕ} (sl : Fin g → V)

/-- Whether the layer `i` has a coupon at a strand: that of a triangle on its side. -/
def IsCouponStrand (i : Fin 2) (x : RegionStrand g) : Prop :=
  ∃ t : RegionIndex g, x = .inl t ∧ regionAbove t = decide (i = 1)

/-- **The run of the layer `i` below the block**, between the words `pre` and `post`: `s n` is the
level over the birth and the step of the strand `n` lies between `s (n + 1)` and `s n`. -/
structure IsRunBelow (E : Diagram A B) (i : Fin 2) (a b : ℝ) (W : Finset (ℝ × ℝ)) (s : ℕ → ℝ)
    (pre post : List (V × Bool)) : Prop where
  slab : IsFrontSlab E a b W
  top : s 0 = b
  bottom : a < s (regionOrder g).length
  levels : ∀ n < (regionOrder g).length, s (n + 1) < s n
  clear : ∀ n, 0 < n → n ≤ (regionOrder g).length → ∀ w ∈ W, s n ∉ Icc w.1 w.2
  birth : IsBirthStep E W a (s (regionOrder g).length) D.T
    (pre ++ (regionOrder g).map (regionFactor D.T sl)) post
  coupon : ∀ n (hn : n < (regionOrder g).length) (t : RegionIndex g),
    (regionOrder g)[n] = .inl t → regionAbove t = decide (i = 1) →
      IsBandStep E W (s (n + 1)) (s n) (stepBent (regionFactor D.T sl (.inl t)).2 true) D.T
        (pre ++ ((regionOrder g).take n).map (regionFactor D.T sl))
        (((regionOrder g).drop (n + 1)).map (regionFactor D.T sl) ++ ([(D.T, false)] ++ post))
        (datumCoupon D (layerPositive t false) (layerExponent t false))
  crossing : ∀ n (hn : n < (regionOrder g).length), ¬ IsCouponStrand i (regionOrder g)[n] →
    IsCrossingStep E (s (n + 1)) (s n) (decide (i = 1))
      (pre ++ ((regionOrder g).take n).map (regionFactor D.T sl))
      (regionFactor D.T sl (regionOrder g)[n]) (D.T, true)
      (((regionOrder g).drop (n + 1)).map (regionFactor D.T sl) ++ ([(D.T, false)] ++ post))

/-- **The run of the layer `i` above the block**, between the words `pre` and `post`: the step of
the strand `n` lies between `s n` and `s (n + 1)` and the death is over the last level. -/
structure IsRunAbove (E : Diagram A B) (i : Fin 2) (a b : ℝ) (W : Finset (ℝ × ℝ)) (s : ℕ → ℝ)
    (pre post : List (V × Bool)) : Prop where
  slab : IsFrontSlab E a b W
  bottom : s 0 = a
  top : s (regionOrder g).length < b
  levels : ∀ n < (regionOrder g).length, s n < s (n + 1)
  clear : ∀ n, 0 < n → n ≤ (regionOrder g).length → ∀ w ∈ W, s n ∉ Icc w.1 w.2
  death : IsDeathStep E W (s (regionOrder g).length) b D.T
    (pre ++ (regionOrder g).map (regionFactor D.T sl)) post
  coupon : ∀ n (hn : n < (regionOrder g).length) (t : RegionIndex g),
    (regionOrder g)[n] = .inl t → regionAbove t = decide (i = 1) →
      IsBandStep E W (s n) (s (n + 1)) (stepBent (regionFactor D.T sl (.inl t)).2 false) D.T
        (pre ++ ((regionOrder g).take n).map (regionFactor D.T sl))
        (((regionOrder g).drop (n + 1)).map (regionFactor D.T sl) ++ ([(D.T, false)] ++ post))
        (datumCoupon D (layerPositive t true) (layerExponent t true))
  crossing : ∀ n (hn : n < (regionOrder g).length), ¬ IsCouponStrand i (regionOrder g)[n] →
    IsCrossingStep E (s n) (s (n + 1)) (decide (i ≠ 1))
      (pre ++ ((regionOrder g).take n).map (regionFactor D.T sl))
      (D.T, true) (regionFactor D.T sl (regionOrder g)[n])
      (((regionOrder g).drop (n + 1)).map (regionFactor D.T sl) ++ ([(D.T, false)] ++ post))

/-- **The slab between the layers**: every piece of it has straight lines outside a strip, two
lines of `T` on the left and two of its dual on the right, and its coupons inside. -/
def IsStraightMiddle (E : Diagram A B) (a b : ℝ) (X Y : Boundary V) : Prop :=
  ∃ (L R : Boundary V) (lo hi : ℝ), 0 < lo ∧ lo < hi ∧ hi < 1 ∧
    L.colWord = [(D.T, true), (D.T, true)] ∧ R.colWord = [(D.T, false), (D.T, false)] ∧
    (∀ x ∈ X.pts, x.1.2 ≠ lo ∧ x.1.2 ≠ hi) ∧ (∀ x ∈ Y.pts, x.1.2 ≠ lo ∧ x.1.2 ≠ hi) ∧
    L.pts = X.pts ∩ {x | x.1.2 < lo} ∧ L.pts = Y.pts ∩ {x | x.1.2 < lo} ∧
    R.pts = X.pts ∩ {x | hi < x.1.2} ∧ R.pts = Y.pts ∩ {x | hi < x.1.2} ∧
    ∀ P : Diagram X Y, IsPiece P E a b →
      {z ∈ P.figure.1 | z.1.2.1 ∉ Ioo lo hi} = (L.cylinder ⊔ R.cylinder).1 ∧
        ∀ w ∈ P.figure.2, ∀ q, (w.1 q).2.1 ∈ Ioo lo hi

/-- **Two layers seen from the front**, the layer `i` outside: four cuts with the words of the
rows, the runs in the slabs below and above and straight sides in the middle. -/
structure IsLayerPicture (E : Diagram A B) (i : Fin 2) (z : Fin 4 → ℝ) (X : Fin 4 → Boundary V) :
    Prop where
  mono : StrictMono z
  pos : 0 < z 0
  lt_one : z 3 < 1
  centred : ∀ p, (X p).IsCentred
  cut : ∀ p, E.toSurface.IsCut (z p) ∧ (X p).toSurface.IsSection E.toSurface.figure (z p)
  outer_word : ∀ p : Fin 4, p = 0 ∨ p = 3 → (X p).colWord =
    [(D.T, true)] ++ ((regionOrder g).map (regionFactor D.T sl) ++ [(D.T, false)])
  inner_word : ∀ p : Fin 4, p = 1 ∨ p = 2 → (X p).colWord =
    [(D.T, true)] ++ (([(D.T, true)] ++
      ((regionOrder g).map (regionFactor D.T sl) ++ [(D.T, false)])) ++ [(D.T, false)])
  outer_below : ∃ W s, IsRunBelow D sl E i 0 (z 0) W s [] []
  inner_below : ∃ W s, IsRunBelow D sl E i.rev (z 0) (z 1) W s [(D.T, true)] [(D.T, false)]
  middle : IsStraightMiddle D E (z 1) (z 2) (X 1) (X 2)
  inner_above : ∃ W s, IsRunAbove D sl E i.rev (z 2) (z 3) W s [(D.T, true)] [(D.T, false)]
  outer_above : ∃ W s, IsRunAbove D sl E i (z 3) 1 W s [] []

end FurtherProofs.Orbifold

end
