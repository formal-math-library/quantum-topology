import Canon.Khovanov.ArcAlgebra.Contraction
import Canon.Khovanov.Basic
import Canon.Lemmas.Khovanov.ArcAlgebra.ContractionLaws
import Canon.Lemmas.Tangle.ExampleCodes

/-!
# Tests for the contraction and saddle maps

For two points the arc algebra is `A`, for four points the products of the pictures come out, the
multiplication adds the degrees and has the unit, and the saddle at a crossing is the
multiplication or the comultiplication of `A`, of degree one.
-/

namespace KhovanovArc.ContractionSanity

open TangleB

/-- The bilinear map of a three-index matrix has that matrix. -/
theorem bilinearOfCoeff_single {P Q R : Type} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (κ : P → Q → R → ℤ) (p : P) (q : Q) (r : R) :
    bilinearOfCoeff κ (Pi.single p 1) (Pi.single q 1) r = κ p q r := by
  simp [bilinearOfCoeff, Pi.single_apply]

/-- The matching of two points. -/
abbrev cupMatching : Matching 1 :=
  ⟨Sum.elim (fun i => i.elim0) ![Sum.inr 1, Sum.inr 0], by decide⟩

/-- The matching of four points by two arcs side by side. -/
abbrev sideMatching : Matching 2 :=
  ⟨Sum.elim (fun i => i.elim0) ![Sum.inr 1, Sum.inr 0, Sum.inr 3, Sum.inr 2], by decide⟩

/-- The matching of four points by two nested arcs. -/
abbrev nestMatching : Matching 2 :=
  ⟨Sum.elim (fun i => i.elim0) ![Sum.inr 3, Sum.inr 2, Sum.inr 1, Sum.inr 0], by decide⟩

/-- The basis vector of `H¹` with the label `x`. -/
abbrev gen (x : Bool) : Generator (vertical 1) (verticalState 1) :=
  ⟨(cupMatching, cupMatching), fun _ => x⟩

/-- `H¹` has the basis `1`, `X` in the degrees `0`, `2`. -/
theorem generator_one :
    Fintype.card (Generator (vertical 1) (verticalState 1)) = 2 ∧
      (gen false).degree = 0 ∧ (gen true).degree = 2 := by
  decide +kernel

/-- `H¹ = A`: its product is the product of `A`, from either side. -/
theorem mul_one_strand : ∀ a b c : Bool,
    leftMul (vertical 1) (verticalState 1) (Pi.single (gen a) 1) (Pi.single (gen b) 1) (gen c) =
        KhovanovB.mulCoeff a b c ∧
      rightMul (vertical 1) (verticalState 1) (Pi.single (gen a) 1) (Pi.single (gen b) 1) (gen c) =
        KhovanovB.mulCoeff a b c := by
  intro a b c
  simp only [leftMul, rightMul, bilinearOfCoeff_single]
  revert a b c
  decide +kernel

/-- The basis vector of the summand of `a` and `c` of `H²` with the label `x` on all circles. -/
abbrev gen₂ (a c : Matching 2) (x : Bool) : Generator (vertical 2) (verticalState 2) :=
  ⟨(a, c), fun _ => x⟩

/-- The degrees of `H²`: the summand of two different matchings has `1` and `X` in degrees `1`
and `3`, that of a matching with itself the degrees `0`, `2`, `4`. -/
theorem degree_two_strands :
    Fintype.card (Generator (vertical 2) (verticalState 2)) = 12 ∧
      (gen₂ sideMatching nestMatching false).degree = 1 ∧
      (gen₂ sideMatching nestMatching true).degree = 3 ∧
      (gen₂ sideMatching sideMatching false).degree = 0 ∧
      (gen₂ sideMatching sideMatching true).degree = 4 := by
  decide +kernel

/-- The circle of the left arc. -/
abbrev sideLeft : Circle (vertical 2) (verticalState 2) sideMatching sideMatching :=
  Quotient.mk _ (Sum.inl (Sum.inr (Sum.inl 0)))

/-- The basis vector of the summand of side by side arcs with themselves with the label `x` on the
circle of the left arc and `y` on the other. -/
abbrev sideGen (x y : Bool) : Generator (vertical 2) (verticalState 2) :=
  ⟨(sideMatching, sideMatching), fun C : Circle (vertical 2) (verticalState 2) sideMatching
      sideMatching =>
    if C = sideLeft then x else y⟩

/-- The product of the summands of the pairs (side, nested) and (nested, side) of `H²` merges the
two circles and splits the result: `1 ⊗ 1` goes to `1 ⊗ X + X ⊗ 1`, `1 ⊗ X` to `X ⊗ X`, `X ⊗ X`
to `0`. -/
theorem mul_two_strands : ∀ a b x y : Bool,
    leftMul (vertical 2) (verticalState 2) (Pi.single (gen₂ nestMatching sideMatching a) 1)
        (Pi.single (gen₂ sideMatching nestMatching b) 1) (sideGen x y) =
      ∑ c : Bool, KhovanovB.mulCoeff a b c * KhovanovB.comulCoeff c x y := by
  intro a b x y
  refine (bilinearOfCoeff_single _ _ _ _).trans ?_
  revert a b x y
  decide +kernel

/-- A product is zero when the middle matchings differ. -/
theorem mul_orthogonal (a b : Bool) :
    leftMul (vertical 2) (verticalState 2) (Pi.single (gen₂ sideMatching nestMatching a) 1)
        (Pi.single ⟨(sideMatching, nestMatching), fun _ => b⟩ 1) = 0 ∧
      rightMul (vertical 2) (verticalState 2)
        (Pi.single (gen₂ sideMatching nestMatching b) 1)
        (Pi.single ⟨(sideMatching, nestMatching), fun _ => a⟩ 1) = 0 := by
  constructor <;> funext w <;> refine (bilinearOfCoeff_single _ _ _ _).trans ?_ <;>
    revert a b w <;> decide +kernel

/-- The two contractions of vertical strands are one product. -/
theorem left_eq_right : ∀ h v w : Generator (vertical 2) (verticalState 2),
    leftMul (vertical 2) (verticalState 2) (Pi.single h 1) (Pi.single v 1) w =
      rightMul (vertical 2) (verticalState 2) (Pi.single h 1) (Pi.single v 1) w := by
  simp only [leftMul, rightMul, bilinearOfCoeff_single]
  decide +kernel

/-- The product of `H²` adds the degrees. -/
theorem degree_mul : ∀ h v w : Generator (vertical 2) (verticalState 2),
    leftCoeff (vertical 2) (verticalState 2) h v w ≠ 0 → w.degree = h.degree + v.degree := by
  decide +kernel

/-- The circle of the outer one of two nested arcs. -/
abbrev nestOuter : Circle (vertical 2) (verticalState 2) nestMatching nestMatching :=
  Quotient.mk _ (Sum.inl (Sum.inr (Sum.inl 0)))

/-- The basis vector of the summand of nested arcs with themselves with the label `x` on the
circle of the outer arc and `y` on the other. -/
abbrev nestGen (x y : Bool) : Generator (vertical 2) (verticalState 2) :=
  ⟨(nestMatching, nestMatching), fun C : Circle (vertical 2) (verticalState 2) nestMatching
      nestMatching => if C = nestOuter then x else y⟩

/-- The product of `H²` is associative on the summands (side, nested), (nested, side), (side,
nested): both bracketings are summed over the basis of the summand where the inner product
lies. -/
theorem mul_assoc_two_strands : ∀ a b c d : Bool,
    ∑ p : Bool, ∑ q : Bool,
        leftCoeff (vertical 2) (verticalState 2) (gen₂ sideMatching nestMatching a)
            (gen₂ nestMatching sideMatching b) (nestGen p q) *
          leftCoeff (vertical 2) (verticalState 2) (nestGen p q)
            (gen₂ sideMatching nestMatching c) (gen₂ sideMatching nestMatching d) =
      ∑ p : Bool, ∑ q : Bool,
        leftCoeff (vertical 2) (verticalState 2) (gen₂ nestMatching sideMatching b)
            (gen₂ sideMatching nestMatching c) (sideGen p q) *
          leftCoeff (vertical 2) (verticalState 2) (gen₂ sideMatching nestMatching a)
            (sideGen p q) (gen₂ sideMatching nestMatching d) := by
  decide +kernel

/-- The vector `unitVector 2` is a unit of `H²` on both sides. -/
theorem unit_two_strands : ∀ v w : Generator (vertical 2) (verticalState 2),
    (∑ h, unitVector 2 h * leftCoeff (vertical 2) (verticalState 2) h v w) =
        (if v = w then 1 else 0) ∧
      (∑ h, rightCoeff (vertical 2) (verticalState 2) v h w * unitVector 2 h) =
        (if v = w then 1 else 0) := by
  decide +kernel

/-- Six points joined in the pairs `03`, `12`, `45`. -/
abbrev sixLow : Matching 3 :=
  ⟨Sum.elim (fun i => i.elim0) fun j => Sum.inr (![3, 2, 1, 0, 5, 4] j), by decide⟩

/-- Six points joined in the pairs `01`, `25`, `34`. -/
abbrev sixMid : Matching 3 :=
  ⟨Sum.elim (fun i => i.elim0) fun j => Sum.inr (![1, 0, 5, 4, 3, 2] j), by decide⟩

/-- Six points joined in the pairs `05`, `14`, `23`. -/
abbrev sixHigh : Matching 3 :=
  ⟨Sum.elim (fun i => i.elim0) fun j => Sum.inr (![5, 4, 3, 2, 1, 0] j), by decide⟩

/-- The basis vector of the summand of `a` and `c` of `H³` with the label `x` on all circles. -/
abbrev gen₃ (a c : Matching 3) (x : Bool) : Generator (vertical 3) (verticalState 3) :=
  ⟨(a, c), fun _ => x⟩

/-- Three matchings of six points that pairwise close to one circle: the surface of their product
has genus one, so `1 · 1 = 2 X` and there is no `1` in it, from either side. -/
theorem mul_genus_one :
    (leftMul (vertical 3) (verticalState 3) (Pi.single (gen₃ sixMid sixHigh false) 1)
        (Pi.single (gen₃ sixLow sixMid false) 1) (gen₃ sixLow sixHigh true) = 2 ∧
      leftMul (vertical 3) (verticalState 3) (Pi.single (gen₃ sixMid sixHigh false) 1)
        (Pi.single (gen₃ sixLow sixMid false) 1) (gen₃ sixLow sixHigh false) = 0) ∧
    (rightMul (vertical 3) (verticalState 3) (Pi.single (gen₃ sixMid sixHigh false) 1)
        (Pi.single (gen₃ sixLow sixMid false) 1) (gen₃ sixLow sixHigh true) = 2 ∧
      rightMul (vertical 3) (verticalState 3) (Pi.single (gen₃ sixMid sixHigh false) 1)
        (Pi.single (gen₃ sixLow sixMid false) 1) (gen₃ sixLow sixHigh false) = 0) := by
  simp only [leftMul, rightMul, bilinearOfCoeff_single]
  decide +kernel

/-- One crossing as a `(1, 1)`-tangle. -/
abbrev crossingCode (ov : Bool) : PD (2 * 1) (2 * 1) :=
  PD.Example.crossing ov

/-- The circle at the bottom line of the closure of a resolution of a crossing. -/
abbrev bottomCircle (ov t : Bool) : Circle (crossingCode ov) (fun _ => t) cupMatching cupMatching :=
  Quotient.mk _ (Sum.inl (Sum.inr (Sum.inl 0)))

/-- The basis vector with the label `x` on the circle at the bottom line and `y` on the other
circles of the closure of a resolution of a crossing. -/
abbrev crossingGen (ov t x y : Bool) : Generator (crossingCode ov) (fun _ => t) :=
  ⟨(cupMatching, cupMatching), fun C : Circle (crossingCode ov) (fun _ => t) cupMatching
      cupMatching =>
    if C = bottomCircle ov t then x else y⟩

/-- `H¹` acts on both sides of the horizontal resolution of a crossing by multiplying the label of
the circle at the top, or at the bottom, line. -/
theorem act_crossing : ∀ h x y x' y' : Bool,
    leftMul (crossingCode true) (fun _ => true) (Pi.single (gen h) 1)
          (Pi.single (crossingGen true true x y) 1) (crossingGen true true x' y') =
        (if x' = x then KhovanovB.mulCoeff h y y' else 0) ∧
      rightMul (crossingCode true) (fun _ => true) (Pi.single (crossingGen true true x y) 1)
          (Pi.single (gen h) 1) (crossingGen true true x' y') =
        (if y' = y then KhovanovB.mulCoeff x h x' else 0) := by
  intro h x y x' y'
  simp only [leftMul, rightMul, bilinearOfCoeff_single]
  revert h x y x' y'
  decide +kernel

/-- The saddle at a crossing from one circle to two is the comultiplication. -/
theorem saddle_split : ∀ a x y : Bool,
    saddleMap (crossingCode true) (fun _ => false) (fun _ => true) 0
        (Pi.single (crossingGen true false a a) 1) (crossingGen true true x y) =
      KhovanovB.comulCoeff a x y := by
  intro a x y
  rw [saddleMap, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
  revert a x y
  decide +kernel

/-- The saddle at a crossing from two circles to one is the multiplication. -/
theorem saddle_merge : ∀ x y c : Bool,
    saddleMap (crossingCode false) (fun _ => false) (fun _ => true) 0
        (Pi.single (crossingGen false false x y) 1) (crossingGen false true c c) =
      KhovanovB.mulCoeff x y c := by
  intro x y c
  rw [saddleMap, Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
  revert x y c
  decide +kernel

/-- The surface that contracts the only arc at a line has one saddle, on the component of that
line. -/
theorem saddles_on_line :
    topSaddles (vertical 1)
        (closing (vertical 1) (verticalState 1) cupMatching cupMatching)
        (closing (vertical 1) (verticalState 1) cupMatching cupMatching)
        (Quotient.mk _ (Sum.inl (Sum.inr (Sum.inr 0)))) = 1 ∧
      bottomSaddles (vertical 1)
        (closing (vertical 1) (verticalState 1) cupMatching cupMatching)
        (closing (vertical 1) (verticalState 1) cupMatching cupMatching)
        (Quotient.mk _ (Sum.inl (Sum.inr (Sum.inl 0)))) = 1 := by
  decide +kernel

/-- Before the shift the saddle from the `0`- to the `1`-resolution has degree one. -/
theorem degree_saddle : ∀ (ov : Bool) (v : Generator (crossingCode ov) fun _ => false)
    (w : Generator (crossingCode ov) fun _ => true),
    saddleCoeff (crossingCode ov) _ _ 0 v w ≠ 0 → w.degree = v.degree + 1 := by
  decide +kernel

/-- A cup: an arc with both ends on the top line. -/
def cup : PD (2 * 0) (2 * 1) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0)
    (Sum.elim (fun i => i.elim0) fun j => Sum.inr (Sum.inr (Fin.rev j)))
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0

/-- A cap: an arc with both ends on the bottom line. -/
def cap : PD (2 * 1) (2 * 0) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0)
    (Sum.elim (fun j => Sum.inr (Sum.inl (Fin.rev j))) fun i => i.elim0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0

/-- The shift is by the number of pairs of bottom end points: the cup has the degrees `-1` and
`1`, the cap the degrees `0` and `2`. -/
theorem degree_cup_cap :
    (Finset.univ.image fun v : Generator cup (fun k => k.elim0) => v.degree) = {-1, 1} ∧
      (Finset.univ.image fun v : Generator cap (fun k => k.elim0) => v.degree) = {0, 2} := by
  decide +kernel

/-! ### The laws -/

/-- The contractions are associative and commute with each other: `F(D(s))` is a bimodule. -/
theorem bimodule_laws {n m : ℕ} (D : PD (2 * n) (2 * m)) (s : D.State)
    (x y : Generator (vertical m) (verticalState m) → ℤ) (v : Generator D s → ℤ)
    (p q : Generator (vertical n) (verticalState n) → ℤ) :
    leftMul D s x (leftMul D s y v) =
        leftMul D s (leftMul (vertical m) (verticalState m) x y) v ∧
      rightMul D s (rightMul D s v p) q =
        rightMul D s v (leftMul (vertical n) (verticalState n) p q) ∧
      leftMul D s x (rightMul D s v p) = rightMul D s (leftMul D s x v) p :=
  ⟨leftMul_leftMul D s x y v, rightMul_rightMul D s v p q, leftMul_rightMul D s x v p⟩

/-- The sum of the `1` of the summands of a matching with itself acts as the identity on both
sides. -/
theorem units_act {n m : ℕ} (D : PD (2 * n) (2 * m)) (s : D.State) (v : Generator D s → ℤ) :
    leftMul D s (unitVector m) v = v ∧ rightMul D s v (unitVector n) = v :=
  ⟨leftMul_unitVector D s v, rightMul_unitVector D s v⟩

/-- Both contractions have degree zero. -/
theorem degree_zero {n m : ℕ} (D : PD (2 * n) (2 * m)) (s : D.State)
    (h : Generator (vertical m) (verticalState m)) (g : Generator (vertical n) (verticalState n))
    (v w : Generator D s) :
    (leftMul D s (Pi.single h 1) (Pi.single v 1) w ≠ 0 → w.degree = h.degree + v.degree) ∧
      (rightMul D s (Pi.single v 1) (Pi.single g 1) w ≠ 0 → w.degree = v.degree + g.degree) := by
  simp only [leftMul, rightMul, bilinearOfCoeff_single]
  exact ⟨fun e => degree_of_leftCoeff_ne_zero D s e, fun e => degree_of_rightCoeff_ne_zero D s e⟩

/-- A saddle has degree one and commutes with both contractions. -/
theorem saddle_laws {n m : ℕ} (D : PD (2 * n) (2 * m)) (s : D.State) {k : D.Crossing}
    (hk : s k = false) (x : Generator (vertical m) (verticalState m) → ℤ)
    (v : Generator D s → ℤ) (y : Generator (vertical n) (verticalState n) → ℤ) :
    saddleMap D s (Function.update s k true) k (leftMul D s x v) =
        leftMul D (Function.update s k true) x (saddleMap D s (Function.update s k true) k v) ∧
      saddleMap D s (Function.update s k true) k (rightMul D s v y) =
        rightMul D (Function.update s k true) (saddleMap D s (Function.update s k true) k v) y ∧
      ∀ (g : Generator D s) (w : Generator D (Function.update s k true)),
        saddleMap D s (Function.update s k true) k (Pi.single g 1) w ≠ 0 →
          w.degree = g.degree + 1 :=
  ⟨saddleMap_leftMul D s hk x v, saddleMap_rightMul D s hk v y, fun g w e =>
    degree_of_saddleCoeff_ne_zero D s hk (by
      rwa [saddleMap_apply, Matrix.single_one_vecMul] at e)⟩

/-- Two saddles at different crossings commute. -/
theorem saddle_comm {n m : ℕ} (D : PD (2 * n) (2 * m)) (s : D.State) {k l : D.Crossing}
    (hk : s k = false) (hl : s l = false) (hkl : k ≠ l) (v : Generator D s → ℤ) :
    saddleMap D (Function.update s k true) (Function.update (Function.update s k true) l true) l
        (saddleMap D s (Function.update s k true) k v) =
      saddleMap D (Function.update s l true) (Function.update (Function.update s k true) l true) k
        (saddleMap D s (Function.update s l true) l v) :=
  saddleMap_comm D s hk hl hkl v

end KhovanovArc.ContractionSanity
