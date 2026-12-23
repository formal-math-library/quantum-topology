import Canon.FoamCategories.CrossingWeb
import Canon.FoamCategories.LinkDiagram
import Canon.Lemmas.FoamCategories.ColouredKR.CrossingDifferential
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Coloured Khovanov–Rozansky homology through matrix factorizations

The homology that Wu and Yonezawa attach to a coloured link diagram.  Every point between two
layers of a diagram is a mark.  A straight strand, a cup and a cap give the factorization of an
arc between two marks, a crossing Wu's complex of factorizations over the ring of its four marks.
The tensor product over the ring of all marks is a complex of factorizations of the potential
`0`; the homology of the factorizations makes it a complex of graded vector spaces, whose
homology is the coloured homology.

## Main definitions

* `FoamCat.colouredKRHomology`: the coloured Khovanov–Rozansky homology of a coloured diagram.
-/

open MvPolynomial

namespace FoamCat

namespace ColouredKR

/-- The homomorphism of the ring of the boundary of a web to that of the points `P` at which the
boundary segments sit. -/
noncomputable def boundaryAt (k : Type) [CommRing k] {B P : Type} {col : B → ℕ} {colP : P → ℕ}
    (φ : B → P) (hφ : ∀ b, colP (φ b) = col b) :
    MvPolynomial (Σ b, Fin (col b)) k →ₐ[k] MvPolynomial (Σ p, Fin (colP p)) k :=
  rename fun v => ⟨φ v.1, Fin.cast (hφ v.1).symm v.2⟩

/-- A tensor factor of the complex of a diagram over the ring of the variables `σ`: a basis and,
for each of its elements, the parity, the homological and the quantum degree, and its images under
the differential of the factorizations and under that of the complex. -/
abbrev Factor (k σ : Type) [CommRing k] : Type 1 :=
  Σ Gen : Type,
    Gen → (ZMod 2 × ℤ × ℤ) × (Gen →₀ MvPolynomial σ k) × (Gen →₀ MvPolynomial σ k)

namespace Factor

variable {k σ : Type} [CommRing k] (F : Factor k σ)

/-- The basis of a factor. -/
abbrev Gen : Type :=
  F.1

/-- The parity of a basis element. -/
def parity (g : F.Gen) : ZMod 2 :=
  (F.2 g).1.1

/-- The homological degree of a basis element. -/
def homDegree (g : F.Gen) : ℤ :=
  (F.2 g).1.2.1

/-- The quantum degree of a basis element. -/
def qDegree (g : F.Gen) : ℤ :=
  (F.2 g).1.2.2

/-- The differential of the factorizations on the basis. -/
noncomputable def d (g : F.Gen) : F.Gen →₀ MvPolynomial σ k :=
  (F.2 g).2.1

/-- The differential of the complex on the basis. -/
noncomputable def δ (g : F.Gen) : F.Gen →₀ MvPolynomial σ k :=
  (F.2 g).2.2

end Factor

variable {k : Type} [CommRing k] {B P : Type} {col : B → ℕ} {colP : P → ℕ}

/-- An element of the factorization of a web as a combination, over the ring of the points, of
the basis `xᵘ e_S`, `xᵘ` the monomials in the variables of the inner segments. -/
noncomputable def expand (W : MarkedWeb B col) (φ : B → P) (hφ : ∀ b, colP (φ b) = col b)
    (x : W.Space k) :
    (Finset (Fin W.numRows) × (W.InnerVar →₀ ℕ)) →₀ MvPolynomial (Σ p, Fin (colP p)) k :=
  x.sum fun S p =>
    ((W.innerCoeff k p).mapRange (boundaryAt k φ hφ) (map_zero _)).mapDomain (Prod.mk S)

/-- The basis element `xᵘ e_S` in the factorization of a web. -/
noncomputable def basisElement (k : Type) [CommRing k] (W : MarkedWeb B col)
    (g : Finset (Fin W.numRows) × (W.InnerVar →₀ ℕ)) : W.Space k :=
  Finsupp.single g.1 (W.innerMonomial k g.2)

/-- The degree of the basis element `xᵘ e_S`. -/
noncomputable def basisDegree (W : MarkedWeb B col) (N : ℕ)
    (g : Finset (Fin W.numRows) × (W.InnerVar →₀ ℕ)) : ℤ :=
  W.genDegree N g.1 + Finsupp.weight MarkedWeb.varDegree g.2

/-- The factor of a web without crossings, in homological degree `0`. -/
noncomputable def Factor.ofWeb (k : Type) [CommRing k] (N : ℕ) (W : MarkedWeb B col) (φ : B → P)
    (hφ : ∀ b, colP (φ b) = col b) : Factor k (Σ p, Fin (colP p)) :=
  ⟨Finset (Fin W.numRows) × (W.InnerVar →₀ ℕ), fun g =>
    (((g.1.card : ZMod 2), 0, basisDegree W N g),
      expand W φ hφ (W.differential k N (basisElement k W g)), 0)⟩

/-- The colour that enters the normalisation of a crossing: the common colour of the two strands
if they have the same, and `0` otherwise. -/
def commonColour (a b : ℕ) : ℕ :=
  if a = b then a else 0

/-- The sign `1` of a positive and `-1` of a negative crossing. -/
def signOf (positive : Bool) : ℤ :=
  if positive then 1 else -1

/-- The factor of a crossing: Wu's complex of the webs `Γ_t`, normalised.  At a positive crossing
`Γ_t` has the homological degree `b - t` and the shift `-(b - t)`, at a negative one the
negatives; for two equal colours `a` both are then moved by `-a` and `a (N + 1 - a)` at a positive
and by `a` and `-a (N + 1 - a)` at a negative crossing, and the parity by `a`. -/
noncomputable def Factor.ofCrossing (N a b : ℕ) (positive : Bool)
    (χ : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k)
    (φ : Fin 4 → P) (hφ : ∀ i, colP (φ i) = cornerColour a b i) :
    Factor k (Σ p, Fin (colP p)) :=
  ⟨Σ t : CrossingState a b,
      Finset (Fin (crossingWeb a b t).numRows) × ((crossingWeb a b t).InnerVar →₀ ℕ),
    fun g =>
      (((g.2.1.card : ZMod 2) + commonColour a b,
          signOf positive * ((b : ℤ) - g.1.1 - commonColour a b),
          basisDegree (crossingWeb a b g.1) N g.2 + signOf positive *
            ((commonColour a b : ℤ) * (N + 1 - commonColour a b) - ((b : ℤ) - g.1.1))),
        (expand (crossingWeb a b g.1) φ hφ ((crossingWeb a b g.1).differential k N
          (basisElement k (crossingWeb a b g.1) g.2))).mapDomain (Sigma.mk g.1),
        ∑ t', if CrossingStep positive g.1 t' then
          (expand (crossingWeb a b t') φ hφ
            (χ g.1 t' (basisElement k (crossingWeb a b g.1) g.2))).mapDomain (Sigma.mk t')
        else 0)⟩

variable {σ : Type} {m : ℕ} (F : Fin m → Factor k σ)

/-- The sum of the parities of the factors before the `i`-th. -/
def parityBefore (g : ∀ i, (F i).Gen) (i : Fin m) : ℤ :=
  ∑ j ∈ Finset.univ.filter (· < i), ((F j).parity (g j)).val

/-- The sum of the homological degrees of the factors before the `i`-th. -/
def homDegreeBefore (g : ∀ i, (F i).Gen) (i : Fin m) : ℤ :=
  ∑ j ∈ Finset.univ.filter (· < i), (F j).homDegree (g j)

/-- The module of the tensor product of the factors. -/
abbrev Total : Type :=
  (∀ i, (F i).Gen) →₀ MvPolynomial σ k

/-- The differential of the tensor product of the factorizations. -/
noncomputable def totalD : Total F →ₗ[MvPolynomial σ k] Total F :=
  Finsupp.linearCombination (MvPolynomial σ k) fun g =>
    ∑ i, ((parityBefore F g i).negOnePow : ℤ) •
      ((F i).d (g i)).mapDomain (Function.update g i)

/-- The differential of the tensor product of the complexes. -/
noncomputable def totalDelta : Total F →ₗ[MvPolynomial σ k] Total F :=
  Finsupp.linearCombination (MvPolynomial σ k) fun g =>
    ∑ i, ((homDegreeBefore F g i).negOnePow : ℤ) •
      ((F i).δ (g i)).mapDomain (Function.update g i)

/-- The elements of parity `ε`, homological degree `i` and quantum degree `j` of the tensor
product, the variable `v` having degree `wt v`. -/
noncomputable def totalPiece (wt : σ → ℤ) (ε : ZMod 2) (i j : ℤ) : Submodule k (Total F) where
  carrier := {x | ∀ g,
    (¬(∑ l, (F l).parity (g l) = ε ∧ ∑ l, (F l).homDegree (g l) = i) → x g = 0) ∧
      IsWeightedHomogeneous wt (x g) (j - ∑ l, (F l).qDegree (g l))}
  add_mem' {x y} hx hy g :=
    ⟨fun h => by simp [(hx g).1 h, (hy g).1 h], by simpa using (hx g).2.add (hy g).2⟩
  zero_mem' g := ⟨fun _ => rfl, by simpa using isWeightedHomogeneous_zero k wt _⟩
  smul_mem' c x hx g := by
    refine ⟨fun h => by simp [(hx g).1 h], ?_⟩
    rw [Finsupp.smul_apply]
    exact (weightedHomogeneousSubmodule k wt _).smul_mem c (hx g).2

/-- The cocycles in parity `ε` and degrees `(i, j)`: the `d`-cycles that `δ` takes to
`d`-boundaries. -/
noncomputable def cocycles (wt : σ → ℤ) (ε : ZMod 2) (i j : ℤ) : Submodule k (Total F) :=
  totalPiece F wt ε i j ⊓ LinearMap.ker ((totalD F).restrictScalars k) ⊓
    (LinearMap.range ((totalD F).restrictScalars k)).comap ((totalDelta F).restrictScalars k)

/-- The coboundaries in parity `ε` and degrees `(i, j)`: sums of `d`-boundaries and of images
under `δ` of `d`-cycles of homological degree `i - 1`. -/
noncomputable def coboundaries (wt : σ → ℤ) (ε : ZMod 2) (i j : ℤ) : Submodule k (Total F) :=
  LinearMap.range ((totalD F).restrictScalars k) ⊔
    (totalPiece F wt ε (i - 1) j ⊓ LinearMap.ker ((totalD F).restrictScalars k)).map
      ((totalDelta F).restrictScalars k)

/-- The homology of the homology of the factorizations, in parity `ε` and degrees `(i, j)`: the
cocycles modulo the coboundaries among them. -/
abbrev totalHomology (wt : σ → ℤ) (ε : ZMod 2) (i j : ℤ) : Type :=
  ↥((cocycles F wt ε i j).map (coboundaries F wt ε i j).mkQ)

section Diagrams

open Diagram.Layered

variable {n : ℕ}

/-- The word after the first `i` layers of a sequence of layers that starts at the word `u`. -/
def wordAt : List (Strand n) → List (LinkLayer n) → ℕ → List (Strand n)
  | u, _, 0 => u
  | _, [], _ + 1 => []
  | _, l :: ls, i + 1 => wordAt (l.cod Strand.reverse PEmpty.elim) ls i

/-- The word after a layer is the word of the strands that leave it. -/
theorem wordAt_succ : ∀ (u : List (Strand n)) (ls : List (LinkLayer n)) (i : ℕ)
    (h : i < ls.length), wordAt u ls (i + 1) = (ls[i]).cod Strand.reverse PEmpty.elim
  | _, _ :: _, 0, _ => by rw [wordAt, wordAt, List.getElem_cons_zero]
  | _, l :: ls, i + 1, h => by
    rw [wordAt, List.getElem_cons_succ]
    exact wordAt_succ _ ls i (by simpa using h)

/-- The word before a layer is the word of the strands that enter it. -/
theorem wordAt_eq_dom : ∀ (u v : List (Strand n)) (ls : List (LinkLayer n))
    (_ : IsTanglePath u ls v) (i : ℕ) (h : i < ls.length),
    wordAt u ls i = (ls[i]).dom Strand.reverse PEmpty.elim
  | _, _, _ :: _, hp, 0, _ => by rw [wordAt, List.getElem_cons_zero]; exact hp.1
  | _, v, l :: ls, hp, i + 1, h => by
    rw [wordAt, List.getElem_cons_succ]
    exact wordAt_eq_dom _ v ls hp.2 i (by simpa using h)

/-- The points of a diagram: the strands between consecutive layers. -/
abbrev Point (D : LinkDiagram n) : Type :=
  Σ i : Fin (D.1.length + 1), Fin (wordAt [] D.1 i).length

/-- The colour of a point. -/
def pointColour (D : LinkDiagram n) (p : Point D) : ℕ :=
  ((wordAt [] D.1 p.1)[(p.2 : ℕ)]).colour

/-- The `j`-th point before the `i`-th layer. -/
def domPoint (D : LinkDiagram n) (i : Fin D.1.length)
    (j : Fin ((D.1[(i : ℕ)]).dom Strand.reverse PEmpty.elim).length) : Point D :=
  ⟨i.castSucc, Fin.cast (congrArg List.length (wordAt_eq_dom [] [] D.1 D.2 i i.isLt)).symm j⟩

/-- The `j`-th point after the `i`-th layer. -/
def codPoint (D : LinkDiagram n) (i : Fin D.1.length)
    (j : Fin ((D.1[(i : ℕ)]).cod Strand.reverse PEmpty.elim).length) : Point D :=
  ⟨i.succ, Fin.cast (congrArg List.length (wordAt_succ [] D.1 i i.isLt)).symm j⟩

/-- The colour of a point before a layer is that of its strand. -/
theorem pointColour_domPoint (D : LinkDiagram n) (i : Fin D.1.length)
    (j : Fin ((D.1[(i : ℕ)]).dom Strand.reverse PEmpty.elim).length) :
    pointColour D (domPoint D i j) =
      (((D.1[(i : ℕ)]).dom Strand.reverse PEmpty.elim)[(j : ℕ)]).colour := by
  simp [pointColour, domPoint, wordAt_eq_dom [] [] D.1 D.2 i i.isLt]

/-- The colour of a point after a layer is that of its strand. -/
theorem pointColour_codPoint (D : LinkDiagram n) (i : Fin D.1.length)
    (j : Fin ((D.1[(i : ℕ)]).cod Strand.reverse PEmpty.elim).length) :
    pointColour D (codPoint D i j) =
      (((D.1[(i : ℕ)]).cod Strand.reverse PEmpty.elim)[(j : ℕ)]).colour := by
  simp [pointColour, codPoint, wordAt_succ [] D.1 i i.isLt]

/-- An arc between two marks of one colour: the mark where it ends and the mark where it
starts. -/
abbrev Arc {P : Type} (colP : P → ℕ) : Type :=
  {A : P × P // colP A.1 = colP A.2}

/-- The arc between two marks of one colour, directed to the first if `forward` is true and to
the second otherwise. -/
def Arc.directed {P : Type} {colP : P → ℕ} (forward : Bool) (p q : P) (h : colP p = colP q) :
    Arc colP :=
  if forward then ⟨(p, q), h⟩ else ⟨(q, p), h.symm⟩

/-- The web of an arc: one mark between its two segments. -/
def arcWeb (c : ℕ) : MarkedWeb (Fin 2) (fun _ => c) where
  Inner := Empty
  colInner := Empty.elim
  numVertices := 1
  outs _ := [Sum.inl 0]
  ins _ := [Sum.inl 1]
  outs_ne_nil _ := List.cons_ne_nil _ _
  ins_ne_nil _ := List.cons_ne_nil _ _
  balanced _ := rfl
  outs_nodup := by decide
  ins_nodup := by decide
  inner_mem s := s.elim
  boundary_mem b := by fin_cases b <;> simp

/-- The factor of an arc. -/
noncomputable def Arc.factor (k : Type) [CommRing k] (N : ℕ) {P : Type} {colP : P → ℕ}
    (A : Arc colP) : Factor k (Σ p, Fin (colP p)) :=
  Factor.ofWeb k N (arcWeb (colP A.1.1)) ![A.1.1, A.1.2] fun b => by
    fin_cases b
    · rfl
    · exact A.2.symm

/-- A crossing seen with both strands upwards: the colour at the bottom left, that at the
bottom right, whether it is positive, and its four marks, in the order bottom left, bottom right,
top left, top right, with the colours of the strands. -/
abbrev Corners {P : Type} (colP : P → ℕ) : Type :=
  Σ a b : ℕ, Bool × {corner : Fin 4 → P // ∀ j, colP (corner j) = cornerColour a b j}

/-- The pieces of one layer between given marks `dp` below and `cp` above: an arc for every
straight strand, cup and cap. -/
def layerArcs {P : Type} {colP : P → ℕ} : (l : LinkLayer n) →
    (dp : Fin (l.dom Strand.reverse PEmpty.elim).length → P) →
    (cp : Fin (l.cod Strand.reverse PEmpty.elim).length → P) →
    (∀ j, colP (dp j) = ((l.dom Strand.reverse PEmpty.elim)[(j : ℕ)]).colour) →
    (∀ j, colP (cp j) = ((l.cod Strand.reverse PEmpty.elim)[(j : ℕ)]).colour) →
    List (Arc colP)
  | (p, pc, q), dp, cp, hd, hc =>
    (List.ofFn fun i : Fin p.length =>
      Arc.directed p[(i : ℕ)].forward
        (cp ⟨i, by simp only [Layer.cod, List.length_append]; omega⟩)
        (dp ⟨i, by simp only [Layer.dom, List.length_append]; omega⟩)
        (by rw [hd, hc]; simp [Layer.dom, Layer.cod])) ++
    (List.ofFn fun i : Fin q.length =>
      Arc.directed q[(i : ℕ)].forward
        (cp ⟨p.length + (pc.cod Strand.reverse PEmpty.elim).length + i,
          by simp only [Layer.cod, List.length_append]; omega⟩)
        (dp ⟨p.length + (pc.dom Strand.reverse PEmpty.elim).length + i,
          by simp only [Layer.dom, List.length_append]; omega⟩)
        (by rw [hd, hc]; simp [Layer.dom, Layer.cod, add_assoc])) ++
    match pc with
    | .inl f => f.elim
    | .inr (.inl x) =>
      [Arc.directed x.forward (dp ⟨p.length, by simp [Layer.dom, Piece.dom]⟩)
        (dp ⟨p.length + 1, by simp [Layer.dom, Piece.dom]⟩)
        (by rw [hd, hd]; simp [Layer.dom, Piece.dom])]
    | .inr (.inr (.inl x)) =>
      [Arc.directed x.forward (cp ⟨p.length, by simp [Layer.cod, Piece.cod]⟩)
        (cp ⟨p.length + 1, by simp [Layer.cod, Piece.cod]⟩)
        (by rw [hc, hc]; simp [Layer.cod, Piece.cod])]
    | .inr (.inr (.inr _)) => []

/-- The crossing of a layer, if it has one, turned until both strands run upwards.  In the
crossing of `x` and `y` the strand `x` starts at its point below if it runs forwards and at its
point above otherwise; if the two strands have the same direction `y` starts at the bottom left,
and otherwise `x` does. -/
def layerCrossing {P : Type} {colP : P → ℕ} : (l : LinkLayer n) →
    (dp : Fin (l.dom Strand.reverse PEmpty.elim).length → P) →
    (cp : Fin (l.cod Strand.reverse PEmpty.elim).length → P) →
    (∀ j, colP (dp j) = ((l.dom Strand.reverse PEmpty.elim)[(j : ℕ)]).colour) →
    (∀ j, colP (cp j) = ((l.cod Strand.reverse PEmpty.elim)[(j : ℕ)]).colour) →
    List (Corners colP)
  | (p, .inr (.inr (.inr (x, y, over))), q), dp, cp, hd, hc =>
    let d₀ := dp ⟨p.length, by simp [Layer.dom, Piece.dom]⟩
    let d₁ := dp ⟨p.length + 1, by simp [Layer.dom, Piece.dom]⟩
    let c₀ := cp ⟨p.length, by simp [Layer.cod, Piece.cod]⟩
    let c₁ := cp ⟨p.length + 1, by simp [Layer.cod, Piece.cod]⟩
    have hd₀ : colP d₀ = x.colour := by rw [hd]; simp [Layer.dom, Piece.dom]
    have hd₁ : colP d₁ = y.colour := by rw [hd]; simp [Layer.dom, Piece.dom]
    have hc₀ : colP c₀ = y.colour := by rw [hc]; simp [Layer.cod, Piece.cod]
    have hc₁ : colP c₁ = x.colour := by rw [hc]; simp [Layer.cod, Piece.cod]
    let xStart := if x.forward then d₀ else c₁
    let xEnd := if x.forward then c₁ else d₀
    let yStart := if y.forward then d₁ else c₀
    let yEnd := if y.forward then c₀ else d₁
    let positive := decide (strandCrossingSign x y over = 1)
    have hxs : colP xStart = x.colour := (apply_ite colP _ _ _).trans (by simp [hd₀, hc₁])
    have hxe : colP xEnd = x.colour := (apply_ite colP _ _ _).trans (by simp [hd₀, hc₁])
    have hys : colP yStart = y.colour := (apply_ite colP _ _ _).trans (by simp [hd₁, hc₀])
    have hye : colP yEnd = y.colour := (apply_ite colP _ _ _).trans (by simp [hd₁, hc₀])
    if x.forward = y.forward then
      [⟨y.colour, x.colour, positive, ![yStart, xStart, xEnd, yEnd],
        fun j => by fin_cases j <;> simp [cornerColour, hxs, hxe, hys, hye]⟩]
    else
      [⟨x.colour, y.colour, positive, ![xStart, yStart, yEnd, xEnd],
        fun j => by fin_cases j <;> simp [cornerColour, hxs, hxe, hys, hye]⟩]
  | (_, .inr (.inl _), _), _, _, _, _ => []
  | (_, .inr (.inr (.inl _)), _), _, _, _, _ => []
  | (_, .inl f, _), _, _, _, _ => f.elim

/-- The arcs of a diagram. -/
def arcs (D : LinkDiagram n) : List (Arc (pointColour D)) :=
  (List.finRange D.1.length).flatMap fun i =>
    layerArcs _ (domPoint D i) (codPoint D i) (pointColour_domPoint D i) (pointColour_codPoint D i)

/-- The crossings of a diagram. -/
def crossings (D : LinkDiagram n) : List (Corners (pointColour D)) :=
  (List.finRange D.1.length).flatMap fun i =>
    layerCrossing _ (domPoint D i) (codPoint D i) (pointColour_domPoint D i)
      (pointColour_codPoint D i)

/-- The tensor factors of the complex of a diagram: its arcs and its crossings. -/
noncomputable def factors (k : Type) [CommRing k] (D : LinkDiagram n)
    (χ : ∀ a b (_positive : Bool) (t t' : CrossingState a b),
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k) :
    List (Factor k (Σ p, Fin (pointColour D p))) :=
  (arcs D).map (Arc.factor k n) ++
    (crossings D).map fun C =>
      Factor.ofCrossing n C.1 C.2.1 C.2.2.1 (χ C.1 C.2.1 C.2.2.1) C.2.2.2.1 C.2.2.2.2

end Diagrams

/-- The complex of a crossing with the colours `a`, `b` for `sl_N`, with maps chosen among those
that satisfy `IsCrossingDifferential` and do not lower the sizes of the sets of rows of the Koszul
factorizations; these exist by `exists_isCrossingDifferential_atLeast`. -/
noncomputable def crossingComplex (k : Type) [Field k] [CharZero k] (N a b : ℕ)
    (positive : Bool) : CrossingMaps k N a b positive where
  map t t' :=
    if CrossingStep positive t t' then
      (exists_isCrossingDifferential_atLeast k N a b positive).choose t t'
    else 0
  isMorphism t t' h := by
    rw [if_pos h]
    exact ((exists_isCrossingDifferential_atLeast k N a b positive).choose_spec.1.1 t t' h).1
  map_eq_zero t t' h := if_neg h
  not_isNullHomotopic t t' h := by
    rw [if_pos h]
    exact ((exists_isCrossingDifferential_atLeast k N a b positive).choose_spec.1.1 t t' h).2
  isNullHomotopic_comp t t' t'' h h' := by
    rw [if_pos h, if_pos h']
    exact (exists_isCrossingDifferential_atLeast k N a b positive).choose_spec.1.2 t t' t'' h h'

/-- The differential at a crossing: the maps of the chosen complex.  Any two families that satisfy
`IsCrossingDifferential` give isomorphic homology of a diagram. -/
noncomputable def crossingDifferential (k : Type) [Field k] [CharZero k] (N a b : ℕ)
    (positive : Bool) : ∀ t t' : CrossingState a b,
      (crossingWeb a b t).Space k →ₗ[k] (crossingWeb a b t').Space k :=
  (crossingComplex k N a b positive).map

/-- The chosen family is a differential of the crossing. -/
theorem isCrossingDifferential_crossingDifferential (k : Type) [Field k] [CharZero k] (N a b : ℕ)
    (positive : Bool) :
    IsCrossingDifferential k N a b positive (crossingDifferential k N a b positive) := by
  exact ⟨fun t t' h => ⟨(crossingComplex k N a b positive).isMorphism t t' h,
    (crossingComplex k N a b positive).not_isNullHomotopic t t' h⟩,
    (crossingComplex k N a b positive).isNullHomotopic_comp⟩

/-- The steps of the chosen family do not lower sizes. -/
theorem crossingDifferential_atLeast (k : Type) [Field k] [CharZero k] {N a b : ℕ}
    {positive : Bool} {t t' : CrossingState a b} (h : CrossingStep positive t t') {i : ℕ}
    {x : (crossingWeb a b t).Space k} (hx : Koszul.InCard i x) :
    Koszul.AtLeast i (crossingDifferential k N a b positive t t' x) := by
  show Koszul.AtLeast i ((if _ then _ else _ : (crossingWeb a b t).Space k →ₗ[k] _) x)
  rw [if_pos h]
  exact (exists_isCrossingDifferential_atLeast k N a b positive).choose_spec.2 t t' h i x hx

end ColouredKR

/-- The coloured Khovanov–Rozansky `sl_n` homology of a coloured link diagram, computed with
matrix factorizations, in the parity `ε`, homological degree `i` and quantum degree `j`: the
complex of the diagram is the tensor product, over the ring of the marks, of the factorizations of
its arcs and of the complexes of its crossings; the homology of the factorizations turns it into a
complex of vector spaces, and this is the homology of that complex.  The differential of the
complex of a crossing is the morphism of degree `1` between neighbouring resolutions that is not
null-homotopic, as `IsCrossingDifferential` describes it.

See more: queffelec-rose-athfraksl-n-foam p.195
See more: Hao Wu, A colored sl(N) homology for links in S³, Definition 12.16, numbered as in the source
Convention: positive = right-handed, its webs in degrees `-a..0` at equal colours `a`; parity as Wu's `⟨a⟩`; χ: one meeting `IsCrossingDifferential`; proved: one exists (`exists_isCrossingDifferential_atLeast`), all give isomorphic homology (`nonempty_totalHomology_equiv_of_differentials`). -/
noncomputable def colouredKRHomology (k : Type) [Field k] [CharZero k] {n : ℕ} (D : LinkDiagram n)
    (ε : ZMod 2) (i j : ℤ) : ModuleCat k :=
  let F := ColouredKR.factors k D (ColouredKR.crossingDifferential k n)
  ModuleCat.of k
    (ColouredKR.totalHomology (fun f : Fin F.length => F[(f : ℕ)]) MarkedWeb.varDegree ε i j)

end FoamCat
