import Canon.Algebra.Homology.MatrixFactorization.Basic
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.Eqns

/-!
# Matrix factorizations of marked coloured webs

The matrix factorizations that Wu and Yonezawa attach to MOY graphs with marks and boundary, in
the construction of coloured Khovanov–Rozansky homology.  Every segment between two marks carries
a colour `c` and an alphabet of `c` variables; only the elementary symmetric polynomials
`e₁, …, e_c` of an alphabet occur, and they are the variables of the polynomial ring, `e_i` of
degree `2 i`.  A vertex with the alphabets `X` leaving it and `Y` entering it gives the rows
`(U_j, e_j(X) - e_j(Y))` of a Koszul factorization of the potential
`p_{N+1}(X) - p_{N+1}(Y)`, and a web gives the Koszul factorization of all the rows of all its
vertices.

## Main definitions

* `FoamCat.MarkedWeb`: a web with boundary segments, inner segments and balanced vertices.
* `FoamCat.MarkedWeb.IsPlane`, `FoamCat.MarkedWeb.IsPlaneWeb`: the webs in the plane.
* `FoamCat.MarkedWeb.differential`: the differential of its factorization.
* `FoamCat.MarkedWeb.piece`: the elements of its factorization and of its homology of a given
  parity and degree.
* `FoamCat.MarkedWeb.IsNullHomotopic`: null-homotopy of a morphism between the factorizations
  of two webs with the same boundary, over the ring of the boundary.
-/

open MvPolynomial

namespace FoamCat

/-- A web with marks and boundary: a finite oriented graph with coloured edges, cut at marks into
segments, together with the order of the segments around every vertex.  It consists of the
boundary segments `B`, with colours `col`,
finitely many inner segments with colours, and vertices with lists of the segments that leave and
of the segments that enter them.  No vertex is a source or a sink, and the colours leaving a
vertex add up to those entering it.  An inner segment leaves one vertex and enters one, a boundary
segment meets one vertex at one of its ends.  A vertex with one segment on each side is a mark; a
segment of colour `0` has no variables and stands for an erased edge.

The two lists at a vertex run from left to right, with the segments that leave drawn above the
vertex and those that enter below it, so they form the rotation system of the graph: they embed it
in an oriented surface, and in the case of the plane they are the embedding.  `IsPlane` says that
this surface is the disc, with the boundary segments ending on its edge, and `IsPlaneWeb` gives
back the plane trivalent webs with positive colours.  The numbering of the vertices orders the
rows of the factorization and has no other meaning: another numbering, or another order at the
vertices, gives an isomorphic factorization.  A loop without marks gets one; this keeps the
factorization up to homotopy (Khovanov–Rozansky, Proposition 27).

See more: robert-wagner-closed-formula-evaluation p.15
See more: khovanov-rozansky-matrix-factorizations-i p.48
See more: queffelec-rose-athfraksl-n-foam p.195
See more: Hao Wu, A colored sl(N) homology for links in S³, abstract MOY graphs with markings
See more: khovanov-rozansky-matrix-factorizations-i p.102
Convention: a generalisation: list orders give a rotation system, maybe not planar (`IsPlane`: the plane case), `C(Γ)` ignoring it; boundary as in Khovanov–Rozansky; any valence, colours `≥ 0`, `0` erased; a wide edge is a `2`-in-`2`-out vertex; in-sum = out-sum, none all in or all out; loops get marks. -/
structure MarkedWeb (B : Type) (col : B → ℕ) where
  /-- The inner segments. -/
  Inner : Type
  [fintypeInner : Fintype Inner]
  /-- The colours of the inner segments. -/
  colInner : Inner → ℕ
  /-- The number of vertices. -/
  numVertices : ℕ
  /-- The segments that leave a vertex. -/
  outs : Fin numVertices → List (B ⊕ Inner)
  /-- The segments that enter a vertex. -/
  ins : Fin numVertices → List (B ⊕ Inner)
  /-- No vertex is a sink: a segment leaves it. -/
  outs_ne_nil : ∀ v, outs v ≠ []
  /-- No vertex is a source: a segment enters it. -/
  ins_ne_nil : ∀ v, ins v ≠ []
  /-- The colours leaving a vertex add up to those entering it. -/
  balanced : ∀ v, ((outs v).map (Sum.elim col colInner)).sum =
    ((ins v).map (Sum.elim col colInner)).sum
  /-- No segment leaves twice. -/
  outs_nodup : (List.ofFn outs).flatten.Nodup
  /-- No segment enters twice. -/
  ins_nodup : (List.ofFn ins).flatten.Nodup
  /-- An inner segment leaves a vertex and enters one. -/
  inner_mem : ∀ s, Sum.inr s ∈ (List.ofFn outs).flatten ∧ Sum.inr s ∈ (List.ofFn ins).flatten
  /-- A boundary segment either leaves a vertex or enters one. -/
  boundary_mem : ∀ b, Sum.inl b ∈ (List.ofFn outs).flatten ↔ Sum.inl b ∉ (List.ofFn ins).flatten

namespace MarkedWeb

variable {B : Type} {col : B → ℕ} (W : MarkedWeb B col)

instance : Fintype W.Inner := W.fintypeInner

/-- The colour of a segment. -/
def colour : B ⊕ W.Inner → ℕ :=
  Sum.elim col W.colInner

/-- The ends of the segments: `(s, true)` is the end at which `s` starts and `(s, false)` the one
at which it stops. -/
abbrev End : Type :=
  (B ⊕ W.Inner) × Bool

/-- The ends at a vertex in anticlockwise order: those of the segments that leave from right to
left, then those of the segments that enter from left to right. -/
def star (v : Fin W.numVertices) : List W.End :=
  (W.outs v).reverse.map (·, true) ++ (W.ins v).map (·, false)

/-- The passage to the other end of the same segment. -/
def flipEnd : Equiv.Perm W.End :=
  Function.Involutive.toPerm (fun e => (e.1, !e.2)) fun e => by simp

/-- The orders at the vertices embed the web in a disc, its boundary segments ending on the edge.
Seen on the sphere, where the free ends meet at a single further point, a permutation `σ` of the
ends turns anticlockwise around every vertex and around that point, its cycles are the vertices,
those of `σ` after `flipEnd` the faces, and Euler's formula `V + F = E + 2 C` holds for the `C`
components. -/
def IsPlane : Prop :=
  ∃ σ : Equiv.Perm W.End,
    (∀ v, (W.star v).map σ = (W.star v).rotate 1) ∧
      (∀ x y, (∀ v, x ∉ W.star v) → (∀ v, y ∉ W.star v) → σ.SameCycle x y) ∧
        Nat.card (Quot fun x y => σ x = y) + Nat.card (Quot fun x y => σ (W.flipEnd x) = y) =
          Nat.card (B ⊕ W.Inner) + 2 * Nat.card (Quot fun x y => σ x = y ∨ W.flipEnd x = y)

/-- A web in the plane, cut at marks: the web is embedded in a disc by the orders at its
vertices, every colour is positive and every vertex is trivalent or a mark.  Since no vertex is a
source or a sink and the colours balance, a trivalent vertex is a merge or a split.

See more: robert-wagner-closed-formula-evaluation p.15
Convention: marks are vertices with one segment on each side, so a loop has at least one; a web may end at points on the edge of the disc, a closed web being one without boundary segments. -/
def IsPlaneWeb : Prop :=
  W.IsPlane ∧ (∀ s, 0 < W.colour s) ∧ ∀ v, (W.outs v).length + (W.ins v).length ≤ 3

/-- The variables of a web: for a segment of colour `c`, the index `i < c` stands for the
elementary symmetric polynomial `e_{i+1}` of its alphabet. -/
abbrev Var : Type :=
  Σ s : B ⊕ W.Inner, Fin (W.colour s)

/-- The degree `2 (i + 1)` of the variable `e_{i+1}`. -/
def varDegree {S : Type} {c : S → ℕ} (v : Σ s : S, Fin (c s)) : ℤ :=
  2 * ((v.2 : ℕ) + 1)

/-- The variables of the boundary segments. -/
abbrev BoundaryVar (_W : MarkedWeb B col) : Type :=
  Σ b : B, Fin (col b)

/-- The variables of the inner segments. -/
abbrev InnerVar : Type :=
  Σ s : W.Inner, Fin (W.colInner s)

variable (k : Type) [CommRing k]

/-- The `j`-th elementary symmetric polynomial of the union of the alphabets of the segments of
`l`, in the elementary symmetric polynomials of the single alphabets: the coefficient of `tʲ` in
the product of the `1 + e₁ t + ⋯ + e_c t^c`. -/
noncomputable def esymmUnion (l : List (B ⊕ W.Inner)) (j : ℕ) : MvPolynomial W.Var k :=
  ((l.map fun s => (1 : Polynomial (MvPolynomial W.Var k)) +
    ∑ i : Fin (W.colour s), Polynomial.C (X ⟨s, i⟩) * Polynomial.X ^ ((i : ℕ) + 1)).prod).coeff j

/-- The number of rows at a vertex: the sum of the colours leaving it, which is that of those
entering it. -/
def size (v : Fin W.numVertices) : ℕ :=
  ((W.outs v).map W.colour).sum

/-- The number of rows of the factorization of a web. -/
def numRows : ℕ :=
  ∑ v, W.size v

/-- The vertex and the position of a row. -/
def row (r : Fin W.numRows) : Σ v : Fin W.numVertices, Fin (W.size v) :=
  finSigmaFinEquiv.symm r

/-- The second entry of a row: `e_j(X) - e_j(Y)`, with `j = i + 1` for the position `i`. -/
noncomputable def rowRight (r : Fin W.numRows) : MvPolynomial W.Var k :=
  W.esymmUnion k (W.outs (W.row r).1) ((W.row r).2 + 1) -
    W.esymmUnion k (W.ins (W.row r).1) ((W.row r).2 + 1)

/-- The first entry `U_j` of a row: the quotient by `X_j - Y_j` of the difference of the values
of `p_{N+1}`, as a polynomial in `e₁, …, e_m`, at `(Y₁, …, Y_{j-1}, X_j, …, X_m)` and at
`(Y₁, …, Y_j, X_{j+1}, …, X_m)`. -/
noncomputable def rowLeft (N : ℕ) (r : Fin W.numRows) : MvPolynomial W.Var k :=
  telescopingQuotient k (powerSumInElementary k (W.size (W.row r).1) N)
    (fun i => W.esymmUnion k (W.outs (W.row r).1) ((i : ℕ) + 1))
    (fun i => W.esymmUnion k (W.ins (W.row r).1) ((i : ℕ) + 1)) (W.row r).2

/-- The degree `2 j - N - 1` of the odd generator of a row. -/
def rowDegree (N : ℕ) (r : Fin W.numRows) : ℤ :=
  2 * (((W.row r).2 : ℕ) + 1) - N - 1

/-- The sum of the products of two entries of a list at different places, each pair counted
once. -/
def pairProductSum : List ℕ → ℕ
  | [] => 0
  | c :: l => c * l.sum + pairProductSum l

/-- The shift `-∑_{s < t} i_s i_t` of the factorization, summed over the vertices, the `i_s`
being the colours of the segments that leave the vertex. -/
def shift : ℤ :=
  -∑ v, (pairProductSum ((W.outs v).map W.colour) : ℤ)

/-- The module of the factorization of a web: free over the polynomial ring of all segments, with
one basis element `e_S` for each set `S` of rows. -/
abbrev Space : Type :=
  Finset (Fin W.numRows) →₀ MvPolynomial W.Var k

/-- The Koszul differential of the rows of a web, with their entries taken to `A` by `φ`. -/
noncomputable abbrev koszul (N : ℕ) {A : Type} [CommRing A] (φ : MvPolynomial W.Var k → A) :
    (Finset (Fin W.numRows) →₀ A) →ₗ[A] Finset (Fin W.numRows) →₀ A :=
  Finsupp.linearCombination A fun S =>
    ∑ r, Finsupp.single (symmDiff S {r})
      ((-1) ^ (S.filter (· < r)).card * φ (if r ∈ S then W.rowRight k r else W.rowLeft k N r))

/-- The differential of the factorization of a web, over any algebra `A` over the ring of all
segments, such as that ring itself: the Koszul differential of its rows, which sends `e_S` to the
sum over the rows `r` of `± U_r e_{S + r}` for `r` outside `S` and of `± (e_r(X) - e_r(Y)) e_{S - r}`
for `r` in `S`, the sign being `(-1)` to the number of rows of `S` before `r`.  The vertices are
balanced, the only ones in the resolutions of link diagrams; if the variables of an edge of colour
`n` are `0` in `A`, its vertex becomes one whose edges, of sum `n`, all leave or all enter.

See more: khovanov-rozansky-matrix-factorizations-i p.103
See more: queffelec-rose-athfraksl-n-foam p.195
See more: Hao Wu, A colored sl(N) homology for links in S³, the matrix factorization of a MOY graph
See more: khovanov-rozansky-matrix-factorizations-i p.49
See more: khovanov-rozansky-matrix-factorizations-i p.9
Convention: balanced vertices only, as in link resolutions, not all in or out of sum `n` (those arise from an `n`-edge at variables `0`); `U_j` telescope from `e₁`, as in Wu; potential `p_{N+1}` out minus in; any commutative ring for `ℚ`; one Koszul factorization as the tensor product over segment rings; the variables are `0` in the algebra `A`; a vertex of any valence is one factor, a wide edge being one with two in and two out; `U_j` comes first in its row. -/
noncomputable def differential (N : ℕ) {A : Type} [CommRing A]
    [Algebra (MvPolynomial W.Var k) A] :
    (Finset (Fin W.numRows) →₀ A) →ₗ[A] Finset (Fin W.numRows) →₀ A :=
  W.koszul k N (algebraMap (MvPolynomial W.Var k) A)

/-- The differential over the ring of all segments, the form with which `rw` and `simp` unfold
it. -/
theorem differential_eq (N : ℕ) : W.differential k N = W.koszul k N fun p => p :=
  rfl

attribute [eqns differential_eq] differential

/-- The degree of the basis element `e_S`. -/
def genDegree (N : ℕ) (S : Finset (Fin W.numRows)) : ℤ :=
  W.shift + ∑ r ∈ S, W.rowDegree N r

/-- The inclusion of the ring of the boundary segments in that of all segments. -/
noncomputable def boundaryInclusion :
    MvPolynomial W.BoundaryVar k →ₐ[k] MvPolynomial W.Var k :=
  rename fun v => ⟨Sum.inl v.1, v.2⟩

/-- The multiples of the variables of the boundary segments in the module of the factorization: the
elements that vanish when these variables are set to `0`. -/
noncomputable def boundaryMultiples : Submodule k (W.Space k) :=
  ((idealOfVars W.BoundaryVar k).map (W.boundaryInclusion k) • ⊤ :
    Submodule (MvPolynomial W.Var k) (W.Space k)).restrictScalars k

/-- The cycles of the factorization of a web: the elements with the differential `0` once the
variables of the boundary segments are set to `0`. -/
noncomputable def cycles (N : ℕ) : Submodule k (W.Space k) :=
  (W.boundaryMultiples k).comap ((W.differential k N).restrictScalars k)

/-- The boundaries of the factorization of a web: the elements that are differentials once the
variables of the boundary segments are set to `0`. -/
noncomputable def boundaries (N : ℕ) : Submodule k (W.Space k) :=
  LinearMap.range ((W.differential k N).restrictScalars k) ⊔ W.boundaryMultiples k

/-- The elements of each parity and degree in the factorization `C(Γ)` of a web, and those of its
homology `H(Γ)`. -/
def Bigrading : Type 1 :=
  (ZMod 2 → ℤ → Submodule k (W.Space k)) × (ZMod 2 → ℤ → ModuleCat.{0} k)

namespace Bigrading

variable {W k}

/-- The elements of `C(Γ)` of a parity and a degree. -/
def factorization (G : W.Bigrading k) : ZMod 2 → ℤ → Submodule k (W.Space k) :=
  G.1

/-- The elements of `H(Γ)` of a parity and a degree. -/
def homology (G : W.Bigrading k) : ZMod 2 → ℤ → ModuleCat.{0} k :=
  G.2

instance : CoeFun (W.Bigrading k) fun _ => ZMod 2 → ℤ → Submodule k (W.Space k) :=
  ⟨factorization⟩

/-- The bigrading of `C(Γ)` and the one that `H(Γ)` gets from it: the cycles of each parity and
degree modulo the boundaries. -/
noncomputable def ofFactorization (N : ℕ) (C : ZMod 2 → ℤ → Submodule k (W.Space k)) :
    W.Bigrading k :=
  (C, fun ε j => .of k ↥((C ε j ⊓ W.cycles k N).map (W.boundaries k N).mkQ))

end Bigrading

/-- The bigradings of the Koszul factorization `C(Γ)` of a web and of its homology `H(Γ)`.  The
elements of `C(Γ)` of parity `ε` and degree `j` are the sums of the `p e_S` with `S` of parity `ε`
and `p` homogeneous of degree `j - deg e_S`, and the differential takes them to those of parity
`ε + 1` and degree `j + N + 1`.  The elements of `H(Γ)` of parity `ε` and degree `j` are the classes
of the cycles among them.

See more: Hao Wu, A colored sl(N) homology for links in S³, the matrix factorization of a MOY graph
See more: khovanov-rozansky-matrix-factorizations-i p.104
See more: khovanov-rozansky-matrix-factorizations-i p.50
See more: queffelec-rose-athfraksl-n-foam p.195
See more: khovanov-rozansky-matrix-factorizations-i p.49
See more: khovanov-rozansky-matrix-factorizations-i p.45
Convention: `piece k N ε j` lies in `C(Γ)`, `(piece k N).homology ε j` in `H(Γ)`, at boundary variables `0`; Koszul shifts, at each vertex `-∑ i_s i_t` over segments leaving it only, as in Wu, so a wide edge gets the `{-1}` of Khovanov–Rozansky; `e_i` has degree `2 i`, `x_j` `2`; `q^a` raises degrees by `a`. -/
noncomputable def piece (N : ℕ) : W.Bigrading k :=
  .ofFactorization N fun ε j =>
    { carrier := {x | ∀ S, ((S.card : ZMod 2) ≠ ε → x S = 0) ∧
        IsWeightedHomogeneous varDegree (x S) (j - W.genDegree N S)}
      add_mem' := fun {x y} hx hy S =>
        ⟨fun h => by simp [(hx S).1 h, (hy S).1 h], by simpa using (hx S).2.add (hy S).2⟩
      zero_mem' := fun S => ⟨fun _ => rfl, by simpa using isWeightedHomogeneous_zero k varDegree _⟩
      smul_mem' := fun c x hx S => by
        refine ⟨fun h => by simp [(hx S).1 h], ?_⟩
        rw [Finsupp.smul_apply]
        exact (weightedHomogeneousSubmodule k varDegree _).smul_mem c (hx S).2 }

/-- The variables of all segments, split into those of the inner and of the boundary segments. -/
def varSplit : W.Var ≃ W.InnerVar ⊕ W.BoundaryVar :=
  (Equiv.sumSigmaDistrib _).trans (Equiv.sumComm _ _)

/-- The coefficients of a polynomial as a polynomial in the inner variables over the ring of the
boundary. -/
noncomputable def innerCoeff (p : MvPolynomial W.Var k) :
    (W.InnerVar →₀ ℕ) →₀ MvPolynomial W.BoundaryVar k :=
  AddMonoidAlgebra.coeff (sumAlgEquiv k W.InnerVar W.BoundaryVar (rename W.varSplit p))

/-- The monomial in the inner variables with exponents `μ`. -/
noncomputable def innerMonomial (μ : W.InnerVar →₀ ℕ) : MvPolynomial W.Var k :=
  rename (fun v : W.InnerVar => (⟨Sum.inr v.1, v.2⟩ : W.Var)) (monomial μ 1)

variable {W} {W' W'' : MarkedWeb B col} {k}

/-- A map between the modules of two webs with the same boundary is linear over the ring of the
boundary segments. -/
def IsBoundaryLinear (f : W.Space k →ₗ[k] W'.Space k) : Prop :=
  ∀ (p : MvPolynomial W.BoundaryVar k) (x : W.Space k),
    f (W.boundaryInclusion k p • x) = W'.boundaryInclusion k p • f x

/-- A map between the modules of two webs raises parity by `ε` and degree by `j`. -/
def IsHomogeneous (N : ℕ) (f : W.Space k →ₗ[k] W'.Space k) (ε : ZMod 2) (j : ℤ) : Prop :=
  ∀ ε' j', ∀ x ∈ W.piece k N ε' j', f x ∈ W'.piece k N (ε' + ε) (j' + j)

/-- A map of parity `0` and degree `j` between the factorizations of two webs with the same
boundary is null-homotopic: it is `h d + d h` for a map `h` over the ring of the boundary of
parity `1` and degree `j - (N + 1)`.

See more: queffelec-rose-athfraksl-n-foam p.195
See more: khovanov-rozansky-matrix-factorizations-i p.45
Convention: factorizations are compared over the ring of the boundary segments, over which they have infinite rank, as in Khovanov–Rozansky and Wu. -/
def IsNullHomotopic (N : ℕ) (f : W.Space k →ₗ[k] W'.Space k) (j : ℤ) : Prop :=
  ∃ h : W.Space k →ₗ[k] W'.Space k, IsBoundaryLinear h ∧ IsHomogeneous N h 1 (j - (N + 1)) ∧
    f = h ∘ₗ (W.differential k N).restrictScalars k +
      (W'.differential k N).restrictScalars k ∘ₗ h

/-- A morphism of degree `j` between the factorizations of two webs with the same boundary: a
linear map over the ring of the boundary of parity `0` and degree `j` that commutes with the
differentials. -/
def IsMorphism (N : ℕ) (f : W.Space k →ₗ[k] W'.Space k) (j : ℤ) : Prop :=
  IsBoundaryLinear f ∧ IsHomogeneous N f 0 j ∧
    f ∘ₗ (W.differential k N).restrictScalars k = (W'.differential k N).restrictScalars k ∘ₗ f

end MarkedWeb

end FoamCat
