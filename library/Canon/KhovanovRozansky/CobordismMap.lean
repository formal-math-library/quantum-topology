/-
The maps of link homology of the steps of a movie, of a movie and of a link cobordism.
-/
import Canon.Algebra.GradedModuleProjCat
import Canon.KhovanovRozansky.LinkHomology
import Canon.KhovanovRozansky.Saddle
import Canon.Knot.Movie
import Canon.Lemmas.KhovanovRozansky.ChainIndex
import Mathlib.Data.PEquiv
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The map `C(S)` of a link cobordism

Two consecutive diagrams of a movie agree outside a disc.  With marks where the disc meets the
diagrams, each of their complexes is the tensor product of a part inside and one common part
outside.  A Reidemeister move gives an isomorphism of the parts inside in the homotopy category,
a birth the unit `ι`, a death the trace `ε`, a saddle the map `η`; the map of the step is this
map tensored with the identity of the part outside, carried to homology by erasing the marks.
The map of a movie is the composite of those of its steps, and `C(S)` is the map of the movies
of the cobordism `S`, all up to nonzero rational factors; `ι`, `ε` and `η` themselves are fixed
up to sign.

Chains of a marked diagram are written in the basis of its complex given by one basis element in
every tensor factor; the differentials are those of the complex.  A map tensored with the
identity of the outside commutes with the variables outside and, with the Koszul signs of the two
gradings, with the exchanges of basis elements in the factors outside.

## Main definitions

* `KhovanovRozansky.LinkMarking.indexEquiv`: the basis of the complex of a marked diagram by the
  choices of basis elements in its tensor factors.
* `KhovanovRozansky.Represents`: a chain of the minimally marked diagram represents a class of
  link homology.
* `KhovanovRozansky.LinkMarking.IsChainMap`: the morphisms of the complexes of two marked
  diagrams, with their shifts.
* `KhovanovRozansky.LinkMarking.IsHomotopyEquivalence`: the isomorphisms of these complexes in the
  homotopy category.
* `KhovanovRozansky.DiscMatching.IsLocalMorphism`: the morphisms that come from the parts inside a
  disc.
* `KhovanovRozansky.DiscMatching.IsMorseMap`: `ι`, `ε` and `η` inside a disc.
* `KhovanovRozansky.DiscMatching.Induces`: a map of marked complexes induces a map of homology.
* `KhovanovRozansky.IsStepMap`: the maps of homology of a step of a movie.
* `KhovanovRozansky.IsMovieMap`: the maps `C(z)` of a movie `z`.
* `KhovanovRozansky.IsCobordismMap`: the map `C(S)` of a link cobordism `S`.
-/

open CategoryTheory MatrixFactorization
open scoped DirectSum

namespace KhovanovRozansky

variable {X Y : Σ P : Diagram.PD, P.Orientation}

/-- The bigraded space `Hₙ(D)` of an oriented link diagram `D`, an object of the category of
bigraded rational vector spaces and graded maps up to nonzero factors. -/
noncomputable abbrev homologyObject (n : ℕ) (X : Σ P : Diagram.PD, P.Orientation) :
    GradedModule.ProjCat.{0} ℚ (ℤ × ℤ) :=
  fun p => ModuleCat.of ℚ (linkHomology n X.1 X.2 p.1 p.2)

/-- A marking of an oriented link diagram, the diagram being a tangle diagram without end
points. -/
abbrev LinkMarking (X : Σ P : Diagram.PD, P.Orientation) : Type :=
  Marking (TangleB.PD.ofLinkCode X.1)

/-- The marking of an oriented link diagram with one mark on each arc between two crossings, in
which `linkHomology` is computed. -/
abbrev minimalMarking (X : Σ P : Diagram.PD, P.Orientation) : LinkMarking X :=
  Marking.minimal _

/-- The minimal marking has a mark on every oriented segment. -/
theorem minimalMarking_marks_pos (X : Σ P : Diagram.PD, P.Orientation)
    (e : {d : (TangleB.PD.ofLinkCode X.1).Dart // (linkOrientation X.1 X.2).out d = true}) :
    0 < (minimalMarking X).marks e.1 := by
  obtain ⟨d | p, he⟩ := e
  · simp [Marking.minimal]
  · exact isEmptyElim p

/-- The labels of a basis of a tensor factor, told by its kind, a crossing with its sign, an arc
or a circle: for a crossing, true at the resolution with a wide edge, and a basis element of the
resolution, even or odd; for an arc `0` is `1` and `1` the odd generator; for a circle `i` is
`Xⁱ`. -/
abbrev FactorGen (n : ℕ) : Bool ⊕ (Unit ⊕ Unit) → Type
  | .inl _ => Bool × (Fin 2 ⊕ Fin 2)
  | .inr (.inl _) => Fin 2
  | .inr (.inr _) => Fin n

namespace LinkMarking

variable (m : LinkMarking X) (n : ℕ)

/-- The marks of a marked link diagram, the variables of its polynomial ring. -/
abbrev MarkVar : Type :=
  m.Mark (linkOrientation X.1 X.2)

/-- The arcs of a marked link diagram, each the pair of its first and its last mark. -/
abbrev linkArcs : List (m.MarkVar × m.MarkVar) :=
  m.arcs (linkOrientation X.1 X.2)

/-- The tensor factors of the complex of a marked link diagram: its crossings, its arcs and its
circles without marks. -/
abbrev Position : Type :=
  X.1.Crossing ⊕ (Fin m.linkArcs.length ⊕ Fin m.marklessLoops.length)

/-- The kind of a tensor factor, with the sign of a crossing. -/
abbrev kind : m.Position → Bool ⊕ (Unit ⊕ Unit)
  | .inl c => .inl (complex.isPositive _ (linkOrientation X.1 X.2) c)
  | .inr (.inl _) => .inr (.inl ())
  | .inr (.inr _) => .inr (.inr ())

/-- The marks at the ends of a tensor factor. -/
def ends : m.Position → List m.MarkVar
  | .inl c =>
    let x := complex.crossingMarks _ (linkOrientation X.1 X.2) m c
    [x.1, x.2.1, x.2.2.1, x.2.2.2]
  | .inr (.inl a) => [(m.linkArcs.get a).1, (m.linkArcs.get a).2]
  | .inr (.inr _) => []

/-- The complex of one tensor factor. -/
noncomputable def factor : m.Position → complex.Piece m.MarkVar n
  | .inl c => complex.crossingPiece n _ (linkOrientation X.1 X.2) m c
  | .inr (.inl a) => complex.Piece.ofFactorization
      (arcFactorizationB n (m.linkArcs.get a).2 (m.linkArcs.get a).1)
  | .inr (.inr _) => complex.Piece.ofFactorization (loopFactor m.MarkVar n)

/-- The basis of the complex of one tensor factor. -/
noncomputable def genEquiv : ∀ r, FactorGen n (m.kind r) ≃ Σ i, ((m.factor n r).2.X i).Gen
  | .inl _ => crossingGenEquiv n _ _ _ _ _
  | .inr (.inl a) =>
    singleGenEquiv (arcFactorizationB n (m.linkArcs.get a).2 (m.linkArcs.get a).1)
  | .inr (.inr _) => singleGenEquiv (loopFactor m.MarkVar n)

/-- The place of a tensor factor in the tensor product: crossings first, then arcs, then
circles. -/
def positionEquiv :
    m.Position ≃ Fin (X.1.numCrossings + (m.linkArcs.length + m.marklessLoops.length)) :=
  ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv

/-- The factors of the complex of a marked link diagram in the order of their places. -/
theorem pieces_eq :
    complex.pieces n (TangleB.PD.ofLinkCode X.1) (linkOrientation X.1 X.2) m =
      List.ofFn fun r => m.factor n (m.positionEquiv.symm r) := by
  have hle : ∀ (a b : ℕ) (h : a ≤ a + b) (i : Fin a), Fin.castLE h i = Fin.castAdd b i :=
    fun _ _ _ _ => rfl
  rw [List.ofFn_add]
  simp only [complex.pieces, List.append_assoc, hle]
  congr 1
  · congr 1
    funext c
    simp [positionEquiv, factor]
  · rw [List.ofFn_add, ← List.ofFn_getElem_eq_map, ← List.ofFn_getElem_eq_map]
    simp only [hle]
    congr 1 <;> (congr 1; funext a; simp [positionEquiv, factor])

/-- A choice of a basis element in every tensor factor. -/
abbrev Index : Type :=
  ∀ r : m.Position, FactorGen n (m.kind r)

/-- The chains of a marked link diagram, in all degrees and both parities. -/
abbrev Chain : Type :=
  m.Index n →₀ MvPolynomial m.MarkVar ℚ

/-- The tensor product of all factors, over the polynomial ring in all marks. -/
noncomputable abbrev tensorProduct : complex.Piece m.MarkVar n :=
  complex.Piece.tensorList
    (complex.pieces n (TangleB.PD.ofLinkCode X.1) (linkOrientation X.1 X.2) m)

/-- The basis of the complex of a marked link diagram by the choices of a basis element in every
tensor factor: crossings, then arcs, then circles without marks.  The choice `γ` is sent to the
basis element of the right-bracketed tensor product that is the tensor product of the chosen
elements, in the degree that is the sum of theirs.  A crossing offers its two resolutions, each
with its four basis elements, an arc `1` and its odd generator, a circle `1, X, …, Xⁿ⁻¹`.  In this
basis the degrees are the sums of those of the chosen elements, and the differentials of the
factorizations and of the complex are those of a tensor product with Koszul signs
(`KhovanovRozansky.LinkMarking.degrees_indexEquiv`,
`KhovanovRozansky.LinkMarking.factorDifferential_single`,
`KhovanovRozansky.LinkMarking.edgeDifferential_single`).

See more: khovanov-rozansky-matrix-factorizations-i p.82
Convention: auxiliary; at a crossing the basis elements of a resolution keep their order, two even and two odd; crossing signs are those of `complex`, a positive crossing having local writhe `-1`, the reading of the lost figure 45 that p.11 forces. -/
noncomputable def indexEquiv : m.Index n ≃ Σ i, ((m.tensorProduct n).2.X i).Gen :=
  (((Equiv.piCongrRight (m.genEquiv n)).trans
    (Equiv.piCongrLeft' (fun r => Σ i, ((m.factor n r).2.X i).Gen)
      (m.positionEquiv.trans (finCongr (List.length_ofFn
        (f := fun r => m.factor n (m.positionEquiv.symm r))).symm)))).trans
    ((Equiv.piCongrRight fun r => Equiv.cast
      (congrArg (fun P : complex.Piece m.MarkVar n => Σ i, (P.2.X i).Gen)
        (List.get_ofFn (fun r => m.factor n (m.positionEquiv.symm r)) r).symm)).trans
      (tensorListIndexEquiv (List.ofFn fun r => m.factor n (m.positionEquiv.symm r))))).trans
    (Equiv.cast (congrArg
      (fun l => Σ i, ((complex.Piece.tensorList l).2.X i).Gen) (m.pieces_eq n).symm))

/-- The differential of the factorizations that are the terms of the complex. -/
noncomputable def factorDifferential : m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n :=
  Finsupp.linearCombination (MvPolynomial m.MarkVar ℚ) fun γ =>
    let x := m.indexEquiv n γ
    Finsupp.mapDomain (fun g => (m.indexEquiv n).symm ⟨x.1, g⟩)
      (((m.tensorProduct n).2.X x.1).basis.repr
        (((m.tensorProduct n).2.X x.1).d (((m.tensorProduct n).2.X x.1).basis x.2)))

/-- The differential of the complex, from each term to the next. -/
noncomputable def edgeDifferential : m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n :=
  Finsupp.linearCombination (MvPolynomial m.MarkVar ℚ) fun γ =>
    let x := m.indexEquiv n γ
    Finsupp.mapDomain (fun g => (m.indexEquiv n).symm ⟨x.1 + 1, g⟩)
      (((m.tensorProduct n).2.X (x.1 + 1)).basis.repr
        (((m.tensorProduct n).2.d x.1 (x.1 + 1)).1 (((m.tensorProduct n).2.X x.1).basis x.2)))

/-- The cohomological degree of a basis element of one factor, told by its kind: that of the
resolution for a crossing, `0` for arcs and circles. -/
def genHeight : ∀ k : Bool ⊕ (Unit ⊕ Unit), FactorGen n k → ℤ
  | .inl s, g => crossingHeight s g.1
  | .inr _, _ => 0

/-- The parity of a basis element of one factor, told by its kind: odd are the two odd elements
of a resolution, the odd generator of an arc and the elements of a circle. -/
def genParity : ∀ k : Bool ⊕ (Unit ⊕ Unit), FactorGen n k → ZMod 2
  | .inl _, g => Sum.elim (fun _ => 0) (fun _ => 1) g.2
  | .inr (.inl _), g => ((g : Fin 2) : ℕ)
  | .inr (.inr _), _ => 1

/-- The Koszul sign with which a map of parity `p` and cohomological degree `h` in the factor `r`
passes the factors before it in the basis element `γ`. -/
noncomputable def passSign (r : m.Position) (γ : m.Index n) (p : ZMod 2) (h : ℤ) : ℤ :=
  MatrixFactorization.paritySign
      (p * ∑ s, if m.positionEquiv s < m.positionEquiv r then genParity n (m.kind s) (γ s) else 0) *
    (h * ∑ s, if m.positionEquiv s < m.positionEquiv r then genHeight n (m.kind s) (γ s) else 0).negOnePow

open Classical in
/-- The map that takes the basis element `a` of the factor `r` to `b` and the others to zero,
tensored with the identities of the other factors. -/
noncomputable def replaceGen (r : m.Position) (a b : FactorGen n (m.kind r)) :
    m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n :=
  Finsupp.linearCombination (MvPolynomial m.MarkVar ℚ) fun γ =>
    if γ r = a then
      m.passSign n r γ (genParity n (m.kind r) a + genParity n (m.kind r) b)
          (genHeight n (m.kind r) b - genHeight n (m.kind r) a) •
        Finsupp.single (Function.update γ r b) 1
    else 0

/-- Putting in the odd generator of an arc in place of `1`, from the left. -/
noncomputable def arcUp (a : Fin m.linkArcs.length) :
    m.Chain n →ₗ[MvPolynomial m.MarkVar ℚ] m.Chain n :=
  m.replaceGen n (.inr (.inl a)) (0 : Fin 2) (1 : Fin 2)

/-- The chain lies in parity `ε`, cohomological degree `i` and internal degree `j`. -/
def HasTridegree (ε : ZMod 2) (i j : ℤ) (v : m.Chain n) : Prop :=
  ∀ γ, ∀ a ∈ (v γ).support,
    ((m.tensorProduct n).2.X (m.indexEquiv n γ).1).parity (m.indexEquiv n γ).2 = ε ∧
      (m.indexEquiv n γ).1 = i ∧
      ((m.tensorProduct n).2.X (m.indexEquiv n γ).1).deg (m.indexEquiv n γ).2 +
        2 * (a.degree : ℕ) = j

/-- The element of the `i`-th term of the complex with the coefficients of the chain there. -/
noncomputable def element (i : ℤ) (v : m.Chain n) : ((m.tensorProduct n).2.X i).carrier :=
  ((m.tensorProduct n).2.X i).basis.repr.symm
    (Finsupp.comapDomain (fun g => (m.indexEquiv n).symm ⟨i, g⟩) v
      fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj ((m.indexEquiv n).symm.injective h)).2)

/-- The arc is the one from the last mark of a closed component without crossings to its first. -/
def IsClosingArc (a : Fin m.linkArcs.length) : Prop :=
  ∃ (l : Fin X.1.loops) (first last : Fin (m.loopMarks l)), (first : ℕ) = 0 ∧
    (last : ℕ) + 1 = m.loopMarks l ∧
    m.linkArcs.get a = (m.loopMark _ l last, m.loopMark _ l first)

/-- Setting all marks on one segment equal to the mark of the minimal marking there, and all
marks on a component without crossings equal to one variable of that component. -/
noncomputable def collapse : MvPolynomial m.MarkVar ℚ →ₐ[ℚ]
    MvPolynomial (Fin X.1.loops) (MvPolynomial (minimalMarking X).MarkVar ℚ) :=
  MvPolynomial.aeval (Sum.elim (fun p => isEmptyElim p) (Sum.elim
    (fun x => MvPolynomial.C (MvPolynomial.X
      ((minimalMarking X).arcMark _ x.1 ⟨0, minimalMarking_marks_pos X x.1⟩)))
    fun x => MvPolynomial.X x.1))

/-- A basis element of the minimal marking: that of `γ` at the crossings, and the powers `k` of
`X` on the circles without marks. -/
def minimalIndex (γ : m.Index n) (k : Fin (minimalMarking X).marklessLoops.length → Fin n) :
    (minimalMarking X).Index n
  | .inl c => (γ (.inl c) : Bool × (Fin 2 ⊕ Fin 2))
  | .inr (.inl _) => (0 : Fin 2)
  | .inr (.inr q) => k q

open Classical in
/-- Erasing all marks but one on every arc between two crossings, and all on the components
without crossings: the composite of the maps of mark removal.  If each of these components has a
mark, this is an isomorphism of the homology of the marked diagram with link homology
(`KhovanovRozansky.LinkMarking.exists_forget_homology`).  It then commutes with both differentials
(`KhovanovRozansky.LinkMarking.forget_factorDifferential`,
`KhovanovRozansky.LinkMarking.forget_edgeDifferential`).  A basis element survives when it has `1`
on every arc, except the odd generator on the arc that closes each marked component without
crossings; the marks of a segment become equal, `xᵏ` times the odd generator of such a component
becomes `Xᵏ` in `A⟨1⟩`, zero for `k ≥ n`, and a component without marks keeps its `Xᵏ`.  When all
components without crossings are marked, as in every step of a movie, they keep their order and no
Koszul sign is left out (`KhovanovRozansky.LinkMarking.passSign_eq_of_forget_ne_zero`).

See more: khovanov-rozansky-matrix-factorizations-i p.41
See more: khovanov-rozansky-matrix-factorizations-i p.35
See more: khovanov-rozansky-matrix-factorizations-i p.83
Convention: auxiliary, on chains: removing a mark inside an arc is `τ`, the arc's odd generator to `0` and `x = y` (p.35); a closed component ends as `A⟨1⟩` by `ν⁻¹` (p.41), `xᵏ` to `Xᵏ`; `n = 0` is allowed; reordering the components would give one sign per marking, left out. -/
noncomputable def forget : m.Chain n →ₗ[ℚ] (minimalMarking X).Chain n :=
  Finsupp.lsum ℚ fun γ =>
    if ∀ a, (show Fin 2 from γ (.inr (.inl a))) = if m.IsClosingArc a then 1 else 0 then
      ∑ k : Fin (minimalMarking X).marklessLoops.length → Fin n,
        Finsupp.lsingle (minimalIndex m n γ k) ∘ₗ
          (MvPolynomial.lcoeff (MvPolynomial (minimalMarking X).MarkVar ℚ)
            (∑ q, Finsupp.single ((minimalMarking X).marklessLoops.get q)
              (k q : ℕ))).restrictScalars ℚ ∘ₗ
          LinearMap.mulRight ℚ
              (∏ r, MvPolynomial.X (m.marklessLoops.get r) ^
                ((show Fin n from γ (.inr (.inr r))) : ℕ)) ∘ₗ
            m.collapse.toLinearMap
    else 0

/-- Where a mark lies: on the segment that starts at a dart, or on a component without
crossings. -/
def markLocation : m.MarkVar → X.1.Dart ⊕ Fin X.1.loops
  | .inl p => isEmptyElim p
  | .inr (.inl ⟨⟨.inl d, _⟩, _⟩) => .inl d
  | .inr (.inl ⟨⟨.inr p, _⟩, _⟩) => isEmptyElim p
  | .inr (.inr ⟨l, _⟩) => .inr l

/-- The mark next to a dart on its segment. -/
def markAt (d : X.1.Dart) : m.MarkVar :=
  m.nearMark (linkOrientation X.1 X.2) (Sum.inl d)

/-- The basis element `1` in every factor: the oriented resolution with its element `1` at the
crossings, `1` on the arcs. -/
def IsBase (γ : m.Index n) : Prop :=
  (∀ c, (show Bool × (Fin 2 ⊕ Fin 2) from γ (.inl c)) = (false, Sum.inl 0)) ∧
    ∀ a, (show Fin 2 from γ (.inr (.inl a))) = 0

/-- The maps `f` and `K` are a morphism of complexes of factorizations and the homotopy that
goes with it: `f` has parity `p`, cohomological degree `h` and internal degree `q`, takes the
differentials of factorizations to each other with the sign of `p`, and those of the complexes
with the sign of `h` up to the homotopy `K` of factorizations. -/
def IsChainMapWith {Y : Σ P : Diagram.PD, P.Orientation} (m' : LinkMarking Y) (p : ZMod 2)
    (h q : ℤ) (f K : m.Chain n →ₗ[ℚ] m'.Chain n) : Prop :=
  (∀ ε i j v, m.HasTridegree n ε i j v → m'.HasTridegree n (ε + p) (i + h) (j + q) (f v)) ∧
    (∀ ε i j v, m.HasTridegree n ε i j v →
      m'.HasTridegree n (ε + (p + 1)) (i + (h + 1)) (j + (q - (n + 1))) (K v)) ∧
    (∀ v, m'.factorDifferential n (f v) =
      MatrixFactorization.paritySign p • f (m.factorDifferential n v)) ∧
    ∀ v, m'.edgeDifferential n (f v) - (h.negOnePow : ℤ) • f (m.edgeDifferential n v) =
      m'.factorDifferential n (K v) +
        MatrixFactorization.paritySign p • K (m.factorDifferential n v)

/-- The map `f` is a morphism, in the category of complexes of graded factorizations, from the
complex of the marked diagram `m` to that of `m'` with the three shifts by the parity `p`, the
cohomological degree `h` and the internal degree `q`, written on chains: it has these degrees and
takes the differentials of factorizations to each other with the sign of `p` and those of the
complexes with the sign of `h` up to a homotopy of factorizations.  A link diagram has no end
points, so the ground ring of its complex is `ℚ` and such a morphism is linear over `ℚ`.  These maps
are those of the morphisms into the complex of `m'` with the three shifts, the terms taken in the
homotopy category of graded factorizations
(`KhovanovRozansky.LinkMarking.isChainMap_iff_exists_hom`).

See more: khovanov-rozansky-matrix-factorizations-i p.81
See more: khovanov-rozansky-matrix-factorizations-i p.83
Convention: a representative on chains of a morphism `C(D) → C(D')⟨p⟩[h]{-q}` of `K_w`: degree `q` into `C(D')` is degree `0` into `C(D'){-q}`; in `[h]` the differential gets `(-1)ʰ`; `ℚ`-linear, as `R' = ℚ` and `w = 0` for links (p.83). -/
def IsChainMap {Y : Σ P : Diagram.PD, P.Orientation} (m' : LinkMarking Y) (p : ZMod 2) (h q : ℤ)
    (f : m.Chain n →ₗ[ℚ] m'.Chain n) : Prop :=
  ∃ K, m.IsChainMapWith n m' p h q f K

/-- The endomorphism `f` of the complex of a marked diagram is zero up to homotopy, in complexes
over the homotopy category of graded factorizations: it is `dη + ηd` for a map `η` of
factorizations of cohomological degree `-1`, up to a homotopy `K` of factorizations. -/
def IsNullHomotopic (f : m.Chain n →ₗ[ℚ] m.Chain n) : Prop :=
  ∃ η K : m.Chain n →ₗ[ℚ] m.Chain n,
    (∀ ε i j v, m.HasTridegree n ε i j v → m.HasTridegree n ε (i - 1) j (η v)) ∧
    (∀ v, m.factorDifferential n (η v) = η (m.factorDifferential n v)) ∧
    (∀ ε i j v, m.HasTridegree n ε i j v → m.HasTridegree n (ε + 1) i (j - (n + 1)) (K v)) ∧
    ∀ v, f v = m.edgeDifferential n (η v) + η (m.edgeDifferential n v) +
      (m.factorDifferential n (K v) + K (m.factorDifferential n v))

/-- The map `f` between the complexes of two marked diagrams is an isomorphism `C(D) ≅ C(D')⟨p⟩` in
the category `K_w`.  Here `K_w` is the category of complexes over the homotopy category of graded
factorizations, with their morphisms up to homotopy: `f` is a morphism of complexes that has an
inverse up to homotopy.  Such a map represents an isomorphism of `K_w`
(`KhovanovRozansky.LinkMarking.isHomotopyEquivalence_iff_exists_iso`), and every morphism of `K_w`
between the two is represented by a map of chains (`KhovanovRozansky.LinkMarking.exists_isClass`).

See more: khovanov-rozansky-matrix-factorizations-i p.81
See more: khovanov-rozansky-matrix-factorizations-i p.99
Convention: link diagrams, `R' = ℚ`, `w = 0` (p.83), on chains, where `f` represents the isomorphism; `⟨1⟩` is the parity `p`. -/
def IsHomotopyEquivalence {Y : Σ P : Diagram.PD, P.Orientation} (m' : LinkMarking Y) (p : ZMod 2)
    (f : m.Chain n →ₗ[ℚ] m'.Chain n) : Prop :=
  m.IsChainMap n m' p 0 0 f ∧ ∃ g, m'.IsChainMap n m p 0 0 g ∧
    m.IsNullHomotopic n (g ∘ₗ f - LinearMap.id) ∧ m'.IsNullHomotopic n (f ∘ₗ g - LinearMap.id)

end LinkMarking

/-- The complex in which `linkHomology` is computed has the minimally marked diagram's chains as
its chains; this gives their coordinates over `ℚ` in degree `i`. -/
noncomputable def linkCoordinates (n : ℕ) (X : Σ P : Diagram.PD, P.Orientation) (i : ℤ)
    (v : (minimalMarking X).Chain n) :=
  Finsupp.mapRange MvPolynomial.constantCoeff (map_zero _)
    (((complex n (TangleB.PD.ofLinkCode X.1) (linkOrientation X.1 X.2) (minimalMarking X)
      (fun _ => false) (fun p => p.elim (fun i => i.elim0) fun i => i.elim0)).X i).as.basis.repr
      ((minimalMarking X).element n i v))

/-- The inclusion of the part of parity `ε` into `Hₙ^{i,j}(D)`. -/
noncomputable def parityInclusion (n : ℕ) (X : Σ P : Diagram.PD, P.Orientation) (i j : ℤ) :
    ∀ ε : ZMod 2, (linkComplex n X.1 X.2 ε j).homology i →ₗ[ℚ] linkHomology n X.1 X.2 i j
  | ⟨0, _⟩ => LinearMap.inl ℚ _ _
  | ⟨1, _⟩ => LinearMap.inr ℚ _ _

/-- The class `z` in `Hₙ^{i,j}(D)` is represented, in the parity `ε`, by the chain `v` of the
minimally marked diagram: the degree `i` part of `v`, reduced to rational coordinates, is a
cocycle of parity `ε` and degree `j` of the factorization there, its cohomology class is a cocycle
of the complex of cohomology spaces, and `z` is the class of that, in the summand of parity `ε`.
Two cycles represent one class exactly when they differ by a boundary of the factorizations and the
image of a cycle (`KhovanovRozansky.represents_iff_homologous`). Every class of a parity is
represented by a cycle: `KhovanovRozansky.exists_isCycle_represents`.

See more: khovanov-rozansky-matrix-factorizations-i p.83
Convention: auxiliary; of a chain only the part in degree `i` is read, its parts in other degrees are ignored; `Hₙ^{i,j}(D)` is the sum of its parts of the two parities, as in `linkHomology`; for a link the ring of the end points is `ℚ`. -/
def Represents (n : ℕ) (X : Σ P : Diagram.PD, P.Orientation) (ε : ZMod 2) (i j : ℤ)
    (v : (minimalMarking X).Chain n) (z : linkHomology n X.1 X.2 i j) : Prop :=
  let M := ((complex n (TangleB.PD.ofLinkCode X.1) (linkOrientation X.1 X.2)
    (minimalMarking X) (fun _ => false) (fun p => p.elim (fun i => i.elim0) fun i => i.elim0)).X
      i).as
  ∃ (hx : linkCoordinates n X i v ∈ LinearMap.ker M.dBar ⊓ M.homogeneousPart ε j)
    (c : (linkComplex n X.1 X.2 ε j).cycles i),
    ((linkComplex n X.1 X.2 ε j).iCycles i).hom c =
        M.cohomologyClass ε j ⟨linkCoordinates n X i v, hx⟩ ∧
      parityInclusion n X i j ε (((linkComplex n X.1 X.2 ε j).homologyπ i).hom c) = z

/-- Two marked link diagrams with a matching of their parts outside a disc: partial bijections
between the tensor factors outside, and between the marks outside or on the boundary of the
disc.  A factor or mark that is matched with nothing is inside. -/
def DiscMatching (X Y : Σ P : Diagram.PD, P.Orientation) : Type :=
  (m : LinkMarking X) × (m' : LinkMarking Y) ×
    ((m.Position ≃. m'.Position) × (m.MarkVar ≃. m'.MarkVar))

/-- The Euler characteristic of the elementary cobordism of a step: `1` for a birth and a death,
`-1` for a saddle, `0` otherwise. -/
def stepEulerCharacteristic : Knot.MoveKind → ℤ
  | .birth => 1
  | .death => 1
  | .saddle => -1
  | .isotopy => 0
  | .reidemeister => 0

namespace DiscMatching

variable (L : DiscMatching X Y) (n : ℕ)

/-- The marks on the first diagram. -/
abbrev marking : LinkMarking X := L.1

/-- The marks on the second diagram. -/
abbrev marking' : LinkMarking Y := L.2.1

/-- The tensor factors outside. -/
abbrev positions : L.marking.Position ≃. L.marking'.Position := L.2.2.1

/-- The marks outside and on the boundary. -/
abbrev marks : L.marking.MarkVar ≃. L.marking'.MarkVar := L.2.2.2

/-- The matching read from the second diagram to the first. -/
def symm : DiscMatching Y X :=
  ⟨L.marking', L.marking, L.positions.symm, L.marks.symm⟩

/-- The map, of parity `p` and cohomological degree `h`, is linear over the outside: it commutes
with the variables outside and on the boundary and, up to the signs of the two gradings, with every
exchange of basis elements in a factor outside. -/
def IsOutsideLinear (p : ZMod 2) (h : ℤ) (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) :
    Prop :=
  (∀ x x', x' ∈ L.marks x → ∀ v,
    f ((MvPolynomial.X x : MvPolynomial L.marking.MarkVar ℚ) • v) =
      (MvPolynomial.X x' : MvPolynomial L.marking'.MarkVar ℚ) • f v) ∧
  ∀ r r', r' ∈ L.positions r →
    ∀ (e : L.marking.kind r = L.marking'.kind r')
      (a b : FactorGen n (L.marking.kind r)) (v : L.marking.Chain n),
    f (L.marking.replaceGen n r a b v) =
      (MatrixFactorization.paritySign
          (p * (LinkMarking.genParity n (L.marking.kind r) a + LinkMarking.genParity n (L.marking.kind r) b)) *
        (h * (LinkMarking.genHeight n (L.marking.kind r) b - LinkMarking.genHeight n (L.marking.kind r) a)).negOnePow : ℤ) •
        L.marking'.replaceGen n r' (e ▸ a) (e ▸ b) (f v)

/-- The map is a morphism of the complexes of the two marked diagrams that is linear over the
outside, and so is the homotopy that goes with it. -/
def IsInsideMap (p : ZMod 2) (h q : ℤ) (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) : Prop :=
  L.IsOutsideLinear n p h f ∧
    ∃ K, L.IsOutsideLinear n (p + 1) (h + 1) K ∧ L.marking.IsChainMapWith n L.marking' p h q f K

/-- `ι` up to sign, tensored with the identity outside: `1` goes to plus or minus the unit on the
new circle, the element `1` times the odd generator of its arc from the one mark to itself. -/
def IsUnitMap (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) : Prop :=
  L.IsOutsideLinear n 1 0 f ∧
    ∃ (j : Fin L.marking'.linkArcs.length) (x : L.marking'.MarkVar) (c : ℚ),
      L.positions.symm (.inr (.inl j)) = none ∧ L.marks.symm x = none ∧
      L.marking'.linkArcs.get j = (x, x) ∧ (c = 1 ∨ c = -1) ∧
      ∀ γ γ', L.marking.IsBase n γ → L.marking'.IsBase n γ' →
        f (Finsupp.single γ 1) = c • L.marking'.arcUp n j (Finsupp.single γ' 1)

/-- `ε`, tensored with the identity outside: on the circle that disappears, one mark `x` and the
arc from it to itself, `xⁿ⁻¹` goes to `ζ = ±1 / (n + 1)`, the value that makes `εη = ±Id`, and the
other powers to zero. -/
def IsTraceMap (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) : Prop :=
  L.IsOutsideLinear n 1 0 f ∧
    ∃ (j : Fin L.marking.linkArcs.length) (x : L.marking.MarkVar) (ζ : ℚ),
      L.positions (.inr (.inl j)) = none ∧ L.marks x = none ∧
      L.marking.linkArcs.get j = (x, x) ∧
      (ζ * ((n : ℚ) + 1) = 1 ∨ ζ * ((n : ℚ) + 1) = -1) ∧
      ∀ γ γ', L.marking.IsBase n γ → L.marking'.IsBase n γ' → ∀ k : ℕ,
        let v : L.marking.Chain n := Finsupp.single γ (MvPolynomial.X x ^ k)
        f v = 0 ∧
          f (L.marking.arcUp n j v) = if k + 1 = n then ζ • Finsupp.single γ' 1 else 0

/-- `η` for the polynomial `r`, up to sign, tensored with the identity outside: with the four
boundary marks `x₁, …, x₄`, the arcs from `x₄` to `x₁` and from `x₂` to `x₃` become those from
`x₂` to `x₁` and from `x₄` to `x₃`, and the map is given on `1, a₁a₂` and on `a₁, a₂` by the
matrices of `saddleMap` at `r`; in their bases the product of two odd generators has the second
arc first. -/
def IsSaddleMap (r : MvPolynomial (Fin 4) ℚ)
    (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) : Prop :=
  L.IsOutsideLinear n 1 0 f ∧
    ∃ (j₁ j₂ : Fin L.marking.linkArcs.length) (j₁' j₂' : Fin L.marking'.linkArcs.length)
      (x : Fin 4 → L.marking.MarkVar) (x' : Fin 4 → L.marking'.MarkVar) (c : ℚ),
      (c = 1 ∨ c = -1) ∧ j₁ ≠ j₂ ∧ j₁' ≠ j₂' ∧
      L.positions (.inr (.inl j₁)) = none ∧ L.positions (.inr (.inl j₂)) = none ∧
      L.positions.symm (.inr (.inl j₁')) = none ∧ L.positions.symm (.inr (.inl j₂')) = none ∧
      (∀ i, x' i ∈ L.marks (x i)) ∧
      L.marking.linkArcs.get j₁ = (x 3, x 0) ∧ L.marking.linkArcs.get j₂ = (x 1, x 2) ∧
      L.marking'.linkArcs.get j₁' = (x' 1, x' 0) ∧ L.marking'.linkArcs.get j₂' = (x' 3, x' 2) ∧
      ∀ γ γ', L.marking.IsBase n γ → L.marking'.IsBase n γ' →
        let η₀ (i j : Fin 2) := MvPolynomial.rename x' ((saddleMatrices n r).1 i j)
        let η₁ (i j : Fin 2) := MvPolynomial.rename x' ((saddleMatrices n r).2 i j)
        let v : L.marking.Chain n := Finsupp.single γ 1
        let w : L.marking'.Chain n := Finsupp.single γ' 1
        let a := L.marking.arcUp n
        let b := L.marking'.arcUp n
        f v = c • (η₀ 0 0 • b j₁' w + η₀ 1 0 • b j₂' w) ∧
          f (a j₂ (a j₁ v)) = c • (η₀ 0 1 • b j₁' w + η₀ 1 1 • b j₂' w) ∧
          f (a j₁ v) = c • (η₁ 0 0 • w + η₁ 1 0 • b j₂' (b j₁' w)) ∧
          f (a j₂ v) = c • (η₁ 0 1 • w + η₁ 1 1 • b j₂' (b j₁' w))

/-- The first diagram has `c` crossings, `a` arcs and `k` marks inside. -/
def HasInside (c a k : ℕ) : Prop :=
  Nat.card {x : X.1.Crossing // L.positions (.inl x) = none} = c ∧
    Nat.card {x : Fin L.marking.linkArcs.length // L.positions (.inr (.inl x)) = none} = a ∧
    Nat.card {x // L.marks x = none} = k

/-- What the first diagram has inside is a face with `k` corners: `k` crossings and the `k`
sides between them. -/
def BoundsFace (k : ℕ) : Prop :=
  L.HasInside k 0 k ∧ ∃ d : X.1.Dart,
    (fun x => X.1.rot (X.1.edge x))^[k] d = d ∧
    (∀ i < k, L.positions (.inl ((fun x => X.1.rot (X.1.edge x))^[i] d).1) = none ∧
      L.marks (L.marking.markAt ((fun x => X.1.rot (X.1.edge x))^[i] d)) = none) ∧
    Set.InjOn (fun i => ((fun x => X.1.rot (X.1.edge x))^[i] d).1) (Set.Iio k)

/-- A boundary mark of the disc is the end of one piece inside. -/
def HasDistinctBoundary : Prop :=
  ∀ x, L.marks x ≠ none → ∀ r r', L.positions r = none → L.positions r' = none →
    ∀ i i' : ℕ, (L.marking.ends r)[i]? = some x →
      (L.marking.ends r')[i']? = some x → r = r' ∧ i = i'

/-- What is inside has the shape of the change of kind `k`: nothing for an isotopy of the plane;
a strand and a kink, two strands and a bigon, or two triangles for a Reidemeister move; nothing
and a circle for a birth, and conversely for a death; two arcs on both sides for a saddle. -/
def HasShape (k : Knot.MoveKind) : Prop :=
  match k with
  | .isotopy => L.HasInside 0 0 0 ∧ L.symm.HasInside 0 0 0
  | .reidemeister =>
    (L.BoundsFace 3 ∧ L.symm.BoundsFace 3) ∨
      ∃ k ∈ ({1, 2} : Set ℕ), (L.HasInside 0 k 0 ∧ L.symm.BoundsFace k) ∨
        (L.BoundsFace k ∧ L.symm.HasInside 0 k 0)
  | .birth => L.HasInside 0 0 0 ∧ L.symm.HasInside 0 1 1
  | .death => L.HasInside 0 1 1 ∧ L.symm.HasInside 0 0 0
  | .saddle => L.HasInside 0 2 0 ∧ L.symm.HasInside 0 2 0

/-- Outside, the two marked diagrams are one: every component is marked, matched factors are of
one kind and have matched marks at their ends, and on both sides each boundary mark is the end of
one piece inside. -/
def MatchesOutside : Prop :=
  (∀ l, 0 < L.marking.loopMarks l) ∧ (∀ l, 0 < L.marking'.loopMarks l) ∧
  (∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
    List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r')) ∧
  L.HasDistinctBoundary ∧ L.symm.HasDistinctBoundary

/-- The map `f` between the complexes of two marked link diagrams is induced by a morphism of their
parts inside a disc: it is `1 ⊗ F`, where `1` is the identity of the part outside, which the
diagrams have in common, and `F` a morphism of the complexes of the parts inside. The matching tells
what is outside: matched tensor factors are of one kind and have matched marks at their ends, and on
both sides each boundary mark is the end of one piece inside. That `f` is `1 ⊗ F` is written as
linearity over the part outside, without new marks from there: `f` commutes with the marks outside
and on the boundary and, with the Koszul signs of the two gradings, with the exchanges of basis
elements in the factors outside, and a mark outside is in the image of a chain only if it is in the
chain. It is a morphism of parity `p`, cohomological degree `h` and internal degree `q`, up to a
homotopy of factorizations that is linear over the part outside too. For `n > 0` these are the maps
`1 ⊗ F` for exactly one morphism `F` of the complexes of the parts inside
(`KhovanovRozansky.DiscMatching.isLocalMorphism_iff_existsUnique`).

See more: khovanov-rozansky-matrix-factorizations-i p.43
See more: khovanov-rozansky-matrix-factorizations-i p.82
Convention: auxiliary: link diagrams, on chains, a map of one part of the tensor product `C(D)` and what it induces on the whole, with any three shifts; the parts inside may have any shape. -/
def IsLocalMorphism (p : ZMod 2) (h q : ℤ) (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) :
    Prop :=
  (∀ r r', r' ∈ L.positions r → L.marking.kind r = L.marking'.kind r' ∧
    List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r')) ∧
  L.HasDistinctBoundary ∧ L.symm.HasDistinctBoundary ∧ L.IsInsideMap n p h q f ∧
  ∀ x x', x' ∈ L.marks x → (∀ r, L.positions r = none → x ∉ L.marking.ends r) →
    (∀ r', L.positions.symm r' = none → x' ∉ L.marking'.ends r') →
      ∀ v, (∀ γ, x ∉ (v γ).vars) → ∀ γ, x' ∉ (f v γ).vars

/-- The map `f` between the complexes of two marked link diagrams is the one assigned to the Morse
move of kind `k`, which takes place in the disc of the matching: outside the disc the two marked
diagrams are one, inside there is nothing and a circle for a creation, a circle and nothing for an
annihilation, two arcs on both sides for a saddle; and `f` is, tensored with the identity outside
and up to sign, the unit `ι`, the trace `ε` with `ζ = 1 / (n + 1)`, or the map `η` given by its two
matrices, for any admissible `r`, on the pair of arcs inside.  It is a morphism of parity `1` and of
internal degree `(1 - n)` times the Euler characteristic `χ` of the move, that is, of degree `0`
into the target shifted by `⟨1⟩{(n - 1) χ}`, for a saddle by `⟨1⟩{1 - n}`.  For `n > 0` such an `f`
is `1 ⊗ F` with the map `F` of the parts inside equal to `±ι`, `±ε` or `±η`, and conversely
(`Supplements.isMorseMap_iff`).  On the matching of a step `f` is unique up to sign and, on
cycles, boundaries (`KhovanovRozansky.DiscMatching.IsMorseMap.exists_sub_smul_mem_range`).  The
changes without critical point are assigned nothing here.

Convention: link diagrams, all components marked (`IsMadeBy`); each map up to sign, like `η`; `ζ = ±1/(n+1)` as the source sets it; `η` for any `r` of degree `n - 2`, as `saddleMap`: `e_{ijk}` half the printed sum, which is no chain map; marks erased in `Induces`; `n = 0` allowed, then `ε = 0`. 

The printed `η`, with the whole sums `e_{ijk}`, is no chain map
(`KhovanovRozansky.hom_eq_saddleShape_iff`).

See more: khovanov-rozansky-matrix-factorizations-i p.99
See more: khovanov-rozansky-matrix-factorizations-i p.97
See more: standard textbooks -/
def IsMorseMap (k : Knot.MoveKind) (f : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) : Prop :=
  L.MatchesOutside ∧ L.HasShape k ∧
  L.marking.IsChainMap n L.marking' 1 0 ((1 - (n : ℤ)) * stepEulerCharacteristic k) f ∧
  match k with
  | .birth => L.IsUnitMap n f
  | .death => L.IsTraceMap n f
  | .saddle => ∃ r, MvPolynomial.IsWeightedHomogeneous (fun _ => 2) r (2 * n - 4 : ℤ) ∧
    L.IsSaddleMap n r f
  | .isotopy | .reidemeister => False

/-- The chain is, in parity `ε`, cohomological degree `i` and internal degree `j`, a cycle of the
factorizations that the differential of the complex sends to a boundary of factorizations, and
after erasing the marks it represents the class `z`. -/
def IsCycleOver (ε : ZMod 2) (i j : ℤ) (v : L.marking.Chain n)
    (z : linkHomology n X.1 X.2 i j) : Prop :=
  L.marking.HasTridegree n ε i j v ∧ L.marking.factorDifferential n v = 0 ∧
    L.marking.edgeDifferential n v ∈ LinearMap.range (L.marking.factorDifferential n) ∧
    KhovanovRozansky.Represents n X ε i j (L.marking.forget n v) z

/-- The map `φ` of the homologies `Hₙ(D)` and `Hₙ(D')` is the one that the morphism `g` of the
marked complexes, of parity `p`, cohomological degree `h` and internal degree `q`, induces after
the marks are erased: `φ` takes the class over a cycle `v` of parity `ε` to the class in
`Hₙ^{i+h,j+q}(D')` that the erased `g v` represents, of parity `ε + p`.  When every component
without crossings is marked, erasing the marks is bijective on classes
(`KhovanovRozansky.LinkMarking.exists_isCycle_forget_eq`,
`KhovanovRozansky.LinkMarking.exists_eq_of_represents_zero`), so there exactly one `φ` is induced by
each morphism (`KhovanovRozansky.DiscMatching.existsUnique_induces`).

See more: khovanov-rozansky-matrix-factorizations-i p.83
See more: khovanov-rozansky-matrix-factorizations-i p.23
Convention: auxiliary: cohomology is functorial, any three shifts; a marked diagram's homology is read in the minimal marking through `forget`, the iso of Prop. 35, proved bijective on classes when every component is marked, as in a step: then each morphism induces exactly one `φ`. -/
def Induces (p : ZMod 2) (h q : ℤ) (g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n)
    (φ : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
      ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2)) : Prop :=
  L.marking.IsChainMap n L.marking' p h q g ∧
  ∀ ε i j v z, L.IsCycleOver n ε i j v z →
    ∃ z' : linkHomology n Y.1 Y.2 (i + h) (j + q),
      φ (DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2))
          (i, j) z) =
        DirectSum.lof ℚ (ℤ × ℤ) (fun a => ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2))
          (i + h, j + q) z' ∧
      KhovanovRozansky.Represents n Y (ε + p) (i + h) (j + q) (L.marking'.forget n (g v)) z'

/-- A mark at `u` in the first diagram may become a mark at `u'` in the second under the step
`s`: closed components without crossings go to those to which the step relates them, or, at a
saddle, changed ones to changed ones, and to and from the segments of darts to which it relates
them. -/
def LocationFollows (s : Knot.MovieStep X Y) :
    X.1.Dart ⊕ Fin X.1.loops → Y.1.Dart ⊕ Fin Y.1.loops → Prop
  | .inr j, .inr j' => s.loop j j' ∨
      (s.kind = .saddle ∧ (∀ k, ¬ s.loop j k) ∧ ∀ k, ¬ s.loop k j')
  | .inr j, .inl d' => s.loopDart j d' ∨ s.loopDart j (Y.1.edge d')
  | .inl d, .inr j' => s.dartLoop d j' ∨ s.dartLoop (X.1.edge d) j'
  | .inl _, .inl _ => True

/-- The matching is that of the step `s`: every component without crossings is marked; matched
factors are equal under the matching of marks, and matched crossings are the same crossing for
`s`; each boundary mark is the end of one piece inside; marks on components without crossings
follow `s`; across a triangle each outer end goes to that of the dart to which `s` takes the
inner dart of its strand; and what is inside has the shape of the kind of `s`. -/
def IsMadeBy (s : Knot.MovieStep X Y) : Prop :=
  (∀ l, 0 < L.marking.loopMarks l) ∧ (∀ l, 0 < L.marking'.loopMarks l) ∧
  (∀ r r', r' ∈ L.positions r →
    L.marking.kind r = L.marking'.kind r' ∧
      List.Forall₂ (fun x x' => x' ∈ L.marks x) (L.marking.ends r) (L.marking'.ends r') ∧
      ∀ c c', r = .inl c → r' = .inl c' →
        s.dart (c, outIndex (linkOrientation X.1 X.2) c)
          (c', outIndex (linkOrientation Y.1 Y.2) c')) ∧
  L.HasDistinctBoundary ∧ L.symm.HasDistinctBoundary ∧
  (∀ x x', x' ∈ L.marks x →
    LocationFollows s (L.marking.markLocation x) (L.marking'.markLocation x')) ∧
  (∀ d : X.1.Dart, L.positions (.inl d.1) = none → L.marks (L.marking.markAt d) ≠ none →
    L.positions (.inl (X.1.edge (X.1.opp d)).1) = none →
    L.marks (L.marking.markAt (X.1.opp d)) = none →
    ∀ a', s.dart (X.1.edge (X.1.opp d)) a' →
      L.marking'.markAt a' ∈ L.marks (L.marking.markAt d)) ∧
  L.HasShape s.kind

/-- The matching `L'` has the disc of `L`, whatever the marks: the same crossings are outside and
matched, the marks next to crossings are matched as by `L` at darts that leave alike, and matched
marks lie on edges and circles that `L` matches. -/
def HasDiscOf (L' L : DiscMatching X Y) : Prop :=
  (∀ c c', Sum.inl c' ∈ L'.positions (.inl c) ↔ Sum.inl c' ∈ L.positions (.inl c)) ∧
  (∀ d d', X.2.out d = Y.2.out d' →
    L.marking'.markAt d' ∈ L.marks (L.marking.markAt d) →
      L'.marking'.markAt d' ∈ L'.marks (L'.marking.markAt d)) ∧
  ∀ x x', x' ∈ L'.marks x → ∃ y y', y' ∈ L.marks y ∧
    L.marking.markLocation y = L'.marking.markLocation x ∧
    L.marking'.markLocation y' = L'.marking'.markLocation x'

end DiscMatching

/-- The parity of the map assigned to a step of kind `k` from `X` to `Y`: the change of the
number of crossings for an isotopy of the plane and a Reidemeister move, `1` for a birth, a death
and a saddle. -/
def stepParity (X Y : Σ P : Diagram.PD, P.Orientation) : Knot.MoveKind → ZMod 2
  | .isotopy | .reidemeister => (X.1.numCrossings : ZMod 2) + Y.1.numCrossings
  | .birth | .death | .saddle => 1

/-- The map `g` of the marked complexes is one assigned to a change of kind `k` in the disc: for an
isotopy of the plane or a Reidemeister move an isomorphism in the category `K_w` that a morphism of
the parts inside induces; for a birth, a death or a saddle `ι`, `ε` or `η`. -/
def DiscMatching.IsAssignedMap (L : DiscMatching X Y) (n : ℕ) (k : Knot.MoveKind)
    (g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n) : Prop :=
  match k with
  | .isotopy | .reidemeister => L.IsLocalMorphism n (stepParity X Y k) 0 0 g ∧
      L.marking.IsHomotopyEquivalence n L.marking' (stepParity X Y k) g
  | .birth | .death | .saddle => L.IsMorseMap n k g

/-- The morphism `φ` from `Hₙ(D)` to `Hₙ(D')` is the map of the step `s` from `D` to `D'` of a
movie. For `n > 0` it is the map on homology that an isomorphism of the parts in the disc of `s`, or
`ι`, `ε` or `η` there, induces; marks and isomorphism may be chosen at will:
`KhovanovRozansky.isStepMap_iff_exists_isAssignedMap`. For such `n` each step that a link cobordism
shows has exactly one such map, a third Reidemeister move if it takes every dart somewhere:
`KhovanovRozansky.existsUnique_isStepMap`. The step is a genuine one: the movie with this one step
presents some link cobordism, so that `s` is an isotopy of the plane, a Reidemeister move, a circle
creation, a circle annihilation or a saddle point between frames of the two diagrams.

Convention: up to nonzero factors, on homology; `n = 0` is allowed though the source has `n > 0`; independence of marks and of the isomorphism in the disc (proof of Prop. 37) is part of it; a Reidemeister move has its own disc; `C(D)` has parity crossings plus components, a move shifting it by their change. 

With suitable marks the diagrams have a common part outside a disc and differ inside as `s`
prescribes; on these marks some map assigned to the kind of `s` induces, up to a nonzero rational
factor, `φ` on homology, and so does every map assigned to it, whatever the marks and the arcs
chosen on them: on every matching that `s` makes for an isotopy of the plane or a Morse move, on
every one with the same disc for a Reidemeister move. The maps assigned to an isotopy of the plane
or a Reidemeister move are the isomorphisms in the category `K_w`, of parity the change of the
number of crossings, that are the identity outside the disc tensored with a morphism inside
(`KhovanovRozansky.DiscMatching.isLocalMorphism_iff_existsUnique`); to the three Morse moves `ι`,
`ε` and `η` are assigned, of parity `1`. Their internal degree is `1 - n` times the Euler
characteristic of the step and their cohomological degree `0`.

The shift of parity of a move is written here, a `⟨1⟩` that is not in the source.

See more: khovanov-rozansky-matrix-factorizations-i p.99
See more: khovanov-rozansky-matrix-factorizations-i p.101 -/
def IsStepMap (n : ℕ) (s : Knot.MovieStep X Y) (φ : homologyObject n X ⟶ homologyObject n Y) :
    Prop :=
  let q := (1 - (n : ℤ)) * stepEulerCharacteristic s.kind
  (∃ (F : Knot.Frame X) (G : Knot.Frame Y) (E : Knot.LinkCobordism F.link G.link),
    ((Knot.Movie.nil X).snoc s).Represents F [] G E) ∧
  ∃ L : DiscMatching X Y, L.IsMadeBy s ∧
    (∃ (g : L.marking.Chain n →ₗ[ℚ] L.marking'.Chain n)
      (f : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
        ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
          ∃ d, GradedModule.IsHomogeneous f d}),
      L.IsAssignedMap n s.kind g ∧ φ = Quot.mk _ f ∧ GradedModule.IsHomogeneous f.1 (0, q) ∧
        L.Induces n (stepParity X Y s.kind) 0 q g f.1) ∧
    ∀ L' : DiscMatching X Y, L'.IsMadeBy s → (s.kind = .reidemeister → L'.HasDiscOf L) →
      ∀ (g : L'.marking.Chain n →ₗ[ℚ] L'.marking'.Chain n)
        (f : {f : (⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n X.1 X.2 a.1 a.2)) →ₗ[ℚ]
          ⨁ a : ℤ × ℤ, ModuleCat.of ℚ (linkHomology n Y.1 Y.2 a.1 a.2) //
            ∃ d, GradedModule.IsHomogeneous f d}),
        L'.IsAssignedMap n s.kind g → L'.Induces n (stepParity X Y s.kind) 0 q g f.1 →
          φ = Quot.mk _ f

/-- The morphism `φ` is the map `C(z)` of the movie `z`, passed to homology: the composite, in
their order, of maps of the steps of `z`; the identity for the movie without steps.  It has the
degree `(0, (1 - n) χ)`, where `χ` is the sum of the Euler characteristics of the steps
(`KhovanovRozansky.IsMovieMap.hasDegree`).

See more: khovanov-rozansky-matrix-factorizations-i p.100
Convention: link diagrams, the composite taken on their homology, up to nonzero rational factors; each step marks every component, so `ι`, `ε`, `η` have values on free loops too; the shift of a composite is the sum of those of the steps, `(1 - n)` times the Euler characteristic. -/
def IsMovieMap (n : ℕ) {X : Σ P : Diagram.PD, P.Orientation} :
    ∀ {Z : Σ P : Diagram.PD, P.Orientation}, Knot.Movie X Z → (homologyObject n X ⟶ homologyObject n Z) → Prop
  | _, @Quiver.Path.nil _ Knot.movieQuiver _, φ => φ = 𝟙 _
  | _, @Quiver.Path.cons _ Knot.movieQuiver _ _ _ m s, φ =>
    ∃ ψ χ, IsMovieMap n m ψ ∧ IsStepMap n s χ ∧ φ = ψ ≫ χ

/-- The morphism `φ` from the homology of the diagram of the frame `F₀` to that of the frame `F₁`
is the map `C(S)` of the link cobordism `S` between their links: a movie presents `S`, and
whichever movie presents `S`, `φ` is the class, up to nonzero rational factors, of a map of that
movie.  So `C(S)` depends only on `S`.  For `n > 0` every link cobordism has exactly one map `C(S)`:
`KhovanovRozansky.existsUnique_isCobordismMap`.  The map of a product cobordism is the identity
(`Checks.KhovanovRozansky.eq_id_of_isCobordismMap_cylinder`), and that of a stack is a map of a
movie of the first part followed by one of the second
(`Checks.KhovanovRozansky.exists_comp_of_isCobordismMap_stack`).  It has the degree
`(0, (1 - n) χ)`, where `χ` is the Euler characteristic of the surface `S`
(`KhovanovRozansky.IsCobordismMap.hasDegree`).

See more: khovanov-rozansky-matrix-factorizations-i p.101
See more: khovanov-rozansky-matrix-factorizations-i p.100
Convention: a link with a diagram is a frame; the value is taken on homology; the independence of the movie, Proposition 37 of the source, and the existence of a movie of `S` are parts of the condition, so that the existence of `φ` is a theorem. -/
def IsCobordismMap (n : ℕ) (F₀ : Knot.Frame X) (F₁ : Knot.Frame Y)
    (S : Knot.LinkCobordism F₀.link F₁.link) (φ : homologyObject n X ⟶ homologyObject n Y) : Prop :=
  (∃ (z : Knot.Movie X Y) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
      z.Represents F₀ J F₁ S) ∧
  ∀ (z : Knot.Movie X Y) (J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Knot.Frame Z)),
    z.Represents F₀ J F₁ S → IsMovieMap n z φ

end KhovanovRozansky
