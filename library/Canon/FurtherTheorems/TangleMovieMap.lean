/-
The maps of the complexes of Khovanov and Rozansky of a movie of tangles.
-/
import Canon.KhovanovRozansky.CobordismMap
import Canon.FurtherTheorems.TangleMovie
import Canon.FurtherTheorems.TangleMovieMap.Shift
import Mathlib.CategoryTheory.Shift.ShiftedHom

/-!
# The map `C(z)` of a movie of tangles

Two consecutive frames of a movie agree outside a disc, with marks where the disc meets the
diagrams.  So each of their complexes is the tensor product of a part inside and one common part
outside.  A Reidemeister move gives an isomorphism of the parts inside in the homotopy category, the
birth of a circle the unit `ι`, a death the trace `ε`, a saddle the map `η`; the map of the step is
this map tensored with the identity of the part outside.  Marks are erased by the map of mark
removal.  The map of a movie is the composite of those of its steps.

Chains of a marked diagram are written in the basis of its complex given by one basis element in
every tensor factor; the differentials are those of the complex.  A map tensored with the
identity of the outside is a map that commutes with the variables outside and, with the Koszul
signs of the two gradings, with the exchanges of basis elements in the factors outside.

## Main definitions

* `FurtherTheorems.TangleMovie.MarkedCode.complex`: the complex `C(D)`, an object of `K_w`.
* `FurtherTheorems.TangleMovie.IsAssignedMap`: the maps of chains assigned to a change of the picture.
* `FurtherTheorems.TangleMovie.IsStepMap`: the morphisms of `K_w` assigned to a step of a movie.
* `FurtherTheorems.TangleMovie.Movie.IsMap`: the morphisms `C(z)` of a movie `z`.
-/

open CategoryTheory MatrixFactorization KhovanovRozansky

namespace FurtherTheorems.TangleMovie

variable {a b : ℕ} {ε : Fin a ⊕ Fin b → Bool}

namespace MarkedCode

variable (M : MarkedCode ε) (n : ℕ)

/-- The tensor factors of the complex of a marked diagram: its crossings, its arcs and its circles
without marks. -/
abbrev Position : Type :=
  M.code.Crossing ⊕ (Fin M.arcs.length ⊕ Fin M.marking.marklessLoops.length)

/-- The kind of a tensor factor, with the sign of a crossing. -/
abbrev kind : M.Position → Bool ⊕ (Unit ⊕ Unit)
  | .inl c => .inl (complex.isPositive _ M.orientation c)
  | .inr (.inl _) => .inr (.inl ())
  | .inr (.inr _) => .inr (.inr ())

/-- The marks at the ends of a tensor factor. -/
def ends : M.Position → List M.Mark
  | .inl c =>
    let x := complex.crossingMarks _ M.orientation M.marking c
    [x.1, x.2.1, x.2.2.1, x.2.2.2]
  | .inr (.inl j) => [(M.arcs.get j).1, (M.arcs.get j).2]
  | .inr (.inr _) => []

/-- The complex of one tensor factor. -/
noncomputable def factor : M.Position → complex.Piece M.Mark n
  | .inl c => complex.crossingPiece n _ M.orientation M.marking c
  | .inr (.inl j) => complex.Piece.ofFactorization
      (arcFactorizationB n (M.arcs.get j).2 (M.arcs.get j).1)
  | .inr (.inr _) => complex.Piece.ofFactorization (loopFactor M.Mark n)

/-- The basis of the complex of one tensor factor. -/
noncomputable def genEquiv : ∀ r, FactorGen n (M.kind r) ≃ Σ i, ((M.factor n r).2.X i).Gen
  | .inl _ => crossingGenEquiv n _ _ _ _ _
  | .inr (.inl j) => singleGenEquiv (arcFactorizationB n (M.arcs.get j).2 (M.arcs.get j).1)
  | .inr (.inr _) => singleGenEquiv (loopFactor M.Mark n)

/-- The place of a tensor factor in the tensor product: crossings first, then arcs, then
circles. -/
def positionEquiv :
    M.Position ≃ Fin (M.code.numCrossings + (M.arcs.length + M.marking.marklessLoops.length)) :=
  ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv

/-- The factors of the complex of a marked diagram in the order of their places. -/
theorem pieces_eq :
    complex.pieces n M.code M.orientation M.marking =
      List.ofFn fun r => M.factor n (M.positionEquiv.symm r) := by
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
abbrev Index : Type := ∀ r : M.Position, FactorGen n (M.kind r)

/-- The chains of a marked diagram, in all degrees and both parities. -/
abbrev Chain : Type := M.Index n →₀ MvPolynomial M.Mark ℚ

/-- The tensor product of all factors, over the polynomial ring in all marks. -/
noncomputable abbrev tensorProduct : complex.Piece M.Mark n :=
  complex.Piece.tensorList (complex.pieces n M.code M.orientation M.marking)

/-- The basis of the complex of a marked diagram by the choices of a basis element in every tensor
factor: crossings, then arcs, then circles without marks.  The choice `γ` is sent to the basis
element of the right-bracketed tensor product that is the tensor product of the chosen elements, in
the degree that is the sum of theirs.

See more: khovanov-rozansky-matrix-factorizations-i p.82
Convention: auxiliary, as `KhovanovRozansky.LinkMarking.indexEquiv` for links. -/
noncomputable def indexEquiv : M.Index n ≃ Σ i, ((M.tensorProduct n).2.X i).Gen :=
  (((Equiv.piCongrRight (M.genEquiv n)).trans
    (Equiv.piCongrLeft' (fun r => Σ i, ((M.factor n r).2.X i).Gen)
      (M.positionEquiv.trans (finCongr (List.length_ofFn
        (f := fun r => M.factor n (M.positionEquiv.symm r))).symm)))).trans
    ((Equiv.piCongrRight fun r => Equiv.cast
      (congrArg (fun P : complex.Piece M.Mark n => Σ i, (P.2.X i).Gen)
        (List.get_ofFn (fun r => M.factor n (M.positionEquiv.symm r)) r).symm)).trans
      (tensorListIndexEquiv (List.ofFn fun r => M.factor n (M.positionEquiv.symm r))))).trans
    (Equiv.cast (congrArg
      (fun l => Σ i, ((complex.Piece.tensorList l).2.X i).Gen) (M.pieces_eq n).symm))

/-- The differential of the factorizations that are the terms of the complex. -/
noncomputable def factorDifferential : M.Chain n →ₗ[MvPolynomial M.Mark ℚ] M.Chain n :=
  Finsupp.linearCombination (MvPolynomial M.Mark ℚ) fun γ =>
    let x := M.indexEquiv n γ
    Finsupp.mapDomain (fun g => (M.indexEquiv n).symm ⟨x.1, g⟩)
      (((M.tensorProduct n).2.X x.1).basis.repr
        (((M.tensorProduct n).2.X x.1).d (((M.tensorProduct n).2.X x.1).basis x.2)))

/-- The differential of the complex, from each term to the next. -/
noncomputable def edgeDifferential : M.Chain n →ₗ[MvPolynomial M.Mark ℚ] M.Chain n :=
  Finsupp.linearCombination (MvPolynomial M.Mark ℚ) fun γ =>
    let x := M.indexEquiv n γ
    Finsupp.mapDomain (fun g => (M.indexEquiv n).symm ⟨x.1 + 1, g⟩)
      (((M.tensorProduct n).2.X (x.1 + 1)).basis.repr
        (((M.tensorProduct n).2.d x.1 (x.1 + 1)).1 (((M.tensorProduct n).2.X x.1).basis x.2)))

/-- The chain lies in parity `p`, cohomological degree `i` and internal degree `j`. -/
def HasTridegree (p : ZMod 2) (i j : ℤ) (v : M.Chain n) : Prop :=
  ∀ γ, ∀ u ∈ (v γ).support,
    ((M.tensorProduct n).2.X (M.indexEquiv n γ).1).parity (M.indexEquiv n γ).2 = p ∧
      (M.indexEquiv n γ).1 = i ∧
      ((M.tensorProduct n).2.X (M.indexEquiv n γ).1).deg (M.indexEquiv n γ).2 +
        2 * (u.degree : ℕ) = j

/-- The element of the `i`-th term of the complex with the coefficients of the chain there. -/
noncomputable def element (i : ℤ) (v : M.Chain n) : ((M.tensorProduct n).2.X i).carrier :=
  ((M.tensorProduct n).2.X i).basis.repr.symm
    (Finsupp.comapDomain (fun g => (M.indexEquiv n).symm ⟨i, g⟩) v
      fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj ((M.indexEquiv n).symm.injective h)).2)

open Classical in
/-- The map that takes the basis element `g` of the factor `r` to `g'` and the others to zero,
tensored with the identities of the other factors; the sign is that of passing the factors before
`r`. -/
noncomputable def replaceGen (r : M.Position) (g g' : FactorGen n (M.kind r)) :
    M.Chain n →ₗ[MvPolynomial M.Mark ℚ] M.Chain n :=
  Finsupp.linearCombination (MvPolynomial M.Mark ℚ) fun γ =>
    if γ r = g then
      (paritySign ((LinkMarking.genParity n (M.kind r) g + LinkMarking.genParity n (M.kind r) g') *
          ∑ s, if M.positionEquiv s < M.positionEquiv r then
            LinkMarking.genParity n (M.kind s) (γ s) else 0) *
        ((LinkMarking.genHeight n (M.kind r) g' - LinkMarking.genHeight n (M.kind r) g) *
          ∑ s, if M.positionEquiv s < M.positionEquiv r then
            LinkMarking.genHeight n (M.kind s) (γ s) else 0).negOnePow : ℤ) •
        Finsupp.single (Function.update γ r g') 1
    else 0

/-- Putting in the odd generator of an arc in place of `1`, from the left. -/
noncomputable def arcUp (j : Fin M.arcs.length) : M.Chain n →ₗ[MvPolynomial M.Mark ℚ] M.Chain n :=
  M.replaceGen n (.inr (.inl j)) (0 : Fin 2) (1 : Fin 2)

/-- The basis element `1` in every factor: the oriented resolution with its element `1` at the
crossings, `1` on the arcs. -/
def IsBase (γ : M.Index n) : Prop :=
  (∀ c, (show Bool × (Fin 2 ⊕ Fin 2) from γ (.inl c)) = (false, Sum.inl 0)) ∧
    ∀ j, (show Fin 2 from γ (.inr (.inl j))) = 0

end MarkedCode

section Maps

variable {M N : MarkedCode ε} (R : M.Mark → N.Mark → Prop) (Q : M.Position → N.Position → Prop)
  (n : ℕ)

/-- The map `f`, of parity `p` and cohomological degree `h`, is an identity of the factors `r` and
`s`, tensored with a map of the other factors: it passes the exchanges of basis elements there, with
the signs of the two gradings. -/
def IsIdentityAt (p : ZMod 2) (h : ℤ) (f : M.Chain n →ₗ[ℚ] N.Chain n) (r : M.Position)
    (s : N.Position) : Prop :=
  ∀ (e : M.kind r = N.kind s) (g g' : FactorGen n (M.kind r)) (v : M.Chain n),
    f (M.replaceGen n r g g' v) =
      (paritySign (p * (LinkMarking.genParity n (M.kind r) g +
          LinkMarking.genParity n (M.kind r) g')) *
        (h * (LinkMarking.genHeight n (M.kind r) g' -
          LinkMarking.genHeight n (M.kind r) g)).negOnePow : ℤ) •
        N.replaceGen n s (e ▸ g) (e ▸ g') (f v)

/-- The map takes the variables of related marks to each other. -/
def IsLinearOver (f : M.Chain n →ₗ[ℚ] N.Chain n) : Prop :=
  ∀ x y, R x y → ∀ v, f ((MvPolynomial.X x : MvPolynomial M.Mark ℚ) • v) =
    (MvPolynomial.X y : MvPolynomial N.Mark ℚ) • f v

/-- The map has the form `1 ⊗ F`, of parity `p` and cohomological degree `h`, with the identity of
the factors that `Q` relates, and it is linear over the marks that `R` relates. -/
def IsOutsideLinear (p : ZMod 2) (h : ℤ) (f : M.Chain n →ₗ[ℚ] N.Chain n) : Prop :=
  IsLinearOver R n f ∧ ∀ r s, Q r s → IsIdentityAt n p h f r s

/-- The map has parity `p`, cohomological degree `h` and internal degree `q`. -/
def IsHomogeneous (p : ZMod 2) (h q : ℤ) (f : M.Chain n →ₗ[ℚ] N.Chain n) : Prop :=
  ∀ e i j v, M.HasTridegree n e i j v → N.HasTridegree n (e + p) (i + h) (j + q) (f v)

/-- The factors `r` and `s` lie outside, where the diagrams agree: they are crossings or arcs, and
their end marks are related, in their order. -/
def AreOutside (r : M.Position) (s : N.Position) : Prop :=
  M.ends r ≠ [] ∧ List.Forall₂ R (M.ends r) (N.ends s)

/-- The map has the form `1 ⊗ F`, where `1` is the identity of the part of the diagrams whose marks
`R` relates and `F` is a morphism of the complexes of factorizations of the other parts: it commutes
with the differentials of factorizations up to the sign of its parity, and with those of the
complexes up to a homotopy of factorizations of the same form.  As a map from `C(D)` to `C(D')` it
has the parity `p` and the internal degree `q`.  Chains are written without the shifts `⟨1⟩` of the
crossings, so that the parity on chains is `e`.

See more: khovanov-rozansky-matrix-factorizations-i p.82
See more: khovanov-rozansky-matrix-factorizations-i p.81
See more: khovanov-rozansky-matrix-factorizations-i p.43
Convention: auxiliary, on chains: `C(D)` is the tensor product of the parts of `D`, so a morphism of one part gives a morphism of the whole. -/
def IsInsideMap (p : ZMod 2) (q : ℤ) (f : M.Chain n →ₗ[ℚ] N.Chain n) : Prop :=
  let e := p + M.code.numCrossings + N.code.numCrossings
  IsOutsideLinear R (AreOutside R) n e 0 f ∧ IsHomogeneous n e 0 q f ∧
  (∀ v, N.factorDifferential n (f v) = paritySign e • f (M.factorDifferential n v)) ∧
  ∃ K, IsOutsideLinear R (AreOutside R) n (e + 1) 1 K ∧ IsHomogeneous n (e + 1) 1 (q - (n + 1)) K ∧
    ∀ v, N.edgeDifferential n (f v) - f (M.edgeDifferential n v) =
      N.factorDifferential n (K v) + paritySign e • K (M.factorDifferential n v)

/-- The map is zero in the homotopy category of complexes over the homotopy category of
factorizations, with homotopies of the form `1 ⊗ F`. -/
def IsNullHomotopic (f : M.Chain n →ₗ[ℚ] N.Chain n) : Prop :=
  ∃ η K, IsOutsideLinear R Q n 0 1 η ∧ IsHomogeneous n 0 (-1) 0 η ∧
    (∀ v, N.factorDifferential n (η v) = η (M.factorDifferential n v)) ∧
    IsOutsideLinear R Q n 1 0 K ∧ IsHomogeneous n 1 0 (-(n + 1 : ℤ)) K ∧
    ∀ v, f v = N.edgeDifferential n (η v) + η (M.edgeDifferential n v) +
      (N.factorDifferential n (K v) + K (M.factorDifferential n v))

/-- The map has the form `1 ⊗ F`, where `1` is the identity of the part of the diagrams whose marks
`R` relates and `F` is an isomorphism, of degree zero, of the other parts in the homotopy category
of complexes over the homotopy category of factorizations.

See more: khovanov-rozansky-matrix-factorizations-i p.99
See more: khovanov-rozansky-matrix-factorizations-i p.82
Convention: the isomorphism of a Reidemeister move, on chains; `C(D)` is the tensor product of the parts inside and outside the disc of the move. -/
def IsInsideIso (f : M.Chain n →ₗ[ℚ] N.Chain n) : Prop :=
  IsInsideMap R n 0 0 f ∧ ∃ g, IsInsideMap (flip R) n 0 0 g ∧
    IsNullHomotopic (fun x x' => x = x' ∧ ∃ y, R x y) (fun r r' => r = r' ∧ ∃ s, AreOutside R r s) n
      (g ∘ₗ f - LinearMap.id) ∧
    IsNullHomotopic (fun y y' => y = y' ∧ ∃ x, R x y) (fun s s' => s = s' ∧ ∃ r, AreOutside R r s) n
      (f ∘ₗ g - LinearMap.id)

/-- The map erases a mark: the two marks at the ends of the arc `j` become equal, on this arc `1`
goes to `1` and the odd generator to zero, and all other factors are kept. -/
def IsErasing (f : M.Chain n →ₗ[ℚ] N.Chain n) : Prop :=
  IsLinearOver R n f ∧ ∃ j : Fin M.arcs.length,
    (M.arcs.get j).1 ≠ (M.arcs.get j).2 ∧ (∃ y, R (M.arcs.get j).1 y ∧ R (M.arcs.get j).2 y) ∧
    (∀ r s, r ≠ .inr (.inl j) → AreOutside R r s → IsIdentityAt n 0 0 f r s) ∧
    (∀ v, f (M.arcUp n j v) = 0) ∧
    ∀ γ γ', M.IsBase n γ → N.IsBase n γ' → f (Finsupp.single γ 1) = Finsupp.single γ' 1

/-- The map adds a mark: it is a morphism, linear over the variables of the end points, and erasing
the mark again gives the identity. -/
def IsAdding (f : M.Chain n →ₗ[ℚ] N.Chain n) : Prop :=
  IsInsideMap (fun x y => ∃ p, x = M.marking.boundaryMark _ p ∧ y = N.marking.boundaryMark _ p)
    n 0 0 f ∧ ∃ g, IsErasing (flip R) n g ∧ g ∘ₗ f = LinearMap.id

/-- The map is the unit `ι`, up to sign, tensored with the identity outside: `1` goes to the unit of
the new circle, the element `1` times the odd generator of its arc from the one mark to itself. -/
def IsUnitMap (f : M.Chain n →ₗ[ℚ] N.Chain n) : Prop :=
  ∃ (j : Fin N.arcs.length) (y : N.Mark) (c : ℚ), (∀ x, ¬ R x y) ∧ N.arcs.get j = (y, y) ∧
    (c = 1 ∨ c = -1) ∧ ∀ γ γ', M.IsBase n γ → N.IsBase n γ' →
      f (Finsupp.single γ 1) = c • N.arcUp n j (Finsupp.single γ' 1)

/-- The map is the trace `ε`, tensored with the identity outside: on the circle that disappears, one
mark `x` and the arc from it to itself, `xⁿ⁻¹` goes to `ζ = ±1 / (n + 1)`, the value that makes
`εη = ±Id`, and the other powers go to zero. -/
def IsTraceMap (f : M.Chain n →ₗ[ℚ] N.Chain n) : Prop :=
  ∃ (j : Fin M.arcs.length) (x : M.Mark) (ζ : ℚ), (∀ y, ¬ R x y) ∧ M.arcs.get j = (x, x) ∧
    (ζ * ((n : ℚ) + 1) = 1 ∨ ζ * ((n : ℚ) + 1) = -1) ∧
    ∀ γ γ', M.IsBase n γ → N.IsBase n γ' → ∀ k : ℕ,
      let v : M.Chain n := Finsupp.single γ (MvPolynomial.X x ^ k)
      f v = 0 ∧ f (M.arcUp n j v) = if k + 1 = n then ζ • Finsupp.single γ' 1 else 0

/-- The map is `η` for the polynomial `r`, up to sign, tensored with the identity outside: with the
four boundary marks `x₁, …, x₄`, the arcs from `x₄` to `x₁` and from `x₂` to `x₃` become those from
`x₂` to `x₁` and from `x₄` to `x₃`, and the map is given on `1, a₁a₂` and on `a₁, a₂` by the
matrices of `saddleMap` at `r`; in their bases the product of two odd generators has the second arc
first. -/
def IsSaddleMap (r : MvPolynomial (Fin 4) ℚ) (f : M.Chain n →ₗ[ℚ] N.Chain n) : Prop :=
  ∃ (j₁ j₂ : Fin M.arcs.length) (j₁' j₂' : Fin N.arcs.length) (x : Fin 4 → M.Mark)
    (y : Fin 4 → N.Mark) (c : ℚ), (c = 1 ∨ c = -1) ∧ j₁ ≠ j₂ ∧ j₁' ≠ j₂' ∧ (∀ i, R (x i) (y i)) ∧
    M.arcs.get j₁ = (x 3, x 0) ∧ M.arcs.get j₂ = (x 1, x 2) ∧
    N.arcs.get j₁' = (y 1, y 0) ∧ N.arcs.get j₂' = (y 3, y 2) ∧
    ∀ γ γ', M.IsBase n γ → N.IsBase n γ' →
      let η₀ (i j : Fin 2) := MvPolynomial.rename y ((saddleMatrices n r).1 i j)
      let η₁ (i j : Fin 2) := MvPolynomial.rename y ((saddleMatrices n r).2 i j)
      let v : M.Chain n := Finsupp.single γ 1
      let w : N.Chain n := Finsupp.single γ' 1
      let a := M.arcUp n
      let b := N.arcUp n
      f v = c • (η₀ 0 0 • b j₁' w + η₀ 1 0 • b j₂' w) ∧
        f (a j₂ (a j₁ v)) = c • (η₀ 0 1 • b j₁' w + η₀ 1 1 • b j₂' w) ∧
        f (a j₁ v) = c • (η₁ 0 0 • w + η₁ 1 0 • b j₂' (b j₁' w)) ∧
        f (a j₂ v) = c • (η₁ 0 1 • w + η₁ 1 1 • b j₂' (b j₁' w))

/-- The map of chains is one assigned to a change of kind `k` of the picture, where `R` relates the
marks that stay, or to a change of the marks alone if there is no `k`.

* For an isotopy of the plane and a Reidemeister move it is an isomorphism of the parts inside the
  disc of the move, tensored with the identity of the part outside.
* For the birth of a circle, the death of a circle and a saddle it is `ι`, `ε` or `η`, tensored with
  the identity outside.
* When a mark is erased it is the isomorphism of mark removal, and an inverse of it when a mark is
  added.

See more: khovanov-rozansky-matrix-factorizations-i p.99
See more: khovanov-rozansky-matrix-factorizations-i p.97
See more: khovanov-rozansky-matrix-factorizations-i p.35
Convention: on chains, where any isomorphism inside may be taken for a Reidemeister move; `ι`, `ε` and `η` are taken up to sign, with `ζ = ±1/(n+1)` and any `r` of degree `n - 2`, as in `saddleMap`. -/
def IsAssignedMap (k : Option Knot.MoveKind) (f : M.Chain n →ₗ[ℚ] N.Chain n) : Prop :=
  match k with
  | none => IsErasing R n f ∨ IsAdding R n f
  | some .isotopy | some .reidemeister => IsInsideIso R n f
  | some .birth => IsInsideMap R n 1 (1 - n) f ∧ IsUnitMap R n f
  | some .death => IsInsideMap R n 1 (1 - n) f ∧ IsTraceMap R n f
  | some .saddle => IsInsideMap R n 1 (n - 1) f ∧
    ∃ r, MvPolynomial.IsWeightedHomogeneous (fun _ => 2) r (2 * n - 4 : ℤ) ∧ IsSaddleMap R n r f

end Maps

/-- The complex `C(D)` of a marked diagram, an object of `K_w`: the tensor product of the complexes
of its crossings and of the factorizations of its arcs and of its circles without marks, with a
shift `⟨1⟩` for every crossing.

See more: khovanov-rozansky-matrix-factorizations-i p.83
See more: khovanov-rozansky-matrix-factorizations-i p.84
Convention: p.82 has no `⟨1⟩` for a crossing, but p.84 writes it for a kink, and p.83 needs it: without it a kink would change the parity, so that `C(D)` would not be an invariant and the cyclic degree of link homology not the number of components. -/
noncomputable def MarkedCode.complex (M : MarkedCode ε) (n : ℕ) : Kw n ε :=
  (Kw.shift (M.code.numCrossings, 0)).obj ((Kw.ofComplex n ε).obj
    (KhovanovRozansky.complex n M.code M.orientation M.marking ε M.out_eq))

/-- The morphism `φ : C(D) → C(D')⟨p⟩{q}` of `K_w`, for `s = (p, q)`, is the class of the map `f` of
chains: of a chain map whose terms are the classes of homomorphisms with the values of `f`. -/
def IsClass {M N : MarkedCode ε} {n : ℕ} {s : ZMod 2 × ℤ}
    (φ : ShiftedHom (M.complex n) (N.complex n) s) (f : M.Chain n →ₗ[ℚ] N.Chain n) : Prop :=
  let X := (M.complex n).as
  let Y := ((Kw.shift s).obj (N.complex n)).as
  ∃ ψ : X ⟶ Y, φ = (Kw.ofComplex n ε).map ψ ∧
    ∀ i, ∃ u : (X.X i).as ⟶ (Y.X i).as, ψ.f i = (toHmfAll _ n _).map u ∧
      ∀ v, u.1 (M.element n i v) = N.element n i (f v)

/-- The shift `⟨p⟩{q}` in the map of a change of kind `k`: `⟨1⟩{n - 1}` for the birth and the death
of a circle, `⟨1⟩{1 - n}` for a saddle, and none for the other changes. -/
def stepShift (n : ℕ) (k : Option Knot.MoveKind) : ZMod 2 × ℤ :=
  match k with
  | some .birth | some .death => (1, n - 1)
  | some .saddle => (1, 1 - n)
  | some .isotopy | some .reidemeister | none => 0

/-- The morphism `φ : C(D) → C(D')⟨p⟩{q}` of `K_w` is one assigned to the step `s` of a movie from
the marked diagram `D` to the marked diagram `D'`: the class of a map of chains assigned to the
change of the picture, an isomorphism for a Reidemeister move and `ι`, `ε` or `η` for the birth of a
circle, the death of a circle and a saddle.

See more: khovanov-rozansky-matrix-factorizations-i p.99
See more: khovanov-rozansky-matrix-factorizations-i p.97
Convention: the `⟨1⟩` of a crossing, which is not in the source on p.82, is part of `C(D)`. -/
def IsStepMap (n : ℕ) {F G : Frame ε} (s : Step F G)
    (φ : ShiftedHom (F.diagram.complex n) (G.diagram.complex n) (stepShift n s.kind)) : Prop :=
  ∃ f, IsAssignedMap s.marks n s.kind f ∧ IsClass φ f

/-- The morphism `φ` from the complex of the first frame to the shifted complex of the last frame is
the composite, in their order, of maps assigned to the steps of the movie. -/
def Movie.IsComposite (n : ℕ) {F : Frame ε} : ∀ {G : Frame ε}, Movie F G → ∀ {t : ZMod 2 × ℤ},
    ShiftedHom (F.diagram.complex n) (G.diagram.complex n) t → Prop
  | _, @Quiver.Path.nil _ (movieQuiver _) _, t, φ => ∃ h : t = 0, φ = ShiftedHom.mk₀ t h (𝟙 _)
  | _, @Quiver.Path.cons _ (movieQuiver _) _ E _ z s, t, φ =>
    ∃ (r : ZMod 2 × ℤ) (h : stepShift n s.kind + r = t)
      (ψ : ShiftedHom (F.diagram.complex n) (E.diagram.complex n) r) (χ : _),
      Movie.IsComposite n z ψ ∧ IsStepMap n s χ ∧ φ = ψ.comp χ h

/-- The morphism `φ : C(D₀) → C(D₁)⟨υ₁(S)⟩{υ₂(S)}` of `K_w` is a map `C(z)` of the movie `z` from
`D₀` to `D₁`, which presents the cobordism `S`: the composite of maps assigned to the steps of `z`.

See more: khovanov-rozansky-matrix-factorizations-i p.100 -/
def Movie.IsMap (n : ℕ) {F G : Frame ε} (z : Movie F G) (S : TangleCobordism F.tangle G.tangle)
    (φ : ShiftedHom (F.diagram.complex n) (G.diagram.complex n)
      (S.parityShift, S.degreeShift n)) : Prop :=
  z.Presents S ∧ z.IsComposite n φ

end FurtherTheorems.TangleMovie
