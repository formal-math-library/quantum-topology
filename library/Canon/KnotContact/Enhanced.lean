/-
Enhanced knot contact homology.
-/
import Canon.KnotContact.LinkWord
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Enhanced knot contact homology

For generic data on `Λ_K ∪ Λ_p` the KCH-triple is the lowest degree Legendrian contact homology
of the summands `(K, K)`, `(K, p)` and `(p, K)`, supported in degrees `≥ 0`, `≥ 0` and `≥ 1`, and
the product counts rigid discs with two positive punctures.  Every element of lowest degree is a
cycle, so the homology there is a cokernel.  All the discs that enter in those degrees
have their other chords pure of degree `0`, apart from one mixed chord in the differential of a
mixed chord.  The product is defined in all degrees, on words with one mixed chord, and the
triple uses it in the lowest ones.

## Main definitions

* `KnotContact.IsRegularLinkStructure K p J`: generic data.
* `KnotContact.EnhancedKCHData K`: the triple of `K` with its product, computed from generic data.
* `KnotContact.EnhancedKCHData.RingKK`, `ModKp`, `ModPK`: the ring and the modules of the triple.
* `KnotContact.EnhancedKCHData.mu`: the product on chains.
* `KnotContact.EnhancedKCHData.IsomorphicFixingTorus`: isomorphism of enhanced triples.
-/

noncomputable section

namespace KnotContact

/-- Far away in `ℝ³` the structure is the standard one, `(v, w) ↦ (w/‖p‖, -‖p‖ v)` at `(q, p)`. -/
def IsStandardAtInfinity (J : Phase → Phase →L[ℝ] Phase) : Prop :=
  ∃ R : ℝ, ∀ x : Phase, x.2 ≠ 0 → R ≤ ‖x.1‖ → ∀ v : Phase,
    J x v = (‖x.2‖⁻¹ • v.2, -(‖x.2‖ • v.1))

variable (K : SpaceKnot) (p : Space) (J : Phase → Phase →L[ℝ] Phase)

/-- Generic data for the link of the conormal torus of `K` and the fibre sphere over `p`: `p` is
off the knot, the chords are nondegenerate, and `J` is a cylindrical structure, standard far away
in `ℝ³`, for which every disc with one positive puncture, and every disc of the shape counted by
the product, is regular.

See more: ens-complete-knot-invariant p.17
Convention: genericity is read as the transversality that the definitions use; as `ST*ℝ³` is not compact, `J` is asked to be `(v, w) ↦ (w/‖p‖, -‖p‖ v)` where `‖q‖` is large, as for one conormal torus. -/
structure IsRegularLinkStructure : Prop where
  /-- The point is off the knot. -/
  notMem : ∀ s, K 0 s ≠ p
  /-- The chords are nondegenerate. -/
  nondegenerate : HasNondegenerateLinkChords K p
  /-- The structure is cylindrical. -/
  cylindrical : IsCylindrical J
  /-- Far away in `ℝ³` it is the standard structure. -/
  standard_at_infinity : IsStandardAtInfinity J
  /-- The discs are regular. -/
  regular : ∀ D : LinkDisc K p J, D.IsDifferentialShape ∨ D.IsProductShape → D.IsRegular

variable {K p J}

/-- The value `x` is the signed count of the discs that satisfy `P`: they are finitely many up to
the symmetries, the same discs having the same sign and word, and `x` is the sum of their signs at
their words, `W D w` saying that `w` is the word of `D`. -/
def IsSignedCount (cap cocap : LinkChord K p → EndOperator) (P : LinkDisc K p J → Prop) {V : Type}
    (W : LinkDisc K p J → V → Prop) {M : Type} [AddCommGroup M] (single : V → M) (x : M) : Prop :=
  ∃ (n : ℕ) (D : Fin n → LinkDisc K p J) (σ : Fin n → ℤˣ) (w : Fin n → V),
    (∀ i, P (D i) ∧ (D i).HasSign cap cocap (σ i) ∧ W (D i) (w i)) ∧
    (∀ i j, (D i).IsSame (D j) → i = j) ∧
    (∀ E, P E → ∃ i, (D i).IsSame E ∧ E.HasSign cap cocap (σ i) ∧ W E (w i)) ∧
    x = ∑ i, (σ i : ℤ) • single (w i)

variable (K p) in
/-- The chords to `K` from `K` of degree `k`. -/
abbrev PureChord (k : ℕ) : Type :=
  {c : LinkChord K p // c.IsPure ∧ c.degree = k}

variable (K p) in
/-- The chords to `K` from `p` of degree `k`. -/
abbrev ToKnotChord (k : ℕ) : Type :=
  {c : LinkChord K p // c.IsToKnot ∧ c.degree = k}

variable (K p) in
/-- The chords to `p` from `K` of degree `k`. -/
abbrev FromKnotChord (k : ℕ) : Type :=
  {c : LinkChord K p // c.IsFromKnot ∧ c.degree = k}

variable (K p) in
/-- The chords to `K` from `K`, of all degrees. -/
abbrev AnyPureChord : Type :=
  {c : LinkChord K p // c.IsPure}

variable (K p) in
/-- The chords to `K` from `p`, of all degrees. -/
abbrev AnyToKnotChord : Type :=
  {c : LinkChord K p // c.IsToKnot}

variable (K p) in
/-- The chords to `p` from `K`, of all degrees. -/
abbrev AnyFromKnotChord : Type :=
  {c : LinkChord K p // c.IsFromKnot}

/-- The element of the free algebra that a word gives. -/
def wordElement {A : Type} (w : ChordWord A) : ChordAlgebra A :=
  MonoidAlgebra.of ℤ _ w

/-- The element of a free module over the free algebra in degree `0` that a mixed chord and a
word give. -/
def mixedElement {A B : Type} (v : B × ChordWord A) : B →₀ ChordAlgebra A :=
  Finsupp.single v.1 (wordElement v.2)

section Triple

variable {A₀ A₁ B B' : Type}

/-- The free algebra in degree `0` modulo the two-sided ideal of the values `dA` of the
differential. -/
def CokernelRing (dA : A₁ → ChordAlgebra A₀) : Type :=
  RingQuot fun a b : ChordAlgebra A₀ => ∃ c, a = dA c ∧ b = 0

instance (dA : A₁ → ChordAlgebra A₀) : Ring (CokernelRing dA) :=
  RingQuot.instRing _

/-- The map of the free algebra in degree `0` onto the cokernel ring. -/
def toCokernelRing (dA : A₁ → ChordAlgebra A₀) : ChordAlgebra A₀ →+* CokernelRing dA :=
  RingQuot.mkRingHom _

/-- The values `dB` of the differential, coefficients on the left of the mixed chords, in the free
left module over the cokernel ring. -/
def leftRelations (dA : A₁ → ChordAlgebra A₀) (dB : B' → B →₀ ChordAlgebra A₀) :
    Submodule (CokernelRing dA) (B →₀ CokernelRing dA) :=
  Submodule.span _ (Set.range fun c => (dB c).mapRange (toCokernelRing dA) (map_zero _))

/-- The values `dC` of the differential, coefficients on the right of the mixed chords, in the
free right module over the cokernel ring. -/
def rightRelations (dA : A₁ → ChordAlgebra A₀) (dC : B' → B →₀ ChordAlgebra A₀) :
    Submodule (CokernelRing dA)ᵐᵒᵖ (B →₀ CokernelRing dA) :=
  Submodule.span _ (Set.range fun c => (dC c).mapRange (toCokernelRing dA) (map_zero _))

/-- The homology in the lowest degree of the words that end in a mixed chord. -/
abbrev LeftHomology (dA : A₁ → ChordAlgebra A₀) (dB : B' → B →₀ ChordAlgebra A₀) : Type :=
  (B →₀ CokernelRing dA) ⧸ leftRelations dA dB

/-- The homology in the lowest degree of the words that begin with a mixed chord. -/
abbrev RightHomology (dA : A₁ → ChordAlgebra A₀) (dC : B' → B →₀ ChordAlgebra A₀) : Type :=
  (B →₀ CokernelRing dA) ⧸ rightRelations dA dC

/-- The class in the left module of a combination of mixed chords with coefficients in the free
algebra on their left. -/
def leftClass (dA : A₁ → ChordAlgebra A₀) (dB : B' → B →₀ ChordAlgebra A₀)
    (x : B →₀ ChordAlgebra A₀) : LeftHomology dA dB :=
  Submodule.Quotient.mk (x.mapRange (toCokernelRing dA) (map_zero _))

/-- The class in the right module of a combination of mixed chords with coefficients in the free
algebra on their right. -/
def rightClass (dA : A₁ → ChordAlgebra A₀) (dC : B' → B →₀ ChordAlgebra A₀)
    (x : B →₀ ChordAlgebra A₀) : RightHomology dA dC :=
  Submodule.Quotient.mk (x.mapRange (toCokernelRing dA) (map_zero _))

/-- The product of a combination of chords to `K` from `p`, coefficients on the left, and one of
chords to `p` from `K`, coefficients on the right: `(∑ r_a a, ∑ c s_c) ↦ ∑ r_a (a · c) s_c`. -/
def extendProduct {C : Type} (product : B → C → ChordAlgebra A₀)
    (x : B →₀ ChordAlgebra A₀) (y : C →₀ ChordAlgebra A₀) : ChordAlgebra A₀ :=
  x.sum fun a r => y.sum fun c s => r * product a c * s

/-- The image in the cokernel ring of the class `γ` of the torus, given by the exponents of `l`
and `m`. -/
def torusClass (dA : A₁ → ChordAlgebra A₀) (γ : Multiplicative (ℤ × ℤ)) : CokernelRing dA :=
  toCokernelRing dA (wordElement (Monoid.Coprod.inl γ))

/-- Two triples with products are isomorphic by maps that preserve the product and the map of
`ℤ[l^±1, m^±1]`.  Each is given by a ring `R` with this map, a left module `M`, a right module `N`
and the product: a ring isomorphism `f`, isomorphisms `g`, `h` of the modules over it, and
`f (μ (x, y)) = μ' (g x, h y)`. -/
def AreIsomorphicTriples {R R' M M' N N' : Type} [Ring R] [Ring R'] [AddCommGroup M] [Module R M]
    [AddCommGroup M'] [Module R' M'] [AddCommGroup N] [Module Rᵐᵒᵖ N] [AddCommGroup N']
    [Module R'ᵐᵒᵖ N'] (torus : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) →+* R)
    (product : M →+ N →+ R) (torus' : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) →+* R')
    (product' : M' →+ N' →+ R') : Prop :=
  ∃ (f : R ≃+* R') (g : M ≃+ M') (h : N ≃+ N'),
    (∀ r x, g (r • x) = f r • g x) ∧
      (∀ r y, h (MulOpposite.op r • y) = MulOpposite.op (f r) • h y) ∧
      (∀ t, f (torus t) = torus' t) ∧ ∀ x y, f (product x y) = product' (g x) (h y)

end Triple

/-- The pure chords of degree `0` among all pure chords, on the free algebras. -/
def fromDegreeZero : ChordAlgebra (PureChord K p 0) →+* ChordAlgebra (AnyPureChord K p) :=
  MonoidAlgebra.mapDomainRingHom ℤ (Monoid.Coprod.map (MonoidHom.id (Multiplicative (ℤ × ℤ)))
    (FreeMonoid.map fun c : PureChord K p 0 => (⟨c.1, c.2.1⟩ : AnyPureChord K p)))

open Classical in
/-- The free algebra on all pure chords onto its part of degree `0`: letters of degree `0` are
kept and the others are sent to zero. -/
def toDegreeZero : ChordAlgebra (AnyPureChord K p) →+* ChordAlgebra (PureChord K p 0) :=
  (MonoidAlgebra.lift ℤ (ChordAlgebra (PureChord K p 0)) (ChordWord (AnyPureChord K p))
    (Monoid.Coprod.lift
      ((MonoidAlgebra.of ℤ (ChordWord (PureChord K p 0))).comp Monoid.Coprod.inl)
      (FreeMonoid.lift fun c : AnyPureChord K p =>
        if h : c.1.degree = 0 then
          wordElement (Monoid.Coprod.inr (FreeMonoid.of (⟨c.1, c.2, h⟩ : PureChord K p 0)))
        else 0))).toRingHom

/-- A combination of mixed chords of one degree, with coefficients of degree `0`, among the
combinations in all degrees. -/
def fromLowest {P : LinkChord K p → Prop} {k : ℕ}
    (x : {c : LinkChord K p // P c ∧ c.degree = k} →₀ ChordAlgebra (PureChord K p 0)) :
    {c : LinkChord K p // P c} →₀ ChordAlgebra (AnyPureChord K p) :=
  (x.mapRange fromDegreeZero (map_zero _)).mapDomain fun c => ⟨c.1, c.2.1⟩

/-- The discs that `∂ c` counts: one positive puncture, at `c`, and dimension one with the
translation. -/
def IsDifferentialDisc (c : LinkChord K p) (D : LinkDisc K p J) : Prop :=
  D.IsDifferentialShape ∧ D.top = c ∧ D.dimension = 1

/-- The discs that the product of `a` and `c` counts: positive at `a` and last at `c`, negative at
pure chords, of dimension one with the translation. -/
def IsProductDisc (a c : LinkChord K p) (D : LinkDisc K p J) : Prop :=
  D.IsProductShape ∧ D.top = a ∧ (∀ i : Fin D.arity, (i : ℕ) + 1 = D.arity → D.chord i = c) ∧
    (∀ i : Fin D.arity, (i : ℕ) + 1 < D.arity → (D.chord i).IsPure) ∧ D.dimension = 1

open Classical in
/-- The cocapping operators of the chords to `p` from `K`, as a function on all chords; at the
others, where it is not used, the capping operator stands. -/
def insertedCocap (cap : LinkChord K p → EndOperator)
    (cocap : AnyFromKnotChord K p → EndOperator) (c : LinkChord K p) : EndOperator :=
  if h : c.IsFromKnot then cocap ⟨c, h⟩ else cap c

variable (N : ℝ → Space) (coord : LinkChord K p → Bool → ℝ × ℝ)

/-- The word of a disc all of whose arcs lie on `Λ_K`. -/
def HasPureWord (D : LinkDisc K p J) (w : ChordWord (PureChord K p 0)) : Prop :=
  ∃ (β : Fin (D.arity + 1) → Multiplicative (ℤ × ℤ)) (b : Fin D.arity → PureChord K p 0),
    D.HasKnotWord N coord 0 β (fun i => ⟨(b i).1, (b i).2.1⟩) ∧ w = alternatingWord β b

/-- The word of a disc whose last puncture is at the mixed chord `a` to `K` from `p`, of degree
`0`: the classes and pure chords before it, then `a`. -/
def HasToKnotWord (D : LinkDisc K p J)
    (w : ToKnotChord K p 0 × ChordWord (PureChord K p 0)) : Prop :=
  ∃ (m : ℕ) (_ : m + 1 = D.arity) (β : Fin (m + 1) → Multiplicative (ℤ × ℤ))
      (b : Fin m → PureChord K p 0),
    D.HasKnotWord N coord 0 β (fun i => ⟨(b i).1, (b i).2.1⟩) ∧ w.2 = alternatingWord β b ∧
      D.chord ⟨m, by omega⟩ = (w.1 : LinkChord K p)

/-- The word of a disc whose first puncture is at the mixed chord `a` to `p` from `K`, of degree
`1`: the chord `a`, then the classes and pure chords after it. -/
def HasFromKnotWord (D : LinkDisc K p J)
    (w : FromKnotChord K p 1 × ChordWord (PureChord K p 0)) : Prop :=
  ∃ (m : ℕ) (_ : m + 1 = D.arity) (β : Fin (m + 1) → Multiplicative (ℤ × ℤ))
      (b : Fin m → PureChord K p 0),
    D.HasKnotWord N coord 1 β (fun i => ⟨(b i).1, (b i).2.1⟩) ∧ w.2 = alternatingWord β b ∧
      D.chord ⟨0, by omega⟩ = (w.1 : LinkChord K p)

/-- The word of a disc counted by the product: the classes and pure chords along the arcs between
the two positive punctures. -/
def HasProductWord (D : LinkDisc K p J) (w : ChordWord (AnyPureChord K p)) : Prop :=
  ∃ (m : ℕ) (_ : m + 1 = D.arity) (β : Fin (m + 1) → Multiplicative (ℤ × ℤ))
      (b : Fin m → AnyPureChord K p),
    D.HasKnotWord N coord 0 β b ∧ w = alternatingWord β b

/-- Enhanced knot contact homology of an oriented knot in `ℝ³`, computed from generic data: the
KCH-triple of a ring with a map of `ℤ[l^±1, m^±1]` to it, a left module and a right module, and the
product `μ : R_Kp ⊗ R_pK → R_KK`.  The triple is the homology for the differential `dA`, `dB`, `dC`,
and `μ` is induced by the product of mixed chords; these count rigid discs, with signs by capping
operators and words by capping paths.

See more: ens-complete-knot-invariant p.13
See more: ens-complete-knot-invariant p.16
See more: ens-complete-knot-invariant p.7
Convention: fully noncommutative over `ℤ`, `U = 1`; Seifert longitude along `K`, right-handed meridian; spin structures of cone frames; lowest degree is all cycles, so only differentials one degree above enter; finite counts, a product on homology and its invariance are for theorems to prove. -/
structure EnhancedKCHData (K : SpaceKnot) where
  /-- The point off the knot. -/
  point : Space
  /-- The almost complex structure. -/
  acs : Phase → Phase →L[ℝ] Phase
  /-- The data are generic. -/
  isRegular : IsRegularLinkStructure K point acs
  /-- The Seifert normal field. -/
  normal : ℝ → Space
  /-- The capping paths. -/
  coord : LinkChord K point → Bool → ℝ × ℝ
  /-- They are capping paths. -/
  isEndCoordinates : IsEndCoordinates K normal point coord
  /-- The capping operators. -/
  cap : LinkChord K point → EndOperator
  /-- They are capping operators. -/
  isCapping : ∀ c, IsCapping acs c (cap c)
  /-- The cocapping operators of the chords to `p` from `K`, the only ones at which a counted
  disc has a finite positive puncture. -/
  cocap : AnyFromKnotChord K point → EndOperator
  /-- They are cocapping operators, coherent with the capping ones. -/
  isCocapping : ∀ c, IsCocapping acs c.1 (cocap c) ∧ AreCoherent acs c.1 (cap c.1) (cocap c)
  /-- The differential on the chords to `K` from `K` of degree `1`. -/
  dA : PureChord K point 1 → ChordAlgebra (PureChord K point 0)
  /-- It counts discs with one positive puncture. -/
  isCount_dA : ∀ c x, IsSignedCount cap (insertedCocap cap cocap)
    (IsDifferentialDisc (J := acs) c.1) (HasPureWord normal coord) wordElement x ↔ x = dA c
  /-- The differential on the chords to `K` from `p` of degree `1`. -/
  dB : ToKnotChord K point 1 → ToKnotChord K point 0 →₀ ChordAlgebra (PureChord K point 0)
  /-- It counts discs with one positive puncture. -/
  isCount_dB : ∀ c x, IsSignedCount cap (insertedCocap cap cocap)
    (IsDifferentialDisc (J := acs) c.1) (HasToKnotWord normal coord) mixedElement x ↔ x = dB c
  /-- The differential on the chords to `p` from `K` of degree `2`. -/
  dC : FromKnotChord K point 2 → FromKnotChord K point 1 →₀ ChordAlgebra (PureChord K point 0)
  /-- It counts discs with one positive puncture. -/
  isCount_dC : ∀ c x, IsSignedCount cap (insertedCocap cap cocap)
    (IsDifferentialDisc (J := acs) c.1) (HasFromKnotWord normal coord) mixedElement x ↔ x = dC c
  /-- The product of a chord to `K` from `p` and a chord to `p` from `K`. -/
  chordProduct : AnyToKnotChord K point → AnyFromKnotChord K point →
    ChordAlgebra (AnyPureChord K point)
  /-- It counts discs with two positive punctures. -/
  isCount_chordProduct : ∀ a c x, IsSignedCount cap (insertedCocap cap cocap)
    (IsProductDisc (J := acs) a.1 c.1) (HasProductWord normal coord) wordElement x ↔
      x = chordProduct a c
  /-- The map of `ℤ[l^±1, m^±1]` to the ring of the triple. -/
  torus : MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ)) →+* CokernelRing dA
  /-- It takes a class of the torus to the word of this class alone. -/
  torus_of : ∀ γ, torus (MonoidAlgebra.of ℤ _ γ) = torusClass dA γ
  /-- The product on the triple, if that of chains descends to it. -/
  product : Option (LeftHomology dA dB →+ RightHomology dA dC →+ CokernelRing dA)
  /-- It is the map that takes the classes of chains of lowest degree to the class of their
  product. -/
  product_eq_some_iff : ∀ μ, product = some μ ↔ ∀ x y, μ (leftClass dA dB x) (rightClass dA dC y) =
    toCokernelRing dA (toDegreeZero (extendProduct chordProduct (fromLowest x) (fromLowest y)))

namespace EnhancedKCHData

variable {K K' : SpaceKnot} (D : EnhancedKCHData K) (D' : EnhancedKCHData K')

/-- The ring `R_KK` of the KCH-triple: degree zero homology of the summand from `K` to `K`, the
free algebra on the chords of degree `0` and the classes, modulo the two-sided ideal of the
differential.

See more: ens-complete-knot-invariant p.13
Convention: degree zero is the lowest, so the homology there is the cokernel; words with mixed chords are first met in degree one and are cycles there; without finite counts the signed sums have no meaning, so they are a hypothesis, which the theorems assert of all generic data. -/
abbrev RingKK : Type :=
  CokernelRing D.dA

/-- The left `R_KK`-module `R_Kp`: degree zero homology of the summand to `K` from `p`.

See more: ens-complete-knot-invariant p.13
Convention: a word is a coefficient followed by its mixed chord; without finite counts the signed sums have no meaning, so they are a hypothesis, which the theorems assert of all generic data. -/
abbrev ModKp : Type :=
  (ToKnotChord K D.point 0 →₀ D.RingKK) ⧸ leftRelations D.dA D.dB

/-- The right `R_KK`-module `R_pK`: degree one homology of the summand to `p` from `K`.

See more: ens-complete-knot-invariant p.13
Convention: a word is its mixed chord followed by a coefficient; the right module is a left module over the opposite ring; without finite counts the signed sums have no meaning, so they are a hypothesis, which the theorems assert of all generic data. -/
abbrev ModPK : Type :=
  (FromKnotChord K D.point 1 →₀ D.RingKK) ⧸ rightRelations D.dA D.dC

/-- The product `μ` on words with one mixed chord, of all degrees, with values in the free algebra
on pure chords and classes: counts of discs with two positive punctures, extended by
`μ (c₁ a₁, a₂ c₂) = c₁ μ (a₁, a₂) c₂`.

See more: ens-complete-knot-invariant p.16
Convention: the bilinear map of combinations of words with one mixed chord, a combination being given by the coefficient of each mixed chord; coefficients `ℤ[H₁(Λ_K)]` do not commute with chords; defined where the counts exist, which the theorem asserts; that it descends to homology is part of the theorem. -/
def mu (x : AnyToKnotChord K D.point →₀ ChordAlgebra (AnyPureChord K D.point))
    (y : AnyFromKnotChord K D.point →₀ ChordAlgebra (AnyPureChord K D.point)) :
    ChordAlgebra (AnyPureChord K D.point) :=
  extendProduct D.chordProduct x y

/-- An isomorphism of the enhanced KCH-triples of two knots that preserves the product and is
the identity on `ℤ[l^±1, m^±1]`: both products exist on homology, and there are a ring isomorphism
`f` of the rings `R_KK` and isomorphisms `g` and `h` of the left and of the right modules over it
with `f (μ (x, y)) = μ' (g x, h y)`.

See more: ens-complete-knot-invariant p.13
See more: ens-complete-knot-invariant p.18
Convention: preserving the product is asked on all chains of lowest degree (there `μ` has degree `0`, so is read in the algebra of degree `0`); then both products descend, so only well-defined data are self-isomorphic; fixing every `l^i m^j` fixes the subring; data without counts are isomorphic to none. -/
def IsomorphicFixingTorus : Prop :=
  ∃ μ ∈ D.product, ∃ μ' ∈ D'.product,
    AreIsomorphicTriples (R := RingKK D) (M := ModKp D) (N := ModPK D) D.torus μ
      (R' := RingKK D') (M' := ModKp D') (N' := ModPK D') D'.torus μ'

end EnhancedKCHData

end KnotContact
