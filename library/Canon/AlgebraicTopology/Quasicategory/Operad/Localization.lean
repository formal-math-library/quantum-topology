import Canon.AlgebraicTopology.Quasicategory.Operad.MonoidalStructure

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

noncomputable section

namespace SSet

variable {C O : SSet.{u}}

/-- `D^⊗`, the *full suboperad spanned by* `D ⊆ C` (a predicate on vertices over `⟨1⟩`): the full
subcategory of `C^⊗` on the vertices `x` such that every inert edge `x → y` with `y` over `⟨1⟩`
ends in `D`.
See more: Lurie, Higher Algebra, §2.2.1, unnumbered (opening paragraph).
Catalogue: ht-con-full-suboperad-d-spanned-by-a-full-subcategory-d. -/
def fullSuboperad (q : C ⟶ finPointedNerve.{u}) (D : C _⦋0⦌ → Prop) : C.Subcomplex :=
  Subcomplex.largestWith C 0 fun x => ∀ e : C _⦋1⦌, C.δ 1 e = x → IsInertOver q e →
    q.app _ (C.δ 0 e) = finStarVertex 1 → D (C.δ 0 e)

/-- `a → b → c` is a *cofiber sequence* in `X`: a pushout square with `a → b`, `a → z`,
`z → c`, `b → c` and `z` a zero object (`c = cofib(a → b)`; `c = Σa` when `b` is zero).
See more: Lurie, Higher Algebra, Example 2.2.1.3, embedded definition.
Catalogue: ht-def-family-of-t-structures-compatible-with-a-cocartesian-fibrati. -/
def IsCofiberSequenceOf (X : SSet.{u}) (a b c : X _⦋0⦌) : Prop :=
  ∃ (z : X _⦋0⦌) (f'' : Edge a z) (g : Edge z c) (g'' : Edge a b) (f : Edge b c) (h : Edge a c)
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h),
    IsZeroVertex X z ∧ IsPushoutSquare τ₁ τ₂

/-- A *family of t-structures* `((C_X)_{≥0}, (C_X)_{≤0})` on the stable fibres `C_X` of
`p : C^⊗ → O^⊗` over the colours `X` (`pO(X) = ⟨1⟩`), recorded by the vertices of `C^⊗` in each
part; in each `C_X`: both parts closed under equivalences, `Σ(C_X)_{≥0} ⊆ (C_X)_{≥0}`,
`Ω(C_X)_{≤0} ⊆ (C_X)_{≤0}`, `Map(x, Ωy) ≃ ∗` for `x ≥ 0`, `y ≤ 0`, and every `c` in a cofiber
sequence `x → c → w` with `x ≥ 0`, `Σw ≤ 0`.
See more: Lurie, Higher Algebra, Example 2.2.1.3, embedded definition.
See more: Lurie, Higher Algebra, Example 2.2.1.3 (definition embedded in the example).
Catalogue: ht-def-family-of-t-structures-compatible-with-a-cocartesian-fibrati. -/
structure FibrewiseTStructure (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) where
  /-- The vertices `c` of `C^⊗` in `(C_{p(c)})_{≥0}`. -/
  connective : C _⦋0⦌ → Prop
  /-- The vertices `c` of `C^⊗` in `(C_{p(c)})_{≤0}`. -/
  coconnective : C _⦋0⦌ → Prop
  /-- Each fibre `C_X` over a colour is stable. -/
  stable (X : O _⦋0⦌) : pO.app _ X = finStarVertex 1 → IsStableCategory (fiber p X)
  /-- Both parts are closed under equivalences of `C_X`. -/
  closed (X : O _⦋0⦌) (e : (fiber p X) _⦋1⦌) : pO.app _ X = finStarVertex 1 →
    IsEquivalenceEdge e →
    (connective ((pullback.fst _ _ : fiber p X ⟶ C).app _ ((fiber p X).δ 1 e)) →
      connective ((pullback.fst _ _ : fiber p X ⟶ C).app _ ((fiber p X).δ 0 e))) ∧
    (coconnective ((pullback.fst _ _ : fiber p X ⟶ C).app _ ((fiber p X).δ 1 e)) →
      coconnective ((pullback.fst _ _ : fiber p X ⟶ C).app _ ((fiber p X).δ 0 e)))
  /-- `Σ(C_X)_{≥0} ⊆ (C_X)_{≥0}` and `Ω(C_X)_{≤0} ⊆ (C_X)_{≤0}` (`y = Σx`). -/
  shift (X : O _⦋0⦌) (x z y : (fiber p X) _⦋0⦌) : pO.app _ X = finStarVertex 1 →
    IsZeroVertex (fiber p X) z → IsCofiberSequenceOf (fiber p X) x z y →
    (connective ((pullback.fst _ _ : fiber p X ⟶ C).app _ x) →
      connective ((pullback.fst _ _ : fiber p X ⟶ C).app _ y)) ∧
    (coconnective ((pullback.fst _ _ : fiber p X ⟶ C).app _ y) →
      coconnective ((pullback.fst _ _ : fiber p X ⟶ C).app _ x))
  /-- `Map(x, w)` is contractible for `x ≥ 0` and `Σw = y ≤ 0`. -/
  orthogonal (X : O _⦋0⦌) (x w z y : (fiber p X) _⦋0⦌) : pO.app _ X = finStarVertex 1 →
    connective ((pullback.fst _ _ : fiber p X ⟶ C).app _ x) →
    coconnective ((pullback.fst _ _ : fiber p X ⟶ C).app _ y) → IsZeroVertex (fiber p X) z →
    IsCofiberSequenceOf (fiber p X) w z y → trivialFibrations (toUnit (homSpace (fiber p X) x w))
  /-- Each `c` sits in a cofiber sequence `x → c → w`, `x ≥ 0`, `Σw ≤ 0`. -/
  truncation (X : O _⦋0⦌) (c : (fiber p X) _⦋0⦌) : pO.app _ X = finStarVertex 1 →
    ∃ x w z y : (fiber p X) _⦋0⦌, connective ((pullback.fst _ _ : fiber p X ⟶ C).app _ x) ∧
      IsCofiberSequenceOf (fiber p X) x c w ∧ IsZeroVertex (fiber p X) z ∧
      IsCofiberSequenceOf (fiber p X) w z y ∧
      coconnective ((pullback.fst _ _ : fiber p X ⟶ C).app _ y)

namespace FibrewiseTStructure

variable {pO : O ⟶ finPointedNerve.{u}} {p : C ⟶ O}

/-- `C^⊗_{≥0}`: the full subcategory of `C^⊗` on the `c` such that every inert `c → c''` with
`c''` in a fibre `C_X` over a colour ends in `(C_X)_{≥0}`.
See more: Lurie, Higher Algebra, Example 2.2.1.3.
Catalogue: ht-con-full-suboperad-c-0-of-connective-objects. -/
def connectiveSuboperad (t : FibrewiseTStructure pO p) : C.Subcomplex :=
  fullSuboperad (p ≫ pO) t.connective

/-- The family `t` is *compatible with `p`*: every `⊗_φ`, `φ ∈ Mul_O({Xᵢ}, Y)`, carries
`∏ᵢ (C_{Xᵢ})_{≥0}` into `(C_Y)_{≥0}`; edgewise, the target of a `p`-coCartesian lift `e` of a
multimorphism `φ` out of `⟨n⟩` is in `(C_Y)_{≥0}` as soon as ONE family of inert lifts
`c → cᵢ` of the `ρⁱ` out of its source `c` (the presentation `x → Xᵢ` that `φ` fixes) ends in
the `(C_{Xᵢ})_{≥0}`.
See more: Lurie, Higher Algebra, Example 2.2.1.3, embedded definition.
See more: Lurie, Higher Algebra, Example 2.2.1.3 (definition embedded in the example).
Catalogue: ht-def-family-of-t-structures-compatible-with-a-cocartesian-fibrati. -/
def IsCompatible (t : FibrewiseTStructure pO p) : Prop :=
  ∀ e : C _⦋1⦌, IsCocartesianEdge p e → IsMultimorphism pO (p.app _ e) →
    ∀ (n : ℕ), (p ≫ pO).app _ (C.δ 1 e) = finStarVertex n → ∀ a : Fin n → C _⦋1⦌,
    (∀ i, C.δ 1 (a i) = C.δ 1 e ∧ (p ≫ pO).app _ (a i) = finStarEdge (FinPointed.proj n i) ∧
      IsInertOver (p ≫ pO) (a i) ∧ t.connective (C.δ 0 (a i))) →
    t.connective (C.δ 0 e)

end FibrewiseTStructure

/-- A *family of localization functors* `L_X : C_X → C_X` on the fibres of `p : C^⊗ → O^⊗` over
the colours `X`, each with a unit `α : id → L_X` such that `L_X(α_c)` and `α_{L_X(c)}` are
equivalences.
See more: Lurie, Higher Algebra, Definition 2.2.1.6.
Catalogue: ht-def-family-of-localization-functors-compatible-with-an-o-monoida. -/
structure FibrewiseLocalization (pO : O ⟶ finPointedNerve.{u}) (p : C ⟶ O) where
  /-- The localization functor `L_X`. -/
  functor (X : O _⦋0⦌) : pO.app _ X = finStarVertex 1 → (fiber p X ⟶ fiber p X)
  /-- The unit `α : id → L_X`, a homotopy `C_X × Δ¹ → C_X`. -/
  unit (X : O _⦋0⦌) : pO.app _ X = finStarVertex 1 → (fiber p X ⊗ Δ[1] ⟶ fiber p X)
  /-- `α` starts at the identity. -/
  unit_zero (X : O _⦋0⦌) (hX : pO.app _ X = finStarVertex 1) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ unit X hX = 𝟙 _
  /-- `α` ends at `L_X`. -/
  unit_one (X : O _⦋0⦌) (hX : pO.app _ X = finStarVertex 1) :
    lift (𝟙 _) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ unit X hX = functor X hX
  /-- `L_X(α_c)` is an equivalence. -/
  isEquivalence_functor_unit (X : O _⦋0⦌) (hX : pO.app _ X = finStarVertex 1)
    (c : (fiber p X) _⦋0⦌) : IsEquivalenceEdge
      ((functor X hX).app _ (yonedaEquiv (lift (const c) (𝟙 Δ[1]) ≫ unit X hX)))
  /-- `α_{L_X(c)}` is an equivalence. -/
  isEquivalence_unit_functor (X : O _⦋0⦌) (hX : pO.app _ X = finStarVertex 1)
    (c : (fiber p X) _⦋0⦌) : IsEquivalenceEdge
      (yonedaEquiv (lift (const ((functor X hX).app _ c)) (𝟙 Δ[1]) ≫ unit X hX))

/-- The family `{L_X}` is *compatible with the `O`-monoidal structure*: for every operation
`f ∈ Mul_O({Xᵢ}, Y)` with tensor functor `⊗_f : C^⊗_x → C_Y`, every presentation `x → Xᵢ` (an
inert lift `aᵢ` of each `ρⁱ`, with transports `Gᵢ`) and every edge `g` of `C^⊗_x` whose
transports `gᵢ = Gᵢ(g)` along that ONE presentation are `L_{Xᵢ}`-equivalences, `⊗_f(g)` is an
`L_Y`-equivalence.
See more: Lurie, Higher Algebra, Definition 2.2.1.6.
Catalogue: ht-def-family-of-localization-functors-compatible-with-an-o-monoida. -/
def FibrewiseLocalization.IsCompatible {pO : O ⟶ finPointedNerve.{u}} {p : C ⟶ O}
    (L : FibrewiseLocalization pO p) : Prop :=
  ∀ (f : O _⦋1⦌) (x y : O _⦋0⦌) (hy : pO.app _ y = finStarVertex 1) (F : fiber p x ⟶ fiber p y),
    IsOperadTensorFunctor pO p f F → ∀ (n : ℕ), pO.app _ x = finStarVertex n →
    ∀ (a : Fin n → O _⦋1⦌) (z : Fin n → O _⦋0⦌) (hz : ∀ i, pO.app _ (z i) = finStarVertex 1)
      (G : ∀ i, fiber p x ⟶ fiber p (z i)),
    (∀ i, pO.app _ (a i) = finStarEdge (FinPointed.proj n i) ∧ IsInertOver pO (a i) ∧
      IsFibreTransport p (a i) (G i)) →
    ∀ g : (fiber p x) _⦋1⦌, (∀ i, IsEquivalenceEdge ((L.functor (z i) (hz i)).app _
      ((G i).app _ g))) →
    IsEquivalenceEdge ((L.functor y hy).app _ (F.app _ g))

/-- The fat slice `C_{/f}` of an edge `f`: the fibre over `f` of the restriction
`Fun(Δ², C) → Fun(Δ^{12}, C)` (the 2-simplices with edge `{1, 2}` equal to `f`).
See more: Lurie, Higher Algebra, proof of Proposition 2.2.1.1, p. 194.
Catalogue: ht-def-colocalizing-morphism-in-the-proof-of-proposition-2-2-1-1. -/
def edgeFatSlice (f : C _⦋1⦌) : SSet.{u} :=
  pullback ((pre (stdSimplex.δ 0 : Δ[1] ⟶ Δ[2])).app C)
    (const (X := Δ[0]) (yonedaEquiv (curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm f))))

/-- `ψ : C_{/f} → Fun(Δ¹, C)`, the restriction of the fat slice of `f` to the face
`Δ^{02} ⊆ Δ²` (a 2-simplex with edge `{1, 2}` equal to `f` goes to its edge `{0, 2}`); it lands
in the edges with target the target of `f`, i.e. in `C_{/C}`.
See more: Lurie, Higher Algebra, proof of Proposition 2.2.1.1, p. 194.
Catalogue: ht-def-colocalizing-morphism-in-the-proof-of-proposition-2-2-1-1. -/
def edgeFatSlice.restrict (f : C _⦋1⦌) : edgeFatSlice f ⟶ (ihom Δ[1]).obj C :=
  pullback.fst _ _ ≫ (pre (stdSimplex.δ 1 : Δ[1] ⟶ Δ[2])).app C

/-- `f : D → C` is *colocalizing* for `D^⊗ ⊆ C^⊗`: `D ∈ D^⊗` and
`ψ : D^⊗ ×_{C^⊗} C^⊗_{/f} → D^⊗ ×_{C^⊗} C^⊗_{/C}` (`edgeFatSlice.restrict f`) is a trivial
fibration: it lifts against every monomorphism `K → L` over the edges with target `C` and source
in `D^⊗`.
See more: Lurie, Higher Algebra, proof of Proposition 2.2.1.1, p. 194.
Catalogue: ht-def-colocalizing-morphism-in-the-proof-of-proposition-2-2-1-1. -/
def IsColocalizingEdge (D : C.Subcomplex) (f : C _⦋1⦌) : Prop :=
  C.δ 1 f ∈ D.obj (op ⦋0⦌) ∧
  ∀ ⦃K L : SSet.{u}⦄ (i : K ⟶ L) [Mono i] (a : K ⟶ edgeFatSlice f) (b : L ⟶ (ihom Δ[1]).obj C),
    b ≫ (pre (stdSimplex.δ 0 : Δ[0] ⟶ Δ[1])).app C =
      const (((pre (stdSimplex.δ 0 : Δ[0] ⟶ Δ[1])).app C).app _
        (yonedaEquiv (curry (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm f)))) →
    (∀ w : L _⦋0⦌, C.δ 1 (edgeOfArrowVertex (b.app _ w)) ∈ D.obj (op ⦋0⦌)) →
    ∀ sq : CommSq a i (edgeFatSlice.restrict f) b, sq.HasLift

end SSet
