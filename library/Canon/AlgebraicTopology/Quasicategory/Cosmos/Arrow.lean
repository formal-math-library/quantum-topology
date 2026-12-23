import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos
/-!
# Arrows and comma objects in an ∞-cosmos

The object of arrows of an ∞-category in an ∞-cosmos with its domain and codomain, fibered 2-cells
and fibered equivalences, comma objects and mapping spaces.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  SimplicialCategory Opposite HomotopicalAlgebra

namespace CategoryTheory.InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The ∞-category of arrows `A^𝟚` of `A`: a (chosen) simplicial cotensor of `A` by `Δ[1]`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.2.1.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 2.4.1; Riehl–Verity,
∞-Cosmoi for Lean (blueprint), Definition 1.3.6.
Catalogue: ht-def-arrow-category-3. -/
abbrev ArrowObject (A : C) := Cotensor (Δ[1] : SSet.{v}) A

namespace ArrowObject

variable {A : C} (P : ArrowObject A)

/-- The evaluation `A^𝟚 ⟶ A` at the vertex `i` of `Δ[1]`: the functor named by the vertex
`counit(i)` of `Fun(A^𝟚, A)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.2.1.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 2.4.1; Riehl–Verity,
∞-Cosmoi for Lean (blueprint), Definition 1.3.6.
Catalogue: ht-def-arrow-category-3. -/
noncomputable def ev (i : Fin 2) : P.obj ⟶ A :=
  (homEquiv' P.obj A).symm (P.counit.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i))

/-- The domain evaluation `p₀ : A^𝟚 ↠ A`, induced by `0 : 𝟙 ↪ 𝟚`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.2.1.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 2.4.1; Riehl–Verity,
∞-Cosmoi for Lean (blueprint), Definition 1.3.6.
Catalogue: ht-def-arrow-category-3. -/
noncomputable abbrev dom : P.obj ⟶ A := P.ev 0

/-- The codomain evaluation `p₁ : A^𝟚 ↠ A`, induced by `1 : 𝟙 ↪ 𝟚`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.2.1.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 2.4.1; Riehl–Verity,
∞-Cosmoi for Lean (blueprint), Definition 1.3.6.
Catalogue: ht-def-arrow-category-3. -/
noncomputable abbrev cod : P.obj ⟶ A := P.ev 1

end ArrowObject

/-- The object of the homotopy category `h Fun(X, A)` named by `f : X ⟶ A`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 3.2.6.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definition 2.1.13.
Catalogue: ht-def-fibered-isomorphism-over-a-cospan-into-a-a. -/
noncomputable def hoHom {X A : C} (f : X ⟶ A) : SSet.hoFunctor.obj (sHom X A) :=
  (SSet.hoFunctor.obj.equiv (sHom X A)).symm (homEquiv' X A f)

/-- Whiskering by `p : A ⟶ B`, the functor `h Fun(X, A) ⥤ h Fun(X, B)` induced by `p_*`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 3.2.6.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definition 2.1.13.
Catalogue: ht-def-fibered-isomorphism-over-a-cospan-into-a-a. -/
noncomputable def hoWhisker (X : C) {A B : C} (p : A ⟶ B) :
    SSet.hoFunctor.obj (sHom X A) ⥤ SSet.hoFunctor.obj (sHom X B) :=
  (SSet.hoFunctor.map (eHomWhiskerLeft SSet X p)).toFunctor

/-- A 2-cell `γ : f ⇒ g` is fibered over `p`: its whiskering `pγ` is an identity 2-cell.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 3.2.6.
See more: Riehl–Verity, Infinity category theory from scratch, Exercise 2.4.4 and Lemma 3.1.5.
Catalogue: ht-def-fibered-isomorphism-over-a-cospan-into-a-a. -/
def IsFiberedTwoCell {X A B : C} (p : A ⟶ B) {f g : X ⟶ A} (γ : hoHom f ⟶ hoHom g) : Prop :=
  Arrow.mk ((hoWhisker X p).map γ) = Arrow.mk (𝟙 ((hoWhisker X p).obj (hoHom g)))

/-- A fibered isomorphism between `α, α' : X ⟶ A^𝟚`: an invertible 2-cell `γ : α' ≅ α` with
`p₁γ` and `p₀γ` identities (so `α, α'` lie over the same pair `(t, s)`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition 3.2.6.
See more: Riehl–Verity, Infinity category theory from scratch, Exercise 2.4.4 and Lemma 3.1.5.
Catalogue: ht-def-fibered-isomorphism-over-a-cospan-into-a-a. -/
def IsFiberedIso {A X : C} (P : ArrowObject A) (α α' : X ⟶ P.obj) : Prop :=
  ∃ γ : hoHom α' ≅ hoHom α, IsFiberedTwoCell P.cod γ.hom ∧ IsFiberedTwoCell P.dom γ.hom

/-- A fibered equivalence `E ≃_B F`: `g : E ⟶ F` between isofibrations `p, q` over `B` is an
equivalence in the sliced ∞-cosmos `𝒦/B`: an inverse `g'` over `B` and invertible 2-cells
`gg' ≅ 1`, `g'g ≅ 1` fibered over `B`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.2.7.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 2.2.4 with Corollary 2.2.3(ii); Riehl–Verity, Recognizing quasi-categorical limits and
colimits in homotopy coherent nerves, arXiv:1808.09834, Proposition 2.1.5.
Catalogue: ht-def-equivalence-in-a-slice-category. -/
def IsFiberedEquivalence [CategoryWithFibrations C] {E F B : C} (p : E ⟶ B) (q : F ⟶ B)
    (g : E ⟶ F) : Prop :=
  Fibration p ∧ Fibration q ∧ g ≫ q = p ∧ ∃ g' : F ⟶ E, g' ≫ p = q ∧
    (∃ γ : hoHom (g ≫ g') ≅ hoHom (𝟙 E), IsFiberedTwoCell p γ.hom) ∧
    ∃ δ : hoHom (g' ≫ g) ≅ hoHom (𝟙 F), IsFiberedTwoCell q δ.hom

/-- `(q₁, q₀) : E ⟶ A × A` is an ∞-category of arrows (extended usage): it is fibered
equivalent over `A × A` (the product `c`) to `(p₁, p₀) : A^𝟚 ↠ A × A` for some arrow object.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, 3.2.11.
See more: Riehl–Verity, Infinity category theory from scratch, Lemma 3.1.6 (case f = g = id), with
Definition 2.4.1.
Catalogue: ht-def-extended-usage-of-category-of-arrows. -/
def IsArrowObject [CategoryWithFibrations C] {A E : C} {c : BinaryFan A A} (hc : IsLimit c)
    (q₁ q₀ : E ⟶ A) : Prop :=
  ∃ (P : ArrowObject A) (g : E ⟶ P.obj),
    IsFiberedEquivalence (hc.lift (BinaryFan.mk q₁ q₀)) (hc.lift (BinaryFan.mk P.cod P.dom)) g

/-- A commutative square `q ≫ f = g ≫ p` between isofibrations `q : F ↠ A`, `p : E ↠ B` is
weakly cartesian: the comparison `F ⟶ A ×_B E` into the strict pullback is an equivalence.
Original citation: Riehl, Verity, Elements of ∞-Category Theory.
See more: Malkiewich, Spectra and stable homotopy theory, Definition 2.4.13.
Catalogue: ht-def-homotopy-pullback-square-3. -/
def IsWeaklyCartesian [CategoryWithFibrations C] {F A E B : C} (q : F ⟶ A) (p : E ⟶ B)
    (f : A ⟶ B) (g : F ⟶ E) : Prop :=
  Fibration q ∧ Fibration p ∧ q ≫ f = g ≫ p ∧
    ∃ (P : C) (π₁ : P ⟶ A) (π₂ : P ⟶ E) (w : π₁ ≫ f = π₂ ≫ p),
      IsEnrichedLimit (PullbackCone.mk π₁ π₂ w) ∧
      ∃ ℓ : F ⟶ P, ℓ ≫ π₁ = q ∧ ℓ ≫ π₂ = g ∧ IsEquivalence ℓ

variable (C) in
/-- `C` is right proper: if the fibration `p` is pulled back strictly along an equivalence `f`, then
the edge `g` of the square that lies over `f` is an equivalence.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §3.3.
See more: Lurie, Higher Topos Theory, arXiv:math/0608040, Definition A.2.4.1; Shulman, Univalence for
inverse diagrams and homotopy canonicity, arXiv:1203.3253, Definition 2.12; Barwick, On (enriched)
left Bousfield localizations of model categories, arXiv:0708.2067, (2.17.5).
Catalogue: ht-def-right-properness-2. -/
def IsRightProper [CategoryWithFibrations C] : Prop :=
  ∀ ⦃F A E B : C⦄ (g : F ⟶ E) (q : F ⟶ A) (p : E ⟶ B) (f : A ⟶ B) (w : g ≫ p = q ≫ f),
    Fibration p → IsEquivalence f → IsEnrichedLimit (PullbackCone.mk g q w) → IsEquivalence g

/-- `(E, ⌜φ⌝, q₁, q₀)` is the comma ∞-category `Hom_A(f, g)` of `D --g--> A <--f-- B`: the strict
pullback of `(p₁, p₀) : A^𝟚 ↠ A × A` along `g × f`, representably: each `Fun(X, E)` is the
pullback of `Fun(X, A^𝟚) ⟶ Fun(X, A)²` along `Fun(X, D) × Fun(X, B) ⟶ Fun(X, A)²`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.4.1.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 3.1.1; Riehl–Verity,
Recognizing quasi-categorical limits and colimits in homotopy coherent nerves, arXiv:1808.09834,
Definition 3.1.2; Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144,
Definition 3.3.15.
Catalogue: ht-def-comma-category-4. -/
def IsComma {A B D E : C} (P : ArrowObject A) (f : B ⟶ A) (g : D ⟶ A) (φ : E ⟶ P.obj)
    (q₁ : E ⟶ D) (q₀ : E ⟶ B) : Prop :=
  ∀ X : C, IsPullback (eHomWhiskerLeft SSet X φ)
    (lift (eHomWhiskerLeft SSet X q₁) (eHomWhiskerLeft SSet X q₀))
    (lift (eHomWhiskerLeft SSet X P.cod) (eHomWhiskerLeft SSet X P.dom))
    (eHomWhiskerLeft SSet X g ⊗ₘ eHomWhiskerLeft SSet X f)

/-- `(E, ⌜φ⌝)` is the mapping space `Hom_A(x, y)` between elements `x, y : 1 ⟶ A`: the comma
`Hom_A(x, y)`, the pullback of `(p₁, p₀) : A^𝟚 ↠ A × A` along `(y, x) : 1 ⟶ A × A`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 3.4.9.
See more: Riehl–Verity, Infinity category theory from scratch, Definition 3.2.1; Riehl–Verity, The
comprehension construction, arXiv:1706.10023, Definition 7.1.1; Riehl–Verity, On the construction of
limits and colimits in ∞-categories, arXiv:1808.09835, Example 3.1.13.
Catalogue: ht-def-mapping-space-3. -/
def IsMappingSpace {A E one : C} (P : ArrowObject A) (hone : IsTerminal one) (x y : one ⟶ A)
    (φ : E ⟶ P.obj) : Prop :=
  IsComma P x y φ (hone.from E) (hone.from E)

end CategoryTheory.InfinityCosmos
