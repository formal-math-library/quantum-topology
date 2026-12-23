import Canon.AlgebraicTopology.Quasicategory.Cosmos.SubCosmos

universe v u

open CategoryTheory Limits Simplicial SimplicialCategory Opposite HomotopicalAlgebra

namespace CategoryTheory.InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [CategoryWithFibrations C]

/-- `α^* : Hom_A(x, y) ⟶ Hom_A(w, y)` is a precomposition functor of `⌜α⌝ : X ⟶ A^𝟚` (a 2-cell
`α : w ⇒ x`, `w = p₀⌜α⌝`, `x = p₁⌜α⌝`), for `y : Y ⟶ A`. `Hom_A(x, y)`, `Hom_A(w, y)` are the
pullbacks of `p₀ : Hom_A(A, y) ↠ A` along `x`, `w`; `α^*` is the domain of a `p₀`-cartesian lift
of `α` with codomain `Hom_A(x, y) ⟶ Hom_A(A, y)`, the action (5.0.1) of `α` on the fibres of `p₀`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 212.
See more: Riehl–Verity, Infinity category theory from scratch, 4.2.2.
Catalogue: ht-con-pre-and-postcomposition-functors-on-mapping-spaces. -/
def IsPrecompositionFunctor {X Y A Hw Hx : C} {y : Y ⟶ A} (R : RepresentedComma y)
    (L : RightComma R.proj) (α : X ⟶ L.arrB.obj) (ℓw : Hw ⟶ R.obj) (πw : Hw ⟶ X)
    (ℓx : Hx ⟶ R.obj) (πx : Hx ⟶ X) (αstar : Hx ⟶ Hw) : Prop :=
  IsActionOnFibers L α ℓw πw ℓx πx αstar

/-- `γ_* : Hom_A(x, y) ⟶ Hom_A(x, z)` is a postcomposition functor of `⌜γ⌝ : X ⟶ A^𝟚` (a 2-cell
`γ : y ⇒ z`), for `x : Y ⟶ A` with left representation `(H, ⌜φ⌝, p₁, leg) = Hom_A(x, A)`.
`Hom_A(x, y)`, `Hom_A(x, z)` are the pullbacks of `p₁ : Hom_A(x, A) ↠ A` along `y`, `z`; `γ_*` is
the codomain of a `p₁`-cocartesian lift of `γ` with domain `Hom_A(x, y) ⟶ Hom_A(x, A)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 212.
See more: Riehl–Verity, Infinity category theory from scratch, 4.2.2.
Catalogue: ht-con-pre-and-postcomposition-functors-on-mapping-spaces. -/
def IsPostcompositionFunctor {X Y A H Hy Hz : C} (x : Y ⟶ A) (P : ArrowObject A)
    (φ : H ⟶ P.obj) (leg : H ⟶ Y) {p₁ : H ⟶ A} (L : LeftComma p₁) (γ : X ⟶ L.arrB.obj)
    (ℓy : Hy ⟶ H) (πy : Hy ⟶ X) (ℓz : Hz ⟶ H) (πz : Hz ⟶ X) (γstar : Hy ⟶ Hz) : Prop :=
  IsLeftRepresentation P x φ p₁ leg ∧ IsPullback ℓy πy p₁ (γ ≫ L.arrB.dom) ∧
    IsPullback ℓz πz p₁ (γ ≫ L.arrB.cod) ∧ γstar ≫ πz = πy ∧
    ∃ χ : Hy ⟶ L.arrE.obj, IsCocartesianArrow p₁ L.arrE χ ∧ χ ≫ L.arrMap = πy ≫ γ ∧
      χ ≫ L.arrE.dom = ℓy ∧ χ ≫ L.arrE.cod = γstar ≫ ℓz

/-- The span `A ←q– E –p→ B` is a two-sided isofibration from `A` to `B`: the functor
`(q, p) : E ⟶ A × B` is an isofibration.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §7.1.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.1.1; Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500,
3.4.1.
Catalogue: ht-def-two-sided-isofibration. -/
def IsTwoSidedIsofibration {A B E : C} {c : BinaryFan A B} (hc : IsLimit c) (q : E ⟶ A)
    (p : E ⟶ B) : Prop :=
  Fibration (hc.lift (BinaryFan.mk q p))

/-- A two-sided isofibration `(q, p) : E ↠ A × B` is cocartesian on the left: `q : E ↠ A` is a
cocartesian fibration and `p` carries `q`-cocartesian cells to isomorphisms (the dual of
Lemma 7.1.1(iv)).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §7.1.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 3.1.1(ii), Remark 3.1.2, dual of Lemma 3.1.9.
Catalogue: ht-def-two-sided-isofibration-cocartesian-on-the-left. -/
def IsCocartesianOnLeft {A B E : C} {c : BinaryFan A B} (hc : IsLimit c) (q : E ⟶ A)
    (p : E ⟶ B) : Prop :=
  IsTwoSidedIsofibration hc q p ∧ IsCocartesianFibration q ∧
    ∀ (PE : ArrowObject E) (PB : ArrowObject B) (pArr : PE.obj ⟶ PB.obj),
      IsCotensorMap p PE PB pArr → ∀ (X : C) (ψ : X ⟶ PE.obj), IsCocartesianArrow q PE ψ →
        IsIso (PB.twoCell (ψ ≫ pArr)).hom

/-- `A ←q– E –p→ B` is a two-sided fibration from `A` to `B` (Theorem 7.1.4(ii)): the span is
cocartesian on the left in the sense of `IsCocartesianOnLeft`; `p` is a cartesian fibration; and
for every generic `q`-cocartesian lift `χ` over `B`, its codomain `ℓ : Hom_A(q, A) ⟶ E` is a
cartesian functor over `B` from `p q₀` to `p`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §7.1.
See more: Riehl–Verity, On the construction of limits and colimits in ∞-categories, arXiv:1808.09835,
Remark 3.2.19.
Catalogue: ht-def-two-sided-fibration. -/
def IsTwoSidedFibration {A B E : C} {c : BinaryFan A B} (hc : IsLimit c) (q : E ⟶ A)
    (p : E ⟶ B) : Prop :=
  IsCocartesianOnLeft hc q p ∧ IsCartesianFibration p ∧
    (∀ (PE : ArrowObject E) (PA : ArrowObject A) (qArr : PE.obj ⟶ PA.obj),
      IsCotensorMap q PE PA qArr → ∀ (X : C) (χ : X ⟶ PE.obj), IsCartesianArrow p PE χ →
        IsIso (PA.twoCell (χ ≫ qArr)).hom) ∧
    ∀ (L : LeftComma q) (χ : L.obj ⟶ L.arrE.obj), IsCocartesianArrow q L.arrE χ →
      L.IsLift χ (𝟙 L.obj) → χ ≫ L.arrE.cod ≫ p = L.q₀ ≫ p →
        IsCartesianFunctor p (L.q₀ ≫ p) (χ ≫ L.arrE.cod) (𝟙 B)

/-- `A\Fib(𝒦)/B ⊂ 𝒦/(A × B)`, the subcategory of two-sided fibrations from `A` to `B`: its
objects are the two-sided fibrations; its 0-arrows are the maps over `A × B` that are cocartesian
functors over `A` and cartesian functors over `B` (Proposition 7.1.7(iv)).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 7.2.1.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, §7.5; Riehl–Verity, On the construction
of limits and colimits in ∞-categories, arXiv:1808.09835.
Catalogue: ht-def-the-cosmos-of-two-sided-fibrations. -/
def twoSidedFib {A B : C} {c : BinaryFan A B} (hc : IsLimit c) : Subcategory (Over c.pt) :=
  Subcategory.ofGenerators {E | IsTwoSidedFibration hc (E.hom ≫ c.fst) (E.hom ≫ c.snd)}
    fun ⦃E F⦄ h => IsCocartesianFunctor (F.hom ≫ c.fst) (E.hom ≫ c.fst) h.left (𝟙 A) ∧
      IsCartesianFunctor (F.hom ≫ c.snd) (E.hom ≫ c.snd) h.left (𝟙 B)

/-- `Fun_{A×B}(E, F)`, the functor space of the sliced ∞-cosmos `𝒦/(A × B)`: the simplices of
`Fun(E, F)` sent by `(s, r)_* : Fun(E, F) ⟶ Fun(E, A × B)` to degeneracies of the vertex `(q, p)`,
the fibre of `(s, r)_*` over `(q, p)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §7.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definitions 2.1.6 and 3.2.3; Riehl–Verity, Recognizing quasi-categorical limits and colimits in
homotopy coherent nerves, arXiv:1808.09834, Proposition 2.1.5; Riehl–Verity, Infinity category
theory from scratch.
Catalogue: ht-not-the-cosmos-of-two-sided-isofibrations. -/
def twoSidedIsofibFunSpace {A B : C} {c : BinaryFan A B} (_hc : IsLimit c) (E F : Over c.pt) :
    (sHom E.left F.left).Subcomplex :=
  (SSet.Subcomplex.ofSimplex (homEquiv' E.left c.pt E.hom)).preimage
    (eHomWhiskerLeft SSet E.left F.hom)

/-- `Fun_{A\Fib(𝒦)/B}(E, F) := Fun^cart_{A×B}(E, F)`: the simplices of the sliced functor space
`Fun_{A×B}(E, F)` (`twoSidedIsofibFunSpace`) all of whose vertices name 0-arrows of `A\Fib(𝒦)/B`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 7.2.1.
See more: Bourke–Lack, Accessible ∞-cosmoi, arXiv:2111.00147, §7.5; Riehl–Verity, Recognizing
quasi-categorical limits and colimits in homotopy coherent nerves, arXiv:1808.09834, 2.1.5.
Catalogue: ht-def-the-cosmos-of-two-sided-fibrations. -/
def twoSidedFibFunSpace {A B : C} {c : BinaryFan A B} (hc : IsLimit c) (E F : Over c.pt) :
    (sHom E.left F.left).Subcomplex :=
  twoSidedIsofibFunSpace hc E F ⊓
    { obj n := {σ | ∀ i : ⦋0⦌ ⟶ n.unop, ∃ w, (twoSidedFib hc).hom (Over.homMk (U := E) (V := F)
        ((homEquiv' E.left F.left).symm ((sHom E.left F.left).map i.op σ)) w)}
      map g σ hσ i := by
        have h := hσ (i ≫ g.unop)
        rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp, types_comp_apply] at h }

/-- `𝒦/(A × B)`, the subcategory of two-sided isofibrations from `A` to `B`: for a product
`A × B` (`hc : IsLimit c`), the isofibrations over `A × B` and all maps over `A × B` between them.
Its functor spaces are `twoSidedIsofibFunSpace`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §7.2.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definitions 2.1.6 and 3.2.3; Riehl–Verity, Recognizing quasi-categorical limits and colimits in
homotopy coherent nerves, arXiv:1808.09834, Proposition 2.1.5; Riehl–Verity, Infinity category
theory from scratch.
Catalogue: ht-not-the-cosmos-of-two-sided-isofibrations. -/
def twoSidedIsofib {A B : C} {c : BinaryFan A B} (_hc : IsLimit c) : Subcategory (Over c.pt) where
  obj := {E | Fibration E.hom}
  hom E F _ := Fibration E.hom ∧ Fibration F.hom
  src_mem _ _ _ h := h.1
  tgt_mem _ _ _ h := h.2
  id_mem _ h := ⟨h, h⟩
  comp_mem _ _ _ _ _ hf hg := ⟨hf.1, hg.2⟩

/-- The two-sided fibration `Hom_A(a, A) ×_X Hom_B(B, b) ↠ A × B` represented by a span of
generalized elements `A ←a– X –b→ B`: a chosen left representation `Hom_A(a, A)` of `a` (legs
`p₁` to `A`, `p₀` to `X`), a chosen right represented comma `Hom_B(B, b)`, and a chosen pullback
of their projections to `X`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 7.3.1.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.4.1, Corollary 4.4.7; Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos,
arXiv:1506.05500, Definition 3.4.1.
Catalogue: ht-def-two-sided-fibration-represented-by-a-and-b. -/
structure RepresentedTwoSidedFibration {X A B : C} (a : X ⟶ A) (b : X ⟶ B) where
  /-- the left representation `Hom_A(a, A)`, whose 2-cell runs from `a p₀` to `p₁` -/
  arrA : ArrowObject A
  left : C
  φ : left ⟶ arrA.obj
  p₁ : left ⟶ A
  p₀ : left ⟶ X
  isLeftRepresentation : IsLeftRepresentation arrA a φ p₁ p₀
  /-- the right represented comma `Hom_B(B, b)`, whose 2-cell runs from `p₀` to `b p₁` -/
  right : RepresentedComma b
  /-- the pullback `Hom_A(a, A) ×_X Hom_B(B, b)` -/
  obj : C
  π₁ : obj ⟶ left
  π₀ : obj ⟶ right.obj
  isPullback : IsPullback π₁ π₀ p₀ right.leg

namespace RepresentedTwoSidedFibration

variable {X A B : C} {a : X ⟶ A} {b : X ⟶ B} (S : RepresentedTwoSidedFibration a b)

/-- The left leg `p₁π₁ : Hom_A(a, A) ×_X Hom_B(B, b) ⟶ A`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 7.3.1.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.4.1, Corollary 4.4.7; Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos,
arXiv:1506.05500, Definition 3.4.1.
Catalogue: ht-def-two-sided-fibration-represented-by-a-and-b. -/
def leftLeg : S.obj ⟶ A := S.π₁ ≫ S.p₁

/-- The right leg `p₀π₀ : Hom_A(a, A) ×_X Hom_B(B, b) ⟶ B`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 7.3.1.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.4.1, Corollary 4.4.7; Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos,
arXiv:1506.05500, Definition 3.4.1.
Catalogue: ht-def-two-sided-fibration-represented-by-a-and-b. -/
def rightLeg : S.obj ⟶ B := S.π₀ ≫ S.right.proj

/-- `e : X ⟶ Hom_A(a, A) ×_X Hom_B(B, b)` is the canonical element `(⌜id_a⌝, ⌜id_b⌝)`: a section
of the projection to `X` naming the identity 2-cells `⌜id_a⌝ = Δa`, `⌜id_b⌝ = Δb` for the
constant-arrow maps `Δ : A ⟶ A^𝟚`, `Δ : B ⟶ B^𝟚`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 7.3.1.
See more: Riehl–Verity, Kan extensions and the calculus of modules for ∞-categories, arXiv:1507.01460,
Definition 4.4.1, Corollary 4.4.7; Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos,
arXiv:1506.05500, Definition 3.4.1.
Catalogue: ht-def-two-sided-fibration-represented-by-a-and-b. -/
def IsCanonicalElement (e : X ⟶ S.obj) : Prop :=
  e ≫ S.π₁ ≫ S.p₀ = 𝟙 X ∧ ∃ (δA : A ⟶ S.arrA.obj) (δB : B ⟶ S.right.arr.obj),
    IsConstantDiagram S.arrA δA ∧ IsConstantDiagram S.right.arr δB ∧
      e ≫ S.π₁ ≫ S.φ = a ≫ δA ∧ e ≫ S.π₀ ≫ S.right.φ = b ≫ δB

end RepresentedTwoSidedFibration

end CategoryTheory.InfinityCosmos
