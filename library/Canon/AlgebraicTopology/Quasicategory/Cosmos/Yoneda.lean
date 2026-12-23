import Canon.AlgebraicTopology.Quasicategory.Cosmos.Cocartesian

universe w v u

open CategoryTheory Limits Simplicial SimplicialCategory Opposite HomotopicalAlgebra

namespace CategoryTheory.InfinityCosmos

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [CategoryWithFibrations C]

/-- The right represented comma `Hom_B(B, b)` of a generalized element `b : X ⟶ B`. It is the
∞-categorical category of elements of `Hom_B(−, b)`: a chosen right representation
`(obj, ⌜φ⌝, leg, proj)` of `b`, whose 2-cell `φ` runs from the domain projection
`p₀ = proj : Hom_B(B, b) ↠ B` to `b ∘ leg`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 133.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definition 3.1.2; Riehl–Verity, The comprehension construction, arXiv:1706.10023,
Definition 2.3.3.
Catalogue: ht-con-category-of-elements-of-a-represented-functor. -/
structure RepresentedComma {X B : C} (b : X ⟶ B) where
  /-- the arrow object `B^𝟚` -/
  arr : ArrowObject B
  /-- the comma `Hom_B(B, b)` and its 2-cell `⌜φ⌝` -/
  obj : C
  φ : obj ⟶ arr.obj
  /-- the projection to the domain `X` of `b` -/
  leg : obj ⟶ X
  /-- the domain projection `p₀` -/
  proj : obj ⟶ B
  isRightRepresentation : IsRightRepresentation arr b φ leg proj

/-- `f^* : H_y ⟶ H_x` is the precomposition functor `Hom_B(y, b) → Hom_B(x, b)` of an arrow
`⌜f⌝ : 1 ⟶ B^𝟚` of `hB` from `x = p₀⌜f⌝` to `y = p₁⌜f⌝`. Here `ℓ_x`, `ℓ_y` are the fibres of
`p₀` over `x` and `y`, and `f^*` is the domain of a `p₀`-cartesian arrow over `⌜f⌝` with
codomain `ℓ_y`: the action of `f` on the fibres of `p₀`. `L` chooses `B^𝟚`, `Hom_B(B, b)^𝟚` and
`p₀^𝟚`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, p. 133.
See more: Riehl–Verity, Recognizing quasi-categorical limits and colimits in homotopy coherent nerves,
arXiv:1808.09834, Definition 3.1.2; Riehl–Verity, The comprehension construction, arXiv:1706.10023,
Definition 2.3.3.
Catalogue: ht-con-precomposition-functor-on-represented-comma-categories. -/
def RepresentedComma.IsPrecomposition {X B one Hx Hy : C} {b : X ⟶ B} (R : RepresentedComma b)
    (L : RightComma R.proj) (hone : IsTerminal one) (f : one ⟶ L.arrB.obj) (ℓx : Hx ⟶ R.obj)
    (ℓy : Hy ⟶ R.obj) (fstar : Hy ⟶ Hx) : Prop :=
  IsPullback ℓx (hone.from Hx) R.proj (f ≫ L.arrB.dom) ∧
    IsPullback ℓy (hone.from Hy) R.proj (f ≫ L.arrB.cod) ∧
    ∃ χ : Hy ⟶ L.arrE.obj, IsCartesianArrow R.proj L.arrE χ ∧ χ ≫ L.arrMap = hone.from Hy ≫ f ∧
      χ ≫ L.arrE.cod = ℓy ∧ χ ≫ L.arrE.dom = fstar ≫ ℓx

/-- Pre-whiskering by `f : X ⟶ Y`: the functor `h Fun(Y, A) ⥤ h Fun(X, A)` induced by `f^*`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
noncomputable def hoPrewhisker {X Y : C} (f : X ⟶ Y) (A : C) :
    SSet.hoFunctor.obj (sHom Y A) ⥤ SSet.hoFunctor.obj (sHom X A) :=
  (SSet.hoFunctor.map (eHomWhiskerRight SSet f A)).toFunctor

omit [CategoryWithFibrations C] in
open MonoidalCategory in
/-- Post-whiskering the vertex of `Fun(X, Y)` named by `f` by `g` names `f ≫ g`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
theorem eHomEquiv_comp_eHomWhiskerLeft {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet f ≫ eHomWhiskerLeft SSet X g = eHomEquiv SSet (f ≫ g) := by
  rw [eHomEquiv_comp, eHomWhiskerLeft, rightUnitor_inv_naturality_assoc, unitors_inv_equal,
    MonoidalCategory.tensorHom_def, Category.assoc]

omit [CategoryWithFibrations C] in
open MonoidalCategory in
/-- Pre-whiskering the vertex of `Fun(Y, Z)` named by `g` by `f` names `f ≫ g`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
theorem eHomEquiv_comp_eHomWhiskerRight {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet g ≫ eHomWhiskerRight SSet f Z = eHomEquiv SSet (f ≫ g) := by
  rw [eHomEquiv_comp, eHomWhiskerRight, leftUnitor_inv_naturality_assoc,
    MonoidalCategory.tensorHom_def', Category.assoc]

omit [CategoryWithFibrations C] in
/-- The vertex of `h Fun(X, B)` named by `f` whiskered by `p` is the one named by `f ≫ p`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
theorem hoWhisker_obj_hoHom {X A B : C} (f : X ⟶ A) (p : A ⟶ B) :
    (hoWhisker X p).obj (hoHom f) = hoHom (f ≫ p) := by
  show _ = (SSet.hoFunctor.obj.equiv _).symm ((eHomEquiv SSet (f ≫ p)).app _ PUnit.unit)
  rw [← eHomEquiv_comp_eHomWhiskerLeft]
  rfl

omit [CategoryWithFibrations C] in
/-- The vertex of `h Fun(X, A)` named by `g` pre-whiskered by `f` is the one named by `f ≫ g`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
theorem hoPrewhisker_obj_hoHom {X Y A : C} (f : X ⟶ Y) (g : Y ⟶ A) :
    (hoPrewhisker f A).obj (hoHom g) = hoHom (f ≫ g) := by
  show _ = (SSet.hoFunctor.obj.equiv _).symm ((eHomEquiv SSet (f ≫ g)).app _ PUnit.unit)
  rw [← eHomEquiv_comp_eHomWhiskerRight]
  rfl

omit [CategoryWithFibrations C] in
/-- Whiskering by a composite is the composite of the whiskerings.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
theorem hoWhisker_comp (X : C) {A B D : C} (f : A ⟶ B) (g : B ⟶ D) :
    hoWhisker X (f ≫ g) = hoWhisker X f ⋙ hoWhisker X g := by
  simp only [hoWhisker, eHomWhiskerLeft_comp, Functor.map_comp, Cat.Hom.comp_toFunctor]

omit [CategoryWithFibrations C] in
/-- Pre-whiskering by a composite is the composite of the pre-whiskerings.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
theorem hoPrewhisker_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (A : C) :
    hoPrewhisker (f ≫ g) A = hoPrewhisker g A ⋙ hoPrewhisker f A := by
  simp only [hoPrewhisker, eHomWhiskerRight_comp, Functor.map_comp, Cat.Hom.comp_toFunctor]

omit [CategoryWithFibrations C] in
/-- Interchange: pre-whiskering by `f` commutes with whiskering by `p`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
theorem hoPrewhisker_comp_hoWhisker {X Y A B : C} (f : X ⟶ Y) (p : A ⟶ B) :
    hoPrewhisker f A ⋙ hoWhisker X p = hoWhisker Y p ⋙ hoPrewhisker f B := by
  simp only [hoPrewhisker, hoWhisker, ← Cat.Hom.comp_toFunctor, ← Functor.map_comp,
    eHom_whisker_exchange]

/-- `Arrow.mk` of an `eqToHom` is `Arrow.mk` of the identity of its source.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
theorem arrow_mk_eqToHom {D : Type*} [Category D] {a b : D} (h : a = b) :
    Arrow.mk (eqToHom h) = Arrow.mk (𝟙 a) := by
  subst h; rfl

/-- Composites of arrows with equal `Arrow.mk` have equal `Arrow.mk`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
theorem arrow_mk_comp_congr {D : Type*} [Category D] {a b c a' b' c' : D} {f : a ⟶ b}
    {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} (hf : Arrow.mk f = Arrow.mk f')
    (hg : Arrow.mk g = Arrow.mk g') : Arrow.mk (f ≫ g) = Arrow.mk (f' ≫ g') := by
  obtain rfl : a = a' := congrArg Comma.left hf
  obtain rfl : b = b' := congrArg Comma.right hf
  obtain rfl : c = c' := congrArg Comma.right hg
  rw [Arrow.mk_inj] at hf hg
  rw [hf, hg]

/-- A functor carries arrows with equal `Arrow.mk` to arrows with equal `Arrow.mk`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
theorem arrow_mk_map_congr {D E : Type*} [Category D] [Category E] (G : D ⥤ E) {a b a' b' : D}
    {f : a ⟶ b} {f' : a' ⟶ b'} (h : Arrow.mk f = Arrow.mk f') :
    Arrow.mk (G.map f) = Arrow.mk (G.map f') :=
  congrArg G.mapArrow.obj h

/-- Equal functors carry an arrow to arrows with equal `Arrow.mk`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
theorem arrow_mk_functor_congr {D E : Type*} [Category D] [Category E] {G G' : D ⥤ E}
    (h : G = G') {a b : D} (f : a ⟶ b) : Arrow.mk (G.map f) = Arrow.mk (G'.map f) := by
  subst h; rfl

/-- Pasting two pairs of arrows with equal `Arrow.mk` along `eqToHom`s gives equal `Arrow.mk`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
theorem arrow_mk_paste {D : Type*} [Category D] {s x₁ y₁ x₂ y₂ t s' u₁ v₁ u₂ v₂ t' : D}
    {f₁ : x₁ ⟶ y₁} {f₂ : x₂ ⟶ y₂} {g₁ : u₁ ⟶ v₁} {g₂ : u₂ ⟶ v₂} {h₁ : s = x₁} {h₂ : y₁ = x₂}
    {h₃ : y₂ = t} {h₁' : s' = u₁} {h₂' : v₁ = u₂} {h₃' : v₂ = t'}
    (e₁ : Arrow.mk f₁ = Arrow.mk g₁) (e₂ : Arrow.mk f₂ = Arrow.mk g₂) :
    Arrow.mk (eqToHom h₁ ≫ f₁ ≫ eqToHom h₂ ≫ f₂ ≫ eqToHom h₃) =
      Arrow.mk (eqToHom h₁' ≫ g₁ ≫ eqToHom h₂' ≫ g₂ ≫ eqToHom h₃') := by
  obtain rfl : x₁ = u₁ := congrArg Comma.left e₁
  obtain rfl : y₁ = v₁ := congrArg Comma.right e₁
  obtain rfl : x₂ = u₂ := congrArg Comma.left e₂
  obtain rfl : y₂ = v₂ := congrArg Comma.right e₂
  rw [Arrow.mk_inj] at e₁ e₂
  subst e₁ e₂ h₁ h₁' h₃ h₃'
  rfl

omit [CategoryWithFibrations C] in
/-- Horizontal composition `h Fun(X, Y) × h Fun(Y, Z) ⥤ h Fun(X, Z)` of the homotopy 2-category:
composition `Fun(X, Y) × Fun(Y, Z) ⟶ Fun(X, Z)` under `hoFunctor`, which preserves products.
This is Mathlib's composition of the `Cat`-enrichment transported along `hoFunctor`,
`(eComp Cat (C := TransportEnrichment SSet.hoFunctor C) X Y Z).toFunctor` (by `rfl`).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
noncomputable def hoComp (X Y Z : C) :
    SSet.hoFunctor.obj (sHom X Y) × SSet.hoFunctor.obj (sHom Y Z) ⥤
      SSet.hoFunctor.obj (sHom X Z) :=
  (Functor.LaxMonoidal.μ SSet.hoFunctor (sHom X Y) (sHom Y Z) ≫
    SSet.hoFunctor.map (eComp SSet X Y Z)).toFunctor

omit [CategoryWithFibrations C] in
open MonoidalCategory in
/-- Whiskering by `g` is horizontal composition with the vertex named by `g`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
theorem hoWhisker_eq_hoComp (X : C) {Y Z : C} (g : Y ⟶ Z) :
    hoWhisker X g = Prod.sectL _ (hoHom g) ⋙ hoComp X Y Z := by
  have : SSet.hoFunctor.map (eHomWhiskerLeft SSet X g) =
      (ρ_ _).inv ≫ _ ◁ (Functor.LaxMonoidal.ε SSet.hoFunctor ≫
        SSet.hoFunctor.map (eHomEquiv SSet g)) ≫
        Functor.LaxMonoidal.μ SSet.hoFunctor _ _ ≫ SSet.hoFunctor.map (eComp SSet X Y Z) := by
    rw [eHomWhiskerLeft, Functor.map_comp, Functor.map_comp,
      ← Functor.LaxMonoidal.right_unitality_inv]
    simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp,
      Functor.LaxMonoidal.μ_natural_right_assoc]
  rw [hoWhisker, this]
  rfl

omit [CategoryWithFibrations C] in
open MonoidalCategory in
/-- Pre-whiskering by `f` is horizontal composition with the vertex named by `f`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
theorem hoPrewhisker_eq_hoComp {X Y : C} (f : X ⟶ Y) (Z : C) :
    hoPrewhisker f Z = Prod.sectR (hoHom f) _ ⋙ hoComp X Y Z := by
  have : SSet.hoFunctor.map (eHomWhiskerRight SSet f Z) =
      (λ_ _).inv ≫ (Functor.LaxMonoidal.ε SSet.hoFunctor ≫
        SSet.hoFunctor.map (eHomEquiv SSet f)) ▷ _ ≫
        Functor.LaxMonoidal.μ SSet.hoFunctor _ _ ≫ SSet.hoFunctor.map (eComp SSet X Y Z) := by
    rw [eHomWhiskerRight, Functor.map_comp, Functor.map_comp,
      ← Functor.LaxMonoidal.left_unitality_inv]
    simp only [Category.assoc, MonoidalCategory.comp_whiskerRight,
      Functor.LaxMonoidal.μ_natural_left_assoc]
  rw [hoPrewhisker, this]
  rfl

omit [CategoryWithFibrations C] in
/-- Interchange in the homotopy 2-category: for `σ : f ⇒ f'` and `τ : g ⇒ g'`, the two
composites `gσ, τf'` and `τf, g'σ` of `gf ⇒ g'f'` agree.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
@[reassoc]
theorem hoWhisker_map_comp_hoPrewhisker_map {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (σ : hoHom f ⟶ hoHom f') (τ : hoHom g ⟶ hoHom g') :
    (hoWhisker X g).map σ ≫ eqToHom (by rw [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom]) ≫
      (hoPrewhisker f' Z).map τ =
    eqToHom (by rw [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom]) ≫ (hoPrewhisker f Z).map τ ≫
      eqToHom (by rw [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom]) ≫
      (hoWhisker X g').map σ ≫ eqToHom (by rw [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom]) := by
  have hW {g : Y ⟶ Z} : (hoWhisker X g).map σ = eqToHom (by rw [hoWhisker_eq_hoComp]; rfl) ≫
      (hoComp X Y Z).map (X := (hoHom f, hoHom g)) (Y := (hoHom f', hoHom g))
        (σ, 𝟙 (hoHom g)) ≫ eqToHom (by rw [hoWhisker_eq_hoComp]; rfl) := by
    rw [Functor.congr_hom (hoWhisker_eq_hoComp X g) σ]
    rfl
  have hP {f : X ⟶ Y} : (hoPrewhisker f Z).map τ = eqToHom (by rw [hoPrewhisker_eq_hoComp]; rfl) ≫
      (hoComp X Y Z).map (X := (hoHom f, hoHom g)) (Y := (hoHom f, hoHom g'))
        (𝟙 (hoHom f), τ) ≫ eqToHom (by rw [hoPrewhisker_eq_hoComp]; rfl) := by
    rw [Functor.congr_hom (hoPrewhisker_eq_hoComp f Z) τ]
    rfl
  rw [hW, hW, hP, hP]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  simp only [prod_comp, Category.id_comp, Category.comp_id]

variable (C) in
/-- An object of the 2-category of cospans with a cartesian-fibration leg: a cospan
`A --k--> B <--p-- E` in which `p` is a cartesian fibration.
`C` is any simplicial category with fibrations, not an ∞-cosmos: off an ∞-cosmos
the lifting clause of `IsCartesianFibration p` can hold vacuously, when no `RightComma p` exists;
only `Fibration p` then binds. This is only the type
of objects of Definition 5.7.8; its 1-cells are `CartesianCospan.Hom`, its 2-cells
`CartesianCospan.Hom₂`. Standard statements about this 2-category (Lemma 5.7.12, the Yoneda
statements of §5.7) need `InfinityCosmos C`, which is not assumed here.
Not claimed: the strict 2-category structure (a `Bicategory` and `Bicategory.Strict` instance).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
structure CartesianCospan where
  /-- the vertices -/
  A : C
  B : C
  E : C
  /-- the legs -/
  k : A ⟶ B
  p : E ⟶ B
  isCartesianFibration : IsCartesianFibration p

/-- A 1-cell `(a, b, e, φ)` from `X'` to `X`, diagram (5.7.9): functors `a : A' ⟶ A`,
`b : B' ⟶ B`, `e : E' ⟶ E` with `pe = bp'` and a 2-cell `φ : ka ⇒ bk'` of `h Fun(A', B)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
structure CartesianCospan.Hom (X' X : CartesianCospan C) where
  /-- the verticals -/
  a : X'.A ⟶ X.A
  b : X'.B ⟶ X.B
  e : X'.E ⟶ X.E
  comm : e ≫ X.p = X'.p ≫ b
  /-- the 2-cell `φ : ka ⇒ bk'` -/
  φ : (hoWhisker X'.A X.k).obj (hoHom a) ⟶ (hoPrewhisker X'.k X.B).obj (hoHom b)

/-- A 2-cell `(α, β, ε) : (a, b, e, φ) ⇒ (ā, b̄, ē, φ̄)`: 2-cells between the verticals with
`pε = βp'` and `φ̄ · kα = βk' · φ`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
structure CartesianCospan.Hom₂ {X' X : CartesianCospan C} (F G : X'.Hom X) where
  /-- the 2-cells between the verticals -/
  α : hoHom F.a ⟶ hoHom G.a
  β : hoHom F.b ⟶ hoHom G.b
  ε : hoHom F.e ⟶ hoHom G.e
  comm_ε : Arrow.mk ((hoWhisker X'.E X.p).map ε) = Arrow.mk ((hoPrewhisker X'.p X.B).map β)
  comm_φ : (hoWhisker X'.A X.k).map α ≫ G.φ = F.φ ≫ (hoPrewhisker X'.k X.B).map β

attribute [ext] CartesianCospan.Hom₂

namespace CartesianCospan

/-- The 2-cell of the pasting in `hK` of `F : X'' ⟶ X'` and `G : X' ⟶ X`: `G.φ` pre-whiskered
by `a'`, followed by `F.φ` whiskered by `b`, a 2-cell `k(a'a) ⇒ (b'b)k''` (diagrammatic order).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
noncomputable def Hom.compφ {X'' X' X : CartesianCospan C} (F : X''.Hom X') (G : X'.Hom X) :
    (hoWhisker X''.A X.k).obj (hoHom (F.a ≫ G.a)) ⟶
      (hoPrewhisker X''.k X.B).obj (hoHom (F.b ≫ G.b)) :=
  eqToHom (by simp only [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom, Category.assoc]) ≫
    (hoPrewhisker F.a X.B).map G.φ ≫
    eqToHom (by simp only [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom, Category.assoc]) ≫
    (hoWhisker X''.A G.b).map F.φ ≫
    eqToHom (by simp only [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom, Category.assoc])

/-- The identity 1-cell `(1, 1, 1)` with the identity 2-cell `k1 ⇒ 1k`, and the composite of
1-cells by pasting in `hK`: verticals `a'a`, `b'b`, `e'e` and the 2-cell `Hom.compφ`.
Definition 5.7.8 prints neither identities nor composition: they are supplied here by pasting in
`hK`. This is only the 1-cell layer (1-cells, identities, pasting composition) of Definition 5.7.8.
Not claimed here: the unit and associativity laws as a `Category` instance, and a `Bicategory` or
`Bicategory.Strict` instance built on it. Users stating Lemma 5.7.12 need `InfinityCosmos C`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
noncomputable instance categoryStruct : CategoryStruct (CartesianCospan C) where
  Hom := Hom
  id X := ⟨𝟙 X.A, 𝟙 X.B, 𝟙 X.E, by rw [Category.id_comp, Category.comp_id],
    eqToHom (by simp only [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom, Category.id_comp,
      Category.comp_id])⟩
  comp F G := ⟨F.a ≫ G.a, F.b ≫ G.b, F.e ≫ G.e,
    by rw [Category.assoc, G.comm, reassoc_of% F.comm], Hom.compφ F G⟩

/-- The identity 2-cell `(1, 1, 1)` of a 1-cell of cospans.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
noncomputable def Hom₂.id {X' X : CartesianCospan C} (F : X'.Hom X) : Hom₂ F F where
  α := 𝟙 _
  β := 𝟙 _
  ε := 𝟙 _
  comm_ε := by
    simp only [CategoryTheory.Functor.map_id]
    rw [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom, F.comm]
  comm_φ := by simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- The vertical composite `(α ≫ α', β ≫ β', ε ≫ ε')` of 2-cells of cospans.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
noncomputable def Hom₂.comp {X' X : CartesianCospan C} {F G H : X'.Hom X} (θ : Hom₂ F G)
    (θ' : Hom₂ G H) : Hom₂ F H where
  α := θ.α ≫ θ'.α
  β := θ.β ≫ θ'.β
  ε := θ.ε ≫ θ'.ε
  comm_ε := by
    simp only [CategoryTheory.Functor.map_comp]
    exact arrow_mk_comp_congr θ.comm_ε θ'.comm_ε
  comm_φ := by
    simp only [CategoryTheory.Functor.map_comp, Category.assoc, θ'.comm_φ,
      reassoc_of% θ.comm_φ]

/-- The hom-categories of the cospan 2-category: 2-cells under vertical composition.
Not claimed: the printed strict 2-category of Definition 5.7.8 as a `Bicategory` with
`Bicategory.Strict` over `categoryStruct`, `Hom₂.whiskerLeft` and `Hom₂.whiskerRight`: none is
built.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
noncomputable instance homCategory (X' X : CartesianCospan C) : Category (X'.Hom X) where
  Hom := Hom₂
  id := Hom₂.id
  comp := Hom₂.comp
  id_comp θ := Hom₂.ext (Category.id_comp θ.α) (Category.id_comp θ.β) (Category.id_comp θ.ε)
  comp_id θ := Hom₂.ext (Category.comp_id θ.α) (Category.comp_id θ.β) (Category.comp_id θ.ε)
  assoc θ θ' θ'' := Hom₂.ext (Category.assoc θ.α θ'.α θ''.α) (Category.assoc θ.β θ'.β θ''.β)
    (Category.assoc θ.ε θ'.ε θ''.ε)

/-- The hom-categories of the cospan 2-category on `X' ⟶ X`, the type of the 1-cells that
`categoryStruct` and the whiskerings return (instance search does not unfold it to `X'.Hom X`).
It is `homCategory` re-registered on `X' ⟶ X`, at the generality of any simplicial category with
fibrations: only the hom-categories of Definition 5.7.8. Users stating Lemma 5.7.12 or
adjunctions in this 2-category need `InfinityCosmos C`.
Not claimed: a `Bicategory` or `Bicategory.Strict` instance on `CartesianCospan C` built on it.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
noncomputable instance homCategory' (X' X : CartesianCospan C) : Category (X' ⟶ X) :=
  homCategory X' X

/-- Left whiskering `Hθ = (αa_H, βb_H, εe_H)` of a 2-cell `θ : F ⇒ G` of cospans by a 1-cell `H`,
a 2-cell `H ≫ F ⇒ H ≫ G`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
noncomputable def Hom₂.whiskerLeft {X'' X' X : CartesianCospan C} (H : X'' ⟶ X')
    {F G : X' ⟶ X} (θ : Hom₂ F G) : Hom₂ (X' := X'') (X := X) (H ≫ F) (H ≫ G) where
  α := eqToHom (hoPrewhisker_obj_hoHom H.a F.a).symm ≫ (hoPrewhisker H.a X.A).map θ.α ≫
    eqToHom (hoPrewhisker_obj_hoHom H.a G.a)
  β := eqToHom (hoPrewhisker_obj_hoHom H.b F.b).symm ≫ (hoPrewhisker H.b X.B).map θ.β ≫
    eqToHom (hoPrewhisker_obj_hoHom H.b G.b)
  ε := eqToHom (hoPrewhisker_obj_hoHom H.e F.e).symm ≫ (hoPrewhisker H.e X.E).map θ.ε ≫
    eqToHom (hoPrewhisker_obj_hoHom H.e G.e)
  comm_ε := by
    simp only [Functor.map_comp, eqToHom_map, Arrow.arrow_mk_eqToHom_comp,
      Arrow.arrow_mk_comp_eqToHom]
    calc Arrow.mk ((hoWhisker X''.E X.p).map ((hoPrewhisker H.e X.E).map θ.ε))
        _ = Arrow.mk ((hoPrewhisker H.e X.B).map ((hoWhisker X'.E X.p).map θ.ε)) :=
          arrow_mk_functor_congr (hoPrewhisker_comp_hoWhisker H.e X.p) θ.ε
        _ = Arrow.mk ((hoPrewhisker H.e X.B).map ((hoPrewhisker X'.p X.B).map θ.β)) :=
          arrow_mk_map_congr _ θ.comm_ε
        _ = Arrow.mk ((hoPrewhisker (H.e ≫ X'.p) X.B).map θ.β) := by
          rw [hoPrewhisker_comp, Functor.comp_map]
        _ = Arrow.mk ((hoPrewhisker (X''.p ≫ H.b) X.B).map θ.β) := by rw [H.comm]
        _ = Arrow.mk ((hoPrewhisker X''.p X.B).map ((hoPrewhisker H.b X.B).map θ.β)) := by
          rw [hoPrewhisker_comp, Functor.comp_map]
  comm_φ := by
    show _ ≫ Hom.compφ H G = Hom.compφ H F ≫ _
    have hφ : H.φ = eqToHom (hoWhisker_obj_hoHom H.a X'.k) ≫
        (eqToHom (hoWhisker_obj_hoHom H.a X'.k).symm ≫ H.φ ≫
          eqToHom (hoPrewhisker_obj_hoHom X''.k H.b)) ≫
        eqToHom (hoPrewhisker_obj_hoHom X''.k H.b).symm := by
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        eqToHom_trans_assoc, Category.id_comp]
    generalize eqToHom (hoWhisker_obj_hoHom H.a X'.k).symm ≫ H.φ ≫
      eqToHom (hoPrewhisker_obj_hoHom X''.k H.b) = σ at hφ
    simp only [Hom.compφ, hφ, Functor.map_comp, eqToHom_map, Category.assoc]
    have hα := Functor.congr_hom (hoPrewhisker_comp_hoWhisker H.a X.k) θ.α
    have hβ₁ := Functor.congr_hom (hoPrewhisker_comp H.a X'.k X.B).symm θ.β
    have hβ₂ := Functor.congr_hom (hoPrewhisker_comp X''.k H.b X.B).symm θ.β
    simp only [Functor.comp_map] at hα hβ₁ hβ₂
    rw [hα, hβ₂]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Functor.map_comp_assoc, θ.comm_φ, Functor.map_comp_assoc, hβ₁]
    simp only [Category.assoc, eqToHom_trans_assoc]
    rw [hoWhisker_map_comp_hoPrewhisker_map_assoc]
    simp only [eqToHom_trans, eqToHom_trans_assoc]

/-- Right whiskering `θK = (a_Kα, b_Kβ, e_Kε)` of a 2-cell `θ : F ⇒ G` of cospans by a 1-cell `K`,
a 2-cell `F ≫ K ⇒ G ≫ K`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.8.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.1; Johnson–Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-cospans-with-a-cartesian-fibration-leg. -/
noncomputable def Hom₂.whiskerRight {X' X X₀ : CartesianCospan C} {F G : X' ⟶ X}
    (θ : Hom₂ F G) (K : X ⟶ X₀) : Hom₂ (X' := X') (X := X₀) (F ≫ K) (G ≫ K) where
  α := eqToHom (hoWhisker_obj_hoHom F.a K.a).symm ≫ (hoWhisker X'.A K.a).map θ.α ≫
    eqToHom (hoWhisker_obj_hoHom G.a K.a)
  β := eqToHom (hoWhisker_obj_hoHom F.b K.b).symm ≫ (hoWhisker X'.B K.b).map θ.β ≫
    eqToHom (hoWhisker_obj_hoHom G.b K.b)
  ε := eqToHom (hoWhisker_obj_hoHom F.e K.e).symm ≫ (hoWhisker X'.E K.e).map θ.ε ≫
    eqToHom (hoWhisker_obj_hoHom G.e K.e)
  comm_ε := by
    simp only [Functor.map_comp, eqToHom_map, Arrow.arrow_mk_eqToHom_comp,
      Arrow.arrow_mk_comp_eqToHom]
    calc Arrow.mk ((hoWhisker X'.E X₀.p).map ((hoWhisker X'.E K.e).map θ.ε))
        _ = Arrow.mk ((hoWhisker X'.E (K.e ≫ X₀.p)).map θ.ε) := by
          rw [hoWhisker_comp, Functor.comp_map]
        _ = Arrow.mk ((hoWhisker X'.E (X.p ≫ K.b)).map θ.ε) := by rw [K.comm]
        _ = Arrow.mk ((hoWhisker X'.E K.b).map ((hoWhisker X'.E X.p).map θ.ε)) := by
          rw [hoWhisker_comp, Functor.comp_map]
        _ = Arrow.mk ((hoWhisker X'.E K.b).map ((hoPrewhisker X'.p X.B).map θ.β)) :=
          arrow_mk_map_congr _ θ.comm_ε
        _ = Arrow.mk ((hoPrewhisker X'.p X₀.B).map ((hoWhisker X'.B K.b).map θ.β)) :=
          arrow_mk_functor_congr (hoPrewhisker_comp_hoWhisker X'.p K.b) θ.β
  comm_φ := by
    show _ ≫ Hom.compφ G K = Hom.compφ F K ≫ _
    have hφ : K.φ = eqToHom (hoWhisker_obj_hoHom K.a X₀.k) ≫
        (eqToHom (hoWhisker_obj_hoHom K.a X₀.k).symm ≫ K.φ ≫
          eqToHom (hoPrewhisker_obj_hoHom X.k K.b)) ≫
        eqToHom (hoPrewhisker_obj_hoHom X.k K.b).symm := by
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
        eqToHom_trans_assoc, Category.id_comp]
    generalize eqToHom (hoWhisker_obj_hoHom K.a X₀.k).symm ≫ K.φ ≫
      eqToHom (hoPrewhisker_obj_hoHom X.k K.b) = σ at hφ
    simp only [Hom.compφ, hφ, Functor.map_comp, eqToHom_map, Category.assoc]
    have hα₁ := Functor.congr_hom (hoWhisker_comp X'.A K.a X₀.k).symm θ.α
    have hα₂ := Functor.congr_hom (hoWhisker_comp X'.A X.k K.b) θ.α
    have hβ := Functor.congr_hom (hoPrewhisker_comp_hoWhisker X'.k K.b) θ.β
    simp only [Functor.comp_map] at hα₁ hα₂ hβ
    rw [hα₁]
    simp only [Category.assoc, eqToHom_trans_assoc]
    rw [hoWhisker_map_comp_hoPrewhisker_map_assoc, hα₂]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Functor.map_comp_assoc, θ.comm_φ, Functor.map_comp_assoc, hβ]
    simp only [Category.assoc, eqToHom_trans]

end CartesianCospan

/-- The 2-cell `p₀ψ ⇒ p₁ψ` of `h Fun(X, A)` represented by `⌜ψ⌝ : X ⟶ A^𝟚`: the image in the
homotopy category of the edge `ψ^*(counit)` of `Fun(X, A)`, as an arrow.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
noncomputable def ArrowObject.twoCell {A X : C} (P : ArrowObject A) (ψ : X ⟶ P.obj) :
    Arrow (SSet.hoFunctor.obj (sHom X A)) :=
  Arrow.mk (SSet.Truncated.HomotopyCategory.homMk (V := (SSet.truncation 2).obj (sHom X A))
    ⟨SSet.yonedaEquiv (P.counit ≫ eHomWhiskerRight SSet ψ A), rfl, rfl⟩)

variable (C) in
/-- An object of `hK⊡`: a pullback square `h ≫ p = q ≫ k` (with `F = A ×_B E`) whose verticals
`q : F ↠ A` and `p : E ↠ B` are cartesian fibrations.
This is only the type of objects of `hK⊡` (Definition 5.7.10, first bullet), over a simplicial
category with fibrations, not an ∞-cosmos. Its users in the usual sense (`Hom`, `Hom₂`,
`Hom.id`, `Hom.comp`, `forget`, Lemma 5.7.12) need `InfinityCosmos C`, which is not assumed here.
Not claimed: the standard strict 2-category on this carrier. There is no `CategoryStruct` or
`Bicategory` instance, `Hom.id` and `Hom.comp` take cartesianness as hypotheses, and 2-cells have
no whiskering.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
structure CartesianPullbackSquare extends CartesianCospan C where
  /-- the pullback and its legs -/
  F : C
  h : F ⟶ E
  q : F ⟶ A
  w : h ≫ p = q ≫ k
  isPullback : IsEnrichedLimit (PullbackCone.mk h q w)
  isCartesianFibration_q : IsCartesianFibration q

/-- A 1-cell of `hK⊡`, a cube (5.7.11) over a 1-cell `(a, b, e, φ)` of cospans: `ℓ : F' ⟶ F` with
`qℓ = aq'`, and a 2-cell `χ : hℓ ⇒ eh'` that is a `p`-cartesian lift of `φq'`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
structure CartesianPullbackSquare.Hom (X' X : CartesianPullbackSquare C) extends
    CartesianCospan.Hom X'.toCartesianCospan X.toCartesianCospan where
  /-- the map of pullbacks -/
  ℓ : X'.F ⟶ X.F
  comm_q : ℓ ≫ X.q = X'.q ≫ a
  /-- the 2-cell `χ : hℓ ⇒ eh'`, lying over `φq'`, every representing map of which is cartesian -/
  χ : (hoWhisker X'.F X.h).obj (hoHom ℓ) ⟶ (hoPrewhisker X'.h X.E).obj (hoHom e)
  isLift : Arrow.mk ((hoWhisker X'.F X.p).map χ) = Arrow.mk ((hoPrewhisker X'.q X.B).map φ)
  isCartesian : ∀ (P : ArrowObject X.E) (ψ : X'.F ⟶ P.obj),
    P.twoCell ψ = Arrow.mk χ → IsCartesianArrow X.p P ψ

/-- A 2-cell `(α, β, ε, λ)` of `hK⊡`: a 2-cell of cospans with `λ : ℓ ⇒ ℓ̄` a lift of `αq'`
(`qλ = αq'`) such that `χ̄ · hλ = εh' · χ`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
structure CartesianPullbackSquare.Hom₂ {X' X : CartesianPullbackSquare C} (F G : X'.Hom X)
    extends CartesianCospan.Hom₂ F.toHom G.toHom where
  /-- the 2-cell `λ : ℓ ⇒ ℓ̄` -/
  lam : hoHom F.ℓ ⟶ hoHom G.ℓ
  lift_lam : Arrow.mk ((hoWhisker X'.F X.q).map lam) = Arrow.mk ((hoPrewhisker X'.q X.A).map α)
  comm_χ : (hoWhisker X'.F X.h).map lam ≫ G.χ = F.χ ≫ (hoPrewhisker X'.h X.E).map ε

attribute [ext] CartesianPullbackSquare.Hom₂

namespace CartesianPullbackSquare

/-- The identity 2-cell `(1, 1, 1, 1)` of a cube.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
noncomputable def Hom₂.id {X' X : CartesianPullbackSquare C} (F : X'.Hom X) : Hom₂ F F where
  toHom₂ := CartesianCospan.Hom₂.id F.toHom
  lam := 𝟙 _
  lift_lam := by
    simp only [CartesianCospan.Hom₂.id, CategoryTheory.Functor.map_id]
    rw [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom, F.comm_q]
  comm_χ := by
    simp only [CartesianCospan.Hom₂.id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id]

/-- The vertical composite `(α ≫ α', β ≫ β', ε ≫ ε', λ ≫ λ')` of 2-cells of cubes.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
noncomputable def Hom₂.comp {X' X : CartesianPullbackSquare C} {F G H : X'.Hom X}
    (θ : Hom₂ F G) (θ' : Hom₂ G H) : Hom₂ F H where
  toHom₂ := CartesianCospan.Hom₂.comp θ.toHom₂ θ'.toHom₂
  lam := θ.lam ≫ θ'.lam
  lift_lam := by
    simp only [CartesianCospan.Hom₂.comp, CategoryTheory.Functor.map_comp]
    exact arrow_mk_comp_congr θ.lift_lam θ'.lift_lam
  comm_χ := by
    simp only [CartesianCospan.Hom₂.comp, CategoryTheory.Functor.map_comp, Category.assoc,
      θ'.comm_χ, reassoc_of% θ.comm_χ]

/-- The hom-categories of `hK⊡`: 2-cells `(α, β, ε, λ)` under vertical composition.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
noncomputable instance homCategory (X' X : CartesianPullbackSquare C) :
    Category (X'.Hom X) where
  Hom := Hom₂
  id := Hom₂.id
  comp := Hom₂.comp
  id_comp θ := Hom₂.ext (Category.id_comp θ.α) (Category.id_comp θ.β) (Category.id_comp θ.ε)
    (Category.id_comp θ.lam)
  comp_id θ := Hom₂.ext (Category.comp_id θ.α) (Category.comp_id θ.β) (Category.comp_id θ.ε)
    (Category.comp_id θ.lam)
  assoc θ θ' θ'' := Hom₂.ext (Category.assoc θ.α θ'.α θ''.α) (Category.assoc θ.β θ'.β θ''.β)
    (Category.assoc θ.ε θ'.ε θ''.ε) (Category.assoc θ.lam θ'.lam θ''.lam)

/-- The 2-cell `χ : h1 ⇒ 1h` of the identity cube.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
noncomputable def idχ (X : CartesianPullbackSquare C) :
    (hoWhisker X.F X.h).obj (hoHom (𝟙 X.F)) ⟶ (hoPrewhisker X.h X.E).obj (hoHom (𝟙 X.E)) :=
  eqToHom (by simp only [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom, Category.id_comp,
    Category.comp_id])

/-- The identity cube of `X` over the identity 1-cell of cospans. It is a 1-cell of `hK⊡` once
the identity 2-cell of `h` is `p`-cartesian (`hX`), which Lemma 5.1.6(i) gives in an ∞-cosmos.
The identity cube is implied by ⸤strict 2-category⸥ and by `U` being a
2-functor. The identity here is conditional on `hX`. Not claimed: that `hX` holds; Lemma 5.1.6(i)
for `IsCartesianArrow` is not proved in this library.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
noncomputable def Hom.id (X : CartesianPullbackSquare C)
    (hX : ∀ (P : ArrowObject X.E) (ψ : X.F ⟶ P.obj),
      P.twoCell ψ = Arrow.mk (𝟙 (hoHom X.h)) → IsCartesianArrow X.p P ψ) : X.Hom X where
  toHom := ⟨𝟙 X.A, 𝟙 X.B, 𝟙 X.E, by rw [Category.id_comp, Category.comp_id],
    eqToHom (by simp only [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom, Category.id_comp,
      Category.comp_id])⟩
  ℓ := 𝟙 X.F
  comm_q := (Category.id_comp _).trans (Category.comp_id _).symm
  χ := X.idχ
  isLift := by
    rw [idχ, eqToHom_map, eqToHom_map, arrow_mk_eqToHom, arrow_mk_eqToHom]
    exact congrArg (fun x => Arrow.mk (𝟙 x)) (by
      simp only [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom, Category.id_comp, X.w])
  isCartesian P ψ h := hX P ψ (h.trans ((arrow_mk_eqToHom _).trans
    (congrArg (fun x => Arrow.mk (𝟙 x)) (by rw [hoWhisker_obj_hoHom, Category.id_comp]))))

/-- The 2-cell of the pasted cube of `F : X'' ⟶ X'` and `G : X' ⟶ X`: `G.χ` pre-whiskered by
`ℓ'`, followed by `F.χ` whiskered by `e`, a 2-cell `h(ℓ'ℓ) ⇒ (e'e)h''` (diagrammatic order).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
noncomputable def Hom.compχ {X'' X' X : CartesianPullbackSquare C} (F : X''.Hom X')
    (G : X'.Hom X) :
    (hoWhisker X''.F X.h).obj (hoHom (F.ℓ ≫ G.ℓ)) ⟶
      (hoPrewhisker X''.h X.E).obj (hoHom (F.e ≫ G.e)) :=
  eqToHom (by simp only [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom, Category.assoc]) ≫
    (hoPrewhisker F.ℓ X.E).map G.χ ≫
    eqToHom (by simp only [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom, Category.assoc]) ≫
    (hoWhisker X''.F G.e).map F.χ ≫
    eqToHom (by simp only [hoWhisker_obj_hoHom, hoPrewhisker_obj_hoHom, Category.assoc])

/-- The pasted cube of `F : X'' ⟶ X'` and `G : X' ⟶ X`, over the composite 1-cell of cospans. It
is a 1-cell of `hK⊡` once its 2-cell `Hom.compχ F G` is `p`-cartesian (`hFG`). This can fail: the
whiskered cell `eχ'` need not be `p`-cartesian.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
noncomputable def Hom.comp {X'' X' X : CartesianPullbackSquare C} (F : X''.Hom X')
    (G : X'.Hom X) (hFG : ∀ (P : ArrowObject X.E) (ψ : X''.F ⟶ P.obj),
      P.twoCell ψ = Arrow.mk (Hom.compχ F G) → IsCartesianArrow X.p P ψ) : X''.Hom X where
  toHom := ⟨F.a ≫ G.a, F.b ≫ G.b, F.e ≫ G.e, by rw [Category.assoc, G.comm, reassoc_of% F.comm],
    CartesianCospan.Hom.compφ F.toHom G.toHom⟩
  ℓ := F.ℓ ≫ G.ℓ
  comm_q := by rw [Category.assoc, G.comm_q, reassoc_of% F.comm_q]
  χ := Hom.compχ F G
  isLift := by
    simp only [Hom.compχ, CartesianCospan.Hom.compφ, CategoryTheory.Functor.map_comp,
      eqToHom_map]
    refine arrow_mk_paste ?_ ?_
    · calc Arrow.mk ((hoWhisker X''.F X.p).map ((hoPrewhisker F.ℓ X.E).map G.χ))
          _ = Arrow.mk ((hoPrewhisker F.ℓ X.B).map ((hoWhisker X'.F X.p).map G.χ)) := by
            exact arrow_mk_functor_congr (hoPrewhisker_comp_hoWhisker F.ℓ X.p) G.χ
          _ = Arrow.mk ((hoPrewhisker F.ℓ X.B).map ((hoPrewhisker X'.q X.B).map G.φ)) :=
            arrow_mk_map_congr _ G.isLift
          _ = Arrow.mk ((hoPrewhisker (F.ℓ ≫ X'.q) X.B).map G.φ) := by
            rw [hoPrewhisker_comp, Functor.comp_map]
          _ = Arrow.mk ((hoPrewhisker (X''.q ≫ F.a) X.B).map G.φ) := by rw [F.comm_q]
          _ = Arrow.mk ((hoPrewhisker X''.q X.B).map ((hoPrewhisker F.a X.B).map G.φ)) := by
            rw [hoPrewhisker_comp, Functor.comp_map]
    · calc Arrow.mk ((hoWhisker X''.F X.p).map ((hoWhisker X''.F G.e).map F.χ))
          _ = Arrow.mk ((hoWhisker X''.F (G.e ≫ X.p)).map F.χ) := by
            rw [hoWhisker_comp, Functor.comp_map]
          _ = Arrow.mk ((hoWhisker X''.F (X'.p ≫ G.b)).map F.χ) := by rw [G.comm]
          _ = Arrow.mk ((hoWhisker X''.F G.b).map ((hoWhisker X''.F X'.p).map F.χ)) := by
            rw [hoWhisker_comp, Functor.comp_map]
          _ = Arrow.mk ((hoWhisker X''.F G.b).map ((hoPrewhisker X''.q X'.B).map F.φ)) :=
            arrow_mk_map_congr _ F.isLift
          _ = Arrow.mk ((hoPrewhisker X''.q X.B).map ((hoWhisker X''.A G.b).map F.φ)) := by
            exact arrow_mk_functor_congr (hoPrewhisker_comp_hoWhisker X''.q G.b) F.φ
  isCartesian := hFG

/-- The forgetful 2-functor `U : hK⊡ → hK` on hom-categories: `(α, β, ε, λ) ↦ (α, β, ε)`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.10.
See more: Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition
6.1.4; Riehl–Verity, Infinity category theory from scratch; Johnson–Yau, 2-Dimensional Categories,
arXiv:2002.06055, Definition 2.1.16.
Catalogue: ht-def-2-category-of-pullback-squares-with-cartesian-fibration-vert. -/
noncomputable def forget (X' X : CartesianPullbackSquare C) :
    X'.Hom X ⥤ X'.toCartesianCospan.Hom X.toCartesianCospan where
  obj F := F.toHom
  map θ := θ.toHom₂
  map_id _ := rfl
  map_comp _ _ := rfl

end CartesianPullbackSquare

end CategoryTheory.InfinityCosmos

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- An object of the lax slice `B⫽a`: a 1-cell `hom : dom ⟶ a`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.4.
See more: Johnson, Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 7.1.1 (F the identity);
Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition 6.2.1.
Catalogue: ht-def-lax-slice-2-category. -/
structure LaxSlice (a : B) where
  /-- The domain `X` of `f : X → A`. -/
  dom : B
  /-- The 1-cell `f : X → A`. -/
  hom : dom ⟶ a

namespace LaxSlice

variable {a : B}

/-- A 1-cell of the lax slice from `f` to `g`: a 1-cell `s` and a 2-cell `σ : f ⟶ s ≫ g`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.4.
See more: Johnson, Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 7.1.1 (F the identity);
Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition 6.2.1.
Catalogue: ht-def-lax-slice-2-category. -/
@[ext] structure Hom (x y : LaxSlice a) where
  /-- The underlying 1-cell `s`. -/
  map : x.dom ⟶ y.dom
  /-- The comparison 2-cell `σ : f ⇒ gs`. -/
  cell : x.hom ⟶ map ≫ y.hom

/-- A 2-cell of the lax slice from `(s, σ)` to `(s', σ')`: `θ : s ⟶ s'` with `gθ · σ = σ'`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.4.
See more: Johnson, Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 7.1.1 (F the identity);
Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition 6.2.1.
Catalogue: ht-def-lax-slice-2-category. -/
@[ext] structure Hom₂ {x y : LaxSlice a} (f g : Hom x y) where
  /-- The underlying 2-cell `θ`. -/
  cell : f.map ⟶ g.map
  w : f.cell ≫ cell ▷ y.hom = g.cell

/-- Identities `(𝟙, λ⁻¹)`, composite `(s ≫ t, σ ≫ s ◁ τ ≫ α⁻¹)` of 1-cells of the lax slice.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.4.
See more: Johnson, Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 7.1.1 (F the identity);
Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition 6.2.1.
Catalogue: ht-def-lax-slice-2-category. -/
instance categoryStruct : CategoryStruct (LaxSlice a) where
  Hom := Hom
  id x := ⟨𝟙 x.dom, (λ_ x.hom).inv⟩
  comp {_ _ z} f g := ⟨f.map ≫ g.map, f.cell ≫ f.map ◁ g.cell ≫ (α_ f.map g.map z.hom).inv⟩

/-- The hom-categories of the lax slice: compatible 2-cells, composed vertically.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.4.
See more: Johnson, Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 7.1.1 (F the identity);
Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition 6.2.1.
Catalogue: ht-def-lax-slice-2-category. -/
instance homCategory (x y : LaxSlice a) : Category (x ⟶ y) where
  Hom := Hom₂
  id f := ⟨𝟙 f.map, by rw [id_whiskerRight, Category.comp_id]⟩
  comp η θ := ⟨η.cell ≫ θ.cell, by rw [comp_whiskerRight, reassoc_of% η.w, θ.w]⟩
  id_comp η := Hom₂.ext (Category.id_comp η.cell)
  comp_id η := Hom₂.ext (Category.comp_id η.cell)
  assoc η θ ι := Hom₂.ext (Category.assoc η.cell θ.cell ι.cell)

/-- The lax slice 2-category `B⫽a`: whiskering and coherence cells are those of `B`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 5.7.4.
See more: Johnson, Yau, 2-Dimensional Categories, arXiv:2002.06055, Definition 7.1.1 (F the identity);
Riehl–Verity, Fibrations and Yoneda's lemma in an ∞-cosmos, arXiv:1506.05500, Definition 6.2.1.
Catalogue: ht-def-lax-slice-2-category. -/
instance bicategory : Bicategory (LaxSlice a) where
  whiskerLeft {_ _ z} f g h η := Hom₂.mk (f := f ≫ g) (g := f ≫ h) (f.map ◁ Hom₂.cell η) (by
    show (f.cell ≫ f.map ◁ g.cell ≫ (α_ _ _ _).inv) ≫ (f.map ◁ Hom₂.cell η) ▷ z.hom =
      f.cell ≫ f.map ◁ h.cell ≫ (α_ _ _ _).inv
    rw [← Hom₂.w η]; bicategory)
  whiskerRight {_ _ z} {f g} η h := Hom₂.mk (f := f ≫ h) (g := g ≫ h) (Hom₂.cell η ▷ h.map) (by
    show (f.cell ≫ f.map ◁ h.cell ≫ (α_ _ _ _).inv) ≫ (Hom₂.cell η ▷ h.map) ▷ z.hom =
      g.cell ≫ g.map ◁ h.cell ≫ (α_ g.map h.map z.hom).inv
    rw [← Hom₂.w η]
    simp only [Category.assoc, ← whisker_exchange_assoc, associator_inv_naturality_left])
  associator {_ _ _ _} f g h := ⟨Hom₂.mk (f := (f ≫ g) ≫ h) (g := f ≫ g ≫ h) (α_ _ _ _).hom (by
      show ((f.cell ≫ f.map ◁ g.cell ≫ (α_ _ _ _).inv) ≫ (f.map ≫ g.map) ◁ h.cell ≫
        (α_ _ _ _).inv) ≫ (α_ f.map g.map h.map).hom ▷ _ = f.cell ≫
          f.map ◁ (g.cell ≫ g.map ◁ h.cell ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv
      bicategory),
    Hom₂.mk (f := f ≫ g ≫ h) (g := (f ≫ g) ≫ h) (α_ _ _ _).inv (by
      show (f.cell ≫ f.map ◁ (g.cell ≫ g.map ◁ h.cell ≫ (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫
        (α_ f.map g.map h.map).inv ▷ _ = (f.cell ≫ f.map ◁ g.cell ≫ (α_ _ _ _).inv) ≫
          (f.map ≫ g.map) ◁ h.cell ≫ (α_ _ _ _).inv
      bicategory),
    Hom₂.ext (Iso.hom_inv_id _), Hom₂.ext (Iso.inv_hom_id _)⟩
  leftUnitor {x _} f := ⟨Hom₂.mk (f := 𝟙 _ ≫ f) (g := f) (λ_ f.map).hom (by
      show ((λ_ x.hom).inv ≫ 𝟙 _ ◁ f.cell ≫ (α_ _ _ _).inv) ≫ (λ_ f.map).hom ▷ _ = f.cell
      bicategory),
    Hom₂.mk (f := f) (g := 𝟙 _ ≫ f) (λ_ f.map).inv (by
      show f.cell ≫ (λ_ f.map).inv ▷ _ = (λ_ x.hom).inv ≫ 𝟙 _ ◁ f.cell ≫ (α_ _ _ _).inv
      bicategory),
    Hom₂.ext (Iso.hom_inv_id _), Hom₂.ext (Iso.inv_hom_id _)⟩
  rightUnitor {_ y} f := ⟨Hom₂.mk (f := f ≫ 𝟙 _) (g := f) (ρ_ f.map).hom (by
      show (f.cell ≫ f.map ◁ (λ_ y.hom).inv ≫ (α_ _ _ _).inv) ≫ (ρ_ f.map).hom ▷ _ = f.cell
      bicategory),
    Hom₂.mk (f := f) (g := f ≫ 𝟙 _) (ρ_ f.map).inv (by
      show f.cell ≫ (ρ_ f.map).inv ▷ _ = f.cell ≫ f.map ◁ (λ_ y.hom).inv ≫ (α_ _ _ _).inv
      bicategory),
    Hom₂.ext (Iso.hom_inv_id _), Hom₂.ext (Iso.inv_hom_id _)⟩
  whiskerLeft_id f g := Hom₂.ext (whiskerLeft_id f.map g.map)
  whiskerLeft_comp f _ _ _ η θ := Hom₂.ext (whiskerLeft_comp f.map (Hom₂.cell η) (Hom₂.cell θ))
  id_whiskerLeft η := Hom₂.ext (id_whiskerLeft (Hom₂.cell η))
  comp_whiskerLeft f g _ _ η := Hom₂.ext (comp_whiskerLeft f.map g.map (Hom₂.cell η))
  id_whiskerRight f g := Hom₂.ext (id_whiskerRight f.map g.map)
  comp_whiskerRight η θ i := Hom₂.ext (comp_whiskerRight (Hom₂.cell η) (Hom₂.cell θ) i.map)
  whiskerRight_id η := Hom₂.ext (whiskerRight_id (Hom₂.cell η))
  whiskerRight_comp η g h := Hom₂.ext (whiskerRight_comp (Hom₂.cell η) g.map h.map)
  whisker_assoc f _ _ η h := Hom₂.ext (whisker_assoc f.map (Hom₂.cell η) h.map)
  whisker_exchange η θ := Hom₂.ext (whisker_exchange (Hom₂.cell η) (Hom₂.cell θ))
  pentagon f g h i := Hom₂.ext (pentagon f.map g.map h.map i.map)
  triangle f g := Hom₂.ext (triangle f.map g.map)

end LaxSlice

end CategoryTheory.Bicategory
