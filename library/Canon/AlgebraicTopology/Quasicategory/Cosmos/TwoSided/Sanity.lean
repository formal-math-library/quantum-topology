import Canon.AlgebraicTopology.Quasicategory.Cosmos.TwoSided
import Canon.AlgebraicTopology.Quasicategory.Cosmos.InfinityCosmos.Axioms
import Canon.AlgebraicTopology.Quasicategory.Cosmos.Cocartesian.Sanity

universe v u

open CategoryTheory Limits Simplicial SimplicialCategory Opposite HomotopicalAlgebra
  InfinityCosmos MonoidalCategory CartesianMonoidalCategory

namespace TwoSidedSanity

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [CategoryWithFibrations C]

/-- Agreement: at a point `X = 1`, precomposition functors are Canon's precomposition functors on
represented commas.
Catalogue: ht-con-pre-and-postcomposition-functors-on-mapping-spaces. -/
theorem isPrecompositionFunctor_iff_isPrecomposition {Y A one Hw Hx : C} {y : Y ⟶ A}
    (R : RepresentedComma y) (L : RightComma R.proj) (hone : IsTerminal one)
    (α : one ⟶ L.arrB.obj) (ℓw : Hw ⟶ R.obj) (ℓx : Hx ⟶ R.obj) (αstar : Hx ⟶ Hw) :
    IsPrecompositionFunctor R L α ℓw (hone.from Hw) ℓx (hone.from Hx) αstar ↔
      R.IsPrecomposition L hone α ℓw ℓx αstar := by
  constructor
  · rintro ⟨h₁, h₂, -, χ, hχ⟩
    exact ⟨h₁, h₂, χ, hχ⟩
  · rintro ⟨h₁, h₂, χ, hχ⟩
    exact ⟨h₁, h₂, hone.hom_ext _ _, χ, hχ⟩

/-- Direction: `γ_*` runs from the fibre over the domain `y` of `γ : y ⇒ z` to the fibre over its
codomain `z`, and the `p₁`-cocartesian lift starts at the fibre inclusion of `Hom_A(x, y)`.
Catalogue: ht-con-pre-and-postcomposition-functors-on-mapping-spaces. -/
theorem isPostcompositionFunctor_direction {X Y A H Hy Hz : C} {x : Y ⟶ A} {P : ArrowObject A}
    {φ : H ⟶ P.obj} {leg : H ⟶ Y} {p₁ : H ⟶ A} {L : LeftComma p₁} {γ : X ⟶ L.arrB.obj}
    {ℓy : Hy ⟶ H} {πy : Hy ⟶ X} {ℓz : Hz ⟶ H} {πz : Hz ⟶ X} {γstar : Hy ⟶ Hz}
    (h : IsPostcompositionFunctor x P φ leg L γ ℓy πy ℓz πz γstar) :
    ℓy ≫ p₁ = πy ≫ γ ≫ L.arrB.dom ∧ ℓz ≫ p₁ = πz ≫ γ ≫ L.arrB.cod ∧
      ∃ χ : Hy ⟶ L.arrE.obj, IsCocartesianArrow p₁ L.arrE χ ∧ χ ≫ L.arrE.dom = ℓy := by
  obtain ⟨-, h₁, h₂, -, χ, hχ, -, hd, -⟩ := h
  exact ⟨h₁.w, h₂.w, χ, hχ, hd⟩

omit [SimplicialCategory C] [CategoryWithFibrations C] in
/-- `(f, g) ≫ π_A = f`. -/
private theorem lift_fst' {A B W : C} {c : BinaryFan A B} (hc : IsLimit c) (f : W ⟶ A)
    (g : W ⟶ B) : hc.lift (BinaryFan.mk f g) ≫ c.fst = f :=
  hc.fac (BinaryFan.mk f g) ⟨.left⟩

omit [SimplicialCategory C] [CategoryWithFibrations C] in
/-- `(f, g) ≫ π_B = g`. -/
private theorem lift_snd' {A B W : C} {c : BinaryFan A B} (hc : IsLimit c) (f : W ⟶ A)
    (g : W ⟶ B) : hc.lift (BinaryFan.mk f g) ≫ c.snd = g :=
  hc.fac (BinaryFan.mk f g) ⟨.right⟩

omit [SimplicialCategory C] [CategoryWithFibrations C] in
/-- A map into `A × B` is the pairing of its components. -/
private theorem lift_comp_fst_snd {A B W : C} {c : BinaryFan A B} (hc : IsLimit c) (f : W ⟶ c.pt) :
    hc.lift (BinaryFan.mk (f ≫ c.fst) (f ≫ c.snd)) = f :=
  BinaryFan.IsLimit.hom_ext hc (lift_fst' hc _ _) (lift_snd' hc _ _)

/-- Test (Exercise 7.1.i, isofibration part): the product span `A ← A × B → B` is a two-sided
isofibration.
Catalogue: ht-def-two-sided-isofibration. -/
theorem isTwoSidedIsofibration_fst_snd [InfinityCosmos C] {A B : C} {c : BinaryFan A B}
    (hc : IsLimit c) : IsTwoSidedIsofibration hc c.fst c.snd := by
  have e : hc.lift (BinaryFan.mk c.fst c.snd) = (Iso.refl c.pt).hom :=
    BinaryFan.IsLimit.hom_ext hc ((lift_fst' hc _ _).trans (Category.id_comp _).symm)
      ((lift_snd' hc _ _).trans (Category.id_comp _).symm)
  unfold IsTwoSidedIsofibration
  rw [e]
  exact InfinityCosmos.fibration_of_isIso (Iso.refl c.pt).hom

omit [SimplicialCategory C] in
/-- Non-instance: the identity span `A ← A → A` is not a two-sided isofibration when the diagonal
`A ⟶ A × A` is not an isofibration (although both legs are).
Catalogue: ht-def-two-sided-isofibration. -/
theorem not_isTwoSidedIsofibration_id {A : C} {c : BinaryFan A A} (hc : IsLimit c)
    (h : ¬ Fibration (hc.lift (BinaryFan.mk (𝟙 A) (𝟙 A)))) :
    ¬ IsTwoSidedIsofibration hc (𝟙 A) (𝟙 A) :=
  h

/-- Well-formedness: in an ∞-cosmos, being a two-sided isofibration does not depend on the chosen
product `A × B`.
Catalogue: ht-def-two-sided-isofibration. -/
theorem isTwoSidedIsofibration_iff_of_isLimit [InfinityCosmos C] {A B E : C}
    {c c' : BinaryFan A B} (hc : IsLimit c) (hc' : IsLimit c') (q : E ⟶ A) (p : E ⟶ B) :
    IsTwoSidedIsofibration hc q p ↔ IsTwoSidedIsofibration hc' q p := by
  have key : ∀ {c c' : BinaryFan A B} (hc : IsLimit c) (hc' : IsLimit c'),
      IsTwoSidedIsofibration hc q p → IsTwoSidedIsofibration hc' q p := by
    intro c c' hc hc' h
    have h₁ : (hc.conePointUniqueUpToIso hc').hom ≫ c'.fst = c.fst :=
      IsLimit.conePointUniqueUpToIso_hom_comp hc hc' ⟨.left⟩
    have h₂ : (hc.conePointUniqueUpToIso hc').hom ≫ c'.snd = c.snd :=
      IsLimit.conePointUniqueUpToIso_hom_comp hc hc' ⟨.right⟩
    have e : hc'.lift (BinaryFan.mk q p) =
        hc.lift (BinaryFan.mk q p) ≫ (hc.conePointUniqueUpToIso hc').hom :=
      BinaryFan.IsLimit.hom_ext hc'
        (by rw [lift_fst', Category.assoc, h₁, lift_fst'])
        (by rw [lift_snd', Category.assoc, h₂, lift_snd'])
    have := InfinityCosmos.comp (C := C)
    unfold IsTwoSidedIsofibration at h ⊢
    rw [e]
    exact ⟨MorphismProperty.comp_mem _ _ _ h.mem (InfinityCosmos.fibration_of_isIso _).mem⟩
  exact ⟨key hc hc', key hc' hc⟩

/-- Characterisation and agreement: a span cocartesian on the left is a two-sided isofibration
whose left leg is a cocartesian fibration, an object of `coCart(𝒦)/A`.
Catalogue: ht-def-two-sided-isofibration-cocartesian-on-the-left. -/
theorem isCocartesianOnLeft_left_leg {A B E : C} {c : BinaryFan A B} {hc : IsLimit c}
    {q : E ⟶ A} {p : E ⟶ B} (h : IsCocartesianOnLeft hc q p) :
    IsTwoSidedIsofibration hc q p ∧ IsCocartesianFibration q ∧
      Over.mk q ∈ (cocartOver A).obj :=
  ⟨h.1, h.2.1, h.2.1⟩

/-- Non-instance: a span one of whose `q`-cocartesian cells is carried by `p` to a non-invertible
2-cell is not cocartesian on the left.
Catalogue: ht-def-two-sided-isofibration-cocartesian-on-the-left. -/
theorem not_isCocartesianOnLeft_of_not_isIso {A B E X : C} {c : BinaryFan A B} (hc : IsLimit c)
    {q : E ⟶ A} {p : E ⟶ B} (PE : ArrowObject E) (PB : ArrowObject B) (pArr : PE.obj ⟶ PB.obj)
    (hp : IsCotensorMap p PE PB pArr) (ψ : X ⟶ PE.obj) (hψ : IsCocartesianArrow q PE ψ)
    (hn : ¬ IsIso (PB.twoCell (ψ ≫ pArr)).hom) : ¬ IsCocartesianOnLeft hc q p :=
  fun h => hn (h.2.2 PE PB pArr hp X ψ hψ)

/-- Agreement (Observation 7.2.3): the legs of a two-sided fibration are a cocartesian fibration
over `A` and a cartesian fibration over `B`, objects of `coCart(𝒦)/A` and `Cart(𝒦)/B`.
Catalogue: ht-def-two-sided-fibration. -/
theorem isTwoSidedFibration_legs {A B E : C} {c : BinaryFan A B} {hc : IsLimit c} {q : E ⟶ A}
    {p : E ⟶ B} (h : IsTwoSidedFibration hc q p) :
    IsCocartesianOnLeft hc q p ∧ Over.mk q ∈ (cocartOver A).obj ∧
      Over.mk p ∈ (cartOver B).obj :=
  ⟨h.1, h.1.2.1, h.2.1⟩

/-- Non-instance: a span one of whose `p`-cartesian cells is carried by `q` to a non-invertible
2-cell is not cartesian on the right, hence not a two-sided fibration.
Catalogue: ht-def-two-sided-fibration. -/
theorem not_isTwoSidedFibration_of_not_isIso {A B E X : C} {c : BinaryFan A B} (hc : IsLimit c)
    {q : E ⟶ A} {p : E ⟶ B} (PE : ArrowObject E) (PA : ArrowObject A) (qArr : PE.obj ⟶ PA.obj)
    (hq : IsCotensorMap q PE PA qArr) (χ : X ⟶ PE.obj) (hχ : IsCartesianArrow p PE χ)
    (hn : ¬ IsIso (PA.twoCell (χ ≫ qArr)).hom) : ¬ IsTwoSidedFibration hc q p :=
  fun h => hn (h.2.2.1 PE PA qArr hq X χ hχ)

/-- Non-instance: if the codomain of some generic `q`-cocartesian lift over `B` is not a cartesian
functor over `B`, the span is not a two-sided fibration (the compatibility of Theorem 7.1.4).
Catalogue: ht-def-two-sided-fibration. -/
theorem not_isTwoSidedFibration_of_not_isCartesianFunctor {A B E : C} {c : BinaryFan A B}
    (hc : IsLimit c) {q : E ⟶ A} {p : E ⟶ B} (L : LeftComma q) (χ : L.obj ⟶ L.arrE.obj)
    (hχ : IsCocartesianArrow q L.arrE χ) (hl : L.IsLift χ (𝟙 L.obj))
    (hB : χ ≫ L.arrE.cod ≫ p = L.q₀ ≫ p)
    (hn : ¬ IsCartesianFunctor p (L.q₀ ≫ p) (χ ≫ L.arrE.cod) (𝟙 B)) :
    ¬ IsTwoSidedFibration hc q p :=
  fun h => hn (h.2.2.2 L χ hχ hl hB)

/-- The multiplicative closure of `W` maps into that of `W'` along a functor carrying `W`
into `W'`. -/
private theorem multiplicativeClosure_map {D D' : Type*} [Category D] [Category D'] (G : D ⥤ D')
    {W : MorphismProperty D} {W' : MorphismProperty D'}
    (hW : ∀ ⦃x y : D⦄ (f : x ⟶ y), W f → W' (G.map f)) {x y : D} {f : x ⟶ y}
    (h : W.multiplicativeClosure f) : W'.multiplicativeClosure (G.map f) := by
  induction h with
  | of f hf => exact .of _ (hW f hf)
  | id x => rw [G.map_id]; exact .id _
  | comp_of f g _ hg ih => rw [G.map_comp]; exact .comp_of _ _ ih (hW g hg)

/-- Agreement (Definition 7.2.1, Proposition 7.2.2): projecting to `A` and to `B`, a 0-arrow of
`A\Fib(𝒦)/B` is a 0-arrow of `coCart(𝒦)/A` and of `Cart(𝒦)/B`.
Catalogue: ht-def-the-cosmos-of-two-sided-fibrations. -/
theorem twoSidedFib_hom_map {A B : C} {c : BinaryFan A B} (hc : IsLimit c) {E F : Over c.pt}
    (f : E ⟶ F) (hf : (twoSidedFib hc).hom f) :
    (cocartOver A).hom ((Over.map c.fst).map f) ∧ (cartOver B).hom ((Over.map c.snd).map f) := by
  obtain ⟨hE, hF, h⟩ := hf
  exact ⟨⟨hE.1.2.1, hF.1.2.1, multiplicativeClosure_map _ (fun _ _ _ hg => hg.1) h⟩,
    ⟨hE.2.1, hF.2.1, multiplicativeClosure_map _ (fun _ _ _ hg => hg.2) h⟩⟩

omit [SimplicialCategory C] in
/-- Agreement (the notation of §7.2): the objects of `𝒦/(A × B)` are exactly the two-sided
isofibrations `A ← E → B`.
Catalogue: ht-not-the-cosmos-of-two-sided-isofibrations. -/
theorem twoSidedIsofib_obj_iff {A B : C} {c : BinaryFan A B} (hc : IsLimit c) (E : Over c.pt) :
    E ∈ (twoSidedIsofib hc).obj ↔ IsTwoSidedIsofibration hc (E.hom ≫ c.fst) (E.hom ≫ c.snd) := by
  unfold IsTwoSidedIsofibration
  rw [lift_comp_fst_snd hc E.hom]
  rfl

omit [SimplicialCategory C] in
/-- Fullness: every map over `A × B` between two-sided isofibrations is a 0-arrow of `𝒦/(A × B)`,
with no (co)cartesian-functor condition.
Catalogue: ht-not-the-cosmos-of-two-sided-isofibrations. -/
theorem twoSidedIsofib_hom_of_mem {A B : C} {c : BinaryFan A B} (hc : IsLimit c)
    {E F : Over c.pt} (f : E ⟶ F) (hE : E ∈ (twoSidedIsofib hc).obj)
    (hF : F ∈ (twoSidedIsofib hc).obj) :
    (twoSidedIsofib hc).hom f :=
  ⟨hE, hF⟩

/-- Inclusion: every two-sided fibration is an object of `𝒦/(A × B)`.
Catalogue: ht-def-the-cosmos-of-two-sided-fibrations. -/
theorem twoSidedFib_obj_subset {A B : C} {c : BinaryFan A B} (hc : IsLimit c) (E : Over c.pt)
    (hE : E ∈ (twoSidedFib hc).obj) : E ∈ (twoSidedIsofib hc).obj :=
  (twoSidedIsofib_obj_iff hc E).2 hE.1.1

/-- Characterisation: a map over `A × B` named by a vertex of `Fun^cart_{A×B}(E, F)` is a 0-arrow
of `A\Fib(𝒦)/B`.
Catalogue: ht-def-the-cosmos-of-two-sided-fibrations. -/
theorem twoSidedFib_hom_of_mem_funSpace {A B : C} {c : BinaryFan A B} (hc : IsLimit c)
    (E F : Over c.pt) (h : E.left ⟶ F.left)
    (hh : homEquiv' E.left F.left h ∈ (twoSidedFibFunSpace hc E F).obj (op ⦋0⦌)) :
    ∃ w, (twoSidedFib hc).hom (Over.homMk (U := E) (V := F) h w) := by
  have := hh.2 (𝟙 _)
  simpa only [op_id, CategoryTheory.Functor.map_id, id_apply, Equiv.symm_apply_apply] using this

/-- Slicing: every simplex of `Fun^cart_{A×B}(E, F)` lies over a degeneracy of the vertex
`(q, p)` of `Fun(E, A × B)`.
Catalogue: ht-def-the-cosmos-of-two-sided-fibrations. -/
theorem twoSidedFibFunSpace_sliced {A B : C} {c : BinaryFan A B} (hc : IsLimit c)
    (E F : Over c.pt) {n : SimplexCategoryᵒᵖ} {σ : (sHom E.left F.left).obj n}
    (hσ : σ ∈ (twoSidedFibFunSpace hc E F).obj n) :
    (eHomWhiskerLeft SSet E.left F.hom).app n σ ∈
      (SSet.Subcomplex.ofSimplex (homEquiv' E.left c.pt E.hom)).obj n :=
  hσ.1

/-- Inclusion (Definition 7.2.1, Proposition 7.2.2): `Fun^cart_{A×B}(E, F) ⊆ Fun_{A×B}(E, F)`,
the functor space of `A\Fib(𝒦)/B` lies in that of `𝒦/(A × B)`.
Catalogue: ht-not-the-cosmos-of-two-sided-isofibrations. -/
theorem twoSidedFibFunSpace_le_twoSidedIsofibFunSpace {A B : C} {c : BinaryFan A B}
    (hc : IsLimit c) (E F : Over c.pt) :
    twoSidedFibFunSpace hc E F ≤ twoSidedIsofibFunSpace hc E F :=
  inf_le_left

omit [CategoryWithFibrations C] in
/-- Naming a composite `f ≫ g` is postwhiskering the name of `f` by `g`. -/
private theorem homEquiv'_comp' {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    homEquiv' X Z (f ≫ g) = (eHomWhiskerLeft SSet X g).app (op ⦋0⦌) (homEquiv' X Y f) := by
  have e : eHomEquiv SSet (f ≫ g) = eHomEquiv SSet f ≫ eHomWhiskerLeft SSet X g := by
    rw [eHomEquiv_comp, eHomWhiskerLeft, unitors_inv_equal, MonoidalCategory.tensorHom_def,
      Category.assoc, ← rightUnitor_inv_naturality_assoc]
  simp only [homEquiv', Equiv.trans_apply, e]
  rfl

omit [CategoryWithFibrations C] in
/-- Characterisation: a vertex of `Fun_{A×B}(E, F)` names exactly a map over `A × B`, a map
`h : E ⟶ F` with `h ≫ F.hom = E.hom`.
Catalogue: ht-not-the-cosmos-of-two-sided-isofibrations. -/
theorem homEquiv'_mem_twoSidedIsofibFunSpace_iff {A B : C} {c : BinaryFan A B} (hc : IsLimit c)
    (E F : Over c.pt) (h : E.left ⟶ F.left) :
    homEquiv' E.left F.left h ∈ (twoSidedIsofibFunSpace hc E F).obj (op ⦋0⦌) ↔
      h ≫ F.hom = E.hom := by
  change (eHomWhiskerLeft SSet E.left F.hom).app _ (homEquiv' E.left F.left h) ∈
    (SSet.Subcomplex.ofSimplex (homEquiv' E.left c.pt E.hom)).obj (op ⦋0⦌) ↔ _
  rw [← homEquiv'_comp', SSet.Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨f, hf⟩
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rw [op_id, CategoryTheory.Functor.map_id, types_id_apply] at hf
    exact ((homEquiv' E.left c.pt).injective hf).symm
  · intro hh
    exact ⟨𝟙 _, by rw [op_id, CategoryTheory.Functor.map_id, types_id_apply, hh]⟩

omit [CategoryWithFibrations C] in
/-- The 2-cell of a comma `Hom_A(f, g)` runs from `f q₀` to `g q₁`. -/
private theorem comma_ev {A B D E : C} {P : ArrowObject A} {f : B ⟶ A} {g : D ⟶ A}
    {φ : E ⟶ P.obj} {q₁ : E ⟶ D} {q₀ : E ⟶ B} (h : IsComma P f g φ q₁ q₀) :
    φ ≫ P.cod = q₁ ≫ g ∧ φ ≫ P.dom = q₀ ≫ f := by
  have w := (h E).w
  have w₁ := congrArg (· ≫ fst _ _) w
  have w₂ := congrArg (· ≫ snd _ _) w
  simp only [Category.assoc, lift_fst, lift_snd, tensorHom_fst, tensorHom_snd, lift_fst_assoc,
    lift_snd_assoc] at w₁ w₂
  have e : ∀ {Y Z : C} (f : E ⟶ Y) (g : Y ⟶ Z), eHomEquiv SSet (f ≫ g) =
      eHomEquiv SSet (𝟙 E) ≫ eHomWhiskerLeft SSet E f ≫ eHomWhiskerLeft SSet E g := by
    intro Y Z f g
    rw [← Category.assoc, eHomEquiv_comp_eHomWhiskerLeft, eHomEquiv_comp_eHomWhiskerLeft,
      Category.id_comp]
  exact ⟨(eHomEquiv SSet).injective (by rw [e, e, w₁]),
    (eHomEquiv SSet).injective (by rw [e, e, w₂])⟩

omit [CategoryWithFibrations C] in
/-- The constant-arrow map `Δ : A ⟶ A^𝟚` is a section of both evaluations. -/
private theorem const_ev {A : C} {P : ArrowObject A} {δ : A ⟶ P.obj}
    (h : IsConstantDiagram P δ) (i : Fin 2) : δ ≫ P.ev i = 𝟙 A := by
  apply (homEquiv' A A).injective
  have h' := congrArg (fun f => f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)) h
  have hc : homEquiv' A A (δ ≫ P.ev i) = (eHomWhiskerRight SSet δ A).app _
      (P.counit.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm i)) := by
    show (eHomEquiv SSet (δ ≫ P.ev i)).app _ PUnit.unit = _
    rw [← eHomEquiv_comp_eHomWhiskerRight]
    show (eHomWhiskerRight SSet δ A).app _ (homEquiv' P.obj A (P.ev i)) = _
    rw [ArrowObject.ev, Equiv.apply_symm_apply]
  rw [hc]
  refine h'.trans ?_
  have h0 : (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
  simp only [SSet.const_app, Fin.isValue, h0, op_id, CategoryTheory.Functor.map_id, id_apply,
    TypeCat.ofHom_apply]

omit [CategoryWithFibrations C] in
/-- Characterisation (Definition 7.3.1): the canonical element `(⌜id_a⌝, ⌜id_b⌝)` lies in the fibre
over `(a, b) : X ⟶ A × B`.
Catalogue: ht-def-two-sided-fibration-represented-by-a-and-b. -/
theorem isCanonicalElement_over {X A B : C} {a : X ⟶ A} {b : X ⟶ B}
    (S : RepresentedTwoSidedFibration a b) {e : X ⟶ S.obj} (he : S.IsCanonicalElement e) :
    e ≫ S.leftLeg = a ∧ e ≫ S.rightLeg = b := by
  obtain ⟨-, δA, δB, hA, hB, hφA, hφB⟩ := he
  have cA := comma_ev S.isLeftRepresentation
  have cB := comma_ev S.right.isRightRepresentation
  rw [Category.comp_id] at cA cB
  constructor
  · rw [RepresentedTwoSidedFibration.leftLeg, ← cA.1, reassoc_of% hφA, const_ev hA 1,
      Category.comp_id]
  · rw [RepresentedTwoSidedFibration.rightLeg, ← cB.2, reassoc_of% hφB, const_ev hB 0,
      Category.comp_id]

omit [CategoryWithFibrations C] in
/-- Characterisation (Definition 7.3.1): the legs are the free ends of the two pulled-back comma
cells: the codomain `p₁` of `a p₀ ⇒ p₁` and the domain `p₀` of `p₀ ⇒ b p₁`.
Catalogue: ht-def-two-sided-fibration-represented-by-a-and-b. -/
theorem legs_eq_ends {X A B : C} {a : X ⟶ A} {b : X ⟶ B} (S : RepresentedTwoSidedFibration a b) :
    S.π₁ ≫ S.φ ≫ S.arrA.cod = S.leftLeg ∧ S.π₀ ≫ S.right.φ ≫ S.right.arr.dom = S.rightLeg := by
  have cA := comma_ev S.isLeftRepresentation
  have cB := comma_ev S.right.isRightRepresentation
  rw [Category.comp_id] at cA cB
  exact ⟨by rw [cA.1]; rfl, by rw [cB.2]; rfl⟩

section Toy

open CocartesianSanity

open SimplexCategory.Truncated SimplicialObject.Truncated in
/-- Every edge of the homotopy category of a point names an identity, hence an
isomorphism. -/
private theorem isIso_homMk_of_isTerminal {T : SSet.{u}} (hT : IsTerminal T)
    {x₀ x₁ : ((SSet.truncation 2).obj T) _⦋0⦌₂} (e : SSet.Truncated.Edge x₀ x₁) :
    IsIso (SSet.Truncated.HomotopyCategory.homMk e) := by
  have hs : ∀ (n : ℕ) (a b : T _⦋n⦌), a = b := fun _ _ _ =>
    SSet.yonedaEquiv.symm.injective (hT.hom_ext _ _)
  obtain rfl : x₀ = x₁ := hs 0 _ _
  obtain rfl : e = .id x₀ := SSet.Truncated.Edge.ext (hs 1 _ _)
  rw [SSet.Truncated.HomotopyCategory.homMk_id]
  infer_instance

/-- In `Ch b`, where `h Fun(X, A)` is the homotopy category of the point, every 2-cell
`ArrowObject.twoCell` is invertible. -/
private theorem isIso_twoCell_ch {b : Bool} {A X : Ch b} (P : ArrowObject A) (ψ : X ⟶ P.obj) :
    IsIso (P.twoCell ψ).hom :=
  isIso_homMk_of_isTerminal (chIsTerminal X A) _

/-- In `Ch b` every square of functor spaces is a comma square (all are points). -/
private theorem isComma_ch {b : Bool} {A B D E : Ch b} (P : ArrowObject A) (f : B ⟶ A)
    (g : D ⟶ A) (φ : E ⟶ P.obj) (q₁ : E ⟶ D) (q₀ : E ⟶ B) : IsComma P f g φ q₁ q₀ := fun X =>
  isPullback_of_isTerminal _ _ _ _ (chIsTerminal X _) (chIsTerminal X _)
    (isTerminalTensor (chIsTerminal X _) (chIsTerminal X _))
    (isTerminalTensor (chIsTerminal X _) (chIsTerminal X _))

/-- In `Ch b` every object with its unique maps is a product, so the limit fans over
which the propositions below quantify exist. -/
def chIsLimitBinaryFan {b : Bool} (P A B : Ch b) :
    IsLimit (BinaryFan.mk (chHom P A) (chHom P B)) :=
  BinaryFan.IsLimit.mk _ (fun _ _ => chHom _ _) (fun _ _ => Subsingleton.elim _ _)
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ _ _ => Subsingleton.elim _ _)

/-- Degenerate instance: in `Ch true`, for every product `A × B` (e.g. `chIsLimitBinaryFan`),
every span `A ← E → B` is cocartesian on the left: `(q, p)` is an isofibration, `q` a cocartesian
fibration, and every 2-cell of `h Fun(X, B)`, the homotopy category of the point, is invertible.
Catalogue: ht-def-two-sided-isofibration-cocartesian-on-the-left. -/
theorem isCocartesianOnLeft_ch {A B E : Ch true} {c : BinaryFan A B} (hc : IsLimit c)
    (q : E ⟶ A) (p : E ⟶ B) : IsCocartesianOnLeft hc q p :=
  ⟨fibration_ch_true _, isCocartesianFibration_ch q,
    fun _ PB _ _ _ _ _ => isIso_twoCell_ch PB _⟩

/-- Non-instance: in `Ch false`, for every product `o₀ × o₀` (e.g. `chIsLimitBinaryFan`), the
identity span `o₀ ← o₀ → o₀` is not cocartesian on the left: its left leg `𝟙 o₀` is an
isofibration but not a cocartesian fibration.
Catalogue: ht-def-two-sided-isofibration-cocartesian-on-the-left. -/
theorem not_isCocartesianOnLeft_ch {c : BinaryFan (o₀ : Ch false) o₀} (hc : IsLimit c) :
    ¬ IsCocartesianOnLeft hc (𝟙 o₀) (𝟙 o₀) :=
  fun h => not_isCocartesianFibration_ch h.2.1

/-- Degenerate instance: in `Ch true` every span `A ← E → B` is a two-sided fibration: cocartesian
on the left, `p` a cartesian fibration, every 2-cell invertible, and every square a cartesian
functor, as every arrow is cartesian.
Catalogue: ht-def-two-sided-fibration. -/
theorem isTwoSidedFibration_ch {A B E : Ch true} {c : BinaryFan A B} (hc : IsLimit c)
    (q : E ⟶ A) (p : E ⟶ B) : IsTwoSidedFibration hc q p :=
  ⟨isCocartesianOnLeft_ch hc q p, isCartesianFibration_ch p,
    fun _ PA _ _ _ _ _ => isIso_twoCell_ch PA _,
    fun _ _ _ _ _ => ⟨isCartesianFibration_ch p, isCartesianFibration_ch _, Subsingleton.elim _ _,
      fun _ _ _ _ _ _ _ => ⟨fibration_ch_true p, fun _ _ _ _ _ _ _ m _ _ _ _ =>
        ⟨fibration_ch_true m, isEquivalence_ch m⟩⟩⟩⟩

/-- Non-instance: in `Ch false`, for every product `o₀ × o₀` (e.g. `chIsLimitBinaryFan`), the
identity span `o₀ ← o₀ → o₀` is not a two-sided fibration: its right leg `𝟙 o₀` is not a cartesian
fibration.
Catalogue: ht-def-two-sided-fibration. -/
theorem not_isTwoSidedFibration_ch {c : BinaryFan (o₀ : Ch false) o₀} (hc : IsLimit c) :
    ¬ IsTwoSidedFibration hc (𝟙 o₀) (𝟙 o₀) :=
  fun h => not_isCartesianFibration_ch h.2.1

/-- Degenerate instance (as `isActionOnFibers_ch`): in `Ch true` every configuration is a
precomposition functor: every square is a pullback, and every arrow is `p₀`-cartesian.
Catalogue: ht-con-pre-and-postcomposition-functors-on-mapping-spaces. -/
theorem isPrecompositionFunctor_ch {X Y A Hw Hx : Ch true} {y : Y ⟶ A}
    (R : RepresentedComma y) (L : RightComma R.proj) (α : X ⟶ L.arrB.obj) (ℓw : Hw ⟶ R.obj)
    (πw : Hw ⟶ X) (ℓx : Hx ⟶ R.obj) (πx : Hx ⟶ X) (αstar : Hx ⟶ Hw) :
    IsPrecompositionFunctor R L α ℓw πw ℓx πx αstar :=
  ⟨chIsPullback _ _ _ _, chIsPullback _ _ _ _, Subsingleton.elim _ _, chHom _ _,
    ⟨fibration_ch_true _, fun _ _ _ _ _ _ _ m _ _ _ _ ↦ ⟨fibration_ch_true m, isEquivalence_ch m⟩⟩,
    Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _⟩

/-- The represented comma `Hom_{o₀}(o₀, 𝟙)` in `Ch false`, with domain projection
`proj = 𝟙 o₀`. -/
def chRepresentedComma : RepresentedComma (𝟙 (o₀ : Ch false)) where
  arr := chCotensor _ _
  obj := o₀
  φ := chHom _ _
  leg := 𝟙 _
  proj := 𝟙 _
  isRightRepresentation := fun X =>
    isPullback_of_isTerminal _ _ _ _ (chIsTerminal X _) (chIsTerminal X _)
      (isTerminalTensor (chIsTerminal X _) (chIsTerminal X _))
      (isTerminalTensor (chIsTerminal X _) (chIsTerminal X _))

/-- Non-instance (as `not_isActionOnFibers_ch`): in `Ch false`, for the represented comma
`chRepresentedComma` (`proj = 𝟙 o₀`) with the lifting data `chRightComma (𝟙 o₀)`, nothing is a
precomposition functor: `𝟙 o₀` has no cartesian arrows, as `o₀ ⟶ o₁` is not an isofibration.
Catalogue: ht-con-pre-and-postcomposition-functors-on-mapping-spaces. -/
theorem not_isPrecompositionFunctor_ch {X Hw Hx : Ch false}
    (α : X ⟶ (chRightComma (𝟙 (o₀ : Ch false))).arrB.obj) (ℓw : Hw ⟶ o₀) (πw : Hw ⟶ X)
    (ℓx : Hx ⟶ o₀) (πx : Hx ⟶ X) (αstar : Hx ⟶ Hw) :
    ¬ IsPrecompositionFunctor chRepresentedComma (chRightComma (𝟙 o₀)) α ℓw πw ℓx πx αstar :=
  fun h ↦ by
    obtain ⟨-, -, -, χ, hχ, -⟩ := h
    exact not_fibration_ch_false (chHom o₀ o₁)
      (hχ.2 (chHornLeibniz _ _) o₀ o₁ (chHom _ _) (chHom _ _) (chHom _ _) (chHom _ _)
        (chHom _ _) (chIsPullback _ _ _ _) (chIsPullback _ _ _ _) (Subsingleton.elim _ _)
        (Subsingleton.elim _ _)).1

/-- Degenerate instance (dual of `isActionOnFibers_ch`): in `Ch true` every configuration is a
postcomposition functor: every square is a comma and a pullback, and every arrow is
`p₁`-cocartesian.
Catalogue: ht-con-pre-and-postcomposition-functors-on-mapping-spaces. -/
theorem isPostcompositionFunctor_ch {X Y A H Hy Hz : Ch true} (x : Y ⟶ A) (P : ArrowObject A)
    (φ : H ⟶ P.obj) (leg : H ⟶ Y) {p₁ : H ⟶ A} (L : LeftComma p₁) (γ : X ⟶ L.arrB.obj)
    (ℓy : Hy ⟶ H) (πy : Hy ⟶ X) (ℓz : Hz ⟶ H) (πz : Hz ⟶ X) (γstar : Hy ⟶ Hz) :
    IsPostcompositionFunctor x P φ leg L γ ℓy πy ℓz πz γstar :=
  ⟨isComma_ch _ _ _ _ _ _, chIsPullback _ _ _ _, chIsPullback _ _ _ _, Subsingleton.elim _ _,
    chHom _ _, isCocartesianArrow_ch _ _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
    Subsingleton.elim _ _⟩

/-- Non-instance (dual of `not_isActionOnFibers_ch`): in `Ch false`, with the lifting data
`chLeftComma (𝟙 o₀)`, nothing is a postcomposition functor along `p₁ = 𝟙 o₀`, which has no
cocartesian arrows.
Catalogue: ht-con-pre-and-postcomposition-functors-on-mapping-spaces. -/
theorem not_isPostcompositionFunctor_ch {X Y Hy Hz : Ch false} (x : Y ⟶ o₀)
    (P : ArrowObject (o₀ : Ch false)) (φ : o₀ ⟶ P.obj) (leg : o₀ ⟶ Y)
    (γ : X ⟶ (chLeftComma (𝟙 (o₀ : Ch false))).arrB.obj) (ℓy : Hy ⟶ o₀) (πy : Hy ⟶ X)
    (ℓz : Hz ⟶ o₀) (πz : Hz ⟶ X) (γstar : Hy ⟶ Hz) :
    ¬ IsPostcompositionFunctor x P φ leg (chLeftComma (𝟙 o₀)) γ ℓy πy ℓz πz γstar := fun h ↦ by
  obtain ⟨-, -, -, -, χ, hχ, -⟩ := h
  exact not_isCocartesianArrow_ch _ χ hχ

end Toy

end TwoSidedSanity

