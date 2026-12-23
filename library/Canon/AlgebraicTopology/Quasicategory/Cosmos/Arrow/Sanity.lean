import Canon.AlgebraicTopology.Quasicategory.Cosmos.Arrow

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial
  SimplicialCategory Opposite HomotopicalAlgebra InfinityCosmos Functor

namespace ArrowSanity

/-- The empty simplicial set, the bottom subcomplex of `Δ⁰`. -/
abbrev emptySSet : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).toSSet

/-- The empty simplicial set has no simplices. -/
theorem emptySSet_false {n : SimplexCategoryᵒᵖ} (x : emptySSet.{u}.obj n) : False := by
  obtain ⟨_, h⟩ := x
  simp at h

/-- The inclusion `∅ ⟶ Δ⁰`. -/
abbrev emptyToPoint : emptySSet.{u} ⟶ Δ[0] := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι

/-- The vertex of `Δ⁰`. -/
noncomputable abbrev pt : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0

/-- `Arrow.mk` of an `eqToHom` is `Arrow.mk` of an identity. -/
theorem arrow_mk_eqToHom {D : Type*} [Category D] {x y : D} (h : x = y) :
    Arrow.mk (eqToHom h) = Arrow.mk (𝟙 y) := by
  subst h
  rfl

/-- Restriction in `Map(X, Y)` along `g : d ⟶ e` precomposes the index with `g`. -/
theorem functorHom_map_app {X Y : SSet.{v}} {d e : SimplexCategoryᵒᵖ} (g : d ⟶ e)
    (χ : (EnrichedCategory.Hom (V := SSet.{v}) X Y).obj d) (e' : SimplexCategoryᵒᵖ)
    (h : e ⟶ e') :
    ((EnrichedCategory.Hom (V := SSet.{v}) X Y).map g χ).app e' h = χ.app e' (g ≫ h) :=
  rfl

/-- Functoriality of a simplicial set on elements. -/
theorem sSet_map_comp_apply (X : SSet.{v}) {a b c : SimplexCategoryᵒᵖ} (f : a ⟶ b)
    (g : b ⟶ c) (x : X.obj a) : X.map (f ≫ g) x = X.map g (X.map f x) := by
  simp

/-- A simplicial set sends identities to identities, on elements. -/
theorem sSet_map_id_apply (X : SSet.{v}) {a : SimplexCategoryᵒᵖ} (x : X.obj a) :
    X.map (𝟙 a) x = x := by
  simp

section Cotensor

variable (K Y : SSet.{v})

/-- The counit `K ⟶ Map([K, Y], Y)` of the cotensor of `Y` by `K` in `sSet`: evaluation at a
simplex of `K`. -/
def cotensorCounit :
    K ⟶ EnrichedCategory.Hom (V := SSet.{v}) (EnrichedCategory.Hom (V := SSet.{v}) K Y) Y where
  app k := ↾fun a =>
    { app := fun d f => ↾fun χ => χ.app d (𝟙 d) (K.map f a)
      naturality := by
        intro d e g f
        ext χ
        have h := ConcreteCategory.congr_hom (χ.naturality g (𝟙 d)) (K.map f a)
        dsimp at h ⊢
        change χ.app e (g ≫ 𝟙 e) (K.map (f ≫ g) a) = _
        rw [Category.comp_id, sSet_map_comp_apply, ← h, Category.id_comp] }
  naturality k l f := by
    ext a
    apply functorHom_ext
    intro d g
    ext χ
    change χ.app d (𝟙 d) (K.map g (K.map f a)) = χ.app d (𝟙 d) (K.map (f ≫ g) a)
    rw [sSet_map_comp_apply]

/-- The cotensor comparison `Map(X, [K, Y]) ⟶ [K, Map(X, Y)]` exchanges arguments. -/
theorem cotensorComparison_apply (X : SSet.{v}) (k) (φ) (d) (f) (a) (e) (g) (x) :
    ((((cotensorComparison SSet.{v} (cotensorCounit K Y) X).app k φ).app d f a).app e g x) =
      (φ.app e (f ≫ g) x).app e (𝟙 e) (K.map g a) :=
  rfl

variable {K Y} in
/-- An element of `Map(X, [K, Y])` is recovered from its image under the cotensor comparison. -/
theorem cotensorComparison_recover (X : SSet.{v}) {k e d' : SimplexCategoryᵒᵖ}
    (φ : (EnrichedCategory.Hom (V := SSet.{v}) X
      (EnrichedCategory.Hom (V := SSet.{v}) K Y)).obj k)
    (h : k ⟶ e) (x : X.obj e) (g' : e ⟶ d') (b : K.obj d') :
    (φ.app e h x).app d' g' b =
      ((((cotensorComparison SSet.{v} (cotensorCounit K Y) X).app k φ).app d' (h ≫ g') b).app d'
        (𝟙 d') (X.map g' x)) := by
  have h1 := ConcreteCategory.congr_hom (φ.naturality g' h) x
  dsimp at h1
  change _ = (φ.app d' ((h ≫ g') ≫ 𝟙 d') (X.map g' x)).app d' (𝟙 d') (K.map (𝟙 d') b)
  rw [Category.comp_id, sSet_map_id_apply, h1, functorHom_map_app, Category.comp_id]

/-- The cotensor comparison `Map(X, [K, Y]) ⟶ [K, Map(X, Y)]` is an isomorphism. -/
theorem isIso_cotensorComparison (X : SSet.{v}) :
    IsIso (cotensorComparison SSet.{v} (cotensorCounit K Y) X) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  constructor
  · intro φ φ' h
    apply functorHom_ext
    intro e h'
    ext x
    apply functorHom_ext
    intro d' g'
    ext b
    exact (cotensorComparison_recover X φ h' x g' b).trans
      ((congrArg (fun ψ => (ψ.app d' (h' ≫ g') b).app d' (𝟙 d') (X.map g' x)) h).trans
        (cotensorComparison_recover X φ' h' x g' b).symm)
  · intro ψ
    refine ⟨
      { app e h := ↾fun x =>
          { app d' g' := ↾fun b => (ψ.app d' (h ≫ g') b).app d' (𝟙 d') (X.map g' x)
            naturality := ?_ }
        naturality := ?_ }, ?_⟩
    · intro d' d'' g'' g'
      ext b
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g'' (h ≫ g')) b
      have h2 := ConcreteCategory.congr_hom ((ψ.app d' (h ≫ g') b).naturality g'' (𝟙 d'))
        (X.map g' x)
      dsimp at h1 h2
      change (ψ.app d'' (h ≫ g' ≫ g'') (K.map g'' b)).app d'' (𝟙 d'') (X.map (g' ≫ g'') x) = _
      rw [← Category.assoc, h1, functorHom_map_app, Category.comp_id, sSet_map_comp_apply]
      rw [Category.id_comp] at h2
      exact h2
    · intro e e' g h
      ext x
      apply functorHom_ext
      intro d' g'
      ext b
      change (ψ.app d' ((h ≫ g) ≫ g') b).app d' (𝟙 d') (X.map g' (X.map g x)) =
        (ψ.app d' (h ≫ g ≫ g') b).app d' (𝟙 d') (X.map (g ≫ g') x)
      rw [Category.assoc, sSet_map_comp_apply]
    · apply functorHom_ext
      intro d f
      ext a
      apply functorHom_ext
      intro e g
      ext x
      have h1 := ConcreteCategory.congr_hom (ψ.naturality g f) a
      dsimp at h1
      change (ψ.app e ((f ≫ g) ≫ 𝟙 e) (K.map g a)).app e (𝟙 e) (X.map (𝟙 e) x) = _
      rw [Category.comp_id, sSet_map_id_apply, h1, functorHom_map_app, Category.comp_id]
      rfl

/-- The cotensor `Y^K = [K, Y]` in `sSet` over itself. -/
def cotensor : EnrichedCotensor SSet.{v} K Y where
  obj := EnrichedCategory.Hom (V := SSet.{v}) K Y
  counit := cotensorCounit K Y
  isIso_comparison := isIso_cotensorComparison K Y

end Cotensor

/-- The arrow object `[Δ[1], A]` of a simplicial set `A`, with evaluation counit. -/
abbrev sArrow (A : SSet.{v}) : ArrowObject (C := SSet.{v}) A := cotensor Δ[1] A

section General

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Identities are equivalences. -/
theorem isEquivalence_id (A : C) : IsEquivalence (𝟙 A) := fun X =>
  ⟨𝟙 _, by simp only [eHomWhiskerLeft_id, Category.comp_id]; exact ⟨Iso.refl _⟩,
    by simp only [eHomWhiskerLeft_id, Category.comp_id]; exact ⟨Iso.refl _⟩⟩

/-- Degenerate case: every `α : X ⟶ A^𝟚` is fibered isomorphic to itself.
Catalogue: ht-def-fibered-isomorphism-over-a-cospan-into-a-a. -/
theorem isFiberedIso_refl {A X : C} (P : ArrowObject A) (α : X ⟶ P.obj) : IsFiberedIso P α α :=
  ⟨Iso.refl _, by simp [IsFiberedTwoCell], by simp [IsFiberedTwoCell]⟩

/-- Characterisation: fibered isomorphic `α, α'` lie over the same pair `(t, s)`: their
whiskerings by `p₁` and by `p₀` agree in `h Fun(X, A)`.
Catalogue: ht-def-fibered-isomorphism-over-a-cospan-into-a-a. -/
theorem IsFiberedIso.over_same_pair {A X : C} {P : ArrowObject A} {α α' : X ⟶ P.obj}
    (h : IsFiberedIso P α α') :
    (hoWhisker X P.cod).obj (hoHom α') = (hoWhisker X P.cod).obj (hoHom α) ∧
      (hoWhisker X P.dom).obj (hoHom α') = (hoWhisker X P.dom).obj (hoHom α) := by
  obtain ⟨γ, h₁, h₀⟩ := h
  exact ⟨congrArg Comma.left h₁, congrArg Comma.left h₀⟩

/-- Degenerate case: the identity of an isofibration `p : E ↠ B` is a fibered equivalence.
Catalogue: ht-def-equivalence-in-a-slice-category. -/
theorem isFiberedEquivalence_id [CategoryWithFibrations C] {E B : C} (p : E ⟶ B)
    (hp : Fibration p) : IsFiberedEquivalence p p (𝟙 E) :=
  ⟨hp, hp, Category.id_comp p, 𝟙 E, Category.id_comp p,
    ⟨eqToIso (congrArg hoHom (Category.comp_id _)), by
      rw [IsFiberedTwoCell, eqToIso.hom, eqToHom_map]; exact arrow_mk_eqToHom _⟩,
    ⟨eqToIso (congrArg hoHom (Category.comp_id _)), by
      rw [IsFiberedTwoCell, eqToIso.hom, eqToHom_map]; exact arrow_mk_eqToHom _⟩⟩

/-- Non-instance: with no isofibrations there are no objects of a slice, hence no fibered
equivalences. Catalogue: ht-def-equivalence-in-a-slice-category. -/
theorem not_isFiberedEquivalence_of_fibrations_eq_bot [CategoryWithFibrations C]
    (h : fibrations C = ⊥) {E F B : C} (p : E ⟶ B) (q : F ⟶ B) (g : E ⟶ F) :
    ¬ IsFiberedEquivalence p q g := by
  rintro ⟨hp, -⟩
  have := hp.mem
  rw [h] at this
  exact this

/-- Characterisation: a fibered equivalence has an inverse over `B`, and its unit and counit lie
over `B`: `p(gg') = p` in `h Fun(E, B)` and `q(g'g) = q` in `h Fun(F, B)`.
Catalogue: ht-def-equivalence-in-a-slice-category. -/
theorem IsFiberedEquivalence.unit_counit_over [CategoryWithFibrations C] {E F B : C}
    {p : E ⟶ B} {q : F ⟶ B} {g : E ⟶ F} (h : IsFiberedEquivalence p q g) :
    ∃ g' : F ⟶ E, g' ≫ p = q ∧
      (hoWhisker E p).obj (hoHom (g ≫ g')) = (hoWhisker E p).obj (hoHom (𝟙 E)) ∧
      (hoWhisker F q).obj (hoHom (g' ≫ g)) = (hoWhisker F q).obj (hoHom (𝟙 F)) := by
  obtain ⟨-, -, -, g', hg', ⟨γ, hγ⟩, ⟨δ, hδ⟩⟩ := h
  exact ⟨g', hg', congrArg Comma.left hγ, congrArg Comma.left hδ⟩

/-- Degenerate case: the strict `A^𝟚`, with `(p₁, p₀)` an isofibration, is an ∞-category of
arrows in the extended sense. Catalogue: ht-def-extended-usage-of-category-of-arrows. -/
theorem isArrowObject_self [CategoryWithFibrations C] {A : C} {c : BinaryFan A A}
    (hc : IsLimit c) (P : ArrowObject A) (hP : Fibration (hc.lift (BinaryFan.mk P.cod P.dom))) :
    IsArrowObject hc P.cod P.dom :=
  ⟨P, 𝟙 _, isFiberedEquivalence_id _ hP⟩

/-- Characterisation: an ∞-category of arrows `(q₁, q₀)` maps to a strict `A^𝟚` by a functor
carrying `q₁` to `p₁` and `q₀` to `p₀`. Catalogue: ht-def-extended-usage-of-category-of-arrows. -/
theorem IsArrowObject.exists_over [CategoryWithFibrations C] {A E : C} {c : BinaryFan A A}
    {hc : IsLimit c} {q₁ q₀ : E ⟶ A} (h : IsArrowObject hc q₁ q₀) :
    ∃ (P : ArrowObject A) (g : E ⟶ P.obj), g ≫ P.cod = q₁ ∧ g ≫ P.dom = q₀ := by
  obtain ⟨P, g, -, -, hg, -⟩ := h
  refine ⟨P, g, ?_, ?_⟩
  · have h₁ := congrArg (· ≫ c.π.app ⟨WalkingPair.left⟩) hg
    simp only [Category.assoc, IsLimit.fac] at h₁
    exact h₁
  · have h₀ := congrArg (· ≫ c.π.app ⟨WalkingPair.right⟩) hg
    simp only [Category.assoc, IsLimit.fac] at h₀
    exact h₀

/-- Characterisation: a strict (simplicially enriched) pullback of isofibrations is weakly
cartesian, the comparison being the identity. Catalogue: ht-def-homotopy-pullback-square-3. -/
theorem isWeaklyCartesian_of_isEnrichedLimit [CategoryWithFibrations C] {F A E B : C}
    {q : F ⟶ A} {p : E ⟶ B} {f : A ⟶ B} {g : F ⟶ E} (hq : Fibration q) (hp : Fibration p)
    (w : q ≫ f = g ≫ p) (h : IsEnrichedLimit (PullbackCone.mk q g w)) :
    IsWeaklyCartesian q p f g :=
  ⟨hq, hp, w, F, q, g, w, h, 𝟙 F, Category.id_comp q, Category.id_comp g, isEquivalence_id F⟩

/-- Degenerate case: with no isofibrations, every simplicial category is right proper.
Catalogue: ht-def-right-properness-2. -/
theorem isRightProper_of_fibrations_eq_bot [CategoryWithFibrations C] (h : fibrations C = ⊥) :
    IsRightProper C := by
  intro F A E B g q p f w hp _ _
  have := hp.mem
  rw [h] at this
  exact (show False from this).elim

/-- Characterisation: in a right proper `C`, a strict pullback of an isofibration along an
identity is an equivalence. Catalogue: ht-def-right-properness-2. -/
theorem IsRightProper.isEquivalence_of_id [CategoryWithFibrations C] (hC : IsRightProper C)
    {F A E : C} {g : F ⟶ E} {q : F ⟶ A} {p : E ⟶ A} (w : g ≫ p = q ≫ 𝟙 A) (hp : Fibration p)
    (h : IsEnrichedLimit (PullbackCone.mk g q w)) : IsEquivalence g :=
  hC g q p (𝟙 A) w hp (isEquivalence_id A) h

/-- Characterisation: `A^𝟚` with `(p₁, p₀)` is the comma `Hom_A(𝟙, 𝟙)`.
Catalogue: ht-def-comma-category-4. -/
theorem isComma_id {A : C} (P : ArrowObject A) :
    IsComma P (𝟙 A) (𝟙 A) (𝟙 P.obj) P.cod P.dom := by
  intro X
  simp only [eHomWhiskerLeft_id, id_tensorHom_id]
  exact IsPullback.of_id_fst

/-- Characterisation: the comma square commutes representably: `p₁⌜φ⌝ = g q₁` and
`p₀⌜φ⌝ = f q₀` after every `Fun(X, −)`. Catalogue: ht-def-comma-category-4. -/
theorem IsComma.whisker_legs {A B D E : C} {P : ArrowObject A} {f : B ⟶ A} {g : D ⟶ A}
    {φ : E ⟶ P.obj} {q₁ : E ⟶ D} {q₀ : E ⟶ B} (h : IsComma P f g φ q₁ q₀) (X : C) :
    eHomWhiskerLeft SSet X (φ ≫ P.cod) = eHomWhiskerLeft SSet X (q₁ ≫ g) ∧
      eHomWhiskerLeft SSet X (φ ≫ P.dom) = eHomWhiskerLeft SSet X (q₀ ≫ f) := by
  have hw := (h X).w
  exact ⟨by simpa using congrArg (· ≫ fst _ _) hw, by simpa using congrArg (· ≫ snd _ _) hw⟩

/-- The elements of `Hom_A(x, y)` are arrows from `x` to `y`: `p₁⌜φ⌝` is constant at
`y` and `p₀⌜φ⌝` constant at `x`, representably. Catalogue: ht-def-mapping-space-3. -/
theorem IsMappingSpace.cod_dom {A E one : C} {P : ArrowObject A} {hone : IsTerminal one}
    {x y : one ⟶ A} {φ : E ⟶ P.obj} (h : IsMappingSpace P hone x y φ) (X : C) :
    eHomWhiskerLeft SSet X (φ ≫ P.cod) = eHomWhiskerLeft SSet X (hone.from E ≫ y) ∧
      eHomWhiskerLeft SSet X (φ ≫ P.dom) = eHomWhiskerLeft SSet X (hone.from E ≫ x) :=
  IsComma.whisker_legs h X

/-- Degenerate case: for the terminal ∞-category `1`, `1^𝟚` is the mapping space
`Hom_1(𝟙, 𝟙)`. Catalogue: ht-def-mapping-space-3. -/
theorem isMappingSpace_terminal {one : C} (hone : IsTerminal one) (P : ArrowObject one) :
    IsMappingSpace P hone (𝟙 one) (𝟙 one) (𝟙 P.obj) := by
  have hd : P.dom = hone.from P.obj := hone.hom_ext _ _
  have hc : P.cod = hone.from P.obj := hone.hom_ext _ _
  have h := isComma_id P
  rw [hd, hc] at h
  exact h

end General

section SSet

/-- In `[Δ[1], A]`, the domain `p₀` of the arrow named by a 1-simplex `σ : Δ[1] ⟶ A` is
its vertex `0`. Catalogue: ht-def-arrow-category-3. -/
theorem sArrow_dom_app (A : SSet.{v}) (σ : (Δ[1] : SSet.{v}) ⟶ A) :
    (sArrow A).dom.app (op ⦋0⦌) (homEquiv' (C := SSet.{v}) Δ[1] A σ) =
      σ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0) :=
  rfl

/-- In `[Δ[1], A]`, the codomain `p₁` of the arrow named by a 1-simplex `σ` is its
vertex `1`. Catalogue: ht-def-arrow-category-3. -/
theorem sArrow_cod_app (A : SSet.{v}) (σ : (Δ[1] : SSet.{v}) ⟶ A) :
    (sArrow A).cod.app (op ⦋0⦌) (homEquiv' (C := SSet.{v}) Δ[1] A σ) =
      σ.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 1) :=
  rfl

/-- Non-instance: `p₀ ≠ p₁` on the arrow ∞-category of `Δ[1]` (the arrow `0 → 1`).
Catalogue: ht-def-arrow-category-3. -/
theorem sArrow_dom_ne_cod : (sArrow (Δ[1] : SSet.{v})).dom ≠ (sArrow Δ[1]).cod := by
  intro h
  have h0 := congrArg (fun φ => φ.app (op ⦋0⦌) (homEquiv' (C := SSet.{v}) Δ[1] Δ[1] (𝟙 _))) h
  have h1 : (SSet.stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{v}) _⦋0⦌) =
      SSet.stdSimplex.obj₀Equiv.symm 1 :=
    (sArrow_dom_app _ (𝟙 _)).symm.trans (h0.trans (sArrow_cod_app _ (𝟙 _)))
  exact absurd (SSet.stdSimplex.obj₀Equiv.symm.injective h1) (by decide)

/-- Non-instance: the square `∅ ⟶ Δ⁰` over `𝟙 : Δ⁰ ⟶ Δ⁰` is not weakly cartesian: the
comparison `∅ ⟶ Δ⁰ ×_{Δ⁰} Δ⁰` is not an equivalence.
Catalogue: ht-def-homotopy-pullback-square-3. -/
theorem not_isWeaklyCartesian_empty [CategoryWithFibrations SSet.{u}] :
    ¬ IsWeaklyCartesian emptyToPoint.{u} (𝟙 (Δ[0] : SSet.{u})) (𝟙 Δ[0]) emptyToPoint := by
  rintro ⟨-, -, -, P, π₁, π₂, w, hP, ℓ, -, -, hℓ⟩
  obtain ⟨hl⟩ := hP.isLimit
  obtain ⟨g, -, -⟩ := hℓ Δ[0]
  let s : (Δ[0] : SSet.{u}) ⟶ P := PullbackCone.IsLimit.lift hl (𝟙 _) (𝟙 _) rfl
  exact emptySSet_false (((homEquiv' (C := SSet.{u}) Δ[0] emptySSet).symm
    (g.app (op ⦋0⦌) (homEquiv' (C := SSet.{u}) Δ[0] P s))).app (op ⦋0⦌) pt)

/-- The path space `{x} ×_A [Δ[1], A] ×_A {y}`, the pullback in `sSet` of
`(p₁, p₀) : [Δ[1], A] ⟶ A × A` along `(y, x) : Δ⁰ ⟶ A × A`, is the mapping space `Hom_A(x, y)`.
`Fun(X, −) = ihom X` is a right adjoint, so it preserves the pullback and `Fun(X, A × A)`, and
`Fun(X, Δ⁰)` is terminal. Catalogue: ht-def-mapping-space-3. -/
theorem isMappingSpace_pathSpace (A : SSet.{v}) (x y : (Δ[0] : SSet.{v}) ⟶ A) :
    IsMappingSpace (sArrow A) SSet.stdSimplex.isTerminalObj₀ x y
      (pullback.fst (lift (sArrow A).cod (sArrow A).dom) (lift y x)) := by
  intro X
  have hT : IsTerminal ((ihom X).obj (Δ[0] : SSet.{v})) :=
    SSet.stdSimplex.isTerminalObj₀.isTerminalObj _ _
  refine ((IsPullback.of_hasPullback (lift (sArrow A).cod (sArrow A).dom)
    (lift y x)).map (ihom X)).of_iso (Iso.refl _) (Iso.refl _)
    ⟨lift (𝟙 _) (𝟙 _), fst _ _, lift_fst _ _, hom_ext _ _ (hT.hom_ext _ _) (hT.hom_ext _ _)⟩
    (prodComparisonIso (ihom X) A A) rfl ?_ ?_ ?_
  · apply hom_ext <;> exact hT.hom_ext _ _
  · apply hom_ext <;> rfl
  · apply hom_ext <;> rfl

/-- Characterisation, for every arrow object `P` of `Δ[1]` in `sSet`: `p₀` is the evaluation at
the vertex `0` of the counit `Δ[1] ⟶ Fun(P, Δ[1])` (fails when `p₀` and `p₁` are swapped).
Catalogue: ht-def-arrow-category-3. -/
theorem arrowObject_dom_eq_counit_zero (P : ArrowObject (C := SSet.{0}) (Δ[1] : SSet.{0})) :
    P.dom = (homEquiv' P.obj Δ[1]).symm
      (P.counit.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) :=
  rfl

/-- Non-instance on a test object: with no isofibrations (`fibrations = ⊥`), `𝟙 : Δ⁰ ⟶ Δ⁰` over
`Δ⁰` is not a fibered equivalence, since the slice has no objects.
Catalogue: ht-def-equivalence-in-a-slice-category. -/
theorem not_isFiberedEquivalence_point_bot :
    ¬ @IsFiberedEquivalence SSet.{0} _ _ ⟨⊥⟩ (Δ[0] : SSet.{0}) Δ[0] Δ[0] (𝟙 _) (𝟙 _) (𝟙 _) :=
  @not_isFiberedEquivalence_of_fibrations_eq_bot SSet.{0} _ _ ⟨⊥⟩ rfl _ _ _ _ _ _

/-- Non-instance on a test object: the square `∅ ⟶ Δ⁰` over `𝟙 : Δ⁰ ⟶ Δ⁰` (the empty subcomplex
written out) is not weakly cartesian. Catalogue: ht-def-homotopy-pullback-square-3. -/
theorem not_isWeaklyCartesian_bot_point [CategoryWithFibrations SSet.{0}] :
    ¬ IsWeaklyCartesian (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι (𝟙 (Δ[0] : SSet.{0})) (𝟙 Δ[0])
      (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι :=
  not_isWeaklyCartesian_empty

/-- Characterisation, for every arrow object `P` of a simplicial set `A`: `P` with `(p₁, p₀)` is
the comma `Hom_A(𝟙, 𝟙)`. Catalogue: ht-def-comma-category-4. -/
theorem isComma_id_sSet (A : SSet.{0}) (P : ArrowObject A) :
    IsComma P (𝟙 A) (𝟙 A) (𝟙 P.obj) P.cod P.dom :=
  isComma_id P

/-- Test, for every arrow object `P` of a simplicial set `A`: the pullback of
`(p₁, p₀) : P ⟶ A × A` along `(y, x) : Δ⁰ ⟶ A × A` is the mapping space `Hom_A(x, y)`.
Catalogue: ht-def-mapping-space-3. -/
theorem isMappingSpace_pullback_sSet (A : SSet.{0}) (P : ArrowObject A)
    (x y : (Δ[0] : SSet.{0}) ⟶ A) :
    IsMappingSpace P SSet.stdSimplex.isTerminalObj₀ x y
      (pullback.fst (lift P.cod P.dom) (lift y x)) := by
  intro X
  have hT : IsTerminal ((ihom X).obj (Δ[0] : SSet.{0})) :=
    SSet.stdSimplex.isTerminalObj₀.isTerminalObj _ _
  refine ((IsPullback.of_hasPullback (lift P.cod P.dom)
    (lift y x)).map (ihom X)).of_iso (Iso.refl _) (Iso.refl _)
    ⟨lift (𝟙 _) (𝟙 _), fst _ _, lift_fst _ _, hom_ext _ _ (hT.hom_ext _ _) (hT.hom_ext _ _)⟩
    (prodComparisonIso (ihom X) A A) rfl ?_ ?_ ?_
  · apply hom_ext <;> exact hT.hom_ext _ _
  · apply hom_ext <;> rfl
  · apply hom_ext <;> rfl

/-- Degenerate case, for every arrow object `P` of a simplicial set `A` and every product cone
`c` of `A` with itself: `P` with `(p₁, p₀)`, when that pair is an isofibration, is an ∞-category
of arrows (fails when the comparison is with `(p₀, p₁)`).
Catalogue: ht-def-extended-usage-of-category-of-arrows. -/
theorem isArrowObject_self_sSet [CategoryWithFibrations SSet.{0}] (A : SSet.{0})
    {c : BinaryFan A A} (hc : IsLimit c) (P : ArrowObject A)
    (hP : Fibration (hc.lift (BinaryFan.mk P.cod P.dom))) : IsArrowObject hc P.cod P.dom :=
  isArrowObject_self hc P hP

end SSet

end ArrowSanity
