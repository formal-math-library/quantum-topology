import Canon.AlgebraicTopology.Quasicategory.Model.SegalCategory
import Canon.AlgebraicTopology.Theta.Basic
import Mathlib.CategoryTheory.Category.Preorder

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.SimplicialObject.SegalCategorySanity

/-- The codiscrete simplicial set on `Bool` (`n`-simplices all maps `[n] → Bool`). -/
def boolSimplices : SSet.{0} where
  obj n := Fin (n.unop.len + 1) → Bool
  map f := ↾fun x ↦ x ∘ f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A weighted limit of a constant diagram at a terminal object is terminal. -/
noncomputable def isTerminalWeightedLimConst {ℳ : Type*} [Category ℳ] {T : ℳ}
    (hT : IsTerminal T) (W : SimplexCategoryᵒᵖ ⥤ Type)
    [HasWeightedLimit W ((Functor.const SimplexCategoryᵒᵖ).obj T)] :
    IsTerminal (W.weightedLimObjObj ((Functor.const SimplexCategoryᵒᵖ).obj T)) :=
  IsTerminal.ofUniqueHom
    (fun Z ↦ (W.isLimitWeightedLimCone _).lift (fun _ _ ↦ hT.from Z)
      (fun _ _ _ _ ↦ hT.hom_ext _ _))
    (fun _ _ ↦ Functor.weightedLimObjObj.hom_ext (fun _ ↦ hT.hom_ext _ _))

/-- The terminal bisimplicial set. -/
noncomputable abbrev constTerminal : SimplicialObject SSet.{0} :=
  (Functor.const _).obj (⊤_ SSet.{0})

/-- The terminal bisimplicial set is local for `K.rlp` and any family of weights. -/
theorem isWeightedLocal_constTerminal (K : MorphismProperty SSet.{0})
    (S : MorphismProperty (SimplexCategoryᵒᵖ ⥤ Type)) :
    constTerminal.IsWeightedLocal K.rlp S := fun _ B i _ ↦
  ⟨inferInstance, inferInstance, fun _ _ _ _ ↦ by
    have hT : IsTerminal (⊤_ SSet.{0}) := terminalIsTerminal
    have := isIso_of_isTerminal (isTerminalWeightedLimConst hT B)
      (isTerminalWeightedLimConst hT _) (Functor.weightedLimFlipObjMap i _)
    infer_instance⟩

/-- `disc X` is a Segal precategory for every bisimplicial set `X` (Lemma E.2.5). Catches a
discretization that omits the vertex condition (the pullback), and a Segal-precategory condition
placed on the wrong direction of `X`.
Catalogue: ht-con-discretization-functor. -/
theorem isSegalPrecategory_discretization (X : SimplicialObject SSet.{u}) :
    (discretization.obj X).IsSegalPrecategory := by
  rintro n ⟨x, hx⟩
  obtain ⟨v, hv⟩ := hx (𝟙 _)
  refine ⟨Subtype.mk v fun i ↦ ⟨v, ?_⟩, Subtype.ext (hv.trans (by
    simp only [op_id, Functor.map_id, NatTrans.id_app, id_apply]))⟩
  simp only [IsTerminal.from_self, op_id, Functor.map_id, id_apply,
    SimplexCategory.isTerminalZero.hom_ext i (𝟙 _), NatTrans.id_app]

/-- On a Segal precategory the vertex condition is vacuous: `disc X = X`. Catches a vertex
condition that is too strong (e.g. one also constraining edges).
Catalogue: ht-con-discretization-functor. -/
theorem mem_vertexDiscrete_of_isSegalPrecategory {X : SimplicialObject SSet.{u}}
    (hX : X.IsSegalPrecategory) (m n : SimplexCategoryᵒᵖ) (x : (X.obj m).obj n) :
    x ∈ (X.vertexDiscrete m).obj n := fun _ ↦ hX n.unop.len _

/-- The inclusion `disc X ↪ X` is a monomorphism of bisimplicial sets. Catches a counit that is
not the subobject inclusion (e.g. a retraction onto the vertices).
Catalogue: ht-con-discretization-functor. -/
theorem mono_discretizationι_app (X : SimplicialObject SSet.{u}) :
    Mono (discretizationι.app X) := by
  have (m : SimplexCategoryᵒᵖ) : Mono ((discretizationι.app X).app m) := by
    have (n : SimplexCategoryᵒᵖ) : Mono (((discretizationι.app X).app m).app n) :=
      (mono_iff_injective _).2 Subtype.val_injective
    exact NatTrans.mono_of_mono_app _
  exact NatTrans.mono_of_mono_app _

/-- On a Segal precategory `X` the inclusion `disc X ↪ X` is an isomorphism (the counit of
(inclusion) ⊣ `disc` is invertible there, Lemma E.2.5). Catches a discretization that throws
away simplices of a Segal precategory.
Catalogue: ht-con-discretization-functor. -/
theorem isIso_discretizationι_app {X : SimplicialObject SSet.{u}} (hX : X.IsSegalPrecategory) :
    IsIso (discretizationι.app X) := by
  have (m : SimplexCategoryᵒᵖ) : IsIso ((discretizationι.app X).app m) := by
    have (n : SimplexCategoryᵒᵖ) : IsIso (((discretizationι.app X).app m).app n) :=
      (isIso_iff_bijective _).2 ⟨Subtype.val_injective, fun x ↦
        ⟨⟨x, mem_vertexDiscrete_of_isSegalPrecategory hX m n x⟩, rfl⟩⟩
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

/-- The constant bisimplicial set at the codiscrete space on `Bool` is not a Segal precategory:
the edge `false → true` of `X_0` is not degenerate. Catches a condition that asks only for
injectivity of `X_{0,0} ⟶ X_{0,n}` (automatic) or that tests the wrong direction of `X`.
Catalogue: ht-def-segal-precategory. -/
theorem not_isSegalPrecategory_constBool :
    ¬ IsSegalPrecategory ((Functor.const _).obj boolSimplices : SimplicialObject SSet.{0}) := by
  intro h
  obtain ⟨x, hx⟩ := h 1 (fun i ↦ decide (i = 1))
  have h0 := congrFun hx 0
  have h1 := congrFun hx 1
  change x _ = _ at h0 h1
  have hx0 : ∀ a : Fin 1, x a = x 0 := fun a ↦ congrArg x (Subsingleton.elim a 0)
  rw [hx0] at h0 h1
  exact absurd (h0.symm.trans h1) (by decide)

/-- A simplicial set `S`, as the bisimplicial set `X_{m,n} = S_m`, is a Segal precategory. Catches
a condition placed on the row `X_{•,0}` instead of the space `X_0`.
Catalogue: ht-def-segal-precategory. -/
theorem isSegalPrecategory_vertical (S : SSet.{u}) :
    IsSegalPrecategory (S ⋙ Functor.const SimplexCategoryᵒᵖ : SimplicialObject SSet.{u}) :=
  fun _ y ↦ ⟨y, rfl⟩

/-- The terminal bisimplicial set is a Segal precategory. -/
theorem isSegalPrecategory_constTerminal : constTerminal.IsSegalPrecategory := fun _ _ ↦
  ⟨SSet.yonedaEquiv (terminal.from Δ[0]), SSet.yonedaEquiv.symm.injective (terminal.hom_ext _ _)⟩

/-- The degenerate case: the terminal bisimplicial set is a Segal category. Catches a definition
with an unsatisfiable conjunct (e.g. a weighted-limit map required to be in a class missing the
identities of the point).
Catalogue: ht-def-segal-category. -/
theorem isFibrantSegalCategory_constTerminal : constTerminal.IsFibrantSegalCategory :=
  ⟨isSegalPrecategory_constTerminal, isWeightedLocal_constTerminal _ _,
    isWeightedLocal_constTerminal (MorphismProperty.monomorphisms _) _⟩

/-- The constant bisimplicial set at the codiscrete space on `Bool` is not a Segal category,
although it is a Reedy fibrant Segal space: its objects do not form a set. Catches a Segal
category that drops the Segal-precategory condition (a Reedy fibrant Segal space).
Catalogue: ht-def-segal-category. -/
theorem not_isFibrantSegalCategory_constBool :
    ¬ IsFibrantSegalCategory
      ((Functor.const _).obj boolSimplices : SimplicialObject SSet.{0}) :=
  fun h ↦ not_isSegalPrecategory_constBool h.1

/-- `Λ[2, 1]` as the vertically discrete bisimplicial set `X_{m,n} = Λ[2, 1]_m`. -/
abbrev hornVertical : SimplicialObject SSet.{0} :=
  (Λ[2, 1] : SSet.{0}) ⋙ Functor.const SimplexCategoryᵒᵖ

/-- The point `Δ[0] ⟶ X_j` at `x ∈ S_j` of the vertically discrete bisimplicial set on a
simplicial set `S`. -/
def constPt (S : SSet.{0}) {j : SimplexCategoryᵒᵖ} (x : S.obj j) :
    Δ[0] ⟶ (S ⋙ Functor.const SimplexCategoryᵒᵖ).obj j where
  app _ := ↾fun _ ↦ x

/-- The vertically discrete bisimplicial set on `Λ[2, 1]` is a Segal precategory but not a Segal
category: its Segal map `X_2 ⟶ {Λ[2, 1], X}` is not surjective on vertices (the identity horn
`Λ[2, 1] ⟶ Λ[2, 1]` has no filler), so it is no trivial fibration (no lift against `∅ ↪ Δ[0]`).
Catches a Segal category whose Segal maps need only be Kan fibrations (`J.rlp` for the trivial
fibrations) or that drops the Segal condition.
Catalogue: ht-def-segal-category. -/
theorem isSegalPrecategory_and_not_isFibrantSegalCategory_hornVertical :
    hornVertical.IsSegalPrecategory ∧ ¬ hornVertical.IsFibrantSegalCategory := by
  refine ⟨isSegalPrecategory_vertical _, fun h ↦ ?_⟩
  obtain ⟨_, _, hT⟩ := h.2.2 _ (SSet.horn_ι_mem_innerHornInclusions (n := 2) (i := 1)
    (by decide) (by decide))
  let S : SSet.{0} := Λ[2, 1]
  let p : Δ[0] ⟶ (Λ[2, 1] : SSet.{0}).weightedLimObjObj hornVertical :=
    (Functor.isLimitWeightedLimCone _ _).lift (fun _ x ↦ constPt S x) (fun _ _ _ _ ↦ by ext; rfl)
  have sq : CommSq (initial.to _) (initial.to Δ[0])
      (Functor.weightedLimFlipObjMap Λ[2, 1].ι hornVertical) p :=
    ⟨initial.hom_ext _ _⟩
  have := hT _ (MorphismProperty.monomorphisms.infer_property (initial.to Δ[0]))
  let l := sq.lift
  have hl : l ≫ _ = p := sq.fac_right
  let top : (Δ[2] : SSet.{0}) _⦋2⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let pt : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
  let σ : S _⦋2⦌ :=
    (l ≫ (Δ[2] : SSet.{0}).weightedLimObjObjπ hornVertical top).app (op ⦋0⦌) pt
  have hv (k : Fin 3) : σ.1 k = k := by
    let v : ⦋0⦌ ⟶ ⦋2⦌ := SimplexCategory.const _ _ k
    let e : S _⦋0⦌ := ⟨(Δ[2] : SSet.{0}).map v.op top, by
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨if k = 0 then 2 else 0, by split_ifs <;> decide, ?_⟩
      rintro ⟨a, ha⟩
      change k = _ at ha
      split_ifs at ha with hk <;> omega⟩
    have h1 : l ≫ (Δ[2] : SSet.{0}).weightedLimObjObjπ hornVertical top ≫ hornVertical.map v.op
        = constPt S e := by
      rw [Functor.weightedLimObjObj_w]
      change l ≫ (Δ[2] : SSet.{0}).weightedLimObjObjπ hornVertical
        ((SSet.horn 2 1).ι.app _ e) = _
      rw [← Functor.weightedLimObjObjMap_π, ← Category.assoc, hl]
      exact Functor.isLimitWeightedLimCone_fac _ _ _ _ _
    have h2 := congrArg Subtype.val
      (ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op ⦋0⦌)) pt)
    change (Δ[2] : SSet.{0}).map v.op σ.1 = (Δ[2] : SSet.{0}).map v.op top at h2
    exact congrArg (fun s : (Δ[2] : SSet.{0}) _⦋0⦌ ↦ s 0) h2
  obtain ⟨j, hj, hjr⟩ := (SSet.mem_horn_iff_notMem_range _ _).1 σ.2
  exact hjr ⟨j, hv j⟩

/-- The nerve of a quasi-category is a Segal precategory. Catches a nerve that omits the
discretization step (`ran A` alone has non-discrete `X_0`).
Catalogue: ht-con-nerve-of-a-quasi-category-segal-category-form. -/
theorem isSegalPrecategory_segalNerve (A : SSet.{u}) :
    (SSet.segalNerve.obj A).IsSegalPrecategory :=
  isSegalPrecategory_discretization _

/-- Row `0` of the nerve is row `0` of `ran A`: every `Δ[m] ⊗ Δ[0] ⟶ A` is an `(m, 0)`-simplex.
Catches a vertex condition that constrains `(m, 0)`-simplices.
Catalogue: ht-con-discretization-functor. -/
theorem mem_segalNerve_row0 (A : SSet.{u}) (m : SimplexCategoryᵒᵖ)
    (x : ((SSet.diagRan.obj A).obj m).obj (op ⦋0⦌)) :
    x ∈ ((SSet.diagRan.obj A).vertexDiscrete m).obj (op ⦋0⦌) := fun i ↦
  ⟨((SSet.diagRan.obj A).map i.op).app _ x, by
    simp only [IsTerminal.from_self, op_id, Functor.map_id, id_apply, op_unop]⟩

/-- The projection `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` onto the first (outer) factor is constant on each
`{i} ⊗ Δ[1]`, so it is a `(1, 1)`-simplex of the nerve `segalNerve.obj Δ[1]`. Catches `ran` with
its two simplicial directions swapped.
Catalogue: ht-con-nerve-of-a-quasi-category-segal-category-form. -/
theorem fst_mem_segalNerve :
    (fst Δ[1] Δ[1] : Δ[1] ⊗ Δ[1] ⟶ Δ[1]) ∈
      ((SSet.diagRan.obj Δ[1]).vertexDiscrete (op ⦋1⦌)).obj (op ⦋1⦌) := by
  intro i
  refine ⟨fst Δ[0] Δ[0] ≫ SSet.stdSimplex.map i, ?_⟩
  change (SSet.stdSimplex.map (𝟙 ⦋0⦌) ⊗ₘ
      SSet.stdSimplex.map (SimplexCategory.isTerminalZero.from ⦋1⦌)) ≫
        fst _ _ ≫ SSet.stdSimplex.map i =
      (SSet.stdSimplex.map i ⊗ₘ SSet.stdSimplex.map (𝟙 ⦋1⦌)) ≫ fst _ _
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rw [id_tensorHom, tensorHom_id, whiskerLeft_fst_assoc, whiskerRight_fst]

/-- No `w : Δ[0] ⊗ Δ[0] ⟶ Δ[1]` restricts along `Δ[0] ◁ !` to the second projection
`Δ[0] ⊗ Δ[1] ⟶ Δ[1]` (which is not constant). -/
theorem not_whiskerLeft_comp_eq_snd (w : Δ[0] ⊗ Δ[0] ⟶ Δ[1])
    (hv : Δ[0] ◁ SSet.stdSimplex.map (SimplexCategory.isTerminalZero.from ⦋1⦌) ≫ w =
      snd Δ[0] Δ[1]) : False := by
  set p : Δ[1] ⟶ Δ[0] := SSet.stdSimplex.map (SimplexCategory.isTerminalZero.from ⦋1⦌)
  have h1 : lift p p ≫ w = 𝟙 Δ[1] := by
    have := lift p (𝟙 Δ[1]) ≫= hv
    rwa [lift_whiskerLeft_assoc, lift_snd, Category.id_comp] at this
  have hall (d d' : Δ[0] ⟶ Δ[1]) : d = d' := by
    have hpt : d ≫ lift p p = d' ≫ lift p p := by
      apply CartesianMonoidalCategory.hom_ext <;>
        exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    calc d = (d ≫ lift p p) ≫ w := by rw [Category.assoc, h1, Category.comp_id]
      _ = (d' ≫ lift p p) ≫ w := by rw [hpt]
      _ = d' := by rw [Category.assoc, h1, Category.comp_id]
  have := congrArg (fun d : Δ[0] ⟶ Δ[1] ↦
      (d.app (op ⦋0⦌) (SSet.stdSimplex.objMk OrderHom.id) : Δ[1] _⦋0⦌) 0)
    (hall (SSet.const (SSet.stdSimplex.objMk ⟨fun _ ↦ 0, monotone_const⟩))
      (SSet.const (SSet.stdSimplex.objMk ⟨fun _ ↦ 1, monotone_const⟩)))
  exact absurd this (by decide)

/-- The projection onto the second (inner) factor is not constant on `{0} ⊗ Δ[1]`, so it is not
a `(1, 1)`-simplex of the nerve `segalNerve.obj Δ[1]`. Catches `ran` with swapped directions and
a nerve without the constancy (discretization) condition.
Catalogue: ht-con-nerve-of-a-quasi-category-segal-category-form. -/
theorem snd_not_mem_segalNerve :
    (snd Δ[1] Δ[1] : Δ[1] ⊗ Δ[1] ⟶ Δ[1]) ∉
      ((SSet.diagRan.obj Δ[1]).vertexDiscrete (op ⦋1⦌)).obj (op ⦋1⦌) := by
  intro h
  obtain ⟨v, hv⟩ := h (SimplexCategory.δ 1)
  change (SSet.stdSimplex.map (𝟙 ⦋0⦌) ⊗ₘ
      SSet.stdSimplex.map (SimplexCategory.isTerminalZero.from ⦋1⦌)) ≫
        (v : Δ[0] ⊗ Δ[0] ⟶ Δ[1]) =
      (SSet.stdSimplex.map (SimplexCategory.δ 1) ⊗ₘ SSet.stdSimplex.map (𝟙 ⦋1⦌)) ≫
        snd _ _ at hv
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at hv
  rw [id_tensorHom, tensorHom_id, whiskerRight_snd] at hv
  exact not_whiskerLeft_comp_eq_snd v hv

end CategoryTheory.SimplicialObject.SegalCategorySanity

namespace CategoryTheory.SimplexWreath.Sanity

/-- `[1](0)` in `Δ ≀ Fin 2`. -/
abbrev w0 : SimplexWreath (Fin 2) := ⟨1, fun _ ↦ 0⟩

/-- `[1](1)` in `Δ ≀ Fin 2`. -/
abbrev w1 : SimplexWreath (Fin 2) := ⟨1, fun _ ↦ 1⟩

/-- Over `id_[1]` there is a morphism `[1](0) ⟶ [1](1)`, with component `0 ≤ 1`. Catches
components pointing the wrong way (`c'_j ⟶ c_i`).
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
theorem exists_hom_id_w0_w1 : ∃ f : w0 ⟶ w1, f.base = OrderHom.id :=
  ⟨⟨OrderHom.id, fun _ _ _ _ ↦ homOfLE (Fin.zero_le _)⟩, rfl⟩

/-- No morphism `[1](1) ⟶ [1](0)` lies over `id_[1]`: its component would be `1 ⟶ 0`. Catches
components pointing the wrong way, and a component range that is empty over the identity.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
theorem base_ne_id_w1_w0 (f : w1 ⟶ w0) : f.base ≠ OrderHom.id := fun hf ↦
  absurd (leOfHom (f.fiber 0 0 (by rw [hf]; decide) (by rw [hf]; decide))) (by decide)

/-- Over the constant map `[1] → [1]` at `0` the interval is empty, so `[1](1) ⟶ [1](0)`
exists. Catches a component range `α(i−1) ≤ j ≤ α(i)` (closed interval) that is never empty.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
theorem exists_hom_const_w1_w0 : ∃ f : w1 ⟶ w0, ∀ x, f.base x = 0 :=
  ⟨⟨⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩, fun _ _ _ h₂ ↦ (Nat.not_lt_zero _ h₂).elim⟩, fun _ ↦ rfl⟩

/-- `Δ ≀ −` preserves identities: `Δ ≀ 𝟭_C = 𝟭_{Δ ≀ C}`. Catches an action on functors that
changes the length or the simplicial operator.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
theorem map_id_eq (C : Type u) [Category.{u} C] :
    SimplexWreath.map (𝟭 C) = 𝟭 (SimplexWreath C) :=
  rfl

/-- `Δ ≀ −` preserves composition of functors: `Δ ≀ (F ⋙ G) = Δ ≀ F ⋙ Δ ≀ G`. Catches an action
on functors that does not apply `F` componentwise.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
theorem map_comp_eq {C D E : Type u} [Category.{u} C] [Category.{u} D] [Category.{u} E]
    (F : C ⥤ D) (G : D ⥤ E) :
    SimplexWreath.map (F ⋙ G) = SimplexWreath.map F ⋙ SimplexWreath.map G :=
  rfl

/-- The component of `Δ ≀ α` at `[n](c)` lies over `id_[n]`, and its diagonal component
`F c_i ⟶ G c_i` is `α_{c_i}`. Catches a 2-cell action that moves the simplicial operator or
drops `α` from the components.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
theorem mapNatTrans_app_base_fiber {C D : Type u} [Category.{u} C] [Category.{u} D]
    {F G : C ⥤ D} (α : F ⟶ G) (X : SimplexWreath C) (i : Fin X.len) :
    ((SimplexWreath.mapNatTrans α).app X).base = OrderHom.id ∧
      ((SimplexWreath.mapNatTrans α).app X).fiber i i le_rfl (Nat.lt_succ_self _) =
        α.app (X.obj i) :=
  ⟨rfl, Category.comp_id _⟩

/-- `Δ ≀ −` preserves identity 2-cells: `Δ ≀ 𝟙_F = 𝟙_{Δ ≀ F}`. Catches a 2-cell action whose
components are not identities at the identity transformation.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
theorem mapNatTrans_id {C D : Type u} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) :
    SimplexWreath.mapNatTrans (𝟙 F) = 𝟙 (SimplexWreath.map F) := by
  ext X
  refine congrArg (SimplexWreath.Hom.mk _)
    (funext fun i ↦ funext fun k ↦ funext fun h₁ ↦ funext fun h₂ ↦ ?_)
  exact Category.id_comp _

/-- `Δ ≀ −` preserves vertical composition of 2-cells: `Δ ≀ (α ≫ β) = Δ ≀ α ≫ Δ ≀ β`. Catches a
2-cell action that is not functorial in `α`.
Catalogue: ht-con-wreath-product-berger-joyal-for. -/
theorem mapNatTrans_comp {C D : Type u} [Category.{u} C] [Category.{u} D] {F G H : C ⥤ D}
    (α : F ⟶ G) (β : G ⟶ H) :
    SimplexWreath.mapNatTrans (α ≫ β) =
      SimplexWreath.mapNatTrans α ≫ SimplexWreath.mapNatTrans β := by
  ext X
  refine congrArg (SimplexWreath.Hom.mk _)
    (funext fun i ↦ funext fun k ↦ funext fun h₁ ↦ funext fun h₂ ↦ ?_)
  refine Eq.trans ?_ ((SimplexWreath.Hom.compFiber ((SimplexWreath.mapNatTrans α).app X)
    ((SimplexWreath.mapNatTrans β).app X) i k h₁ h₂).2 i le_rfl (Nat.lt_succ_self _) h₁ h₂).symm
  obtain rfl : i = k := Fin.ext (by change (i : ℕ) ≤ k at h₁; change (k : ℕ) < i + 1 at h₂; omega)
  change (α ≫ β).app _ ≫ 𝟙 _ = (α.app _ ≫ 𝟙 _) ≫ β.app _ ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id, Category.comp_id, NatTrans.comp_app]

/-- The object `[2]([1], [0])` of `Δ ≀ Δ`: a `2`-cell followed by a `1`-cell (Berger–Joyal;
Riehl–Verity, Definition E.3.1, second bullet, an object `[n](c_1, …, c_n)` with `n = 2`). -/
def theta2Cell : SimplexWreath SimplexCategory := ⟨2, ![⦋1⦌, ⦋0⦌]⟩

/-- The morphism `(id_[1]; 0 ≤ 1) : [1](0) ⟶ [1](1)` of `Δ ≀ Fin 2`, its one component the arrow
`0 ⟶ 1` of the poset `Fin 2` (Riehl–Verity, Definition E.3.1, second bullet: a morphism
`(α; f_{i,j})` with `α = id`). -/
def hom01 : SimplexWreath.Hom w0 w1 :=
  ⟨OrderHom.id, fun _ _ _ _ ↦ homOfLE (Fin.zero_le _)⟩

/-- The degenerate case: `Θ_0` has a single object. Catches a base case other than the terminal
category `𝟙` (e.g. `Θ_0 = Δ`).
Catalogue: ht-def-joyal-s-cell-category-2. -/
theorem thetaCat_zero_subsingleton : Subsingleton (thetaCat 0) := ⟨fun ⟨⟨⟩⟩ ⟨⟨⟩⟩ ↦ rfl⟩

/-- The object `[2]([1], [1])` of `Θ_2`. -/
abbrev thetaTwoSrc : thetaCat 2 := (⟨2, ![⦋1⦌, ⦋1⦌]⟩ : SimplexWreath SimplexCategory)

/-- The object `[3]([2], [0], [1])` of `Θ_2`. -/
abbrev thetaTwoTgt : thetaCat 2 := (⟨3, ![⦋2⦌, ⦋0⦌, ⦋1⦌]⟩ : SimplexWreath SimplexCategory)

/-- The order map `δ² : [2] → [3]`, `0, 1, 2 ↦ 0, 1, 3`. -/
def deltaTwo : Fin 3 →o Fin 4 := ⟨![0, 1, 3], by decide⟩

/-- The morphism `(δ²; (δ¹, !, id)) : [2]([1], [1]) ⟶ [3]([2], [0], [1])` of `Θ_2`: the left
`2`-cell goes to a vertical composite (`δ¹ : [1] → [2]`), the right one to a whiskered composite
(`! : [1] → [0]`, `id : [1] → [1]`) (Riehl–Verity, p. 543, after Definition E.3.1). -/
def thetaTwoExample : thetaTwoSrc ⟶ thetaTwoTgt :=
  SimplexWreath.Hom.mk (X := thetaTwoSrc) (Y := thetaTwoTgt) deltaTwo fun i j h₁ h₂ ↦
    match i, j, h₁, h₂ with
    | 0, 0, _, _ => SimplexCategory.δ 1
    | 1, 1, _, _ => SimplexCategory.isTerminalZero.from ⦋1⦌
    | 1, 2, _, _ => 𝟙 ⦋1⦌
    | 0, 1, _, h => absurd h (by decide)
    | 0, 2, _, h => absurd h (by decide)
    | 1, 0, h, _ => absurd h (by decide)

/-- The source's morphism `(δ²; (δ¹, !, id)) : [2]([1], [1]) ⟶ [3]([2], [0], [1])` of `Θ_2`
(`thetaTwoExample`), typed as a term of `SimplexWreath.Hom` over `C = Δ` (Riehl–Verity, p. 543,
after Definition E.3.1). -/
def thetaTwoHom : SimplexWreath.Hom (C := SimplexCategory) ⟨2, ![⦋1⦌, ⦋1⦌]⟩
    ⟨3, ![⦋2⦌, ⦋0⦌, ⦋1⦌]⟩ :=
  thetaTwoExample

/-- The source's morphism `(δ²; (δ¹, !, id))` of `Θ_2` lies over `δ² : [2] → [3]`, and its
components at the second `2`-cell are `! : [1] → [0]` and `id_[1]`. Catches a `Θ_2` that
collapses to `Θ_1 = Δ` or is built as `Δ ≀ Θ_0` (no `Δ`-labelled cells).
Catalogue: ht-def-joyal-s-cell-category-2. -/
theorem thetaTwoExample_base_fiber :
    thetaTwoExample.base = (SimplexCategory.δ (2 : Fin 4)).toOrderHom ∧
      thetaTwoExample.fiber 1 1 (by decide) (by decide) =
        SimplexCategory.isTerminalZero.from ⦋1⦌ ∧
      thetaTwoExample.fiber 1 2 (by decide) (by decide) = 𝟙 ⦋1⦌ := by
  refine ⟨OrderHom.ext _ _ (funext fun i ↦ ?_), rfl, rfl⟩
  fin_cases i <;> rfl

end CategoryTheory.SimplexWreath.Sanity

namespace SSet.Stratified.NComplicialSanity

open HomotopicalAlgebra SSet.modelCategoryQuillen

/-- Every `n`-complicial set is `n`-trivial: its simplices above dimension `n` are thin (the maps
`Δ[r] ↪ Δ[r]_t`, `r > n`, of `J_n`). Catches a `J_n` without the triviality maps and a `Δ[r]_t`
whose top simplex is not thin.
Catalogue: ht-def-n-complicial-set. -/
theorem isNTrivial_of_isVerityNComplicial {n : ℕ} {X : Stratified.{u}}
    (h : X.IsVerityNComplicial n) : X.IsNTrivial n := by
  intro m hm
  refine Set.eq_univ_of_forall fun x ↦ ?_
  let f : minimal Δ[m + 1] ⟶ X :=
    ⟨yonedaEquiv.symm x, fun k _ hy ↦ X.degenerate_subset k (degenerate_app_apply hy _)⟩
  have hr : (n : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_of_le hm
  obtain ⟨g, hg⟩ := h (topThinExtension (m + 1))
    (Or.inl (Or.inr (MorphismProperty.ofHoms.mk
      (⟨m + 1, hr⟩ : {r : ℕ // (n : ℕ∞) < r})))) f
  have hgf : g.hom = yonedaEquiv.symm x :=
    (Category.id_comp _).symm.trans (congrArg Stratified.Hom.hom hg)
  have hs : (yonedaEquiv (𝟙 _) : Δ[m + 1] _⦋m + 1⦌) ∈ (topThinSimplex (m + 1)).thin m :=
    Or.inr fun i ↦ ⟨i, rfl⟩
  have e : g.hom.app _ (yonedaEquiv (𝟙 _)) = x := by
    rw [hgf]
    exact yonedaEquiv_symm_app_id x
  exact e ▸ g.map_thin m _ hs

/-- For `n = 0`: a `0`-complicial set is precisely a maximally marked Kan complex. Catches
a `J_n` without the horn extensions (only the Kan direction needs them) or without the triviality
maps (only the maximal-marking direction needs them).
Catalogue: ht-def-n-complicial-set. -/
theorem isVerityNComplicial_zero_iff (K : Stratified.{u}) :
    K.IsVerityNComplicial 0 ↔ K.IsNTrivial 0 ∧ KanComplex K.toSSet := by
  constructor
  · intro h
    have htriv : K.IsNTrivial 0 := isNTrivial_of_isVerityNComplicial (n := 0) h
    refine ⟨htriv, (isFibrant_iff _).2 ⟨?_⟩⟩
    rw [SSet.modelCategoryQuillen.fibrations_eq]
    intro _ _ _ hf
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
    obtain ⟨n, ⟨i⟩⟩ := hf
    refine ⟨fun {t _} _ ↦ ?_⟩
    let f : (admissibleSimplex (n + 1) i).restrict Λ[n + 1, i] ⟶ K :=
      ⟨t, fun m _ _ ↦ by rw [htriv m (Nat.zero_le m)]; trivial⟩
    obtain ⟨g, hg⟩ := h _ (Or.inl (Or.inl (Or.inl (MorphismProperty.ofHoms.mk ⟨n, i⟩)))) f
    exact ⟨⟨{
      l := g.hom
      fac_left := congrArg Stratified.Hom.hom hg
      fac_right := by subsingleton }⟩⟩
  · rintro ⟨htriv, hKan⟩ A B j hj f
    let lift {B : Stratified.{u}} (φ : B.toSSet ⟶ K.toSSet) : B ⟶ K :=
      ⟨φ, fun m _ _ ↦ by rw [htriv m (Nat.zero_le m)]; trivial⟩
    rcases hj with ((⟨⟨n, i⟩⟩ | ⟨⟨_, _⟩⟩) | ⟨⟨_, _⟩⟩) | ⟨⟨_, _⟩⟩
    · obtain ⟨σ, hσ⟩ := KanComplex.hornFilling f.hom
      exact ⟨lift σ, Stratified.Hom.ext hσ.symm⟩
    all_goals exact ⟨lift f.hom, Stratified.Hom.ext (Category.id_comp _)⟩

/-- The minimally marked `Δ[1]` is not a `0`-complicial set: its nondegenerate edge is not thin.
Catches a `J_n` without the triviality maps `Δ[r] ↪ Δ[r]_t`, `r > n`.
Catalogue: ht-def-n-complicial-set. -/
theorem not_isVerityNComplicial_zero_minimal_stdSimplex_one :
    ¬ (minimal Δ[1]).IsVerityNComplicial 0 := fun h ↦ by
  have htriv := isNTrivial_of_isVerityNComplicial (n := 0) h 0 le_rfl
  have hx : (stdSimplex.objEquiv (m := op ⦋1⦌)).symm (𝟙 _) ∈ Δ[1].degenerate 1 := by
    change _ ∈ (minimal Δ[1]).thin 0
    rw [htriv]
    trivial
  exact (mem_nonDegenerate_iff_notMem_degenerate _ _).1
    (stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1) hx

/-- `Δ[3]_eq` is the `2`-out-of-`6` marking: the edges `{0, 2}` and `{1, 3}` are thin, the edge
`{0, 1}` is not, and `Δ[3]_♯` marks `{0, 1}`. Catches the wrong pair of edges (e.g. `{0, 1}`,
`{2, 3}`) and `Δ[3]_eq = Δ[3]_♯` (saturation maps that are identities).
Catalogue: ht-def-n-complicial-set. -/
theorem eqMarking_edges :
    ({0, 2} : Set ℕ) ∈ eqMarking ∧ ({1, 3} : Set ℕ) ∈ eqMarking ∧
      ({0, 1} : Set ℕ) ∉ eqMarking ∧ ({0, 1} : Set ℕ) ∈ sharpMarking := by
  refine ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), ?_, (Set.ncard_pair (by norm_num)).ge⟩
  have h1 : (1 : ℕ) ∈ ({0, 1} : Set ℕ) := by
    simp only [Set.mem_insert_iff, one_ne_zero, Set.mem_singleton_iff, or_true]
  rintro (h | h | h)
  · rw [Set.ncard_pair (by norm_num)] at h
    omega
  · rw [h] at h1
    simp only [Set.mem_insert_iff, one_ne_zero, Set.mem_singleton_iff, OfNat.one_ne_ofNat,
      or_self] at h1
  · have h0 : (0 : ℕ) ∈ ({0, 1} : Set ℕ) := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, zero_ne_one, or_false]
    rw [h] at h0
    simp only [Set.mem_insert_iff, zero_ne_one, Set.mem_singleton_iff, OfNat.zero_ne_ofNat,
      or_self] at h0

/-- The edge `2 → 4` of `Δ[4]`. -/
def edgeTwoFour : Δ[4] _⦋1⦌ := stdSimplex.objMk ⟨![2, 4], by decide⟩

/-- In `Δ[0] ⋆ Δ[3]_eq ⋆ Δ[-1] = Δ[4]` (`a = 1`, `b = 0`) the edge `2 → 4` is thin: its vertices
in the middle block `{1, …, 4}`, shifted to `{0, …, 3}`, are `{1, 3}`. Catches a join marking that
forgets to shift the middle block by `a` (it would test `{2}`).
Catalogue: ht-def-n-complicial-set. -/
theorem edgeTwoFour_mem_thin : edgeTwoFour ∈ (saturationSimplex.{0} 1 0 eqMarking).thin 0 := by
  refine Or.inr (Or.inr (Or.inr ?_))
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff,
    edgeTwoFour, stdSimplex.objMk_apply]
  simp only [Nat.reduceAdd, Nat.add_zero, Fin.isValue, OrderHom.coe_mk, Fin.exists_fin_two,
    Matrix.cons_val_zero, Fin.coe_ofNat_eq_mod, Nat.reduceMod, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Nat.mod_succ]
  omega

/-- The saturation maps lie in every `J_n`, `0 ≤ n ≤ ∞`. Catches a `J_n` without the saturation
maps (Verity's `J_n` then models non-saturated complicial sets).
Catalogue: ht-def-n-complicial-set. -/
theorem saturationExtension_mem_complicialJ (n : ℕ∞) (a b : ℕ) :
    complicialJ.{u} n (saturationExtension a b) :=
  Or.inr (MorphismProperty.ofHoms.mk (a, b))

/-- A terminal marked simplicial set is an `n`-complicial set. -/
theorem isVerityNComplicial_of_isTerminal {n : ℕ∞} {T : Stratified.{u}} (hT : IsTerminal T) :
    T.IsVerityNComplicial n := fun _ B _ _ _ ↦ ⟨hT.from B, hT.hom_ext _ _⟩

/-- An `n`-complicial isofibration has the right lifting property against `J_n`. -/
theorem rlp_of_complicialIsofibration {n : ℕ∞} {X Y : Stratified.{u}} {p : X ⟶ Y}
    (h : complicialIsofibration n p) : (complicialJ n).rlp p :=
  h.2.2

/-- The source of every map of `J_n` has a vertex. -/
theorem nonempty_vertex_of_complicialJ {n : ℕ∞} {A B : Stratified.{u}} {j : A ⟶ B}
    (hj : complicialJ n j) : Nonempty (A.toSSet _⦋0⦌) := by
  rcases hj with ((⟨⟨m, k⟩⟩ | ⟨⟨_, _⟩⟩) | ⟨⟨_, _⟩⟩) | ⟨⟨_, _⟩⟩
  · exact ⟨⟨stdSimplex.obj₀Equiv.symm k, (mem_horn_iff_notMem_range _ _).2
      ⟨k.succAbove 0, Fin.succAbove_ne k 0, fun ⟨_, hi⟩ ↦ Fin.succAbove_ne k 0 hi.symm⟩⟩⟩
  all_goals exact ⟨stdSimplex.obj₀Equiv.symm 0⟩

/-- A marked simplicial set is an `n`-complicial set iff its map to a terminal object is an
`n`-complicial isofibration (the fibrant objects of Verity's model structure). Catches an
isofibration class that is not the right lifting class of `J_n`, e.g. its left lifting class.
Catalogue: ht-def-n-complicial-set. -/
theorem isVerityNComplicial_iff_complicialIsofibration_from {n : ℕ∞} {X T : Stratified.{u}}
    (hT : IsTerminal T) : X.IsVerityNComplicial n ↔ complicialIsofibration n (hT.from X) := by
  constructor
  · intro h
    refine ⟨h, isVerityNComplicial_of_isTerminal hT, fun A B j hj ↦ ?_⟩
    refine ⟨fun {f _} _ ↦ ?_⟩
    obtain ⟨l, hl⟩ := h j hj f
    exact ⟨⟨{ l := l, fac_left := hl, fac_right := hT.hom_ext _ _ }⟩⟩
  · exact fun h ↦ h.1

/-- The map `Δ[1] ↪ Δ[1]_t` (a map of `J_0`) is not a `0`-complicial isofibration: a lift in the
square with identities on both sides would carry the thin top edge of `Δ[1]_t` identically onto
the non-thin edge of the minimally marked `Δ[1]`. Catches an isofibration class that omits the
triviality maps of `J_n` or is the left lifting class of `J_n`.
Catalogue: ht-def-n-complicial-set. -/
theorem not_complicialIsofibration_zero_topThinExtension_one :
    ¬ complicialIsofibration.{u} 0 (topThinExtension 1) := fun h ↦ by
  have hj : complicialJ.{u} 0 (topThinExtension 1) :=
    Or.inl (Or.inr (MorphismProperty.ofHoms.mk (⟨1, by norm_num⟩ : {r : ℕ // (0 : ℕ∞) < r})))
  have := rlp_of_complicialIsofibration h _ hj
  have sq : CommSq (𝟙 _) (topThinExtension.{u} 1) (topThinExtension 1) (𝟙 _) := ⟨rfl⟩
  have hl : (topThinExtension 1 ≫ sq.lift).hom = 𝟙 _ := congrArg Stratified.Hom.hom sq.fac_left
  have hs : (stdSimplex.objEquiv (m := op ⦋1⦌)).symm (𝟙 _) ∈ (topThinSimplex.{u} 1).thin 0 :=
    Or.inr fun i ↦ ⟨i, rfl⟩
  have hx := sq.lift.map_thin 0 _ hs
  change _ ∈ Δ[1].degenerate 1 at hx
  rw [(Category.id_comp _).symm.trans hl] at hx
  exact (mem_nonDegenerate_iff_notMem_degenerate _ _).1
    (stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1) hx

/-- The identity of the minimally marked `Δ[1]` is not a `0`-complicial isofibration: it has the
right lifting property against every map, but its source (and target) has a non-thin edge, so is
not a `0`-complicial set. Catches an isofibration class that puts no condition on its ends, e.g.
the bare right lifting class of `J_n`.
Catalogue: ht-def-n-complicial-set. -/
theorem not_complicialIsofibration_zero_id_minimal_stdSimplex_one :
    ¬ complicialIsofibration.{u} 0 (𝟙 (minimal Δ[1])) := fun h ↦
  not_isVerityNComplicial_zero_minimal_stdSimplex_one h.1

/-- Over an `n`-complicial set, a map is an `n`-complicial isofibration iff it has the
right lifting property against `J_n` (the source is then `n`-complicial too). Catches an
isofibration class that is not the right lifting class of `J_n` between fibrant objects.
Catalogue: ht-def-n-complicial-set. -/
theorem complicialIsofibration_iff_rlp_of_isVerityNComplicial {n : ℕ∞} {X Y : Stratified.{u}}
    (p : X ⟶ Y) (hY : Y.IsVerityNComplicial n) :
    complicialIsofibration n p ↔ (complicialJ n).rlp p := by
  refine ⟨rlp_of_complicialIsofibration, fun h ↦ ⟨fun A B j hj f ↦ ?_, hY, h⟩⟩
  obtain ⟨g, hg⟩ := hY j hj (f ≫ p)
  have := h j hj
  have sq : CommSq f j p g := ⟨hg.symm⟩
  exact ⟨sq.lift, sq.fac_left⟩

/-- There is a map from a `0`-complicial set, with the right lifting property against `J_0`, that
is not a `0`-complicial isofibration: the inclusion of the empty marked simplicial set into the
minimally marked `Δ[1]`, whose target is not `0`-complicial. Catches an isofibration class without
the condition on its target.
Catalogue: ht-def-n-complicial-set. -/
theorem exists_rlp_from_isVerityNComplicial_not_complicialIsofibration :
    ∃ (X Y : Stratified.{u}) (p : X ⟶ Y), X.IsVerityNComplicial 0 ∧ (complicialJ 0).rlp p ∧
      ¬ complicialIsofibration 0 p := by
  refine ⟨(minimal Δ[1]).restrict ⊥, minimal Δ[1], (minimal Δ[1]).restrictι ⊥, ?_, ?_, ?_⟩
  · intro A B j hj f
    obtain ⟨a⟩ := nonempty_vertex_of_complicialJ hj
    exact absurd (f.hom.app _ a).2 (by simp)
  · intro A B j hj
    obtain ⟨a⟩ := nonempty_vertex_of_complicialJ hj
    exact ⟨fun {f _} _ ↦ absurd (f.hom.app _ a).2 (by simp)⟩
  · exact fun h ↦ not_isVerityNComplicial_zero_minimal_stdSimplex_one h.2.1

end SSet.Stratified.NComplicialSanity

namespace CategoryTheory.thetaCat.Tests

open SimplexWreath Limits Simplicial

/-! ### The recursion -/

/-- `Θ_1` is the simplex category. -/
theorem thetaCat_one : thetaCat 1 = Cat.of SimplexCategory :=
  rfl

/-- `Θ_n` is the wreath product `Δ ≀ Θ_{n-1}` for `n ≥ 2`. -/
theorem thetaCat_add_two (n : ℕ) :
    thetaCat (n + 2) = Cat.of (SimplexWreath (thetaCat (n + 1))) :=
  rfl

/-- `Θ_2` is the wreath product `Δ ≀ Δ`. -/
theorem thetaCat_two : thetaCat 2 = Cat.of (SimplexWreath SimplexCategory) :=
  rfl

/-- `Θ_3` is the iterated wreath product `Δ ≀ (Δ ≀ Δ)`. -/
theorem thetaCat_three :
    thetaCat 3 = Cat.of (SimplexWreath (SimplexWreath SimplexCategory)) :=
  rfl

/-! ### The object `[0]()` and points -/

/-- The object `[0]()` of `Δ ≀ C`. -/
def point (C : Type u) : SimplexWreath C := ⟨0, Fin.elim0⟩

/-- The morphism `[0]() ⟶ [k](c_1, …, c_k)` of `Δ ≀ C` over the map `[0] → [k]` with
value `x`; it has no components. -/
def pointHom {C : Type u} [Category.{u} C] (X : SimplexWreath C) (x : Fin (X.len + 1)) :
    point C ⟶ X :=
  SimplexWreath.Hom.mk (X := point C) ⟨fun _ ↦ x, fun _ _ _ ↦ le_rfl⟩ fun i _ _ _ ↦ i.elim0

/-- Two morphisms of `Δ ≀ C` out of an object `[0]()` with the same map of `Δ` are equal: they
have no components. -/
theorem hom_ext_of_len_eq_zero {C : Type u} [Category.{u} C] {T X : SimplexWreath C}
    (hT : T.len = 0) (p q : T ⟶ X) (h : p.base = q.base) : p = q := by
  obtain ⟨b, φ⟩ := p
  obtain ⟨b', φ'⟩ := q
  obtain rfl : b = b' := h
  refine congrArg (SimplexWreath.Hom.mk b)
    (funext fun i ↦ ?_)
  exact absurd i.2 (by omega)

/-- The object `[0]()` is terminal in `Δ ≀ C`. -/
theorem nonempty_isTerminal_point (C : Type u) [Category.{u} C] :
    Nonempty (IsTerminal (point C)) := by
  refine ⟨IsTerminal.ofUniqueHom
    (fun X ↦ SimplexWreath.Hom.mk (Y := point C) ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩
      fun _ j _ _ ↦ j.elim0) fun X f ↦ ?_⟩
  obtain ⟨b, φ⟩ := f
  have hb : b = ⟨fun _ ↦ 0, fun _ _ _ ↦ le_rfl⟩ :=
    OrderHom.ext _ _ (funext fun x ↦ Subsingleton.elim (α := Fin 1) _ _)
  subst hb
  exact congrArg (SimplexWreath.Hom.mk _) (funext fun _ ↦ funext fun j ↦ j.elim0)

/-- A terminal object of `Δ ≀ C` is of the form `[0]()`: the points `0` and `k` of `[k]` give
two morphisms out of `[0]()`. -/
theorem len_eq_zero_of_isTerminal {C : Type u} [Category.{u} C] {T : SimplexWreath C}
    (hT : IsTerminal T) : T.len = 0 := by
  have h := hT.hom_ext (pointHom T 0) (pointHom T (Fin.last T.len))
  have h' : (0 : Fin (T.len + 1)) = Fin.last T.len :=
    congrArg (fun f : point C ⟶ T ↦ f.base 0) h
  exact (by simpa using congrArg Fin.val h' : 0 = T.len).symm

/-- Every `Θ_n` has a terminal object. -/
theorem nonempty_isTerminal_thetaCat (n : ℕ) : ∃ T : thetaCat n, Nonempty (IsTerminal T) := by
  match n with
  | 0 =>
    change ∃ T : Discrete PUnit, Nonempty (IsTerminal T)
    exact ⟨⟨⟨⟩⟩, ⟨IsTerminal.ofUniqueHom (fun _ ↦ eqToHom (Subsingleton.elim _ _))
      fun _ _ ↦ Subsingleton.elim _ _⟩⟩
  | 1 => exact ⟨⦋0⦌, ⟨SimplexCategory.isTerminalZero⟩⟩
  | n + 2 => exact ⟨point (thetaCat (n + 1)), nonempty_isTerminal_point _⟩

/-! ### Morphisms over the identity of `[1]` -/

/-- The object `[1](c)` of `Δ ≀ C`. -/
abbrev single {C : Type u} (c : C) : SimplexWreath C := ⟨1, fun _ ↦ c⟩

/-- The morphism `[1](c) ⟶ [1](c')` of `Δ ≀ C` over the identity of `[1]` whose one
component is `f : c ⟶ c'`. -/
def singleHom {C : Type u} [Category.{u} C] {c c' : C} (f : c ⟶ c') : single c ⟶ single c' :=
  SimplexWreath.Hom.mk (X := single c) (Y := single c') OrderHom.id fun _ _ _ _ ↦ f

/-- Distinct morphisms `c ⟶ c'` give distinct morphisms `[1](c) ⟶ [1](c')`. -/
theorem singleHom_injective {C : Type u} [Category.{u} C] {c c' : C} :
    Function.Injective (singleHom : (c ⟶ c') → (single c ⟶ single c')) := fun f g h ↦ by
  injection h with _ h2
  exact congrFun (congrFun (congrFun (congrFun h2 (0 : Fin 1)) (0 : Fin 1)) (Nat.le_refl 0))
    Nat.zero_lt_one

/-- The morphisms `[1](c) ⟶ [1](c')` of `Δ ≀ C` over the identity of `[1]` are the morphisms
`c ⟶ c'` of `C`: over the identity the only pair `(i, j)` with `α (i - 1) < j ≤ α i` is
`(1, 1)`. -/
theorem exists_eq_singleHom {C : Type u} [Category.{u} C] {c c' : C}
    (φ : single c ⟶ single c') (h : φ.base = OrderHom.id) : ∃ f : c ⟶ c', φ = singleHom f := by
  obtain ⟨b, ψ⟩ := φ
  obtain rfl : b = OrderHom.id := h
  refine ⟨ψ (0 : Fin 1) (0 : Fin 1) (Nat.le_refl 0) Nat.zero_lt_one,
    congrArg (SimplexWreath.Hom.mk _) (funext fun i ↦ funext fun j ↦ ?_)⟩
  obtain rfl := Subsingleton.elim (α := Fin 1) i 0
  obtain rfl := Subsingleton.elim (α := Fin 1) j 0
  rfl

/-- The assignment `c ↦ [1](c)` is functorial: composites go to composites. -/
theorem singleHom_comp {C : Type u} [Category.{u} C] {c c' c'' : C} (f : c ⟶ c')
    (g : c' ⟶ c'') : singleHom (f ≫ g) = singleHom f ≫ singleHom g :=
  congrArg (SimplexWreath.Hom.mk _) (funext fun i ↦ funext fun k ↦ funext fun h₁ ↦
    funext fun h₂ ↦ ((SimplexWreath.Hom.compFiber (singleHom f) (singleHom g) i k h₁ h₂).2
      (0 : Fin 1) (Nat.le_of_lt_succ i.2) (Nat.succ_pos _) (Nat.zero_le _) k.2).symm)

/-- The object `[1]([0])` of `Θ_2`, the free `1`-cell. -/
abbrev arrow : thetaCat 2 := (single ⦋0⦌ : SimplexWreath SimplexCategory)

/-- The object `[1]([1])` of `Θ_2`, the free `2`-cell. -/
abbrev globe : thetaCat 2 := (single ⦋1⦌ : SimplexWreath SimplexCategory)

/-- In `Θ_2` there are exactly two morphisms from `[1]([0])` to `[1]([1])` over the identity of
`[1]`, the two maps `[0] → [1]` of `Δ`: the source and the target of the free `2`-cell. With the
components reversed there would be one. -/
theorem card_hom_over_id_thetaCat_two :
    Nat.card {φ : arrow ⟶ globe // φ.base = OrderHom.id} = 2 := by
  let e : {φ : arrow ⟶ globe // φ.base = OrderHom.id} ≃ Fin 2 :=
    { toFun := fun φ ↦ (φ.1.fiber (0 : Fin 1) (0 : Fin 1) (by rw [φ.2]; exact Nat.le_refl 0)
        (by rw [φ.2]; exact Nat.zero_lt_one)).toOrderHom 0
      invFun := fun x ↦ ⟨singleHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ x), rfl⟩
      left_inv := fun φ ↦ by
        obtain ⟨f, hf⟩ := exists_eq_singleHom φ.1 φ.2
        refine Subtype.ext (Eq.trans ?_ hf.symm)
        have hf' : f = SimplexCategory.const ⦋0⦌ ⦋1⦌ (f.toOrderHom 0) :=
          SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun y ↦ by
            obtain rfl := Subsingleton.elim (α := Fin 1) y 0
            rfl))
        obtain ⟨φ, hφ⟩ := φ
        subst hf
        exact congrArg singleHom hf'.symm
      right_inv := fun x ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-! ### Points do not separate the morphisms of `Θ_2` -/

/-- A category is *well-pointed* when two parallel morphisms are equal as soon as they
agree after composition with every morphism out of a terminal object. -/
def WellPointed (C : Type) [Category.{0} C] : Prop :=
  ∀ ⦃X Y : C⦄ (f g : X ⟶ Y),
    (∀ (T : C) (p : T ⟶ X), Nonempty (IsTerminal T) → p ≫ f = p ≫ g) → f = g

/-- `Θ_1 = Δ` is well-pointed: a monotone map is determined by its values. -/
theorem wellPointed_thetaCat_one : WellPointed (thetaCat 1) := by
  intro X Y f g h
  change (X : SimplexCategory) ⟶ Y at f g
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ ?_))
  exact congrArg (fun φ : (⦋0⦌ : SimplexCategory) ⟶ Y ↦ φ.toOrderHom 0)
    (h ⦋0⦌ (SimplexCategory.const ⦋0⦌ X x) ⟨SimplexCategory.isTerminalZero⟩)

/-- `Θ_2` is not well-pointed: the two morphisms `[1]([0]) ⟶ [1]([1])` over the identity of `[1]`
agree on the two points of `[1]([0])`, and are distinct. So `Θ_2` is neither `Δ` nor `Δ ≀ Θ_0`:
its morphisms carry components in `Δ`. -/
theorem not_wellPointed_thetaCat_two : ¬ WellPointed (thetaCat 2) := fun h ↦ by
  have h1 := @h (single ⦋0⦌ : SimplexWreath SimplexCategory) (single ⦋1⦌)
    (singleHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) (singleHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    (fun T p hT ↦ hom_ext_of_len_eq_zero (len_eq_zero_of_isTerminal hT.some) _ _ rfl)
  exact absurd (congrArg (fun φ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ φ.toOrderHom 0)
    (singleHom_injective h1)) (by decide)

/-- `Θ_2` is not `Θ_1`. -/
theorem thetaCat_two_ne_thetaCat_one : thetaCat 2 ≠ thetaCat 1 := fun h ↦
  not_wellPointed_thetaCat_two (h ▸ wellPointed_thetaCat_one)

/-- `Θ_1` has two distinct parallel morphisms, the two points of the edge `[1]`: it is not the
category with one object and one morphism. -/
theorem exists_ne_hom_thetaCat_one : ∃ (X Y : thetaCat 1) (f g : X ⟶ Y), f ≠ g :=
  ⟨⦋0⦌, ⦋1⦌, SimplexCategory.const ⦋0⦌ ⦋1⦌ 0, SimplexCategory.const ⦋0⦌ ⦋1⦌ 1, fun h ↦
    absurd (congrArg (fun φ : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌ ↦ φ.toOrderHom 0) h) (by decide)⟩

/-- Over a constant map of `Δ` a morphism of `Δ ≀ C` has no components: no pair `(i, j)` has
`α (i - 1) < j ≤ α i`. So two morphisms over the same constant map are equal. -/
theorem hom_ext_of_base_const {C : Type u} [Category.{u} C] {X Y : SimplexWreath C}
    (φ ψ : X ⟶ Y) (h : φ.base = ψ.base) (hc : ∀ x y, φ.base x = φ.base y) : φ = ψ := by
  obtain ⟨b, f⟩ := φ
  obtain ⟨b', f'⟩ := ψ
  obtain rfl : b = b' := h
  refine congrArg (SimplexWreath.Hom.mk b)
    (funext fun i ↦ funext fun j ↦ funext fun h₁ ↦ funext fun h₂ ↦ ?_)
  have := congrArg Fin.val (hc i.castSucc i.succ)
  change (b i.castSucc : ℕ) = b i.succ at this
  omega

/-! ### The value at `n = 0` -/

/-- `Θ_0` is the category with one object and one morphism. -/
theorem thetaCat_zero : thetaCat 0 = Cat.of (Discrete PUnit) :=
  rfl

/-- The functor from `Δ ≀ 1` to `Δ` that sends `[k](c_1, …, c_k)` to `[k]`, for the
category `1` with one object and one morphism. -/
def forgetPUnit : SimplexWreath (Discrete PUnit) ⥤ SimplexCategory where
  obj X := ⦋X.len⦌
  map f := SimplexCategory.Hom.mk (SimplexWreath.Hom.base f)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The wreath product of `Δ` with the category with one object and one morphism is equivalent
to `Δ`, by the functor that forgets the labels. -/
theorem isEquivalence_forgetPUnit : forgetPUnit.IsEquivalence := by
  have h1 : forgetPUnit.Faithful := ⟨fun {X Y} f g h ↦ by
    obtain ⟨b, φ⟩ := f
    obtain ⟨b', φ'⟩ := g
    obtain rfl : b = b' := congrArg SimplexCategory.Hom.toOrderHom h
    exact congrArg (SimplexWreath.Hom.mk b) (funext fun _ ↦ funext fun _ ↦ funext fun _ ↦
      funext fun _ ↦ Subsingleton.elim _ _)⟩
  have h2 : forgetPUnit.Full := ⟨fun {X Y} α ↦
    ⟨SimplexWreath.Hom.mk α.toOrderHom fun _ _ _ _ ↦ eqToHom (Subsingleton.elim _ _), rfl⟩⟩
  have h3 : forgetPUnit.EssSurj := ⟨fun n ↦ ⟨⟨n.len, fun _ ↦ ⟨⟨⟩⟩⟩, ⟨Iso.refl _⟩⟩⟩
  exact { }

/-- With the value of `Θ_0` the recursion holds for `n = 1` up to equivalence: `Δ ≀ Θ_0` is
equivalent to `Θ_1`. -/
theorem nonempty_equivalence_thetaCat_one :
    Nonempty (SimplexWreath (thetaCat 0) ≌ thetaCat 1) :=
  have := isEquivalence_forgetPUnit
  ⟨forgetPUnit.asEquivalence⟩

/-! ### Link with the opposite-wreath construction `CategoryTheory.Theta` -/

/-- The functor `[m] ↦ [m](∗)` from `Δ` to the category `CategoryTheory.Theta 1` (the opposite of
the wreath product of `Δᵒᵖ` with the terminal category, formed over based finite sets) is an
equivalence. -/
theorem isEquivalence_horizontal_zero : (Theta.horizontal 0).IsEquivalence := by
  have hs (X Y : thetaOp 0) : Subsingleton (X ⟶ Y) :=
    Discrete.instSubsingletonDiscreteHom (α := PUnit) X Y
  have h1 : (Theta.horizontal 0).Faithful := ⟨fun {X Y} f g h ↦
    Quiver.Hom.op_inj (congrArg (fun φ ↦ (Theta.toWreathHom φ).base) h)⟩
  have h2 : (Theta.horizontal 0).Full := ⟨fun {X Y} φ ↦
    ⟨(Theta.toWreathHom φ).base.unop, Quiver.Hom.unop_inj
      (Wreath.Hom.ext' rfl fun _ _ _ _ ↦ (hs _ _).elim _ _)⟩⟩
  have h3 : (Theta.horizontal 0).EssSurj := ⟨fun T ↦ ⟨T.unop.base.unop, ⟨eqToIso (by
    obtain ⟨⟨b, c⟩⟩ := T
    exact congrArg (fun c ↦ op (Wreath.mk b c))
      (funext fun _ ↦ Subsingleton.elim (α := Discrete PUnit) _ _))⟩⟩⟩
  exact { }

/-- For `n = 1` the category `Θ_1 = Δ` is equivalent to `CategoryTheory.Theta 1`. -/
theorem nonempty_equivalence_theta_one : Nonempty (thetaCat 1 ≌ Theta 1) :=
  have := isEquivalence_horizontal_zero
  ⟨(Theta.horizontal 0).asEquivalence⟩

/-- For `n = 0` the category `Θ_0` is equivalent to `CategoryTheory.Theta 0`. -/
theorem nonempty_equivalence_theta_zero : Nonempty (thetaCat 0 ≌ Theta 0) :=
  ⟨(Discrete.opposite PUnit).symm⟩

end CategoryTheory.thetaCat.Tests
