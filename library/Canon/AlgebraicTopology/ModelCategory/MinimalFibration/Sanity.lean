import Canon.AlgebraicTopology.ModelCategory.MinimalFibration
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes

namespace MinimalFibrationSanity

universe v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite HomotopicalAlgebra
  Simplicial

/-- Maps that are different at every point agree only on the empty type. -/
theorem isInitial_of_ne {L : Type} {a b : L} (h : a ≠ b) (T : Type)
    (hT : toUnit T ≫ (↾fun _ ↦ a : 𝟙_ Type ⟶ L) = toUnit T ≫ ↾fun _ ↦ b) :
    Nonempty (IsInitial T) :=
  have : IsEmpty T := ⟨fun t ↦ h (ConcreteCategory.congr_hom hT t)⟩
  ⟨IsInitial.ofUniqueHom (fun _ ↦ ↾fun t ↦ isEmptyElim t)
    fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun t ↦ isEmptyElim t⟩

/-- The cylinder `Bool × −` on types, with ends `false` and `true`: Cisinski's example of §5.1.1
(product with an interval, here the two-point subobject classifier of sets), over `A = 1`. -/
def boolCyl : FunctorialCylinder Type :=
  .ofInterval Bool (↾fun _ ↦ false) (↾fun _ ↦ true) (isInitial_of_ne Bool.false_ne_true)

/-- The cylinder `Fin 3 × −` on types, with ends `0` and `2` and an interior point `1`. -/
def fin3Cyl : FunctorialCylinder Type :=
  .ofInterval (Fin 3) (↾fun _ ↦ 0) (↾fun _ ↦ 2) (isInitial_of_ne (by decide))

/-- The two ends of a cylinder are different, except on an initial object. So `X` itself, with both
ends equal, is no cylinder on `X`. -/
theorem isInitial_of_ends_eq {C : Type u} [Category.{v} C] (I : FunctorialCylinder C) {X : C}
    (h : I.ι₀.app X = I.ι₁.app X) : Nonempty (IsInitial X) :=
  I.disjoint (𝟙 X) (𝟙 X) (congrArg (𝟙 X ≫ ·) h)

/-- A presheaf without sections is initial. -/
theorem isInitial_of_isEmpty {A : Type u} [Category.{v} A] {T : Aᵒᵖ ⥤ Type v}
    (hT : ∀ n, IsEmpty (T.obj n)) : Nonempty (IsInitial T) :=
  ⟨IsInitial.ofUniqueHom
    (fun X ↦ { app := fun n ↦ ↾fun t ↦ (hT n).elim t
               naturality := fun n _ _ ↦ ConcreteCategory.hom_ext _ _ fun t ↦ (hT n).elim t })
    fun X f ↦ by ext n t; exact (hT _).elim t⟩

/-- Two monomorphisms of presheaves with the same source make up a monomorphism of the coproduct if
and only if maps into them that agree come from an initial presheaf. So the ends of a cylinder on a
presheaf `X` make up a monomorphism `X ⨿ X ⟶ I ⊗ X`. -/
theorem mono_desc_iff {A : Type u} [Category.{v} A] {X Z : Aᵒᵖ ⥤ Type v} (i j : X ⟶ Z) [Mono i]
    [Mono j] : Mono (coprod.desc i j) ↔
      ∀ (T : Aᵒᵖ ⥤ Type v) (f g : T ⟶ X), f ≫ i = g ≫ j → Nonempty (IsInitial T) := by
  have e : coprod.desc i j =
      (FunctorToTypes.binaryCoproductIso X X).hom ≫ FunctorToTypes.coprod.desc i j := by
    ext1
    · rw [coprod.inl_desc, ← Category.assoc, FunctorToTypes.inl_comp_binaryCoproductIso_hom]
      rfl
    · rw [coprod.inr_desc, ← Category.assoc, FunctorToTypes.inr_comp_binaryCoproductIso_hom]
      rfl
  have hi n := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app i).1 inferInstance n)
  have hj n := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app j).1 inferInstance n)
  rw [e, mono_comp_iff_of_isIso, NatTrans.mono_iff_mono_app]
  simp only [mono_iff_injective]
  constructor
  · intro h T f g hfg
    refine isInitial_of_isEmpty fun n ↦ ⟨fun t ↦ ?_⟩
    exact Sum.inl_ne_inr (@h n (.inl (f.app n t)) (.inr (g.app n t))
      (ConcreteCategory.congr_hom (NatTrans.congr_app hfg n) t))
  · intro h n
    refine (hi n).sumElim (hj n) fun x y hxy ↦ ?_
    obtain ⟨hT⟩ := h (yoneda.obj n.unop) (yonedaEquiv.symm x) (yonedaEquiv.symm y)
      (yonedaEquiv.injective (by
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          hxy]))
    exact ((hT.to ((Functor.const _).obj PEmpty)).app n (𝟙 _)).elim

/-- The boundary `∅ ⟶ 1` of a point. -/
def pointCell : (Empty : Type) ⟶ Unit := ↾fun e ↦ e.elim

/-- A homotopy `Fin 3 × 1 ⟶ Bool` equal to `false` at both ends and `true` in the middle. -/
def bump : fin3Cyl.cyl.obj Unit ⟶ Bool := ↾fun p : Fin 3 × Unit ↦ decide (p.1 = 1)

/-- In `Δ`, a simplex `f : [m] ⟶ [n]` lies in `∂[n]` iff it is not surjective (Mathlib's `∂Δⁿ`).
Catalogue: ht-not-a-the-boundary-of-a-representable-presheaf. -/
theorem mem_representableBoundary_iff {m n : SimplexCategory} (f : m ⟶ n) :
    f ∈ (representableBoundary n).obj (op m) ↔ ¬ Function.Surjective f.toOrderHom := by
  change ¬ IsSplitEpi f ↔ _
  rw [← SimplexCategory.epi_iff_surjective]
  exact not_congr ⟨fun h ↦ by have := h; infer_instance,
    fun h ↦ by have := h; exact isSplitEpi_of_epi f⟩

/-- `∂[0]` is empty: every map `[m] ⟶ [0]` is a split epimorphism.
Catalogue: ht-not-a-the-boundary-of-a-representable-presheaf. -/
theorem representableBoundary_zero (m : SimplexCategory) :
    (representableBoundary ⦋0⦌).obj (op m) = ∅ := by
  ext f
  refine ⟨fun hf ↦ hf ?_, fun h ↦ by simp only [yoneda_obj_obj, Set.mem_empty_iff_false] at h⟩
  have hs : Function.Surjective (f : m ⟶ ⦋0⦌).toOrderHom := fun x ↦ ⟨0, Fin.ext (by
    have h1 := x.isLt
    have h2 := ((f : m ⟶ ⦋0⦌).toOrderHom 0).isLt
    simp only [SimplexCategory.len_mk] at h1 h2
    omega)⟩
  have : Epi (f : m ⟶ ⦋0⦌) := SimplexCategory.epi_iff_surjective.2 hs
  exact isSplitEpi_of_epi _

/-- In the poset `0 < 1`, the epimorphism `0 ⟶ 1` is not split, so it lies in `∂1`.
Catalogue: ht-not-a-the-boundary-of-a-representable-presheaf. -/
theorem homOfLE_mem_representableBoundary :
    (homOfLE (by decide) : (0 : Fin 2) ⟶ 1) ∈ (representableBoundary (1 : Fin 2)).obj (op 0) := by
  rintro ⟨⟨s⟩⟩
  exact absurd (leOfHom s.section_) (by decide)

/-- For `Bool × −`, `h₀ = h(false, −)` and `h₁ = h(true, −)`.
Catalogue: ht-not-h-the-two-ends-of-a-homotopy. -/
theorem boolCyl_homotopyEnd {X Y : Type} (h : Bool × X ⟶ Y) (x : X) :
    boolCyl.homotopyEnd 0 h x = h (false, x) ∧ boolCyl.homotopyEnd 1 h x = h (true, x) :=
  ⟨rfl, rfl⟩

/-- Both ends of the constant homotopy `σ ≫ f` are `f`.
Catalogue: ht-not-h-the-two-ends-of-a-homotopy. -/
theorem homotopyEnd_const {C : Type u} [Category.{v} C] (I : FunctorialCylinder C) (ε : Fin 2)
    {X Y : C} (f : X ⟶ Y) : I.homotopyEnd ε (I.σ.app X ≫ f) = f := by
  fin_cases ε
  · simpa only [FunctorialCylinder.homotopyEnd, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.zero_eta,
      Fin.isValue, Matrix.cons_val_zero, Functor.id_obj, NatTrans.comp_app, Category.assoc,
      NatTrans.id_app, Category.id_comp] using NatTrans.congr_app I.ι₀_σ X =≫ f
  · simpa only [FunctorialCylinder.homotopyEnd, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.mk_one,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, Functor.id_obj, NatTrans.comp_app,
      Category.assoc, NatTrans.id_app, Category.id_comp] using NatTrans.congr_app I.ι₁_σ X =≫ f

/-- The ends of a homotopy over `Y` are the ends of the underlying homotopy.
Catalogue: ht-not-h-the-two-ends-of-a-homotopy. -/
theorem over_homotopyEnd_left {C : Type u} [Category.{v} C] (I : FunctorialCylinder C) (Y : C)
    (ε : Fin 2) {X Z : Over Y} (h : (I.over Y).cyl.obj X ⟶ Z) :
    ((I.over Y).homotopyEnd ε h).left = I.homotopyEnd ε h.left := by
  fin_cases ε <;> rfl

/-- A homotopy `Fin 3 × 1 ⟶ Bool` agreeing at the two ends but moving in the middle is not
constant.
Catalogue: ht-def-homotopy-constant-on-a-subobject. -/
theorem not_isConstantOn_bump : ¬ fin3Cyl.IsConstantOn bump (𝟙 Unit) := by
  intro H
  have h := congrArg (fun g : fin3Cyl.cyl.obj Unit ⟶ Bool ↦ g ((1 : Fin 3), ())) H
  change true = false at h
  exact Bool.noConfusion h

/-- The constant homotopy `σ ≫ f` is constant on every `i : S ⟶ X`.
Catalogue: ht-def-homotopy-constant-on-a-subobject. -/
theorem isConstantOn_const {C : Type u} [Category.{v} C] (I : FunctorialCylinder C) {S X Y : C}
    (i : S ⟶ X) (f : X ⟶ Y) : I.IsConstantOn (I.σ.app X ≫ f) i := by
  rw [FunctorialCylinder.IsConstantOn, homotopyEnd_const, ← Category.assoc, I.σ.naturality]
  simp only [Functor.id_obj, Functor.id_map, Category.assoc]

/-- For `Bool × −`, maps are `∂`-equivalent exactly when they agree on the boundary.
Catalogue: ht-def-equivalent-sections. -/
theorem equivalentRel_boolCyl_iff {K L X : Type} (i : K ⟶ L) (x y : L ⟶ X) :
    boolCyl.EquivalentRel i x y ↔ i ≫ x = i ≫ y := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ↾fun p : Bool × L ↦ bif p.1 then y p.2 else x p.2, ?_,
    ConcreteCategory.hom_ext _ _ fun _ ↦ rfl, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩⟩
  refine ConcreteCategory.hom_ext _ _ fun p : Bool × K ↦ ?_
  obtain ⟨_ | _, k⟩ := p
  exacts [rfl, (ConcreteCategory.congr_hom h k).symm]

/-- For `Bool × −`, the two points of `Bool` are `∂`-equivalent relative to `∅ ⟶ 1`.
Catalogue: ht-def-equivalent-sections. -/
theorem equivalentRel_boolCyl :
    boolCyl.EquivalentRel pointCell (↾fun _ ↦ false : Unit ⟶ Bool) (↾fun _ ↦ true) :=
  ⟨ConcreteCategory.hom_ext _ _ fun e ↦ e.elim, ↾fun p : Bool × Unit ↦ p.1,
    ConcreteCategory.hom_ext _ _ fun p ↦ p.2.elim,
    ConcreteCategory.hom_ext _ _ fun _ ↦ rfl, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩

/-- `∂`-equivalence of sections of a presheaf is reflexive, for every cylinder.
Catalogue: ht-def-equivalent-sections. -/
theorem equivalentSections_refl {A : Type u} [Category.{v} A]
    (I : FunctorialCylinder (Aᵒᵖ ⥤ Type v)) {X : Aᵒᵖ ⥤ Type v} {a : A}
    (x : yoneda.obj a ⟶ X) : EquivalentSections I x x :=
  ⟨rfl, I.σ.app _ ≫ x, isConstantOn_const I _ x, homotopyEnd_const I 0 x,
    homotopyEnd_const I 1 x⟩

/-- The terminal presheaf is a minimal complex, for any model structure and cylinder.
Catalogue: ht-def-minimal-complex. -/
theorem isMinimalComplex_terminal {A : Type u} [Category.{v} A] [ModelCategory (Aᵒᵖ ⥤ Type v)]
    (I : FunctorialCylinder (Aᵒᵖ ⥤ Type v)) : IsMinimalComplex I (⊤_ (Aᵒᵖ ⥤ Type v)) := by
  refine ⟨⟨?_⟩, fun _ _ _ _ ↦ terminal.hom_ext _ _⟩
  rw [show terminal.from (⊤_ (Aᵒᵖ ⥤ Type v)) = 𝟙 _ from terminal.hom_ext _ _,
    ← MorphismProperty.rlp_eq_of_wfs (trivialCofibrations _) (fibrations _)]
  exact MorphismProperty.id_mem _ _

/-- With no fibrations, even the terminal presheaf is not a minimal complex: fibrancy is part
of minimality.
Catalogue: ht-def-minimal-complex. -/
theorem not_isMinimalComplex_terminal_of_no_fibrations {A : Type u} [Category.{v} A]
    (I : FunctorialCylinder (Aᵒᵖ ⥤ Type v)) :
    letI : CategoryWithFibrations (Aᵒᵖ ⥤ Type v) := ⟨fun _ _ _ ↦ False⟩
    ¬ IsMinimalComplex I (⊤_ (Aᵒᵖ ⥤ Type v)) :=
  fun h ↦ h.1.mem

/-- For `Bool × −`, `Bool` is not minimal for the point cell: its two points are equivalent.
Catalogue: ht-def-minimal-complex. -/
theorem not_isMinimal_bool : ¬ boolCyl.IsMinimal (fun _ : Unit ↦ Arrow.mk pointCell) Bool := by
  intro H
  have h := ConcreteCategory.congr_hom (H () _ _ equivalentRel_boolCyl) ()
  simp only [Arrow.mk_right, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, Bool.false_eq_true] at h

/-- With cofibrations and fibrations all maps and weak equivalences the isomorphisms, the
cofibration `∂[0] ⟶ [0]` from the (minimal) empty presheaf is not a minimal model.
Catalogue: ht-def-minimal-model. -/
theorem not_isMinimalModel_boundary_zero (I : FunctorialCylinder (SimplexCategoryᵒᵖ ⥤ Type)) :
    letI : CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ Type) := ⟨⊤⟩
    letI : CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ Type) :=
      ⟨MorphismProperty.isomorphisms _⟩
    letI : CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ Type) := ⟨⊤⟩
    ¬ IsMinimalModel I (representableBoundary (⦋0⦌ : SimplexCategory)).ι := by
  rintro ⟨⟨-, hw⟩, -⟩
  have : IsIso (representableBoundary (⦋0⦌ : SimplexCategory)).ι := hw
  obtain ⟨z, hz⟩ := (inv (representableBoundary (⦋0⦌ : SimplexCategory)).ι).app (op ⦋0⦌)
    (𝟙 (⦋0⦌ : SimplexCategory))
  rw [representableBoundary_zero] at hz
  simp only [yoneda_obj_obj, Set.mem_empty_iff_false] at hz

/-- With cofibrations, weak equivalences and fibrations all maps, `∂[0] ⟶ [0]` is a minimal
model: `∂[0]` is fibrant and has no sections, so its minimality is vacuous.
Catalogue: ht-def-minimal-model. -/
theorem isMinimalModel_boundary_zero [CategoryWithCofibrations (SimplexCategoryᵒᵖ ⥤ Type)]
    [CategoryWithWeakEquivalences (SimplexCategoryᵒᵖ ⥤ Type)]
    [CategoryWithFibrations (SimplexCategoryᵒᵖ ⥤ Type)]
    (hc : cofibrations (SimplexCategoryᵒᵖ ⥤ Type) = ⊤)
    (hw : weakEquivalences (SimplexCategoryᵒᵖ ⥤ Type) = ⊤)
    (hf : fibrations (SimplexCategoryᵒᵖ ⥤ Type) = ⊤)
    (I : FunctorialCylinder (SimplexCategoryᵒᵖ ⥤ Type)) :
    IsMinimalModel I (representableBoundary (⦋0⦌ : SimplexCategory)).ι := by
  refine ⟨⟨hc ▸ trivial, hw ▸ trivial⟩, ⟨hf ▸ trivial⟩, fun _ x _ _ ↦ ?_⟩
  ext ⟨m⟩ z
  exact (Set.eq_empty_iff_forall_notMem.1 (representableBoundary_zero m) _
    (x.app (op m) z).2).elim

/-- The class of all fibrant objects is admissible, in a model category whose cofibrations are
the monomorphisms.
Catalogue: ht-def-admissible-class-of-fibrant-presheaves. -/
theorem isAdmissible_isFibrant {C : Type u} [Category.{v} C] [ModelCategory C] [HasTerminal C]
    (hcof : cofibrations C = MorphismProperty.monomorphisms C) :
    ObjectProperty.IsAdmissible (fun X : C ↦ IsFibrant X) := by
  refine ⟨fun _ h ↦ h, fun X Y p hp hX ↦ ?_, fun X Y p hp hY ↦ ?_⟩
  · obtain ⟨⟨s⟩⟩ := hp
    obtain ⟨hX⟩ := hX
    exact ⟨MorphismProperty.of_retract (P := fibrations C)
      { i := Arrow.homMk s.section_ (𝟙 _) (terminal.hom_ext _ _)
        r := Arrow.homMk p (𝟙 _) (terminal.hom_ext _ _)
        retract := by
          ext <;> simp only [Arrow.mk_left, Arrow.mk_right, Arrow.comp_left, Arrow.comp_right,
            Arrow.homMk_left, Arrow.homMk_right, SplitEpi.id, Category.comp_id, Arrow.id_left,
            Arrow.id_right] } hX⟩
  · obtain ⟨hY⟩ := hY
    refine ⟨?_⟩
    rw [← MorphismProperty.rlp_eq_of_wfs (trivialCofibrations C) (fibrations C)] at hY ⊢
    rw [show terminal.from X = p ≫ terminal.from Y from terminal.hom_ext _ _]
    exact MorphismProperty.comp_mem _ _ _ (fun _ _ i hi ↦ hp i (hcof ▸ hi.1)) hY

/-- The nontrivial types are not an admissible class (all maps fibrations): `Bool ⟶ 1` has a
section but `1` is trivial.
Catalogue: ht-def-admissible-class-of-fibrant-presheaves. -/
theorem not_isAdmissible_nontrivial :
    letI : CategoryWithFibrations Type := ⟨⊤⟩
    ¬ ObjectProperty.IsAdmissible (fun X : Type ↦ Nontrivial X) := by
  intro h
  obtain ⟨a, b, hab⟩ := (h.2.1 (↾fun _ : Bool ↦ ())
    ⟨⟨⟨↾fun _ ↦ true, ConcreteCategory.hom_ext _ _ fun _ ↦ rfl⟩⟩⟩ inferInstance).exists_pair_ne
  exact hab rfl

/-- A fibration that is a monomorphism is minimal: sections over `Y` are determined by `Y`.
Catalogue: ht-def-minimal-fibration. -/
theorem isMinimalFibration_of_mono {A : Type u} [Category.{v} A]
    [CategoryWithFibrations (Aᵒᵖ ⥤ Type v)] (I : FunctorialCylinder (Aᵒᵖ ⥤ Type v))
    {X Y : Aᵒᵖ ⥤ Type v} (p : X ⟶ Y) [Mono p] (hp : IsFibrant (Over.mk p)) :
    IsMinimalFibration I p :=
  ⟨hp, fun _ x y _ ↦ Over.OverMorphism.ext ((cancel_mono p).1 ((Over.w x).trans (Over.w y).symm))⟩

/-- Over the point (`A = 1`), `Bool → 1` with the cylinder `Bool × −` (ends `e₀` and `e₁`) and every
map a fibration is not minimal: the sections through `e₀` and `e₁` are joined by the homotopy
`fst` over the point, constant on `∂⋆ = ∅`.
Catalogue: ht-def-minimal-fibration. -/
theorem not_isMinimalFibration_constBool
    (e₀ e₁ : 𝟙_ ((Discrete PUnit.{1})ᵒᵖ ⥤ Type) ⟶ (Functor.const _).obj Bool)
    (h : ∀ T, toUnit T ≫ e₀ = toUnit T ≫ e₁ → Nonempty (IsInitial T)) :
    letI : CategoryWithFibrations ((Discrete PUnit.{1})ᵒᵖ ⥤ Type) := ⟨⊤⟩
    ¬ IsMinimalFibration (.ofInterval ((Functor.const _).obj Bool) e₀ e₁ h)
      (terminal.from ((Functor.const _).obj Bool)) := by
  rintro ⟨-, hmin⟩
  let a : Discrete PUnit.{1} := ⟨⟨⟩⟩
  have he : e₀ ≠ e₁ := fun he ↦ by
    obtain ⟨hT⟩ := h (𝟙_ _) (by rw [he])
    exact ((hT.to ((Functor.const _).obj Empty)).app (op a) PUnit.unit).elim
  let x₀ : yoneda.obj a ⟶ (Functor.const _).obj Bool := toUnit _ ≫ e₀
  let x₁ : yoneda.obj a ⟶ (Functor.const _).obj Bool := toUnit _ ≫ e₁
  have key := hmin ⟨a, terminal.from _⟩ (Over.homMk x₀ (terminal.hom_ext _ _))
    (Over.homMk x₁ (terminal.hom_ext _ _)) ⟨Over.OverMorphism.ext ?_,
      Over.homMk (fst _ _) (terminal.hom_ext _ _), ?_, ?_, ?_⟩
  · have hx := congrArg CommaMorphism.left key
    let sec : 𝟙_ ((Discrete PUnit.{1})ᵒᵖ ⥤ Type) ⟶ yoneda.obj a :=
      { app X := ↾fun _ ↦ ⟨⟨Subsingleton.elim _ _⟩⟩ }
    have hsec : sec ≫ toUnit _ = 𝟙 _ := toUnit_unique _ _
    apply he
    rw [← Category.id_comp e₀, ← Category.id_comp e₁, ← hsec, Category.assoc, Category.assoc]
    exact congrArg (sec ≫ ·) hx
  · ext ⟨⟨⟨⟩⟩⟩ z
    exact (z.2 ⟨⟨⟨⟨⟨Subsingleton.elim _ _⟩⟩, Subsingleton.elim _ _⟩⟩⟩).elim
  · apply Over.OverMorphism.ext
    ext ⟨⟨⟨⟩⟩⟩ z
    exact (((snd ((Functor.const _).obj Bool) (representableBoundary a).toFunctor).app _ z).2
      ⟨⟨⟨⟨⟨Subsingleton.elim _ _⟩⟩, Subsingleton.elim _ _⟩⟩⟩).elim
  · apply Over.OverMorphism.ext
    rw [over_homotopyEnd_left]
    exact lift_fst _ _
  · apply Over.OverMorphism.ext
    rw [over_homotopyEnd_left]
    exact lift_fst _ _

/-- An inner fibration that is a monomorphism is a minimal inner fibration.
Catalogue: ht-def-minimal-inner-fibration. -/
theorem isMinimalInnerFibration_of_mono {X Y : SSet.{u}} (p : X ⟶ Y) [Mono p]
    (hp : SSet.innerFibrations p) : SSet.IsMinimalInnerFibration p :=
  ⟨hp, fun _ x y _ ↦ Over.OverMorphism.ext ((cancel_mono p).1 ((Over.w x).trans (Over.w y).symm))⟩

/-- The identity of a simplicial set is a minimal inner fibration.
Catalogue: ht-def-minimal-inner-fibration. -/
theorem isMinimalInnerFibration_id (X : SSet.{u}) : SSet.IsMinimalInnerFibration (𝟙 X) :=
  isMinimalInnerFibration_of_mono _ (show SSet.innerHornInclusions.rlp (𝟙 X) from
    MorphismProperty.id_mem _ _)

/-- The nerve of the walking isomorphism is not minimal over the point: its vertices `x₀ ≠ x₁` are
`J`-homotopic over `Δ⁰` relative to `∂Δ⁰ = ∅`, through `J ⟶ coherentIso`.
Catalogue: ht-def-minimal-inner-fibration. -/
theorem not_isMinimalInnerFibration_coherentIso :
    ¬ SSet.IsMinimalInnerFibration (terminal.from SSet.coherentIso.{u}) := by
  rintro ⟨-, hmin⟩
  let x₀ : Δ[0] ⟶ SSet.coherentIso.{u} := SSet.yonedaEquiv.symm SSet.coherentIso.x₀
  let x₁ : Δ[0] ⟶ SSet.coherentIso.{u} := SSet.yonedaEquiv.symm SSet.coherentIso.x₁
  have key := hmin ⟨0, terminal.from _⟩ (Over.homMk x₀ (terminal.hom_ext _ _))
    (Over.homMk x₁ (terminal.hom_ext _ _)) ⟨Over.OverMorphism.ext SSet.boundary.hom_ext₀,
      Over.homMk (fst _ _ ≫ SSet.freeInversionInterval.toCoherentIso) (terminal.hom_ext _ _),
      ?_, ?_, ?_⟩
  · have hx := congrArg (fun f ↦ ((SSet.yonedaEquiv f.left).obj 0).as) key
    exact Bool.noConfusion (congrArg ULift.down hx)
  · apply Over.OverMorphism.ext
    ext n z
    obtain ⟨w, hw⟩ := (snd SSet.freeInversionInterval.{u} (SSet.boundary.{u} 0).toSSet).app _ z
    simp only [SSet.boundary_zero, Subfunctor.bot_obj, Set.bot_eq_empty,
      Set.mem_empty_iff_false] at hw
  · apply Over.OverMorphism.ext
    rw [over_homotopyEnd_left]
    change lift _ _ ≫ fst _ _ ≫ _ = _
    rw [lift_fst_assoc]
    simp only [Category.assoc, SSet.freeInversionInterval.edge_toCoherentIso]
    exact SSet.coherentIso.hom_ext_stdSimplex fun k ↦ by fin_cases k; rfl
  · apply Over.OverMorphism.ext
    rw [over_homotopyEnd_left]
    change lift _ _ ≫ fst _ _ ≫ _ = _
    rw [lift_fst_assoc]
    simp only [Category.assoc, SSet.freeInversionInterval.edge_toCoherentIso]
    exact SSet.coherentIso.hom_ext_stdSimplex fun k ↦ by fin_cases k; rfl

end MinimalFibrationSanity
