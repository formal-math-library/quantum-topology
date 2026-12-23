import Canon.AlgebraicTopology.Quasicategory.Cosmos.HomotopyTwoCategory
import Canon.AlgebraicTopology.Quasicategory.Comma

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  SimplicialCategory HomotopicalAlgebra

namespace SSet.HomotopyTwoCategorySanity

/-- `Δ⁰` has one simplex in each degree. -/
instance (m : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{u}).obj m) :=
  ⟨fun _ _ ↦ SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

theorem isIso_toEHomStdSimplexZero (B : SSet.{u}) : IsIso B.toEHomStdSimplexZero := by
  have (n : SimplexCategoryᵒᵖ) : IsIso (B.toEHomStdSimplexZero.app n) := by
    rw [isIso_iff_bijective]
    refine ⟨fun b b' h ↦ ?_, fun φ ↦ ⟨φ.app n (𝟙 n) (stdSimplex.const 0 0 n), ?_⟩⟩
    · have h' := ConcreteCategory.congr_hom
        (Functor.HomObj.congr_app h n (𝟙 n)) (stdSimplex.const 0 0 n)
      have h'' : B.map (𝟙 n) b = B.map (𝟙 n) b' := h'
      simpa only [CategoryTheory.Functor.map_id, id_apply] using h''
    · refine Functor.functorHom_ext fun m f ↦ ?_
      ext x
      have h' := ConcreteCategory.congr_hom (φ.naturality f (𝟙 n)) (stdSimplex.const 0 0 n)
      have h'' : φ.app m f ((Δ[0] : SSet.{u}).map f (stdSimplex.const 0 0 n)) =
          B.map f (φ.app n (𝟙 n) (stdSimplex.const 0 0 n)) := by
        simpa only [Functor.rightOp_obj, Fin.isValue, Functor.flip_obj_map, yoneda_map_app,
          Functor.flip_obj_obj, yoneda_obj_obj, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk,
          Category.id_comp, comp_apply] using h'
      rw [Subsingleton.elim x ((Δ[0] : SSet.{u}).map f (stdSimplex.const 0 0 n))]
      exact h''.symm
  exact NatIso.isIso_of_isIso_app _

/-- The isomorphisms of `SSet` as its class of isofibrations. -/
abbrev isoFibrations : CategoryWithFibrations SSet.{u} := ⟨MorphismProperty.isomorphisms SSet.{u}⟩

/-- Every map of `SSet` as an isofibration. -/
abbrev allFibrations : CategoryWithFibrations SSet.{0} := ⟨⊤⟩

/-- `Δ⁰` with the empty cone is a simplicially enriched (empty) product in `SSet`. -/
theorem isEnrichedLimit_asEmptyCone_stdSimplex_zero :
    IsEnrichedLimit (asEmptyCone (Δ[0] : SSet.{0})) where
  isLimit := ⟨(isLimitEquivIsTerminalOfIsEmpty _ _).symm SSet.stdSimplex.isTerminalObj₀⟩
  isLimit_eCoyoneda X := ⟨(isLimitEquivIsTerminalOfIsEmpty _ _).symm
    (IsTerminal.ofUniqueHom
      (fun K => (MonoidalClosed.curry (SSet.stdSimplex.isTerminalObj₀.from (X ⊗ K)) :
        K ⟶ (ihom X).obj Δ[0]))
      (fun K (_ : K ⟶ (ihom X).obj Δ[0]) =>
        MonoidalClosed.uncurry_injective (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)))⟩

/-- The constant simplicial functor `SSet ⟶ SSet` at `Δ[1]`, every functor space sent to
the identity vertex of `Fun(Δ[1], Δ[1])`. -/
noncomputable def constStdSimplexOne : EnrichedFunctor SSet.{0} SSet.{0} SSet.{0} where
  obj _ := Δ[1]
  map _ _ := toUnit _ ≫ eId SSet.{0} (Δ[1] : SSet.{0})
  map_id X := by
    rw [← Category.assoc, toUnit_unique (eId SSet.{0} X ≫ toUnit _) (𝟙 _), Category.id_comp]
  map_comp X Y Z := by
    ext k a
    apply Functor.functorHom_ext
    intro d f
    ext x
    rfl

/-- The empty simplicial category. -/
def EmptyCat : Type := Discrete PEmpty.{1}

instance : Category.{0} EmptyCat := inferInstanceAs (Category (Discrete PEmpty.{1}))

/-- `EmptyCat` has no objects. -/
theorem EmptyCat.false (X : EmptyCat) : False := PEmpty.elim (Discrete.as X)

instance : EnrichedCategory SSet.{0} EmptyCat where
  Hom X _ := (EmptyCat.false X).elim
  id X := (EmptyCat.false X).elim
  comp X := (EmptyCat.false X).elim
  id_comp X := (EmptyCat.false X).elim
  comp_id X := (EmptyCat.false X).elim
  assoc X := (EmptyCat.false X).elim

instance : SimplicialCategory EmptyCat where
  homEquiv {X} := (EmptyCat.false X).elim
  homEquiv_id X := (EmptyCat.false X).elim
  homEquiv_comp {X} := (EmptyCat.false X).elim

instance : CategoryWithFibrations EmptyCat := ⟨⊤⟩

/-- The simplicial functor out of the empty simplicial category into `SSet`. -/
def fromEmptyCat : EnrichedFunctor SSet.{0} EmptyCat SSet.{0} where
  obj X := (EmptyCat.false X).elim
  map X := (EmptyCat.false X).elim
  map_id X := (EmptyCat.false X).elim
  map_comp X := (EmptyCat.false X).elim

end SSet.HomotopyTwoCategorySanity

open SSet.HomotopyTwoCategorySanity

namespace CategoryTheory.SimplicialCategory

/-- For quasi-categories, `hK` is Mathlib's homotopy 2-category `SSet.QCat.bicategory`. -/
theorem homotopyTwoCategory_qcat_eq :
    HomotopyTwoCategory.bicategory SSet.QCat.{u} = SSet.QCat.bicategory := rfl

/-- The 2-cells `f ⟶ g` of `hK` are the morphisms of `h Fun(A, B)` between the vertices `f`, `g`. -/
theorem homotopyTwoCategory_twoCell_equiv {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {a b : HomotopyTwoCategory C} (f g : a ⟶ b) :
    Nonempty ((f ⟶ g) ≃ ((SSet.hoFunctor.obj.equiv (sHom (C := C) a b)).symm
      (homEquiv' (C := C) a b f) ⟶ (SSet.hoFunctor.obj.equiv (sHom (C := C) a b)).symm
        (homEquiv' (C := C) a b g))) :=
  ⟨⟨CatEnrichedOrdinary.Hom.base (C := HomotopyTwoCategory C),
    CatEnrichedOrdinary.Hom.mk (C := HomotopyTwoCategory C), fun _ ↦ rfl, fun _ ↦ rfl⟩⟩

open scoped SSet.modelCategoryQuillen in
/-- When the isofibrations of `SSet` are the Kan fibrations, the 1-cell `X ⟶ 1` of `hSSet` out of
a Kan complex `X` is an isofibration. -/
theorem isIsofibration_terminal_from_of_kanComplex (X : SSet.{u}) [SSet.KanComplex X] :
    HomotopyTwoCategory.IsIsofibration (C := SSet.{u}) (a := X) (b := ⊤_ SSet.{u})
      (terminal.from X) :=
  (inferInstance : SSet.KanComplex X)

/-- When the isofibrations of `SSet` are its isomorphisms, `Δ¹ ⟶ Δ⁰` is not an isofibration of
`hSSet`, though every 1-cell has the lifting property against the identity. -/
theorem not_isIsofibration_stdSimplex_σ :
    letI := isoFibrations.{u}
    ¬ HomotopyTwoCategory.IsIsofibration (C := SSet.{u}) (a := Δ[1]) (b := Δ[0])
      (SSet.stdSimplex.map (SimplexCategory.σ 0)) := by
  intro h
  have : IsIso (SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin 1))) := h.mem
  have : IsIso (SimplexCategory.σ (0 : Fin 1)) := isIso_of_fully_faithful SSet.stdSimplex.{u} _
  exact Nat.not_succ_le_zero 0 (SimplexCategory.len_le_of_mono (SimplexCategory.σ (0 : Fin 1)))

/-- For the nerve of a category `D`, `h(nerve D) = h Fun(Δ⁰, nerve D)` is equivalent to
`D`. -/
theorem homotopyCategory_nerve (D : Type u) [Category.{u} D] :
    Nonempty (homotopyCategory (C := SSet.{u}) SSet.stdSimplex.isTerminalObj₀ (nerve D) ≌ D) := by
  have := isIso_toEHomStdSimplexZero (nerve D)
  exact ⟨Cat.equivOfIso (SSet.hoFunctor.mapIso (asIso (nerve D).toEHomStdSimplexZero).symm ≪≫
    nerveFunctorCompHoFunctorIso.app (Cat.of D))⟩

/-- The objects of `hA` are the elements `1 ⟶ A`. -/
theorem homotopyCategory_equiv_element {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {one : C} (h : IsTerminal one) (A : C) : Nonempty (homotopyCategory h A ≃ Element h A) :=
  ⟨(SSet.hoFunctor.obj.equiv (sHom one A)).trans (homEquiv' one A).symm⟩

/-- The elements of the nerve of `D` are the objects of `D`. -/
theorem element_nerve_equiv (D : Type u) [Category.{u} D] :
    Nonempty (Element (C := SSet.{u}) SSet.stdSimplex.isTerminalObj₀ (nerve D) ≃ D) :=
  ⟨SSet.yonedaEquiv.trans CategoryTheory.nerveEquiv⟩

/-- The terminal ∞-category has exactly one element. -/
theorem element_terminal_unique {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {one : C} (h : IsTerminal one) : Nonempty (Unique (Element h one)) :=
  ⟨⟨⟨h.from one⟩, fun _ ↦ h.hom_ext _ _⟩⟩

/-- Diagrams of shape `J` in `A` are the `J`-shaped diagrams `J ⟶ Fun(1, A)` in the underlying
quasi-category of `A`, by the universal property of the cotensor `A^J`. -/
theorem diagram_equiv {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {one : C} (h : IsTerminal one) {J : SSet.{v}} {A : C} (T : Cotensor J A) :
    Nonempty (Diagram h T ≃ (J ⟶ sHom one A)) :=
  ⟨(eHomEquiv SSet.{v} (C := C) (X := one) (Y := T.obj)).trans <|
    (T.homIso one).homToEquiv.trans <|
      ((ihom.adjunction J).homEquiv _ _).symm.trans ((ρ_ J).homCongr (Iso.refl _))⟩

/-- Degenerate shape: there is exactly one diagram of empty (initial) shape. -/
theorem diagram_unique_of_isInitial {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {one : C} (h : IsTerminal one) {J : SSet.{v}} (hJ : IsInitial J) {A : C} (T : Cotensor J A) :
    Nonempty (Unique (Diagram h T)) := by
  have : Unique (J ⟶ sHom one A) := ⟨⟨hJ.to _⟩, fun _ ↦ hJ.hom_ext _ _⟩
  let e : Diagram h T ≃ (J ⟶ sHom one A) :=
    (eHomEquiv SSet.{v} (C := C) (X := one) (Y := T.obj)).trans <|
      (T.homIso one).homToEquiv.trans <|
        ((ihom.adjunction J).homEquiv _ _).symm.trans ((ρ_ J).homCongr (Iso.refl _))
  exact ⟨e.unique⟩

end CategoryTheory.SimplicialCategory

namespace CategoryTheory.EnrichedFunctor

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {D : Type w} [Category.{v} D] [SimplicialCategory D]

/-- The underlying functor of the identity simplicial functor fixes each 0-arrow. -/
theorem toFunctor_id_map {X Y : C} (f : X ⟶ Y) :
    (EnrichedFunctor.id SSet.{v} C).toFunctor.map f = f := by
  show (eHomEquiv SSet).symm (eHomEquiv SSet f ≫ 𝟙 _) = f
  rw [Category.comp_id, Equiv.symm_apply_apply]

/-- The underlying functor of the identity simplicial functor is the identity. -/
theorem toFunctor_id : (EnrichedFunctor.id SSet.{v} C).toFunctor = 𝟭 C :=
  Functor.hext (fun _ ↦ rfl) (fun _ _ f ↦ heq_of_eq (toFunctor_id_map f))

/-- Non-instance (the point of Non-Example 1.3.6): with every map of `SSet` an isofibration, the
constant simplicial functor at `Δ[1]` preserves isofibrations but is not cosmological, since it
carries the enriched empty product `Δ⁰` to `Δ[1]`, which is not terminal. -/
theorem not_isCosmological_constStdSimplexOne :
    letI := allFibrations
    (∀ {A B : SSet.{0}} (p : A ⟶ B), Fibration p →
      Fibration (constStdSimplexOne.toFunctor.map p)) ∧ ¬ constStdSimplexOne.IsCosmological := by
  let := allFibrations
  refine ⟨fun p _ ↦ (fibration_iff _).2 trivial, fun hF ↦ ?_⟩
  obtain ⟨h⟩ :=
    (hF.preserves_product PEmpty.{1} _ _ isEnrichedLimit_asEmptyCone_stdSimplex_zero).isLimit
  have hT : IsTerminal (Δ[1] : SSet.{0}) := (isLimitEquivIsTerminalOfIsEmpty _ _) h
  have h01 := SSet.stdSimplex.{0}.map_injective (hT.hom_ext
    (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)))
    (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))))
  have := congrArg (fun f : ⦋0⦌ ⟶ ⦋1⦌ ↦ f.toOrderHom 0) h01
  exact absurd this (by decide)

/-- The identity simplicial functor is cosmological. -/
theorem isCosmological_id [CategoryWithFibrations C] :
    (EnrichedFunctor.id SSet.{v} C).IsCosmological := by
  have h := toFunctor_id (C := C)
  refine ⟨fun p hp ↦ ?_, fun ι K c hc ↦ ?_, fun K _ c hc ↦ ?_, fun K _ c hc ↦ ?_,
    fun U A T X ↦ ?_⟩
  · rw [h]; exact hp
  · rw [h]; exact hc
  · rw [h]; exact hc
  · rw [h]; exact hc
  · simp only [EnrichedFunctor.id_map]
    exact T.isIso_comparison X

/-- An identity 0-arrow is an equivalence in the homotopy 2-category. -/
theorem isHoEquivalence_id {E : Type u} [Category.{v} E] [SimplicialCategory E] (x : E) :
    IsHoEquivalence (𝟙 x) :=
  ⟨𝟙 x, by rw [Category.comp_id]; exact Nonempty.intro (Iso.refl _),
    by rw [Category.comp_id]; exact Nonempty.intro (Iso.refl _)⟩

open scoped SSet.modelCategoryQuillen in
/-- Non-instance: the simplicial functor out of the empty simplicial category into `SSet` (with the
Kan fibrations) is vacuously cosmological but not a cosmological biequivalence: no object is
sent to one equivalent to `Δ⁰`. -/
theorem isCosmological_not_isCosmologicalBiequivalence_fromEmptyCat :
    fromEmptyCat.IsCosmological ∧ ¬ fromEmptyCat.IsCosmologicalBiequivalence := by
  refine ⟨⟨fun {A} _ _ ↦ (EmptyCat.false A).elim, fun _ _ c _ ↦ (EmptyCat.false c.pt).elim,
    fun _ _ c _ ↦ (EmptyCat.false c.pt).elim, fun _ _ c _ ↦ (EmptyCat.false c.pt).elim,
    fun _ A _ _ ↦ (EmptyCat.false A).elim⟩, fun h ↦ ?_⟩
  obtain ⟨a, -⟩ := h.2.1 Δ[0]
  exact EmptyCat.false a

/-- The identity simplicial functor is a cosmological biequivalence. -/
theorem isCosmologicalBiequivalence_id [CategoryWithFibrations C] :
    (EnrichedFunctor.id SSet.{v} C).IsCosmologicalBiequivalence :=
  ⟨isCosmological_id, fun b ↦ ⟨b, 𝟙 b, isHoEquivalence_id b⟩,
    fun A B ↦ isHoEquivalence_id (E := SSet.{v}) (sHom A B)⟩

end CategoryTheory.EnrichedFunctor
