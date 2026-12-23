import Canon.Lemmas.Quasicategory.FreeInversionEnds
import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.AlgebraicTopology.ModelCategory.Over
import Mathlib.CategoryTheory.Subfunctor.Basic

universe w v u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite HomotopicalAlgebra

namespace CategoryTheory

variable {A : Type u} [Category.{v} A]

/-- `∂a`, the maximal proper subobject of the representable presheaf `a`: the sections
`f : b ⟶ a` that are not split epimorphisms.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.1.1.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, §2.1.
Catalogue: ht-not-a-the-boundary-of-a-representable-presheaf. -/
def representableBoundary (a : A) : Subfunctor (yoneda.obj a) where
  obj _ := {f | ¬ IsSplitEpi f}
  map g f hf := by
    rintro ⟨⟨s⟩⟩
    exact hf ⟨⟨⟨s.section_ ≫ g.unop, by rw [Category.assoc]; exact s.id⟩⟩⟩

/-- A functorial cylinder `I ⊗ −` on `C`: ends `ι₀, ι₁ : X ⟶ I ⊗ X` (the inclusions of
`{0} ⊗ X`, `{1} ⊗ X`) and a projection `σ : I ⊗ X ⟶ X` with `ι_ε ≫ σ = 1`. The ends are disjoint:
maps into them that agree in `I ⊗ X` come from an initial object. For presheaves of sets this says
that `X ⨿ X ⟶ I ⊗ X` is a monomorphism, as Cisinski asks in Definitions 2.4.6 and 2.4.8.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.1.2.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024); Cisinski, Univalent
universes for elegant models of homotopy types, arXiv:1406.0058, §2.2.
Catalogue: ht-not-h-the-two-ends-of-a-homotopy. -/
structure FunctorialCylinder (C : Type u) [Category.{v} C] where
  /-- The cylinder functor `X ↦ I ⊗ X`. -/
  cyl : C ⥤ C
  /-- The end `{0} ⊗ X ⟶ I ⊗ X`. -/
  ι₀ : 𝟭 C ⟶ cyl
  /-- The end `{1} ⊗ X ⟶ I ⊗ X`. -/
  ι₁ : 𝟭 C ⟶ cyl
  /-- The projection `I ⊗ X ⟶ X`. -/
  σ : cyl ⟶ 𝟭 C
  ι₀_σ : ι₀ ≫ σ = 𝟙 _ := by cat_disch
  ι₁_σ : ι₁ ≫ σ = 𝟙 _ := by cat_disch
  /-- The two ends of `I ⊗ X` are disjoint. -/
  disjoint ⦃T X : C⦄ (f g : T ⟶ X) : f ≫ ι₀.app X = g ≫ ι₁.app X → Nonempty (IsInitial T)

namespace FunctorialCylinder

variable {C : Type u} [Category.{v} C] (I : FunctorialCylinder C)

/-- `h_ε : X ⟶ Y`, the restriction `{ε} ⊗ X ⟶ I ⊗ X ⟶ Y` of a homotopy `h` to the end `ε`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.1.2.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, §2.2.
Catalogue: ht-not-h-the-two-ends-of-a-homotopy. -/
def homotopyEnd (ε : Fin 2) {X Y : C} (h : I.cyl.obj X ⟶ Y) : X ⟶ Y :=
  (![I.ι₀, I.ι₁] ε).app X ≫ h

/-- The cylinder `L × −` of an interval `L` with disjoint end points `e₀, e₁ : 1 ⟶ L`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.1.1.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, §2.1.
Catalogue: ht-not-h-the-two-ends-of-a-homotopy. -/
def ofInterval [CartesianMonoidalCategory C] (L : C) (e₀ e₁ : 𝟙_ C ⟶ L)
    (h : ∀ T : C, toUnit T ≫ e₀ = toUnit T ≫ e₁ → Nonempty (IsInitial T)) :
    FunctorialCylinder C where
  cyl := tensorLeft L
  ι₀ := { app X := lift (toUnit X ≫ e₀) (𝟙 X) }
  ι₁ := { app X := lift (toUnit X ≫ e₁) (𝟙 X) }
  σ := { app X := snd L X }
  disjoint T X f g hfg := h T (by
    have h' := hfg =≫ fst L X
    dsimp only at h'
    simpa only [Category.assoc, lift_fst, comp_toUnit_assoc] using h')

/-- The cylinder induced on `C/Y`: `(X, p) ↦ (I ⊗ X, σ ≫ p)`, with the ends and the projection
of `I` over `Y`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.1.14.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058,
Definition 2.12.
Catalogue: ht-def-minimal-fibration. -/
def over (Y : C) : FunctorialCylinder (Over Y) where
  cyl :=
    { obj X := Over.mk (I.σ.app X.left ≫ X.hom)
      map f := Over.homMk (I.cyl.map f.left) (by
        dsimp; rw [← Category.assoc, I.σ.naturality]
        simp only [Functor.id_obj, Functor.id_map, Category.assoc, Over.w]) }
  ι₀ :=
    { app X := Over.homMk (I.ι₀.app X.left) (by
        simpa only [Functor.id_obj, Over.mk_left, Over.mk_hom, NatTrans.comp_app, Category.assoc,
          NatTrans.id_app, Category.id_comp] using NatTrans.congr_app I.ι₀_σ _ =≫ X.hom)
      naturality _ _ f := by
        ext
        simpa only [Functor.id_obj, Over.mk_left, Functor.id_map, Over.comp_left,
          Over.homMk_left] using I.ι₀.naturality f.left }
  ι₁ :=
    { app X := Over.homMk (I.ι₁.app X.left) (by
        simpa only [Functor.id_obj, Over.mk_left, Over.mk_hom, NatTrans.comp_app, Category.assoc,
          NatTrans.id_app, Category.id_comp] using NatTrans.congr_app I.ι₁_σ _ =≫ X.hom)
      naturality _ _ f := by
        ext
        simpa only [Functor.id_obj, Over.mk_left, Functor.id_map, Over.comp_left,
          Over.homMk_left] using I.ι₁.naturality f.left }
  σ := { app X := Over.homMk (I.σ.app X.left) }
  ι₀_σ := by
    ext X
    simpa only [Functor.id_obj, NatTrans.comp_app, Over.comp_left, Over.mk_left, Over.homMk_left,
      NatTrans.id_app, Over.id_left] using NatTrans.congr_app I.ι₀_σ X.left
  ι₁_σ := by
    ext X
    simpa only [Functor.id_obj, NatTrans.comp_app, Over.comp_left, Over.mk_left, Over.homMk_left,
      NatTrans.id_app, Over.id_left] using NatTrans.congr_app I.ι₁_σ X.left
  disjoint T X f g h :=
    (I.disjoint f.left g.left (congrArg CommaMorphism.left h)).map fun hT ↦
      IsInitial.ofUniqueHom (fun Z ↦ Over.homMk (hT.to Z.left) (hT.hom_ext _ _))
        fun _ _ ↦ Over.OverMorphism.ext (hT.hom_ext _ _)

/-- A homotopy `h : I ⊗ X ⟶ Y` is *constant on* `i : S ⟶ X` if `h|_{I ⊗ S}` is the projection
`I ⊗ S ⟶ S` followed by `h₀|_S`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, §5.1.2.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058, §2.2.
Catalogue: ht-def-homotopy-constant-on-a-subobject. -/
def IsConstantOn {S X Y : C} (h : I.cyl.obj X ⟶ Y) (i : S ⟶ X) : Prop :=
  I.cyl.map i ≫ h = I.σ.app S ≫ i ≫ I.homotopyEnd 0 h

/-- `x, y : L ⟶ X` are `∂`-equivalent relative to `i : K ⟶ L`: `i ≫ x = i ≫ y`, and some
homotopy `h : I ⊗ L ⟶ X` constant on `K` has `h₀ = x`, `h₁ = y`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.1.3.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058,
Definition 2.3; May, A Concise Course in Algebraic Topology.
Catalogue: ht-def-equivalent-sections. -/
def EquivalentRel {K L X : C} (i : K ⟶ L) (x y : L ⟶ X) : Prop :=
  i ≫ x = i ≫ y ∧
    ∃ h : I.cyl.obj L ⟶ X, I.IsConstantOn h i ∧ I.homotopyEnd 0 h = x ∧ I.homotopyEnd 1 h = y

/-- `S` is *minimal* for a family of boundary inclusions `∂c ⟶ c`: any two `∂`-equivalent maps
`c ⟶ S` are equal.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.1.3.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058,
Definition 2.3; May, A Concise Course in Algebraic Topology.
Catalogue: ht-def-minimal-complex. -/
def IsMinimal {ι : Type w} (cell : ι → Arrow C) (S : C) : Prop :=
  ∀ (c : ι) (x y : (cell c).right ⟶ S), I.EquivalentRel (cell c).hom x y → x = y

end FunctorialCylinder

/-- The cells of `C/Y` induced by boundary inclusions `∂c ⟶ c` of `C`: for `s : c ⟶ Y`, the
inclusion `(∂c, ∂c ⟶ c ⟶ Y) ⟶ (c, s)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.1.14.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058,
Definition 2.12.
Catalogue: ht-def-minimal-fibration. -/
def overCells {C : Type u} [Category.{v} C] {ι : Type w} (cell : ι → Arrow C) (Y : C) :
    (Σ c : ι, (cell c).right ⟶ Y) → Arrow (Over Y) :=
  fun c ↦ Arrow.mk (Over.homMk (cell c.1).hom (by simp only [Over.mk_left, Over.mk_hom]) :
    Over.mk ((cell c.1).hom ≫ c.2) ⟶ Over.mk c.2)

variable (I : FunctorialCylinder (Aᵒᵖ ⥤ Type v))

/-- Sections `x, y : a ⟶ X` are `∂`-equivalent, `x ∼ y`: `∂x = ∂y` and a homotopy
`h : I ⊗ a ⟶ X` constant on `∂a` has `h₀ = x`, `h₁ = y`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.1.3.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058,
Definition 2.3; Friedman, An elementary illustrated introduction to simplicial sets,
arXiv:0809.4221, Definition 9.2; Frigerio–Moraschini, Gromov's theory of multicomplexes,
arXiv:1808.07307, Definition 9.1.4.
Catalogue: ht-def-equivalent-sections. -/
def EquivalentSections {X : Aᵒᵖ ⥤ Type v} {a : A} (x y : yoneda.obj a ⟶ X) : Prop :=
  I.EquivalentRel (representableBoundary a).ι x y

/-- A *minimal complex*: a fibrant presheaf `S` whose `∂`-equivalent sections are equal.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.1.3.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058,
Definition 2.3; Friedman, An elementary illustrated introduction to simplicial sets,
arXiv:0809.4221, Definition 9.2; Frigerio–Moraschini, Gromov's theory of multicomplexes,
arXiv:1808.07307, Definition 9.1.4.
Catalogue: ht-def-minimal-complex. -/
def IsMinimalComplex [CategoryWithFibrations (Aᵒᵖ ⥤ Type v)] (S : Aᵒᵖ ⥤ Type v) : Prop :=
  IsFibrant S ∧ I.IsMinimal (fun a : A ↦ Arrow.mk (representableBoundary a).ι) S

/-- A *minimal model* of `X`: a trivial cofibration `S ⟶ X` with `S` a minimal complex.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.1.3.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058,
Definition 2.3; Friedman, An elementary illustrated introduction to simplicial sets,
arXiv:0809.4221, Definition 9.2; Frigerio–Moraschini, Gromov's theory of multicomplexes,
arXiv:1808.07307, Definition 9.1.4.
Catalogue: ht-def-minimal-model. -/
def IsMinimalModel [CategoryWithCofibrations (Aᵒᵖ ⥤ Type v)]
    [CategoryWithWeakEquivalences (Aᵒᵖ ⥤ Type v)] [CategoryWithFibrations (Aᵒᵖ ⥤ Type v)]
    {S X : Aᵒᵖ ⥤ Type v} (f : S ⟶ X) : Prop :=
  trivialCofibrations _ f ∧ IsMinimalComplex I S

/-- A *minimal fibration* `p : X ⟶ Y`: `p` is a minimal complex in `Â/Y ≃ (A/Y)^` with the
induced model structure and cylinder: `(X, p)` is fibrant and minimal for the cells `(a, s)`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.1.14.
See more: Cisinski, Univalent universes for elegant models of homotopy types, arXiv:1406.0058,
Definition 2.12; Lurie, Higher Topos Theory, arXiv:math/0608040, Definition 2.3.3.1; Warner, Topics
in Topology and Homotopy Theory, arXiv:2007.02467.
Catalogue: ht-def-minimal-fibration. -/
def IsMinimalFibration [CategoryWithFibrations (Aᵒᵖ ⥤ Type v)] {X Y : Aᵒᵖ ⥤ Type v}
    (p : X ⟶ Y) : Prop :=
  IsFibrant (Over.mk p) ∧ (I.over Y).IsMinimal
    (overCells (fun a : A ↦ Arrow.mk (representableBoundary a).ι) Y) (Over.mk p)

/-- A class `F` of fibrant objects is *admissible*: if `p : X ⟶ Y` has a section and `X ∈ F`
then `Y ∈ F`; if `p` is a trivial fibration (lifting against monomorphisms) and `Y ∈ F` then
`X ∈ F`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 5.1.12.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, April 2024); Lurie, Kerodon.
Catalogue: ht-def-admissible-class-of-fibrant-presheaves. -/
def ObjectProperty.IsAdmissible {C : Type u} [Category.{v} C] [CategoryWithFibrations C]
    [HasTerminal C] (F : ObjectProperty C) : Prop :=
  (∀ X, F X → IsFibrant X) ∧ (∀ ⦃X Y : C⦄ (p : X ⟶ Y), IsSplitEpi p → F X → F Y) ∧
    ∀ ⦃X Y : C⦄ (p : X ⟶ Y), (MorphismProperty.monomorphisms C).rlp p → F Y → F X

end CategoryTheory

namespace SSet

/-- The exact cylinder `J × −`, `J = Δ¹[f⁻¹]`, with ends the vertices `0` and `1` of `J`.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Remark 5.1.22.
See more: Nguyen, Covariant & Contravariant Homotopy Theories, arXiv:1908.06879, Remark 4.8.
Catalogue: ht-def-minimal-inner-fibration. -/
noncomputable def freeInversionInterval.cylinder : FunctorialCylinder SSet.{u} :=
  .ofInterval freeInversionInterval
    (stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 1 ≫ freeInversionInterval.edge)
    (stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ 0 ≫ freeInversionInterval.edge)
    fun _ ↦ freeInversionInterval.isInitial_of_ends_eq (toUnit _ ≫ stdSimplex.isTerminalObj₀.from _)

/-- A *minimal inner fibration* `p : X ⟶ Y`: an inner fibration such that simplices
`Δⁿ ⟶ X` over `Y` that are `J`-homotopic over `Y` relative to `∂Δⁿ` are equal.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Remark 5.1.22.
See more: Lurie, Higher Topos Theory (arXiv version numbering), arXiv:math/0608040, Definition
2.3.3.1; Verity, Weak complicial sets I, arXiv:math/0604414, Definition 114; Dugger–Spivak, Mapping
spaces in quasi-categories, arXiv:0911.0469.
Catalogue: ht-def-minimal-inner-fibration. -/
def IsMinimalInnerFibration {X Y : SSet.{u}} (p : X ⟶ Y) : Prop :=
  innerFibrations p ∧ (freeInversionInterval.cylinder.over Y).IsMinimal
    (overCells (fun n : ℕ ↦ Arrow.mk (boundary.{u} n).ι) Y) (Over.mk p)

end SSet
