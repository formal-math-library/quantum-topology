import Canon.AlgebraicTopology.Quasicategory.Stable.Morita
import Canon.AlgebraicTopology.KTheory.StableCategory.Spectral
import Canon.AlgebraicTopology.ModelCategory.CompactlyGenerated
import Canon.AlgebraicTopology.Quasicategory.TwoCategory

universe u w w₁ w₂

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial Opposite HomotopicalAlgebra

noncomputable section

namespace CategoryTheory.SimplicialCategory

/-- `X` is the ∞-category `N(A^fib)`: `A ⟶ L` is a DK-equivalence, `L` Kan-enriched, `X ≅ N(L)`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 4.4.
Catalogue: ht-def-stable-simplicial-spectral-category. -/
def IsUnderlyingInfinityCategory (A : Type (u + 1)) [EnrichedCategory SSet.{u + 1} A]
    (X : SSet.{u + 1}) : Prop :=
  ∃ (L : Type (u + 1)) (_ : Category.{u + 1} L) (_ : SimplicialCategory L)
    (F : EnrichedFunctor SSet.{u + 1} A L), (∀ x y : L, SSet.KanComplex (x ⟶[SSet.{u + 1}] y)) ∧
      F.IsDwyerKanEquivalence ∧ Nonempty (X ≅ SimplicialNerve L)

/-- A simplicial category is *stable*: the nerve of a fibrant replacement is a stable ∞-category.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 4.4.
Catalogue: ht-def-stable-simplicial-spectral-category. -/
def IsStable (A : Type (u + 1)) [EnrichedCategory SSet.{u + 1} A] : Prop :=
  ∃ X, IsUnderlyingInfinityCategory A X ∧ SSet.IsStableCategory X

/-- The map `N(F) : N(C) ⟶ N(D)` of simplicial nerves of a simplicial functor `F`,
postcomposition of the simplices `C[Δⁿ] ⟶ C` with `F`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 24 (§4.1).
Catalogue: ht-con-the-stable-envelope-functors-tri-perf. -/
def simplicialNerveMap {C D : Type (u + 1)} [Category.{u + 1} C] [SimplicialCategory C]
    [Category.{u + 1} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{u + 1} C D) :
    SimplicialNerve C ⟶ SimplicialNerve D where
  app _ := TypeCat.ofHom fun σ => σ.comp SSet.{u + 1} F
  naturality _ _ _ := rfl

end CategoryTheory.SimplicialCategory

namespace CategoryTheory.SpectralCategory

variable (V : Type (u + 2)) [Category.{u + 1} V] [MonoidalCategory V]

section Homotopy

variable [CategoryWithWeakEquivalences V]

/-- `Ho(V)(𝟙, -) : V ⥤ Type`, maps from the unit in the localization at weak equivalences.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 8.
Catalogue: ht-con-homotopy-category-of-a-spectral-stable-category. -/
abbrev unitHom : V ⥤ Type (u + 2) :=
  (weakEquivalences V).Q ⋙ coyoneda.obj (op ((weakEquivalences V).Q.obj (𝟙_ V)))

/-- A lax monoidal structure on `Ho(V)(𝟙, -)` with unit `𝟙 ∈ Ho(V)(𝟙, 𝟙)`; `μ` is the derived
smash product followed by `X ∧ᴸ Y ⟶ X ∧ Y` (data: weak equivalences need not be monoidal).
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 8.
Catalogue: ht-con-homotopy-category-of-a-spectral-stable-category. -/
structure HomotopyUnit where
  /-- The lax monoidal structure on `Ho(V)(𝟙, -)`. -/
  laxMonoidal : (unitHom V).LaxMonoidal
  /-- The unit `* ↦ ε(*)` is the identity of `Q𝟙`. -/
  ε_eq : (letI := laxMonoidal; Functor.LaxMonoidal.ε (unitHom V)) PUnit.unit = 𝟙 _

/-- The homotopy category `[A] = Ho(A)`: the objects of `A`, `[A](x, y) = Ho(V)(𝟙, A(x, y))`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 8.
Catalogue: ht-con-homotopy-category-of-a-spectral-stable-category. -/
def HomotopyCategory (H : HomotopyUnit V) (A : Type w) [EnrichedCategory V A] : Type w :=
  letI := H.laxMonoidal; TransportEnrichment (unitHom V) A

variable {V} (H : HomotopyUnit V)

/-- `[A]` is enriched in types: `[A](x, y) = Ho(V)(𝟙, A(x, y))`, composed through `μ`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 8.
Catalogue: ht-con-homotopy-category-of-a-spectral-stable-category. -/
instance (A : Type w) [EnrichedCategory V A] :
    EnrichedCategory (Type (u + 2)) (HomotopyCategory V H A) :=
  letI := H.laxMonoidal; inferInstanceAs (EnrichedCategory _ (TransportEnrichment (unitHom V) A))

/-- The category `[A]`, from its enrichment in types.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 8.
Catalogue: ht-con-homotopy-category-of-a-spectral-stable-category. -/
instance (A : Type w) [EnrichedCategory V A] : Category.{u + 2} (HomotopyCategory V H A) :=
  categoryOfEnrichedCategoryType _

/-- The functor `[F] : [A] ⥤ [B]` of a spectral functor (`[-]` is `EnrichedCat.changeOfBase`).
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 8.
Catalogue: ht-con-homotopy-category-of-a-spectral-stable-category. -/
def homotopyFunctor {A : Type w₁} {B : Type w₂} [EnrichedCategory V A] [EnrichedCategory V B]
    (F : EnrichedFunctor V A B) : HomotopyCategory V H A ⥤ HomotopyCategory V H B :=
  letI := H.laxMonoidal
  enrichedFunctorTypeEquivFunctor (C := HomotopyCategory V H A) (D := HomotopyCategory V H B)
    (F.transportEnrichment (unitHom V))

/-- `F` is a *DK-equivalence*: each `A(x, y) ⟶ B(Fx, Fy)` is a stable (weak) equivalence and
`[F] : [A] ⥤ [B]` is an equivalence of categories.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 2.1.
Catalogue: ht-def-dk-equivalence. -/
structure IsDKEquivalence {A : Type w₁} {B : Type w₂} [EnrichedCategory V A] [EnrichedCategory V B]
    (F : EnrichedFunctor V A B) : Prop where
  /-- Each `F(x, y) : A(x, y) ⟶ B(Fx, Fy)` is a weak equivalence. -/
  weakEquivalence (x y : A) : WeakEquivalence (F.map x y)
  /-- `[F] : [A] ⥤ [B]` is an equivalence of categories. -/
  isEquivalence : (homotopyFunctor H F).IsEquivalence

end Homotopy

section Suspension

variable [ModelCategory V]

/-- The monoidal Quillen adjunction `Σ∞₊ : SSet ⇄ V : Ω∞` between spaces and spectra (`Ω∞ X` is
`V(𝟙, X)`, the zeroth space), for the Kan–Quillen model structure on simplicial sets and, in the
source, the stable model structure on the category `V` of symmetric spectra.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, diagram (2.3).
Catalogue: ht-con-adjunction-between-spectral-categories-and-simplicial-catego. -/
structure SuspensionAdjunction where
  /-- The suspension spectrum functor `Σ∞₊ : SSet ⥤ V`. -/
  sigma : SSet.{u + 1} ⥤ V
  /-- The zeroth space functor `Ω∞ : V ⥤ SSet`. -/
  omega : V ⥤ SSet.{u + 1}
  /-- `Σ∞₊` is strong monoidal. -/
  [sigmaMonoidal : sigma.Monoidal]
  /-- `Ω∞` is lax monoidal. -/
  [omegaLaxMonoidal : omega.LaxMonoidal]
  /-- The adjunction `Σ∞₊ ⊣ Ω∞`. -/
  adj : sigma ⊣ omega
  /-- The adjunction is monoidal. -/
  isMonoidal : adj.IsMonoidal
  /-- `Ω∞` sends fibrations to Kan fibrations. -/
  fibrations_le : fibrations V ≤ SSet.modelCategoryQuillen.J.rlp.inverseImage omega
  /-- `Ω∞` sends trivial fibrations to trivial Kan fibrations. -/
  trivialFibrations_le :
    trivialFibrations V ≤ SSet.modelCategoryQuillen.I.rlp.inverseImage omega

attribute [instance] SuspensionAdjunction.sigmaMonoidal SuspensionAdjunction.omegaLaxMonoidal

/-- `Ω∞ : CatS ⥤ CatT`, change of base along the zeroth space `Ω∞ : V ⥤ SSet`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, diagram (2.3).
Catalogue: ht-con-adjunction-between-spectral-categories-and-simplicial-catego. -/
def omegaInfty (P : SuspensionAdjunction V) :
    EnrichedCat.{u + 1, u + 2, u + 1} V ⥤ EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1} :=
  EnrichedCat.changeOfBase P.omega

/-- `Σ∞₊ : CatT ⥤ CatS`, change of base along `Σ∞₊ : SSet ⥤ V`; left adjoint to `Ω∞`
(`sigmaInftyAdjunction`).
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, diagram (2.3).
Catalogue: ht-con-adjunction-between-spectral-categories-and-simplicial-catego. -/
def sigmaInfty (P : SuspensionAdjunction V) :
    EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1} ⥤ EnrichedCat.{u + 1, u + 2, u + 1} V :=
  EnrichedCat.changeOfBase P.sigma

/-- The unit `C ⟶ Ω∞ Σ∞₊ C` of `Σ∞₊ ⊣ Ω∞`: the identity on objects, with components the unit
`C(x, y) ⟶ Ω∞ Σ∞₊ C(x, y)` of `P.adj` (a simplicial functor because `P.adj` is monoidal).
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, diagram (2.3).
Catalogue: ht-con-adjunction-between-spectral-categories-and-simplicial-catego. -/
def sigmaOmegaUnit (P : SuspensionAdjunction V) (C : Type w) [EnrichedCategory SSet.{u + 1} C] :
    EnrichedFunctor SSet.{u + 1} C (TransportEnrichment P.omega (TransportEnrichment P.sigma C))
    where
  obj x := x
  map x y := P.adj.unit.app (x ⟶[SSet.{u + 1}] y)
  map_id x := by
    have := P.isMonoidal
    have hε : P.adj.unit.app (𝟙_ _) =
        Functor.LaxMonoidal.ε P.omega ≫ P.omega.map (Functor.LaxMonoidal.ε P.sigma) := by
      rw [← P.adj.unit_app_unit_comp_map_η, Category.assoc, ← P.omega.map_comp,
        Functor.Monoidal.η_ε, CategoryTheory.Functor.map_id]
      exact (Category.comp_id _).symm
    change eId SSet.{u + 1} x ≫ P.adj.unit.app _ = Functor.LaxMonoidal.ε P.omega ≫
      P.omega.map (Functor.LaxMonoidal.ε P.sigma ≫ P.sigma.map (eId SSet.{u + 1} x))
    refine (P.adj.unit.naturality (eId SSet.{u + 1} x)).trans ?_
    rw [hε, Category.assoc]
    exact congrArg (_ ≫ ·) (P.omega.map_comp _ _).symm
  map_comp x y z := by
    have := P.isMonoidal
    have hμ (X Y : SSet.{u + 1}) : P.adj.unit.app (X ⊗ Y) =
        (P.adj.unit.app X ⊗ₘ P.adj.unit.app Y) ≫ Functor.LaxMonoidal.μ P.omega _ _ ≫
          P.omega.map (Functor.LaxMonoidal.μ P.sigma X Y) := by
      have h := P.adj.unit_app_tensor_comp_map_δ X Y
      calc P.adj.unit.app (X ⊗ Y) = P.adj.unit.app (X ⊗ Y) ≫
            P.omega.map (Functor.OplaxMonoidal.δ P.sigma X Y ≫
              Functor.LaxMonoidal.μ P.sigma X Y) := by
            rw [Functor.Monoidal.δ_μ, CategoryTheory.Functor.map_id]
            exact (Category.comp_id _).symm
        _ = _ := by
            rw [P.omega.map_comp, ← Category.assoc]
            exact (congrArg (· ≫ _) h).trans (Category.assoc _ _ _)
    change eComp SSet.{u + 1} x y z ≫ P.adj.unit.app _ = _ ≫ Functor.LaxMonoidal.μ P.omega _ _ ≫
      P.omega.map (Functor.LaxMonoidal.μ P.sigma _ _ ≫ P.sigma.map (eComp SSet.{u + 1} x y z))
    refine (P.adj.unit.naturality (eComp SSet.{u + 1} x y z)).trans ?_
    rw [hμ, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ _ ≫ ·) (P.omega.map_comp _ _).symm

/-- The counit `Σ∞₊ Ω∞ D ⟶ D` of `Σ∞₊ ⊣ Ω∞`: the identity on objects, with components the counit
`Σ∞₊ Ω∞ D(x, y) ⟶ D(x, y)` of `P.adj` (a `V`-functor because `P.adj` is monoidal).
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, diagram (2.3).
Catalogue: ht-con-adjunction-between-spectral-categories-and-simplicial-catego. -/
def sigmaOmegaCounit (P : SuspensionAdjunction V) (D : Type w) [EnrichedCategory V D] :
    EnrichedFunctor V (TransportEnrichment P.sigma (TransportEnrichment P.omega D)) D where
  obj x := x
  map x y := P.adj.counit.app (EnrichedCategory.Hom (V := V) (C := D) x y)
  map_id x := by
    have := P.isMonoidal
    change (Functor.LaxMonoidal.ε P.sigma ≫ P.sigma.map (Functor.LaxMonoidal.ε P.omega ≫
      P.omega.map (eId V (C := D) x))) ≫ P.adj.counit.app _ = eId V (C := D) x
    rw [P.sigma.map_comp, Category.assoc, Category.assoc]
    erw [P.adj.counit.naturality (eId V (C := D) x)]
    rw [P.adj.map_ε_comp_counit_app_unit_assoc, Functor.Monoidal.ε_η_assoc]
    rfl
  map_comp x y z := by
    have := P.isMonoidal
    change (Functor.LaxMonoidal.μ P.sigma _ _ ≫ P.sigma.map (Functor.LaxMonoidal.μ P.omega _ _ ≫
      P.omega.map (eComp V (C := D) x y z))) ≫ P.adj.counit.app _ = _ ≫ eComp V (C := D) x y z
    rw [P.sigma.map_comp, Category.assoc, Category.assoc]
    erw [P.adj.counit.naturality (eComp V (C := D) x y z)]
    rw [P.adj.map_μ_comp_counit_app_tensor_assoc, Functor.Monoidal.μ_δ_assoc]
    rfl

/-- See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, diagram (2.3).
Catalogue: ht-con-adjunction-between-spectral-categories-and-simplicial-catego. -/
def sigmaInftyAdjunction (P : SuspensionAdjunction V) : sigmaInfty V P ⊣ omegaInfty V P :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app C := sigmaOmegaUnit V P C
          naturality C D F := EnrichedFunctor.ext SSet.{u + 1} (fun _ => rfl) fun x y =>
            (Category.comp_id _).trans (P.adj.unit.naturality _) }
      counit :=
        { app D := sigmaOmegaCounit V P D
          naturality C D F := EnrichedFunctor.ext V (fun _ => rfl) fun x y =>
            (Category.comp_id _).trans (P.adj.counit.naturality _) }
      left_triangle := by
        ext C : 2
        exact EnrichedFunctor.ext V (fun _ => rfl) fun x y =>
          (Category.comp_id _).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
            (P.adj.left_triangle_components _))
      right_triangle := by
        ext D : 2
        exact EnrichedFunctor.ext SSet.{u + 1} (fun _ => rfl) fun x y =>
          (Category.comp_id _).trans ((congrArg (_ ≫ ·) (Category.id_comp _)).trans
            (P.adj.right_triangle_components _)) }

/-- A spectral category is *stable*: its simplicial category `Ω∞ A` is stable.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 4.4.
Catalogue: ht-def-stable-simplicial-spectral-category. -/
def IsStable (P : SuspensionAdjunction V) (A : Type (u + 1)) [EnrichedCategory V A] : Prop :=
  SimplicialCategory.IsStable (TransportEnrichment P.omega A)

end Suspension

section Modules

variable [BraidedCategory V] {A B : Type (u + 1)} [EnrichedCategory V A] [EnrichedCategory V B]

/-- The spectral functor `Fᵒᵖ : Aᵒᵖ ⟶ Bᵒᵖ`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 2.5.
Catalogue: ht-con-restriction-extension-quillen-adjunction-and-total-derived-f. -/
def _root_.CategoryTheory.EnrichedFunctor.op (F : EnrichedFunctor V A B) :
    EnrichedFunctor V Aᵒᵖ Bᵒᵖ where
  obj a := Opposite.op (F.obj a.unop)
  map x y := F.map y.unop x.unop
  map_id x := F.map_id x.unop
  map_comp x y z := by
    rw [eComp_op_eq, eComp_op_eq, Category.assoc, F.map_comp,
      ← BraidedCategory.braiding_naturality_assoc]

variable [MonoidalClosed V]

/-- Restriction of scalars `F^* : B̂ ⥤ Â`, `M ↦ M ∘ Fᵒᵖ`, `(F^* α)_a = α_{Fa}`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-con-restriction-extension-quillen-adjunction-and-total-derived-f. -/
def restriction (F : EnrichedFunctor V A B) : Modules V B ⥤ Modules V A where
  obj M := EnrichedFunctor.comp V (F.op V) M
  map {M N} α := Modules.homMk (fun a => Modules.homApp α (Opposite.op (F.obj a.unop)))
    fun x y => by
    have h := (Modules.naturality_iff (Modules.homApp α) (Opposite.op (F.obj x.unop))
      (Opposite.op (F.obj y.unop))).1 (by
        erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact α.naturality _ _)
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun g => (F.op V).map x y ≫ g) h).trans (Category.assoc _ _ _).symm)
  map_id M := GradedNatTrans.ext (funext fun _ =>
    congrArg (eHomEquiv V) ((eHomEquiv V).symm_apply_apply _))
  map_comp α β := GradedNatTrans.ext (funext fun _ => congrArg (eHomEquiv V)
    (((eHomEquiv V).symm_apply_apply _).trans (congrArg₂ (· ≫ ·)
      ((eHomEquiv V).symm_apply_apply _).symm ((eHomEquiv V).symm_apply_apply _).symm)))

variable [CategoryWithWeakEquivalences V]

/-- The Quillen adjunction `F_! ⊣ F^*` (Quillen-ness not proved: no model structure on `Â` in Mathlib)
with the total left derived functor `LF_! : D(A) ⥤ D(B)` of `F_!`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-con-restriction-extension-quillen-adjunction-and-total-derived-f. -/
structure ExtensionOfScalars (F : EnrichedFunctor V A B) where
  /-- Extension of scalars `F_! : Â ⥤ B̂`. -/
  ext : Modules V A ⥤ Modules V B
  /-- `F_!` is left adjoint to restriction `F^*`. -/
  adj : ext ⊣ restriction V F
  /-- The total left derived functor `LF_! : D(A) ⥤ D(B)`. -/
  derived : DerivedCategory V A ⥤ DerivedCategory V B
  /-- The comparison `LF_! ∘ Q ⟶ Q ∘ F_!`. -/
  derivedCounit : (pointwiseWeakEquivalences V A).Q ⋙ derived ⟶
    ext ⋙ (pointwiseWeakEquivalences V B).Q
  /-- `LF_!` is the left derived functor of `F_!` along the pointwise weak equivalences. -/
  isLeftDerived : derived.IsLeftDerivedFunctor derivedCounit (pointwiseWeakEquivalences V A)

/-- The *pointwise fibrations* of `A`-modules, the `V`-natural transformations whose every
component is a fibration of `V`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-con-derived-functor-f-cf-of-a-spectral-functor. -/
def pointwiseFibrations [CategoryWithFibrations V] (A : Type (u + 1)) [EnrichedCategory V A] :
    MorphismProperty (Modules V A) := fun _ _ α => ∀ a : Aᵒᵖ, Fibration (Modules.homApp α a)

/-- The model structure on `A`-modules is the *projective* one: its weak equivalences and its
fibrations are the pointwise ones (its cofibrations are then those with the left lifting property
against the pointwise trivial fibrations).
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-con-derived-functor-f-cf-of-a-spectral-functor. -/
class IsProjectiveModelStructure [CategoryWithFibrations V] (A : Type (u + 1))
    [EnrichedCategory V A] [ModelCategory (Modules V A)] : Prop where
  /-- The weak equivalences of `Â` are the pointwise weak equivalences. -/
  weakEquivalences_eq : weakEquivalences (Modules V A) = pointwiseWeakEquivalences V A
  /-- The fibrations of `Â` are the pointwise fibrations. -/
  fibrations_eq : fibrations (Modules V A) = pointwiseFibrations V A

/-- A functorial fibrant replacement (Canon's `FibrantReplacementFunctor`) preserving
cofibrant objects.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1.
Catalogue: ht-con-derived-functor-f-cf-of-a-spectral-functor. -/
structure FibrantReplacement (C : Type (u + 2)) [Category.{u + 1} C] [ModelCategory C]
    extends FibrantReplacementFunctor C where
  /-- The replacement of a cofibrant object is cofibrant. -/
  isCofibrant_obj (X : C) : IsCofibrant X → IsCofibrant (functor.obj X)

/-- `F_!^cf : Â_cf ⥤ B̂_cf`, `M ↦ R(F_! M)` (`F_!` preserves cofibrant objects, hypothesis `hE`),
for the projective model structures.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1.
Catalogue: ht-con-derived-functor-f-cf-of-a-spectral-functor. -/
def derivedExtension [CategoryWithFibrations V] {F : EnrichedFunctor V A B}
    (E : ExtensionOfScalars V F) [ModelCategory (Modules V A)] [ModelCategory (Modules V B)]
    [IsProjectiveModelStructure V A] [IsProjectiveModelStructure V B]
    (R : FibrantReplacement (Modules V B)) (hE : ∀ M, IsCofibrant M → IsCofibrant (E.ext.obj M)) :
    ObjectProperty.FullSubcategory (fun M : Modules V A => IsCofibrant M ∧ IsFibrant M) ⥤
      ObjectProperty.FullSubcategory (fun M : Modules V B => IsCofibrant M ∧ IsFibrant M) :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ E.ext ⋙ R.functor) fun M =>
    ⟨R.isCofibrant_obj _ (hE _ M.property.1), R.isFibrant_obj _⟩

variable [CategoryWithFibrations V] [ModelCategory (Modules V A)] [IsProjectiveModelStructure V A]

/-- A class `P` of objects of `D(A)` is *triangulated* if it is closed under isomorphism, contains
the zero objects and contains, with two terms of a cofibre sequence `X ⟶ Y ⟶ Z`, the third. The
cofibre sequences are those of the projective model structure: pushouts of a cofibration `X ⟶ Y` of
cofibrant modules along a map from `X` to a cofibrant module that vanishes in `D(A)`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10. -/
structure IsTriangulatedClass (P : ObjectProperty (DerivedCategory V A)) : Prop
    extends P.IsClosedUnderIsomorphisms where
  /-- The zero objects belong to `P`. -/
  of_isZero (X : DerivedCategory V A) : IsZero X → P X
  /-- Two terms of a cofibre sequence in `P` force the third into `P`. -/
  cofibre {X Y C Z : Modules V A} (i : X ⟶ Y) (c : X ⟶ C) (j : Y ⟶ Z) (d : C ⟶ Z) :
    IsCofibrant X → IsCofibrant C → Cofibration i →
    IsZero ((pointwiseWeakEquivalences V A).Q.obj C) → IsPushout i c j d →
      let Q := (pointwiseWeakEquivalences V A).Q
      (P (Q.obj X) → P (Q.obj Y) → P (Q.obj Z)) ∧ (P (Q.obj X) → P (Q.obj Z) → P (Q.obj Y)) ∧
        (P (Q.obj Y) → P (Q.obj Z) → P (Q.obj X))

variable (A) in
/-- `A` is *pretriangulated*: the image of `[A] ⟶ D(A)` (Yoneda) is, up to isomorphism, a
triangulated subcategory: it contains `0` and is closed under cofibre sequences.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-def-pretriangulated-spectral-category. -/
def IsPretriangulated : Prop :=
  IsTriangulatedClass V (ObjectProperty.isoClosure (C := DerivedCategory V A) fun X =>
    ∃ a, X = (pointwiseWeakEquivalences V A).Q.obj (Modules.representable a))

/-- Cofibrant-fibrant *finite cell* modules: in every triangulated class of objects of
`D(A)` containing the representables.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-con-triangulated-closure-tri-of-a-spectral-category. -/
def IsFiniteCellModule : ObjectProperty (Modules V A) := fun M =>
  IsCofibrant M ∧ IsFibrant M ∧ ∀ P : ObjectProperty (DerivedCategory V A),
    IsTriangulatedClass V P →
      (∀ a, P ((pointwiseWeakEquivalences V A).Q.obj (Modules.representable a))) →
        P ((pointwiseWeakEquivalences V A).Q.obj M)

/-- Cofibrant-fibrant *perfect* modules: in every triangulated class of objects of `D(A)`
closed under retracts and containing the representables.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-con-the-stable-envelope-functors-tri-perf. -/
def IsPerfectModule : ObjectProperty (Modules V A) := fun M =>
  IsCofibrant M ∧ IsFibrant M ∧ ∀ (P : ObjectProperty (DerivedCategory V A))
    [P.IsStableUnderRetracts], IsTriangulatedClass V P →
      (∀ a, P ((pointwiseWeakEquivalences V A).Q.obj (Modules.representable a))) →
        P ((pointwiseWeakEquivalences V A).Q.obj M)

end Modules

/-- The full `V`-subcategory of `C` on the objects satisfying `P`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-con-triangulated-closure-tri-of-a-spectral-category. -/
def EnrichedFullSubcategory {C : Type (u + 2)} (P : C → Prop) : Type (u + 2) := Subtype P

/-- The full `V`-subcategory has the ambient mapping objects, composition and units.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-con-triangulated-closure-tri-of-a-spectral-category. -/
instance {C : Type (u + 2)} [EnrichedCategory V C] (P : C → Prop) :
    EnrichedCategory V (EnrichedFullSubcategory P) where
  Hom X Y := (X.1 ⟶[V] Y.1)
  id X := eId V X.1
  comp X Y Z := eComp V X.1 Y.1 Z.1
  id_comp X Y := e_id_comp V X.1 Y.1
  comp_id X Y := e_comp_id V X.1 Y.1
  assoc W X Y Z := e_assoc V W.1 X.1 Y.1 Z.1

/-- The triangulated closure `Âtri ⊆ Â`, the full spectral subcategory of finite cell modules.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-con-triangulated-closure-tri-of-a-spectral-category. -/
abbrev triangulatedClosure [BraidedCategory V] [MonoidalClosed V] [CategoryWithWeakEquivalences V]
    [CategoryWithFibrations V] {A : Type (u + 1)} [EnrichedCategory V A]
    [∀ F G : EnrichedFunctor V Aᵒᵖ V, HasEnrichedEnd F G] (S : EnrichedFunctorCategory V Aᵒᵖ V)
    [ModelCategory (Modules V A)]
    [IsProjectiveModelStructure V A] : Type (u + 2) :=
  EnrichedFullSubcategory (C := S.Obj) (IsFiniteCellModule V)

/-- `Âtri` is a spectral category: the full `V`-subcategory of `Â` on the finite cell modules.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-con-triangulated-closure-tri-of-a-spectral-category. -/
instance [BraidedCategory V] [MonoidalClosed V] [CategoryWithWeakEquivalences V]
    [CategoryWithFibrations V] {A : Type (u + 1)} [EnrichedCategory V A]
    [∀ F G : EnrichedFunctor V Aᵒᵖ V, HasEnrichedEnd F G] (S : EnrichedFunctorCategory V Aᵒᵖ V)
    [ModelCategory (Modules V A)]
    [IsProjectiveModelStructure V A] : EnrichedCategory V (triangulatedClosure V S) :=
  @instEnrichedCategoryEnrichedFullSubcategory V _ _ S.Obj
    (EnrichedFunctorCategory.enrichedCategory S) _

/-- The perfect closure `Âperf ⊆ Â`, the full spectral subcategory of perfect modules.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-con-the-stable-envelope-functors-tri-perf. -/
abbrev perfectClosure [BraidedCategory V] [MonoidalClosed V] [CategoryWithWeakEquivalences V]
    [CategoryWithFibrations V] {A : Type (u + 1)} [EnrichedCategory V A]
    [∀ F G : EnrichedFunctor V Aᵒᵖ V, HasEnrichedEnd F G] (S : EnrichedFunctorCategory V Aᵒᵖ V)
    [ModelCategory (Modules V A)]
    [IsProjectiveModelStructure V A] : Type (u + 2) :=
  EnrichedFullSubcategory (C := S.Obj) (IsPerfectModule V)

/-- `Âperf` is a spectral category: the full `V`-subcategory of `Â` on the perfect modules.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-con-the-stable-envelope-functors-tri-perf. -/
instance [BraidedCategory V] [MonoidalClosed V] [CategoryWithWeakEquivalences V]
    [CategoryWithFibrations V] {A : Type (u + 1)} [EnrichedCategory V A]
    [∀ F G : EnrichedFunctor V Aᵒᵖ V, HasEnrichedEnd F G] (S : EnrichedFunctorCategory V Aᵒᵖ V)
    [ModelCategory (Modules V A)]
    [IsProjectiveModelStructure V A] : EnrichedCategory V (perfectClosure V S) :=
  @instEnrichedCategoryEnrichedFullSubcategory V _ _ S.Obj
    (EnrichedFunctorCategory.enrichedCategory S) _

/-- The inclusion `Âtri ⟶ Âperf`: a finite cell module is perfect (a triangulated class closed under
retracts is triangulated); the identity on mapping objects.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 24 (§4.1).
Catalogue: ht-con-the-stable-envelope-functors-tri-perf. -/
def triToPerf [BraidedCategory V] [MonoidalClosed V] [CategoryWithWeakEquivalences V]
    [CategoryWithFibrations V] {A : Type (u + 1)} [EnrichedCategory V A]
    [∀ F G : EnrichedFunctor V Aᵒᵖ V, HasEnrichedEnd F G] (S : EnrichedFunctorCategory V Aᵒᵖ V)
    [ModelCategory (Modules V A)]
    [IsProjectiveModelStructure V A] :
    EnrichedFunctor V (triangulatedClosure V S) (perfectClosure V S) where
  obj M := ⟨M.1, M.2.1, M.2.2.1, fun P _ hP => M.2.2.2 P hP⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    rw [Category.comp_id, MonoidalCategory.id_tensorHom_id, Category.id_comp]
    rfl

/-- The data fixing `Âtri` for a spectral category `A`: `Â` as a `V`-category and the
projective model structure on `Â`, which determines the cofibre sequences of `D(A)`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-con-triangulated-closure-tri-of-a-spectral-category. -/
class TriangulatedClosureData [BraidedCategory V] [MonoidalClosed V]
    [CategoryWithWeakEquivalences V] [CategoryWithFibrations V] (A : Type (u + 1))
    [EnrichedCategory V A] where
  /-- The enriched ends giving the mapping objects of `Â`. -/
  [hasEnrichedEnd : ∀ F G : EnrichedFunctor V Aᵒᵖ V, HasEnrichedEnd F G]
  /-- `Â` as a `V`-category. -/
  modules : EnrichedFunctorCategory V Aᵒᵖ V
  /-- A model structure on `Â`. -/
  [modelCategory : ModelCategory (Modules V A)]
  /-- It is the projective one. -/
  [isProjective : IsProjectiveModelStructure V A]

namespace TriangulatedClosureData

variable {V} [BraidedCategory V] [MonoidalClosed V] [CategoryWithWeakEquivalences V]
  [CategoryWithFibrations V] {A : Type (u + 1)} [EnrichedCategory V A]
  [D : TriangulatedClosureData V A]

instance (F G : EnrichedFunctor V Aᵒᵖ V) : HasEnrichedEnd F G := D.hasEnrichedEnd F G

instance : ModelCategory (Modules V A) := D.modelCategory

instance : IsProjectiveModelStructure V A := D.isProjective

end TriangulatedClosureData

/-- `Âtri = triangulatedClosure V D.modules` for the data `D`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-con-triangulated-closure-tri-of-a-spectral-category. -/
abbrev TriangulatedClosureData.closure [BraidedCategory V] [MonoidalClosed V]
    [CategoryWithWeakEquivalences V] [CategoryWithFibrations V] (A : Type (u + 1))
    [EnrichedCategory V A]
    [D : TriangulatedClosureData V A] : Type (u + 2) :=
  triangulatedClosure V D.modules

/-- `Âperf = perfectClosure V D.modules` for the data `D`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, §2.1, p. 10.
Catalogue: ht-con-the-stable-envelope-functors-tri-perf. -/
abbrev TriangulatedClosureData.perfClosure [BraidedCategory V] [MonoidalClosed V]
    [CategoryWithWeakEquivalences V] [CategoryWithFibrations V] (A : Type (u + 1))
    [EnrichedCategory V A]
    [D : TriangulatedClosureData V A] : Type (u + 2) :=
  perfectClosure V D.modules

/-- The inclusion `Âtri ⟶ Âperf` for the data `D`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 24 (§4.1).
Catalogue: ht-con-the-stable-envelope-functors-tri-perf. -/
abbrev TriangulatedClosureData.triToPerf [BraidedCategory V] [MonoidalClosed V]
    [CategoryWithWeakEquivalences V] [CategoryWithFibrations V] (A : Type (u + 1))
    [EnrichedCategory V A] [D : TriangulatedClosureData V A] :
    EnrichedFunctor V (TriangulatedClosureData.closure V A)
      (TriangulatedClosureData.perfClosure V A) :=
  SpectralCategory.triToPerf V D.modules

/-- `Fun^ex(X, Y)^≃`, the simplices of the core `SSet.coherentCore (Y^X)` all of whose
vertices are exact functors.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 25 (§4.1).
Catalogue: ht-con-the-simplicial-category-catex-t-of-small-stable-simplicial-c. -/
def exactCore (X Y : SSet.{u}) : (SSet.coherentCore ((ihom X).obj Y)).toSSet.Subcomplex where
  obj n := {σ | ∀ i : ⦋0⦌ ⟶ n.unop, SSet.IsExactFunctor (SSet.homOfVertex
    ((SSet.coherentCore ((ihom X).obj Y)).ι.app _
      ((SSet.coherentCore ((ihom X).obj Y)).toSSet.map i.op σ)))}
  map f σ hσ i := by
    have h := hσ (i ≫ f.unop)
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at h

/-- The simplicial category `Catex_T`: objects the stable simplicial categories, Kan mapping
spaces whose vertices give exact functors of underlying ∞-categories, every one up to equivalence;
two vertices lie in one component iff their functors are isomorphic, and composition and units of
`L` give composites and identities of functors up to isomorphism. The homotopy type of `L(x, y)`
is pinned by a weak equivalence `L(x, y) ⟶ Fun^ex(x, y)^≃` (`exactCore`) extending `functor`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 25 (§4.1).
Catalogue: ht-con-the-simplicial-category-catex-t-of-small-stable-simplicial-c. -/
structure SimplicialCatEx where
  /-- The simplicial category. -/
  L : Type (u + 2)
  /-- Its underlying category. -/
  [category : Category.{u + 1} L]
  /-- Its simplicial enrichment. -/
  [simplicial : SimplicialCategory L]
  /-- Its objects are the stable simplicial categories. -/
  obj : L ≃ {A : EnrichedCat.{u + 1, u + 2, u + 1} SSet.{u + 1} // SimplicialCategory.IsStable A}
  /-- The mapping spaces are Kan complexes. -/
  kan (x y : L) : SSet.KanComplex (x ⟶[SSet.{u + 1}] y)
  /-- A chosen underlying ∞-category of each object. -/
  underlying : L → SSet.{u + 1}
  /-- `underlying x` is an underlying ∞-category of `obj x`. -/
  isUnderlying (x : L) : SimplicialCategory.IsUnderlyingInfinityCategory (obj x).1 (underlying x)
  /-- The functor of underlying ∞-categories named by a vertex of a mapping space. -/
  functor (x y : L) : (x ⟶[SSet.{u + 1}] y) _⦋0⦌ → (underlying x ⟶ underlying y)
  /-- Each such functor is exact. -/
  isExact (x y : L) v : SSet.IsExactFunctor (functor x y v)
  /-- Every exact functor is, up to isomorphism, named by a vertex. -/
  exists_vertex (x y : L) (G : underlying x ⟶ underlying y) : SSet.IsExactFunctor G →
    ∃ v, Nonempty (SSet.hoObj (SSet.diagramVertex (functor x y v)) ≅
      SSet.hoObj (SSet.diagramVertex G))
  /-- Vertices naming isomorphic functors lie in the same component of the mapping space. -/
  π₀_mk_eq (x y : L) (v w : (x ⟶[SSet.{u + 1}] y) _⦋0⦌) :
    Nonempty (SSet.hoObj (SSet.diagramVertex (functor x y v)) ≅
      SSet.hoObj (SSet.diagramVertex (functor x y w))) → SSet.π₀.mk v = SSet.π₀.mk w
  /-- Vertices in the same component of the mapping space name isomorphic functors. -/
  iso_of_π₀_mk_eq (x y : L) (v w : (x ⟶[SSet.{u + 1}] y) _⦋0⦌) :
    SSet.π₀.mk v = SSet.π₀.mk w → Nonempty (SSet.hoObj (SSet.diagramVertex (functor x y v)) ≅
      SSet.hoObj (SSet.diagramVertex (functor x y w)))
  /-- The unit vertex of `L(x, x)` names the identity, up to isomorphism. -/
  functor_id (x : L) : Nonempty (SSet.hoObj (SSet.diagramVertex
    (functor x x (SSet.yonedaEquiv (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{u + 1} x)))) ≅
      SSet.hoObj (SSet.diagramVertex (𝟙 (underlying x))))
  /-- The composite of two vertices names the composite functor, up to isomorphism. -/
  functor_comp (x y z : L) (v : (x ⟶[SSet.{u + 1}] y) _⦋0⦌) (w : (y ⟶[SSet.{u + 1}] z) _⦋0⦌) :
    Nonempty (SSet.hoObj (SSet.diagramVertex (functor x z (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.yonedaEquiv.symm v) (SSet.yonedaEquiv.symm w) ≫
        eComp SSet.{u + 1} x y z)))) ≅
      SSet.hoObj (SSet.diagramVertex (functor x y v ≫ functor y z w)))
  /-- The comparison `φ : L(x, y) ⟶ Fun^ex(x, y)^≃` with the exact-functor core. -/
  toCore (x y : L) : (x ⟶[SSet.{u + 1}] y) ⟶ (exactCore (underlying x) (underlying y)).toSSet
  /-- `φ` sends a vertex `v` to the vertex of the functor `functor x y v` it names. -/
  toCore_vertex (x y : L) (v : (x ⟶[SSet.{u + 1}] y) _⦋0⦌) :
    SSet.homOfVertex ((SSet.coherentCore _).ι.app _
      ((exactCore (underlying x) (underlying y)).ι.app _ ((toCore x y).app _ v))) = functor x y v
  /-- `φ` is a weak equivalence: `L(x, y) ≃ Fun^ex(x, y)^≃`. -/
  isWeakEquivalence_toCore (x y : L) : SSet.IsWeakEquivalence (toCore x y)

attribute [instance] SimplicialCatEx.category SimplicialCatEx.simplicial

section Comparison

variable [BraidedCategory V] [MonoidalClosed V] [ModelCategory V]

/-- The map `Σ∞₊ B(d, c) ⟶ M(d)`, `g ↦ M(g)(m)`, of a point `m : 𝟙 ⟶ M(c)` of a module
`M` over `Σ∞₊ B` (the `V`-Yoneda map `Σ∞₊ B(-, c) ⟶ M` of `m`, at `d`).
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 4.7.
Catalogue: ht-def-the-stable-envelope-c-of-a-stable-category. -/
def moduleAction (P : SuspensionAdjunction V) {B : Type (u + 1)} [EnrichedCategory SSet.{u + 1} B]
    (M : Modules V (TransportEnrichment P.sigma B)) {c : B} (m : 𝟙_ V ⟶ M.obj (op c)) (d : B) :
    P.sigma.obj (d ⟶[SSet.{u + 1}] c) ⟶ M.obj (op d) :=
  (λ_ _).inv ≫ (m ⊗ₘ M.map (op c) (op d)) ≫ (ihom.ev _).app _

/-- The ∞-category `C` in the next universe, in which the spectra of the size of `V` form an
∞-category.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 4.7. -/
abbrev enlarge (C : SSet.{u + 1}) : SSet.{u + 2} := SSet.uliftFunctor.{u + 2, u + 1}.obj C

/-- Data for the stable envelope `Υ(C)` of a small stable ∞-category `C`: `C[C]`, a Yoneda
embedding, the projective model structure on modules over `Σ∞₊ C[C]`, and the ∞-functor
`Cᵒᵖ ⟶ Sp` underlying a strict module (straightening is not in Mathlib, so this comparison is
data), pinned by its invariance under pointwise weak equivalence, by reflecting isomorphism into
`D(Σ∞₊ C[C])` (straightening is an equivalence of homotopy categories, so modules with isomorphic
underlying presheaves are isomorphic in `D(Σ∞₊ C[C])`), and by the stable Yoneda image lying in
`Υ(C)`: at each vertex `c` a cofibrant-fibrant module `M_c` with `Ω∞ M_c ≃ C[C](-, c)` pointwise
(through the Yoneda map of a point of `M_c(c)`) whose underlying presheaf is `y^st(c)`.
(The representable `Σ∞₊ C[C](-, c)` itself underlies `Σ∞₊ Map_C(-, c)`, not the exact `y^st(c)`.)
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 4.7.
Catalogue: ht-def-the-stable-envelope-c-of-a-stable-category. -/
structure StableEnvelopeData (P : SuspensionAdjunction V) (C : SSet.{u + 1}) where
  /-- `C` is a stable ∞-category. -/
  isStable : SSet.IsStableCategory C
  /-- A rigidification `C[C]` of `C`. -/
  rig : SSet.Rigidification C
  /-- A Yoneda embedding of `C`. -/
  yoneda : SSet.YonedaEmbedding.{u + 1} (enlarge C)
  /-- The stable Yoneda embedding `y^st : C ⟶ Fun^ex(Cᵒᵖ, S∞)` over `yoneda`. -/
  stableYoneda : SSet.StableYonedaEmbedding yoneda
  /-- A model structure on modules over `Σ∞₊ C[C]`. -/
  [modelCategory : ModelCategory (Modules V (TransportEnrichment P.sigma rig.carrier))]
  /-- It is the projective one. -/
  [isProjective : IsProjectiveModelStructure V (TransportEnrichment P.sigma rig.carrier)]
  /-- The presheaf of spectra underlying a module over `Σ∞₊ C[C]`. -/
  underlying : Modules V (TransportEnrichment P.sigma rig.carrier) →
    ((ihom (enlarge C).op).obj SSet.infinityCategoryOfSpectra.{u + 1}) _⦋0⦌
  /-- Pointwise weakly equivalent modules have equivalent underlying presheaves of spectra. -/
  underlying_iso_of_weakEquivalence {M N : Modules V (TransportEnrichment P.sigma rig.carrier)}
    (α : M ⟶ N) : pointwiseWeakEquivalences V _ α →
      Nonempty (SSet.hoObj (underlying M) ≅ SSet.hoObj (underlying N))
  /-- `underlying` reflects isomorphism into `D(Σ∞₊ C[C])`: modules with isomorphic underlying
  presheaves of spectra are isomorphic in the localization at pointwise weak equivalences. -/
  underlying_reflects {M N : Modules V (TransportEnrichment P.sigma rig.carrier)} :
    Nonempty (SSet.hoObj (underlying M) ≅ SSet.hoObj (underlying N)) →
      Nonempty ((pointwiseWeakEquivalences V _).Q.obj M ≅
        (pointwiseWeakEquivalences V _).Q.obj N)
  /-- The module `M_c` of the stable Yoneda image of a vertex `c`. -/
  yonedaModule (c : C _⦋0⦌) : Modules V (TransportEnrichment P.sigma rig.carrier)
  /-- `M_c` is cofibrant. -/
  isCofibrant_yonedaModule (c : C _⦋0⦌) : IsCofibrant (yonedaModule c)
  /-- `M_c` is fibrant. -/
  isFibrant_yonedaModule (c : C _⦋0⦌) : IsFibrant (yonedaModule c)
  /-- The point `𝟙 ⟶ M_c(c)` (the identity of `c`). -/
  yonedaPoint (c : C _⦋0⦌) : 𝟙_ V ⟶ (yonedaModule c).obj (op (rig.obj c))
  /-- `Ω∞ M_c ≃ C[C](-, c)` pointwise: at each `d`, the adjunct `C[C](d, c) ⟶ Ω∞ M_c(d)` of the
  Yoneda map `g ↦ M_c(g)(yonedaPoint c)` is a weak equivalence. -/
  isWeakEquivalence_yonedaModule (c : C _⦋0⦌) (d : rig.carrier) :
    SSet.IsWeakEquivalence
      (P.adj.homEquiv _ _ (moduleAction V P (yonedaModule c) (yonedaPoint c) d))
  /-- The presheaf of spectra underlying `M_c` is the stable Yoneda image `y^st(c)`. -/
  underlying_yonedaModule (c : C _⦋0⦌) :
    Nonempty (SSet.hoObj (underlying (yonedaModule c)) ≅
      SSet.hoObj (stableYoneda.yo.app _ (ULift.up c)))

attribute [instance] StableEnvelopeData.modelCategory StableEnvelopeData.isProjective

/-- The stable envelope `Υ(C) ⊆ Fun_Δ(C[C]ᵒᵖ, S)`: the full spectral subcategory of cofibrant and
fibrant modules over `Σ∞₊ C[C]` whose underlying presheaf of spectra is stably representable.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 4.7.
Catalogue: ht-def-the-stable-envelope-c-of-a-stable-category. -/
abbrev stableEnvelope {P : SuspensionAdjunction V} {C : SSet.{u + 1}} (T : StableEnvelopeData V P C)
    [∀ F G : EnrichedFunctor V (TransportEnrichment P.sigma T.rig.carrier)ᵒᵖ V, HasEnrichedEnd F G]
    (S : EnrichedFunctorCategory V (TransportEnrichment P.sigma T.rig.carrier)ᵒᵖ V) :
    Type (u + 2) :=
  EnrichedFullSubcategory (C := S.Obj)
    fun M : Modules V (TransportEnrichment P.sigma T.rig.carrier) =>
      IsCofibrant M ∧ IsFibrant M ∧ SSet.IsStablyRepresentable T.yoneda (T.underlying M)

/-- `Υ(C)` is a spectral category: a full `V`-subcategory of `Fun_Δ(C[C]ᵒᵖ, S)`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Definition 4.7.
Catalogue: ht-def-the-stable-envelope-c-of-a-stable-category. -/
instance {P : SuspensionAdjunction V} {C : SSet.{u + 1}} (T : StableEnvelopeData V P C)
    [∀ F G : EnrichedFunctor V (TransportEnrichment P.sigma T.rig.carrier)ᵒᵖ V, HasEnrichedEnd F G]
    (S : EnrichedFunctorCategory V (TransportEnrichment P.sigma T.rig.carrier)ᵒᵖ V) :
    EnrichedCategory V (stableEnvelope V T S) :=
  @instEnrichedCategoryEnrichedFullSubcategory V _ _ S.Obj
    (EnrichedFunctorCategory.enrichedCategory S) _

end Comparison

/-- The functors `ψ_tri = N(Ω∞(-)^fib) ∘ (−)^tri`, `ψ_perf = N(Ω∞(-)^fib) ∘ (−)^perf` on `CatS`:
the closures have fibrant mapping spectra, so that `Ω∞` of them is the derived one, and receive the
Yoneda embedding and `Âtri ⟶ Âperf`, all weak equivalences on mapping spectra.
`underlying = N(Ω∞(-)^fib)` is pinned on objects and morphisms by carried replacements: a
DK-equivalence `r_A : Ω∞ A ⟶ L_A` to a Kan-enriched `L_A` with `underlying A ≅ N(L_A)`, and for
each `F : A ⟶ B` a simplicial `L_F` with `r_A ⋙ L_F = Ω∞ F ⋙ r_B` and `underlying F = N(L_F)`
through those isomorphisms. `tri.obj A` is tied to `Âtri` (for data fixed at each `A`) by a
DK-equivalence under `A`, and `perf.obj A` to `Âperf` (for the same data) by a DK-equivalence
under `tri.obj A`: `incl` followed by it is the tie to `Âtri` followed by `Âtri ⟶ Âperf`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 24 (§4.1).
Catalogue: ht-con-the-stable-envelope-functors-tri-perf. -/
structure StableEnvelopeFunctors [BraidedCategory V] [MonoidalClosed V] [ModelCategory V]
    (H : HomotopyUnit V) (P : SuspensionAdjunction V) where
  /-- The triangulated closure `A ↦ Âtri`. -/
  tri : EnrichedCat.{u + 1, u + 2, u + 1} V ⥤ EnrichedCat.{u + 1, u + 2, u + 1} V
  /-- The perfect closure `A ↦ Âperf`. -/
  perf : EnrichedCat.{u + 1, u + 2, u + 1} V ⥤ EnrichedCat.{u + 1, u + 2, u + 1} V
  /-- The Yoneda functors `A ⟶ Âtri`. -/
  yoneda : 𝟭 _ ⟶ tri
  /-- The inclusions `Âtri ⟶ Âperf`. -/
  incl : tri ⟶ perf
  /-- The Yoneda functor is a weak equivalence on mapping spectra. -/
  weakEquivalence_yoneda (A : EnrichedCat.{u + 1, u + 2, u + 1} V) (x y : A) :
    WeakEquivalence ((yoneda.app A : EnrichedFunctor V A (tri.obj A)).map x y)
  /-- `Âtri ⟶ Âperf` is a weak equivalence on mapping spectra. -/
  weakEquivalence_incl (A : EnrichedCat.{u + 1, u + 2, u + 1} V) (x y : tri.obj A) :
    WeakEquivalence ((incl.app A : EnrichedFunctor V (tri.obj A) (perf.obj A)).map x y)
  /-- The mapping spectra of `Âtri` are fibrant. -/
  isFibrant_tri (A : EnrichedCat.{u + 1, u + 2, u + 1} V) (x y : tri.obj A) :
    IsFibrant (EnrichedCategory.Hom (V := V) x y)
  /-- The mapping spectra of `Âperf` are fibrant. -/
  isFibrant_perf (A : EnrichedCat.{u + 1, u + 2, u + 1} V) (x y : perf.obj A) :
    IsFibrant (EnrichedCategory.Hom (V := V) x y)
  /-- The underlying ∞-category functor `N(Ω∞(-)^fib)`. -/
  underlying : EnrichedCat.{u + 1, u + 2, u + 1} V ⥤ SSet.{u + 1}
  /-- The Kan-enriched replacement `L_A = Ω∞(A)^fib`. -/
  repl (A : EnrichedCat.{u + 1, u + 2, u + 1} V) : Type (u + 1)
  /-- The underlying categories of the replacements. -/
  [replCategory : ∀ A : EnrichedCat.{u + 1, u + 2, u + 1} V, Category.{u + 1} (repl A)]
  /-- The simplicial enrichments of the replacements. -/
  [replSimplicial : ∀ A : EnrichedCat.{u + 1, u + 2, u + 1} V, SimplicialCategory (repl A)]
  /-- The mapping spaces of `L_A` are Kan complexes. -/
  kan (A : EnrichedCat.{u + 1, u + 2, u + 1} V) (x y : repl A) :
    SSet.KanComplex (x ⟶[SSet.{u + 1}] y)
  /-- The replacement `r_A : Ω∞ A ⟶ L_A`. -/
  replMap (A : EnrichedCat.{u + 1, u + 2, u + 1} V) :
    EnrichedFunctor SSet.{u + 1} (TransportEnrichment P.omega A) (repl A)
  /-- `r_A` is a Dwyer–Kan equivalence. -/
  isDwyerKanEquivalence_replMap (A : EnrichedCat.{u + 1, u + 2, u + 1} V) :
    (replMap A).IsDwyerKanEquivalence
  /-- `e_A : underlying A ≅ N(L_A)`. -/
  underlyingIso (A : EnrichedCat.{u + 1, u + 2, u + 1} V) :
    underlying.obj A ≅ SimplicialNerve (repl A)
  /-- The simplicial functor `L_F : L_A ⟶ L_B` of a spectral functor `F`. -/
  replFunctor {A B : EnrichedCat.{u + 1, u + 2, u + 1} V} (F : A ⟶ B) :
    EnrichedFunctor SSet.{u + 1} (repl A) (repl B)
  /-- `r_A ⋙ L_F = Ω∞ F ⋙ r_B`. -/
  replMap_comp {A B : EnrichedCat.{u + 1, u + 2, u + 1} V} (F : A ⟶ B) :
    (replMap A).comp SSet.{u + 1} (replFunctor F) =
      ((F : EnrichedFunctor V A B).transportEnrichment P.omega).comp SSet.{u + 1} (replMap B)
  /-- `underlying F = e_A ≫ N(L_F) ≫ e_B⁻¹`. -/
  underlying_map {A B : EnrichedCat.{u + 1, u + 2, u + 1} V} (F : A ⟶ B) :
    underlying.map F = (underlyingIso A).hom ≫ SimplicialCategory.simplicialNerveMap
      (replFunctor F) ≫ (underlyingIso B).inv
  /-- The data (`Â`, Yoneda, `D(A)`, model structure) fixing `Âtri` at each `A`. -/
  data (A : EnrichedCat.{u + 1, u + 2, u + 1} V) : TriangulatedClosureData V A
  /-- The tie `tri.obj A ⟶ Âtri` of `(−)^tri` to the triangulated closure. -/
  toTri (A : EnrichedCat.{u + 1, u + 2, u + 1} V) :
    EnrichedFunctor V (tri.obj A) (TriangulatedClosureData.closure V A (D := data A))
  /-- `tri.obj A ⟶ Âtri` is a DK-equivalence. -/
  isDKEquivalence_toTri (A : EnrichedCat.{u + 1, u + 2, u + 1} V) : IsDKEquivalence H (toTri A)
  /-- `A ⟶ tri.obj A ⟶ Âtri` is the Yoneda embedding `y_A`, up to isomorphism in `D(A)`. -/
  toTri_yoneda (A : EnrichedCat.{u + 1, u + 2, u + 1} V) (a : A) :
    Nonempty ((pointwiseWeakEquivalences V A).Q.obj (show Subtype _ from
      (toTri A).obj ((yoneda.app A : EnrichedFunctor V A (tri.obj A)).obj a)).1 ≅
        (pointwiseWeakEquivalences V A).Q.obj (Modules.representable a))
  /-- The tie `perf.obj A ⟶ Âperf` of `(−)^perf` to the perfect closure, for the same data. -/
  toPerf (A : EnrichedCat.{u + 1, u + 2, u + 1} V) :
    EnrichedFunctor V (perf.obj A) (TriangulatedClosureData.perfClosure V A (D := data A))
  /-- `perf.obj A ⟶ Âperf` is a DK-equivalence. -/
  isDKEquivalence_toPerf (A : EnrichedCat.{u + 1, u + 2, u + 1} V) : IsDKEquivalence H (toPerf A)
  /-- `tri.obj A ⟶ perf.obj A ⟶ Âperf` is `tri.obj A ⟶ Âtri ⟶ Âperf`. -/
  toPerf_incl (A : EnrichedCat.{u + 1, u + 2, u + 1} V) :
    (incl.app A : EnrichedFunctor V (tri.obj A) (perf.obj A)).comp V (toPerf A) =
      (toTri A).comp V (TriangulatedClosureData.triToPerf V A (D := data A))

attribute [instance] StableEnvelopeFunctors.replCategory StableEnvelopeFunctors.replSimplicial

namespace StableEnvelopeFunctors

variable {V} [BraidedCategory V] [MonoidalClosed V] [ModelCategory V] {H : HomotopyUnit V}
  {P : SuspensionAdjunction V}
  (S : StableEnvelopeFunctors V H P)

/-- `ψ_tri = N(Ω∞(-)^fib) ∘ (−)^tri`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 24 (§4.1).
Catalogue: ht-con-the-stable-envelope-functors-tri-perf. -/
def psiTri : EnrichedCat.{u + 1, u + 2, u + 1} V ⥤ SSet.{u + 1} := S.tri ⋙ S.underlying

/-- `ψ_perf = N(Ω∞(-)^fib) ∘ (−)^perf`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 24 (§4.1).
Catalogue: ht-con-the-stable-envelope-functors-tri-perf. -/
def psiPerf : EnrichedCat.{u + 1, u + 2, u + 1} V ⥤ SSet.{u + 1} := S.perf ⋙ S.underlying

/-- `ψ_tri ⟶ ψ_perf`, induced by `Âtri ⟶ Âperf`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 24 (§4.1).
Catalogue: ht-con-the-stable-envelope-functors-tri-perf. -/
def psiTriToPerf : S.psiTri ⟶ S.psiPerf := Functor.whiskerRight S.incl S.underlying

end StableEnvelopeFunctors

section Localized

variable [BraidedCategory V] [MonoidalClosed V] [ModelCategory V] {V} (H : HomotopyUnit V)
  {P : SuspensionAdjunction V}

/-- The image `loc(f) : loc x ⟶ loc y` in `h D` of a morphism `f`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 28.
Catalogue: ht-con-the-natural-transformation-id-m. -/
def locHom {C : Type (u + 2)} [Category.{u + 1} C] {D : SSet.{u + 2}} (loc : nerve C ⟶ D)
    {x y : C} (f : x ⟶ y) :
    SSet.hoObj (loc.app _ (nerveEquiv.symm x)) ⟶ SSet.hoObj (loc.app _ (nerveEquiv.symm y)) :=
  SSet.Truncated.HomotopyCategory.homMk ((nerve.edgeMk f).map loc).toTruncated

/-- `Ψ_tri, Ψ_perf : N(CatS)[W⁻¹] ⟶ N(SSet)[W⁻¹] ≃ Cat∞` induced by `ψ_tri, ψ_perf` (which invert
DK-equivalences): `Ψ ∘ loc ≃ loc ∘ N(ψ)` in `h Fun(N(CatS), Cat∞)`, with `Ψ_tri ⟶ Ψ_perf` whose
component at each `loc A` is, up to isomorphism of arrows, `locE(ψ_tri A ⟶ ψ_perf A)`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 24 (§4.1).
Catalogue: ht-con-induced-localized-functors-tri-perf. -/
structure LocalizedStableEnvelope (S : StableEnvelopeFunctors V H P) where
  /-- The ∞-category `N(CatS)[W⁻¹]`. -/
  D : SSet.{u + 2}
  /-- The localization map. -/
  loc : nerve (EnrichedCat.{u + 1, u + 2, u + 1} V) ⟶ D
  /-- `loc` is an ∞-localization at the DK-equivalences. -/
  isLocalization : SSet.IsInfinityLocalization
    (fun (X Y : EnrichedCat.{u + 1, u + 2, u + 1} V) (F : X ⟶ Y) =>
      IsDKEquivalence H (F : EnrichedFunctor V X Y)) loc
  /-- The ∞-category `N(SSet)[W⁻¹] ≃ Cat∞`. -/
  E : SSet.{u + 2}
  /-- The localization map of `N(SSet)`. -/
  locE : nerve SSet.{u + 1} ⟶ E
  /-- `locE` is an ∞-localization at the weak categorical equivalences. -/
  isLocalizationE : SSet.IsInfinityLocalization (fun _ _ f => SSet.IsWeakCategoricalEquivalence f)
    locE
  /-- `Ψ_tri`. -/
  psiTri : D ⟶ E
  /-- `Ψ_perf`. -/
  psiPerf : D ⟶ E
  /-- `Ψ_tri ∘ loc ≃ locE ∘ N(ψ_tri)`. -/
  facTri : Nonempty (SSet.hoObj (SSet.diagramVertex (loc ≫ psiTri)) ≅
    SSet.hoObj (SSet.diagramVertex (nerveMap S.psiTri ≫ locE)))
  /-- `Ψ_perf ∘ loc ≃ locE ∘ N(ψ_perf)`. -/
  facPerf : Nonempty (SSet.hoObj (SSet.diagramVertex (loc ≫ psiPerf)) ≅
    SSet.hoObj (SSet.diagramVertex (nerveMap S.psiPerf ≫ locE)))
  /-- The transformation `Ψ_tri ⟶ Ψ_perf`. -/
  toPerf : SSet.hoObj (SSet.diagramVertex psiTri) ⟶ SSet.hoObj (SSet.diagramVertex psiPerf)
  /-- At `loc A`, `toPerf` is isomorphic as an arrow to `locE(ψ_tri A ⟶ ψ_perf A)`. -/
  toPerf_app (A : EnrichedCat.{u + 1, u + 2, u + 1} V) :
    ∃ (eTri : SSet.hoObj ((SSet.evalAt E (loc.app _ (nerveEquiv.symm A))).app _
        (SSet.diagramVertex psiTri)) ≅ SSet.hoObj (locE.app _ (nerveEquiv.symm (S.psiTri.obj A))))
      (ePerf : SSet.hoObj ((SSet.evalAt E (loc.app _ (nerveEquiv.symm A))).app _
        (SSet.diagramVertex psiPerf)) ≅
          SSet.hoObj (locE.app _ (nerveEquiv.symm (S.psiPerf.obj A)))),
      eTri.inv ≫ (SSet.hoFunctor.map (SSet.evalAt E (loc.app _ (nerveEquiv.symm A)))).toFunctor.map
        toPerf ≫ ePerf.hom = locHom locE (S.psiTriToPerf.app A)

variable {H} {S : StableEnvelopeFunctors V H P}

/-- The part `Cat^ex` of `Cat∞` formed by the stable ∞-categories and the exact functors: the
simplices whose edges are, up to isomorphism of arrows in `h Cat∞`, the images of exact functors
between stable ∞-categories.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, Lemma 4.2. -/
def LocalizedStableEnvelope.exactPart (Ψ : LocalizedStableEnvelope H S) : Ψ.E.Subcomplex where
  obj n := {σ | ∀ i : ⦋1⦌ ⟶ n.unop, ∃ (X Y : SSet.{u + 1}) (f : X ⟶ Y),
    SSet.IsStableCategory X ∧ SSet.IsStableCategory Y ∧ SSet.IsExactFunctor f ∧
      Nonempty (Arrow.mk (SSet.Truncated.HomotopyCategory.homMk
        (SSet.Edge.mk' (Ψ.E.map i.op σ)).toTruncated) ≅ Arrow.mk (locHom Ψ.locE f))}
  map f σ hσ i := by
    have h := hσ (i ≫ f.unop)
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at h

/-- The composite `M = Ψ_tri ⋙ N(Υ)`: `upsilon` is `N(Υ)` on the stable ∞-categories and the exact
functors, followed by `N((L^H CatS)^fib) ≃ N(CatS)[W⁻¹]`, carried with the equivalence `M A ≃ Âtri`
(`Υ(C)` is only essentially small), natural in `A`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, equation (4.12).
Catalogue: ht-con-the-morita-triangulated-closure-functor-m. -/
structure MoritaClosure (Ψ : LocalizedStableEnvelope H S) where
  /-- `Ψ_tri` has values in the stable ∞-categories and the exact functors. -/
  range_le : SSet.Subcomplex.range Ψ.psiTri ≤ Ψ.exactPart
  /-- `N(Υ) : Cat^ex ⟶ N(CatS)[W⁻¹]`. -/
  upsilon : Ψ.exactPart.toSSet ⟶ Ψ.D
  /-- `M A ≃ Âtri` (Proposition 4.13). -/
  triIso (A : EnrichedCat.{u + 1, u + 2, u + 1} V) :
    SSet.hoObj ((SSet.Subcomplex.lift Ψ.psiTri range_le ≫ upsilon).app _
      (Ψ.loc.app _ (nerveEquiv.symm A))) ≅ SSet.hoObj (Ψ.loc.app _ (nerveEquiv.symm (S.tri.obj A)))
  /-- `triIso` is natural in `A` along the images `loc(F)` of spectral functors. -/
  triIso_natural {A B : EnrichedCat.{u + 1, u + 2, u + 1} V} (F : A ⟶ B) :
    (SSet.hoFunctor.map (SSet.Subcomplex.lift Ψ.psiTri range_le ≫ upsilon)).toFunctor.map
      (locHom Ψ.loc F) ≫ (triIso B).hom = (triIso A).hom ≫ locHom Ψ.loc (S.tri.map F)

/-- The composite `M = Ψ_tri ⋙ upsilon : N(CatS)[W⁻¹] ⟶ N(CatS)[W⁻¹]`.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, equation (4.12).
Catalogue: ht-con-the-morita-triangulated-closure-functor-m. -/
def MoritaClosure.M {Ψ : LocalizedStableEnvelope H S} (U : MoritaClosure Ψ) : Ψ.D ⟶ Ψ.D :=
  SSet.Subcomplex.lift Ψ.psiTri U.range_le ≫ U.upsilon

/-- `η : id ⟶ M`, `η_A = (M A ≃ Âtri)⁻¹ ∘ loc(A ⟶ Âtri)` with `A ⟶ Âtri` the Yoneda embedding.
See more: Blumberg–Gepner–Tabuada, Universal characterization of higher K-theory, p. 28.
Catalogue: ht-con-the-natural-transformation-id-m. -/
def MoritaClosure.eta {Ψ : LocalizedStableEnvelope H S} (U : MoritaClosure Ψ)
    (A : EnrichedCat.{u + 1, u + 2, u + 1} V) : SSet.hoObj (Ψ.loc.app _ (nerveEquiv.symm A)) ⟶
      SSet.hoObj (U.M.app _ (Ψ.loc.app _ (nerveEquiv.symm A))) :=
  locHom Ψ.loc (S.yoneda.app A) ≫ (U.triIso A).inv

end Localized

end CategoryTheory.SpectralCategory
