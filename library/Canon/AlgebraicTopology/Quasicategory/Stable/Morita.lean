import Canon.AlgebraicTopology.Quasicategory.Stable.Ind
import Canon.AlgebraicTopology.KTheory.StableCategory.Exact
import Canon.AlgebraicTopology.KTheory.StableCategory.Spectral
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.CategoryTheory.Enriched.Functor
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.GroupTheory.FreeAbelianGroup

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite HomotopicalAlgebra

noncomputable section

namespace SSet

abbrev funEx (A B : SSet.{u}) : ((ihom A).obj B).Subcomplex :=
  exactFunctors A B

abbrev CatPerf : Type (u + 2) :=
  ObjectProperty.FullSubcategory fun X : CatEx.{u, u + 1} Cardinal.aleph0 =>
    IsIdempotentComplete X.obj.obj

def moduleCategory (A : SSet.{u + 1}) :
    ((ihom A.op).obj infinityCategoryOfSpectra.{u}).Subcomplex :=
  funEx A.op infinityCategoryOfSpectra.{u}

def IsBiexact {A B E : SSet.{u}} (F : A ⊗ B ⟶ E) : Prop :=
  (∀ b, IsExactFunctor (lift (𝟙 A) (const b) ≫ F)) ∧
    ∀ a, IsExactFunctor (lift (const a) (𝟙 B) ≫ F)

abbrev PrLStCg : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun X : PrL.{w, u} =>
    IsStableCategory X.obj.obj ∧ IsCompactlyGeneratedPresentable.{w} X.obj.obj

def AreMoritaEquivalent (A B : SSet.{u}) : Prop :=
  IsStableCategory A ∧ IsStableCategory B ∧ ∃ (IA : IdempotentCompletion A)
    (IB : IdempotentCompletion B) (G : IA.carrier ⟶ IB.carrier), IsWeakCategoricalEquivalence G

def IsMoritaEquivalence {A B : SSet.{u}} (F : A ⟶ B) : Prop :=
  IsStableCategory A ∧ IsStableCategory B ∧ IsExactFunctor F ∧ ∃ (IA : IdempotentCompletion A)
    (IB : IdempotentCompletion B) (G : IA.carrier ⟶ IB.carrier),
    Nonempty (hoObj (diagramVertex (IA.incl ≫ G)) ≅ hoObj (diagramVertex (F ≫ IB.incl))) ∧
      IsWeakCategoricalEquivalence G

end SSet

namespace CategoryTheory.SpectralCategory

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [BraidedCategory V]
  [MonoidalClosed V]

def Modules (A : Type w) [EnrichedCategory V A] : Type (max w u v) :=
  EnrichedFunctor V Aᵒᵖ V

namespace Modules

variable {V} {A : Type w} [EnrichedCategory V A]


section Plumbing

theorem naturality_iff {M N : EnrichedFunctor V Aᵒᵖ V} (f : ∀ a, M.obj a ⟶ N.obj a)
    (x y : Aᵒᵖ) :
    ((𝟙_ (Center V)).2.β (x ⟶[V] y)).hom ≫ (M.map x y ⊗ₘ eHomEquiv V (f y)) ≫
        eComp V (M.obj x) (M.obj y) (N.obj y) =
        (eHomEquiv V (f x) ⊗ₘ N.map x y) ≫ eComp V (M.obj x) (N.obj x) (N.obj y) ↔
      M.map x y ≫ (ihom _).map (f y) = N.map x y ≫ (pre (f x)).app _ := by
  have hl : ((𝟙_ (Center V)).2.β (x ⟶[V] y)).hom ≫ (M.map x y ⊗ₘ eHomEquiv V (f y)) ≫
      eComp V (M.obj x) (M.obj y) (N.obj y) =
        (λ_ _).hom ≫ M.map x y ≫ eHomWhiskerLeft V (M.obj x) (f y) := by
    have hβ : ((𝟙_ (Center V)).2.β (x ⟶[V] y)).hom = (λ_ _).hom ≫ (ρ_ _).inv :=
      congrArg Iso.hom (Center.tensorUnit_β _)
    rw [hβ]
    change ((λ_ _).hom ≫ (ρ_ _).inv) ≫ ((M.map x y ⊗ₘ (eHomEquiv V (f y) : 𝟙_ V ⟶ _)) ≫
      eComp V (M.obj x) (M.obj y) (N.obj y)) = _
    rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, eHomWhiskerLeft,
      ← rightUnitor_inv_naturality_assoc (M.map x y)]
  have hr : (eHomEquiv V (f x) ⊗ₘ N.map x y) ≫ eComp V (M.obj x) (N.obj x) (N.obj y) =
      (λ_ _).hom ≫ N.map x y ≫ eHomWhiskerRight V (f x) (N.obj y) := by
    rw [MonoidalCategory.tensorHom_def', eHomWhiskerRight, leftUnitor_inv_naturality_assoc,
      Iso.hom_inv_id_assoc, Category.assoc]
  rw [hl, hr]
  refine (Iso.cancel_iso_hom_left _ _ _).trans ?_
  rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft, enrichedOrdinaryCategorySelf_eHomWhiskerRight]

omit [BraidedCategory V] in
theorem uncurry_eComp {P Q X Y Z : V} (f : P ⟶ (ihom X).obj Y) (g : Q ⟶ (ihom Y).obj Z) :
    uncurry ((f ⊗ₘ g) ≫ eComp V X Y Z) = (α_ X P Q).inv ≫ uncurry f ▷ Q ≫ uncurry g := by
  rw [uncurry_natural_left]
  change _ ≫ uncurry (MonoidalClosed.comp X Y Z) = _
  rw [MonoidalClosed.comp, uncurry_curry, compTranspose, uncurry_eq f, uncurry_eq g,
    MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_inv_naturality_middle_assoc, comp_whiskerRight, Category.assoc]
  rfl

end Plumbing

def homMk {M N : EnrichedFunctor V Aᵒᵖ V} (f : ∀ a, M.obj a ⟶ N.obj a)
    (hf : ∀ x y, M.map x y ≫ (ihom _).map (f y) = N.map x y ≫ (pre (f x)).app _) :
    VNatTrans M N where
  app a := eHomEquiv V (f a)
  naturality x y := (naturality_iff f x y).2 (hf x y)

def homApp {M N : EnrichedFunctor V Aᵒᵖ V} (α : VNatTrans M N) (a : Aᵒᵖ) :
    M.obj a ⟶ N.obj a :=
  (eHomEquiv V).symm (α.app a)

instance : Category (Modules V A) where
  Hom M N := VNatTrans (V := V) M N
  id M := homMk (fun a => 𝟙 (M.obj a)) fun x y => by
    simp only [Functor.map_id, pre_id, NatTrans.id_app]
  comp α β := homMk (fun a => homApp α a ≫ homApp β a) fun x y => by
    have hα := (naturality_iff (homApp α) x y).1 (by
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact α.naturality x y)
    have hβ := (naturality_iff (homApp β) x y).1 (by
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact β.naturality x y)
    rw [Functor.map_comp, reassoc_of% hα, ← (pre (homApp α x)).naturality, reassoc_of% hβ,
      pre_map, NatTrans.comp_app]
  id_comp α := by
    obtain ⟨app, nat⟩ := α
    simp only [homMk, homApp, Equiv.symm_apply_apply, Category.id_comp]
    congr 1
    funext a
    exact Equiv.apply_symm_apply _ _
  comp_id α := by
    obtain ⟨app, nat⟩ := α
    simp only [homMk, homApp, Equiv.symm_apply_apply, Category.comp_id]
    congr 1
    funext a
    exact Equiv.apply_symm_apply _ _
  assoc α β γ := by
    simp only [homMk, homApp, Equiv.symm_apply_apply, Category.assoc]

/-- The representable module `A(-, b)`, which is the value of the enriched Yoneda embedding at `b`:
its value at `x` is the mapping object `A(x, b)`, and `A` acts on it by composition. -/
def representable (b : A) : Modules V A where
  obj x := x.unop ⟶[V] b
  map x y := curry ((β_ _ _).hom ≫ eComp V y.unop x.unop b)
  map_id x := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    change _ = uncurry (MonoidalClosed.id _)
    rw [MonoidalClosed.id, uncurry_curry]
    refine (BraidedCategory.braiding_naturality_right_assoc _ (eId V x.unop) _).trans ?_
    rw [braiding_tensorUnit_right, Category.assoc, e_id_comp, Category.comp_id]
  map_comp x y z := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    refine Eq.trans ?_ (uncurry_eComp _ _).symm
    rw [uncurry_curry, uncurry_curry, eComp_op_eq, BraidedCategory.braiding_naturality_right_assoc,
      comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      BraidedCategory.braiding_naturality_left_assoc, ← e_assoc']
    simp only [BraidedCategory.braiding_tensor_right_hom, BraidedCategory.braiding_tensor_left_hom,
      Category.assoc]
    rfl

end Modules

variable [CategoryWithWeakEquivalences V]

def pointwiseWeakEquivalences (A : Type w) [EnrichedCategory V A] :
    MorphismProperty (Modules V A) := fun _ _ α => ∀ a : Aᵒᵖ,
  WeakEquivalence (Modules.homApp α a)

abbrev DerivedCategory (A : Type w) [EnrichedCategory V A] : Type _ :=
  (pointwiseWeakEquivalences V A).Localization

end CategoryTheory.SpectralCategory

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

def grothendieckRelations (E : C → C → C → Prop) :
    AddSubgroup (FreeAbelianGroup (_root_.Quotient (isIsomorphicSetoid C))) :=
  AddSubgroup.closure {r | ∃ X Y Z, E X Y Z ∧
    r = .of (_root_.Quotient.mk _ X) - .of (_root_.Quotient.mk _ Y) + .of (_root_.Quotient.mk _ Z)}

abbrev GrothendieckGroup (E : C → C → C → Prop) : Type u :=
  FreeAbelianGroup (_root_.Quotient (isIsomorphicSetoid C)) ⧸ grothendieckRelations E

def GrothendieckGroup.eulerChar (E : C → C → C → Prop) (X : C) : GrothendieckGroup E :=
  QuotientAddGroup.mk (FreeAbelianGroup.of (_root_.Quotient.mk _ X))

end CategoryTheory
