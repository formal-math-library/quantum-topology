import Canon.CategoryTheory.Enriched.FunctorCategory
import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.CategoryTheory.Enriched.Opposite
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Monoidal.Opposite


universe w u v

open CategoryTheory MonoidalCategory BraidedCategory Opposite MonoidalOpposite

attribute [local instance] MonoidalClosed.enrichedCategorySelf

namespace CategoryTheory

section OfEnds

open BraidedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {D : Type w} [EnrichedCategory V D] {M : Type v} [EnrichedCategory V M]

theorem FreeCocompletion.tensorHom_eComp_assoc {P Q R : V} {W X Y Z : M}
    (f : P ⟶ (W ⟶[V] X)) (g : Q ⟶ (X ⟶[V] Y)) (h : R ⟶ (Y ⟶[V] Z)) :
    (((f ⊗ₘ g) ≫ eComp V W X Y) ⊗ₘ h) ≫ eComp V W Y Z =
      (α_ P Q R).hom ≫ (f ⊗ₘ ((g ⊗ₘ h) ≫ eComp V X Y Z)) ≫ eComp V W X Z := by
  have h₁ : ((f ⊗ₘ g) ≫ eComp V W X Y) ⊗ₘ h = ((f ⊗ₘ g) ⊗ₘ h) ≫ eComp V W X Y ▷ _ := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have h₂ : f ⊗ₘ ((g ⊗ₘ h) ≫ eComp V X Y Z) = (f ⊗ₘ (g ⊗ₘ h)) ≫ _ ◁ eComp V X Y Z := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h₁, h₂, Category.assoc, Category.assoc, ← e_assoc, ← associator_naturality_assoc,
    Iso.hom_inv_id_assoc]

theorem FreeCocompletion.eId_tensorHom_eComp {K : V} {X Y : M} (k : K ⟶ (X ⟶[V] Y)) :
    (eId V X ⊗ₘ k) ≫ eComp V X X Y = (λ_ K).hom ≫ k := by
  rw [tensorHom_def', Category.assoc, (Iso.inv_comp_eq _).1 (e_id_comp V X Y), Category.comp_id,
    leftUnitor_naturality]

theorem FreeCocompletion.tensorHom_eId_eComp {K : V} {X Y : M} (k : K ⟶ (X ⟶[V] Y)) :
    (k ⊗ₘ eId V Y) ≫ eComp V X Y Y = (ρ_ K).hom ≫ k := by
  rw [tensorHom_def, Category.assoc, (Iso.inv_comp_eq _).1 (e_comp_id V X Y), Category.comp_id,
    rightUnitor_naturality]

theorem FreeCocompletion.whiskerRight_tensorHom_comp {P P' Q Q' R S : V} (a : P ⟶ P')
    (b : P' ⟶ Q') (c : Q ⟶ R) (e : Q' ⊗ R ⟶ S) : a ▷ Q ≫ (b ⊗ₘ c) ≫ e = ((a ≫ b) ⊗ₘ c) ≫ e := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

theorem FreeCocompletion.whiskerLeft_tensorHom_comp {P Q Q' R R' S : V} (a : Q ⟶ Q')
    (b : P ⟶ R) (c : Q' ⟶ R') (e : R ⊗ R' ⟶ S) : P ◁ a ≫ (b ⊗ₘ c) ≫ e = (b ⊗ₘ (a ≫ c)) ≫ e := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

theorem FreeCocompletion.comp_naturality [BraidedCategory V] {A B : V}
    {F G H : EnrichedFunctor V D M}
    (s : ∀ d, A ⟶ (F.obj d ⟶[V] G.obj d)) (t : ∀ d, B ⟶ (G.obj d ⟶[V] H.obj d))
    (hs : ∀ X Y : D, (β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ s Y) ≫ eComp V _ _ _ =
      (s X ⊗ₘ G.map X Y) ≫ eComp V _ _ _)
    (ht : ∀ X Y : D, (β_ B (X ⟶[V] Y)).hom ≫ (G.map X Y ⊗ₘ t Y) ≫ eComp V _ _ _ =
      (t X ⊗ₘ H.map X Y) ≫ eComp V _ _ _) (X Y : D) :
    (β_ (A ⊗ B) (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ ((s Y ⊗ₘ t Y) ≫ eComp V _ _ _)) ≫
        eComp V _ _ _ =
      (((s X ⊗ₘ t X) ≫ eComp V _ _ _) ⊗ₘ H.map X Y) ≫ eComp V _ _ _ := by
  rw [← Iso.inv_hom_id_assoc (α_ _ _ _) (_ ≫ eComp V _ _ _),
    ← FreeCocompletion.tensorHom_eComp_assoc, braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [FreeCocompletion.whiskerRight_tensorHom_comp, hs X Y,
    FreeCocompletion.tensorHom_eComp_assoc, Iso.inv_hom_id_assoc,
    FreeCocompletion.whiskerLeft_tensorHom_comp, ht X Y, FreeCocompletion.tensorHom_eComp_assoc]

theorem FreeCocompletion.id_naturality [BraidedCategory V] (F : EnrichedFunctor V D M)
    (X Y : D) :
    (β_ (𝟙_ V) (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ eId V (F.obj Y)) ≫ eComp V _ _ _ =
      (eId V (F.obj X) ⊗ₘ F.map X Y) ≫ eComp V _ _ _ := by
  rw [FreeCocompletion.tensorHom_eId_eComp, FreeCocompletion.eId_tensorHom_eComp,
    braiding_rightUnitor_assoc]

theorem FreeCocompletion.unit_left_aux {E E' : V} {X Y : M} (i : 𝟙_ V ⟶ E')
    (p : E' ⟶ (X ⟶[V] X)) (q : E ⟶ (X ⟶[V] Y)) (hi : i ≫ p = eId V X) :
    (λ_ E).inv ≫ i ▷ E ≫ (p ⊗ₘ q) ≫ eComp V X X Y = q := by
  rw [FreeCocompletion.whiskerRight_tensorHom_comp, hi, FreeCocompletion.eId_tensorHom_eComp,
    Iso.inv_hom_id_assoc]

theorem FreeCocompletion.unit_right_aux {E E' : V} {X Y : M} (i : 𝟙_ V ⟶ E')
    (p : E ⟶ (X ⟶[V] Y)) (q : E' ⟶ (Y ⟶[V] Y)) (hi : i ≫ q = eId V Y) :
    (ρ_ E).inv ≫ E ◁ i ≫ (p ⊗ₘ q) ≫ eComp V X Y Y = p := by
  rw [FreeCocompletion.whiskerLeft_tensorHom_comp, hi, FreeCocompletion.tensorHom_eId_eComp,
    Iso.inv_hom_id_assoc]

theorem FreeCocompletion.assoc_aux {E₁ E₂ E₃ E₁₂ E₂₃ : V} {W X Y Z : M}
    (p₁ : E₁ ⟶ (W ⟶[V] X)) (p₂ : E₂ ⟶ (X ⟶[V] Y)) (p₃ : E₃ ⟶ (Y ⟶[V] Z))
    (c₁₂ : E₁ ⊗ E₂ ⟶ E₁₂) (q₁₂ : E₁₂ ⟶ (W ⟶[V] Y))
    (h₁₂ : c₁₂ ≫ q₁₂ = (p₁ ⊗ₘ p₂) ≫ eComp V W X Y)
    (c₂₃ : E₂ ⊗ E₃ ⟶ E₂₃) (q₂₃ : E₂₃ ⟶ (X ⟶[V] Z))
    (h₂₃ : c₂₃ ≫ q₂₃ = (p₂ ⊗ₘ p₃) ≫ eComp V X Y Z) :
    (α_ E₁ E₂ E₃).inv ≫ c₁₂ ▷ E₃ ≫ (q₁₂ ⊗ₘ p₃) ≫ eComp V W Y Z =
      E₁ ◁ c₂₃ ≫ (p₁ ⊗ₘ q₂₃) ≫ eComp V W X Z := by
  rw [FreeCocompletion.whiskerRight_tensorHom_comp, h₁₂, FreeCocompletion.tensorHom_eComp_assoc,
    Iso.inv_hom_id_assoc, FreeCocompletion.whiskerLeft_tensorHom_comp, h₂₃]

variable [BraidedCategory V]

noncomputable def FreeCocompletion.endLift {F G : EnrichedFunctor V D M} [HasEnrichedEnd F G]
    {A : V} (σ : GradedNatTrans ((Center.ofBraided V).obj A) F G) : A ⟶ enrichedEnd F G :=
  (enrichedNatTransYoneda F G).representableBy.homEquiv.symm σ

theorem FreeCocompletion.endLift_π {F G : EnrichedFunctor V D M} [HasEnrichedEnd F G]
    {A : V} (σ : GradedNatTrans ((Center.ofBraided V).obj A) F G) (d : D) :
    FreeCocompletion.endLift σ ≫ enrichedEnd.π F G d = (σ.app d : A ⟶ _) := by
  have key : (enrichedNatTransYoneda F G).representableBy.homEquiv
      (FreeCocompletion.endLift σ) = σ :=
    (enrichedNatTransYoneda F G).representableBy.homEquiv.apply_symm_apply σ
  exact congrArg (fun τ : GradedNatTrans ((Center.ofBraided V).obj A) F G => τ.app d)
    (((enrichedNatTransYoneda F G).representableBy.homEquiv_eq _).symm.trans key)

theorem FreeCocompletion.enrichedEnd_ext {F G : EnrichedFunctor V D M} [HasEnrichedEnd F G]
    {A : V} {f g : A ⟶ enrichedEnd F G}
    (h : ∀ d, f ≫ enrichedEnd.π F G d = g ≫ enrichedEnd.π F G d) : f = g := by
  apply (enrichedNatTransYoneda F G).representableBy.homEquiv.injective
  rw [(enrichedNatTransYoneda F G).representableBy.homEquiv_eq f,
    (enrichedNatTransYoneda F G).representableBy.homEquiv_eq g]
  exact GradedNatTrans.ext (funext h)

end OfEnds

section Free

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V]

def EnrichedFunctor.act {D : Type w} [EnrichedCategory V D] (F : EnrichedFunctor V D V)
    (c d : D) : F.obj c ⊗ (c ⟶[V] d) ⟶ F.obj d :=
  MonoidalClosed.uncurry (F.map c d)

end Free

section Simplicial

open SimplicialCategory

variable (C : Type u) [Category.{v} C] [SimplicialCategory C] [MonoidalCategory C]

structure SimplicialCategory.WeaklyCompatibleMonoidal where
  tensorHom (X X' Y Y' : C) : sHom X X' ⊗ sHom Y Y' ⟶ sHom (X ⊗ Y) (X' ⊗ Y')
  eHomEquiv_tensorHom {X X' Y Y' : C} (f : X ⟶ X') (g : Y ⟶ Y') : eHomEquiv SSet.{v} (f ⊗ₘ g) =
    (λ_ _).inv ≫ (eHomEquiv SSet.{v} f ⊗ₘ eHomEquiv SSet.{v} g) ≫ tensorHom X X' Y Y'
  tensorHom_comp (X X' X'' Y Y' Y'' : C) :
    (eComp SSet.{v} X X' X'' ⊗ₘ eComp SSet.{v} Y Y' Y'') ≫ tensorHom X X'' Y Y'' =
      tensorμ _ _ _ _ ≫ (tensorHom X X' Y Y' ⊗ₘ tensorHom X' X'' Y' Y'') ≫
        eComp SSet.{v} (X ⊗ Y) (X' ⊗ Y') (X'' ⊗ Y'')
  associator_naturality (X X' Y Y' Z Z' : C) :
    (tensorHom X X' Y Y' ▷ _) ≫ tensorHom (X ⊗ Y) (X' ⊗ Y') Z Z' ≫
        eHomWhiskerLeft SSet.{v} _ (α_ X' Y' Z').hom =
      (α_ _ _ _).hom ≫ (_ ◁ tensorHom Y Y' Z Z') ≫ tensorHom X X' (Y ⊗ Z) (Y' ⊗ Z') ≫
        eHomWhiskerRight SSet.{v} (α_ X Y Z).hom _
  leftUnitor_naturality (X X' : C) : (λ_ _).inv ≫ (eId SSet.{v} (𝟙_ C) ▷ _) ≫
      tensorHom _ _ X X' ≫ eHomWhiskerLeft SSet.{v} _ (λ_ X').hom =
    eHomWhiskerRight SSet.{v} (λ_ X).hom X'
  rightUnitor_naturality (X X' : C) : (ρ_ _).inv ≫ (_ ◁ eId SSet.{v} (𝟙_ C)) ≫
      tensorHom X X' _ _ ≫ eHomWhiskerLeft SSet.{v} _ (ρ_ X').hom =
    eHomWhiskerRight SSet.{v} (ρ_ X).hom X'

structure SimplicialCategory.WeaklyCompatibleSymmetric [SymmetricCategory C]
    extends SimplicialCategory.WeaklyCompatibleMonoidal C where
  braiding_naturality (X X' Y Y' : C) :
    tensorHom X X' Y Y' ≫ eHomWhiskerLeft SSet.{v} _ (β_ X' Y').hom =
      (β_ _ _).hom ≫ tensorHom Y Y' X X' ≫ eHomWhiskerRight SSet.{v} (β_ X Y).hom _

variable {C}

def SimplicialCategory.WeaklyCompatibleMonoidal.evRight (h : WeaklyCompatibleMonoidal C)
    [MonoidalClosed C] (X Y Z : C) : sHom Z ((ihom Y).obj X) ⟶ sHom (Y ⊗ Z) X :=
  (λ_ _).inv ≫ (eId SSet.{v} Y ▷ _) ≫ h.tensorHom Y Y Z _ ≫
    eHomWhiskerLeft SSet.{v} _ ((ihom.ev Y).app X)

def SimplicialCategory.WeaklyCompatibleMonoidal.evLeft (h : WeaklyCompatibleMonoidal C)
    [MonoidalClosed Cᴹᵒᵖ] (X Y Z : C) :
    sHom Z (unmop ((ihom (mop Y)).obj (mop X))) ⟶ sHom (Z ⊗ Y) X :=
  (ρ_ _).inv ≫ (_ ◁ eId SSet.{v} Y) ≫ h.tensorHom Z _ Y Y ≫
    eHomWhiskerLeft SSet.{v} _ ((ihom.ev (mop Y)).app (mop X)).unmop

variable (C)

structure SimplicialCategory.CompatibleClosedMonoidal [MonoidalClosed C] [MonoidalClosed Cᴹᵒᵖ]
    extends SimplicialCategory.WeaklyCompatibleMonoidal C where
  isIso_evRight (X Y Z : C) : IsIso (toWeaklyCompatibleMonoidal.evRight X Y Z)
  isIso_evLeft (X Y Z : C) : IsIso (toWeaklyCompatibleMonoidal.evLeft X Y Z)

structure SimplicialCategory.CompatibleClosedSymmetric [SymmetricCategory C] [MonoidalClosed C]
    [MonoidalClosed Cᴹᵒᵖ] extends SimplicialCategory.WeaklyCompatibleSymmetric C,
    SimplicialCategory.CompatibleClosedMonoidal C

end Simplicial

end CategoryTheory
