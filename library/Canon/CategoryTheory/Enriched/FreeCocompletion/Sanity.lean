import Canon.CategoryTheory.Enriched.FreeCocompletion
import Canon.CategoryTheory.Enriched.FunctorCategory.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

universe w u v

open CategoryTheory MonoidalCategory Limits Opposite MonoidalOpposite SimplicialCategory

attribute [local instance] MonoidalClosed.enrichedCategorySelf

namespace CategoryTheory.FreeCocompletionSanity

section Plumbing

open BraidedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {D : Type w} [EnrichedCategory V D] {M : Type v} [EnrichedCategory V M]

/-- Composing in `M` after tensoring is associative. -/
theorem tensorHom_eComp_assoc {P Q R : V} {W X Y Z : M} (f : P ⟶ (W ⟶[V] X))
    (g : Q ⟶ (X ⟶[V] Y)) (h : R ⟶ (Y ⟶[V] Z)) :
    (((f ⊗ₘ g) ≫ eComp V W X Y) ⊗ₘ h) ≫ eComp V W Y Z =
      (α_ P Q R).hom ≫ (f ⊗ₘ ((g ⊗ₘ h) ≫ eComp V X Y Z)) ≫ eComp V W X Z := by
  have h₁ : ((f ⊗ₘ g) ≫ eComp V W X Y) ⊗ₘ h = ((f ⊗ₘ g) ⊗ₘ h) ≫ eComp V W X Y ▷ _ := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
  have h₂ : f ⊗ₘ ((g ⊗ₘ h) ≫ eComp V X Y Z) = (f ⊗ₘ (g ⊗ₘ h)) ≫ _ ◁ eComp V X Y Z := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
  rw [h₁, h₂, Category.assoc, Category.assoc, ← e_assoc, ← associator_naturality_assoc,
    Iso.hom_inv_id_assoc]

/-- Composing with an identity of `M` on the left. -/
theorem eId_tensorHom_eComp {K : V} {X Y : M} (k : K ⟶ (X ⟶[V] Y)) :
    (eId V X ⊗ₘ k) ≫ eComp V X X Y = (λ_ K).hom ≫ k := by
  rw [tensorHom_def', Category.assoc, (Iso.inv_comp_eq _).1 (e_id_comp V X Y), Category.comp_id,
    leftUnitor_naturality]

/-- Composing with an identity of `M` on the right. -/
theorem tensorHom_eId_eComp {K : V} {X Y : M} (k : K ⟶ (X ⟶[V] Y)) :
    (k ⊗ₘ eId V Y) ≫ eComp V X Y Y = (ρ_ K).hom ≫ k := by
  rw [tensorHom_def, Category.assoc, (Iso.inv_comp_eq _).1 (e_comp_id V X Y), Category.comp_id,
    rightUnitor_naturality]

/-- A right whiskering followed by a tensor product of maps. -/
theorem whiskerRight_tensorHom_comp {P P' Q Q' R S : V} (a : P ⟶ P') (b : P' ⟶ Q')
    (c : Q ⟶ R) (e : Q' ⊗ R ⟶ S) : a ▷ Q ≫ (b ⊗ₘ c) ≫ e = ((a ≫ b) ⊗ₘ c) ≫ e := by
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- A left whiskering followed by a tensor product of maps. -/
theorem whiskerLeft_tensorHom_comp {P Q Q' R R' S : V} (a : Q ⟶ Q') (b : P ⟶ R)
    (c : Q' ⟶ R') (e : R ⊗ R' ⟶ S) : P ◁ a ≫ (b ⊗ₘ c) ≫ e = (b ⊗ₘ (a ≫ c)) ≫ e := by
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp]

/-- The left unit law, componentwise. -/
theorem unit_left_aux {E E' : V} {X Y : M} (i : 𝟙_ V ⟶ E') (p : E' ⟶ (X ⟶[V] X))
    (q : E ⟶ (X ⟶[V] Y)) (hi : i ≫ p = eId V X) :
    (λ_ E).inv ≫ i ▷ E ≫ (p ⊗ₘ q) ≫ eComp V X X Y = q := by
  rw [whiskerRight_tensorHom_comp, hi, eId_tensorHom_eComp, Iso.inv_hom_id_assoc]

/-- The right unit law, componentwise. -/
theorem unit_right_aux {E E' : V} {X Y : M} (i : 𝟙_ V ⟶ E') (p : E ⟶ (X ⟶[V] Y))
    (q : E' ⟶ (Y ⟶[V] Y)) (hi : i ≫ q = eId V Y) :
    (ρ_ E).inv ≫ E ◁ i ≫ (p ⊗ₘ q) ≫ eComp V X Y Y = p := by
  rw [whiskerLeft_tensorHom_comp, hi, tensorHom_eId_eComp, Iso.inv_hom_id_assoc]

/-- Associativity, componentwise. -/
theorem assoc_aux {E₁ E₂ E₃ E₁₂ E₂₃ : V} {W X Y Z : M} (p₁ : E₁ ⟶ (W ⟶[V] X))
    (p₂ : E₂ ⟶ (X ⟶[V] Y)) (p₃ : E₃ ⟶ (Y ⟶[V] Z)) (c₁₂ : E₁ ⊗ E₂ ⟶ E₁₂)
    (q₁₂ : E₁₂ ⟶ (W ⟶[V] Y)) (h₁₂ : c₁₂ ≫ q₁₂ = (p₁ ⊗ₘ p₂) ≫ eComp V W X Y)
    (c₂₃ : E₂ ⊗ E₃ ⟶ E₂₃) (q₂₃ : E₂₃ ⟶ (X ⟶[V] Z))
    (h₂₃ : c₂₃ ≫ q₂₃ = (p₂ ⊗ₘ p₃) ≫ eComp V X Y Z) :
    (α_ E₁ E₂ E₃).inv ≫ c₁₂ ▷ E₃ ≫ (q₁₂ ⊗ₘ p₃) ≫ eComp V W Y Z =
      E₁ ◁ c₂₃ ≫ (p₁ ⊗ₘ q₂₃) ≫ eComp V W X Z := by
  rw [whiskerRight_tensorHom_comp, h₁₂, tensorHom_eComp_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_tensorHom_comp, h₂₃]

variable [BraidedCategory V]

/-- The identity `A`-graded transformation, componentwise `eId`. -/
def gradedNatTransId (F : EnrichedFunctor V D M) :
    GradedNatTrans ((Center.ofBraided V).obj (𝟙_ V)) F F where
  app d := eId V (F.obj d)
  naturality X Y := by
    change (β_ (𝟙_ V) (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ eId V (F.obj Y)) ≫ eComp V _ _ _ =
      (eId V (F.obj X) ⊗ₘ F.map X Y) ≫ eComp V _ _ _
    rw [tensorHom_eId_eComp, eId_tensorHom_eComp, braiding_rightUnitor_assoc]

/-- The componentwise composite of two graded families that are `V`-natural is
`V`-natural. -/
theorem comp_naturality {A B : V} {F G H : EnrichedFunctor V D M}
    (s : ∀ d, A ⟶ (F.obj d ⟶[V] G.obj d)) (t : ∀ d, B ⟶ (G.obj d ⟶[V] H.obj d))
    (hs : ∀ X Y : D, (β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ s Y) ≫ eComp V _ _ _ =
      (s X ⊗ₘ G.map X Y) ≫ eComp V _ _ _)
    (ht : ∀ X Y : D, (β_ B (X ⟶[V] Y)).hom ≫ (G.map X Y ⊗ₘ t Y) ≫ eComp V _ _ _ =
      (t X ⊗ₘ H.map X Y) ≫ eComp V _ _ _) (X Y : D) :
    (β_ (A ⊗ B) (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ ((s Y ⊗ₘ t Y) ≫ eComp V _ _ _)) ≫
        eComp V _ _ _ =
      (((s X ⊗ₘ t X) ≫ eComp V _ _ _) ⊗ₘ H.map X Y) ≫ eComp V _ _ _ := by
  rw [← Iso.inv_hom_id_assoc (α_ _ _ _) (_ ≫ eComp V _ _ _), ← tensorHom_eComp_assoc,
    braiding_tensor_left_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [whiskerRight_tensorHom_comp, hs X Y, tensorHom_eComp_assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_tensorHom_comp, ht X Y, tensorHom_eComp_assoc]

/-- The composite of an `A`-graded and a `B`-graded transformation, `A ⊗ B`-graded,
componentwise the composition of `M`. -/
def gradedNatTransComp {A B : V} {F G H : EnrichedFunctor V D M}
    (σ : GradedNatTrans ((Center.ofBraided V).obj A) F G)
    (τ : GradedNatTrans ((Center.ofBraided V).obj B) G H) :
    GradedNatTrans ((Center.ofBraided V).obj (A ⊗ B)) F H where
  app d := (σ.app d ⊗ₘ τ.app d) ≫ eComp V _ _ _
  naturality X Y := comp_naturality (A := A) (B := B) σ.app τ.app σ.naturality τ.naturality X Y

/-- The components of `gradedNatTransId`. -/
theorem gradedNatTransId_app (F : EnrichedFunctor V D M) (d : D) :
    ((gradedNatTransId F).app d : 𝟙_ V ⟶ _) = eId V (F.obj d) := rfl

/-- The components of `gradedNatTransComp`. -/
theorem gradedNatTransComp_app {A B : V} {F G H : EnrichedFunctor V D M}
    (σ : GradedNatTrans ((Center.ofBraided V).obj A) F G)
    (τ : GradedNatTrans ((Center.ofBraided V).obj B) G H) (d : D) :
    (gradedNatTransComp σ τ).app d =
      ((σ.app d : A ⟶ _) ⊗ₘ (τ.app d : B ⟶ _)) ≫ eComp V _ _ _ := rfl

/-- The map into an enriched end induced by an `A`-graded transformation. -/
noncomputable def enrichedEndLift {F G : EnrichedFunctor V D M} [HasEnrichedEnd F G] {A : V}
    (σ : GradedNatTrans ((Center.ofBraided V).obj A) F G) : A ⟶ enrichedEnd F G :=
  (enrichedNatTransYoneda F G).representableBy.homEquiv.symm σ

/-- The map induced into an enriched end has the given components. -/
theorem enrichedEndLift_π {F G : EnrichedFunctor V D M} [HasEnrichedEnd F G] {A : V}
    (σ : GradedNatTrans ((Center.ofBraided V).obj A) F G) (d : D) :
    enrichedEndLift σ ≫ enrichedEnd.π F G d = (σ.app d : A ⟶ _) := by
  have key : (enrichedNatTransYoneda F G).representableBy.homEquiv (enrichedEndLift σ) = σ :=
    (enrichedNatTransYoneda F G).representableBy.homEquiv.apply_symm_apply σ
  exact congrArg (fun τ : GradedNatTrans ((Center.ofBraided V).obj A) F G => τ.app d)
    (((enrichedNatTransYoneda F G).representableBy.homEquiv_eq _).symm.trans key)

/-- Maps into an enriched end are determined by their projections. -/
theorem enrichedEnd_ext {F G : EnrichedFunctor V D M} [HasEnrichedEnd F G] {A : V}
    {f g : A ⟶ enrichedEnd F G}
    (h : ∀ d, f ≫ enrichedEnd.π F G d = g ≫ enrichedEnd.π F G d) : f = g := by
  apply (enrichedNatTransYoneda F G).representableBy.homEquiv.injective
  rw [(enrichedNatTransYoneda F G).representableBy.homEquiv_eq f,
    (enrichedNatTransYoneda F G).representableBy.homEquiv_eq g]
  exact GradedNatTrans.ext (funext h)

/-- The universal wedge of an enriched end, as a graded transformation. -/
noncomputable def enrichedEndWedge (F G : EnrichedFunctor V D M) [HasEnrichedEnd F G] :
    GradedNatTrans ((Center.ofBraided V).obj (enrichedEnd F G)) F G :=
  (enrichedNatTransYoneda F G).reprx

/-- The components of the universal wedge are the projections. -/
theorem enrichedEndWedge_app (F G : EnrichedFunctor V D M) [HasEnrichedEnd F G] (d : D) :
    ((enrichedEndWedge F G).app d : enrichedEnd F G ⟶ _) = enrichedEnd.π F G d := rfl

variable (V D M) in
/-- When all the ends exist, the `V`-functor category structure on `V`-functors
`D ⥤ M`, composition and identities induced on the ends by those of `M`. -/
noncomputable def enrichedFunctorCategoryOfEnds
    [∀ F G : EnrichedFunctor V D M, HasEnrichedEnd F G] :
    EnrichedFunctorCategory V D M where
  comp F G H := enrichedEndLift (A := enrichedEnd F G ⊗ enrichedEnd G H)
    (gradedNatTransComp (A := enrichedEnd F G) (B := enrichedEnd G H) (enrichedEndWedge F G)
      (enrichedEndWedge G H))
  comp_π F G H d := enrichedEndLift_π _ d
  id F := enrichedEndLift (A := 𝟙_ V) (gradedNatTransId F)
  id_π F d := enrichedEndLift_π _ d
  id_comp F G := enrichedEnd_ext fun d => by
    simp only [Category.assoc, enrichedEndLift_π, Category.id_comp]
    exact unit_left_aux _ (enrichedEnd.π F F d) (enrichedEnd.π F G d) (enrichedEndLift_π _ d)
  comp_id F G := enrichedEnd_ext fun d => by
    simp only [Category.assoc, enrichedEndLift_π, Category.id_comp]
    exact unit_right_aux _ (enrichedEnd.π F G d) (enrichedEnd.π G G d) (enrichedEndLift_π _ d)
  assoc F G H K := enrichedEnd_ext fun d => by
    simp only [Category.assoc, enrichedEndLift_π]
    exact assoc_aux (enrichedEnd.π F G d) (enrichedEnd.π G H d) (enrichedEnd.π H K d) _
      (enrichedEnd.π F H d) (enrichedEndLift_π _ d) _ (enrichedEnd.π G K d)
      (enrichedEndLift_π _ d)

section Limits

variable [MonoidalClosed V] [HasLimits V] (F G : EnrichedFunctor V D M)

/-- The product `∏_d M(Fd, Gd)` of which the end is an equalizer. -/
noncomputable abbrev endSource : V := ∏ᶜ fun d : D => (F.obj d ⟶[V] G.obj d)

/-- The product `∏_{d, d'} [D(d, d'), M(Fd, Gd')]`. -/
noncomputable abbrev endTarget : V :=
  ∏ᶜ fun p : D × D => (ihom (p.1 ⟶[V] p.2)).obj (F.obj p.1 ⟶[V] G.obj p.2)

/-- The action of `D` through `F`. -/
noncomputable def endLeft : endSource F G ⟶ endTarget F G :=
  Pi.lift fun p => MonoidalClosed.curry
    ((F.map p.1 p.2 ⊗ₘ Pi.π (fun d : D => (F.obj d ⟶[V] G.obj d)) p.2) ≫ eComp V _ _ _)

/-- The action of `D` through `G`. -/
noncomputable def endRight : endSource F G ⟶ endTarget F G :=
  Pi.lift fun p => MonoidalClosed.curry ((β_ _ _).inv ≫
    (Pi.π (fun d : D => (F.obj d ⟶[V] G.obj d)) p.1 ⊗ₘ G.map p.1 p.2) ≫ eComp V _ _ _)

/-- A family `A ⟶ M(Fd, Gd)` is a `V`-wedge iff it equalizes `endLeft` and
`endRight`. -/
theorem endWedge_iff {A : V} (f : A ⟶ endSource F G) :
    (∀ X Y : D, (β_ A (X ⟶[V] Y)).hom ≫
        (F.map X Y ⊗ₘ (f ≫ Pi.π (fun d : D => (F.obj d ⟶[V] G.obj d)) Y)) ≫ eComp V _ _ _ =
      ((f ≫ Pi.π (fun d : D => (F.obj d ⟶[V] G.obj d)) X) ⊗ₘ G.map X Y) ≫ eComp V _ _ _) ↔
      f ≫ endLeft F G = f ≫ endRight F G := by
  have key : ∀ X Y : D, ((β_ A (X ⟶[V] Y)).hom ≫
        (F.map X Y ⊗ₘ (f ≫ Pi.π (fun d : D => (F.obj d ⟶[V] G.obj d)) Y)) ≫ eComp V _ _ _ =
      ((f ≫ Pi.π (fun d : D => (F.obj d ⟶[V] G.obj d)) X) ⊗ₘ G.map X Y) ≫ eComp V _ _ _) ↔
      f ≫ endLeft F G ≫ Pi.π _ (X, Y) = f ≫ endRight F G ≫ Pi.π _ (X, Y) := fun X Y => by
    rw [endLeft, endRight, Pi.lift_π, Pi.lift_π, ← MonoidalClosed.curry_natural_left,
      ← MonoidalClosed.curry_natural_left, MonoidalClosed.curry_injective.eq_iff,
      whiskerLeft_tensorHom_comp, braiding_inv_naturality_right_assoc,
      whiskerRight_tensorHom_comp, ← Iso.eq_inv_comp]
  constructor
  · intro h
    exact Pi.hom_ext _ _ fun p => by
      simp only [Category.assoc]
      exact (key p.1 p.2).1 (h p.1 p.2)
  · intro h X Y
    exact (key X Y).2 (by rw [reassoc_of% h])

/-- The `V`-wedge of a map into the equalizer. -/
noncomputable def wedgeOfHom {A : V} (f : A ⟶ equalizer (endLeft F G) (endRight F G)) :
    GradedNatTrans ((Center.ofBraided V).obj A) F G where
  app d := f ≫ equalizer.ι _ _ ≫ Pi.π (fun d : D => (F.obj d ⟶[V] G.obj d)) d
  naturality X Y := by
    have h := (endWedge_iff F G (f ≫ equalizer.ι _ _)).2
      (by rw [Category.assoc, Category.assoc, equalizer.condition])
    simp only [Category.assoc] at h
    exact h X Y

/-- The map into the equalizer of a `V`-wedge given as a family. -/
noncomputable def liftOfFamily {A : V} (s : ∀ d, A ⟶ (F.obj d ⟶[V] G.obj d))
    (hs : ∀ X Y : D, (β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ s Y) ≫ eComp V _ _ _ =
      (s X ⊗ₘ G.map X Y) ≫ eComp V _ _ _) :
    A ⟶ equalizer (endLeft F G) (endRight F G) :=
  equalizer.lift (Pi.lift s) ((endWedge_iff F G _).1 fun X Y => by
    rw [Pi.lift_π, Pi.lift_π]
    exact hs X Y)

/-- The components of `liftOfFamily`. -/
theorem liftOfFamily_π {A : V} (s : ∀ d, A ⟶ (F.obj d ⟶[V] G.obj d))
    (hs : ∀ X Y : D, (β_ A (X ⟶[V] Y)).hom ≫ (F.map X Y ⊗ₘ s Y) ≫ eComp V _ _ _ =
      (s X ⊗ₘ G.map X Y) ≫ eComp V _ _ _) (d : D) :
    liftOfFamily F G s hs ≫ equalizer.ι _ _ ≫ Pi.π _ d = s d := by
  rw [liftOfFamily, equalizer.lift_ι_assoc, Pi.lift_π]

/-- The equalizer of `endLeft` and `endRight` represents the `V`-wedges. -/
noncomputable def endRepresentableBy :
    (enrichedNatTransYoneda F G).RepresentableBy (equalizer (endLeft F G) (endRight F G)) where
  homEquiv {A} :=
    { toFun := wedgeOfHom F G
      invFun := fun σ => liftOfFamily F G (A := A) σ.app σ.naturality
      left_inv := fun f => equalizer.hom_ext (Pi.hom_ext _ _ fun d => by
        simp only [Category.assoc]
        exact liftOfFamily_π F G _ _ d)
      right_inv := fun σ => GradedNatTrans.ext (funext fun d => liftOfFamily_π F G _ _ d) }
  homEquiv_comp f g := GradedNatTrans.ext (funext fun d => by
    change (f ≫ g) ≫ _ = f ≫ g ≫ _
    rw [Category.assoc])

end Limits

end Plumbing

section Owed

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

/-- A complete closed braided `V` has every enriched end `∫_d M(Fd, Gd)` over a small `D`:
the equalizer of `∏_d M(Fd, Gd) ⇉ ∏_{d, d'} [D(d, d'), M(Fd, Gd')]`. -/
instance hasEnrichedEnd_of_hasLimits [BraidedCategory V] [MonoidalClosed V] [HasLimits V]
    {D : Type w} [EnrichedCategory V D] {M : Type v} [EnrichedCategory V M]
    (F G : EnrichedFunctor V D M) : HasEnrichedEnd F G :=
  (endRepresentableBy F G).isRepresentable

variable [SymmetricCategory V] [MonoidalClosed V]

end Owed

section Carrier

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V]

/-- The map into an end induced by a `V`-wedge has the wedge's components. -/
theorem endLift_π_row {D : Type w} [EnrichedCategory V D] {F G : EnrichedFunctor V D V}
    [HasEnrichedEnd F G] {A : V} (σ : GradedNatTrans ((Center.ofBraided V).obj A) F G) (d : D) :
    FreeCocompletion.endLift σ ≫ enrichedEnd.π F G d = (σ.app d : A ⟶ _) :=
  FreeCocompletion.endLift_π σ d

end Carrier

section Simplicial

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] [MonoidalCategory D]

/-- Weak compatibility forces `⊗` on mapping spaces to preserve identities:
`id_X ⊗ id_Y ↦ id_{X ⊗ Y}`. -/
theorem tensorHom_eId (h : WeaklyCompatibleMonoidal D) (X Y : D) :
    (λ_ _).inv ≫ (eId SSet.{v} X ⊗ₘ eId SSet.{v} Y) ≫ h.tensorHom X X Y Y =
      eId SSet.{v} (X ⊗ Y) := by
  rw [← eHomEquiv_id SSet.{v} X, ← eHomEquiv_id SSet.{v} Y, ← h.eHomEquiv_tensorHom,
    id_tensorHom_id, eHomEquiv_id]

/-- On vertices, `f ⊗ id_Y` is the whiskering `f ▷ Y`. -/
theorem tensorHom_eId_right (h : WeaklyCompatibleMonoidal D) {X X' : D} (f : X ⟶ X') (Y : D) :
    (λ_ _).inv ≫ (eHomEquiv SSet.{v} f ⊗ₘ eId SSet.{v} Y) ≫ h.tensorHom X X' Y Y =
      eHomEquiv SSet.{v} (f ▷ Y) := by
  rw [← eHomEquiv_id SSet.{v} Y, ← h.eHomEquiv_tensorHom, tensorHom_id]

/-- On vertices, `Map(Z, Y^X) ⟶ Map(Y ⊗ Z, X)` is uncurrying. -/
theorem eHomEquiv_comp_evRight [MonoidalClosed D] (h : WeaklyCompatibleMonoidal D) {X Y Z : D}
    (f : Z ⟶ (ihom Y).obj X) :
    eHomEquiv SSet.{v} f ≫ h.evRight X Y Z = eHomEquiv SSet.{v} (MonoidalClosed.uncurry f) := by
  have key : eHomEquiv SSet.{v} f ≫ (λ_ _).inv ≫ eId SSet.{v} Y ▷ _ ≫ h.tensorHom Y Y Z _ =
      (λ_ _).inv ≫ (eId SSet.{v} Y ⊗ₘ eHomEquiv SSet.{v} f) ≫ h.tensorHom Y Y Z _ := by
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, tensorHom_def_assoc]
  rw [MonoidalClosed.uncurry_eq, eHomEquiv_comp, ← id_tensorHom, h.eHomEquiv_tensorHom,
    eHomEquiv_id, ← key, unitors_inv_equal, tensorHom_def]
  simp only [Category.assoc]
  rw [← rightUnitor_inv_naturality_assoc]
  simp only [WeaklyCompatibleMonoidal.evRight, eHomWhiskerLeft, Category.assoc]

/-- On vertices, `Map(Z, X^Y) ⟶ Map(Z ⊗ Y, X)` is uncurrying in `Dᴹᵒᵖ`, read back in `D`. -/
theorem eHomEquiv_comp_evLeft [MonoidalClosed Dᴹᵒᵖ] (h : WeaklyCompatibleMonoidal D) {X Y Z : D}
    (f : Z ⟶ unmop ((ihom (mop Y)).obj (mop X))) :
    eHomEquiv SSet.{v} f ≫ h.evLeft X Y Z = eHomEquiv SSet.{v}
      ((MonoidalClosed.uncurry (f.mop : mop Z ⟶ (ihom (mop Y)).obj (mop X))).unmop :
        Z ⊗ Y ⟶ X) := by
  have hu : ∀ {P Q R : SSet.{v}} (a : 𝟙_ SSet.{v} ⟶ P) (b : 𝟙_ SSet.{v} ⟶ Q) (k : P ⊗ Q ⟶ R),
      (λ_ _).inv ≫ (a ⊗ₘ b) ≫ k = a ≫ (ρ_ _).inv ≫ P ◁ b ≫ k := fun a b k => by
    rw [unitors_inv_equal, tensorHom_def, Category.assoc, rightUnitor_inv_naturality_assoc]
  rw [MonoidalClosed.uncurry_eq, unmop_comp, unmop_whiskerLeft, Quiver.Hom.unmop_mop,
    eHomEquiv_comp, ← tensorHom_id, h.eHomEquiv_tensorHom, eHomEquiv_id, hu]
  simp only [Category.assoc]
  rw [hu]
  rfl

end Simplicial

section Yoneda

variable {C : Type w} [Category.{w} C]

/-- A small category as a `Type w`-category (Mathlib's `enrichedCategoryTypeOfCategory`); a
low-priority local instance, so that `Type w` keeps its self-enrichment. -/
local instance (priority := low) typeEnriched : EnrichedCategory (Type w) C :=
  enrichedCategoryTypeOfCategory C

/-- A map into a hom-object `A ⟶[Type w] B = (A ⟶ B)` of `Type w` is determined by
its values on elements. -/
theorem homObj_ext {X A B : Type w} {f g : X ⟶ (ihom A).obj B}
    (h : ∀ (x : X) (a : A), (f x).hom a = (g x).hom a) : f = g :=
  ConcreteCategory.hom_ext (C := Type w) f g fun x =>
    ConcreteCategory.hom_ext (C := Type w) (X := A) (Y := B) (f x) (g x) (h x)

/-- The representable presheaf `C(-, c₀)` as a `Type w`-presheaf on `C`: `u ↦ (p ↦ u ≫ p)`.
Catalogue: qt-def-cauchy-completion-of-an-enriched-category. -/
abbrev yonedaPresheaf (c₀ : C) : EnrichedFunctor (Type w) Cᵒᵖ (Type w) where
  obj c := (c.unop ⟶ c₀)
  map c c' := ↾fun (u : c'.unop ⟶ c.unop) => ↾fun (p : c.unop ⟶ c₀) => u ≫ p
  map_id _ := homObj_ext fun _ p => Category.id_comp p
  map_comp _ _ _ := homObj_ext fun x p => Category.assoc x.2 x.1 p

/-- The corepresentable `C(c₀, -)` as a `Type w`-functor `C ⥤ Type w`: `u ↦ (q ↦ q ≫ u)`.
Catalogue: qt-def-cauchy-completion-of-an-enriched-category. -/
abbrev coyonedaFunctor (c₀ : C) : EnrichedFunctor (Type w) C (Type w) where
  obj c := (c₀ ⟶ c)
  map c d := ↾fun (u : c ⟶ d) => ↾fun (q : c₀ ⟶ c) => q ≫ u
  map_id _ := homObj_ext fun _ q => Category.comp_id q
  map_comp _ _ _ := homObj_ext fun x q => (Category.assoc q x.1 x.2).symm

/-- The co-Yoneda cowedge `C(c, c₀) → (C(c₀, c) → C(c₀, c₀))`, `p ↦ (q ↦ q ≫ p)`, with vertex
`C(c₀, c₀)`. Catalogue: qt-def-cauchy-completion-of-an-enriched-category. -/
abbrev yonedaCowedge (c₀ : C) : EnrichedCowedge (yonedaPresheaf c₀) (coyonedaFunctor c₀) where
  pt := (c₀ ⟶ c₀)
  ι d := ↾fun (p : d ⟶ c₀) => ↾fun (q : c₀ ⟶ d) => q ≫ p
  condition _ _ := homObj_ext fun x q => (Category.assoc q x.1 x.2).symm

/-- Co-Yoneda: the cowedge `yonedaCowedge c₀` is universal — a cowedge `ι'` factors through
`C(c₀, c₀)` by `f ↦ ι' c₀ f 𝟙_{c₀}`, uniquely. -/
theorem yonedaCowedge_isUniversal (c₀ : C) : (yonedaCowedge c₀).IsUniversal :=
    EnrichedCowedge.isUniversal_of_type _ fun c' =>
  ⟨↾fun _ => ↾fun (f : c₀ ⟶ c₀) => (c'.ι c₀ f).hom (𝟙 c₀), fun d => homObj_ext fun p q => by
      have h : (c'.ι c₀ (q ≫ p)).hom (𝟙 c₀) = (c'.ι d p).hom (𝟙 c₀ ≫ q) :=
        types_congr_hom (types_congr_hom (c'.condition c₀ d) (q, p)) (𝟙 c₀)
      rw [Category.id_comp] at h
      exact h,
    fun g hg => homObj_ext fun x f => by
      have h : (g x).hom (𝟙 c₀ ≫ f) = (c'.ι c₀ f).hom (𝟙 c₀) :=
        types_congr_hom (types_congr_hom (hg c₀) f) (𝟙 c₀)
      rw [Category.id_comp] at h
      exact h⟩

end Yoneda

section SSetModels

open BraidedCategory

attribute [local instance high] FunctorToTypes.monoidalClosed

namespace SSetModel

/-- Morphisms of `Type w` are equal when they agree pointwise. -/
theorem tExt {X Y : Type w} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  ConcreteCategory.hom_ext (FC := TypeCat.Fun) f g h

/-- Maps into a mapping space of `SSet` are determined pointwise. -/
theorem sHomExt {A X Y : SSet.{v}} {f g : A ⟶ X.functorHom Y}
    (h : ∀ n a m φ x, ((f.app n a).app m φ) x = ((g.app n a).app m φ) x) : f = g := by
  refine NatTrans.ext (funext fun n => ?_)
  exact tExt fun a => Functor.functorHom_ext fun m φ => tExt fun x => h n a m φ x

/-- Maps into an iterated mapping space of `SSet` are determined pointwise. -/
theorem sHomExt₂ {A X Y Z : SSet.{v}} {f g : A ⟶ Z.functorHom (Y.functorHom X)}
    (h : ∀ n a m φ z k ψ y,
      (((f.app n a).app m φ z).app k ψ) y = (((g.app n a).app m φ z).app k ψ) y) :
    f = g :=
  sHomExt fun n a m φ z => Functor.functorHom_ext fun k ψ => tExt fun y => h n a m φ z k ψ y

/-- On a simplex `σ` of `Map(Z, Y^X)`, evaluating after restriction along `g` is
restricting `σ` along `g`. -/
theorem eval_restrict {X Y Z : SSet.{v}} {n m k : SimplexCategoryᵒᵖ}
    (σ : (Z.functorHom (Y.functorHom X)).obj n) (f : n ⟶ m) (g : m ⟶ k) (z : Z.obj m)
    (y : Y.obj k) :
    ((σ.app k (f ≫ g) (Z.map g z)).app k (𝟙 k)) y = ((σ.app m f z).app k g) y :=
  (congrArg (fun t : (Y.functorHom X).obj k => (t.app k (𝟙 k)) y)
    (types_congr_hom (σ.naturality g f) z)).trans
    (congrArg (fun a => ((σ.app m f z).app k a) y) (Category.comp_id g))

end SSetModel

namespace SSetModel

/-- `⊗` on the mapping spaces of `SSet`: `(σ, τ) ↦ σ × τ`, simplexwise. -/
def tensorHomSSet (X X' Y Y' : SSet.{v}) :
    X.functorHom X' ⊗ Y.functorHom Y' ⟶ (X ⊗ Y).functorHom (X' ⊗ Y') where
  app _ := ↾fun p =>
    { app := fun m f => ↾fun q => (show (X' ⊗ Y').obj m from (p.1.app m f q.1, p.2.app m f q.2))
      naturality := fun h f => tExt fun q => Prod.ext
        (types_congr_hom (p.1.naturality h f) q.1) (types_congr_hom (p.2.naturality h f) q.2) }
  naturality _ _ _ := tExt fun _ => Functor.functorHom_ext fun _ _ => rfl

/-- `tensorRight Y ⊣ ihom Y` in `SSet`, through the symmetry. -/
def tensorRightAdjSSet (Y : SSet.{v}) : tensorRight Y ⊣ ihom Y :=
  (ihom.adjunction Y).ofNatIsoLeft (tensorLeftIsoTensorRight Y)

/-- `SSetᴹᵒᵖ` is monoidal closed: `mop Y ⊗ -` is `- ⊗ Y`, with right adjoint `ihom Y`. -/
local instance monoidalClosedSSetMop : MonoidalClosed SSet.{v}ᴹᵒᵖ where
  closed Y :=
    { rightAdj := (unmopFunctor _ ⋙ ihom (unmop Y)) ⋙ mopFunctor _
      adj := (mopEquiv SSet.{v}).symm.toAdjunction.comp
        ((tensorRightAdjSSet (unmop Y)).comp (mopEquiv SSet.{v}).toAdjunction) }

/-- The inverse of `evRight` on `SSet`: currying, simplexwise. -/
def curryRightSSet (X Y Z : SSet.{v}) : (Y ⊗ Z).functorHom X ⟶ Z.functorHom (Y.functorHom X) where
  app n := ↾fun τ =>
    { app := fun m f => ↾fun z =>
        { app := fun k g => ↾fun y => τ.app k (f ≫ g) (show (Y ⊗ Z).obj k from (y, Z.map g z))
          naturality := fun {k k'} h g => tExt fun y => by
            refine Eq.trans ?_ (types_congr_hom (τ.naturality h (f ≫ g))
              (show (Y ⊗ Z).obj k from (y, Z.map g z)))
            exact congrArg₂ (fun a b => τ.app k' a (show (Y ⊗ Z).obj k' from (Y.map h y, b)))
              (Category.assoc f g h).symm (Functor.map_comp_apply Z g h z) }
      naturality := fun {m m'} h f => tExt fun z => Functor.functorHom_ext fun k g =>
        tExt fun y => congrArg₂ (fun a b => τ.app k a (show (Y ⊗ Z).obj k from (y, b)))
          (Category.assoc f h g) (Functor.map_comp_apply Z h g z).symm }
  naturality n n' e := tExt fun τ => Functor.functorHom_ext fun m f => tExt fun z =>
    Functor.functorHom_ext fun k g => tExt fun y =>
      congrArg (fun a => τ.app k a (show (Y ⊗ Z).obj k from (y, Z.map g z)))
        (Category.assoc e f g).symm

/-- The inverse of `evLeft` on `SSet`: currying, simplexwise. -/
def curryLeftSSet (X Y Z : SSet.{v}) : (Z ⊗ Y).functorHom X ⟶ Z.functorHom (Y.functorHom X) where
  app n := ↾fun τ =>
    { app := fun m f => ↾fun z =>
        { app := fun k g => ↾fun y => τ.app k (f ≫ g) (show (Z ⊗ Y).obj k from (Z.map g z, y))
          naturality := fun {k k'} h g => tExt fun y => by
            refine Eq.trans ?_ (types_congr_hom (τ.naturality h (f ≫ g))
              (show (Z ⊗ Y).obj k from (Z.map g z, y)))
            exact congrArg₂ (fun a b => τ.app k' a (show (Z ⊗ Y).obj k' from (b, Y.map h y)))
              (Category.assoc f g h).symm (Functor.map_comp_apply Z g h z) }
      naturality := fun {m m'} h f => tExt fun z => Functor.functorHom_ext fun k g =>
        tExt fun y => congrArg₂ (fun a b => τ.app k a (show (Z ⊗ Y).obj k from (b, y)))
          (Category.assoc f h g) (Functor.map_comp_apply Z h g z).symm }
  naturality n n' e := tExt fun τ => Functor.functorHom_ext fun m f => tExt fun z =>
    Functor.functorHom_ext fun k g => tExt fun y =>
      congrArg (fun a => τ.app k a (show (Z ⊗ Y).obj k from (Z.map g z, y)))
        (Category.assoc e f g).symm

end SSetModel

open SSetModel

attribute [local instance] monoidalClosedSSetMop

/-- **Model** (`SimplicialCategory.WeaklyCompatibleMonoidal`): the cartesian monoidal structure
of `SSet` is weakly compatible with its simplicial structure; `⊗` on mapping spaces is the
product of simplices. See more: Lurie, Higher Algebra, Definition 4.1.7.7.
Catalogue: qt-def-monoidal-structure-weakly-compatible-with-a-simplicial-struc. -/
def weaklyCompatibleMonoidalSSet_prepWitness : WeaklyCompatibleMonoidal SSet.{v} where
  tensorHom := tensorHomSSet
  eHomEquiv_tensorHom _ _ := sHomExt fun _ _ _ _ _ => rfl
  tensorHom_comp _ _ _ _ _ _ := sHomExt fun _ _ _ _ _ => rfl
  associator_naturality _ _ _ _ _ _ := sHomExt fun _ _ _ _ _ => rfl
  leftUnitor_naturality _ _ := sHomExt fun _ _ _ _ _ => rfl
  rightUnitor_naturality _ _ := sHomExt fun _ _ _ _ _ => rfl

/-- **Model** (`SimplicialCategory.WeaklyCompatibleSymmetric`): the cartesian symmetric monoidal
structure of `SSet` is weakly compatible with its simplicial structure. See more: Lurie, Higher
Algebra, Definition 4.1.7.7.
Catalogue: qt-def-monoidal-structure-weakly-compatible-with-a-simplicial-struc. -/
def weaklyCompatibleSymmetricSSet_prepWitness : WeaklyCompatibleSymmetric SSet.{v} where
  toWeaklyCompatibleMonoidal := weaklyCompatibleMonoidalSSet_prepWitness
  braiding_naturality _ _ _ _ := sHomExt fun _ _ _ _ _ => rfl

/-- **Model** (`SimplicialCategory.CompatibleClosedMonoidal`): the closed cartesian monoidal
structure of `SSet` is compatible with its simplicial structure: `Map(Z, X^Y) ≅ Map(Z × Y, X)`
and `Map(Z, Y^X) ≅ Map(Y × Z, X)`, with inverses `curryLeftSSet`, `curryRightSSet`.
See more: Lurie, Higher Algebra, Definition 4.1.7.7.
Catalogue: qt-def-closed-monoidal-structure-compatible-with-a-simplicial-struc. -/
def compatibleClosedMonoidalSSet_prepWitness : CompatibleClosedMonoidal SSet.{v} where
  toWeaklyCompatibleMonoidal := weaklyCompatibleMonoidalSSet_prepWitness
  isIso_evRight X Y Z := ⟨curryRightSSet X Y Z,
    sHomExt₂ fun _ σ _ f z _ g y => eval_restrict σ f g z y,
    sHomExt fun _ τ m f q => congrArg₂ (fun a b => τ.app m a (show (Y ⊗ Z).obj m from (q.1, b)))
      (Category.comp_id f) (Functor.map_id_apply Z _ q.2)⟩
  isIso_evLeft X Y Z := ⟨curryLeftSSet X Y Z,
    sHomExt₂ fun _ σ _ f z _ g y => eval_restrict σ f g z y,
    sHomExt fun _ τ m f q => congrArg₂ (fun a b => τ.app m a (show (Z ⊗ Y).obj m from (b, q.2)))
      (Category.comp_id f) (Functor.map_id_apply Z _ q.1)⟩

/-- **Model** (`SimplicialCategory.CompatibleClosedSymmetric`): the simplicial category `SSet`
with its cartesian closed symmetric monoidal structure; `⊗` on mapping spaces is the product of
simplices, and `Map(Z, X^Y) ≅ Map(Z × Y, X)`, `Map(Z, Y^X) ≅ Map(Y × Z, X)` are currying.
See more: Lurie, Higher Algebra, Definition 4.1.7.7.
Catalogue: qt-def-closed-monoidal-structure-compatible-with-a-simplicial-struc. -/
def compatibleClosedSymmetricSSet_prepWitness : CompatibleClosedSymmetric SSet.{v} where
  toWeaklyCompatibleSymmetric := weaklyCompatibleSymmetricSSet_prepWitness
  isIso_evRight := compatibleClosedMonoidalSSet_prepWitness.isIso_evRight
  isIso_evLeft := compatibleClosedMonoidalSSet_prepWitness.isIso_evLeft

end SSetModels

section TestRows

attribute [local instance low] typeEnriched

/-- For the representable `P = C(-, one)` on the parallel pair,
the action `P(one) × C(zero, one) ⟶ P(zero)` at `(𝟙 one, u)` is the restriction `u ≫ 𝟙 one = u`;
at `u = left` it is `left`, and it differs from the value at `u = right`. An
action that ignored its arrow argument, or returned a fixed element, fails the second half.
Catalogue: qt-def-cauchy-completion-of-an-enriched-category. -/
theorem act_parallelPair_test :
    (yonedaPresheaf (C := WalkingParallelPair) .one).act (op .one) (op .zero)
        (𝟙 WalkingParallelPair.one, WalkingParallelPairHom.left) = WalkingParallelPairHom.left ∧
      (yonedaPresheaf (C := WalkingParallelPair) .one).act (op .one) (op .zero)
          (𝟙 WalkingParallelPair.one, WalkingParallelPairHom.left) ≠
        (yonedaPresheaf (C := WalkingParallelPair) .one).act (op .one) (op .zero)
          (𝟙 WalkingParallelPair.one, WalkingParallelPairHom.right) :=
  ⟨rfl, fun h =>
    nomatch (show WalkingParallelPairHom.left = WalkingParallelPairHom.right from h)⟩

end TestRows

section TestRowsSSet

open Simplicial

attribute [local instance high] FunctorToTypes.monoidalClosed
attribute [local instance] SSetModel.monoidalClosedSSetMop

/-- Test for `SimplicialCategory.WeaklyCompatibleMonoidal.evRight` on the cartesian model of
`SSet`, at `X = Y = Z = Δ[1]`: the vertex of `Map(Z, Y^X)` given by currying the second
projection `snd : Y × Z ⟶ Z` is sent to the vertex `snd` of `Map(Y × Z, X)`. Indeed,
`evRight σ = e' ∘ (id_Y × σ)` and `e' ∘ (id_Y × curry g) = g`. An evaluation that put `Z` before
`Y` (the left exponential's) would give the first projection instead.
Catalogue: qt-def-closed-monoidal-structure-compatible-with-a-simplicial-struc. -/
theorem evRight_stdSimplex_test :
    eHomEquiv SSet.{0} (MonoidalClosed.curry (CartesianMonoidalCategory.snd Δ[1] Δ[1])) ≫
        weaklyCompatibleMonoidalSSet_prepWitness.evRight Δ[1] Δ[1] Δ[1] =
      eHomEquiv SSet.{0} (CartesianMonoidalCategory.snd Δ[1] Δ[1]) := by
  rw [eHomEquiv_comp_evRight, MonoidalClosed.uncurry_curry]

/-- Test for `SimplicialCategory.WeaklyCompatibleMonoidal.evLeft` on the cartesian model of
`SSet`, at `X = Y = Z = Δ[1]`: the same vertex `curry snd` of `Map(Z, X^Y)` (here `X^Y` is the
internal hom of `SSetᴹᵒᵖ`, which is `Y^X` read through the symmetry) is sent to the FIRST
projection `fst : Z × Y ⟶ X`. `evLeft σ = e ∘ (σ × id_Y)` with `e` the
evaluation of the left exponential, so `(z, y) ↦ (curry snd)(z)(y) = z`. An `evLeft` that is the
evaluation of the right exponential (`evRight`) gives `snd` instead, which differs from `fst`.
Catalogue: qt-def-closed-monoidal-structure-compatible-with-a-simplicial-struc. -/
theorem evLeft_stdSimplex_test :
    eHomEquiv SSet.{0} (MonoidalClosed.curry (CartesianMonoidalCategory.snd Δ[1] Δ[1])) ≫
        weaklyCompatibleMonoidalSSet_prepWitness.evLeft Δ[1] Δ[1] Δ[1] =
      eHomEquiv SSet.{0} (CartesianMonoidalCategory.fst Δ[1] Δ[1]) := by
  have h1 : eHomEquiv SSet.{0} (MonoidalClosed.curry (CartesianMonoidalCategory.snd Δ[1] Δ[1])) =
      eHomEquiv SSet.{0} (CartesianMonoidalCategory.fst Δ[1] Δ[1]) ≫
        SSetModel.curryLeftSSet Δ[1] Δ[1] Δ[1] :=
    SSetModel.sHomExt₂ fun _ _ _ _ _ _ _ _ => rfl
  have h2 : SSetModel.curryLeftSSet Δ[1] Δ[1] Δ[1] ≫
      weaklyCompatibleMonoidalSSet_prepWitness.evLeft Δ[1] Δ[1] Δ[1] = 𝟙 _ :=
    SSetModel.sHomExt fun _ τ m f q =>
      congrArg₂ (fun a b => τ.app m a (show (Δ[1] ⊗ Δ[1] : SSet.{0}).obj m from (b, q.2)))
        (Category.comp_id f) (Functor.map_id_apply Δ[1] _ q.1)
  rw [h1]
  exact (Category.assoc _ _ _).trans
    ((congrArg (fun k => eHomEquiv SSet.{0} (CartesianMonoidalCategory.fst Δ[1] Δ[1]) ≫ k) h2).trans
      (Category.comp_id _))

end TestRowsSSet

/-- A monoidal structure weakly compatible with the simplicial structure makes `⊗` on mapping
spaces natural under post-composition by vertices: for `f : X' ⟶ X''` and `g : Y' ⟶ Y''`,
`(f ∘ σ) ⊗ (g ∘ τ) = (f ⊗ g) ∘ (σ ⊗ τ)` for simplices `σ` of `Map(X, X')` and `τ` of
`Map(Y, Y')`. The proof uses that `⊗` on mapping spaces preserves composition
(`tensorHom_comp`) and agrees with `⊗` on vertices (`eHomEquiv_tensorHom`).
Catalogue: qt-def-monoidal-structure-weakly-compatible-with-a-simplicial-struc. -/
theorem tensorHom_eHomWhiskerLeft_row {D : Type u} [Category.{v} D] [SimplicialCategory D]
    [MonoidalCategory D] (h : WeaklyCompatibleMonoidal D) (X Y : D) {X' X'' Y' Y'' : D}
    (f : X' ⟶ X'') (g : Y' ⟶ Y'') :
    (eHomWhiskerLeft SSet.{v} X f ⊗ₘ eHomWhiskerLeft SSet.{v} Y g) ≫ h.tensorHom X X'' Y Y'' =
      h.tensorHom X X' Y Y' ≫ eHomWhiskerLeft SSet.{v} (X ⊗ Y) (f ⊗ₘ g) := by
  have hκ : ∀ A B : SSet.{v}, ((ρ_ A).inv ⊗ₘ (ρ_ B).inv) ≫ tensorμ A (𝟙_ _) B (𝟙_ _) =
      (ρ_ (A ⊗ B)).inv ≫ (A ⊗ B) ◁ (λ_ (𝟙_ _)).inv := fun A B => by
    rw [← cancel_mono ((A ⊗ B) ◁ (λ_ (𝟙_ _)).hom ≫ (ρ_ (A ⊗ B)).hom)]
    simp only [Category.assoc]
    rw [← rightUnitor_monoidal, tensorHom_comp_tensorHom]
    simp
  have e1 : eHomWhiskerLeft SSet.{v} X f ⊗ₘ eHomWhiskerLeft SSet.{v} Y g =
      ((ρ_ _).inv ⊗ₘ (ρ_ _).inv) ≫ ((𝟙 _ ⊗ₘ eHomEquiv SSet.{v} f) ⊗ₘ
        (𝟙 _ ⊗ₘ eHomEquiv SSet.{v} g)) ≫
        (eComp SSet.{v} X X' X'' ⊗ₘ eComp SSet.{v} Y Y' Y'') := by
    simp only [eHomWhiskerLeft, tensorHom_comp_tensorHom, id_tensorHom]
  rw [e1, Category.assoc, Category.assoc, h.tensorHom_comp, tensorμ_natural_assoc,
    ← Category.assoc ((ρ_ _).inv ⊗ₘ (ρ_ _).inv), hκ, eHomWhiskerLeft, h.eHomEquiv_tensorHom]
  simp only [Category.assoc, rightUnitor_inv_naturality_assoc]
  rw [← tensorHom_def_assoc, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, id_tensorHom_id]
  simp

/-- A monoidal structure weakly compatible with the simplicial structure makes `⊗` on mapping
spaces natural under pre-composition by vertices: for `f : X ⟶ X'` and `g : Y ⟶ Y'`,
`(σ ∘ f) ⊗ (τ ∘ g) = (σ ⊗ τ) ∘ (f ⊗ g)` for simplices `σ` of `Map(X', X'')` and `τ` of
`Map(Y', Y'')`. The proof uses that `⊗` on mapping spaces preserves composition
(`tensorHom_comp`) and agrees with `⊗` on vertices (`eHomEquiv_tensorHom`).
Catalogue: qt-def-monoidal-structure-weakly-compatible-with-a-simplicial-struc. -/
theorem tensorHom_eHomWhiskerRight_row {D : Type u} [Category.{v} D] [SimplicialCategory D]
    [MonoidalCategory D] (h : WeaklyCompatibleMonoidal D) {X X' Y Y' : D} (f : X ⟶ X')
    (g : Y ⟶ Y') (X'' Y'' : D) :
    (eHomWhiskerRight SSet.{v} f X'' ⊗ₘ eHomWhiskerRight SSet.{v} g Y'') ≫
        h.tensorHom X X'' Y Y'' =
      h.tensorHom X' X'' Y' Y'' ≫ eHomWhiskerRight SSet.{v} (f ⊗ₘ g) (X'' ⊗ Y'') := by
  have hκ : ∀ A B : SSet.{v}, ((λ_ A).inv ⊗ₘ (λ_ B).inv) ≫ tensorμ (𝟙_ _) A (𝟙_ _) B =
      (λ_ (A ⊗ B)).inv ≫ (λ_ (𝟙_ _)).inv ▷ (A ⊗ B) := fun A B => by
    rw [← cancel_mono ((λ_ (𝟙_ _)).hom ▷ (A ⊗ B) ≫ (λ_ (A ⊗ B)).hom)]
    simp only [Category.assoc]
    rw [← leftUnitor_monoidal, tensorHom_comp_tensorHom]
    simp
  have e1 : eHomWhiskerRight SSet.{v} f X'' ⊗ₘ eHomWhiskerRight SSet.{v} g Y'' =
      ((λ_ _).inv ⊗ₘ (λ_ _).inv) ≫ ((eHomEquiv SSet.{v} f ⊗ₘ 𝟙 _) ⊗ₘ
        (eHomEquiv SSet.{v} g ⊗ₘ 𝟙 _)) ≫
        (eComp SSet.{v} X X' X'' ⊗ₘ eComp SSet.{v} Y Y' Y'') := by
    simp only [eHomWhiskerRight, tensorHom_comp_tensorHom, tensorHom_id]
  rw [e1, Category.assoc, Category.assoc, h.tensorHom_comp, tensorμ_natural_assoc,
    ← Category.assoc ((λ_ _).inv ⊗ₘ (λ_ _).inv), hκ, eHomWhiskerRight, h.eHomEquiv_tensorHom]
  simp only [Category.assoc, leftUnitor_inv_naturality_assoc]
  rw [← tensorHom_def'_assoc, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, id_tensorHom_id]
  simp

end CategoryTheory.FreeCocompletionSanity
