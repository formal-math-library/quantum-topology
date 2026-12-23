import Canon.CategoryTheory.Bicategory.Monad.RelativeComposite
import Canon.CategoryTheory.Bicategory.Monad.Bimodule.Sanity
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.RingTheory.TensorProduct.Finite
import Canon.Lemmas.Bimod.FreeTensor

/-!
# Tests for separable monads and the relative composition of bimodules over them

A relative composite of a `P`–`Q`-bimodule `M` and a `Q`–`R`-bimodule `N` is a bimodule `K`
with a projection `M ∘ N ⇒ K` and an inclusion that split the idempotent of the pair, whose two
actions are the ones induced from `M` and `N`.
-/

namespace CategoryTheory.Bicategory.RelativeCompositeSanity

open MonadBimod MonadBimodSanity

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

section General

variable {a b c : B} {p : a ⟶ a} [MonObj p] {q : b ⟶ b} [MonObj q] {r : c ⟶ c} [MonObj r]
  {Δ : SeparabilitySection q} {M : MonadBimod p q} {N : MonadBimod q r} {K : MonadBimod p r}

/-- The relative composition of the underlying one-sided modules that a relative composite of
bimodules contains: its 1-morphism with the projection and the inclusion. -/
def toTensor (C : RelativeComposite Δ M N K) :
    RelativeTensor Δ M.toMonadLMod N.toMonadRMod where
  X := K.X
  π := C.π
  ι := C.ι
  ι_π := C.ι_π
  π_ι := C.π_ι

/-- A bimodule is determined by its 1-morphism and its two actions. -/
theorem bimod_ext {M₁ M₂ : MonadBimod p q} (hX : M₁.X = M₂.X) (hDom : HEq M₁.actDom M₂.actDom)
    (hCod : HEq M₁.actCod M₂.actCod) : M₁ = M₂ := by
  cases M₁ with
  | mk R₁ actCod₁ _ _ _ =>
    cases R₁ with
    | mk X₁ actDom₁ _ _ =>
      cases M₂ with
      | mk R₂ actCod₂ _ _ _ =>
        cases R₂ with
        | mk X₂ actDom₂ _ _ =>
          dsimp only at hX
          subst hX
          obtain rfl := eq_of_heq hDom
          obtain rfl := eq_of_heq hCod
          rfl

/-- Link: the bimodule of a relative composite is the relative composition of the underlying
modules with the bimodule structure induced on it. -/
theorem bimod_toTensor (C : RelativeComposite Δ M N K) : (toTensor C).bimod = K :=
  bimod_ext rfl (heq_of_eq C.actDom_eq.symm) (heq_of_eq C.actCod_eq.symm)

/-- Conversely, a relative composition of the underlying modules, with its induced bimodule
structure, is a relative composite of the bimodules. -/
def ofTensor (T : RelativeTensor Δ M.toMonadLMod N.toMonadRMod) :
    RelativeComposite Δ M N T.bimod where
  π := T.π
  ι := T.ι
  ι_π := T.ι_π
  π_ι := T.π_ι
  actDom_eq := rfl
  actCod_eq := rfl

/-- Under the standing assumption of the source, that idempotent 2-morphisms split, any two
composable bimodules over separable monads have a relative composite. -/
theorem exists_relativeComposite [IsIdempotentComplete (a ⟶ c)] (Δ : SeparabilitySection q)
    (M : MonadBimod p q) (N : MonadBimod q r) :
    ∃ K : MonadBimod p r, Nonempty (RelativeComposite Δ M N K) := by
  obtain ⟨T⟩ := nonempty_relativeTensor Δ M.toMonadLMod N.toMonadRMod
  exact ⟨T.bimod, ⟨ofTensor T⟩⟩

/-- The idempotent of the pair is absorbed by the projection onto a relative composite. -/
theorem relIdem_π (C : RelativeComposite Δ M N K) :
    relIdem Δ M.toMonadLMod N.toMonadRMod ≫ C.π = C.π :=
  (toTensor C).relIdem_π

/-- The projection onto a relative composite intertwines the actions on the domain side: acting
on `M` and projecting is projecting and acting on the composite. -/
theorem whiskerLeft_π_actDom (C : RelativeComposite Δ M N K) :
    p ◁ C.π ≫ K.actDom = (α_ p M.X N.X).inv ≫ M.actDom ▷ N.X ≫ C.π := by
  rw [C.actDom_eq, ← whiskerLeft_comp_assoc, C.π_ι,
    reassoc_of% whiskerLeft_relIdem_actDom Δ M N, relIdem_π C]

/-- The projection onto a relative composite intertwines the actions on the codomain side. -/
theorem π_whiskerRight_actCod (C : RelativeComposite Δ M N K) :
    C.π ▷ r ≫ K.actCod = (α_ M.X N.X r).hom ≫ M.X ◁ N.actCod ≫ C.π := by
  rw [C.actCod_eq, ← comp_whiskerRight_assoc, C.π_ι,
    reassoc_of% relIdem_whiskerRight_actCod Δ M N, relIdem_π C]

/-- The projection onto a relative composite coequalises the two actions `M ∘ Q ∘ N ⇒ M ∘ N`
of the monad in the middle. -/
theorem middle_actions_π (C : RelativeComposite Δ M N K) :
    (α_ M.X q N.X).inv ≫ M.actCod ▷ N.X ≫ C.π = M.X ◁ N.actDom ≫ C.π :=
  actCod_whiskerRight_π (toTensor C)

/-- A relative composite is a coequaliser of the two actions of the monad in the middle: a
2-morphism out of `M ∘ N` that coequalises them factors through the projection in exactly one
way. -/
theorem existsUnique_π_comp_eq (C : RelativeComposite Δ M N K) {Z : a ⟶ c}
    (g : M.X ≫ N.X ⟶ Z)
    (hg : (α_ M.X q N.X).inv ≫ M.actCod ▷ N.X ≫ g = M.X ◁ N.actDom ≫ g) :
    ∃! f : K.X ⟶ Z, C.π ≫ f = g :=
  ⟨C.ι ≫ g, π_ι_comp_of_coequalizes (toTensor C) g hg, fun _ hf =>
    eq_of_π_comp_eq (toTensor C) (hf.trans (π_ι_comp_of_coequalizes (toTensor C) g hg).symm)⟩

variable {Δ' : SeparabilitySection q} {K' : MonadBimod p r}

/-- The comparison between two relative composites of one pair of bimodules, for any two
sections: one inclusion followed by the other projection carries the first projection to the
second. -/
theorem π_ι_π (C : RelativeComposite Δ M N K) (C' : RelativeComposite Δ' M N K') :
    C.π ≫ C.ι ≫ C'.π = C'.π :=
  π_isoOfSections_hom (toTensor C) (toTensor C')

/-- The comparison between two relative composites commutes with the actions on the domain
side. -/
theorem actDom_ι_π (C : RelativeComposite Δ M N K) (C' : RelativeComposite Δ' M N K') :
    K.actDom ≫ C.ι ≫ C'.π = p ◁ (C.ι ≫ C'.π) ≫ K'.actDom := by
  rw [whiskerLeft_comp, Category.assoc, whiskerLeft_π_actDom C', C.actDom_eq]
  simp only [Category.assoc]
  rw [π_ι_π C C']

/-- The comparison between two relative composites commutes with the actions on the codomain
side. -/
theorem actCod_ι_π (C : RelativeComposite Δ M N K) (C' : RelativeComposite Δ' M N K') :
    K.actCod ≫ C.ι ≫ C'.π = (C.ι ≫ C'.π) ▷ r ≫ K'.actCod := by
  rw [comp_whiskerRight, Category.assoc, π_whiskerRight_actCod C', C.actCod_eq]
  simp only [Category.assoc]
  rw [π_ι_π C C']

/-- A relative composite is unique, and does not depend on the section: two relative composites
of one pair of bimodules, for any two sections, are isomorphic as bimodules. -/
def isoOfComposites (C : RelativeComposite Δ M N K) (C' : RelativeComposite Δ' M N K') :
    K ≅ K' where
  hom := { hom := C.ι ≫ C'.π, commDom := actDom_ι_π C C', commCod := actCod_ι_π C C' }
  inv := { hom := C'.ι ≫ C.π, commDom := actDom_ι_π C' C, commCod := actCod_ι_π C' C }
  hom_inv_id := MonadBimod.Hom.ext (isoOfSections (toTensor C) (toTensor C')).hom_inv_id
  inv_hom_id := MonadBimod.Hom.ext (isoOfSections (toTensor C) (toTensor C')).inv_hom_id

/-- The isomorphism between two relative composites carries one projection to the other, and is
the only 2-morphism that does. -/
theorem existsUnique_π_comp_eq_π (C : RelativeComposite Δ M N K)
    (C' : RelativeComposite Δ' M N K') : ∃! f : K.X ⟶ K'.X, C.π ≫ f = C'.π :=
  ⟨(isoOfComposites C C').hom.hom, π_ι_π C C', fun _ hf =>
    eq_of_π_comp_eq (toTensor C) (hf.trans (π_ι_π C C').symm)⟩

end General

section Examples

/-- A bimodule over two monads on one object `a` is a bimodule object, in the sense of
Mathlib, of the monoidal category of the endomorphisms of `a`. -/
private def toBimod {a : B} (p q : a ⟶ a) [MonObj p] [MonObj q] :
    MonadBimod p q ⥤ Bimod (C := a ⟶ a) (.mk p) (.mk q) where
  obj M :=
    { X := M.X
      actLeft := M.actDom
      one_actLeft := by
        have := M.one_actDom
        rw [Iso.inv_comp_eq, Category.comp_id] at this
        exact this
      left_assoc := M.mul_actDom
      actRight := M.actCod
      actRight_one := by
        have := M.actCod_one
        rw [Iso.inv_comp_eq, Category.comp_id] at this
        exact this
      right_assoc := M.actCod_assoc
      middle_assoc := M.middle_assoc }
  map f := { hom := f.hom, left_act_hom := f.commDom, right_act_hom := f.commCod }

variable {a b c : B} {p : a ⟶ a} [MonObj p] {q : b ⟶ b} [MonObj q]

variable (p) in
/-- Link: a monad as a bimodule over itself is Mathlib's regular bimodule object of the monoid
object that the monad is among the endomorphisms of its object. -/
theorem toBimod_regular : (toBimod p p).obj (regular p) = Bimod.regular (Mon.mk p) := rfl

open Limits in
/-- Link: for monads on one object the relative composite of two bimodules is Mathlib's tensor
product of bimodule objects over the monoid object in the middle, as a bimodule. -/
theorem nonempty_tensorBimod_iso {p q r : a ⟶ a} [MonObj p] [MonObj q] [MonObj r]
    [HasCoequalizers (a ⟶ a)]
    [∀ X : a ⟶ a, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorLeft X)]
    [∀ X : a ⟶ a, PreservesColimitsOfSize.{0, 0} (MonoidalCategory.tensorRight X)]
    {Δ : SeparabilitySection q} {M : MonadBimod p q} {N : MonadBimod q r} {K : MonadBimod p r}
    (C : RelativeComposite Δ M N K) :
    Nonempty (((toBimod p q).obj M).tensorBimod ((toBimod q r).obj N) ≅ (toBimod p r).obj K) := by
  have hι : C.ι ≫ relIdem Δ M.toMonadLMod N.toMonadRMod = C.ι := by
    rw [← C.π_ι, reassoc_of% C.ι_π]
  let t : N.X ⟶ q ≫ N.X :=
    (λ_ N.X).inv ≫ (monadUnit q ≫ Δ.sec) ▷ N.X ≫ (α_ q q N.X).hom ≫ q ◁ N.actDom
  have ht : t ≫ N.actDom = 𝟙 N.X := by
    have h := N.mul_actDom
    calc t ≫ N.actDom
        = (λ_ N.X).inv ≫ (monadUnit q ≫ Δ.sec) ▷ N.X ≫
            (α_ q q N.X).hom ≫ q ◁ N.actDom ≫ N.actDom := by simp only [t, Category.assoc]
      _ = (λ_ N.X).inv ≫ monadUnit q ▷ N.X ≫ N.actDom := by
          rw [← h, ← comp_whiskerRight_assoc, Category.assoc, Δ.sec_mul, Category.comp_id]
      _ = 𝟙 N.X := N.one_actDom
  have hr : relIdem Δ M.toMonadLMod N.toMonadRMod =
      M.X ◁ t ≫ (α_ M.X q N.X).inv ≫ M.actCod ▷ N.X := by
    calc _ = M.X ◁ ((λ_ N.X).inv ≫ (monadUnit q ≫ Δ.sec) ▷ N.X ≫ (α_ q q N.X).hom) ≫
          (α_ M.X q (q ≫ N.X)).inv ≫ M.actCod ▷ (q ≫ N.X) ≫ M.X ◁ N.actDom := by
          rw [relIdem]; simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
      _ = M.X ◁ ((λ_ N.X).inv ≫ (monadUnit q ≫ Δ.sec) ▷ N.X ≫ (α_ q q N.X).hom) ≫
          (α_ M.X q (q ≫ N.X)).inv ≫ (M.X ≫ q) ◁ N.actDom ≫ M.actCod ▷ N.X := by
          rw [whisker_exchange]
      _ = _ := by simp only [t]; bicategory
  refine TensorCat.Bimod.nonempty_tensorBimod_iso _ _ _ C.π C.ι
    (M.X ◁ t ≫ (α_ M.X q N.X).inv) ?_ ?_ ?_ ?_ ?_ C.ι_π ?_ ?_
  · exact (Iso.inv_comp_eq _).1 (middle_actions_π C)
  · exact (whiskerLeft_π_actDom C).symm
  · exact (π_whiskerRight_actCod C).symm
  · change K.actDom ≫ C.ι = p ◁ C.ι ≫ (α_ p M.X N.X).inv ≫ M.actDom ▷ N.X
    calc K.actDom ≫ C.ι
        = p ◁ C.ι ≫ (α_ p M.X N.X).inv ≫ M.actDom ▷ N.X ≫ C.π ≫ C.ι := by
          rw [C.actDom_eq]; simp only [Category.assoc]
      _ = p ◁ (C.ι ≫ relIdem Δ M.toMonadLMod N.toMonadRMod) ≫
            (α_ p M.X N.X).inv ≫ M.actDom ▷ N.X := by
          rw [C.π_ι, whiskerLeft_comp, Category.assoc, whiskerLeft_relIdem_actDom]
      _ = _ := by rw [hι]
  · change K.actCod ≫ C.ι = C.ι ▷ r ≫ (α_ M.X N.X r).hom ≫ M.X ◁ N.actCod
    calc K.actCod ≫ C.ι
        = C.ι ▷ r ≫ (α_ M.X N.X r).hom ≫ M.X ◁ N.actCod ≫ C.π ≫ C.ι := by
          rw [C.actCod_eq]; simp only [Category.assoc]
      _ = (C.ι ≫ relIdem Δ M.toMonadLMod N.toMonadRMod) ▷ r ≫
            (α_ M.X N.X r).hom ≫ M.X ◁ N.actCod := by
          rw [C.π_ι, comp_whiskerRight, Category.assoc, relIdem_whiskerRight_actCod]
      _ = _ := by rw [hι]
  · exact C.π_ι.trans (hr.trans (Category.assoc _ _ _).symm)
  · change (M.X ◁ t ≫ (α_ M.X q N.X).inv) ≫ (α_ M.X q N.X).hom ≫ M.X ◁ N.actDom = 𝟙 (M.X ≫ N.X)
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp, ht, whiskerLeft_id]

/-- Instance of the source's kind: the relative composite `P ∘_P P` of a separable monad with
itself, as a bimodule, is `P` again: the projection is the multiplication and the inclusion is
the section. -/
def regularComposite (Δ : SeparabilitySection p) :
    RelativeComposite Δ (regular p) (regular p) (regular p) where
  π := monadMul p
  ι := Δ.sec
  ι_π := Δ.sec_mul
  π_ι := (relIdem_trivialBimod Δ).symm
  actDom_eq := (bimod_regularTensor_actDom Δ).symm
  actCod_eq := (bimod_regularTensor_actCod Δ).symm

/-- Every relative composite of a separable monad with itself is isomorphic, as a bimodule, to
the monad. -/
theorem nonempty_iso_regular {Δ Δ' : SeparabilitySection p} {K : MonadBimod p p}
    (C : RelativeComposite Δ' (regular p) (regular p) K) : Nonempty (K ≅ regular p) :=
  ⟨isoOfComposites C (regularComposite Δ)⟩

/-- The inclusion of a bimodule `M` into `M ∘ Q` that splits its action: the unit and the
section of `Q` followed by the action on the first factor. -/
def actCodSection (Δ : SeparabilitySection q) (M : MonadBimod p q) : M.X ⟶ M.X ≫ q :=
  (ρ_ M.X).inv ≫ M.X ◁ (monadUnit q ≫ Δ.sec) ≫ (α_ M.X q q).inv ≫ M.actCod ▷ q

/-- That inclusion followed by the action is the identity of `M`. -/
theorem actCodSection_actCod (Δ : SeparabilitySection q) (M : MonadBimod p q) :
    actCodSection Δ M ≫ M.actCod = 𝟙 M.X := by
  have h := M.actCod_assoc
  calc actCodSection Δ M ≫ M.actCod
      = (ρ_ M.X).inv ≫ M.X ◁ (monadUnit q ≫ Δ.sec) ≫
          (α_ M.X q q).inv ≫ M.actCod ▷ q ≫ M.actCod := by
        simp only [actCodSection, Category.assoc]
    _ = (ρ_ M.X).inv ≫ M.X ◁ (monadUnit q ≫ Δ.sec) ≫ M.X ◁ monadMul q ≫ M.actCod := by
        rw [h]
    _ = (ρ_ M.X).inv ≫ M.X ◁ monadUnit q ≫ M.actCod := by
        rw [← whiskerLeft_comp_assoc, Category.assoc, Δ.sec_mul, Category.comp_id]
    _ = 𝟙 M.X := M.actCod_one

/-- Value: for a bimodule `M` and the monad acting on itself, the idempotent of the pair is the
section of the monad followed by the action on the first factor. -/
theorem relIdem_regular_right (Δ : SeparabilitySection q) (M : MonadBimod p q) :
    relIdem Δ M.toMonadLMod (regular q).toMonadRMod =
      M.X ◁ Δ.sec ≫ (α_ M.X q q).inv ≫ M.actCod ▷ q := by
  calc _ = M.X ◁ ((λ_ q).inv ≫ monadUnit q ▷ q ≫ Δ.sec ▷ q ≫ (α_ q q q).hom) ≫
        (α_ M.X q (q ≫ q)).inv ≫ M.actCod ▷ (q ≫ q) ≫ M.X ◁ monadMul q := by
        rw [relIdem]; simp only [whiskerLeft_comp, Category.assoc]
    _ = M.X ◁ ((λ_ q).inv ≫ monadUnit q ▷ q ≫ Δ.sec ▷ q ≫ (α_ q q q).hom) ≫
        (α_ M.X q (q ≫ q)).inv ≫ (M.X ≫ q) ◁ monadMul q ≫ M.actCod ▷ q := by
        rw [whisker_exchange]
    _ = M.X ◁ ((λ_ q).inv ≫ monadUnit q ▷ q ≫ Δ.sec ▷ q ≫ (α_ q q q).hom ≫ q ◁ monadMul q) ≫
        (α_ M.X q q).inv ≫ M.actCod ▷ q := by bicategory
    _ = _ := by rw [monadUnit_whiskerRight_sec, Iso.inv_hom_id_assoc]

/-- The action followed by that inclusion: the section of the monad, then the action on the
first factor. -/
theorem actCod_actCodSection (Δ : SeparabilitySection q) (M : MonadBimod p q) :
    M.actCod ≫ actCodSection Δ M = M.X ◁ Δ.sec ≫ (α_ M.X q q).inv ≫ M.actCod ▷ q := by
  have h : M.actCod ▷ q ≫ M.actCod = (α_ M.X q q).hom ≫ M.X ◁ monadMul q ≫ M.actCod := by
    rw [M.actCod_assoc, Iso.hom_inv_id_assoc]
  calc M.actCod ≫ actCodSection Δ M
      = (ρ_ (M.X ≫ q)).inv ≫ (M.X ≫ q) ◁ (monadUnit q ≫ Δ.sec) ≫ M.actCod ▷ (q ≫ q) ≫
          (α_ M.X q q).inv ≫ M.actCod ▷ q := by
        rw [actCodSection, rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
    _ = (ρ_ (M.X ≫ q)).inv ≫ (M.X ≫ q) ◁ (monadUnit q ≫ Δ.sec) ≫
          (α_ (M.X ≫ q) q q).inv ≫ (M.actCod ▷ q ≫ M.actCod) ▷ q := by bicategory
    _ = (ρ_ (M.X ≫ q)).inv ≫ (M.X ≫ q) ◁ (monadUnit q ≫ Δ.sec) ≫
          (α_ (M.X ≫ q) q q).inv ≫ ((α_ M.X q q).hom ≫ M.X ◁ monadMul q ≫ M.actCod) ▷ q := by
        rw [h]
    _ = M.X ◁ ((ρ_ q).inv ≫ q ◁ monadUnit q ≫ q ◁ Δ.sec ≫ (α_ q q q).inv ≫ monadMul q ▷ q) ≫
          (α_ M.X q q).inv ≫ M.actCod ▷ q := by bicategory
    _ = _ := by rw [whiskerLeft_monadUnit_sec, Iso.inv_hom_id_assoc]

/-- Instance of the source's kind, the unit law of relative composition on one side: the
relative composite `M ∘_Q Q` of a bimodule with the monad acting on itself is `M`, the
projection being the action. -/
def rightUnitComposite (Δ : SeparabilitySection q) (M : MonadBimod p q) :
    RelativeComposite Δ M (regular q) M where
  π := M.actCod
  ι := actCodSection Δ M
  ι_π := actCodSection_actCod Δ M
  π_ι := (actCod_actCodSection Δ M).trans (relIdem_regular_right Δ M).symm
  actDom_eq := by
    change M.actDom = p ◁ actCodSection Δ M ≫ (α_ p M.X q).inv ≫ M.actDom ▷ q ≫ M.actCod
    rw [M.middle_assoc, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, actCodSection_actCod,
      whiskerLeft_id, Category.id_comp]
  actCod_eq := by
    change M.actCod = actCodSection Δ M ▷ q ≫ (α_ M.X q q).hom ≫ M.X ◁ monadMul q ≫ M.actCod
    rw [M.actCod_assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, actCodSection_actCod,
      id_whiskerRight, Category.id_comp]

/-- The inclusion of a bimodule `M` into `P ∘ M` that splits its action: the unit and the
section of `P` followed by the action on the second factor. -/
def actDomSection (Δ : SeparabilitySection p) (M : MonadBimod p q) : M.X ⟶ p ≫ M.X :=
  (λ_ M.X).inv ≫ (monadUnit p ≫ Δ.sec) ▷ M.X ≫ (α_ p p M.X).hom ≫ p ◁ M.actDom

/-- That inclusion followed by the action is the identity of `M`. -/
theorem actDomSection_actDom (Δ : SeparabilitySection p) (M : MonadBimod p q) :
    actDomSection Δ M ≫ M.actDom = 𝟙 M.X := by
  have h := M.mul_actDom
  calc actDomSection Δ M ≫ M.actDom
      = (λ_ M.X).inv ≫ (monadUnit p ≫ Δ.sec) ▷ M.X ≫
          (α_ p p M.X).hom ≫ p ◁ M.actDom ≫ M.actDom := by
        simp only [actDomSection, Category.assoc]
    _ = (λ_ M.X).inv ≫ (monadUnit p ≫ Δ.sec) ▷ M.X ≫ monadMul p ▷ M.X ≫ M.actDom := by
        rw [h]
    _ = (λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ M.actDom := by
        rw [← comp_whiskerRight_assoc, Category.assoc, Δ.sec_mul, Category.comp_id]
    _ = 𝟙 M.X := M.one_actDom

/-- Value: for the monad acting on itself and a bimodule `M`, the idempotent of the pair is the
section of the monad followed by the action on the second factor. -/
theorem relIdem_regular_left (Δ : SeparabilitySection p) (M : MonadBimod p q) :
    relIdem Δ (regular p).toMonadLMod M.toMonadRMod =
      Δ.sec ▷ M.X ≫ (α_ p p M.X).hom ≫ p ◁ M.actDom := by
  calc _ = p ◁ ((λ_ M.X).inv ≫ monadUnit p ▷ M.X ≫ Δ.sec ▷ M.X ≫ (α_ p p M.X).hom) ≫
        (α_ p p (p ≫ M.X)).inv ≫ monadMul p ▷ (p ≫ M.X) ≫ p ◁ M.actDom := by
        rw [relIdem]; simp only [whiskerLeft_comp, Category.assoc]
    _ = ((ρ_ p).inv ≫ p ◁ monadUnit p ≫ p ◁ Δ.sec ≫ (α_ p p p).inv ≫ monadMul p ▷ p) ▷ M.X ≫
        (α_ p p M.X).hom ≫ p ◁ M.actDom := by bicategory
    _ = _ := by rw [whiskerLeft_monadUnit_sec, Iso.inv_hom_id_assoc]

/-- The action followed by that inclusion: the section of the monad, then the action on the
second factor. -/
theorem actDom_actDomSection (Δ : SeparabilitySection p) (M : MonadBimod p q) :
    M.actDom ≫ actDomSection Δ M = Δ.sec ▷ M.X ≫ (α_ p p M.X).hom ≫ p ◁ M.actDom := by
  have h : p ◁ M.actDom ≫ M.actDom = (α_ p p M.X).inv ≫ monadMul p ▷ M.X ≫ M.actDom := by
    rw [M.mul_actDom, Iso.inv_hom_id_assoc]
  calc M.actDom ≫ actDomSection Δ M
      = (λ_ (p ≫ M.X)).inv ≫ (monadUnit p ≫ Δ.sec) ▷ (p ≫ M.X) ≫ (p ≫ p) ◁ M.actDom ≫
          (α_ p p M.X).hom ≫ p ◁ M.actDom := by
        rw [actDomSection, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
    _ = (λ_ (p ≫ M.X)).inv ≫ (monadUnit p ≫ Δ.sec) ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom ≫ p ◁ (p ◁ M.actDom ≫ M.actDom) := by bicategory
    _ = (λ_ (p ≫ M.X)).inv ≫ (monadUnit p ≫ Δ.sec) ▷ (p ≫ M.X) ≫
          (α_ p p (p ≫ M.X)).hom ≫ p ◁ ((α_ p p M.X).inv ≫ monadMul p ▷ M.X ≫ M.actDom) := by
        rw [h]
    _ = ((λ_ p).inv ≫ monadUnit p ▷ p ≫ Δ.sec ▷ p ≫ (α_ p p p).hom ≫ p ◁ monadMul p) ▷ M.X ≫
          (α_ p p M.X).hom ≫ p ◁ M.actDom := by bicategory
    _ = _ := by rw [monadUnit_whiskerRight_sec, Iso.inv_hom_id_assoc]

/-- Instance of the source's kind, the unit law on the other side: the relative composite
`P ∘_P M` of the monad acting on itself with a bimodule is `M`, the projection being the
action. -/
def leftUnitComposite (Δ : SeparabilitySection p) (M : MonadBimod p q) :
    RelativeComposite Δ (regular p) M M where
  π := M.actDom
  ι := actDomSection Δ M
  ι_π := actDomSection_actDom Δ M
  π_ι := (actDom_actDomSection Δ M).trans (relIdem_regular_left Δ M).symm
  actDom_eq := by
    change M.actDom = p ◁ actDomSection Δ M ≫ (α_ p p M.X).inv ≫ monadMul p ▷ M.X ≫ M.actDom
    rw [M.mul_actDom, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, actDomSection_actDom,
      whiskerLeft_id, Category.id_comp]
  actCod_eq := by
    change M.actCod = actDomSection Δ M ▷ q ≫ (α_ p M.X q).hom ≫ p ◁ M.actCod ≫ M.actDom
    rw [← M.middle_assoc, ← comp_whiskerRight_assoc, actDomSection_actDom, id_whiskerRight,
      Category.id_comp]

/-- Instance of the source's kind: over identity monads relative composition is composition.
The bimodule of a composite `f ≫ g` is a relative composite of the bimodules of `f` and `g`,
with identity projection and inclusion. -/
def compComposite (Δ : SeparabilitySection (SeparableMonad.trivial b).p) (f : a ⟶ b)
    (g : b ⟶ c) :
    RelativeComposite Δ (MonadBimod.ofHom f) (MonadBimod.ofHom g) (MonadBimod.ofHom (f ≫ g)) where
  π := 𝟙 (f ≫ g)
  ι := 𝟙 (f ≫ g)
  ι_π := Category.id_comp _
  π_ι := (Category.id_comp _).trans
    (relIdem_id Δ (MonadBimod.ofHom f).toMonadLMod (MonadBimod.ofHom g).toMonadRMod).symm
  actDom_eq := by
    change (λ_ (f ≫ g)).hom =
      𝟙 a ◁ 𝟙 (f ≫ g) ≫ (α_ (𝟙 a) f g).inv ≫ (λ_ f).hom ▷ g ≫ 𝟙 (f ≫ g)
    bicategory
  actCod_eq := by
    change (ρ_ (f ≫ g)).hom =
      𝟙 (f ≫ g) ▷ 𝟙 c ≫ (α_ f g (𝟙 c)).hom ≫ f ◁ (ρ_ g).hom ≫ 𝟙 (f ≫ g)
    bicategory

/-- Over identity monads the projection onto any relative composite is invertible. -/
theorem isIso_π_of_trivial {Δ : SeparabilitySection (SeparableMonad.trivial b).p}
    {M : MonadBimod (SeparableMonad.trivial a).p (SeparableMonad.trivial b).p}
    {N : MonadBimod (SeparableMonad.trivial b).p (SeparableMonad.trivial c).p}
    {K : MonadBimod (SeparableMonad.trivial a).p (SeparableMonad.trivial c).p}
    (C : RelativeComposite Δ M N K) : IsIso C.π :=
  isIso_π_of_id (toTensor C)

end Examples

section Plain

variable {a b c : B} {p : a ⟶ a} [MonObj p] {q : b ⟶ b} [MonObj q] {r : c ⟶ c} [MonObj r]

/-- The composite `M ∘ N` of two bimodules with the outer actions, the monad in the middle not
being divided out: `P` acts through `M` and `R` acts through `N`. -/
def plainComposite (M : MonadBimod p q) (N : MonadBimod q r) : MonadBimod p r where
  X := M.X ≫ N.X
  actDom := (α_ p M.X N.X).inv ≫ M.actDom ▷ N.X
  one_actDom := M.toMonadRMod.comp_one_actDom N.X
  mul_actDom := M.toMonadRMod.comp_mul_actDom N.X
  actCod := (α_ M.X N.X r).hom ≫ M.X ◁ N.actCod
  actCod_one := N.toMonadLMod.comp_actCod_one M.X
  actCod_assoc := N.toMonadLMod.comp_actCod_assoc M.X
  middle_assoc := by
    calc ((α_ p M.X N.X).inv ≫ M.actDom ▷ N.X) ▷ r ≫ (α_ M.X N.X r).hom ≫ M.X ◁ N.actCod
        = (α_ p M.X N.X).inv ▷ r ≫ (α_ (p ≫ M.X) N.X r).hom ≫
            M.actDom ▷ (N.X ≫ r) ≫ M.X ◁ N.actCod := by bicategory
      _ = (α_ p M.X N.X).inv ▷ r ≫ (α_ (p ≫ M.X) N.X r).hom ≫
            (p ≫ M.X) ◁ N.actCod ≫ M.actDom ▷ N.X := by rw [whisker_exchange]
      _ = _ := by bicategory

/-- A relative composite is a retract of the plain composite as a bimodule: its projection is a
map of bimodules from the plain composite. -/
def πHom {Δ : SeparabilitySection q} {M : MonadBimod p q} {N : MonadBimod q r}
    {K : MonadBimod p r} (C : RelativeComposite Δ M N K) : plainComposite M N ⟶ K where
  hom := C.π
  commDom := by
    change ((α_ p M.X N.X).inv ≫ M.actDom ▷ N.X) ≫ C.π = p ◁ C.π ≫ K.actDom
    rw [whiskerLeft_π_actDom C, Category.assoc]
  commCod := by
    change ((α_ M.X N.X r).hom ≫ M.X ◁ N.actCod) ≫ C.π = C.π ▷ r ≫ K.actCod
    rw [π_whiskerRight_actCod C, Category.assoc]

end Plain

section Vect

open TensorProduct

attribute [local instance] prodAlgMonad

/-- Value: for the algebra `ℚ × ℚ`, with idempotents `e₁ = (1, 0)` and `e₂ = (0, 1)`, the
projection onto a relative composite of the algebra with itself kills `e₁ ⊗ e₂`. -/
theorem lin_π_prodAlg {K : MonadBimod prodAlg prodAlg}
    (C : RelativeComposite prodAlgSep (regular prodAlg) (regular prodAlg) K) :
    lin C.π (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)) = 0 := by
  have h1 : ((1, 0) : ℚ × ℚ) * (0, 1) = 0 := by ext <;> simp
  have h0 : lin (relIdem prodAlgSep (regular prodAlg).toMonadLMod (regular prodAlg).toMonadRMod)
      (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ)) =
      (((1, 0) : ℚ × ℚ) * (0, 1) * (1, 0)) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ) +
        (((1, 0) : ℚ × ℚ) * (0, 1) * (0, 1)) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ) :=
    lin_relIdem_prodAlg (1, 0) (0, 1)
  have hz : (((1, 0) : ℚ × ℚ) * (0, 1) * (1, 0)) ⊗ₜ[ℚ] ((1, 0) : ℚ × ℚ) +
      (((1, 0) : ℚ × ℚ) * (0, 1) * (0, 1)) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ) = 0 := by
    rw [h1, zero_mul, zero_mul, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero]
  have h2 := congrArg (fun f => lin f (((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] ((0, 1) : ℚ × ℚ))) (relIdem_π C)
  exact h2.symm.trans ((congrArg (lin C.π) (h0.trans hz)).trans (map_zero _))

/-- Over `ℚ × ℚ` the projection onto a relative composite of the algebra with itself is not
invertible: relative composition is smaller than composition. -/
theorem not_isIso_π_regular_prodAlg {K : MonadBimod prodAlg prodAlg}
    (C : RelativeComposite prodAlgSep (regular prodAlg) (regular prodAlg) K) : ¬ IsIso C.π :=
  not_isIso_π_prodAlg (toTensor C)

/-- Something that is not a relative composite: over `ℚ × ℚ` the plain composite
`(ℚ × ℚ) ⊗ (ℚ × ℚ)` of the algebra with itself, with the outer actions, is not a relative
composite of the algebra with itself, whatever the projection and the inclusion. -/
theorem isEmpty_relativeComposite_plainComposite_prodAlg :
    IsEmpty (RelativeComposite prodAlgSep (regular prodAlg) (regular prodAlg)
      (plainComposite (regular prodAlg) (regular prodAlg))) := by
  refine ⟨fun C => relIdem_prodAlg_ne_id (C.π_ι.symm.trans ?_)⟩
  let f : ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) →ₗ[ℚ] ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) := lin C.π
  let g : ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) →ₗ[ℚ] ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ)) := lin C.ι
  have h1 : f ∘ₗ g = LinearMap.id := congrArg lin C.ι_π
  have h2 : g ∘ₗ f = LinearMap.id :=
    (LinearMap.comp_eq_id_comm ℚ ((ℚ × ℚ) ⊗[ℚ] (ℚ × ℚ))).1 h1
  exact ModuleCat.hom_ext h2

/-- Value: the algebra `ℚ × ℚ`, as a bimodule over itself, is two-dimensional. -/
theorem finrank_regular_prodAlg :
    Module.finrank ℚ (id (α := ModuleCat.{0} ℚ) (regular prodAlg).X).carrier = 2 :=
  (Module.finrank_prod (R := ℚ) (M := ℚ) (M' := ℚ)).trans (by rw [Module.finrank_self])

/-- Value: every relative composite of the algebra `ℚ × ℚ` with itself is two-dimensional, while
`(ℚ × ℚ) ⊗ (ℚ × ℚ)` has dimension four. -/
theorem finrank_relativeComposite_prodAlg {K : MonadBimod prodAlg prodAlg}
    (C : RelativeComposite prodAlgSep (regular prodAlg) (regular prodAlg) K) :
    Module.finrank ℚ (id (α := ModuleCat.{0} ℚ) K.X).carrier = 2 := by
  obtain ⟨e⟩ := nonempty_iso_regular (Δ := prodAlgSep) C
  have h1 : lin e.inv.hom ∘ₗ lin e.hom.hom = LinearMap.id :=
    congrArg (fun f : K ⟶ K => lin f.hom) e.hom_inv_id
  have h2 : lin e.hom.hom ∘ₗ lin e.inv.hom = LinearMap.id :=
    congrArg (fun f : regular prodAlg ⟶ regular prodAlg => lin f.hom) e.inv_hom_id
  exact (LinearEquiv.ofLinear _ _ h2 h1).finrank_eq.trans finrank_regular_prodAlg

end Vect

section Sets

attribute [local instance] monoidMonad

variable {P Q R : Type} [Monoid P] [Monoid Q] [Monoid R]
  {Δ : SeparabilitySection (MonadBimodSanity.asHom Q)}
  {M : MonadBimod (MonadBimodSanity.asHom P) (MonadBimodSanity.asHom Q)}
  {N : MonadBimod (MonadBimodSanity.asHom Q) (MonadBimodSanity.asHom R)}
  {K : MonadBimod (MonadBimodSanity.asHom P) (MonadBimodSanity.asHom R)}

/-- In sets, the projection onto a relative composite is equivariant for the monoid that acts
on the domain side. -/
theorem fn_π_actDom (C : RelativeComposite Δ M N K) (g : P) (m : M.X) (n : N.X) :
    fn C.π (fn M.actDom (g, m), n) = fn K.actDom (g, fn C.π (m, n)) :=
  congrArg (fun f : MonadBimodSanity.asHom P ≫ M.X ≫ N.X ⟶ K.X => fn f (g, (m, n)))
    (whiskerLeft_π_actDom C).symm

/-- In sets, the projection onto a relative composite is equivariant for the monoid that acts
on the codomain side. -/
theorem fn_π_actCod (C : RelativeComposite Δ M N K) (m : M.X) (n : N.X) (h : R) :
    fn C.π (m, fn N.actCod (n, h)) = fn K.actCod (fn C.π (m, n), h) :=
  congrArg (fun f : (M.X ≫ N.X) ≫ MonadBimodSanity.asHom R ⟶ K.X => fn f ((m, n), h))
    (π_whiskerRight_actCod C).symm

/-- In sets, the projection onto a relative composite is balanced for the monoid in the
middle. -/
theorem fn_π_middle (C : RelativeComposite Δ M N K) (m : M.X) (x : Q) (n : N.X) :
    fn C.π (fn M.actCod (m, x), n) = fn C.π (m, fn N.actDom (x, n)) :=
  congrArg (fun f : M.X ≫ MonadBimodSanity.asHom Q ≫ N.X ⟶ K.X => fn f (m, (x, n)))
    (middle_actions_π C)

/-- In sets the monoid in the middle is trivial, and the projection onto a relative composite
is a bijection from the cartesian product. -/
theorem bijective_fn_π_composite (C : RelativeComposite Δ M N K) :
    Function.Bijective (fn C.π) :=
  bijective_fn_π Δ _ _ (toTensor C)

end Sets

section Separable

attribute [local instance] monoidMonad prodAlgMonad

/-- Instance of the source's kind: the algebra `ℚ × ℚ` is a separable monad of the bicategory of
rational vector spaces. -/
noncomputable def prodAlgSeparableMonad : SeparableMonad (MonoidalSingleObj (ModuleCat.{0} ℚ)) where
  obj := vec
  p := prodAlg
  separable := ⟨prodAlgSep⟩

/-- The algebra `ℚ × ℚ`, with its multiplication, is the monad of a separable monad of the
bicategory of rational vector spaces, although its multiplication
`(ℚ × ℚ) ⊗ (ℚ × ℚ) → ℚ × ℚ` is not invertible. -/
theorem exists_separableMonad_prodAlg :
    ∃ S : SeparableMonad (MonoidalSingleObj (ModuleCat.{0} ℚ)),
      S.p = prodAlg ∧ HEq S.monObj prodAlgMonad :=
  ⟨prodAlgSeparableMonad, rfl, HEq.rfl⟩

/-- Among the monads of monoids in sets only that of the trivial monoid is a separable monad. -/
theorem subsingleton_of_separableMonad (S : SeparableMonad (MonoidalSingleObj Type)) {P : Type}
    [Monoid P] (hp : S.p = MonadBimodSanity.asHom P) (hm : HEq S.monObj (monoidMonad P)) :
    Subsingleton P := by
  obtain ⟨Δ⟩ := S.separable
  have key : ∀ (p : pt ⟶ pt) (inst : MonObj p) (_ : SeparabilitySection p),
      p = MonadBimodSanity.asHom P → HEq inst (monoidMonad P) → Subsingleton P := by
    intro p inst Δ hp hm
    subst hp
    obtain rfl := eq_of_heq hm
    exact subsingleton_of_separabilitySection Δ
  exact key S.p S.monObj Δ hp hm

/-- Something that is not a separable monad: no separable monad in sets is the monad of the
monoid `ℤ/2` under multiplication. -/
theorem not_separableMonad_zmod (S : SeparableMonad (MonoidalSingleObj Type))
    (hp : S.p = MonadBimodSanity.asHom (ZMod 2)) : ¬ HEq S.monObj (monoidMonad (ZMod 2)) :=
  fun hm => absurd ((subsingleton_of_separableMonad S hp hm).elim 0 1) (by decide)

/-- A separable monad is determined by its monad: no section of the multiplication is chosen. -/
theorem separableMonad_ext {S T : SeparableMonad B}
    (h : (⟨S.obj, S.p, S.monObj⟩ : Σ (a : B) (p : a ⟶ a), MonObj p) = ⟨T.obj, T.p, T.monObj⟩) :
    S = T := by
  cases S
  cases T
  cases h
  rfl

/-- Link: the monad of a separable monad is separable in the sense of the predicate
`IsSeparableMonad` on monads. -/
theorem isSeparableMonad_p (S : SeparableMonad B) : IsSeparableMonad S.p :=
  nonempty_separabilitySection_iff_isSeparableMonad.1 S.separable

/-- Link: the separable monads are exactly the monads that satisfy the predicate
`IsSeparableMonad`: a monad `p` on an object `a` is the monad of a separable monad iff it is
separable. -/
theorem exists_separableMonad_iff_isSeparableMonad {a : B} (p : a ⟶ a) [MonObj p] :
    (∃ S : SeparableMonad B, (⟨S.obj, S.p, S.monObj⟩ : Σ (a : B) (p : a ⟶ a), MonObj p) =
      ⟨a, p, inferInstance⟩) ↔ IsSeparableMonad p := by
  constructor
  · rintro ⟨⟨obj, q, sep⟩, hS⟩
    cases hS
    exact nonempty_separabilitySection_iff_isSeparableMonad.1 sep
  · exact fun h => ⟨⟨a, p, nonempty_separabilitySection_iff_isSeparableMonad.2 h⟩, rfl⟩

/-- Link with the two-sided form of the bimodule condition: a section of the multiplication is
a separability section exactly when multiplying on both sides and then applying it is applying
it in the middle and then multiplying on both sides. -/
theorem separabilitySection_iff_twoSided {a : B} (p : a ⟶ a) [MonObj p] (sec : p ⟶ p ≫ p) :
    (∃ Δ : SeparabilitySection p, Δ.sec = sec) ↔
      (sec ≫ monadMul p = 𝟙 p ∧
        monadMul p ▷ p ≫ monadMul p ≫ sec =
          (α_ p p p).hom ≫ p ◁ (sec ▷ p) ≫ p ◁ (α_ p p p).hom ≫ (α_ p p (p ≫ p)).inv ≫
            monadMul p ▷ (p ≫ p) ≫ p ◁ monadMul p) := by
  have hl : monadUnit p ▷ p ≫ monadMul p = (λ_ p).hom := MonObj.one_mul p
  have hr : p ◁ monadUnit p ≫ monadMul p = (ρ_ p).hom := MonObj.mul_one p
  have ha : monadMul p ▷ p ≫ monadMul p =
      (α_ p p p).hom ≫ p ◁ monadMul p ≫ monadMul p := MonObj.mul_assoc p
  have e : (α_ p p p).hom ≫ p ◁ (sec ▷ p) ≫ p ◁ (α_ p p p).hom ≫ (α_ p p (p ≫ p)).inv ≫
      monadMul p ▷ (p ≫ p) ≫ p ◁ monadMul p =
      (p ◁ sec) ▷ p ≫ ((α_ p p p).inv ≫ monadMul p ▷ p) ▷ p ≫ (α_ p p p).hom ≫
        p ◁ monadMul p := by bicategory
  have key : (monadMul p ▷ p ≫ monadMul p ≫ sec =
      (α_ p p p).hom ≫ p ◁ (sec ▷ p) ≫ p ◁ (α_ p p p).hom ≫ (α_ p p (p ≫ p)).inv ≫
        monadMul p ▷ (p ≫ p) ≫ p ◁ monadMul p) ↔
      ((monadMul p ≫ sec = p ◁ sec ≫ (α_ p p p).inv ≫ monadMul p ▷ p) ∧
        (monadMul p ≫ sec = sec ▷ p ≫ (α_ p p p).hom ≫ p ◁ monadMul p)) := by
    rw [e]
    constructor
    · intro h
      constructor
      ·
        have e1 : monadMul p ≫ sec = p ◁ ((ρ_ p).inv ≫ p ◁ monadUnit p) ≫ (α_ p p p).inv ≫
            monadMul p ▷ p ≫ monadMul p ≫ sec := by
          rw [reassoc_of% ha, Iso.inv_hom_id_assoc, ← whiskerLeft_comp_assoc, Category.assoc,
            hr, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]
        have e2 : p ◁ ((ρ_ p).inv ≫ p ◁ monadUnit p) ≫ (α_ p p p).inv =
            (ρ_ (p ≫ p)).inv ≫ (p ≫ p) ◁ monadUnit p := by bicategory
        have e3 : (ρ_ (p ≫ p)).inv ≫ (p ≫ p) ◁ monadUnit p ≫ (α_ p p p).hom ≫
            p ◁ monadMul p = 𝟙 (p ≫ p) := by
          calc (ρ_ (p ≫ p)).inv ≫ (p ≫ p) ◁ monadUnit p ≫ (α_ p p p).hom ≫ p ◁ monadMul p
              = p ◁ ((ρ_ p).inv ≫ p ◁ monadUnit p ≫ monadMul p) := by bicategory
            _ = 𝟙 (p ≫ p) := by rw [hr, Iso.inv_hom_id, whiskerLeft_id]
        rw [e1, h, reassoc_of% e2, ← comp_whiskerRight_assoc, whisker_exchange_assoc,
          ← rightUnitor_inv_naturality_assoc, e3, Category.comp_id]
      ·
        have e1 : monadMul p ≫ sec = ((λ_ p).inv ≫ monadUnit p ▷ p) ▷ p ≫
            monadMul p ▷ p ≫ monadMul p ≫ sec := by
          rw [← comp_whiskerRight_assoc, Category.assoc, hl, Iso.inv_hom_id, id_whiskerRight,
            Category.id_comp]
        have k : ((λ_ p).inv ≫ monadUnit p ▷ p) ≫ p ◁ sec ≫ (α_ p p p).inv ≫
            monadMul p ▷ p = sec := by
          calc ((λ_ p).inv ≫ monadUnit p ▷ p) ≫ p ◁ sec ≫ (α_ p p p).inv ≫ monadMul p ▷ p
              = (λ_ p).inv ≫ 𝟙 a ◁ sec ≫ monadUnit p ▷ (p ≫ p) ≫ (α_ p p p).inv ≫
                  monadMul p ▷ p := by
                rw [Category.assoc, ← whisker_exchange_assoc]
            _ = sec ≫ (λ_ (p ≫ p)).inv ≫ monadUnit p ▷ (p ≫ p) ≫ (α_ p p p).inv ≫
                  monadMul p ▷ p := by
                rw [← leftUnitor_inv_naturality_assoc]
            _ = sec ≫ ((λ_ p).inv ≫ monadUnit p ▷ p ≫ monadMul p) ▷ p := by bicategory
            _ = sec := by rw [hl, Iso.inv_hom_id, id_whiskerRight, Category.comp_id]
        rw [e1, h, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, k]
    · rintro ⟨hd, hc⟩
      rw [hc, ← comp_whiskerRight_assoc, hd]
      simp only [comp_whiskerRight, Category.assoc]
  constructor
  · rintro ⟨Δ, rfl⟩
    exact ⟨Δ.sec_mul, key.mpr ⟨Δ.mul_sec_dom, Δ.mul_sec_cod⟩⟩
  · rintro ⟨hs, h2⟩
    obtain ⟨hd, hc⟩ := key.mp h2
    exact ⟨⟨sec, hs, hd, hc⟩, rfl⟩

end Separable

end CategoryTheory.Bicategory.RelativeCompositeSanity
