import Canon.CategoryTheory.Bicategory.Monad.RelativeComposite
import Canon.Lemmas.CategoryTheory.Bicategory.RelativeComposition
import Mathlib.CategoryTheory.Idempotents.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The idempotent completion of a 2-category

A bicategory `B` is locally idempotent complete when every idempotent 2-morphism splits, that is,
when all its hom categories are idempotent complete. For such a `B` this file constructs the
bicategory with the separable monads of `B` as objects, bimodules as 1-morphisms and
bimodule maps as 2-morphisms. The composite of two bimodules is their relative composite
over the monad in the middle: a splitting of the idempotent `relIdem` on the composite of the
underlying 1-morphisms, with the two outer actions.

All equations between 2-morphisms out of a relative composite are checked after the projection
onto it, which is a split epimorphism.

## Main definitions

* `MonadBimod.composite`: two composable bimodules with only the outer monads acting.
* `IdempotentCompletion.comp`: the relative composite, chosen by splitting an idempotent.
* `IdempotentCompletion B`: the bicategory structure on `SeparableMonad B`.
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- A section of the multiplication of a separable monad. -/
noncomputable def SeparableMonad.sep (P : SeparableMonad B) : SeparabilitySection P.p :=
  P.separable.some

namespace MonadBimod

section Composite

variable {a b c d : B} {p : a ⟶ a} [MonObj p] {q : b ⟶ b} [MonObj q] {r : c ⟶ c} [MonObj r]
  {s : d ⟶ d} [MonObj s]

/-- A map of bimodules as a map of modules over the monad on the domain side. -/
@[simps]
def Hom.toRModHom {M N : MonadBimod p q} (f : M ⟶ N) : M.toMonadRMod ⟶ N.toMonadRMod where
  hom := f.hom
  comm := f.commDom

/-- A map of bimodules as a map of modules over the monad on the codomain side. -/
@[simps]
def Hom.toLModHom {M N : MonadBimod p q} (f : M ⟶ N) : M.toMonadLMod ⟶ N.toMonadLMod where
  hom := f.hom
  comm := f.commCod

/-- Maps of bimodules agree when their 2-morphisms do. -/
theorem hom_ext {M N : MonadBimod p q} {f g : M ⟶ N} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

@[simp]
theorem id_hom' (M : MonadBimod p q) : Hom.hom (𝟙 M) = 𝟙 M.X := rfl

@[simp]
theorem comp_hom' {M N K : MonadBimod p q} (f : M ⟶ N) (g : N ⟶ K) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

/-- The composite of the underlying 1-morphisms of two bimodules with the outer actions. -/
@[reducible]
def composite (M : MonadBimod p q) (N : MonadBimod q r) : MonadBimod p r where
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
            (M.actDom ▷ (N.X ≫ r) ≫ M.X ◁ N.actCod) := by bicategory
      _ = (α_ p M.X N.X).inv ▷ r ≫ (α_ (p ≫ M.X) N.X r).hom ≫
            ((p ≫ M.X) ◁ N.actCod ≫ M.actDom ▷ N.X) := by rw [whisker_exchange]
      _ = _ := by bicategory

/-- Whiskering of the composite by a map of the second bimodule. -/
@[simps]
def compositeWhiskerLeft (M : MonadBimod p q) {N N' : MonadBimod q r} (g : N ⟶ N') :
    M.composite N ⟶ M.composite N' where
  hom := M.X ◁ g.hom
  commDom := M.toMonadRMod.whiskerLeft_comm g.hom
  commCod := by
    change ((α_ M.X N.X r).hom ≫ M.X ◁ N.actCod) ≫ M.X ◁ g.hom =
      (M.X ◁ g.hom) ▷ r ≫ (α_ M.X N'.X r).hom ≫ M.X ◁ N'.actCod
    rw [Category.assoc, ← whiskerLeft_comp, g.commCod]
    bicategory

/-- Whiskering of the composite by a map of the first bimodule. -/
@[simps]
def compositeWhiskerRight {M M' : MonadBimod p q} (f : M ⟶ M') (N : MonadBimod q r) :
    M.composite N ⟶ M'.composite N where
  hom := f.hom ▷ N.X
  commDom := by
    change ((α_ p M.X N.X).inv ≫ M.actDom ▷ N.X) ≫ f.hom ▷ N.X =
      p ◁ f.hom ▷ N.X ≫ (α_ p M'.X N.X).inv ≫ M'.actDom ▷ N.X
    rw [Category.assoc, ← comp_whiskerRight, f.commDom]
    bicategory
  commCod := N.toMonadLMod.whiskerRight_comm f.hom

/-- The associator of `B` as a map of composites of bimodules. -/
@[simps]
def compositeAssocHom (M : MonadBimod p q) (N : MonadBimod q r) (O : MonadBimod r s) :
    (M.composite N).composite O ⟶ M.composite (N.composite O) where
  hom := (α_ M.X N.X O.X).hom
  commDom := by simp only [composite]; bicategory
  commCod := by simp only [composite]; bicategory

/-- The inverse associator of `B` as a map of composites of bimodules. -/
@[simps]
def compositeAssocInv (M : MonadBimod p q) (N : MonadBimod q r) (O : MonadBimod r s) :
    M.composite (N.composite O) ⟶ (M.composite N).composite O where
  hom := (α_ M.X N.X O.X).inv
  commDom := by simp only [composite]; bicategory
  commCod := by simp only [composite]; bicategory

/-- The action on the domain side as a map from the composite with the regular bimodule. -/
@[simps]
def actDomHom (M : MonadBimod p q) : (regular p).composite M ⟶ M where
  hom := M.actDom
  commDom := by
    change ((α_ p p M.X).inv ≫ monadMul p ▷ M.X) ≫ M.actDom = p ◁ M.actDom ≫ M.actDom
    rw [Category.assoc, M.mul_actDom, Iso.inv_hom_id_assoc]
  commCod := by
    change ((α_ p M.X q).hom ≫ p ◁ M.actCod) ≫ M.actDom = M.actDom ▷ q ≫ M.actCod
    rw [Category.assoc, M.middle_assoc]

/-- The action on the codomain side as a map from the composite with the regular bimodule. -/
@[simps]
def actCodHom (M : MonadBimod p q) : M.composite (regular q) ⟶ M where
  hom := M.actCod
  commDom := by
    change ((α_ p M.X q).inv ≫ M.actDom ▷ q) ≫ M.actCod = p ◁ M.actCod ≫ M.actDom
    rw [Category.assoc, M.middle_assoc, Iso.inv_hom_id_assoc]
  commCod := by
    change ((α_ M.X q q).hom ≫ M.X ◁ monadMul q) ≫ M.actCod = M.actCod ▷ q ≫ M.actCod
    rw [Category.assoc, M.actCod_assoc, Iso.hom_inv_id_assoc]

/-- An invertible map of bimodules from an isomorphism of 1-morphisms commuting with the
actions. -/
def isoMk {M N : MonadBimod p q} (f : M ⟶ N) (g : N.X ⟶ M.X) (h₁ : f.hom ≫ g = 𝟙 M.X)
    (h₂ : g ≫ f.hom = 𝟙 N.X) : M ≅ N where
  hom := f
  inv :=
    { hom := g
      commDom := by
        calc N.actDom ≫ g = p ◁ (g ≫ f.hom) ≫ N.actDom ≫ g := by
              rw [h₂, Bicategory.whiskerLeft_id, Category.id_comp]
          _ = p ◁ g ≫ (M.actDom ≫ f.hom) ≫ g := by
              rw [f.commDom]; simp only [Bicategory.whiskerLeft_comp, Category.assoc]
          _ = p ◁ g ≫ M.actDom := by rw [Category.assoc, h₁, Category.comp_id]
      commCod := by
        calc N.actCod ≫ g = (g ≫ f.hom) ▷ q ≫ N.actCod ≫ g := by
              rw [h₂, id_whiskerRight, Category.id_comp]
          _ = g ▷ q ≫ (M.actCod ≫ f.hom) ≫ g := by
              rw [f.commCod]; simp only [comp_whiskerRight, Category.assoc]
          _ = g ▷ q ≫ M.actCod := by rw [Category.assoc, h₁, Category.comp_id] }
  hom_inv_id := Hom.ext h₁
  inv_hom_id := Hom.ext h₂

@[simp]
theorem isoMk_hom {M N : MonadBimod p q} (f : M ⟶ N) (g : N.X ⟶ M.X) (h₁ : f.hom ≫ g = 𝟙 M.X)
    (h₂ : g ≫ f.hom = 𝟙 N.X) : (isoMk f g h₁ h₂).hom = f := rfl

namespace RelativeComposite

variable {Δ : SeparabilitySection q} {M : MonadBimod p q} {N : MonadBimod q r}
  {K : MonadBimod p r}

/-- The projection absorbs the idempotent. -/
theorem relIdem_π (C : RelativeComposite Δ M N K) :
    relIdem Δ M.toMonadLMod N.toMonadRMod ≫ C.π = C.π := by
  rw [← C.π_ι, Category.assoc, C.ι_π, Category.comp_id]

/-- The inclusion absorbs the idempotent. -/
theorem ι_relIdem (C : RelativeComposite Δ M N K) :
    C.ι ≫ relIdem Δ M.toMonadLMod N.toMonadRMod = C.ι := by
  rw [← C.π_ι, ← Category.assoc, C.ι_π, Category.id_comp]

/-- The projection coequalises the two actions of the monad in the middle. -/
theorem balanced (C : RelativeComposite Δ M N K) :
    (α_ M.X q N.X).inv ≫ M.actCod ▷ N.X ≫ C.π = M.X ◁ N.actDom ≫ C.π := by
  rw [← C.relIdem_π]
  simpa only [Category.assoc] using
    congrArg (· ≫ C.π) (relIdem_coequalizes Δ M.toMonadLMod N.toMonadRMod)

/-- The projection is an epimorphism. -/
theorem cancel_π (C : RelativeComposite Δ M N K) {Z : a ⟶ c} {f g : K.X ⟶ Z}
    (h : C.π ≫ f = C.π ≫ g) : f = g := by
  simpa only [← Category.assoc, C.ι_π, Category.id_comp] using congrArg (C.ι ≫ ·) h

/-- The projection as a map of bimodules from the composite. -/
@[simps]
def πHom (C : RelativeComposite Δ M N K) : M.composite N ⟶ K where
  hom := C.π
  commDom := by
    change ((α_ p M.X N.X).inv ≫ M.actDom ▷ N.X) ≫ C.π = p ◁ C.π ≫ K.actDom
    rw [C.actDom_eq, ← whiskerLeft_comp_assoc, C.π_ι,
      reassoc_of% whiskerLeft_relIdem_actDom Δ M N, C.relIdem_π, Category.assoc]
  commCod := by
    change ((α_ M.X N.X r).hom ≫ M.X ◁ N.actCod) ≫ C.π = C.π ▷ r ≫ K.actCod
    rw [C.actCod_eq, ← comp_whiskerRight_assoc, C.π_ι,
      reassoc_of% relIdem_whiskerRight_actCod Δ M N, C.relIdem_π, Category.assoc]

/-- The inclusion as a map of bimodules into the composite. -/
@[simps]
def ιHom (C : RelativeComposite Δ M N K) : K ⟶ M.composite N where
  hom := C.ι
  commDom := by
    change K.actDom ≫ C.ι = p ◁ C.ι ≫ (α_ p M.X N.X).inv ≫ M.actDom ▷ N.X
    rw [C.actDom_eq]
    simp only [Category.assoc, C.π_ι]
    rw [← whiskerLeft_relIdem_actDom Δ M N, ← whiskerLeft_comp_assoc, C.ι_relIdem]
  commCod := by
    change K.actCod ≫ C.ι = C.ι ▷ r ≫ (α_ M.X N.X r).hom ≫ M.X ◁ N.actCod
    rw [C.actCod_eq]
    simp only [Category.assoc, C.π_ι]
    rw [← relIdem_whiskerRight_actCod Δ M N, ← comp_whiskerRight_assoc, C.ι_relIdem]

end RelativeComposite

end Composite

end MonadBimod

namespace IdempotentCompletion

open MonadBimod

variable [∀ a b : B, IsIdempotentComplete (a ⟶ b)]
  {P Q R S T : SeparableMonad B}

/-- Two bimodules over separable monads have a relative composite, idempotents being split. -/
theorem exists_rel (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) :
    ∃ K : MonadBimod P.p R.p, Nonempty (RelativeComposite Q.sep M N K) := by
  obtain ⟨X, ι, π, h₁, h₂⟩ := IsIdempotentComplete.idempotents_split (M.X ≫ N.X)
    (relIdem Q.sep M.toMonadLMod N.toMonadRMod) (relIdem_idem _ _ _)
  let T : RelativeTensor Q.sep M.toMonadLMod N.toMonadRMod := ⟨X, π, ι, h₁, h₂⟩
  exact ⟨T.bimod, ⟨⟨π, ι, h₁, h₂, rfl, rfl⟩⟩⟩

/-- The composite of two bimodules over separable monads: a relative composite over the monad
in the middle. -/
noncomputable def comp (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) : MonadBimod P.p R.p :=
  (exists_rel M N).choose

/-- The composite of two bimodules is their relative composite. -/
noncomputable def rel (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) :
    RelativeComposite Q.sep M N (comp M N) :=
  (exists_rel M N).choose_spec.some

/-- Whiskering by a bimodule on the first side. -/
noncomputable def whiskerLeftHom (M : MonadBimod P.p Q.p) {N N' : MonadBimod Q.p R.p}
    (g : N ⟶ N') : comp M N ⟶ comp M N' :=
  (rel M N).ιHom ≫ compositeWhiskerLeft M g ≫ (rel M N').πHom

/-- Whiskering by a bimodule on the second side. -/
noncomputable def whiskerRightHom {M M' : MonadBimod P.p Q.p} (f : M ⟶ M')
    (N : MonadBimod Q.p R.p) : comp M N ⟶ comp M' N :=
  (rel M N).ιHom ≫ compositeWhiskerRight f N ≫ (rel M' N).πHom

@[reassoc]
theorem π_whiskerLeftHom (M : MonadBimod P.p Q.p) {N N' : MonadBimod Q.p R.p} (g : N ⟶ N') :
    (rel M N).π ≫ (whiskerLeftHom M g).hom = M.X ◁ g.hom ≫ (rel M N').π := by
  have h := relIdem_naturality_right Q.sep M.toMonadLMod (Hom.toRModHom g)
  simp only [Hom.toRModHom_hom] at h
  simp only [whiskerLeftHom, comp_hom', RelativeComposite.ιHom_hom,
    compositeWhiskerLeft_hom, RelativeComposite.πHom_hom]
  rw [reassoc_of% (rel M N).π_ι, reassoc_of% h, (rel M N').relIdem_π]

@[reassoc]
theorem π_whiskerRightHom {M M' : MonadBimod P.p Q.p} (f : M ⟶ M')
    (N : MonadBimod Q.p R.p) :
    (rel M N).π ≫ (whiskerRightHom f N).hom = f.hom ▷ N.X ≫ (rel M' N).π := by
  have h := relIdem_naturality_left Q.sep (Hom.toLModHom f) N.toMonadRMod
  simp only [Hom.toLModHom_hom] at h
  simp only [whiskerRightHom, comp_hom', RelativeComposite.ιHom_hom,
    compositeWhiskerRight_hom, RelativeComposite.πHom_hom]
  rw [reassoc_of% (rel M N).π_ι, reassoc_of% h, (rel M' N).relIdem_π]

/-- The associativity map of relative composition. -/
noncomputable def assocHom (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p)
    (O : MonadBimod R.p S.p) : comp (comp M N) O ⟶ comp M (comp N O) :=
  (rel (comp M N) O).ιHom ≫ compositeWhiskerRight (rel M N).ιHom O ≫
    compositeAssocHom M N O ≫ compositeWhiskerLeft M (rel N O).πHom ≫
      (rel M (comp N O)).πHom

/-- The inverse associativity map of relative composition. -/
noncomputable def assocInv (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p)
    (O : MonadBimod R.p S.p) : comp M (comp N O) ⟶ comp (comp M N) O :=
  (rel M (comp N O)).ιHom ≫ compositeWhiskerLeft M (rel N O).ιHom ≫
    compositeAssocInv M N O ≫ compositeWhiskerRight (rel M N).πHom O ≫
      (rel (comp M N) O).πHom

@[reassoc]
theorem π_assocHom (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p)
    (O : MonadBimod R.p S.p) :
    (rel M N).π ▷ O.X ≫ (rel (comp M N) O).π ≫ (assocHom M N O).hom =
      (α_ M.X N.X O.X).hom ≫ M.X ◁ (rel N O).π ≫ (rel M (comp N O)).π := by
  have h₁ := relIdem_naturality_left R.sep (Hom.toLModHom (rel M N).ιHom) O.toMonadRMod
  simp only [Hom.toLModHom_hom, RelativeComposite.ιHom_hom] at h₁
  have h₂ : relIdem R.sep (M.composite N).toMonadLMod O.toMonadRMod =
      (α_ M.X N.X O.X).hom ≫ M.X ◁ relIdem R.sep N.toMonadLMod O.toMonadRMod ≫
        (α_ M.X N.X O.X).inv :=
    relIdem_compFunctor_left R.sep N.toMonadLMod O.toMonadRMod M.X
  have h₃ : relIdem Q.sep M.toMonadLMod (N.composite O).toMonadRMod =
      (α_ M.X N.X O.X).inv ≫ relIdem Q.sep M.toMonadLMod N.toMonadRMod ▷ O.X ≫
        (α_ M.X N.X O.X).hom :=
    relIdem_compFunctor_right Q.sep M.toMonadLMod N.toMonadRMod O.X
  have h₄ := relIdem_naturality_right Q.sep M.toMonadLMod (Hom.toRModHom (rel N O).πHom)
  simp only [Hom.toRModHom_hom, RelativeComposite.πHom_hom] at h₄
  calc (rel M N).π ▷ O.X ≫ (rel (comp M N) O).π ≫ (assocHom M N O).hom
      = (rel M N).π ▷ O.X ≫
          (relIdem R.sep (comp M N).toMonadLMod O.toMonadRMod ≫ (rel M N).ι ▷ O.X) ≫
          (α_ M.X N.X O.X).hom ≫ M.X ◁ (rel N O).π ≫ (rel M (comp N O)).π := by
        simp only [assocHom, comp_hom', RelativeComposite.ιHom_hom,
          compositeWhiskerRight_hom, compositeAssocHom_hom, compositeWhiskerLeft_hom,
          RelativeComposite.πHom_hom]
        rw [reassoc_of% (rel (comp M N) O).π_ι]
        simp only [Category.assoc]
    _ = ((rel M N).π ≫ (rel M N).ι) ▷ O.X ≫
          relIdem R.sep (M.composite N).toMonadLMod O.toMonadRMod ≫
          (α_ M.X N.X O.X).hom ≫ M.X ◁ (rel N O).π ≫ (rel M (comp N O)).π := by
        erw [h₁]
        simp only [comp_whiskerRight, Category.assoc]
    _ = relIdem Q.sep M.toMonadLMod N.toMonadRMod ▷ O.X ≫ (α_ M.X N.X O.X).hom ≫
          M.X ◁ (rel N O).π ≫ (rel M (comp N O)).π := by
        rw [(rel M N).π_ι, h₂]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
        rw [← whiskerLeft_comp_assoc, (rel N O).relIdem_π]
    _ = (α_ M.X N.X O.X).hom ≫
          relIdem Q.sep M.toMonadLMod (N.composite O).toMonadRMod ≫
          M.X ◁ (rel N O).π ≫ (rel M (comp N O)).π := by
        rw [h₃]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = _ := by
        erw [reassoc_of% h₄, (rel M (comp N O)).relIdem_π]

@[reassoc]
theorem π_assocInv (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p)
    (O : MonadBimod R.p S.p) :
    M.X ◁ (rel N O).π ≫ (rel M (comp N O)).π ≫ (assocInv M N O).hom =
      (α_ M.X N.X O.X).inv ≫ (rel M N).π ▷ O.X ≫ (rel (comp M N) O).π := by
  have h₁ := relIdem_naturality_right Q.sep M.toMonadLMod (Hom.toRModHom (rel N O).ιHom)
  simp only [Hom.toRModHom_hom, RelativeComposite.ιHom_hom] at h₁
  have h₂ : relIdem Q.sep M.toMonadLMod (N.composite O).toMonadRMod =
      (α_ M.X N.X O.X).inv ≫ relIdem Q.sep M.toMonadLMod N.toMonadRMod ▷ O.X ≫
        (α_ M.X N.X O.X).hom :=
    relIdem_compFunctor_right Q.sep M.toMonadLMod N.toMonadRMod O.X
  have h₃ : relIdem R.sep (M.composite N).toMonadLMod O.toMonadRMod =
      (α_ M.X N.X O.X).hom ≫ M.X ◁ relIdem R.sep N.toMonadLMod O.toMonadRMod ≫
        (α_ M.X N.X O.X).inv :=
    relIdem_compFunctor_left R.sep N.toMonadLMod O.toMonadRMod M.X
  have h₄ := relIdem_naturality_left R.sep (Hom.toLModHom (rel M N).πHom) O.toMonadRMod
  simp only [Hom.toLModHom_hom, RelativeComposite.πHom_hom] at h₄
  calc M.X ◁ (rel N O).π ≫ (rel M (comp N O)).π ≫ (assocInv M N O).hom
      = M.X ◁ (rel N O).π ≫
          (relIdem Q.sep M.toMonadLMod (comp N O).toMonadRMod ≫ M.X ◁ (rel N O).ι) ≫
          (α_ M.X N.X O.X).inv ≫ (rel M N).π ▷ O.X ≫ (rel (comp M N) O).π := by
        simp only [assocInv, comp_hom', RelativeComposite.ιHom_hom,
          compositeWhiskerLeft_hom, compositeAssocInv_hom, compositeWhiskerRight_hom,
          RelativeComposite.πHom_hom]
        rw [reassoc_of% (rel M (comp N O)).π_ι]
        simp only [Category.assoc]
    _ = M.X ◁ ((rel N O).π ≫ (rel N O).ι) ≫
          relIdem Q.sep M.toMonadLMod (N.composite O).toMonadRMod ≫
          (α_ M.X N.X O.X).inv ≫ (rel M N).π ▷ O.X ≫ (rel (comp M N) O).π := by
        erw [h₁]
        simp only [Bicategory.whiskerLeft_comp, Category.assoc]
    _ = M.X ◁ relIdem R.sep N.toMonadLMod O.toMonadRMod ≫ (α_ M.X N.X O.X).inv ≫
          (rel M N).π ▷ O.X ≫ (rel (comp M N) O).π := by
        rw [(rel N O).π_ι, h₂]
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← comp_whiskerRight_assoc, (rel M N).relIdem_π]
    _ = (α_ M.X N.X O.X).inv ≫
          relIdem R.sep (M.composite N).toMonadLMod O.toMonadRMod ≫
          (rel M N).π ▷ O.X ≫ (rel (comp M N) O).π := by
        rw [h₃]
        simp only [Category.assoc, Iso.inv_hom_id_assoc]
    _ = _ := by
        erw [reassoc_of% h₄, (rel (comp M N) O).relIdem_π]

/-- A 2-morphism out of a threefold composite is determined after both projections. -/
theorem cancel_π₂ (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) (O : MonadBimod R.p S.p)
    {Z : P.obj ⟶ S.obj} {f g : (comp (comp M N) O).X ⟶ Z}
    (h : (rel M N).π ▷ O.X ≫ (rel (comp M N) O).π ≫ f =
      (rel M N).π ▷ O.X ≫ (rel (comp M N) O).π ≫ g) : f = g := by
  refine (rel (comp M N) O).cancel_π ?_
  simpa only [← comp_whiskerRight_assoc, (rel M N).ι_π, id_whiskerRight, Category.id_comp]
    using congrArg ((rel M N).ι ▷ O.X ≫ ·) h

/-- A 2-morphism out of a threefold composite bracketed to the right is determined after both
projections. -/
theorem cancel_π₂' (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) (O : MonadBimod R.p S.p)
    {Z : P.obj ⟶ S.obj} {f g : (comp M (comp N O)).X ⟶ Z}
    (h : M.X ◁ (rel N O).π ≫ (rel M (comp N O)).π ≫ f =
      M.X ◁ (rel N O).π ≫ (rel M (comp N O)).π ≫ g) : f = g := by
  refine (rel M (comp N O)).cancel_π ?_
  simpa only [← whiskerLeft_comp_assoc, (rel N O).ι_π, Bicategory.whiskerLeft_id,
    Category.id_comp] using congrArg (M.X ◁ (rel N O).ι ≫ ·) h

/-- A 2-morphism out of a fourfold composite is determined after the three projections. -/
theorem cancel_π₃ (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) (O : MonadBimod R.p S.p)
    (K : MonadBimod S.p T.p) {Z : P.obj ⟶ T.obj}
    {f g : (comp (comp (comp M N) O) K).X ⟶ Z}
    (h : ((rel M N).π ▷ O.X) ▷ K.X ≫ (rel (comp M N) O).π ▷ K.X ≫
        (rel (comp (comp M N) O) K).π ≫ f =
      ((rel M N).π ▷ O.X) ▷ K.X ≫ (rel (comp M N) O).π ▷ K.X ≫
        (rel (comp (comp M N) O) K).π ≫ g) : f = g := by
  refine cancel_π₂ (comp M N) O K ?_
  simpa only [← comp_whiskerRight_assoc, ← comp_whiskerRight, (rel M N).ι_π, id_whiskerRight,
    Category.id_comp] using congrArg (((rel M N).ι ▷ O.X) ▷ K.X ≫ ·) h

/-- The associator of relative composition. -/
noncomputable def assocIso (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p)
    (O : MonadBimod R.p S.p) : comp (comp M N) O ≅ comp M (comp N O) where
  hom := assocHom M N O
  inv := assocInv M N O
  hom_inv_id := hom_ext <| cancel_π₂ M N O <| by
    simp only [comp_hom', id_hom', π_assocHom_assoc, π_assocInv, Iso.hom_inv_id_assoc,
      Category.comp_id]
  inv_hom_id := hom_ext <| cancel_π₂' M N O <| by
    simp only [comp_hom', id_hom', π_assocInv_assoc, π_assocHom, Iso.inv_hom_id_assoc,
      Category.comp_id]

/-- The map `comp (regular P.p) M ⟶ M` given by the action. -/
noncomputable def leftUnitorHom (M : MonadBimod P.p Q.p) : comp (regular P.p) M ⟶ M :=
  (rel (regular P.p) M).ιHom ≫ actDomHom M

@[reassoc]
theorem π_leftUnitorHom (M : MonadBimod P.p Q.p) :
    (rel (regular P.p) M).π ≫ (leftUnitorHom M).hom = M.actDom := by
  simp only [leftUnitorHom, comp_hom', RelativeComposite.ιHom_hom, actDomHom_hom]
  rw [reassoc_of% (rel (regular P.p) M).π_ι]
  refine relIdem_comp_eq_self _ _ _ _ ?_
  change (α_ P.p P.p M.X).inv ≫ monadMul P.p ▷ M.X ≫ M.actDom = P.p ◁ M.actDom ≫ M.actDom
  rw [M.mul_actDom, Iso.inv_hom_id_assoc]

/-- The left unitor of relative composition: the action, with inverse the unit followed by the
projection. -/
noncomputable def leftUnitorIso (M : MonadBimod P.p Q.p) : comp (regular P.p) M ≅ M :=
  isoMk (leftUnitorHom M) ((λ_ M.X).inv ≫ monadUnit P.p ▷ M.X ≫ (rel (regular P.p) M).π)
    ((rel (regular P.p) M).cancel_π <| by
      have h := (rel (regular P.p) M).balanced
      change (α_ P.p P.p M.X).inv ≫ monadMul P.p ▷ M.X ≫ (rel (regular P.p) M).π =
        P.p ◁ M.actDom ≫ (rel (regular P.p) M).π at h
      have u : monadUnit P.p ▷ P.p ≫ monadMul P.p = (λ_ P.p).hom := MonObj.one_mul P.p
      rw [π_leftUnitorHom_assoc, Category.comp_id, leftUnitor_inv_naturality_assoc,
        whisker_exchange_assoc]
      erw [← h]
      calc (λ_ (P.p ≫ M.X)).inv ≫ monadUnit P.p ▷ (P.p ≫ M.X) ≫
            (α_ P.p P.p M.X).inv ≫ monadMul P.p ▷ M.X ≫ (rel (regular P.p) M).π
          = ((λ_ P.p).inv ≫ monadUnit P.p ▷ P.p ≫ monadMul P.p) ▷ M.X ≫
              (rel (regular P.p) M).π := by bicategory
        _ = (rel (regular P.p) M).π := by
            rw [u, Iso.inv_hom_id, id_whiskerRight, Category.id_comp])
    (by
      rw [Category.assoc, Category.assoc, π_leftUnitorHom]
      exact M.one_actDom)

/-- The map `comp M (regular Q.p) ⟶ M` given by the action. -/
noncomputable def rightUnitorHom (M : MonadBimod P.p Q.p) : comp M (regular Q.p) ⟶ M :=
  (rel M (regular Q.p)).ιHom ≫ actCodHom M

@[reassoc]
theorem π_rightUnitorHom (M : MonadBimod P.p Q.p) :
    (rel M (regular Q.p)).π ≫ (rightUnitorHom M).hom = M.actCod := by
  simp only [rightUnitorHom, comp_hom', RelativeComposite.ιHom_hom, actCodHom_hom]
  rw [reassoc_of% (rel M (regular Q.p)).π_ι]
  refine relIdem_comp_eq_self _ _ _ _ ?_
  change (α_ M.X Q.p Q.p).inv ≫ M.actCod ▷ Q.p ≫ M.actCod = M.X ◁ monadMul Q.p ≫ M.actCod
  rw [M.actCod_assoc]

/-- The right unitor of relative composition: the action, with inverse the unit followed by the
projection. -/
noncomputable def rightUnitorIso (M : MonadBimod P.p Q.p) : comp M (regular Q.p) ≅ M :=
  isoMk (rightUnitorHom M) ((ρ_ M.X).inv ≫ M.X ◁ monadUnit Q.p ≫ (rel M (regular Q.p)).π)
    ((rel M (regular Q.p)).cancel_π <| by
      have h := (rel M (regular Q.p)).balanced
      change (α_ M.X Q.p Q.p).inv ≫ M.actCod ▷ Q.p ≫ (rel M (regular Q.p)).π =
        M.X ◁ monadMul Q.p ≫ (rel M (regular Q.p)).π at h
      have u : Q.p ◁ monadUnit Q.p ≫ monadMul Q.p = (ρ_ Q.p).hom := MonObj.mul_one Q.p
      rw [π_rightUnitorHom_assoc, Category.comp_id, rightUnitor_inv_naturality_assoc]
      erw [← whisker_exchange_assoc]
      calc (ρ_ (M.X ≫ Q.p)).inv ≫ (M.X ≫ Q.p) ◁ monadUnit Q.p ≫ M.actCod ▷ Q.p ≫
            (rel M (regular Q.p)).π
          = M.X ◁ ((ρ_ Q.p).inv ≫ Q.p ◁ monadUnit Q.p) ≫
              ((α_ M.X Q.p Q.p).inv ≫ M.actCod ▷ Q.p ≫ (rel M (regular Q.p)).π) := by bicategory
        _ = M.X ◁ ((ρ_ Q.p).inv ≫ Q.p ◁ monadUnit Q.p) ≫
              M.X ◁ monadMul Q.p ≫ (rel M (regular Q.p)).π := congrArg _ h
        _ = (rel M (regular Q.p)).π := by
            rw [← whiskerLeft_comp_assoc, Category.assoc, u, Iso.inv_hom_id,
              Bicategory.whiskerLeft_id, Category.id_comp])
    (by
      rw [Category.assoc, Category.assoc, π_rightUnitorHom]
      exact M.actCod_one)

/-- Whiskering on the first side preserves identities. -/
theorem whiskerLeftHom_id (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) :
    whiskerLeftHom M (𝟙 N) = 𝟙 (comp M N) :=
  hom_ext <| (rel M N).cancel_π <| by
  rw [π_whiskerLeftHom]
  simp only [id_hom', Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id]

/-- Whiskering on the first side preserves composition. -/
theorem whiskerLeftHom_comp (M : MonadBimod P.p Q.p) {N N' N'' : MonadBimod Q.p R.p}
    (g : N ⟶ N') (g' : N' ⟶ N'') :
    whiskerLeftHom M (g ≫ g') = whiskerLeftHom M g ≫ whiskerLeftHom M g' :=
  hom_ext <| (rel M N).cancel_π <| by
  simp only [comp_hom', π_whiskerLeftHom, π_whiskerLeftHom_assoc,
    Bicategory.whiskerLeft_comp, Category.assoc]

/-- Whiskering by an identity 1-morphism is conjugation by the left unitor. -/
theorem whiskerLeftHom_regular {N N' : MonadBimod P.p Q.p} (g : N ⟶ N') :
    whiskerLeftHom (regular P.p) g =
      (leftUnitorIso N).hom ≫ g ≫ (leftUnitorIso N').inv :=
  hom_ext <| (rel (regular P.p) N).cancel_π <| by
  have h : (rel (regular P.p) N').π = N'.actDom ≫ (leftUnitorIso N').inv.hom := by
    rw [← π_leftUnitorHom N', Category.assoc, ← comp_hom']
    erw [(leftUnitorIso N').hom_inv_id]
    simp
  simp only [comp_hom', π_whiskerLeftHom, leftUnitorIso, isoMk_hom,
    π_leftUnitorHom_assoc, g.commDom_assoc]
  exact congrArg (P.p ◁ g.hom ≫ ·) h

/-- Whiskering by a composite is iterated whiskering. -/
theorem whiskerLeftHom_comp_bimod (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p)
    {O O' : MonadBimod R.p S.p} (g : O ⟶ O') :
    whiskerLeftHom (comp M N) g =
      (assocIso M N O).hom ≫ whiskerLeftHom M (whiskerLeftHom N g) ≫ (assocIso M N O').inv :=
  hom_ext <| cancel_π₂ M N O <| by
  simp only [comp_hom', assocIso, π_assocHom_assoc, π_whiskerLeftHom,
    π_whiskerLeftHom_assoc]
  rw [← whiskerLeft_comp_assoc (f := M.X) (rel N O).π, π_whiskerLeftHom,
    Bicategory.whiskerLeft_comp, Category.assoc, π_assocInv]
  rw [← whisker_exchange_assoc]
  simp only [comp_whiskerLeft, Category.assoc]

/-- Whiskering on the second side preserves identities. -/
theorem whiskerRightHom_id (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) :
    whiskerRightHom (𝟙 M) N = 𝟙 (comp M N) :=
  hom_ext <| (rel M N).cancel_π <| by
  rw [π_whiskerRightHom]
  simp only [id_hom', id_whiskerRight, Category.id_comp, Category.comp_id]

/-- Whiskering on the second side preserves composition. -/
theorem whiskerRightHom_comp {M M' M'' : MonadBimod P.p Q.p} (f : M ⟶ M') (f' : M' ⟶ M'')
    (N : MonadBimod Q.p R.p) :
    whiskerRightHom (f ≫ f') N = whiskerRightHom f N ≫ whiskerRightHom f' N :=
  hom_ext <| (rel M N).cancel_π <| by
  simp only [comp_hom', π_whiskerRightHom, π_whiskerRightHom_assoc, comp_whiskerRight,
    Category.assoc]

/-- Whiskering by an identity 1-morphism is conjugation by the right unitor. -/
theorem whiskerRightHom_regular {M M' : MonadBimod P.p Q.p} (f : M ⟶ M') :
    whiskerRightHom f (regular Q.p) =
      (rightUnitorIso M).hom ≫ f ≫ (rightUnitorIso M').inv :=
  hom_ext <| (rel M (regular Q.p)).cancel_π <| by
  have h : (rel M' (regular Q.p)).π = M'.actCod ≫ (rightUnitorIso M').inv.hom := by
    rw [← π_rightUnitorHom M', Category.assoc, ← comp_hom']
    erw [(rightUnitorIso M').hom_inv_id]
    simp
  simp only [comp_hom', π_whiskerRightHom, rightUnitorIso, isoMk_hom,
    π_rightUnitorHom_assoc, f.commCod_assoc]
  exact congrArg (f.hom ▷ Q.p ≫ ·) h

/-- Whiskering on the second side by a composite is iterated whiskering. -/
theorem whiskerRightHom_comp_bimod {M M' : MonadBimod P.p Q.p} (f : M ⟶ M')
    (N : MonadBimod Q.p R.p) (O : MonadBimod R.p S.p) :
    whiskerRightHom f (comp N O) =
      (assocIso M N O).inv ≫ whiskerRightHom (whiskerRightHom f N) O ≫ (assocIso M' N O).hom :=
  hom_ext <| cancel_π₂' M N O <| by
  simp only [comp_hom', assocIso, π_assocInv_assoc, π_whiskerRightHom,
    π_whiskerRightHom_assoc]
  rw [← comp_whiskerRight_assoc (rel M N).π, π_whiskerRightHom, comp_whiskerRight,
    Category.assoc, π_assocHom]
  rw [whisker_exchange_assoc]
  simp only [whiskerRight_comp, Category.assoc]

/-- The two whiskerings commute up to the associator. -/
theorem whiskerRightHom_whiskerLeftHom (M : MonadBimod P.p Q.p) {N N' : MonadBimod Q.p R.p}
    (g : N ⟶ N') (O : MonadBimod R.p S.p) :
    whiskerRightHom (whiskerLeftHom M g) O =
      (assocIso M N O).hom ≫ whiskerLeftHom M (whiskerRightHom g O) ≫ (assocIso M N' O).inv :=
  hom_ext <| cancel_π₂ M N O <| by
  simp only [comp_hom', assocIso, π_assocHom_assoc, π_whiskerRightHom,
    π_whiskerLeftHom_assoc]
  rw [← comp_whiskerRight_assoc (rel M N).π, π_whiskerLeftHom, comp_whiskerRight,
    Category.assoc, ← whiskerLeft_comp_assoc (f := M.X) (rel N O).π, π_whiskerRightHom,
    Bicategory.whiskerLeft_comp, Category.assoc, π_assocInv]
  simp only [whisker_assoc, Category.assoc]

/-- The interchange law of relative composition. -/
theorem whiskerHom_exchange {M M' : MonadBimod P.p Q.p} {N N' : MonadBimod Q.p R.p}
    (f : M ⟶ M') (g : N ⟶ N') :
    whiskerLeftHom M g ≫ whiskerRightHom f N' = whiskerRightHom f N ≫ whiskerLeftHom M' g :=
  hom_ext <| (rel M N).cancel_π <| by
  simp only [comp_hom', π_whiskerLeftHom, π_whiskerLeftHom_assoc, π_whiskerRightHom,
    π_whiskerRightHom_assoc]
  rw [whisker_exchange_assoc]

/-- The pentagon for relative composition. -/
theorem assocIso_pentagon (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p)
    (O : MonadBimod R.p S.p) (K : MonadBimod S.p T.p) :
    whiskerRightHom (assocIso M N O).hom K ≫ (assocIso M (comp N O) K).hom ≫
        whiskerLeftHom M (assocIso N O K).hom =
      (assocIso (comp M N) O K).hom ≫ (assocIso M N (comp O K)).hom :=
  hom_ext <| cancel_π₃ M N O K <| by
  simp only [comp_hom', assocIso, π_whiskerRightHom_assoc]
  rw [← comp_whiskerRight_assoc (rel (comp M N) O).π,
    ← comp_whiskerRight_assoc ((rel M N).π ▷ O.X), π_assocHom, comp_whiskerRight,
    comp_whiskerRight, Category.assoc, Category.assoc, π_assocHom_assoc, π_whiskerLeftHom,
    ← whiskerLeft_comp_assoc (f := M.X) (rel (comp N O) K).π]
  simp only [whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc (f := M.X) ((rel N O).π ▷ K.X), π_assocHom]
  rw [π_assocHom_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc,
    π_assocHom]
  simp only [comp_whiskerLeft, Bicategory.whiskerLeft_comp, Category.assoc,
    Iso.inv_hom_id_assoc, pentagon_assoc]

/-- The triangle for relative composition. -/
theorem assocIso_triangle (M : MonadBimod P.p Q.p) (N : MonadBimod Q.p R.p) :
    (assocIso M (regular Q.p) N).hom ≫ whiskerLeftHom M (leftUnitorIso N).hom =
      whiskerRightHom (rightUnitorIso M).hom N :=
  hom_ext <| cancel_π₂ M (regular Q.p) N <| by
  simp only [comp_hom', assocIso, π_assocHom_assoc, π_whiskerLeftHom,
    π_whiskerRightHom, leftUnitorIso, rightUnitorIso, isoMk_hom]
  rw [← whiskerLeft_comp_assoc, π_leftUnitorHom, ← comp_whiskerRight_assoc,
    π_rightUnitorHom]
  rw [← (rel M N).balanced, Iso.hom_inv_id_assoc]

end IdempotentCompletion

open MonadBimod IdempotentCompletion in
variable (B) in
/-- The idempotent completion of a locally idempotent complete bicategory `B`, as a bicategory
structure on the separable monads of `B`. A 1-morphism from `P` to `Q` is a bimodule with `P`
acting at the domain and `Q` at the codomain, a 2-morphism is a map of bimodules, the composite
is the relative composite over the monad in the middle and the identity of `P` is `P` with its
multiplication as both actions. The associator and the unitors are induced by those of `B` and
by the actions.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.101
See more: douglas-reutter-fusion-2-categories-4-manifolds p.25
Convention: composition is written in diagram order. A separability section of each monad and a
splitting of each idempotent are chosen; relative composites for any choices are canonically
isomorphic. -/
noncomputable instance IdempotentCompletion [∀ a b : B, IsIdempotentComplete (a ⟶ b)] :
    Bicategory.{w, max v w} (SeparableMonad B) where
  Hom P Q := MonadBimod P.p Q.p
  id P := regular P.p
  comp M N := IdempotentCompletion.comp M N
  homCategory P Q := inferInstanceAs (Category (MonadBimod P.p Q.p))
  whiskerLeft M _ _ g := whiskerLeftHom M g
  whiskerRight f N := whiskerRightHom f N
  associator M N O := assocIso M N O
  leftUnitor M := leftUnitorIso M
  rightUnitor M := rightUnitorIso M
  whiskerLeft_id M N := whiskerLeftHom_id M N
  whiskerLeft_comp M _ _ _ g g' := whiskerLeftHom_comp M g g'
  id_whiskerLeft g := whiskerLeftHom_regular g
  comp_whiskerLeft M N _ _ g := whiskerLeftHom_comp_bimod M N g
  id_whiskerRight M N := whiskerRightHom_id M N
  comp_whiskerRight f f' N := whiskerRightHom_comp f f' N
  whiskerRight_id f := whiskerRightHom_regular f
  whiskerRight_comp f N O := whiskerRightHom_comp_bimod f N O
  whisker_assoc M _ _ g O := whiskerRightHom_whiskerLeftHom M g O
  whisker_exchange f g := whiskerHom_exchange f g
  pentagon M N O K := assocIso_pentagon M N O K
  triangle M N := assocIso_triangle M N

end CategoryTheory.Bicategory
