/-
A bimodule category that is free of rank one on the right is the bimodule category of a
monoidal functor.
-/
import Canon.BraidedDualizability.Base.Proofs.Bimodule
import Canon.BraidedDualizability.TensExistence.Proofs.Tens.Restrict
import Canon.Lemmas.BraidedDualizability.FreeRelativeProduct

/-!
# Free bimodule categories of rank one as bimodule categories of functors

* `BraidedDualizability.TensBridge.exists_equivalence_restrictLeft_regular`: if
  `d ↦ g ⊙ᵣ d` is an equivalence `D ≌ M`, then `M` is the bimodule category of a cocontinuous
  linear monoidal functor `φ : C ⥤ D` with `g ⊙ᵣ φ a ≅ a ⊙ₗ g` naturally in `a`.
-/

namespace BraidedDualizability.TensBridge

open CategoryTheory MonoidalCategory PrTensor TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear
  Functor.LaxRightLinear Functor.OplaxRightLinear

universe u

variable {k : Type u} [Field k] {C D : TensCat k} (M : BimodCatB C D)

/-- The middle associator is natural in the left acting object. -/
@[reassoc]
theorem middle_naturality_left {c c' : C.carrier} (f : c ⟶ c') (m : M.carrier) (d : D.carrier) :
    (f ⊵ₗ m) ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c' m d).hom =
      (BimoduleCategory.middleAssocIso c m d).hom ≫ f ⊵ₗ (m ⊙ᵣ d) := by
  simpa using BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m) (𝟙 d)

/-- The middle associator is natural in the middle object. -/
@[reassoc]
theorem middle_naturality (c : C.carrier) {m m' : M.carrier} (f : m ⟶ m') (d : D.carrier) :
    (c ⊴ₗ f) ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso c m' d).hom =
      (BimoduleCategory.middleAssocIso c m d).hom ≫ c ⊴ₗ (f ⊵ᵣ d) := by
  simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) f (𝟙 d)

/-- The middle associator is natural in the right acting object. -/
@[reassoc]
theorem middle_naturality_right (c : C.carrier) (m : M.carrier) {d d' : D.carrier} (f : d ⟶ d') :
    (c ⊙ₗ m) ⊴ᵣ f ≫ (BimoduleCategory.middleAssocIso c m d').hom =
      (BimoduleCategory.middleAssocIso c m d).hom ≫ c ⊴ₗ (m ⊴ᵣ f) := by
  simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) (𝟙 m) f

variable {M} {g : M.carrier}

/-- An isomorphism `g ⊙ᵣ x ≅ a ⊙ₗ g` moves `a` past all multiples of `g`. -/
def slide {a : C.carrier} {x : D.carrier} (e : g ⊙ᵣ x ≅ a ⊙ₗ g) (d : D.carrier) :
    g ⊙ᵣ (x ⊗ d) ≅ a ⊙ₗ (g ⊙ᵣ d) :=
  αᵣ g x d ≪≫ (MonoidalRightAction.actionRight M.carrier d).mapIso e ≪≫
    BimoduleCategory.middleAssocIso a g d

theorem slide_hom {a : C.carrier} {x : D.carrier} (e : g ⊙ᵣ x ≅ a ⊙ₗ g) (d : D.carrier) :
    (slide e d).hom =
      (αᵣ g x d).hom ≫ e.hom ⊵ᵣ d ≫ (BimoduleCategory.middleAssocIso a g d).hom :=
  rfl

/-- Two such isomorphisms give one for the products. -/
def slideTensor {a b : C.carrier} {x y : D.carrier} (e : g ⊙ᵣ x ≅ a ⊙ₗ g)
    (e' : g ⊙ᵣ y ≅ b ⊙ₗ g) : g ⊙ᵣ (x ⊗ y) ≅ (a ⊗ b) ⊙ₗ g :=
  slide e y ≪≫ (MonoidalLeftAction.actionLeft M.carrier a).mapIso e' ≪≫ (αₗ a b g).symm

theorem slideTensor_hom {a b : C.carrier} {x y : D.carrier} (e : g ⊙ᵣ x ≅ a ⊙ₗ g)
    (e' : g ⊙ᵣ y ≅ b ⊙ₗ g) :
    (slideTensor e e').hom = (slide e y).hom ≫ a ⊴ₗ e'.hom ≫ (αₗ a b g).inv :=
  rfl

/-- Sliding past a product is sliding twice. -/
theorem slide_slideTensor {a b : C.carrier} {x y : D.carrier} (e : g ⊙ᵣ x ≅ a ⊙ₗ g)
    (e' : g ⊙ᵣ y ≅ b ⊙ₗ g) (d : D.carrier) :
    (slide (slideTensor e e') d).hom ≫ (αₗ a b (g ⊙ᵣ d)).hom =
      g ⊴ᵣ (α_ x y d).hom ≫ (slide e (y ⊗ d)).hom ≫ a ⊴ₗ (slide e' d).hom := by
  simp only [slide_hom, slideTensor_hom, MonoidalRightAction.comp_actionHomLeft,
    MonoidalLeftAction.actionHomRight_comp, Category.assoc]
  rw [← BimoduleCategory.pentagon_left a b g d, MonoidalRightAction.inv_hom_actionHomLeft_assoc,
    middle_naturality_assoc, reassoc_of% (BimoduleCategory.pentagon_right a g y d)]
  simp

/-- A morphism that respects two slides respects all of their extensions. -/
theorem whiskerRight_slide {a : C.carrier} {x y : D.carrier} (f : x ⟶ y) {e : g ⊙ᵣ x ≅ a ⊙ₗ g}
    {e' : g ⊙ᵣ y ≅ a ⊙ₗ g} (h : g ⊴ᵣ f ≫ e'.hom = e.hom) (d : D.carrier) :
    g ⊴ᵣ (f ▷ d) ≫ (slide e' d).hom = (slide e d).hom := by
  simp [slide_hom, ← h]

/-- A monoidal functor that describes the left action on a right generator presents the
bimodule category. -/
theorem nonempty_equivalence_of_slide
    [((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj g).IsEquivalence]
    (φ : C.carrier ⥤ D.carrier) [φ.Monoidal] (hφ : IsCocontinuousLinear k φ)
    (θ : ∀ a, g ⊙ᵣ φ.obj a ≅ a ⊙ₗ g)
    (hθ : ∀ {a b : C.carrier} (f : a ⟶ b), g ⊴ᵣ φ.map f ≫ (θ b).hom = (θ a).hom ≫ f ⊵ₗ g)
    (hμ : ∀ a b, g ⊴ᵣ μ φ a b ≫ (θ (a ⊗ b)).hom = (slideTensor (θ a) (θ b)).hom)
    (hε : g ⊴ᵣ ε φ ≫ (θ (𝟙_ C.carrier)).hom = (ρᵣ g).hom ≫ (λₗ g).inv) :
    Nonempty (Bicategory.Equivalence (restrictLeft φ hφ (BimodCatB.regular D)) M) := by
  let R := (MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj g
  have hR : IsCocontinuousLinear k R := M.rightAction_bilinear.2 g
  let := Canon.restrictLeftAction φ D.carrier
  let : BimoduleCategory C.carrier D.carrier D.carrier :=
    restrictLeftBimodule φ (BimodCatB.regular D)
  let sl : R.LeftLinear C.carrier := TensorCat.leftLinearOfLineator R
    (fun a d => slide (θ a) d)
    (fun {a b} f d => by
      change g ⊴ᵣ (φ.map f ▷ d) ≫ (slide (θ b) d).hom = (slide (θ a) d).hom ≫ f ⊵ₗ (g ⊙ᵣ d)
      simp only [slide_hom, MonoidalRightAction.actionHomRight_whiskerRight, Category.assoc,
        Iso.inv_hom_id_assoc]
      rw [← MonoidalRightAction.comp_actionHomLeft_assoc, hθ]
      simp [middle_naturality_left])
    (fun a {d d'} f => by
      change g ⊴ᵣ (φ.obj a ◁ f) ≫ (slide (θ a) d').hom =
        (slide (θ a) d).hom ≫ a ⊴ₗ (g ⊴ᵣ f)
      simp only [slide_hom, MonoidalRightAction.whiskerRight_actionHomLeft, Category.assoc,
        Iso.inv_hom_id_assoc]
      rw [MonoidalRightAction.action_exchange_assoc, middle_naturality_right])
    (fun a b d => by
      change (slide (θ (a ⊗ b)) d).hom ≫ (αₗ a b (g ⊙ᵣ d)).hom =
        g ⊴ᵣ (δ φ a b ▷ d ≫ (α_ (φ.obj a) (φ.obj b) d).hom) ≫
          (slide (θ a) (φ.obj b ⊗ d)).hom ≫ a ⊴ₗ (slide (θ b) d).hom
      rw [MonoidalRightAction.actionHomRight_comp, Category.assoc, ← slide_slideTensor,
        reassoc_of% (whiskerRight_slide (δ φ a b) (e := θ (a ⊗ b)) (e' := slideTensor (θ a) (θ b))
          (by rw [← hμ, ← MonoidalRightAction.actionHomRight_comp_assoc]; simp) d)])
    (fun d => by
      change (slide (θ (𝟙_ C.carrier)) d).hom ≫ (λₗ (g ⊙ᵣ d)).hom =
        g ⊴ᵣ (η φ ▷ d ≫ (λ_ d).hom)
      rw [← cancel_epi (g ⊴ᵣ (ε φ ▷ d)), ← MonoidalRightAction.actionHomRight_comp,
        ← comp_whiskerRight_assoc, Functor.Monoidal.ε_η, id_whiskerRight, Category.id_comp,
        MonoidalRightAction.actionHom_leftUnitor]
      simp only [slide_hom, MonoidalRightAction.actionHomRight_whiskerRight, Category.assoc,
        Iso.inv_hom_id_assoc]
      rw [← MonoidalRightAction.comp_actionHomLeft_assoc, hε, BimoduleCategory.triangle_left,
        ← MonoidalRightAction.comp_actionHomLeft]
      simp)
  let sr : R.RightLinear D.carrier := TensorCat.rightLinearOfLineator R
    (fun d e => αᵣ g d e)
    (fun d _ _ f => by
      change g ⊴ᵣ (d ◁ f) ≫ (αᵣ g d _).hom = (αᵣ g d _).hom ≫ (g ⊙ᵣ d) ⊴ᵣ f
      simp)
    (fun {_ _} f e => by
      change g ⊴ᵣ (f ▷ e) ≫ (αᵣ g _ e).hom = (αᵣ g _ e).hom ≫ (g ⊴ᵣ f) ⊵ᵣ e
      simp)
    (fun d e e' => by
      change (αᵣ g d (e ⊗ e')).hom ≫ (αᵣ (g ⊙ᵣ d) e e').hom =
        g ⊴ᵣ (α_ d e e').inv ≫ (αᵣ g (d ⊗ e) e').hom ≫ (αᵣ g d e).hom ⊵ᵣ e'
      simp [← MonoidalRightAction.actionHom_associator])
    (fun d => by
      change (αᵣ g d (𝟙_ D.carrier)).hom ≫ (ρᵣ (g ⊙ᵣ d)).hom = g ⊴ᵣ (ρ_ d).hom
      simp)
  let F : BimoduleFunctor k C.carrier D.carrier D.carrier M.carrier :=
    { toFunctor := R
      leftLinear := sl
      rightLinear := sr
      isRightExactLinear := hR.isRightExactLinear k
      middle := fun a d e => by
        change g ⊴ᵣ (α_ (φ.obj a) d e).hom ≫ (slide (θ a) (d ⊗ e)).hom ≫
            a ⊴ₗ (αᵣ g d e).hom =
          (αᵣ g (φ.obj a ⊗ d) e).hom ≫ (slide (θ a) d).hom ⊵ᵣ e ≫
            (BimoduleCategory.middleAssocIso a (g ⊙ᵣ d) e).hom
        simp only [slide_hom, Category.assoc, BimoduleCategory.pentagon_right,
          MonoidalRightAction.actionHomLeft_tensor, Iso.inv_hom_id_assoc,
          MonoidalRightAction.comp_actionHomLeft,
          MonoidalRightAction.actionHom_associator_assoc] }
  let F' : restrictLeft φ hφ (BimodCatB.regular D) ⟶ M := ⟨F, hR.2.2⟩
  have : F'.toBimoduleFunctor.toFunctor.IsEquivalence := ‹R.IsEquivalence›
  exact nonempty_equivalence_of_isEquivalence F'

variable [((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj g).IsEquivalence]

/-- Morphisms are equal when `g` acts on them equally. -/
theorem generator_ext {x y : D.carrier} {f f' : x ⟶ y} (h : g ⊴ᵣ f = g ⊴ᵣ f') : f = f' :=
  ((MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj g).map_injective h

/-- A bimodule category with a right generator `g` is the bimodule category of a monoidal
functor, the one that describes the left action on `g`. -/
theorem exists_equivalence_restrictLeft_regular :
    ∃ (φ : C.carrier ⥤ D.carrier) (_ : φ.Monoidal) (hφ : IsCocontinuousLinear k φ),
      Nonempty (Bicategory.Equivalence (restrictLeft φ hφ (BimodCatB.regular D)) M) ∧
      Nonempty (φ ⋙ (MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj g ≅
        (MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj g) := by
  let R := (MonoidalRightAction.curriedAction D.carrier M.carrier).flip.obj g
  let L := (MonoidalLeftAction.curriedAction C.carrier M.carrier).flip.obj g
  let φ : C.carrier ⥤ D.carrier := L ⋙ R.inv
  have hR : IsCocontinuousLinear k R := M.rightAction_bilinear.2 g
  have hL : IsCocontinuousLinear k L := M.leftAction_bilinear.2 g
  have hφ : IsCocontinuousLinear k φ := hL.comp k (isCocontinuousLinear_inv hR)
  let θ : ∀ a, g ⊙ᵣ φ.obj a ≅ a ⊙ₗ g := fun a => R.asEquivalence.counitIso.app (L.obj a)
  have hθ : ∀ {a b : C.carrier} (f : a ⟶ b),
      g ⊴ᵣ φ.map f ≫ (θ b).hom = (θ a).hom ≫ f ⊵ₗ g :=
    fun f => R.asEquivalence.counitIso.hom.naturality (L.map f)
  let μ' : ∀ a b, φ.obj a ⊗ φ.obj b ≅ φ.obj (a ⊗ b) := fun a b =>
    R.preimageIso (slideTensor (θ a) (θ b) ≪≫ (θ (a ⊗ b)).symm)
  have hμ : ∀ a b, g ⊴ᵣ (μ' a b).hom ≫ (θ (a ⊗ b)).hom = (slideTensor (θ a) (θ b)).hom := by
    intro a b
    have h : g ⊴ᵣ (μ' a b).hom = (slideTensor (θ a) (θ b)).hom ≫ (θ (a ⊗ b)).inv :=
      R.map_preimage _
    simp [h]
  let ε' : 𝟙_ D.carrier ≅ φ.obj (𝟙_ C.carrier) :=
    R.preimageIso (ρᵣ g ≪≫ (λₗ g).symm ≪≫ (θ (𝟙_ C.carrier)).symm)
  have hε : g ⊴ᵣ ε'.hom ≫ (θ (𝟙_ C.carrier)).hom = (ρᵣ g).hom ≫ (λₗ g).inv := by
    have h : g ⊴ᵣ ε'.hom = (ρᵣ g).hom ≫ (λₗ g).inv ≫ (θ (𝟙_ C.carrier)).inv := R.map_preimage _
    simp [h]
  let core : φ.CoreMonoidal :=
    { εIso := ε'
      μIso := μ'
      μIso_hom_natural_left := fun {a b} f c => generator_ext (g := g) <| by
        rw [← cancel_mono (θ (b ⊗ c)).hom]
        simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc, hμ, hθ,
          slideTensor_hom, slide_hom, MonoidalRightAction.actionHomRight_whiskerRight,
          Iso.inv_hom_id_assoc, reassoc_of% hμ]
        rw [← MonoidalRightAction.comp_actionHomLeft_assoc, hθ]
        simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
          middle_naturality_left_assoc]
        rw [← MonoidalLeftAction.action_exchange_assoc]
        simp
      μIso_hom_natural_right := fun {b c} a f => generator_ext (g := g) <| by
        rw [← cancel_mono (θ (a ⊗ c)).hom]
        simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc, hμ, hθ,
          slideTensor_hom, slide_hom, MonoidalRightAction.whiskerRight_actionHomLeft,
          Iso.inv_hom_id_assoc, reassoc_of% hμ]
        rw [MonoidalRightAction.action_exchange_assoc, middle_naturality_right_assoc,
          ← MonoidalLeftAction.actionHomRight_comp_assoc, hθ]
        simp
      associativity := fun a b c => generator_ext (g := g) <| by
        rw [← cancel_mono (θ (a ⊗ b ⊗ c)).hom]
        simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc, hμ, hθ,
          slideTensor_hom, reassoc_of% hμ,
          reassoc_of% (whiskerRight_slide _ (hμ a b) (φ.obj c))]
        simp only [MonoidalRightAction.whiskerRight_actionHomLeft, slide_hom, Category.assoc,
          Iso.inv_hom_id_assoc]
        rw [MonoidalRightAction.action_exchange_assoc, middle_naturality_right_assoc,
          ← MonoidalLeftAction.actionHomRight_comp_assoc, hμ]
        have h := slide_slideTensor (θ a) (θ b) (φ.obj c)
        rw [← Iso.eq_comp_inv] at h
        simp only [slide_hom, slideTensor_hom, Category.assoc] at h ⊢
        rw [reassoc_of% h]
        have hp : (αₗ a b (c ⊙ₗ g)).inv ≫ (αₗ (a ⊗ b) c g).inv ≫ (α_ a b c).hom ⊵ₗ g =
            a ⊴ₗ (αₗ b c g).inv ≫ (αₗ a (b ⊗ c) g).inv := by
          rw [Iso.inv_comp_eq, Iso.inv_comp_eq, ← cancel_mono (αₗ a (b ⊗ c) g).hom,
            ← cancel_mono (a ⊴ₗ (αₗ b c g).hom)]
          simp
        simp [hp]
      left_unitality := fun a => generator_ext (g := g) <| by
        rw [← cancel_mono (θ a).hom]
        simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc, hθ, reassoc_of% hμ,
          slideTensor_hom, slide_hom, MonoidalRightAction.actionHomRight_whiskerRight,
          Iso.inv_hom_id_assoc]
        rw [← MonoidalRightAction.comp_actionHomLeft_assoc, hε]
        simp only [MonoidalRightAction.comp_actionHomLeft, Category.assoc,
          MonoidalLeftAction.leftUnitor_actionHom, Iso.inv_hom_id_assoc]
        rw [← MonoidalLeftAction.actionUnitIso_hom_naturality,
          reassoc_of% (BimoduleCategory.triangle_left (C := C.carrier) g (φ.obj a))]
        simp
      right_unitality := fun a => generator_ext (g := g) <| by
        rw [← cancel_mono (θ a).hom]
        simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc, hθ, reassoc_of% hμ,
          slideTensor_hom, slide_hom, MonoidalRightAction.whiskerRight_actionHomLeft,
          Iso.inv_hom_id_assoc]
        rw [MonoidalRightAction.action_exchange_assoc, middle_naturality_right_assoc,
          ← MonoidalLeftAction.actionHomRight_comp_assoc, hε]
        simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc,
          reassoc_of% (BimoduleCategory.triangle_right (D := D.carrier) a g)]
        rw [← MonoidalRightAction.actionUnitIso_hom_naturality_assoc]
        simp }
  let : φ.Monoidal := core.toMonoidal
  exact ⟨φ, this, hφ, nonempty_equivalence_of_slide φ hφ θ hθ hμ hε,
    ⟨NatIso.ofComponents θ fun f => hθ f⟩⟩

end BraidedDualizability.TensBridge
