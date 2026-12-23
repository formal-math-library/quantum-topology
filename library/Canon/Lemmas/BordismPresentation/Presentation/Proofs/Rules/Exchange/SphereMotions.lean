/-
Births and deaths behind further components.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Birth
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.CellValue
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.Head
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Natural.SphereExchange
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.UnitEndomorphisms

/-!
# A new sphere behind further components

A birth followed by the exchange of the first two components is the birth behind the first
component, and a death likewise; these exchanges are values of diffeomorphisms.  So a handle on
the first components and a birth may be taken in either order.

## Main results

* `BordismPresentation.StandardPiece.exists_swap`, `exists_front`, `exists_behind`: the
  diffeomorphisms.
* `paragraph_birth_swap`, `swap_paragraph_death`: births and deaths behind a component.
-/

open CategoryTheory BordismB

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardPiece

open Generation Componentwise
open TwoBordism (Class)
open StandardAction (IsComponentAction componentMod moveValue prodIso between)

section Monoidal

open MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] [SymmetricCategory C] {s : C} (a R : C)

/-- A cell out of the unit, exchanged with the next factor, is behind it. -/
theorem unit_swap (k : 𝟙_ C ⟶ s) :
    ((λ_ (a ⊗ R)).inv ≫ k ▷ (a ⊗ R)) ≫ swapHead s a R =
      a ◁ ((λ_ R).inv ≫ k ▷ R) := by
  have e : k ▷ a ≫ (β_ s a).hom = ((λ_ a).hom ≫ (ρ_ a).inv) ≫ a ◁ k := by
    rw [BraidedCategory.braiding_naturality_left, braiding_tensorUnit_left]
  unfold swapHead
  calc _ = (λ_ (a ⊗ R)).inv ≫ (α_ (𝟙_ C) a R).inv ≫ (k ▷ a ≫ (β_ s a).hom) ▷ R ≫
        (α_ a s R).hom := by monoidal
    _ = _ := by
        rw [e]
        monoidal

/-- A cell into the unit, exchanged with the next factor, is behind it. -/
theorem swap_counit (k : s ⟶ 𝟙_ C) :
    swapHead a s R ≫ k ▷ (a ⊗ R) ≫ (λ_ (a ⊗ R)).hom =
      a ◁ (k ▷ R ≫ (λ_ R).hom) := by
  have e : (β_ a s).hom ≫ k ▷ a = a ◁ k ≫ (ρ_ a).hom ≫ (λ_ a).inv := by
    rw [← BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right]
  unfold swapHead
  calc _ = (α_ a s R).inv ≫ ((β_ a s).hom ≫ k ▷ a) ▷ R ≫ (α_ (𝟙_ C) a R).hom ≫
        (λ_ (a ⊗ R)).hom := by monoidal
    _ = _ := by
        rw [e]
        monoidal

end Monoidal

open Bicategory

variable {φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1)}
  {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{0}.Model N)

attribute [local instance] Canon.Bridge.symMon unitEndSymmetric

/-- **A birth behind the first component.** -/
theorem paragraph_birth_swap (a : ℕ) (hs : List ℕ) :
    φ.paragraph (birthPara (a :: hs)) ≫ swapHead (StandardAction.componentValue φ 0)
        (StandardAction.componentValue φ a)
        (φ.sentence (closedStandard hs)) =
      φ.sentence (closedComponentSentence a) ◁ φ.paragraph (birthPara hs) := by
  obtain ⟨K, hK⟩ := exists_birthPara_value φ
  rw [hK hs, hK (a :: hs)]
  exact unit_swap (C := N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit)
    (φ.sentence (closedComponentSentence a)) (φ.sentence (closedStandard hs)) K

/-- **A death behind the first component.** -/
theorem swap_paragraph_death (a : ℕ) (hs : List ℕ) :
    swapHead (StandardAction.componentValue φ a) (StandardAction.componentValue φ 0)
        (φ.sentence (closedStandard hs)) ≫ φ.paragraph (deathPara (a :: hs)) =
      φ.sentence (closedComponentSentence a) ◁ φ.paragraph (deathPara hs) := by
  obtain ⟨K, hK⟩ := exists_deathPara_value φ
  rw [hK hs, hK (a :: hs)]
  exact swap_counit (C := N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit)
    (φ.sentence (closedComponentSentence a)) (φ.sentence (closedStandard hs)) K

variable {φ}
  {ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h))}
  (H : IsComponentAction φ₀ φ ρ)
include H

open scoped Manifold ContDiff in
/-- The value of the inverse of a diffeomorphism is the inverse of its value. -/
theorem mapValue_symm {A B : List ℕ}
    (f : (standardSurface φ₀ A).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ B).carrier)
    (hf : (standardSurface φ₀ A).orientation.Preserves (standardSurface φ₀ B).orientation f)
    {u : φ.sentence (closedStandard B) ⟶ φ.sentence (closedStandard A)}
    (hu : u ≫ mapValue H f hf = 𝟙 _) :
    mapValue H f.symm (preserves_symm f hf) = u := by
  have e : mapValue H f hf ≫ mapValue H f.symm (preserves_symm f hf) = 𝟙 _ := by
    refine (Surgery.diffeoValue_trans _ (fun hx hy => StandardAction.map_comp H hx hy) _ _ _
      _).trans ?_
    exact Surgery.diffeoValue_eq_id _ (StandardAction.map_id H) (mapValue_eq_of_homotopic H) _ _
      (by
        convert ContinuousMap.Homotopic.refl (ContinuousMap.id (standardSurface φ₀ A).carrier)
          using 1
        exact ContinuousMap.ext fun z => f.symm_apply_apply z)
  refine ((Category.id_comp _).symm.trans (congrArg (CategoryStruct.comp · _) hu.symm)).trans ?_
  rw [Category.assoc, e, Category.comp_id]

open scoped Manifold ContDiff in
/-- The values of diffeomorphisms compose. -/
theorem mapValue_trans {A B C : List ℕ}
    (f : (standardSurface φ₀ A).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ B).carrier)
    (hf : (standardSurface φ₀ A).orientation.Preserves (standardSurface φ₀ B).orientation f)
    (g : (standardSurface φ₀ B).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ C).carrier)
    (hg : (standardSurface φ₀ B).orientation.Preserves (standardSurface φ₀ C).orientation g) :
    CategoryStruct.comp (mapValue H f hf) (mapValue H g hg) =
      mapValue H (f.trans g) (preserves_trans hf hg) :=
  Surgery.diffeoValue_trans (Z := standardSurface φ₀)
    (obj := fun A => φ.sentence (closedStandard A)) (i := A) (j := B) (k := C) _
    (fun hx hy => StandardAction.map_comp H hx hy) f hf g hg

open scoped Manifold ContDiff in
/-- **The exchange of the first two components is the value of a diffeomorphism**, which moves
the first component behind the second one. -/
theorem exists_swap (a b : ℕ) (hs : List ℕ) :
    ∃ (σ : (standardSurface φ₀ (a :: b :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface φ₀ (b :: a :: hs)).carrier)
      (hσ : (standardSurface φ₀ (a :: b :: hs)).orientation.Preserves
        (standardSurface φ₀ (b :: a :: hs)).orientation σ),
      mapValue H σ hσ = swapHead (StandardAction.componentValue φ a)
        (StandardAction.componentValue φ b) (φ.sentence (closedStandard hs)) ∧
      ∀ v, σ (surfaceEquiv (closedValue φ₀ (a :: b :: hs))
          (glueL (componentValue φ₀ a) (closedValue φ₀ (b :: hs)) v)) =
        surfaceEquiv (closedValue φ₀ (b :: a :: hs))
          (glueR (componentValue φ₀ b) (closedValue φ₀ (a :: hs))
            (glueL (componentValue φ₀ a) (closedValue φ₀ hs) v)) := by
  let i : Ins a (b :: hs) (b :: a :: hs) := .skip (c := b) .head
  let m : Move (componentMod φ₀) (a :: b :: hs) (b :: a :: hs) := .cons 1 i (Move.id (b :: hs))
  obtain ⟨q, hq, hqv⟩ := StandardAction.exists_isLifted_ins φ₀ φ i
  have hv : moveValue φ₀ φ ρ m =
      between φ (A := a :: b :: hs) (i.value (StandardAction.componentValue φ)) := by
    refine (StandardAction.tensor_conj (ρ a 1).hom
      ((Move.id (b :: hs)).value (StandardAction.componentValue φ) fun h g => (ρ h g).hom)
      (i.value (StandardAction.componentValue φ)) (prodIso φ (b :: hs)) (prodIso φ (b :: hs))
      (prodIso φ (b :: a :: hs))).trans ?_
    refine (congrArg₂ (fun (u : StandardAction.componentValue φ a ⟶
        StandardAction.componentValue φ a)
      (v : φ.sentence (closedStandard (b :: hs)) ⟶ φ.sentence (closedStandard (b :: hs))) =>
      CategoryStruct.comp (CategoryStruct.comp
        (u ▷ φ.sentence (closedStandard (b :: hs))) (StandardAction.componentValue φ a ◁ v))
        (CategoryStruct.comp (StandardAction.componentValue φ a ◁ (prodIso φ (b :: hs)).inv)
          (CategoryStruct.comp (i.value (StandardAction.componentValue φ))
            (prodIso φ (b :: a :: hs)).hom)))
      (congrArg Iso.hom (map_one (ρ a)) :)
      (StandardAction.moveValue_id (ρ := ρ) (b :: hs))).trans ?_
    refine (congrArg (CategoryStruct.comp · _) ?_).trans (Category.id_comp _)
    exact (congrArg₂ CategoryStruct.comp (id_whiskerRight _ _) (whiskerLeft_id _ _)).trans
      (Category.id_comp _)
  refine ⟨surfaceDiffeo q, preserves_surfaceDiffeo q, ?_, fun v => ?_⟩
  · refine (StandardAction.map_eq_of_isLifted H (diffeoClasses.ofDiffeo _ _) (m := m)
      (hv ▸ hq) ((toClass_ofDiffeo _ _).trans (congrArg Class.ofDiffeo
        (collarDiffeo_surfaceDiffeo q)))).trans (hv.trans ?_)
    exact swapHead_between (StandardAction.componentValue φ a) (StandardAction.componentValue φ b)
      (prodIso φ hs)
  · show surfaceEquiv _ (q ((surfaceEquiv _).symm (surfaceEquiv _ _))) = _
    erw [Diffeomorph.symm_apply_apply]
    exact congrArg (surfaceEquiv (closedValue φ₀ (b :: a :: hs))) (hqv v)

open scoped Manifold ContDiff in
/-- **The second component moved to the front**, with the values in both directions. -/
theorem exists_front (a b : ℕ) (hs : List ℕ) :
    ∃ (σ : (standardSurface φ₀ (b :: a :: hs)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface φ₀ (a :: b :: hs)).carrier)
      (hσ : (standardSurface φ₀ (b :: a :: hs)).orientation.Preserves
        (standardSurface φ₀ (a :: b :: hs)).orientation σ),
      mapValue H σ hσ = swapHead (StandardAction.componentValue φ b)
        (StandardAction.componentValue φ a) (φ.sentence (closedStandard hs)) ∧
      mapValue H σ.symm (preserves_symm σ hσ) =
        swapHead (StandardAction.componentValue φ a) (StandardAction.componentValue φ b)
          (φ.sentence (closedStandard hs)) ∧
      ∀ v, σ (surfaceEquiv (closedValue φ₀ (b :: a :: hs))
          (glueR (componentValue φ₀ b) (closedValue φ₀ (a :: hs))
            (glueL (componentValue φ₀ a) (closedValue φ₀ hs) v))) =
        surfaceEquiv (closedValue φ₀ (a :: b :: hs))
          (glueL (componentValue φ₀ a) (closedValue φ₀ (b :: hs)) v) := by
  obtain ⟨s, hs', e, he⟩ := exists_swap H a b hs
  refine ⟨s.symm, preserves_symm s hs', mapValue_symm H s hs' ?_, e, fun v => ?_⟩
  · rw [e]
    exact swapHead_swapHead (E := N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorUnit.unit)
      (StandardAction.componentValue φ b) (StandardAction.componentValue φ a) _
  · rw [← he v]
    exact s.symm_apply_apply _

open scoped Manifold ContDiff in
/-- A diffeomorphism behind a further component. -/
theorem exists_behind (a : ℕ) {A B : List ℕ}
    (f : (standardSurface φ₀ A).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (standardSurface φ₀ B).carrier)
    (hf : (standardSurface φ₀ A).orientation.Preserves (standardSurface φ₀ B).orientation f) :
    ∃ (g : (standardSurface φ₀ (a :: A)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (standardSurface φ₀ (a :: B)).carrier)
      (hg : (standardSurface φ₀ (a :: A)).orientation.Preserves
        (standardSurface φ₀ (a :: B)).orientation g),
      mapValue H g hg = φ.sentence (closedComponentSentence a) ◁ mapValue H f hf := by
  let b : CollarDiffeo (closedValue φ₀ A) (closedValue φ₀ B) := collarDiffeo f hf
  refine ⟨surfaceDiffeo (glueDiffeo (CollarDiffeo.refl (componentValue φ₀ a)) b),
    preserves_surfaceDiffeo _, ?_⟩
  rw [mapValue_glue H _ b (collarDiffeo_surfaceDiffeo _), toMember_refl, QuotientGroup.mk_one,
    map_one]
  refine ((congrArg (CategoryStruct.comp · _) (id_whiskerRight _ _)).trans
    (Category.id_comp _)).trans ?_
  refine congrArg (φ.sentence (closedComponentSentence a) ◁ ·) ?_
  exact StandardAction.map_eq_of_homotopic H _ _ ((toClass_ofDiffeo _ _).trans
    (congrArg Class.ofDiffeo (collarDiffeo_surfaceDiffeo b))) (toClass_ofDiffeo f hf) (.refl _)

end BordismPresentation.StandardPiece
