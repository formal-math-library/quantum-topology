/-
Loops of biadjoint pairs and the rotation of 2-morphisms between them.
-/
import Canon.CategoryTheory.Bicategory.Biadjunction
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Loops of biadjoint pairs

A biadjoint pair `f`, `g` has two loops, endomorphisms of the identities of the source and of the
target of `f`.  For biadjoint pairs `f`, `g` and `f'`, `g'` a 2-morphism `φ : f ⟶ f'` can be
rotated by a full turn: its mate `g' ⟶ g` for the adjunctions on one side has a mate `f ⟶ f'` for
those on the other side.  This rotation respects composition, whiskering and the coherence
2-morphisms, fixes the cup of a biadjoint pair, and is what appears when a 2-morphism is moved
around a loop.

## Main results

* `CategoryTheory.Bicategory.Biadjunction.rotate`: the rotation.
* `CategoryTheory.Bicategory.Biadjunction.rotate_whiskerLeft`, `rotate_whiskerRight`,
  `rotate_associator`, `rotate_leftUnitor_inv`, `rotate_cup`: its compatibilities.
* `CategoryTheory.Bicategory.Biadjunction.sourceLoop_slide`, `targetLoop_slide`: moving a
  2-morphism around a loop.
* `CategoryTheory.Bicategory.Biadjunction.sourceLoop_comp`, `targetLoop_comp`: the loops of a
  composite pair are nested loops.
-/

namespace CategoryTheory.Bicategory.Biadjunction

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}

section Pairs

variable {f : a ⟶ b} {g : b ⟶ a} {f₂ : b ⟶ c} {g₂ : c ⟶ b}

/-- An identity 1-morphism is biadjoint to itself. -/
def id (a : B) : Biadjunction (𝟙 a) (𝟙 a) :=
  ⟨Adjunction.id a, Adjunction.id a⟩

/-- If `f` is biadjoint to `g`, then `g` is biadjoint to `f`. -/
def symm (β : Biadjunction f g) : Biadjunction g f :=
  ⟨β.rightAdj, β.leftAdj⟩

/-- Biadjoint pairs compose. -/
def comp (β : Biadjunction f g) (γ : Biadjunction f₂ g₂) : Biadjunction (f ≫ f₂) (g₂ ≫ g) :=
  ⟨γ.leftAdj.comp β.leftAdj, β.rightAdj.comp γ.rightAdj⟩

/-- The loop of a biadjoint pair on the source: an endomorphism of the identity of the source. -/
def sourceLoop (β : Biadjunction f g) : 𝟙 a ⟶ 𝟙 a :=
  β.rightAdj.unit ≫ β.leftAdj.counit

/-- The loop of a biadjoint pair on the target: an endomorphism of the identity of the target. -/
def targetLoop (β : Biadjunction f g) : 𝟙 b ⟶ 𝟙 b :=
  β.leftAdj.unit ≫ β.rightAdj.counit

/-- The loop on the source of the opposite pair is the loop on the target. -/
theorem sourceLoop_symm (β : Biadjunction f g) : β.symm.sourceLoop = β.targetLoop :=
  rfl

/-- The loop on the target of the opposite pair is the loop on the source. -/
theorem targetLoop_symm (β : Biadjunction f g) : β.symm.targetLoop = β.sourceLoop :=
  rfl

/-- The loop on the source of a composite pair is the loop of the second pair inside that of the
first. -/
theorem sourceLoop_comp (β : Biadjunction f g) (γ : Biadjunction f₂ g₂) :
    (β.comp γ).sourceLoop =
      β.rightAdj.unit ≫ (f ◁ ((λ_ g).inv ≫ γ.sourceLoop ▷ g ≫ (λ_ g).hom)) ≫
        β.leftAdj.counit := by
  simp only [sourceLoop, comp, Adjunction.comp, Adjunction.compUnit, Adjunction.compCounit]
  bicategory

/-- The loop on the target of a composite pair is the loop of the first pair inside that of the
second. -/
theorem targetLoop_comp (β : Biadjunction f g) (γ : Biadjunction f₂ g₂) :
    (β.comp γ).targetLoop =
      γ.leftAdj.unit ≫ (g₂ ◁ ((λ_ f₂).inv ≫ β.targetLoop ▷ f₂ ≫ (λ_ f₂).hom)) ≫
        γ.rightAdj.counit := by
  simp only [targetLoop, comp, Adjunction.comp, Adjunction.compUnit, Adjunction.compCounit]
  bicategory

end Pairs

section Rotate

variable {f f' f'' : a ⟶ b} {g g' g'' : b ⟶ a}

/-- The rotation by a full turn of a 2-morphism `φ : f ⟶ f'` between members of biadjoint pairs:
the mate for the adjunctions on the left of the mate for the adjunctions on the right. -/
def rotate (β : Biadjunction f g) (γ : Biadjunction f' g') : (f ⟶ f') ≃ (f ⟶ f') :=
  (conjugateEquiv γ.rightAdj β.rightAdj).trans (conjugateEquiv β.leftAdj γ.leftAdj)

/-- The rotation is the composite of the two mates. -/
theorem rotate_apply (β : Biadjunction f g) (γ : Biadjunction f' g') (φ : f ⟶ f') :
    rotate β γ φ = conjugateEquiv β.leftAdj γ.leftAdj
      (conjugateEquiv γ.rightAdj β.rightAdj φ) :=
  rfl

/-- The rotation fixes an identity 2-morphism. -/
theorem rotate_id (β : Biadjunction f g) : rotate β β (𝟙 f) = 𝟙 f := by
  rw [rotate_apply, conjugateEquiv_id, conjugateEquiv_id]

/-- The rotation respects vertical composition. -/
theorem rotate_comp (β : Biadjunction f g) (γ : Biadjunction f' g') (δ : Biadjunction f'' g'')
    (φ : f ⟶ f') (ψ : f' ⟶ f'') :
    rotate β δ (φ ≫ ψ) = rotate β γ φ ≫ rotate γ δ ψ := by
  rw [rotate_apply, rotate_apply, rotate_apply, conjugateEquiv_comp, conjugateEquiv_comp]

/-- The rotations of inverse 2-morphisms are inverse. -/
theorem rotate_comp_rotate (β : Biadjunction f g) (γ : Biadjunction f' g') {φ : f ⟶ f'}
    {ψ : f' ⟶ f} (h : φ ≫ ψ = 𝟙 f) : rotate β γ φ ≫ rotate γ β ψ = 𝟙 f := by
  rw [← rotate_comp, h, rotate_id]

/-- A 2-morphism moved around the loop on the source becomes its rotation. -/
theorem sourceLoop_slide (β : Biadjunction f g) (γ : Biadjunction f' g') (p : f ⟶ f')
    (i : f' ⟶ f) :
    β.rightAdj.unit ≫ (p ≫ i) ▷ g ≫ β.leftAdj.counit =
      γ.rightAdj.unit ≫ (i ≫ rotate β γ p) ▷ g' ≫ γ.leftAdj.counit := by
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
    ← Category.assoc β.rightAdj.unit, ← Adjunction.unit_conjugateEquiv γ.rightAdj β.rightAdj,
    Category.assoc]
  congr 1
  rw [← Category.assoc, whisker_exchange, Category.assoc]
  congr 1
  rw [rotate_apply, Adjunction.conjugateEquiv_counit]

/-- A 2-morphism moved around the loop on the target becomes its rotation. -/
theorem targetLoop_slide (β : Biadjunction f g) (γ : Biadjunction f' g') (p : f ⟶ f')
    (i : f' ⟶ f) :
    β.leftAdj.unit ≫ g ◁ (p ≫ i) ≫ β.rightAdj.counit =
      γ.leftAdj.unit ≫ g' ◁ (rotate γ β i ≫ p) ≫ γ.rightAdj.counit := by
  rw [whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
    ← Adjunction.conjugateEquiv_counit β.rightAdj γ.rightAdj i,
    ← Category.assoc (g ◁ p), whisker_exchange, Category.assoc, ← Category.assoc β.leftAdj.unit,
    ← Adjunction.unit_conjugateEquiv γ.leftAdj β.leftAdj, Category.assoc]
  rfl

end Rotate

section Compatibility

variable {f : a ⟶ b} {g : b ⟶ a} {f₂ f₂' : b ⟶ c} {g₂ g₂' : c ⟶ b}

/-- The rotation respects whiskering on the left. -/
theorem rotate_whiskerLeft (β : Biadjunction f g) (γ : Biadjunction f₂ g₂)
    (γ' : Biadjunction f₂' g₂') (φ : f₂ ⟶ f₂') :
    rotate (β.comp γ) (β.comp γ') (f ◁ φ) = f ◁ rotate γ γ' φ := by
  simp only [rotate_apply, comp]
  rw [conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight]

/-- The rotation respects whiskering on the right. -/
theorem rotate_whiskerRight {f' : a ⟶ b} {g' : b ⟶ a} (β : Biadjunction f g)
    (β' : Biadjunction f' g') (γ : Biadjunction f₂ g₂) (φ : f ⟶ f') :
    rotate (β.comp γ) (β'.comp γ) (φ ▷ f₂) = rotate β β' φ ▷ f₂ := by
  simp only [rotate_apply, comp]
  rw [conjugateEquiv_whiskerRight, conjugateEquiv_whiskerLeft]

/-- The rotation fixes the associator. -/
theorem rotate_associator (β : Biadjunction f g) (γ : Biadjunction f₂ g₂) {f₃ : c ⟶ d}
    {g₃ : d ⟶ c} (δ : Biadjunction f₃ g₃) :
    rotate ((β.comp γ).comp δ) (β.comp (γ.comp δ)) (α_ f f₂ f₃).hom = (α_ f f₂ f₃).hom := by
  simp only [rotate_apply, comp]
  rw [conjugateEquiv_associator_hom, conjugateEquiv_associator_hom]

/-- The rotation fixes the left unitor. -/
theorem rotate_leftUnitor (β : Biadjunction f g) :
    rotate ((id a).comp β) β (λ_ f).hom = (λ_ f).hom := by
  simp only [rotate_apply, comp, id]
  have h₁ := conjugateEquiv_id_comp_right_apply β.rightAdj β.rightAdj (𝟙 f)
  rw [Category.comp_id, conjugateEquiv_id, Category.id_comp] at h₁
  have h₂ := conjugateEquiv_comp_id_right_apply β.leftAdj β.leftAdj (𝟙 g)
  rw [Category.comp_id, conjugateEquiv_id, Category.id_comp] at h₂
  have h₃ : conjugateEquiv (β.leftAdj.comp (Adjunction.id a)) β.leftAdj (ρ_ g).inv ≫
      (λ_ f).inv = 𝟙 _ := by
    rw [← h₂, conjugateEquiv_comp, Iso.hom_inv_id, conjugateEquiv_id]
  rw [h₁, ← cancel_mono (λ_ f).inv, h₃, Iso.hom_inv_id]

/-- The rotation fixes the inverse of the left unitor. -/
theorem rotate_leftUnitor_inv (β : Biadjunction f g) :
    rotate β ((id a).comp β) (λ_ f).inv = (λ_ f).inv := by
  have h := rotate_comp_rotate ((id a).comp β) β (Iso.hom_inv_id (λ_ f))
  rw [rotate_leftUnitor] at h
  exact (cancel_epi (λ_ f).hom).1 (h.trans (Iso.hom_inv_id _).symm)

/-- The rotation fixes the cup `𝟙 b ⟶ g ≫ f` of a biadjoint pair. -/
theorem rotate_cup (β : Biadjunction f g) :
    rotate (id b) (β.symm.comp β) β.leftAdj.unit = β.leftAdj.unit := by
  let ad : (g ≫ f) ⊣ (g ≫ f) := β.leftAdj.comp β.rightAdj
  change conjugateEquiv (Adjunction.id b) ad (conjugateEquiv ad (Adjunction.id b)
    β.leftAdj.unit) = β.leftAdj.unit
  have h : conjugateEquiv ad (Adjunction.id b) β.leftAdj.unit = β.rightAdj.counit := by
    rw [conjugateEquiv_adjunction_id]
    simp only [ad, Adjunction.comp, Adjunction.compCounit]
    calc
      _ = 𝟙 _ ⊗≫ g ◁ rightZigzag β.leftAdj.unit β.leftAdj.counit ⊗≫ β.rightAdj.counit := by
        bicategory
      _ = _ := by
        rw [β.leftAdj.right_triangle]
        bicategory
  rw [h, conjugateEquiv_apply']
  simp only [ad, Adjunction.comp, Adjunction.compUnit, Adjunction.id]
  calc
    _ = 𝟙 _ ⊗≫ β.leftAdj.unit ⊗≫
          (g ◁ β.rightAdj.unit ▷ f ⊗≫ β.rightAdj.counit ▷ (g ≫ f)) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ β.leftAdj.unit ⊗≫
          rightZigzag β.rightAdj.unit β.rightAdj.counit ▷ f ⊗≫ 𝟙 _ := by
      bicategory
    _ = _ := by
      rw [β.rightAdj.right_triangle]
      bicategory

end Compatibility

end CategoryTheory.Bicategory.Biadjunction
