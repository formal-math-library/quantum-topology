/-
Shifts of sentences slide through the structure cells.
-/
import Canon.Lemmas.BordismPresentation.Signature.Shift.Word

/-!
# Shifts slide through the structure cells

* `BordismPresentation.Signature.SlidesTo`: conjugation by an isomorphism takes shifts to shifts.
* `BordismPresentation.Signature.slidesTo_symbol`: the values of the structure symbols and their
  inverses do.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace BordismPresentation.Signature

open Planar Set

section

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}

/-- Horizontal composites, reassociated. -/
theorem hcomp_assoc_hom {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} (x : f ⟶ f) (y : g ⟶ g) (z : h ⟶ h) :
    (α_ f g h).hom ≫ (x ▷ (g ≫ h) ≫ f ◁ (y ▷ h ≫ g ◁ z)) ≫ (α_ f g h).inv =
      (x ▷ g ≫ f ◁ y) ▷ h ≫ (f ≫ g) ◁ z := by
  simp

/-- Horizontal composites, reassociated the other way. -/
theorem hcomp_assoc_inv {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} (x : f ⟶ f) (y : g ⟶ g) (z : h ⟶ h) :
    (α_ f g h).inv ≫ ((x ▷ g ≫ f ◁ y) ▷ h ≫ (f ≫ g) ◁ z) ≫ (α_ f g h).hom =
      x ▷ (g ≫ h) ≫ f ◁ (y ▷ h ≫ g ◁ z) := by
  simp

/-- A horizontal composite with the identity 1-cell at the source. -/
theorem hcomp_leftUnit {f : a ⟶ b} (x : 𝟙 a ⟶ 𝟙 a) (z : f ⟶ f) :
    (λ_ f).inv ≫ (inLoop x (𝟙 a) ▷ f ≫ 𝟙 a ◁ z) ≫ (λ_ f).hom = inLoop x f ≫ z := by
  simp [inLoop]

/-- A horizontal composite with the identity 1-cell at the target. -/
theorem hcomp_rightUnit {f : a ⟶ b} (y : 𝟙 b ⟶ 𝟙 b) (z : f ⟶ f) :
    (ρ_ f).inv ≫ (z ▷ 𝟙 b ≫ f ◁ inLoop y (𝟙 b)) ≫ (ρ_ f).hom = z ≫ outLoop f y := by
  simp [inLoop_one, outLoop]

/-- A 2-cell on an identity 1-cell composed with `f`. -/
theorem id_hcomp_leftUnit {f : a ⟶ b} (z : f ⟶ f) :
    (λ_ f).hom ≫ z ≫ (λ_ f).inv = 𝟙 (𝟙 a) ▷ f ≫ 𝟙 a ◁ z := by
  simp

/-- A 2-cell on `f` composed with an identity 1-cell. -/
theorem id_hcomp_rightUnit {f : a ⟶ b} (z : f ⟶ f) :
    (ρ_ f).hom ≫ z ≫ (ρ_ f).inv = z ▷ 𝟙 b ≫ f ◁ 𝟙 (𝟙 b) := by
  simp

/-- The inverse of a natural isomorphism commutes as it does. -/
theorem inv_natural {f g : a ⟶ b} (e : f ≅ g) {u : f ⟶ f} {v : g ⟶ g}
    (h : u ≫ e.hom = e.hom ≫ v) : v ≫ e.inv = e.inv ≫ u := by
  rw [Iso.eq_inv_comp, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable (T : B × B ⥤ᵖ B) {a' b' c' : B}

/-- The tensorator exchanges horizontal composites and tensor products. -/
theorem tensorMap₂_hcomp {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} (x : f ⟶ f)
    (z : g ⟶ g) (y : f' ⟶ f') (w : g' ⟶ g') :
    tensorMap₂ T (x ▷ g ≫ f ◁ z) (y ▷ g' ≫ f' ◁ w) =
      (tensorator T f g f' g').inv ≫
        (tensorMap₂ T x y ▷ T.map (g ×ₘ g') ≫ T.map (f ×ₘ f') ◁ tensorMap₂ T z w) ≫
          (tensorator T f g f' g').hom := by
  simp [tensorMap₂_comp, tensorMap₂_whiskerLeft, tensorMap₂_whiskerRight]

/-- The tensorator exchanges horizontal composites and tensor products, reversed. -/
theorem tensorMap₂_hcomp' {f : a ⟶ b} {g : b ⟶ c} {f' : a' ⟶ b'} {g' : b' ⟶ c'} (x : f ⟶ f)
    (z : g ⟶ g) (y : f' ⟶ f') (w : g' ⟶ g') :
    (tensorator T f g f' g').hom ≫ tensorMap₂ T (x ▷ g ≫ f ◁ z) (y ▷ g' ≫ f' ◁ w) ≫
        (tensorator T f g f' g').inv =
      tensorMap₂ T x y ▷ T.map (g ×ₘ g') ≫ T.map (f ×ₘ f') ◁ tensorMap₂ T z w := by
  simp [tensorMap₂_hcomp]

end

section

variable (N : SymMonBicat.{w, v, u₁}) {X X' Y Y' Z Z' : N.carrier} {f g : X ⟶ X'} {f' g' : Y ⟶ Y'}
  {f'' g'' : Z ⟶ Z'} (x : f ⟶ g) (y : f' ⟶ g') (z : f'' ⟶ g'')

/-- The naturality cells of the associator are natural. -/
theorem assocNat_natural :
    tensorMap₂ N.monoidal.tensor (tensorMap₂ N.monoidal.tensor x y) z ▷
        N.monoidal.assocApp X' Y' Z' ≫ (N.monoidal.assocNat g g' g'').hom =
      (N.monoidal.assocNat f f' f'').hom ≫ N.monoidal.assocApp X Y Z ◁
        tensorMap₂ N.monoidal.tensor x (tensorMap₂ N.monoidal.tensor y z) :=
  N.monoidal.associator.hom.naturality_naturality (a := ((X, Y), Z)) (b := ((X', Y'), Z'))
    (f := (f ×ₘ f') ×ₘ f'') (g := (g ×ₘ g') ×ₘ g'') ((x ×ₘ y) ×ₘ z)

/-- The naturality cells of the inverse of the associator are natural. -/
theorem assocInvNat_natural :
    tensorMap₂ N.monoidal.tensor x (tensorMap₂ N.monoidal.tensor y z) ▷
        N.monoidal.assocInvApp X' Y' Z' ≫ (N.monoidal.assocInvNat g g' g'').hom =
      (N.monoidal.assocInvNat f f' f'').hom ≫ N.monoidal.assocInvApp X Y Z ◁
        tensorMap₂ N.monoidal.tensor (tensorMap₂ N.monoidal.tensor x y) z :=
  N.monoidal.associator.inv.naturality_naturality (a := ((X, Y), Z)) (b := ((X', Y'), Z'))
    (f := (f ×ₘ f') ×ₘ f'') (g := (g ×ₘ g') ×ₘ g'') ((x ×ₘ y) ×ₘ z)

/-- The naturality cells of the braiding are natural. -/
theorem bNat_natural :
    tensorMap₂ N.monoidal.tensor x y ▷ N.symmetric.braiding.bApp X' Y' ≫
        (N.symmetric.braiding.bNat g g').hom =
      (N.symmetric.braiding.bNat f f').hom ≫ N.symmetric.braiding.bApp X Y ◁
        tensorMap₂ N.monoidal.tensor y x :=
  N.symmetric.braiding.hom.naturality_naturality (a := (X, Y)) (b := (X', Y'))
    (f := f ×ₘ f') (g := g ×ₘ g') (x ×ₘ y)

/-- The naturality cells of the inverse of the braiding are natural. -/
theorem bInvNat_natural :
    tensorMap₂ N.monoidal.tensor y x ▷ N.symmetric.braiding.bInvApp X' Y' ≫
        (N.symmetric.braiding.bInvNat g g').hom =
      (N.symmetric.braiding.bInvNat f f').hom ≫ N.symmetric.braiding.bInvApp X Y ◁
        tensorMap₂ N.monoidal.tensor x y :=
  N.symmetric.braiding.inv.naturality_naturality (a := (X, Y)) (b := (X', Y'))
    (f := f ×ₘ f') (g := g ×ₘ g') (x ×ₘ y)

end

variable {P : SymmetricMonoidalPresentation.{u}} {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N}
  {L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))}

variable (φ L) in
/-- Conjugation by the isomorphism takes shifts of `f` to shifts of `g`. -/
def SlidesTo {a b : FreeMonoidalCategory P.gen₀} (f g : BinarySentence P.gen₁ a b)
    (e : φ.sentence f ≅ φ.sentence g) : Prop :=
  ∀ ℓ ∈ sentenceShifts φ L f, e.inv ≫ ℓ ≫ e.hom ∈ sentenceShifts φ L g

/-- The only shift of the identity of the unit word is the identity. -/
theorem eq_id_of_mem_unit (i : φ.sentence (.word (.sym (.id .unit))) ⟶ _)
    (hi : i ∈ sentenceShifts φ L (.word (.sym (.id .unit)))) : i = 𝟙 _ := by
  obtain ⟨_, rfl, _, rfl, rfl⟩ := hi
  simp [inLoop_id, outLoop_id]

variable {a b a' b' : FreeMonoidalCategory P.gen₀} (hL : IsLoopFamily φ L)
include hL

/-- A square whose two sides of structure exchanges the shifts of the other sides slides them, in
both directions. -/
theorem slidesTo_square {G : BinarySentence P.gen₁ b b'} {F : BinarySentence P.gen₁ a a'}
    {t₁ : BinarySentence P.gen₁ a b} {t₂ : BinarySentence P.gen₁ a' b'}
    (ht₁ : IsCarried φ L t₁) (ht₂ : IsCarried φ L t₂)
    (e : φ.sentence t₁ ≫ φ.sentence G ≅ φ.sentence F ≫ φ.sentence t₂)
    (hG : ∀ z ∈ sentenceShifts φ L G, ∃ z' ∈ sentenceShifts φ L F,
      φ.sentence t₁ ◁ z ≫ e.hom = e.hom ≫ z' ▷ φ.sentence t₂)
    (hF : ∀ z' ∈ sentenceShifts φ L F, ∃ z ∈ sentenceShifts φ L G,
      φ.sentence t₁ ◁ z ≫ e.hom = e.hom ≫ z' ▷ φ.sentence t₂) :
    SlidesTo φ L (G.comp t₁) (t₂.comp F) e ∧ SlidesTo φ L (t₂.comp F) (G.comp t₁) e.symm := by
  constructor
  · rintro _ ⟨z, hz, x, hx, rfl⟩
    obtain ⟨x, hx', rfl⟩ := ht₁ x hx
    obtain ⟨z', hz', h⟩ := hG z hz
    have h' : e.inv ≫ (inLoop x (φ.sentence t₁) ▷ φ.sentence G ≫ φ.sentence t₁ ◁ z) ≫ e.hom =
        inLoop x (φ.sentence F ≫ φ.sentence t₂) ≫ z' ▷ φ.sentence t₂ := by
      rw [← inLoop_comp₁, Category.assoc, h, inLoop_natural_assoc, Iso.inv_hom_id_assoc]
    refine h' ▸ comp_mem_sentenceShifts hL _ _ (inLoop_mem hL _ x hx') _ ?_
    exact ⟨_, id_mem_sentenceShifts hL t₂, z', hz', hcomp_id_right _⟩
  · rintro _ ⟨y, hy, z', hz', rfl⟩
    obtain ⟨y, hy', rfl⟩ := ht₂ y hy
    obtain ⟨z, hz, h⟩ := hF _
      (comp_mem_sentenceShifts hL _ z' hz' _ (outLoop_mem hL F y hy'))
    have h' : e.hom ≫ (z' ▷ φ.sentence t₂ ≫ φ.sentence F ◁ inLoop y (φ.sentence t₂)) ≫ e.inv =
        φ.sentence t₁ ◁ z := by
      rw [← outLoop_whiskerRight, ← comp_whiskerRight, ← reassoc_of% h, Iso.hom_inv_id,
        Category.comp_id]
    exact h' ▸ ⟨z, hz, _, id_mem_sentenceShifts hL t₁, hcomp_id_left _⟩

theorem slidesTo_carried {f g : BinarySentence P.gen₁ a b} (hf : IsCarried φ L f)
    (hg : IsCarried φ L g) (e : φ.sentence f ≅ φ.sentence g) :
    SlidesTo φ L f g e ∧ SlidesTo φ L g f e.symm :=
  ⟨fun _ => conj_mem_of_isCarried hL hf e, fun _ => conj_mem_of_isCarried hL hg e.symm⟩

/-- The values of the structure symbols, and their inverses, slide shifts. -/
theorem slidesTo_symbol {f g : BinarySentence P.gen₁ a b} (x : BinaryWord₂.Symbol P.gen₁ f g) :
    SlidesTo φ L f g (N.evalSymbol₂ φ.obj φ.hom x) ∧
      SlidesTo φ L g f (N.evalSymbol₂ φ.obj φ.hom x).symm := by
  have hs := fun {a b} (s : BinaryWord₁.Symbol P.gen₀ a b) => (isCarried_sym hL s).1
  have hi := fun {a b} (s : BinaryWord₁.Symbol P.gen₀ a b) => (isCarried_sym hL s).2
  cases x with
  | id f =>
    constructor <;> intro ℓ hℓ <;>
      simpa [SymMonBicat.evalSymbol₂, SymMonBicat.evalSymbol₂With] using hℓ
  | assocComp f f' f'' =>
    constructor
    · rintro _ ⟨_, ⟨z, hz, y, hy, rfl⟩, x, hx, rfl⟩
      exact ⟨z, hz, _, ⟨y, hy, x, hx, rfl⟩, (hcomp_assoc_hom x y z).symm⟩
    · rintro _ ⟨z, hz, _, ⟨y, hy, x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, y, hy, rfl⟩, x, hx, (hcomp_assoc_inv x y z).symm⟩
  | rightUnitComp =>
    constructor
    · rintro _ ⟨z, hz, i, hi', rfl⟩
      obtain ⟨x, hx, rfl⟩ := hs (.id _) i hi'
      exact (hcomp_leftUnit x z).symm ▸
        comp_mem_sentenceShifts hL _ _ (inLoop_mem hL _ x hx) z hz
    · intro z hz
      exact ⟨z, hz, _, id_mem_sentenceShifts hL _, (id_hcomp_leftUnit z).symm⟩
  | leftUnitComp =>
    constructor
    · rintro _ ⟨i, hi', z, hz, rfl⟩
      obtain ⟨y, hy, rfl⟩ := hs (.id _) i hi'
      exact (hcomp_rightUnit y z).symm ▸
        comp_mem_sentenceShifts hL _ z hz _ (outLoop_mem hL _ y hy)
    · intro z hz
      exact ⟨_, id_mem_sentenceShifts hL _, z, hz, (id_hcomp_rightUnit z).symm⟩
  | unit s => exact slidesTo_carried hL (hs (.id _)) (isCarried_comp hL (hi s) (hs s)) _
  | counit s => exact slidesTo_carried hL (isCarried_comp hL (hs s) (hi s)) (hs (.id _)) _
  | tensorUnit a a' =>
    exact slidesTo_carried hL (hs (.id _)) (isCarried_tensor (hs (.id a)) (hs (.id a'))) _
  | tensorator f g f' g' =>
    constructor
    · rintro _ ⟨_, ⟨z, hz, w, hw, rfl⟩, _, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, x, hx, rfl⟩, _, ⟨w, hw, y, hy, rfl⟩, tensorMap₂_hcomp _ x z y w⟩
    · rintro _ ⟨_, ⟨z, hz, x, hx, rfl⟩, _, ⟨w, hw, y, hy, rfl⟩, rfl⟩
      exact ⟨_, ⟨z, hz, w, hw, rfl⟩, _, ⟨x, hx, y, hy, rfl⟩,
        (tensorMap₂_hcomp' _ x z y w).symm⟩
  | assocNat f g h =>
    refine slidesTo_square hL (hs _) (hs _) _ ?_ ?_
    · rintro _ ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩
      refine ⟨_, ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩, ?_⟩
      exact inv_natural _ (assocNat_natural N x y z)
    · rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, z, hz, rfl⟩
      refine ⟨_, ⟨x, hx, _, ⟨y, hy, z, hz, rfl⟩, rfl⟩, ?_⟩
      exact inv_natural _ (assocNat_natural N x y z)
  | leftUnitNat f =>
    refine slidesTo_square hL (hs _) (hs _) _ (fun z hz => ?_) ?_
    · refine ⟨_, ⟨_, id_mem_sentenceShifts hL _, z, hz, rfl⟩, ?_⟩
      exact inv_natural _ (N.monoidal.tensorUnit.leftUnitor.hom.naturality_naturality z)
    · rintro _ ⟨i, hi', z, hz, rfl⟩
      obtain rfl := eq_id_of_mem_unit i hi'
      refine ⟨z, hz, ?_⟩
      exact inv_natural _ (N.monoidal.tensorUnit.leftUnitor.hom.naturality_naturality z)
  | rightUnitNat f =>
    refine slidesTo_square hL (hs _) (hs _) _ ?_ (fun z hz => ?_)
    · rintro _ ⟨z, hz, i, hi', rfl⟩
      obtain rfl := eq_id_of_mem_unit i hi'
      refine ⟨z, hz, ?_⟩
      exact inv_natural _ (N.monoidal.tensorUnit.rightUnitor.inv.naturality_naturality z)
    · refine ⟨_, ⟨z, hz, _, id_mem_sentenceShifts hL _, rfl⟩, ?_⟩
      exact inv_natural _ (N.monoidal.tensorUnit.rightUnitor.inv.naturality_naturality z)
  | braidNat f g =>
    refine slidesTo_square hL (hs _) (hs _) _ ?_ ?_
    · rintro _ ⟨y, hy, x, hx, rfl⟩
      refine ⟨_, ⟨x, hx, y, hy, rfl⟩, ?_⟩
      exact inv_natural _ (bNat_natural N x y)
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      refine ⟨_, ⟨y, hy, x, hx, rfl⟩, ?_⟩
      exact inv_natural _ (bNat_natural N x y)
  | pentagonator a b c d =>
    exact slidesTo_carried hL (isCarried_comp hL (isCarried_comp hL
      (isCarried_tensor (hs _) (hs _)) (hs _)) (isCarried_tensor (hs _) (hs _)))
      (isCarried_comp hL (hs _) (hs _)) _
  | middleUnitor a b =>
    exact slidesTo_carried hL (isCarried_comp hL (isCarried_comp hL
      (isCarried_tensor (hs _) (hs _)) (hs _)) (isCarried_tensor (hs _) (hs _))) (hs _) _
  | leftUnitor₂ a b =>
    exact slidesTo_carried hL (isCarried_tensor (hs _) (hs _))
      (isCarried_comp hL (hs _) (hs _)) _
  | rightUnitor₂ a b =>
    exact slidesTo_carried hL (isCarried_tensor (hs _) (hs _))
      (isCarried_comp hL (hs _) (hs _)) _
  | hexR a b c =>
    exact slidesTo_carried hL (isCarried_comp hL (isCarried_comp hL (hs _) (hs _)) (hs _))
      (isCarried_comp hL (isCarried_comp hL (isCarried_tensor (hs _) (hs _)) (hs _))
        (isCarried_tensor (hs _) (hs _))) _
  | hexS a b c =>
    exact slidesTo_carried hL (isCarried_comp hL (isCarried_comp hL (hi _) (hs _)) (hi _))
      (isCarried_comp hL (isCarried_comp hL (isCarried_tensor (hs _) (hs _)) (hi _))
        (isCarried_tensor (hs _) (hs _))) _
  | syllepsis a b => exact slidesTo_carried hL (hs _) (isCarried_comp hL (hs _) (hs _)) _

end BordismPresentation.Signature
