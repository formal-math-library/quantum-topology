/-
Shifts keep the class; invertible classes are tame.
-/
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Map
import Canon.Lemmas.BordismPresentation.Signature.ShiftExact.Vertical

/-!
# Shifts keep the class

If the loops of the generating objects lie over the classes of identities, so does every shift of
a word and of a sentence.  A class of bordisms under an invertible 2-cell is reached, so tame.

## Main results

* `BordismPresentation.Signature.sameClass_shift`: the field `over_shift` of exactness.
* `BordismPresentation.Signature.isReached_of_isIso`, `tameClass_of_isIso`.
-/

open scoped CategoryTheory.Prod
open CategoryTheory Bicategory Set

noncomputable section

universe w v u₁ u

namespace BordismPresentation.Signature

open BordismB BordismB.CSig BordismB.TwoBordism Planar

variable {B : Bordism.ComponentwiseSignatureBordismBicategory}

/-- The bordism of a representative of an invertible 2-cell is reached. -/
theorem isReached_of_isIso {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (α : f ⟶ g) [IsIso α] :
    ∀ X, TwoBordism.Class.mk X = (B.hom₂ α).bordismClass → IsReached X := by
  intro X hX
  obtain ⟨W₁, W₂, Z, j₁, j₂, h₁, -, hZ, hg⟩ := B.cells.isVComp α (inv α)
  rw [IsIso.hom_inv_id, B.cells.hom₂_id f] at hZ
  have hZr : IsReached Z := TwoBordism.Equiv.isReached
    (TwoBordism.Class.mk_eq_mk_iff.1 hZ.symm) (isReached_cylinder _)
  exact TwoBordism.Equiv.isReached (TwoBordism.Class.mk_eq_mk_iff.1 (h₁.trans hX.symm))
    (IsVerticalGluing.isReached_left hg hZr)

/-- Vertical composites of 2-cells over the classes of identities lie over those of identities. -/
theorem bordismClass_comp_eq_id {a b : B.toSymMonBicat.carrier} {f : a ⟶ b} {α β : f ⟶ f}
    (hα : (B.hom₂ α).bordismClass = (B.hom₂ (𝟙 f)).bordismClass)
    (hβ : (B.hom₂ β).bordismClass = (B.hom₂ (𝟙 f)).bordismClass) :
    (B.hom₂ (α ≫ β)).bordismClass = (B.hom₂ (𝟙 f)).bordismClass := by
  have h₁ := B.cells.isVComp α β
  have h₂ := B.cells.isVComp (𝟙 f) (𝟙 f)
  rw [hα, hβ] at h₁
  rw [h₁.unique h₂, Category.id_comp]

/-- Conjugates of 2-cells over the classes of identities lie over those of identities. -/
theorem bordismClass_conj_eq_id {a b : B.toSymMonBicat.carrier} {f g : a ⟶ b} (e : f ≅ g)
    {α : f ⟶ f} (hα : (B.hom₂ α).bordismClass = (B.hom₂ (𝟙 f)).bordismClass) :
    (B.hom₂ (e.inv ≫ α ≫ e.hom)).bordismClass = (B.hom₂ (𝟙 g)).bordismClass := by
  have h₁ := B.cells.isVComp α e.hom
  have h₂ := B.cells.isVComp (𝟙 f) e.hom
  rw [hα] at h₁
  have h₃ := B.cells.isVComp e.inv (α ≫ e.hom)
  have h₄ := B.cells.isVComp e.inv (𝟙 f ≫ e.hom)
  rw [h₁.unique h₂] at h₃
  rw [h₃.unique h₄, Category.id_comp, e.inv_hom_id]

/-- Horizontal composites of 2-cells over the classes of identities lie over those of
identities. -/
theorem bordismClass_hcomp_eq_id {a b c : B.toSymMonBicat.carrier} {f : a ⟶ b} {g : b ⟶ c}
    {α : f ⟶ f} {β : g ⟶ g} (hα : (B.hom₂ α).bordismClass = (B.hom₂ (𝟙 f)).bordismClass)
    (hβ : (B.hom₂ β).bordismClass = (B.hom₂ (𝟙 g)).bordismClass) :
    (B.hom₂ (α ▷ g ≫ f ◁ β)).bordismClass = (B.hom₂ (𝟙 (f ≫ g))).bordismClass := by
  have h₁ := B.cells.isHComp α β
  have h₂ := B.cells.isHComp (𝟙 f) (𝟙 g)
  rw [hα, hβ] at h₁
  rw [h₁.unique h₂]
  simp

variable {P : SymmetricMonoidalPresentation.{u}} {ψ : P.Model B.toSymMonBicat}
  {N : SymMonBicat.{w, v, u₁}} {φ : P.Model N}

/-- An invertible class is tame. -/
theorem tameClass_of_isIso ⦃a b : FreeMonoidalCategory P.gen₀⦄
    ⦃f g : BinarySentence P.gen₁ a b⦄ (α : ψ.sentence f ⟶ ψ.sentence g) (_h : IsIso α) :
    TameClass ψ α := by
  obtain ⟨X, hX⟩ := TwoBordism.Class.exists_rep (B.hom₂ α).bordismClass
  exact ⟨X, hX, IsTame.of_isReached (isReached_of_isIso α X hX)⟩

variable {π : ModelComparison φ ψ} (hφ : IsParagraphFull φ)
  {L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))}

/-- The loops of the generating objects lie over the classes of identities. -/
def LoopsOverId (π : ModelComparison φ ψ)
    (L : ∀ x : P.gen₀, Set (𝟙 (φ.obj x) ⟶ 𝟙 (φ.obj x))) : Prop :=
  ∀ x, ∀ ℓ ∈ L x, @SameClass P B ψ _ _ (.word (.sym (.id (.of x)))) (.word (.sym (.id (.of x))))
    (π.map (f := .word (.sym (.id (.of x)))) (g := .word (.sym (.id (.of x)))) ℓ) (𝟙 _)

variable (hL : LoopsOverId π L)
include hφ hL

/-- A shift of a word lies over the class of the identity. -/
theorem sameClass_wordShift : ∀ (a : FreeMonoidalCategory P.gen₀), ∀ l ∈ wordShifts φ L a,
    @SameClass P B ψ a a (.word (.sym (.id a))) (.word (.sym (.id a)))
      (π.map (f := .word (.sym (.id a))) (g := .word (.sym (.id a))) l) (𝟙 _)
  | .of x => hL x
  | .unit => by
    rintro _ rfl
    exact congrArg (fun α => (B.hom₂ α).bordismClass) (π.map_id (.word (.sym (.id .unit))))
  | .tensor a b => by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine (congrArg (fun α => (B.hom₂ α).bordismClass) (π.map_pairLoop hφ x y)).trans ?_
    refine bordismClass_conj_eq_id
      (B.toSymMonBicat.monoidal.tensorIdIso (ψ.word a) (ψ.word b)) ?_
    have h := sameClass_tensor (sameClass_wordShift a x hx) (sameClass_wordShift b y hy)
    exact h.trans (congrArg (fun α => (B.hom₂ α).bordismClass) (tensorMap₂_id _ _ _))

/-- A loop at the incoming end lies over the class of the identity. -/
theorem sameClass_inLoop {a b : FreeMonoidalCategory P.gen₀} (f : BinarySentence P.gen₁ a b)
    {x : 𝟙 (φ.word a) ⟶ 𝟙 (φ.word a)} (hx : x ∈ wordShifts φ L a) :
    SameClass ψ (π.map (inLoop x (φ.sentence f))) (𝟙 (ψ.sentence f)) := by
  refine (congrArg (fun α => (B.hom₂ α).bordismClass) (π.map_inLoop hφ f x)).trans ?_
  refine bordismClass_conj_eq_id (λ_ (ψ.sentence f)) ?_
  have h := bordismClass_hcomp_eq_id (sameClass_wordShift hφ hL a x hx) (g := ψ.sentence f) rfl
  simp only [Bicategory.whiskerLeft_id, Category.comp_id] at h
  exact h

/-- A loop at the outgoing end lies over the class of the identity. -/
theorem sameClass_outLoop {a b : FreeMonoidalCategory P.gen₀} (f : BinarySentence P.gen₁ a b)
    {y : 𝟙 (φ.word b) ⟶ 𝟙 (φ.word b)} (hy : y ∈ wordShifts φ L b) :
    SameClass ψ (π.map (outLoop (φ.sentence f) y)) (𝟙 (ψ.sentence f)) := by
  refine (congrArg (fun α => (B.hom₂ α).bordismClass) (π.map_outLoop hφ f y)).trans ?_
  refine bordismClass_conj_eq_id (ρ_ (ψ.sentence f)) ?_
  have h := bordismClass_hcomp_eq_id (f := ψ.sentence f) rfl (sameClass_wordShift hφ hL b y hy)
  simp only [Bicategory.id_whiskerRight, Category.id_comp] at h
  exact h

/-- **A shift does not change the class.** -/
theorem sameClass_shift : ∀ ⦃a b : FreeMonoidalCategory P.gen₀⦄
    (f : BinarySentence P.gen₁ a b), ∀ l ∈ sentenceShifts φ L f, SameClass ψ (π.map l) (𝟙 _)
  | a, b, .word w => by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    refine (congrArg (fun α => (B.hom₂ α).bordismClass)
      (π.map_comp hφ (g := .word w) _ _)).trans ?_
    exact bordismClass_comp_eq_id (sameClass_inLoop hφ hL _ hx) (sameClass_outLoop hφ hL _ hy)
  | _, _, .comp f g => by
    rintro _ ⟨y, hy, x, hx, rfl⟩
    dsimp only
    exact (congrArg (fun α => (B.hom₂ α).bordismClass) (π.map_hcomp hφ y x)).trans
      (bordismClass_hcomp_eq_id (sameClass_shift g x hx) (sameClass_shift f y hy))
  | _, _, .tensor f g => by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    exact (congrArg (fun α => (B.hom₂ α).bordismClass) (π.map_tensor hφ x y)).trans
      ((sameClass_tensor (sameClass_shift f x hx) (sameClass_shift g y hy)).trans
        (congrArg (fun α => (B.hom₂ α).bordismClass) (tensorMap₂_id _ _ _)))

end BordismPresentation.Signature
