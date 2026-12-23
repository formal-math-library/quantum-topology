/-
The values of diffeomorphisms between standard surfaces.
-/
import Canon.Lemmas.BordismPresentation.Generation.Assembly.Surfaces
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.StandardAction.Moves

/-!
# The values of diffeomorphisms between standard surfaces

Let a model `φ` identify only what `φ₀` identifies and let the mapping class group of every
standard component act on its value, lifting the mapping cylinders.  Then the class of a
diffeomorphism between standard surfaces has one value among the cells named by componentwise
data, and these values compose.

## Main definitions

* `BordismPresentation.StandardAction.IsComponentAction φ₀ φ ρ`: the hypothesis.
* `BordismPresentation.StandardAction.map`: the values.

## Main results

* `StandardAction.map_id`, `StandardAction.map_comp`: the functor laws.
* `StandardAction.map_eq_of_isLifted`, `StandardAction.isLifted_map`: the characterisation.
-/

open CategoryTheory BordismB Bicategory

noncomputable section

universe w v u₁

namespace BordismPresentation.StandardAction

open Generation Componentwise
open TwoBordism (Class)

attribute [local instance] Canon.Bridge.symMon unitEndSymmetric

/-- A composite, read along isomorphisms of its three ends. -/
theorem conj_comp {C : Type*} [Category C] {X Y Z X' Y' Z' : C} (x : X ⟶ Y) (y : Y ⟶ Z)
    (e : X ≅ X') (e' : Y ≅ Y') (e'' : Z ≅ Z') :
    e.inv ≫ (x ≫ y) ≫ e''.hom = (e.inv ≫ x ≫ e'.hom) ≫ e'.inv ≫ y ≫ e''.hom := by
  simp

variable (φ₀ : anomalyFreeModularPresentation.{0}.Model (BordismBicat 1))
  {N : SymMonBicat.{w, v, u₁}} (φ : anomalyFreeModularPresentation.{0}.Model N)
  (ρ : ∀ h, componentMod φ₀ h →* Aut (φ.sentence (closedComponentSentence h)))

/-- The model `φ` identifies only what `φ₀` identifies, has every automorphism of a closed
sentence as a value and lets the mapping classes of the standard components, which are closed
surfaces of their genus, act through lifts of their mapping cylinders. -/
structure IsComponentAction : Prop where
  /-- Paragraphs identified by `φ` are identified by `φ₀`. -/
  le : ∀ {f g : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit .unit}
    (p q : Paragraph anomalyFreeModularPresentation.{0}.gen₂ f g),
      φ.paragraph p = φ.paragraph q → φ₀.paragraph p = φ₀.paragraph q
  /-- Cells between the values of a closed sentence are values of paragraphs. -/
  surjective : ∀ k : BinarySentence anomalyFreeModularPresentation.{0}.gen₁ .unit .unit,
    Function.Surjective
      fun p : Paragraph anomalyFreeModularPresentation.{0}.gen₂ k k => φ.paragraph p
  /-- The action lifts the mapping cylinders. -/
  isLift : ∀ h q, IsLift φ₀ φ (ρ h (QuotientGroup.mk (toMember q))) q
  /-- The components are closed surfaces of their genus. -/
  isOfType : ∀ h, Surface.IsOfType
    (valueBordism φ₀.obj φ₀.hom (closedComponentSentence h)).carrier h 0 0

variable {φ₀ φ ρ}

/-- The value of the identity datum is the identity. -/
theorem moveValue_id (A : List ℕ) : moveValue φ₀ φ ρ (Move.id A) = 𝟙 _ := by
  rw [moveValue, between]
  erw [Move.value_id (componentValue φ) (fun h g => (ρ h g).hom)
    (fun h => (congrArg Iso.hom (map_one (ρ h)) :)) A]
  exact (congrArg _ (Category.id_comp _)).trans (Iso.inv_hom_id _)

/-- The values of data compose. -/
theorem moveValue_comp {A B C : List ℕ} (m : Move (componentMod φ₀) A B)
    (m' : Move (componentMod φ₀) B C) :
    moveValue φ₀ φ ρ (m.comp m') = moveValue φ₀ φ ρ m ≫ moveValue φ₀ φ ρ m' := by
  rw [moveValue, moveValue, moveValue, between, between, between]
  erw [Move.value_comp (componentValue φ) (fun h g => (ρ h g).hom)
    (fun h g g' => (congrArg Iso.hom (map_mul (ρ h) g' g) :)) m m']
  exact conj_comp _ _ (prodIso φ A) (prodIso φ B) (prodIso φ C)

variable (H : IsComponentAction φ₀ φ ρ)
include H

/-- Data which lift isomorphisms of one class name one cell. -/
theorem moveValue_eq {A B : List ℕ} {m m' : Move (componentMod φ₀) A B}
    {q q' : CollarDiffeo (standardBordism φ₀ A) (standardBordism φ₀ B)}
    (hm : IsLifted φ₀ φ (closedStandard A) (closedStandard B) (moveValue φ₀ φ ρ m) q)
    (hm' : IsLifted φ₀ φ (closedStandard A) (closedStandard B) (moveValue φ₀ φ ρ m') q')
    (h : Class.ofDiffeo q = Class.ofDiffeo q') : moveValue φ₀ φ ρ m = moveValue φ₀ φ ρ m' := by
  obtain ⟨n, hn⟩ := exists_move φ₀ φ ρ H.surjective H.isLift H.isOfType q.symm
  have hkernel : ∀ {A : List ℕ} (r : Move (componentMod φ₀) A A) {s},
      IsLifted φ₀ φ (closedStandard A) (closedStandard A) (moveValue φ₀ φ ρ r) s →
      Class.ofDiffeo s = Class.ofDiffeo (CollarDiffeo.refl _) → moveValue φ₀ φ ρ r = 𝟙 _ :=
    fun {A} r {s} hr hs => moveValue_eq_id φ₀ φ ρ H.le H.isLift H.isOfType H.surjective r hr
      (homotopic_of_class_eq hs)
  have h₁ : moveValue φ₀ φ ρ m ≫ moveValue φ₀ φ ρ n = 𝟙 _ := by
    rw [← moveValue_comp]
    exact hkernel _ (moveValue_comp (ρ := ρ) m n ▸ hm.comp hn)
      (congrArg Class.ofDiffeo q.trans_symm)
  have h₂ : moveValue φ₀ φ ρ n ≫ moveValue φ₀ φ ρ m' = 𝟙 _ := by
    rw [← moveValue_comp]
    refine hkernel _ (moveValue_comp (ρ := ρ) n m' ▸ hn.comp hm') ?_
    rw [← Class.vcomp_ofDiffeo, ← h, Class.vcomp_ofDiffeo]
    exact congrArg Class.ofDiffeo (CollarDiffeo.ext fun x => q.apply_symm_apply x)
  rw [← Category.comp_id (moveValue φ₀ φ ρ m), ← h₂, ← Category.assoc, h₁, Category.id_comp]

omit H in
/-- The class of a diffeomorphism of standard surfaces is that of a mapping cylinder. -/
theorem exists_toClass_eq {A B : List ℕ} {x : standardSurface φ₀ A ⟶ standardSurface φ₀ B}
    (hx : diffeoClasses 2 x) :
    ∃ q : CollarDiffeo (standardBordism φ₀ A) (standardBordism φ₀ B),
      toClass x = Class.ofDiffeo q := by
  obtain ⟨f, hf, rfl⟩ := hx
  exact ⟨_, toClass_ofDiffeo f hf⟩

/-- The value of the class of a diffeomorphism between standard surfaces. -/
def map {A B : List ℕ} (x : standardSurface φ₀ A ⟶ standardSurface φ₀ B)
    (hx : diffeoClasses 2 x) : φ.sentence (closedStandard A) ⟶ φ.sentence (closedStandard B) :=
  moveValue φ₀ φ ρ
    (exists_move φ₀ φ ρ H.surjective H.isLift H.isOfType (exists_toClass_eq hx).choose).choose

/-- The value is that of a datum lifting the class. -/
theorem isLifted_map {A B : List ℕ} {x : standardSurface φ₀ A ⟶ standardSurface φ₀ B}
    (hx : diffeoClasses 2 x) :
    ∃ q, toClass x = Class.ofDiffeo q ∧
      IsLifted φ₀ φ (closedStandard A) (closedStandard B) (map H x hx) q :=
  ⟨_, (exists_toClass_eq hx).choose_spec,
    (exists_move φ₀ φ ρ H.surjective H.isLift H.isOfType
      (exists_toClass_eq hx).choose).choose_spec⟩

/-- A datum lifting the class of a diffeomorphism names its value. -/
theorem map_eq_of_isLifted {A B : List ℕ} {x : standardSurface φ₀ A ⟶ standardSurface φ₀ B}
    (hx : diffeoClasses 2 x) {m : Move (componentMod φ₀) A B} {q}
    (hm : IsLifted φ₀ φ (closedStandard A) (closedStandard B) (moveValue φ₀ φ ρ m) q)
    (hq : toClass x = Class.ofDiffeo q) : map H x hx = moveValue φ₀ φ ρ m :=
  moveValue_eq H (exists_move φ₀ φ ρ H.surjective H.isLift H.isOfType
      (exists_toClass_eq hx).choose).choose_spec hm
    ((exists_toClass_eq hx).choose_spec.symm.trans hq)

/-- The value of an identity is the identity. -/
theorem map_id (A : List ℕ) :
    map H (𝟙 (standardSurface φ₀ A)) ((diffeoClasses 2).id_mem _) = 𝟙 _ := by
  refine (map_eq_of_isLifted H _ (m := Move.id A) (q := CollarDiffeo.refl _) ?_ ?_).trans
    (moveValue_id A)
  · rw [moveValue_id]
    exact IsLifted.refl _
  · exact (congrArg toClass (Hom.ofDiffeo_refl _).symm).trans ((toClass_ofDiffeo _ _).trans
      (congrArg Class.ofDiffeo (CollarDiffeo.ext fun z => (surfaceEquiv _).symm_apply_apply z)))

/-- The values compose. -/
theorem map_comp {A B C : List ℕ} {x : standardSurface φ₀ A ⟶ standardSurface φ₀ B}
    {y : standardSurface φ₀ B ⟶ standardSurface φ₀ C} (hx : diffeoClasses 2 x)
    (hy : diffeoClasses 2 y) :
    map H (x ≫ y) ((diffeoClasses 2).comp_mem x y hx hy) = map H x hx ≫ map H y hy := by
  obtain ⟨q, hq, hl⟩ := isLifted_map H hx
  obtain ⟨q', hq', hl'⟩ := isLifted_map H hy
  refine (map_eq_of_isLifted H _ (q := q.trans q') ?_ ?_).trans (moveValue_comp _ _)
  · rw [moveValue_comp]
    exact hl.comp hl'
  · exact (toClass_comp x y).trans
      ((congrArg₂ Class.vcomp hq hq').trans (Class.vcomp_ofDiffeo q q'))

end BordismPresentation.StandardAction
