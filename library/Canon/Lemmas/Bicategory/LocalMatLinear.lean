/-
The additive completion of a linear bicategory is linear.
-/
import Canon.Bicategory.Preadditive
import Canon.CategoryTheory.Bicategory.Linear.Completion
import Canon.CategoryTheory.Preadditive.Graded

/-!
# Scalars on the additive completion of a bicategory

Let `B` be a bicategory whose categories of 1-morphisms are preadditive and whose whiskering is
additive. Its additive completion `LocalMat` has the formal finite direct sums of 1-morphisms of
`B` as 1-morphisms and the matrices of 2-morphisms of `B` as 2-morphisms.

* `WhiskeringAdditive.of_locallyPreadditive`: a locally preadditive bicategory has additive
  whiskering, so that its additive completion is defined.
* `LocalMat.whiskerLeft_add`, `LocalMat.add_whiskerRight`: whiskering in the additive completion
  is additive.
* `LocalMat.homLinear`: when the categories of 1-morphisms of `B` are `k`-linear, so are those
  of the additive completion: a scalar multiplies every entry of a matrix.
* `LocalMat.whiskerLeft_smul`, `LocalMat.smul_whiskerRight`: when whiskering in `B` commutes
  with scalars, so does whiskering in the additive completion.
-/

namespace CategoryTheory.Bicategory

universe w v u uk

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- A locally preadditive bicategory has additive whiskering. -/
theorem WhiskeringAdditive.of_locallyPreadditive [LocallyPreadditive B] :
    WhiskeringAdditive B :=
  ⟨LocallyPreadditive.whiskerLeft_add, LocallyPreadditive.add_whiskerRight⟩

namespace LocalMat

variable [WhiskeringAdditive B]

/-- Horizontal composition of 2-morphisms of `B` is additive in its second variable. -/
theorem hcomp₂_add {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ θ' : g ⟶ g') :
    hcomp₂ η (θ + θ') = hcomp₂ η θ + hcomp₂ η θ' := by
  simp only [hcomp₂, WhiskeringAdditive.whiskerLeft_add, Preadditive.comp_add]

/-- Horizontal composition of 2-morphisms of `B` is additive in its first variable. -/
theorem add_hcomp₂ {a b c : B} {f f' : a ⟶ b} {g g' : b ⟶ c} (η η' : f ⟶ f') (θ : g ⟶ g') :
    hcomp₂ (η + η') θ = hcomp₂ η θ + hcomp₂ η' θ := by
  simp only [hcomp₂, WhiskeringAdditive.add_whiskerRight, Preadditive.add_comp]

/-- Whiskering on the left in the additive completion is additive. -/
theorem whiskerLeft_add {a b c : LocalMatObj B} (F : a ⟶ b) {G G' : b ⟶ c} (ψ ψ' : G ⟶ G') :
    F ◁ (ψ + ψ') = F ◁ ψ + F ◁ ψ' := by
  exact Mat_.hom_ext _ _ fun x y => hcomp₂_add _ _ _

/-- Whiskering on the right in the additive completion is additive. -/
theorem add_whiskerRight {a b c : LocalMatObj B} {F F' : a ⟶ b} (φ φ' : F ⟶ F') (G : b ⟶ c) :
    (φ + φ') ▷ G = φ ▷ G + φ' ▷ G := by
  exact Mat_.hom_ext _ _ fun x y => add_hcomp₂ _ _ _

variable {k : Type uk} [CommRing k] [∀ a b : B, Linear k (a ⟶ b)]

/-- The categories of 1-morphisms of the additive completion of a bicategory with `k`-linear
categories of 1-morphisms are `k`-linear: a scalar multiplies every entry of a matrix. -/
@[instance_reducible]
def homLinear (a b : LocalMatObj B) : Linear k (a ⟶ b) :=
  inferInstanceAs (Linear k (Mat_ (as a ⟶ as b)))

attribute [local instance] homLinear

/-- The entries of a multiple of a matrix of 2-morphisms. -/
theorem smul_apply {a b : LocalMatObj B} {F G : a ⟶ b} (r : k) (φ : F ⟶ G) (i : F.ι) (j : G.ι) :
    (r • φ) i j = r • φ i j :=
  rfl

/-- When whiskering on the left in `B` commutes with scalars, so does whiskering on the left
in the additive completion. -/
theorem whiskerLeft_smul
    (hl : ∀ {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η : g ⟶ g'),
      f ◁ (r • η) = r • f ◁ η)
    {a b c : LocalMatObj B} (F : a ⟶ b) {G G' : b ⟶ c} (r : k) (ψ : G ⟶ G') :
    F ◁ (r • ψ) = r • F ◁ ψ := by
  refine Mat_.hom_ext _ _ fun x y => ?_
  change hcomp₂ ((𝟙 F : Mat_.Hom F F) x.1 y.1) (r • ψ x.2 y.2) =
    r • hcomp₂ ((𝟙 F : Mat_.Hom F F) x.1 y.1) (ψ x.2 y.2)
  simp only [hcomp₂, hl, Linear.comp_smul]

/-- When whiskering on the right in `B` commutes with scalars, so does whiskering on the right
in the additive completion. -/
theorem smul_whiskerRight
    (hr : ∀ {a b c : B} {f f' : a ⟶ b} (r : k) (η : f ⟶ f') (g : b ⟶ c),
      (r • η) ▷ g = r • η ▷ g)
    {a b c : LocalMatObj B} {F F' : a ⟶ b} (r : k) (φ : F ⟶ F') (G : b ⟶ c) :
    (r • φ) ▷ G = r • φ ▷ G := by
  refine Mat_.hom_ext _ _ fun x y => ?_
  change hcomp₂ (r • φ x.1 y.1) ((𝟙 G : Mat_.Hom G G) x.2 y.2) =
    r • hcomp₂ (φ x.1 y.1) ((𝟙 G : Mat_.Hom G G) x.2 y.2)
  simp only [hcomp₂, hr, Linear.smul_comp]

end LocalMat

end CategoryTheory.Bicategory
