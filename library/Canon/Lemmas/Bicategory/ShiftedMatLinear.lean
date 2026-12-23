/-
Scalars on the formal direct sums of shifted 1-morphisms of a graded linear bicategory.
-/
import Canon.Lemmas.Bicategory.LocalMatLinear
import Canon.Lemmas.Bicategory.ShiftedLinear

/-!
# Whiskering and scalars for shifted 1-morphisms and their formal direct sums

Let `B` be a graded bicategory whose categories of 1-morphisms are `k`-linear, whose homogeneous
parts are closed under the multiplication by scalars and whose whiskering commutes with scalars.

* `Shifted.whiskerLeft_smul`, `Shifted.smul_whiskerRight`: whiskering in the bicategory
  `Shifted B` of shifted 1-morphisms commutes with scalars.
* `Shifted.localMat_whiskerLeft_smul_add`, `Shifted.localMat_smul_add_whiskerRight`: whiskering
  in the additive completion `LocalMat` of `Shifted B` is `k`-linear.
-/

universe w v u uk

namespace CategoryTheory.Bicategory.Shifted

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {k : Type uk} [CommRing k] [∀ a b : B, Linear k (a ⟶ b)]
  (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
    x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)

include hdeg in
/-- Whiskering on the left in `Shifted B` commutes with scalars when it does in `B`. -/
theorem whiskerLeft_smul
    (hl : ∀ {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η : g ⟶ g'),
      f ◁ (r • η) = r • f ◁ η)
    {a b c : Shifted B} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η : g ⟶ g') :
    letI := homLinear hdeg
    f ◁ (r • η) = r • f ◁ η :=
  Subtype.ext (hl f.1 r η.1)

include hdeg in
/-- Whiskering on the right in `Shifted B` commutes with scalars when it does in `B`. -/
theorem smul_whiskerRight
    (hr : ∀ {a b c : B} {f f' : a ⟶ b} (r : k) (η : f ⟶ f') (g : b ⟶ c),
      (r • η) ▷ g = r • η ▷ g)
    {a b c : Shifted B} {f f' : a ⟶ b} (r : k) (η : f ⟶ f') (g : b ⟶ c) :
    letI := homLinear hdeg
    (r • η) ▷ g = r • η ▷ g :=
  Subtype.ext (hr r η.1 g.1)

/-- Whiskering in `Shifted B` is additive, in the form that the additive completion asks for. -/
theorem whiskeringAdditive : WhiskeringAdditive (Shifted B) :=
  WhiskeringAdditive.of_locallyPreadditive

attribute [local instance] whiskeringAdditive LocalMat.homLinear

include hdeg in
/-- Whiskering on the left in the additive completion of `Shifted B` is `k`-linear when
whiskering on the left in `B` commutes with scalars. -/
theorem localMat_whiskerLeft_smul_add
    (hl : ∀ {a b c : B} (f : a ⟶ b) {g g' : b ⟶ c} (r : k) (η : g ⟶ g'),
      f ◁ (r • η) = r • f ◁ η)
    {a b c : LocalMatObj (Shifted B)} (F : a ⟶ b) {G G' : b ⟶ c} (r : k) (ψ ψ' : G ⟶ G') :
    letI := homLinear hdeg
    F ◁ (r • ψ + ψ') = r • F ◁ ψ + F ◁ ψ' := by
  let := homLinear hdeg
  rw [LocalMat.whiskerLeft_add, LocalMat.whiskerLeft_smul (whiskerLeft_smul hdeg hl)]

include hdeg in
/-- Whiskering on the right in the additive completion of `Shifted B` is `k`-linear when
whiskering on the right in `B` commutes with scalars. -/
theorem localMat_smul_add_whiskerRight
    (hr : ∀ {a b c : B} {f f' : a ⟶ b} (r : k) (η : f ⟶ f') (g : b ⟶ c),
      (r • η) ▷ g = r • η ▷ g)
    {a b c : LocalMatObj (Shifted B)} {F F' : a ⟶ b} (r : k) (φ φ' : F ⟶ F') (G : b ⟶ c) :
    letI := homLinear hdeg
    (r • φ + φ') ▷ G = r • φ ▷ G + φ' ▷ G := by
  let := homLinear hdeg
  rw [LocalMat.add_whiskerRight, LocalMat.smul_whiskerRight (smul_whiskerRight hdeg hr)]

end CategoryTheory.Bicategory.Shifted
