/-
Cancelling a whiskering by a cup or by a cap in a symmetric monoidal bicategory.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.FreeSymmetric.Eval
import Canon.Lemmas.Bicategory.ZigzagCoherence

/-!
# Cancelling a whiskering by a cup or by a cap

Let `u : A ⟶ A ⊗ Y` and `e : B ⊗ A ⟶ 𝟙` be 1-cells of a symmetric monoidal bicategory, and let
`X`, `X'` be 2-cells between 1-cells `Y ⟶ Z`.  If `𝟙 ⊗ X` and `𝟙 ⊗ X'` agree after whiskering by
`u`, then `X` and `X'` agree after whiskering by the composite
`ℓ ∘ (e ⊗ 𝟙) ∘ a⁻¹ ∘ (𝟙 ⊗ u) : B ⊗ A ⟶ Y`
(`SymMonBicat.whiskerLeft_eq_of_whiskerLeft_tensor_eq`); when this composite is isomorphic to an
identity, `X = X'` (`eq_of_whiskerLeft_eq_of_iso`).  For `u` a cup on the first two of three
factors and `e` a cap, the composite is the zig-zag of `e` and the cup on the first of two
factors (`CoherenceQuotient.exists_isCoherence_capOverCup`).

The mirror image holds for `u : A ⟶ Y ⊗ A`, `e : A ⊗ B ⟶ 𝟙` and the 2-cells `X ⊗ 𝟙`, `X' ⊗ 𝟙`
(`SymMonBicat.whiskerLeft_eq_of_whiskerLeft_tensor_right_eq`,
`CoherenceQuotient.exists_isCoherence_cupUnderCap`).

Dually, let `e : B ⊗ Z ⟶ Z'` and `c : 𝟙 ⟶ A ⊗ B`.  If `𝟙 ⊗ X` and `𝟙 ⊗ X'` agree after whiskering
by `e` on the right, then `X` and `X'` agree after whiskering on the right by
`(𝟙 ⊗ e) ∘ a ∘ (c ⊗ 𝟙) ∘ ℓ⁻¹ : Z ⟶ A ⊗ Z'`
(`SymMonBicat.whiskerRight_eq_of_tensor_whiskerRight_eq`), which for `Z' = 𝟙`, followed by the
right unitor, is the second zig-zag of `e` and `c`.

The mirror image holds for `r : Z ⊗ A ⟶ Z'` and the 2-cells `X ⊗ 𝟙`, `X' ⊗ 𝟙`, with `c` put after
the strand of `Z` (`SymMonBicat.whiskerRight_eq_of_tensor_right_whiskerRight_eq`).

The file also shows that the value of a coherence paragraph in a symmetric monoidal bicategory
is invertible and does not depend on the values of the generating 2-morphisms.
-/

universe w v u u'

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory

section Whisker

variable {B : Type u} [Bicategory.{w, v} B] {a b c d : B}

/-- An equality of whiskered 2-cells is carried along a pair of invertible squares. -/
theorem whiskerLeft_eq_of_squares (f : a ⟶ b) {g g' k k' : b ⟶ c} (i : g ≅ k) (i' : g' ≅ k')
    {p p' : g ⟶ g'} {q q' : k ⟶ k'} (hp : p ≫ i'.hom = i.hom ≫ q)
    (hp' : p' ≫ i'.hom = i.hom ≫ q') (H : f ◁ p = f ◁ p') : f ◁ q = f ◁ q' := by
  have hq : q = i.inv ≫ p ≫ i'.hom := by rw [hp, Iso.inv_hom_id_assoc]
  have hq' : q' = i.inv ≫ p' ≫ i'.hom := by rw [hp', Iso.inv_hom_id_assoc]
  rw [hq, hq', whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp, whiskerLeft_comp, H]

/-- An equality of whiskered 2-cells may be whiskered on the right. -/
theorem whiskerLeft_whiskerRight_congr (f : a ⟶ b) {g g' : b ⟶ c} {p p' : g ⟶ g'} (r : c ⟶ d)
    (H : f ◁ p = f ◁ p') : f ◁ (p ▷ r) = f ◁ (p' ▷ r) := by
  have h := congrArg (fun t => (α_ f g r).inv ≫ t ▷ r ≫ (α_ f g' r).hom) H
  simpa using h

/-- Two successive left whiskerings are the left whiskering by the composite. -/
theorem comp_whiskerLeft_congr (f : a ⟶ b) (g : b ⟶ c) {k k' : c ⟶ d} {p p' : k ⟶ k'}
    (H : f ◁ (g ◁ p) = f ◁ (g ◁ p')) : (f ≫ g) ◁ p = (f ≫ g) ◁ p' := by
  rw [comp_whiskerLeft, comp_whiskerLeft, H]

/-- Left whiskering by a 1-cell isomorphic to an identity is faithful. -/
theorem eq_of_whiskerLeft_eq_of_iso {f : b ⟶ b} (ε : f ≅ 𝟙 b) {g g' : b ⟶ c} {p p' : g ⟶ g'}
    (H : f ◁ p = f ◁ p') : p = p' := by
  have key : ∀ q : g ⟶ g', 𝟙 b ◁ q = ε.inv ▷ g ≫ f ◁ q ≫ ε.hom ▷ g' := by
    intro q
    rw [whisker_exchange, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp]
  exact (whiskerLeft_iff _ _).1 (by rw [key p, key p', H])

/-- Right whiskering by a 1-cell with a right inverse up to isomorphism is faithful. -/
theorem eq_of_whiskerRight_eq_of_iso {r : c ⟶ d} {r' : d ⟶ c} (η : 𝟙 c ≅ r ≫ r') {g g' : b ⟶ c}
    {p p' : g ⟶ g'} (H : p ▷ r = p' ▷ r) : p = p' := by
  have key : ∀ q : g ⟶ g', q ▷ 𝟙 c =
      g ◁ η.hom ≫ (α_ g r r').inv ≫ (q ▷ r) ▷ r' ≫ (α_ g' r r').hom ≫ g' ◁ η.inv := by
    intro q
    have h := whisker_exchange q η.hom
    rw [whiskerRight_comp] at h
    rw [reassoc_of% h, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.comp_id]
  exact (whiskerRight_iff _ _).1 (by rw [key p, key p', H])

/-- Under a left whiskering, a right whiskering by a 1-cell with a right inverse up to
isomorphism may be removed. -/
theorem whiskerLeft_eq_of_whiskerLeft_whiskerRight_eq (f : a ⟶ b) {r : c ⟶ d} {r' : d ⟶ c}
    (η : 𝟙 c ≅ r ≫ r') {g g' : b ⟶ c} {p p' : g ⟶ g'} (H : f ◁ (p ▷ r) = f ◁ (p' ▷ r)) :
    f ◁ p = f ◁ p' := by
  refine eq_of_whiskerRight_eq_of_iso η ?_
  rw [whisker_assoc, whisker_assoc, H]

/-- Two pastings with the same invertible first part, which differ in a 2-cell `p`, `p'`
whiskered by `f` on the left and by `r` on the right among identities: if the pastings agree and
`r` has a right inverse up to isomorphism, then `p` and `p'` agree after whiskering by `f`. -/
theorem whiskerLeft_eq_of_pasting_eq {z z' : a ⟶ a} {y : a ⟶ d} (γ : z' ⟶ z) (hγ : IsIso γ)
    (f : a ⟶ b) {g g' : b ⟶ c} {r : c ⟶ d} {r' : d ⟶ c} (η : 𝟙 c ≅ r ≫ r')
    (ψ : z ≫ y ⟶ 𝟙 a ≫ f ≫ g ≫ r) (hψ : IsIso ψ) {p p' : g ⟶ g'}
    (H : ((γ ▷ y ≫ z ◁ 𝟙 y) ≫ ψ) ≫
        (𝟙 (𝟙 a) ▷ (f ≫ g ≫ r) ≫ 𝟙 a ◁ (𝟙 f ▷ (g ≫ r) ≫ f ◁ (p ▷ r ≫ g' ◁ 𝟙 r))) =
      ((γ ▷ y ≫ z ◁ 𝟙 y) ≫ ψ) ≫
        (𝟙 (𝟙 a) ▷ (f ≫ g ≫ r) ≫ 𝟙 a ◁ (𝟙 f ▷ (g ≫ r) ≫ f ◁ (p' ▷ r ≫ g' ◁ 𝟙 r)))) :
    f ◁ p = f ◁ p' := by
  have h := (cancel_epi _).1 H
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at h
  exact whiskerLeft_eq_of_whiskerLeft_whiskerRight_eq f η ((whiskerLeft_iff _ _).1 h)

/-- An equality of right whiskered 2-cells is carried along a pair of invertible squares. -/
theorem whiskerRight_eq_of_squares {g g' k k' : a ⟶ b} (i : g ≅ k) (i' : g' ≅ k')
    {p p' : g ⟶ g'} {q q' : k ⟶ k'} (r : b ⟶ c) (hp : p ≫ i'.hom = i.hom ≫ q)
    (hp' : p' ≫ i'.hom = i.hom ≫ q') (H : q ▷ r = q' ▷ r) : p ▷ r = p' ▷ r := by
  have hq : p = i.hom ≫ q ≫ i'.inv := by rw [← Category.assoc, ← hp, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  have hq' : p' = i.hom ≫ q' ≫ i'.inv := by rw [← Category.assoc, ← hp', Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  rw [hq, hq', comp_whiskerRight, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight, H]

/-- An equality of right whiskered 2-cells may be whiskered on the left. -/
theorem whiskerRight_whiskerLeft_congr (f : a ⟶ b) {g g' : b ⟶ c} {p p' : g ⟶ g'} (r : c ⟶ d)
    (H : p ▷ r = p' ▷ r) : (f ◁ p) ▷ r = (f ◁ p') ▷ r := by
  rw [whisker_assoc, whisker_assoc, H]

/-- Two successive right whiskerings are the right whiskering by the composite. -/
theorem whiskerRight_comp_congr {f f' : a ⟶ b} {p p' : f ⟶ f'} (g : b ⟶ c) (r : c ⟶ d)
    (H : (p ▷ g) ▷ r = (p' ▷ g) ▷ r) : p ▷ (g ≫ r) = p' ▷ (g ≫ r) := by
  rw [whiskerRight_comp, whiskerRight_comp, H]

/-- An equality of right whiskered 2-cells is carried along an isomorphism of the 1-cell. -/
theorem whiskerRight_congr_of_iso {f f' : a ⟶ b} {p p' : f ⟶ f'} {r r' : b ⟶ c} (i : r ≅ r')
    (H : p ▷ r = p' ▷ r) : p ▷ r' = p' ▷ r' := by
  have key : ∀ q : f ⟶ f', q ▷ r' = f ◁ i.inv ≫ q ▷ r ≫ f' ◁ i.hom := by
    intro q
    rw [← whisker_exchange, ← Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
      Category.id_comp]
  rw [key p, key p', H]

/-- Two pastings with the same invertible last part, which differ in a 2-cell `p`, `p'`
whiskered by `e` on the right: if the pastings agree, then `p` and `p'` agree after whiskering
by `e`. -/
theorem whiskerRight_eq_of_pasting_eq {g₀ g₁ g₂ g₃ : a ⟶ b} (e : b ⟶ c) {p p' : g₀ ⟶ g₁}
    (φ : g₁ ≫ e ⟶ g₂ ≫ e) (hφ : IsIso φ) (γ : g₂ ⟶ g₃) (hγ : IsIso γ)
    (H : ((p ▷ e ≫ g₁ ◁ 𝟙 e) ≫ φ) ≫ (γ ▷ e ≫ g₃ ◁ 𝟙 e) =
      ((p' ▷ e ≫ g₁ ◁ 𝟙 e) ≫ φ) ≫ (γ ▷ e ≫ g₃ ◁ 𝟙 e)) : p ▷ e = p' ▷ e := by
  have h := (cancel_mono _).1 H
  have h' := (cancel_mono _).1 h
  simpa only [whiskerLeft_id, Category.comp_id] using h'

/-- Two pastings with the same invertible last part, which differ in a 2-cell `p`, `p'`
whiskered by `f` on the left among identities: if the pastings agree, then `p` and `p'` agree
after whiskering by `f`. -/
theorem whiskerLeft_eq_of_pasting_eq' (f : a ⟶ b) {g g' : b ⟶ c} {p p' : g ⟶ g'} {z z' : a ⟶ a}
    {y : a ⟶ c} (φ : 𝟙 a ≫ f ≫ g' ⟶ z ≫ y) (hφ : IsIso φ) (γ : z ⟶ z') (hγ : IsIso γ)
    (H : ((𝟙 (𝟙 a) ▷ (f ≫ g) ≫ 𝟙 a ◁ (𝟙 f ▷ g ≫ f ◁ p)) ≫ φ) ≫ (γ ▷ y ≫ z' ◁ 𝟙 y) =
      ((𝟙 (𝟙 a) ▷ (f ≫ g) ≫ 𝟙 a ◁ (𝟙 f ▷ g ≫ f ◁ p')) ≫ φ) ≫ (γ ▷ y ≫ z' ◁ 𝟙 y)) :
    f ◁ p = f ◁ p' := by
  have h := (cancel_mono _).1 ((cancel_mono _).1 H)
  simp only [id_whiskerRight, Category.id_comp] at h
  exact (whiskerLeft_iff _ _).1 h

/-- Two pastings with the same invertible first part, which differ in a 2-cell `p`, `p'`
whiskered by `f` on the left: if the pastings agree, then `p` and `p'` agree after whiskering
by `f`. -/
theorem whiskerLeft_eq_of_pasting_eq_last (f : a ⟶ b) {g₀ g₁ g₂ g₃ : b ⟶ c} (γ : g₀ ⟶ g₁)
    (hγ : IsIso γ) (φ : f ≫ g₁ ⟶ f ≫ g₂) (hφ : IsIso φ) {p p' : g₂ ⟶ g₃}
    (H : ((𝟙 f ▷ g₀ ≫ f ◁ γ) ≫ φ) ≫ (𝟙 f ▷ g₂ ≫ f ◁ p) =
      ((𝟙 f ▷ g₀ ≫ f ◁ γ) ≫ φ) ≫ (𝟙 f ▷ g₂ ≫ f ◁ p')) : f ◁ p = f ◁ p' := by
  simp only [id_whiskerRight, Category.id_comp] at H
  exact (cancel_epi _).1 H

/-- Two pastings with the same invertible first part, which differ in a 2-cell `p`, `p'`
whiskered among identities by `r` and `u` on the right and by `f` on the left: if the pastings
agree and `f` has a left inverse up to isomorphism, then `p` and `p'` agree after whiskering by
`r ≫ u`. -/
theorem whiskerRight_eq_of_pasting_eq_cap {a b c d e : B} {z z' : e ⟶ e} (y : a ⟶ e)
    (γ : z ⟶ z') (hγ : IsIso γ) {f : a ⟶ b} {g g' : b ⟶ c} {r : c ⟶ d} {u : d ⟶ e}
    {f' : b ⟶ a} (ψ : y ≫ z' ⟶ ((f ≫ g ≫ r) ≫ u) ≫ 𝟙 e) (hψ : IsIso ψ) {p p' : g ⟶ g'}
    (H : ((𝟙 y ▷ z ≫ y ◁ γ) ≫ ψ) ≫ (((𝟙 f ▷ (g ≫ r) ≫ f ◁ (p ▷ r ≫ g' ◁ 𝟙 r)) ▷ u ≫
          (f ≫ g' ≫ r) ◁ 𝟙 u) ▷ 𝟙 e ≫ ((f ≫ g' ≫ r) ≫ u) ◁ 𝟙 (𝟙 e)) =
      ((𝟙 y ▷ z ≫ y ◁ γ) ≫ ψ) ≫ (((𝟙 f ▷ (g ≫ r) ≫ f ◁ (p' ▷ r ≫ g' ◁ 𝟙 r)) ▷ u ≫
          (f ≫ g' ≫ r) ◁ 𝟙 u) ▷ 𝟙 e ≫ ((f ≫ g' ≫ r) ≫ u) ◁ 𝟙 (𝟙 e)))
    (ε : f' ≫ f ≅ 𝟙 b) : p ▷ (r ≫ u) = p' ▷ (r ≫ u) := by
  have h := (cancel_epi _).1 H
  simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at h
  have h' := (whiskerRight_iff _ _).1 h
  rw [whisker_assoc, whisker_assoc] at h'
  have h'' := (cancel_mono _).1 ((cancel_epi _).1 h')
  exact whiskerRight_comp_congr r u
    (eq_of_whiskerLeft_eq_of_iso ε (comp_whiskerLeft_congr f' f (congrArg _ h'')))

/-- Two pastings with the same invertible last part, which differ in a 2-cell `p`, `p'`
whiskered among identities by `r` on the right: if the pastings agree, then `p` and `p'` agree
after whiskering by `r`. -/
theorem whiskerRight_eq_of_pasting_eq_cap' {a b c : B} {g g' : a ⟶ b} (r : b ⟶ c) {y : a ⟶ c}
    {z z' : c ⟶ c} (φ : (g' ≫ r) ≫ 𝟙 c ⟶ y ≫ z) (hφ : IsIso φ) (γ : z ⟶ z') (hγ : IsIso γ)
    {p p' : g ⟶ g'}
    (H : (((p ▷ r ≫ g' ◁ 𝟙 r) ▷ 𝟙 c ≫ (g' ≫ r) ◁ 𝟙 (𝟙 c)) ≫ φ) ≫ (𝟙 y ▷ z ≫ y ◁ γ) =
      (((p' ▷ r ≫ g' ◁ 𝟙 r) ▷ 𝟙 c ≫ (g' ≫ r) ◁ 𝟙 (𝟙 c)) ≫ φ) ≫ (𝟙 y ▷ z ≫ y ◁ γ)) :
    p ▷ r = p' ▷ r := by
  have h := (cancel_mono _).1 ((cancel_mono _).1 H)
  simp only [whiskerLeft_id, Category.comp_id] at h
  exact (whiskerRight_iff _ _).1 h

end Whisker

/-- The tensor product of two invertible 2-cells is invertible. -/
theorem isIso_tensorMap₂ {M : Type*} [Bicategory M] (T : M × M ⥤ᵖ M) {A B A' B' : M}
    {f g : A ⟶ B} {f' g' : A' ⟶ B'} (η : f ⟶ g) (η' : f' ⟶ g') [IsIso η] [IsIso η'] :
    IsIso (tensorMap₂ T η η') := by
  refine ⟨tensorMap₂ T (inv η) (inv η'), ?_, ?_⟩
  · show T.map₂ _ ≫ T.map₂ _ = _
    rw [← PrelaxFunctor.map₂_comp]
    refine Eq.trans (congrArg _ ?_) (T.map₂_id _)
    refine Prod.ext ?_ ?_
    · exact IsIso.hom_inv_id η
    · exact IsIso.hom_inv_id η'
  · show T.map₂ _ ≫ T.map₂ _ = _
    rw [← PrelaxFunctor.map₂_comp]
    refine Eq.trans (congrArg _ ?_) (T.map₂_id _)
    refine Prod.ext ?_ ?_
    · exact IsIso.inv_hom_id η
    · exact IsIso.inv_hom_id η'

namespace SymMonBicat

variable (N : SymMonBicat.{w, v, u})

section Cup

variable {A B Y Z : N.carrier}

/-- An equality of 2-cells whiskered by `u` may be tensored on the left with an object `B`. -/
theorem tensorHom_id_whiskerLeft_congr {A₀ : N.carrier} (u : A₀ ⟶ N.monoidal.tensorObj A Y)
    {g g' : N.monoidal.tensorObj A Y ⟶ N.monoidal.tensorObj A Z} {W W' : g ⟶ g'}
    (H : u ◁ W = u ◁ W') :
    N.monoidal.tensorHom (𝟙 B) u ◁ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 B)) W =
      N.monoidal.tensorHom (𝟙 B) u ◁ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 B)) W' := by
  have key : ∀ V : g ⟶ g',
      N.monoidal.tensorHom (𝟙 B) u ◁ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 B)) V =
        (N.monoidal.tensor.mapComp (𝟙 B ×ₘ u) (𝟙 B ×ₘ g)).inv ≫
          N.monoidal.tensor.map₂ ((𝟙 B ◁ 𝟙 (𝟙 B)) ×ₘ (u ◁ V)) ≫
          (N.monoidal.tensor.mapComp (𝟙 B ×ₘ u) (𝟙 B ×ₘ g')).hom := by
    intro V
    have h := N.monoidal.tensor.map₂_whisker_left (𝟙 B ×ₘ u)
      (show (𝟙 B ×ₘ g) ⟶ (𝟙 B ×ₘ g') from 𝟙 (𝟙 B) ×ₘ V)
    rw [show ((𝟙 B ◁ 𝟙 (𝟙 B)) ×ₘ (u ◁ V)) =
      (𝟙 B ×ₘ u) ◁ (show (𝟙 B ×ₘ g) ⟶ (𝟙 B ×ₘ g') from 𝟙 (𝟙 B) ×ₘ V) from rfl, h]
    simp
  rw [key W, key W', H]

/-- The naturality of the inverse associator with respect to a 2-cell in the third variable. -/
theorem assocInvNat_naturality {h h' : Y ⟶ Z} (X : h ⟶ h') :
    tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 B)) (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) X) ▷
          N.monoidal.assocInvApp B A Z ≫ (N.monoidal.assocInvNat (𝟙 B) (𝟙 A) h').hom =
      (N.monoidal.assocInvNat (𝟙 B) (𝟙 A) h).hom ≫
        N.monoidal.assocInvApp B A Y ◁
          tensorMap₂ N.monoidal.tensor (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 B)) (𝟙 (𝟙 A))) X :=
  N.monoidal.associator.inv.naturality_naturality
    (show ((𝟙 B ×ₘ 𝟙 A) ×ₘ h : ((B, A), Y) ⟶ ((B, A), Z)) ⟶ ((𝟙 B ×ₘ 𝟙 A) ×ₘ h') from
      (𝟙 (𝟙 B) ×ₘ 𝟙 (𝟙 A)) ×ₘ X)

/-- The naturality of the left unitor with respect to a 2-cell. -/
theorem lNat_naturality {h h' : Y ⟶ Z} (X : h ⟶ h') :
    tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 N.monoidal.tensorUnit.unit)) X ▷
          N.monoidal.tensorUnit.lApp Z ≫ (N.monoidal.tensorUnit.lNat h').hom =
      (N.monoidal.tensorUnit.lNat h).hom ≫ N.monoidal.tensorUnit.lApp Y ◁ X :=
  N.monoidal.tensorUnit.leftUnitor.hom.naturality_naturality X

/-- The invertible square `(𝟙 ⊗ 𝟙) ≫ e ≅ e ≫ 𝟙` of a 1-cell `e` out of a tensor product. -/
def tensorIdSquare (e : N.monoidal.tensorObj B A ⟶ N.monoidal.tensorUnit.unit) :
    N.monoidal.tensorHom (𝟙 B) (𝟙 A) ≫ e ≅ e ≫ 𝟙 _ :=
  whiskerRightIso (N.monoidal.tensorIdIso B A) e ≪≫ λ_ e ≪≫ (ρ_ e).symm

/-- The interchange of `e` on the first two of three factors with a 1-cell on the third factor
is natural with respect to a 2-cell on the third factor. -/
theorem tensorNat_tensorIdSquare_naturality
    (e : N.monoidal.tensorObj B A ⟶ N.monoidal.tensorUnit.unit) {h h' : Y ⟶ Z} (X : h ⟶ h') :
    tensorMap₂ N.monoidal.tensor (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 B)) (𝟙 (𝟙 A))) X ▷
          N.monoidal.tensorHom e (𝟙 Z) ≫
        (N.monoidal.tensorNat (N.tensorIdSquare e) (idNat h')).hom =
      (N.monoidal.tensorNat (N.tensorIdSquare e) (idNat h)).hom ≫
        N.monoidal.tensorHom e (𝟙 Y) ◁
          tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 N.monoidal.tensorUnit.unit)) X := by
  let qh : ((N.monoidal.tensorObj B A, Y) : N.carrier × N.carrier) ⟶
      (N.monoidal.tensorObj B A, Z) := N.monoidal.tensorHom (𝟙 B) (𝟙 A) ×ₘ h
  let qh' : ((N.monoidal.tensorObj B A, Y) : N.carrier × N.carrier) ⟶
      (N.monoidal.tensorObj B A, Z) := N.monoidal.tensorHom (𝟙 B) (𝟙 A) ×ₘ h'
  let ez : ((N.monoidal.tensorObj B A, Z) : N.carrier × N.carrier) ⟶
      (N.monoidal.tensorUnit.unit, Z) := e ×ₘ 𝟙 Z
  let ey : ((N.monoidal.tensorObj B A, Y) : N.carrier × N.carrier) ⟶
      (N.monoidal.tensorUnit.unit, Y) := e ×ₘ 𝟙 Y
  let ih : ((N.monoidal.tensorUnit.unit, Y) : N.carrier × N.carrier) ⟶
      (N.monoidal.tensorUnit.unit, Z) := 𝟙 _ ×ₘ h
  let ih' : ((N.monoidal.tensorUnit.unit, Y) : N.carrier × N.carrier) ⟶
      (N.monoidal.tensorUnit.unit, Z) := 𝟙 _ ×ₘ h'
  let SX : qh ⟶ qh' := tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 B)) (𝟙 (𝟙 A)) ×ₘ X
  let IX : ih ⟶ ih' := 𝟙 (𝟙 _) ×ₘ X
  let σh : qh ≫ ez ⟶ ey ≫ ih := (N.tensorIdSquare e).hom ×ₘ (idNat h).hom
  let σh' : qh' ≫ ez ⟶ ey ≫ ih' := (N.tensorIdSquare e).hom ×ₘ (idNat h').hom
  have hS : tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 B)) (𝟙 (𝟙 A)) = 𝟙 _ :=
    N.monoidal.tensor.map₂_id _
  have key : SX ▷ ez ≫ σh' = σh ≫ ey ◁ IX := by
    refine Prod.ext ?_ ?_
    · show tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 B)) (𝟙 (𝟙 A)) ▷ e ≫ (N.tensorIdSquare e).hom =
        (N.tensorIdSquare e).hom ≫ e ◁ 𝟙 (𝟙 _)
      rw [hS]
      simp
    · show X ▷ 𝟙 Z ≫ (idNat h').hom = (idNat h).hom ≫ 𝟙 Y ◁ X
      simp [idNat]
  have hr := N.monoidal.tensor.map₂_whisker_right SX ez
  have hl := N.monoidal.tensor.map₂_whisker_left ey IX
  have e₁ := (Iso.inv_comp_eq _).2
    ((Iso.comp_inv_eq _).1 (by simpa only [Category.assoc] using hr.symm)).symm
  have e₂ := (Iso.inv_comp_eq _).2
    ((Iso.comp_inv_eq _).1 (by simpa only [Category.assoc] using hl.symm)).symm
  have key' := congrArg (fun t => N.monoidal.tensor.map₂ t) key
  simp only [PrelaxFunctor.map₂_comp] at key'
  show N.monoidal.tensor.map₂ SX ▷ N.monoidal.tensor.map ez ≫ _ =
    _ ≫ N.monoidal.tensor.map ey ◁ N.monoidal.tensor.map₂ IX
  rw [← e₁, ← e₂]
  simp only [TensorAssociator.tensorNat, tensorator, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    TensorAssociator.tensorHomIso, Category.assoc]
  have c₁ : (N.monoidal.tensor.mapComp qh' ez).hom ≫
      (N.monoidal.tensor.mapComp (N.monoidal.tensorHom (𝟙 B) (𝟙 A) ×ₘ h') (e ×ₘ 𝟙 Z)).inv =
        𝟙 _ :=
    Iso.hom_inv_id _
  have c₂ : (N.monoidal.tensor.mapComp (e ×ₘ 𝟙 Y) (𝟙 N.monoidal.tensorUnit.unit ×ₘ h)).hom ≫
      (N.monoidal.tensor.mapComp ey ih).inv = 𝟙 _ := Iso.hom_inv_id _
  rw [reassoc_of% c₁, reassoc_of% c₂]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) key'

/-- Cancelling a whiskering by a cup: if the 2-cells `𝟙 ⊗ X` and `𝟙 ⊗ X'` on `A ⊗ Y` agree
after whiskering by `u : A₀ ⟶ A ⊗ Y`, then `X` and `X'` agree after whiskering by
`ℓ ∘ (e ⊗ 𝟙) ∘ a⁻¹ ∘ (𝟙 ⊗ u) : B ⊗ A₀ ⟶ Y`, for every 1-cell `e : B ⊗ A ⟶ 𝟙`. -/
theorem whiskerLeft_eq_of_whiskerLeft_tensor_eq {A₀ : N.carrier}
    (u : A₀ ⟶ N.monoidal.tensorObj A Y)
    (e : N.monoidal.tensorObj B A ⟶ N.monoidal.tensorUnit.unit) {h h' : Y ⟶ Z} {X X' : h ⟶ h'}
    (H : u ◁ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) X =
      u ◁ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) X') :
    (((N.monoidal.tensorHom (𝟙 B) u ≫ N.monoidal.assocInvApp B A Y) ≫
        N.monoidal.tensorHom e (𝟙 Y)) ≫ N.monoidal.tensorUnit.lApp Y) ◁ X =
      (((N.monoidal.tensorHom (𝟙 B) u ≫ N.monoidal.assocInvApp B A Y) ≫
        N.monoidal.tensorHom e (𝟙 Y)) ≫ N.monoidal.tensorUnit.lApp Y) ◁ X' := by
  have s₁ := N.tensorHom_id_whiskerLeft_congr (B := B) u H
  have s₂ := whiskerLeft_whiskerRight_congr _ (N.monoidal.assocInvApp B A Z) s₁
  have s₃ := whiskerLeft_eq_of_squares _ (N.monoidal.assocInvNat (𝟙 B) (𝟙 A) h)
    (N.monoidal.assocInvNat (𝟙 B) (𝟙 A) h') (N.assocInvNat_naturality X)
    (N.assocInvNat_naturality X') s₂
  have s₄ := comp_whiskerLeft_congr _ _ s₃
  have s₅ := whiskerLeft_whiskerRight_congr _ (N.monoidal.tensorHom e (𝟙 Z)) s₄
  have s₆ := whiskerLeft_eq_of_squares _ (N.monoidal.tensorNat (N.tensorIdSquare e) (idNat h))
    (N.monoidal.tensorNat (N.tensorIdSquare e) (idNat h'))
    (N.tensorNat_tensorIdSquare_naturality e X) (N.tensorNat_tensorIdSquare_naturality e X') s₅
  have s₇ := comp_whiskerLeft_congr _ _ s₆
  have s₈ := whiskerLeft_whiskerRight_congr _ (N.monoidal.tensorUnit.lApp Z) s₇
  have s₉ := whiskerLeft_eq_of_squares _ (N.monoidal.tensorUnit.lNat h)
    (N.monoidal.tensorUnit.lNat h') (N.lNat_naturality X) (N.lNat_naturality X') s₈
  exact comp_whiskerLeft_congr _ _ s₉

end Cup

section CupLast

variable {A B Y Z : N.carrier}

/-- An equality of 2-cells whiskered by `u` may be tensored on the right with an object `B`. -/
theorem tensorHom_id_right_whiskerLeft_congr (u : A ⟶ N.monoidal.tensorObj Y A)
    {g g' : N.monoidal.tensorObj Y A ⟶ N.monoidal.tensorObj Z A} {W W' : g ⟶ g'}
    (H : u ◁ W = u ◁ W') :
    N.monoidal.tensorHom u (𝟙 B) ◁ tensorMap₂ N.monoidal.tensor W (𝟙 (𝟙 B)) =
      N.monoidal.tensorHom u (𝟙 B) ◁ tensorMap₂ N.monoidal.tensor W' (𝟙 (𝟙 B)) := by
  have key : ∀ V : g ⟶ g',
      N.monoidal.tensorHom u (𝟙 B) ◁ tensorMap₂ N.monoidal.tensor V (𝟙 (𝟙 B)) =
        (N.monoidal.tensor.mapComp (u ×ₘ 𝟙 B) (g ×ₘ 𝟙 B)).inv ≫
          N.monoidal.tensor.map₂ ((u ◁ V) ×ₘ (𝟙 B ◁ 𝟙 (𝟙 B))) ≫
          (N.monoidal.tensor.mapComp (u ×ₘ 𝟙 B) (g' ×ₘ 𝟙 B)).hom := by
    intro V
    have h := N.monoidal.tensor.map₂_whisker_left (u ×ₘ 𝟙 B)
      (show (g ×ₘ 𝟙 B) ⟶ (g' ×ₘ 𝟙 B) from V ×ₘ 𝟙 (𝟙 B))
    rw [show ((u ◁ V) ×ₘ (𝟙 B ◁ 𝟙 (𝟙 B))) =
      (u ×ₘ 𝟙 B) ◁ (show (g ×ₘ 𝟙 B) ⟶ (g' ×ₘ 𝟙 B) from V ×ₘ 𝟙 (𝟙 B)) from rfl, h]
    simp
  rw [key W, key W', H]

/-- The naturality of the associator with respect to a 2-cell in the first variable. -/
theorem assocNat_naturality_left {h h' : Y ⟶ Z} (X : h ⟶ h') :
    tensorMap₂ N.monoidal.tensor (tensorMap₂ N.monoidal.tensor X (𝟙 (𝟙 A))) (𝟙 (𝟙 B)) ▷
          N.monoidal.assocApp Z A B ≫ (N.monoidal.assocNat h' (𝟙 A) (𝟙 B)).hom =
      (N.monoidal.assocNat h (𝟙 A) (𝟙 B)).hom ≫
        N.monoidal.assocApp Y A B ◁
          tensorMap₂ N.monoidal.tensor X (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 (𝟙 B))) :=
  N.monoidal.associator.hom.naturality_naturality
    (show ((h ×ₘ 𝟙 A) ×ₘ 𝟙 B : ((Y, A), B) ⟶ ((Z, A), B)) ⟶ ((h' ×ₘ 𝟙 A) ×ₘ 𝟙 B) from
      (X ×ₘ 𝟙 (𝟙 A)) ×ₘ 𝟙 (𝟙 B))

/-- The naturality of the right unitor with respect to a 2-cell. -/
theorem rNat_naturality {h h' : Y ⟶ Z} (X : h ⟶ h') :
    tensorMap₂ N.monoidal.tensor X (𝟙 (𝟙 N.monoidal.tensorUnit.unit)) ▷
          N.monoidal.tensorUnit.rApp Z ≫ (N.monoidal.tensorUnit.rNat h').hom =
      (N.monoidal.tensorUnit.rNat h).hom ≫ N.monoidal.tensorUnit.rApp Y ◁ X :=
  N.monoidal.tensorUnit.rightUnitor.hom.naturality_naturality X

/-- The interchange of `e` on the last two of three factors with a 1-cell on the first factor
is natural with respect to a 2-cell on the first factor. -/
theorem tensorNat_idNat_tensorIdSquare_naturality
    (e : N.monoidal.tensorObj A B ⟶ N.monoidal.tensorUnit.unit) {h h' : Y ⟶ Z} (X : h ⟶ h') :
    tensorMap₂ N.monoidal.tensor X (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 (𝟙 B))) ▷
          N.monoidal.tensorHom (𝟙 Z) e ≫
        (N.monoidal.tensorNat (idNat h') (N.tensorIdSquare e)).hom =
      (N.monoidal.tensorNat (idNat h) (N.tensorIdSquare e)).hom ≫
        N.monoidal.tensorHom (𝟙 Y) e ◁
          tensorMap₂ N.monoidal.tensor X (𝟙 (𝟙 N.monoidal.tensorUnit.unit)) := by
  let qh : ((Y, N.monoidal.tensorObj A B) : N.carrier × N.carrier) ⟶
      (Z, N.monoidal.tensorObj A B) := h ×ₘ N.monoidal.tensorHom (𝟙 A) (𝟙 B)
  let qh' : ((Y, N.monoidal.tensorObj A B) : N.carrier × N.carrier) ⟶
      (Z, N.monoidal.tensorObj A B) := h' ×ₘ N.monoidal.tensorHom (𝟙 A) (𝟙 B)
  let ez : ((Z, N.monoidal.tensorObj A B) : N.carrier × N.carrier) ⟶
      (Z, N.monoidal.tensorUnit.unit) := 𝟙 Z ×ₘ e
  let ey : ((Y, N.monoidal.tensorObj A B) : N.carrier × N.carrier) ⟶
      (Y, N.monoidal.tensorUnit.unit) := 𝟙 Y ×ₘ e
  let ih : ((Y, N.monoidal.tensorUnit.unit) : N.carrier × N.carrier) ⟶
      (Z, N.monoidal.tensorUnit.unit) := h ×ₘ 𝟙 _
  let ih' : ((Y, N.monoidal.tensorUnit.unit) : N.carrier × N.carrier) ⟶
      (Z, N.monoidal.tensorUnit.unit) := h' ×ₘ 𝟙 _
  let SX : qh ⟶ qh' := X ×ₘ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 (𝟙 B))
  let IX : ih ⟶ ih' := X ×ₘ 𝟙 (𝟙 _)
  let σh : qh ≫ ez ⟶ ey ≫ ih := (idNat h).hom ×ₘ (N.tensorIdSquare e).hom
  let σh' : qh' ≫ ez ⟶ ey ≫ ih' := (idNat h').hom ×ₘ (N.tensorIdSquare e).hom
  have hS : tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 (𝟙 B)) = 𝟙 _ :=
    N.monoidal.tensor.map₂_id _
  have key : SX ▷ ez ≫ σh' = σh ≫ ey ◁ IX := by
    refine Prod.ext ?_ ?_
    · show X ▷ 𝟙 Z ≫ (idNat h').hom = (idNat h).hom ≫ 𝟙 Y ◁ X
      simp [idNat]
    · show tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 (𝟙 B)) ▷ e ≫ (N.tensorIdSquare e).hom =
        (N.tensorIdSquare e).hom ≫ e ◁ 𝟙 (𝟙 _)
      rw [hS]
      simp
  have hr := N.monoidal.tensor.map₂_whisker_right SX ez
  have hl := N.monoidal.tensor.map₂_whisker_left ey IX
  have e₁ := (Iso.inv_comp_eq _).2
    ((Iso.comp_inv_eq _).1 (by simpa only [Category.assoc] using hr.symm)).symm
  have e₂ := (Iso.inv_comp_eq _).2
    ((Iso.comp_inv_eq _).1 (by simpa only [Category.assoc] using hl.symm)).symm
  have key' := congrArg (fun t => N.monoidal.tensor.map₂ t) key
  simp only [PrelaxFunctor.map₂_comp] at key'
  show N.monoidal.tensor.map₂ SX ▷ N.monoidal.tensor.map ez ≫ _ =
    _ ≫ N.monoidal.tensor.map ey ◁ N.monoidal.tensor.map₂ IX
  rw [← e₁, ← e₂]
  simp only [TensorAssociator.tensorNat, tensorator, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    TensorAssociator.tensorHomIso, Category.assoc]
  have c₁ : (N.monoidal.tensor.mapComp qh' ez).hom ≫
      (N.monoidal.tensor.mapComp (h' ×ₘ N.monoidal.tensorHom (𝟙 A) (𝟙 B)) (𝟙 Z ×ₘ e)).inv =
        𝟙 _ :=
    Iso.hom_inv_id _
  have c₂ : (N.monoidal.tensor.mapComp (𝟙 Y ×ₘ e) (h ×ₘ 𝟙 N.monoidal.tensorUnit.unit)).hom ≫
      (N.monoidal.tensor.mapComp ey ih).inv = 𝟙 _ := Iso.hom_inv_id _
  rw [reassoc_of% c₁, reassoc_of% c₂]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) key'

/-- Cancelling a whiskering by a cup, on the other side: if the 2-cells `X ⊗ 𝟙` and `X' ⊗ 𝟙` on
`Y ⊗ A` agree after whiskering by `u : A ⟶ Y ⊗ A`, then `X` and `X'` agree after whiskering by
`r ∘ (𝟙 ⊗ e) ∘ a ∘ (u ⊗ 𝟙) : A ⊗ B ⟶ Y`, for every 1-cell `e : A ⊗ B ⟶ 𝟙`. -/
theorem whiskerLeft_eq_of_whiskerLeft_tensor_right_eq (u : A ⟶ N.monoidal.tensorObj Y A)
    (e : N.monoidal.tensorObj A B ⟶ N.monoidal.tensorUnit.unit) {h h' : Y ⟶ Z} {X X' : h ⟶ h'}
    (H : u ◁ tensorMap₂ N.monoidal.tensor X (𝟙 (𝟙 A)) =
      u ◁ tensorMap₂ N.monoidal.tensor X' (𝟙 (𝟙 A))) :
    (((N.monoidal.tensorHom u (𝟙 B) ≫ N.monoidal.assocApp Y A B) ≫
        N.monoidal.tensorHom (𝟙 Y) e) ≫ N.monoidal.tensorUnit.rApp Y) ◁ X =
      (((N.monoidal.tensorHom u (𝟙 B) ≫ N.monoidal.assocApp Y A B) ≫
        N.monoidal.tensorHom (𝟙 Y) e) ≫ N.monoidal.tensorUnit.rApp Y) ◁ X' := by
  have s₁ := N.tensorHom_id_right_whiskerLeft_congr (B := B) u H
  have s₂ := whiskerLeft_whiskerRight_congr _ (N.monoidal.assocApp Z A B) s₁
  have s₃ := whiskerLeft_eq_of_squares _ (N.monoidal.assocNat h (𝟙 A) (𝟙 B))
    (N.monoidal.assocNat h' (𝟙 A) (𝟙 B)) (N.assocNat_naturality_left X)
    (N.assocNat_naturality_left X') s₂
  have s₄ := comp_whiskerLeft_congr _ _ s₃
  have s₅ := whiskerLeft_whiskerRight_congr _ (N.monoidal.tensorHom (𝟙 Z) e) s₄
  have s₆ := whiskerLeft_eq_of_squares _ (N.monoidal.tensorNat (idNat h) (N.tensorIdSquare e))
    (N.monoidal.tensorNat (idNat h') (N.tensorIdSquare e))
    (N.tensorNat_idNat_tensorIdSquare_naturality e X)
    (N.tensorNat_idNat_tensorIdSquare_naturality e X') s₅
  have s₇ := comp_whiskerLeft_congr _ _ s₆
  have s₈ := whiskerLeft_whiskerRight_congr _ (N.monoidal.tensorUnit.rApp Z) s₇
  have s₉ := whiskerLeft_eq_of_squares _ (N.monoidal.tensorUnit.rNat h)
    (N.monoidal.tensorUnit.rNat h') (N.rNat_naturality X) (N.rNat_naturality X') s₈
  exact comp_whiskerLeft_congr _ _ s₉

end CupLast

section Cap

variable {A B Y Z : N.carrier}

/-- An equality of 2-cells whiskered on the right by `r` may be tensored on the left with an
object `A`. -/
theorem tensorHom_id_whiskerRight_congr {g g' : Y ⟶ Z} {W W' : g ⟶ g'} {Z' : N.carrier}
    (r : Z ⟶ Z') (H : W ▷ r = W' ▷ r) :
    tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) W ▷ N.monoidal.tensorHom (𝟙 A) r =
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) W' ▷ N.monoidal.tensorHom (𝟙 A) r := by
  have key : ∀ V : g ⟶ g',
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) V ▷ N.monoidal.tensorHom (𝟙 A) r =
        (N.monoidal.tensor.mapComp (𝟙 A ×ₘ g) (𝟙 A ×ₘ r)).inv ≫
          N.monoidal.tensor.map₂ ((𝟙 (𝟙 A) ▷ 𝟙 A) ×ₘ (V ▷ r)) ≫
          (N.monoidal.tensor.mapComp (𝟙 A ×ₘ g') (𝟙 A ×ₘ r)).hom := by
    intro V
    have h := N.monoidal.tensor.map₂_whisker_right
      (show (𝟙 A ×ₘ g) ⟶ (𝟙 A ×ₘ g') from 𝟙 (𝟙 A) ×ₘ V) (𝟙 A ×ₘ r)
    rw [show ((𝟙 (𝟙 A) ▷ 𝟙 A) ×ₘ (V ▷ r)) =
      (show (𝟙 A ×ₘ g) ⟶ (𝟙 A ×ₘ g') from 𝟙 (𝟙 A) ×ₘ V) ▷ (𝟙 A ×ₘ r) from rfl, h]
    simp
  rw [key W, key W', H]

/-- The naturality of the associator with respect to a 2-cell in the third variable. -/
theorem assocNat_naturality {h h' : Y ⟶ Z} (X : h ⟶ h') :
    tensorMap₂ N.monoidal.tensor (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 (𝟙 B))) X ▷
          N.monoidal.assocApp A B Z ≫ (N.monoidal.assocNat (𝟙 A) (𝟙 B) h').hom =
      (N.monoidal.assocNat (𝟙 A) (𝟙 B) h).hom ≫
        N.monoidal.assocApp A B Y ◁
          tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 B)) X) :=
  N.monoidal.associator.hom.naturality_naturality
    (show ((𝟙 A ×ₘ 𝟙 B) ×ₘ h : ((A, B), Y) ⟶ ((A, B), Z)) ⟶ ((𝟙 A ×ₘ 𝟙 B) ×ₘ h') from
      (𝟙 (𝟙 A) ×ₘ 𝟙 (𝟙 B)) ×ₘ X)

/-- The naturality of the inverse of the left unitor with respect to a 2-cell. -/
theorem lInvNat_naturality {h h' : Y ⟶ Z} (X : h ⟶ h') :
    X ▷ N.monoidal.tensorUnit.leftUnitor.inv.app Z ≫
        (N.monoidal.tensorUnit.leftUnitor.inv.naturality h').hom =
      (N.monoidal.tensorUnit.leftUnitor.inv.naturality h).hom ≫
        N.monoidal.tensorUnit.leftUnitor.inv.app Y ◁
          tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 N.monoidal.tensorUnit.unit)) X :=
  N.monoidal.tensorUnit.leftUnitor.inv.naturality_naturality X

/-- The invertible square `𝟙 ≫ c ≅ c ≫ (𝟙 ⊗ 𝟙)` of a 1-cell `c` into a tensor product. -/
def idTensorSquare (c : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorObj A B) :
    𝟙 _ ≫ c ≅ c ≫ N.monoidal.tensorHom (𝟙 A) (𝟙 B) :=
  λ_ c ≪≫ (ρ_ c).symm ≪≫ whiskerLeftIso c (N.monoidal.tensorIdIso A B).symm

/-- The interchange of `c` on the first of two factors with a 1-cell on the second factor is
natural with respect to a 2-cell on the second factor. -/
theorem tensorNat_idTensorSquare_naturality
    (c : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorObj A B) {h h' : Y ⟶ Z} (X : h ⟶ h') :
    tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 N.monoidal.tensorUnit.unit)) X ▷
          N.monoidal.tensorHom c (𝟙 Z) ≫
        (N.monoidal.tensorNat (N.idTensorSquare c) (idNat h')).hom =
      (N.monoidal.tensorNat (N.idTensorSquare c) (idNat h)).hom ≫
        N.monoidal.tensorHom c (𝟙 Y) ◁
          tensorMap₂ N.monoidal.tensor (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 (𝟙 B))) X := by
  let qh : ((N.monoidal.tensorUnit.unit, Y) : N.carrier × N.carrier) ⟶
      (N.monoidal.tensorUnit.unit, Z) := 𝟙 _ ×ₘ h
  let qh' : ((N.monoidal.tensorUnit.unit, Y) : N.carrier × N.carrier) ⟶
      (N.monoidal.tensorUnit.unit, Z) := 𝟙 _ ×ₘ h'
  let ez : ((N.monoidal.tensorUnit.unit, Z) : N.carrier × N.carrier) ⟶
      (N.monoidal.tensorObj A B, Z) := c ×ₘ 𝟙 Z
  let ey : ((N.monoidal.tensorUnit.unit, Y) : N.carrier × N.carrier) ⟶
      (N.monoidal.tensorObj A B, Y) := c ×ₘ 𝟙 Y
  let ih : ((N.monoidal.tensorObj A B, Y) : N.carrier × N.carrier) ⟶
      (N.monoidal.tensorObj A B, Z) := N.monoidal.tensorHom (𝟙 A) (𝟙 B) ×ₘ h
  let ih' : ((N.monoidal.tensorObj A B, Y) : N.carrier × N.carrier) ⟶
      (N.monoidal.tensorObj A B, Z) := N.monoidal.tensorHom (𝟙 A) (𝟙 B) ×ₘ h'
  let IX : qh ⟶ qh' := 𝟙 (𝟙 _) ×ₘ X
  let SX : ih ⟶ ih' := tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 (𝟙 B)) ×ₘ X
  let σh : qh ≫ ez ⟶ ey ≫ ih := (N.idTensorSquare c).hom ×ₘ (idNat h).hom
  let σh' : qh' ≫ ez ⟶ ey ≫ ih' := (N.idTensorSquare c).hom ×ₘ (idNat h').hom
  have hS : tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 (𝟙 B)) = 𝟙 _ :=
    N.monoidal.tensor.map₂_id _
  have key : IX ▷ ez ≫ σh' = σh ≫ ey ◁ SX := by
    refine Prod.ext ?_ ?_
    · show 𝟙 (𝟙 _) ▷ c ≫ (N.idTensorSquare c).hom =
        (N.idTensorSquare c).hom ≫ c ◁ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 (𝟙 B))
      rw [hS]
      simp
    · show X ▷ 𝟙 Z ≫ (idNat h').hom = (idNat h).hom ≫ 𝟙 Y ◁ X
      simp [idNat]
  have hr := N.monoidal.tensor.map₂_whisker_right IX ez
  have hl := N.monoidal.tensor.map₂_whisker_left ey SX
  have e₁ := (Iso.inv_comp_eq _).2
    ((Iso.comp_inv_eq _).1 (by simpa only [Category.assoc] using hr.symm)).symm
  have e₂ := (Iso.inv_comp_eq _).2
    ((Iso.comp_inv_eq _).1 (by simpa only [Category.assoc] using hl.symm)).symm
  have key' := congrArg (fun t => N.monoidal.tensor.map₂ t) key
  simp only [PrelaxFunctor.map₂_comp] at key'
  show N.monoidal.tensor.map₂ IX ▷ N.monoidal.tensor.map ez ≫ _ =
    _ ≫ N.monoidal.tensor.map ey ◁ N.monoidal.tensor.map₂ SX
  rw [← e₁, ← e₂]
  simp only [TensorAssociator.tensorNat, tensorator, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    TensorAssociator.tensorHomIso, Category.assoc]
  have c₁ : (N.monoidal.tensor.mapComp qh' ez).hom ≫
      (N.monoidal.tensor.mapComp (𝟙 N.monoidal.tensorUnit.unit ×ₘ h') (c ×ₘ 𝟙 Z)).inv = 𝟙 _ :=
    Iso.hom_inv_id _
  have c₂ : (N.monoidal.tensor.mapComp (c ×ₘ 𝟙 Y) (N.monoidal.tensorHom (𝟙 A) (𝟙 B) ×ₘ h)).hom ≫
      (N.monoidal.tensor.mapComp ey ih).inv = 𝟙 _ := Iso.hom_inv_id _
  rw [reassoc_of% c₁, reassoc_of% c₂]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) key'

/-- Cancelling a whiskering by a cap: if the 2-cells `𝟙 ⊗ X` and `𝟙 ⊗ X'` on `B ⊗ Z` agree after
whiskering by `e : B ⊗ Z ⟶ Z'`, then `X` and `X'` agree after whiskering by
`(𝟙 ⊗ e) ∘ a ∘ (c ⊗ 𝟙) ∘ ℓ⁻¹ : Z ⟶ A ⊗ Z'`, for every 1-cell `c : 𝟙 ⟶ A ⊗ B`. -/
theorem whiskerRight_eq_of_tensor_whiskerRight_eq {Z' : N.carrier}
    (c : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorObj A B)
    (e : N.monoidal.tensorObj B Z ⟶ Z') {h h' : Y ⟶ Z} {X X' : h ⟶ h'}
    (H : tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 B)) X ▷ e =
      tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 B)) X' ▷ e) :
    X ▷ (((N.monoidal.tensorUnit.leftUnitor.inv.app Z ≫ N.monoidal.tensorHom c (𝟙 Z)) ≫
        N.monoidal.assocApp A B Z) ≫ N.monoidal.tensorHom (𝟙 A) e) =
      X' ▷ (((N.monoidal.tensorUnit.leftUnitor.inv.app Z ≫ N.monoidal.tensorHom c (𝟙 Z)) ≫
        N.monoidal.assocApp A B Z) ≫ N.monoidal.tensorHom (𝟙 A) e) := by
  have s₁ := N.tensorHom_id_whiskerRight_congr (A := A) e H
  have s₂ := whiskerRight_whiskerLeft_congr (N.monoidal.assocApp A B Y) _ s₁
  have s₃ := whiskerRight_eq_of_squares (N.monoidal.assocNat (𝟙 A) (𝟙 B) h)
    (N.monoidal.assocNat (𝟙 A) (𝟙 B) h') _ (N.assocNat_naturality X)
    (N.assocNat_naturality X') s₂
  have s₄ := whiskerRight_comp_congr _ _ s₃
  have s₅ := whiskerRight_whiskerLeft_congr (N.monoidal.tensorHom c (𝟙 Y)) _ s₄
  have s₆ := whiskerRight_eq_of_squares (N.monoidal.tensorNat (N.idTensorSquare c) (idNat h))
    (N.monoidal.tensorNat (N.idTensorSquare c) (idNat h')) _
    (N.tensorNat_idTensorSquare_naturality c X) (N.tensorNat_idTensorSquare_naturality c X') s₅
  have s₇ := whiskerRight_comp_congr _ _ s₆
  have s₈ := whiskerRight_whiskerLeft_congr (N.monoidal.tensorUnit.leftUnitor.inv.app Y) _ s₇
  have s₉ := whiskerRight_eq_of_squares (N.monoidal.tensorUnit.leftUnitor.inv.naturality h)
    (N.monoidal.tensorUnit.leftUnitor.inv.naturality h') _ (N.lInvNat_naturality X)
    (N.lInvNat_naturality X') s₈
  exact whiskerRight_congr_of_iso ((α_ _ _ _).symm ≪≫ (α_ _ _ _).symm)
    (whiskerRight_comp_congr _ _ s₉)

/-- An equality of 2-cells whiskered on the right by `r` may be tensored on the right with an
object `B`. -/
theorem tensorHom_id_right_whiskerRight_congr {g g' : Y ⟶ Z} {W W' : g ⟶ g'} {Z' : N.carrier}
    (r : Z ⟶ Z') (H : W ▷ r = W' ▷ r) :
    tensorMap₂ N.monoidal.tensor W (𝟙 (𝟙 B)) ▷ N.monoidal.tensorHom r (𝟙 B) =
      tensorMap₂ N.monoidal.tensor W' (𝟙 (𝟙 B)) ▷ N.monoidal.tensorHom r (𝟙 B) := by
  have key : ∀ V : g ⟶ g',
      tensorMap₂ N.monoidal.tensor V (𝟙 (𝟙 B)) ▷ N.monoidal.tensorHom r (𝟙 B) =
        (N.monoidal.tensor.mapComp (g ×ₘ 𝟙 B) (r ×ₘ 𝟙 B)).inv ≫
          N.monoidal.tensor.map₂ ((V ▷ r) ×ₘ (𝟙 (𝟙 B) ▷ 𝟙 B)) ≫
          (N.monoidal.tensor.mapComp (g' ×ₘ 𝟙 B) (r ×ₘ 𝟙 B)).hom := by
    intro V
    have h := N.monoidal.tensor.map₂_whisker_right
      (show (g ×ₘ 𝟙 B) ⟶ (g' ×ₘ 𝟙 B) from V ×ₘ 𝟙 (𝟙 B)) (r ×ₘ 𝟙 B)
    rw [show ((V ▷ r) ×ₘ (𝟙 (𝟙 B) ▷ 𝟙 B)) =
      (show (g ×ₘ 𝟙 B) ⟶ (g' ×ₘ 𝟙 B) from V ×ₘ 𝟙 (𝟙 B)) ▷ (r ×ₘ 𝟙 B) from rfl, h]
    simp
  rw [key W, key W', H]

/-- The naturality of the inverse of the associator with respect to a 2-cell in the first
variable. -/
theorem assocInvNat_naturality_left {h h' : Y ⟶ Z} (X : h ⟶ h') :
    tensorMap₂ N.monoidal.tensor X (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 (𝟙 B))) ▷
          N.monoidal.assocInvApp Z A B ≫ (N.monoidal.assocInvNat h' (𝟙 A) (𝟙 B)).hom =
      (N.monoidal.assocInvNat h (𝟙 A) (𝟙 B)).hom ≫
        N.monoidal.assocInvApp Y A B ◁
          tensorMap₂ N.monoidal.tensor (tensorMap₂ N.monoidal.tensor X (𝟙 (𝟙 A))) (𝟙 (𝟙 B)) :=
  N.monoidal.associator.inv.naturality_naturality
    (show ((h ×ₘ 𝟙 A) ×ₘ 𝟙 B : ((Y, A), B) ⟶ ((Z, A), B)) ⟶ ((h' ×ₘ 𝟙 A) ×ₘ 𝟙 B) from
      (X ×ₘ 𝟙 (𝟙 A)) ×ₘ 𝟙 (𝟙 B))

/-- The naturality of the inverse of the right unitor with respect to a 2-cell. -/
theorem rInvNat_naturality {h h' : Y ⟶ Z} (X : h ⟶ h') :
    X ▷ N.rightUnitorInvApp Z ≫
        (N.monoidal.tensorUnit.rightUnitor.inv.naturality h').hom =
      (N.monoidal.tensorUnit.rightUnitor.inv.naturality h).hom ≫
        N.rightUnitorInvApp Y ◁
          tensorMap₂ N.monoidal.tensor X (𝟙 (𝟙 N.monoidal.tensorUnit.unit)) :=
  N.monoidal.tensorUnit.rightUnitor.inv.naturality_naturality X

/-- The interchange of `c` on the second of two factors with a 1-cell on the first factor is
natural with respect to a 2-cell on the first factor. -/
theorem tensorNat_idNat_idTensorSquare_naturality
    (c : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorObj A B) {h h' : Y ⟶ Z} (X : h ⟶ h') :
    tensorMap₂ N.monoidal.tensor X (𝟙 (𝟙 N.monoidal.tensorUnit.unit)) ▷
          N.monoidal.tensorHom (𝟙 Z) c ≫
        (N.monoidal.tensorNat (idNat h') (N.idTensorSquare c)).hom =
      (N.monoidal.tensorNat (idNat h) (N.idTensorSquare c)).hom ≫
        N.monoidal.tensorHom (𝟙 Y) c ◁
          tensorMap₂ N.monoidal.tensor X (tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 (𝟙 B))) := by
  let qh : ((Y, N.monoidal.tensorUnit.unit) : N.carrier × N.carrier) ⟶
      (Z, N.monoidal.tensorUnit.unit) := h ×ₘ 𝟙 _
  let qh' : ((Y, N.monoidal.tensorUnit.unit) : N.carrier × N.carrier) ⟶
      (Z, N.monoidal.tensorUnit.unit) := h' ×ₘ 𝟙 _
  let ez : ((Z, N.monoidal.tensorUnit.unit) : N.carrier × N.carrier) ⟶
      (Z, N.monoidal.tensorObj A B) := 𝟙 Z ×ₘ c
  let ey : ((Y, N.monoidal.tensorUnit.unit) : N.carrier × N.carrier) ⟶
      (Y, N.monoidal.tensorObj A B) := 𝟙 Y ×ₘ c
  let ih : ((Y, N.monoidal.tensorObj A B) : N.carrier × N.carrier) ⟶
      (Z, N.monoidal.tensorObj A B) := h ×ₘ N.monoidal.tensorHom (𝟙 A) (𝟙 B)
  let ih' : ((Y, N.monoidal.tensorObj A B) : N.carrier × N.carrier) ⟶
      (Z, N.monoidal.tensorObj A B) := h' ×ₘ N.monoidal.tensorHom (𝟙 A) (𝟙 B)
  let IX : qh ⟶ qh' := X ×ₘ 𝟙 (𝟙 _)
  let SX : ih ⟶ ih' := X ×ₘ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 (𝟙 B))
  let σh : qh ≫ ez ⟶ ey ≫ ih := (idNat h).hom ×ₘ (N.idTensorSquare c).hom
  let σh' : qh' ≫ ez ⟶ ey ≫ ih' := (idNat h').hom ×ₘ (N.idTensorSquare c).hom
  have hS : tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 (𝟙 B)) = 𝟙 _ :=
    N.monoidal.tensor.map₂_id _
  have key : IX ▷ ez ≫ σh' = σh ≫ ey ◁ SX := by
    refine Prod.ext ?_ ?_
    · show X ▷ 𝟙 Z ≫ (idNat h').hom = (idNat h).hom ≫ 𝟙 Y ◁ X
      simp [idNat]
    · show 𝟙 (𝟙 _) ▷ c ≫ (N.idTensorSquare c).hom =
        (N.idTensorSquare c).hom ≫ c ◁ tensorMap₂ N.monoidal.tensor (𝟙 (𝟙 A)) (𝟙 (𝟙 B))
      rw [hS]
      simp
  have hr := N.monoidal.tensor.map₂_whisker_right IX ez
  have hl := N.monoidal.tensor.map₂_whisker_left ey SX
  have e₁ := (Iso.inv_comp_eq _).2
    ((Iso.comp_inv_eq _).1 (by simpa only [Category.assoc] using hr.symm)).symm
  have e₂ := (Iso.inv_comp_eq _).2
    ((Iso.comp_inv_eq _).1 (by simpa only [Category.assoc] using hl.symm)).symm
  have key' := congrArg (fun t => N.monoidal.tensor.map₂ t) key
  simp only [PrelaxFunctor.map₂_comp] at key'
  show N.monoidal.tensor.map₂ IX ▷ N.monoidal.tensor.map ez ≫ _ =
    _ ≫ N.monoidal.tensor.map ey ◁ N.monoidal.tensor.map₂ SX
  rw [← e₁, ← e₂]
  simp only [TensorAssociator.tensorNat, tensorator, Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    TensorAssociator.tensorHomIso, Category.assoc]
  have c₁ : (N.monoidal.tensor.mapComp qh' ez).hom ≫
      (N.monoidal.tensor.mapComp (h' ×ₘ 𝟙 N.monoidal.tensorUnit.unit) (𝟙 Z ×ₘ c)).inv = 𝟙 _ :=
    Iso.hom_inv_id _
  have c₂ : (N.monoidal.tensor.mapComp (𝟙 Y ×ₘ c) (h ×ₘ N.monoidal.tensorHom (𝟙 A) (𝟙 B))).hom ≫
      (N.monoidal.tensor.mapComp ey ih).inv = 𝟙 _ := Iso.hom_inv_id _
  rw [reassoc_of% c₁, reassoc_of% c₂]
  congr 1
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) key'

/-- Cancelling a whiskering by a cap, on the other side: if the 2-cells `X ⊗ 𝟙` and `X' ⊗ 𝟙` on
`Z ⊗ A` agree after whiskering by `r : Z ⊗ A ⟶ Z'`, then `X` and `X'` agree after whiskering by
`(r ⊗ 𝟙) ∘ a⁻¹ ∘ (𝟙 ⊗ c) ∘ r⁻¹ : Z ⟶ Z' ⊗ B`, for every 1-cell `c : 𝟙 ⟶ A ⊗ B`. -/
theorem whiskerRight_eq_of_tensor_right_whiskerRight_eq {Z' : N.carrier}
    (c : N.monoidal.tensorUnit.unit ⟶ N.monoidal.tensorObj A B)
    (r : N.monoidal.tensorObj Z A ⟶ Z') {h h' : Y ⟶ Z} {X X' : h ⟶ h'}
    (H : tensorMap₂ N.monoidal.tensor X (𝟙 (𝟙 A)) ▷ r =
      tensorMap₂ N.monoidal.tensor X' (𝟙 (𝟙 A)) ▷ r) :
    X ▷ (((N.rightUnitorInvApp Z ≫ N.monoidal.tensorHom (𝟙 Z) c) ≫
        N.monoidal.assocInvApp Z A B) ≫ N.monoidal.tensorHom r (𝟙 B)) =
      X' ▷ (((N.rightUnitorInvApp Z ≫ N.monoidal.tensorHom (𝟙 Z) c) ≫
        N.monoidal.assocInvApp Z A B) ≫ N.monoidal.tensorHom r (𝟙 B)) := by
  have s₁ := N.tensorHom_id_right_whiskerRight_congr (B := B) r H
  have s₂ := whiskerRight_whiskerLeft_congr (N.monoidal.assocInvApp Y A B) _ s₁
  have s₃ := whiskerRight_eq_of_squares (N.monoidal.assocInvNat h (𝟙 A) (𝟙 B))
    (N.monoidal.assocInvNat h' (𝟙 A) (𝟙 B)) _ (N.assocInvNat_naturality_left X)
    (N.assocInvNat_naturality_left X') s₂
  have s₄ := whiskerRight_comp_congr _ _ s₃
  have s₅ := whiskerRight_whiskerLeft_congr (N.monoidal.tensorHom (𝟙 Y) c) _ s₄
  have s₆ := whiskerRight_eq_of_squares (N.monoidal.tensorNat (idNat h) (N.idTensorSquare c))
    (N.monoidal.tensorNat (idNat h') (N.idTensorSquare c)) _
    (N.tensorNat_idNat_idTensorSquare_naturality c X)
    (N.tensorNat_idNat_idTensorSquare_naturality c X') s₅
  have s₇ := whiskerRight_comp_congr _ _ s₆
  have s₈ := whiskerRight_whiskerLeft_congr (N.rightUnitorInvApp Y) _ s₇
  have s₉ := whiskerRight_eq_of_squares (N.monoidal.tensorUnit.rightUnitor.inv.naturality h)
    (N.monoidal.tensorUnit.rightUnitor.inv.naturality h') _ (N.rInvNat_naturality X)
    (N.rInvNat_naturality X') s₈
  exact whiskerRight_congr_of_iso ((α_ _ _ _).symm ≪≫ (α_ _ _ _).symm)
    (whiskerRight_comp_congr _ _ s₉)

end Cap

section Coherence

variable {G₀ : Type u'} (o : G₀ → N.carrier)
  {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u'}
  (m : ∀ {a b : FreeMonoidalCategory G₀}, G₁ a b → (N.evalWord o a ⟶ N.evalWord o b))
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type u'}
  (t t' : ∀ {a b : FreeMonoidalCategory G₀} {f g : BinarySentence G₁ a b}, G₂ f g →
    (N.evalSentence o m f ⟶ N.evalSentence o m g))

/-- The value of a coherence paragraph does not depend on the values of the generating
2-morphisms. -/
theorem evalParagraph_eq_of_isCoherence {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g) (hp : p.IsCoherence) :
    N.evalParagraph o m t p = N.evalParagraph o m t' p :=
  Paragraph.rec
    (motive_1 := fun _ _ x => (Paragraph.single x).IsCoherence →
      N.evalAtomWith o (fun _ => 𝟙 _) (fun _ => Iso.refl _) m t x = N.evalAtomWith o (fun _ => 𝟙 _) (fun _ => Iso.refl _) m t' x)
    (motive_2 := fun _ _ p => p.IsCoherence →
      N.evalParagraph o m t p = N.evalParagraph o m t' p)
    (fun e he => by
      cases e with
      | gen e => exact (he : False).elim
      | sym x => rfl
      | symInv x => rfl)
    (fun p p' ihp ihp' h => by
      have h' : p.IsCoherence ∧ p'.IsCoherence := h
      simp only [evalAtomOf, ihp h'.1, ihp' h'.2])
    (fun p p' ihp ihp' h => by
      have h' : p.IsCoherence ∧ p'.IsCoherence := h
      simp only [evalAtomOf]
      exact congrArg₂ (tensorMap₂ N.monoidal.tensor) (ihp h'.1) (ihp' h'.2))
    (fun x ih h => by simpa only [evalParagraphOf] using ih h)
    (fun x p ihx ihp h => by
      have h' : (Paragraph.single x).IsCoherence ∧ p.IsCoherence := h
      simp only [evalParagraphOf, ihx h'.1, ihp h'.2]) p hp

/-- The value of a coherence paragraph is invertible. -/
theorem isIso_evalParagraph_of_isCoherence {a b : FreeMonoidalCategory G₀}
    {f g : BinarySentence G₁ a b} (p : Paragraph G₂ f g) (hp : p.IsCoherence) :
    IsIso (N.evalParagraph o m t p) :=
  Paragraph.rec
    (motive_1 := fun _ _ x => (Paragraph.single x).IsCoherence →
      IsIso (N.evalAtomWith o (fun _ => 𝟙 _) (fun _ => Iso.refl _) m t x))
    (motive_2 := fun _ _ p => p.IsCoherence → IsIso (N.evalParagraph o m t p))
    (fun e he => by
      cases e with
      | gen e => exact (he : False).elim
      | sym x => exact inferInstanceAs (IsIso (N.evalSymbol₂ o m x).hom)
      | symInv x => exact inferInstanceAs (IsIso (N.evalSymbol₂ o m x).inv))
    (fun p p' ihp ihp' h => by
      have h' : p.IsCoherence ∧ p'.IsCoherence := h
      have h₁ := ihp h'.1
      have h₂ := ihp' h'.2
      simp only [evalAtomOf]
      exact IsIso.comp_isIso' (whiskerRight_isIso _ _) (whiskerLeft_isIso _ _))
    (fun p p' ihp ihp' h => by
      have h' : p.IsCoherence ∧ p'.IsCoherence := h
      have h₁ := ihp h'.1
      have h₂ := ihp' h'.2
      simp only [evalAtomOf]
      exact isIso_tensorMap₂ _ _ _)
    (fun x ih h => by simpa only [evalParagraphOf] using ih h)
    (fun x p ihx ihp h => by
      have h' : (Paragraph.single x).IsCoherence ∧ p.IsCoherence := h
      have h₁ := ihx h'.1
      have h₂ := ihp h'.2
      simp only [evalParagraphOf]
      exact IsIso.comp_isIso' h₂ h₁) p hp

/-- The value of a concatenation of three paragraphs is the vertical composite of the values. -/
theorem evalParagraph_append_append {a b : FreeMonoidalCategory G₀}
    {f g h k : BinarySentence G₁ a b} (p : Paragraph G₂ h k) (q : Paragraph G₂ g h)
    (r : Paragraph G₂ f g) :
    N.evalParagraph o m t (p.append (q.append r)) =
      (N.evalParagraph o m t r ≫ N.evalParagraph o m t q) ≫
        N.evalParagraph o m t p := by
  rw [evalParagraph_append, evalParagraph_append]

end Coherence

end SymMonBicat

end CategoryTheory.Bicategory

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C] {x y : C}

/-- The cup `η` on the middle two of four strands, followed by the cap `ε` on the first two, is
the first zig-zag of `ε` and `η` on the first of two strands. -/
theorem whiskerLeft_cup_comp_cap (ε : x ⊗ y ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ y ⊗ x) :
    x ◁ ((λ_ y).inv ≫ η ▷ y ≫ (α_ y x y).hom) ≫ (α_ x y (x ⊗ y)).inv ≫ ε ▷ (x ⊗ y) ≫
        (λ_ (x ⊗ y)).hom = zigzagOne ε η ▷ y := by
  rw [zigzagOne]
  monoidal

/-- A cup `η` before two strands, followed by the cap `ε` on the middle two of four, is the
second zig-zag of `ε` and `η` on the first of two strands. -/
theorem cup_comp_whiskerLeft_cap (ε : x ⊗ y ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ y ⊗ x) :
    (λ_ (y ⊗ y)).inv ≫ η ▷ (y ⊗ y) ≫ (α_ y x (y ⊗ y)).hom ≫
        y ◁ ((α_ x y y).inv ≫ ε ▷ y ≫ (λ_ y).hom) = zigzagTwo ε η ▷ y := by
  rw [zigzagTwo]
  monoidal

/-- A cup `η` after two strands, followed by the cap `ε` on the middle two of four, is the first
zig-zag of `ε` and `η` on the second of two strands. -/
theorem cup_comp_whiskerRight_cap (ε : x ⊗ y ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ y ⊗ x) :
    (ρ_ (y ⊗ x)).inv ≫ (y ⊗ x) ◁ η ≫ (α_ (y ⊗ x) y x).inv ≫
        ((α_ y x y).hom ≫ y ◁ ε ≫ (ρ_ y).hom) ▷ x = y ◁ zigzagOne ε η := by
  rw [zigzagOne]
  monoidal

/-- The cup `η` on the middle two of four strands, followed by the cap `ε` on the last two, is
the second zig-zag of `ε` and `η` on the second of two strands. -/
theorem cup_whiskerRight_comp_cap (ε : x ⊗ y ⟶ 𝟙_ C) (η : 𝟙_ C ⟶ y ⊗ x) :
    ((ρ_ x).inv ≫ x ◁ η ≫ (α_ x y x).inv) ▷ y ≫ (α_ (x ⊗ y) x y).hom ≫ (x ⊗ y) ◁ ε ≫
        (ρ_ (x ⊗ y)).hom = x ◁ zigzagTwo ε η := by
  rw [zigzagTwo]
  monoidal

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.Bicategory

variable {G₀ : Type u} {G₁ : FreeMonoidalCategory G₀ → FreeMonoidalCategory G₀ → Type u}
  {G₂ : ∀ {a b : FreeMonoidalCategory G₀}, BinarySentence G₁ a b → BinarySentence G₁ a b → Type u}
  {x y : FreeMonoidalCategory G₀}

/-- The sentence `ℓ ∘ (E ⊗ id) ∘ a⁻¹ ∘ (id ⊗ (a ∘ (C ⊗ id) ∘ ℓ⁻¹)) : x ⊗ y → x ⊗ y` of
`E : x ⊗ y → 1` and `C : 1 → y ⊗ x`: the cup `C` on the middle two of four factors, then the cap
`E` on the first two. -/
abbrev BinarySentence.capOverCup (E : BinarySentence G₁ (x.tensor y) .unit)
    (C : BinarySentence G₁ .unit (y.tensor x)) :
    BinarySentence G₁ (x.tensor y) (x.tensor y) :=
  (BinarySentence.word (.sym (.leftUnitor (x.tensor y)))).comp <|
    (E.tensor (.id (x.tensor y))).comp <|
    (BinarySentence.word (.symInv (.assoc x y (x.tensor y)))).comp <|
    (BinarySentence.id x).tensor <|
      (BinarySentence.word (.sym (.assoc y x y))).comp <|
      (C.tensor (.id y)).comp (.word (.symInv (.leftUnitor y)))

/-- The sentence `r⁻¹ ∘ (id ⊗ E) ∘ a ∘ ((a⁻¹ ∘ (id ⊗ C) ∘ r) ⊗ id) : x ⊗ y → x ⊗ y` of
`E : x ⊗ y → 1` and `C : 1 → y ⊗ x`: the cup `C` on the middle two of four factors, then the cap
`E` on the last two. -/
abbrev BinarySentence.cupUnderCap (E : BinarySentence G₁ (x.tensor y) .unit)
    (C : BinarySentence G₁ .unit (y.tensor x)) :
    BinarySentence G₁ (x.tensor y) (x.tensor y) :=
  (BinarySentence.word (.symInv (.rightUnitor (x.tensor y)))).comp <|
    ((BinarySentence.id (x.tensor y)).tensor E).comp <|
    (BinarySentence.word (.sym (.assoc (x.tensor y) x y))).comp <|
    BinarySentence.tensor
      ((BinarySentence.word (.symInv (.assoc x y x))).comp <|
        ((BinarySentence.id x).tensor C).comp (.word (.sym (.rightUnitor x))))
      (.id y)

namespace CoherenceQuotient

open BinarySentence MonoidalCategory

/-- The cup `C` on the middle two of four factors followed by the cap `E` on the first two can
be exchanged by structure 2-morphisms alone for the first zig-zag of `E` and `C` on the first of
two factors. -/
theorem exists_isCoherence_capOverCup (E : BinarySentence G₁ (x.tensor y) .unit)
    (C : BinarySentence G₁ .unit (y.tensor x)) :
    ∃ c : Paragraph G₂ (capOverCup E C) ((zigzagOne E C).tensor (.id y)), c.IsCoherence :=
  exists_isCoherence (by
    rw [homMk_tensor (zigzagOne E C), homMk_zigzagOne, homMk_id, tensorHom_id]
    simp only [homMk_comp, homMk_tensor, homMk_id, homMk_assoc, homMk_assoc_inv,
      homMk_leftUnitor, homMk_leftUnitor_inv, id_tensorHom, tensorHom_id, Category.assoc]
    exact whiskerLeft_cup_comp_cap _ _)

/-- The cup `C` on the middle two of four factors followed by the cap `E` on the last two can be
exchanged by structure 2-morphisms alone for the second zig-zag of `E` and `C` on the second of
two factors. -/
theorem exists_isCoherence_cupUnderCap (E : BinarySentence G₁ (x.tensor y) .unit)
    (C : BinarySentence G₁ .unit (y.tensor x)) :
    ∃ c : Paragraph G₂ (cupUnderCap E C) ((BinarySentence.id x).tensor (zigzagTwo E C)),
      c.IsCoherence :=
  exists_isCoherence (by
    rw [homMk_tensor (BinarySentence.id x) (zigzagTwo E C), homMk_zigzagTwo, homMk_id,
      id_tensorHom]
    simp only [homMk_comp, homMk_tensor, homMk_id, homMk_assoc, homMk_assoc_inv,
      homMk_rightUnitor, homMk_rightUnitor_inv, id_tensorHom, tensorHom_id, Category.assoc]
    exact cup_whiskerRight_comp_cap _ _)

end CoherenceQuotient

end CategoryTheory.Bicategory
