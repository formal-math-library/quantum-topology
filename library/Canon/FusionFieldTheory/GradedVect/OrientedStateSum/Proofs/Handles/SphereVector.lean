/-
The vector of a sphere cut into two discs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.CutLabels

/-!
# The sphere cut into two discs

Let a label `t` of a circle have a left adjoint `s`, and let a split map `σ : t ⟶ b` span the maps
from `t` to a label `b` and its retraction those back.  Then the two half discs paste to a sphere
with value the identity, and a non-zero coloured half disc followed by a non-zero one back is a
non-zero vector of the sphere: the foot of a tower is not zero.

## Main results

* `FusionFieldTheory.Handles.nonempty_sphere_iso`: the value of the sphere is the identity.
* `FusionFieldTheory.Handles.comp_whiskerLeft_ne_zero`: **the vector of the sphere.**
-/

open CategoryTheory TensorCat TensorCat.FinBimodCat
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles

open TensorCat.FinTensorCat (vect)

variable {k : Type} [Field k] {Q : FinBimodCat k (vect k) (vect k)}
  {s : regular (vect k) ⟶ Q} {t : Q ⟶ regular (vect k)} (adj : Bicategory.Adjunction s t)
  {b : Q ⟶ regular (vect k)} (σ : t ⟶ b) {r : b ⟶ t} (hr : σ ≫ r = 𝟙 t) (hσ : σ ≠ 0)
  (hspan : ∀ x : t ⟶ b, ∃ a : k, x = a • σ) (hline : ∀ x : b ⟶ t, ∃ a : k, x = a • r)

include adj hr hσ hline in
/-- The value of the sphere is the identity. -/
theorem nonempty_sphere_iso : Nonempty (s ≫ t ≅ 𝟙 (regular (vect k))) := by
  have h1 : 𝟙 t ≠ 0 := fun h => hσ (by rw [← Category.id_comp σ, h, Limits.zero_comp])
  obtain ⟨v₀, hv₀, hv⟩ := exists_span_obj_unit adj (𝟙 t) (exists_eq_smul_id hr hline)
  exact Boundary.nonempty_iso_id_of_finrank (s ≫ t)
    (finrank_eq_one v₀ (fun h => h1 (hv₀.1 h)) fun v => (hv v).imp fun _ h => h.symm)

include adj hr hσ hspan hline in
/-- **The vector of the sphere.** Non-zero cells of the two half discs paste to a non-zero
vector. -/
theorem comp_whiskerLeft_ne_zero {δ : 𝟙 (regular (vect k)) ⟶ s ≫ b} (hδ : δ ≠ 0) {γ : b ⟶ t}
    (hγ : γ ≠ 0) : δ ≫ s ◁ γ ≠ 0 := by
  intro h
  have hz : ∀ {c : Q ⟶ regular (vect k)},
      adj.homEquiv₁ (0 : 𝟙 (regular (vect k)) ⟶ s ≫ c) = 0 := fun {c} => by
    rw [Bicategory.Adjunction.homEquiv₁_apply,
      show t ◁ (0 : 𝟙 (regular (vect k)) ⟶ s ≫ c) = 0 from
        (Bicategory.precomp (regular (vect k)) t).map_zero _ _, Limits.zero_comp]
  have hn : adj.homEquiv₁ (δ ≫ s ◁ γ) = adj.homEquiv₁ δ ≫ γ := by
    simp only [Bicategory.Adjunction.homEquiv₁_apply, Bicategory.whiskerLeft_comp, Category.assoc,
      Bicategory.associator_inv_naturality_right_assoc, Bicategory.whisker_exchange_assoc,
      Bicategory.leftUnitor_naturality]
  obtain ⟨a, ha⟩ := hspan ((ρ_ t).inv ≫ adj.homEquiv₁ δ)
  obtain ⟨c, rfl⟩ := hline γ
  have h' : (ρ_ t).inv ≫ adj.homEquiv₁ δ ≫ (c • r) = 0 := by rw [← hn, h, hz, Limits.comp_zero]
  rw [reassoc_of% ha, Linear.smul_comp, Linear.comp_smul, hr, smul_smul, smul_eq_zero] at h'
  rcases h' with h' | h'
  · rcases mul_eq_zero.1 h' with rfl | rfl
    · rw [zero_smul, Preadditive.IsIso.comp_left_eq_zero] at ha
      exact hδ (adj.homEquiv₁.injective (ha.trans hz.symm))
    · exact hγ (zero_smul k r)
  · exact hσ (by rw [← Category.id_comp σ, h', Limits.zero_comp])

end FusionFieldTheory.Handles
