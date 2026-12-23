/-
The facts on the cells of a slab with two circles that the steps of a tower ask.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.LocalEquations
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SpanInputs

/-!
# The cells of a slab cut at the selected label

If one end of a slab with two circles is the pair of their labels and the other end is that pair
cut on the first circle along the selected label and its left adjoint, then the loops of the
circles are all that the equation of a step asks of the cells of the slab: they compose as pairs,
span the cells of the slab and those into the cut, and fix the latter on the first circle.

* `FusionFieldTheory.Handles.Tower.pairCells_of_cut`: **the cells of a slab and of its cut.**
-/

open CategoryTheory Bicategory Module TensorCat TensorCat.FinBimodCat
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.Handles.Tower

open TensorCat.FinTensorCat (vect)

variable {k : Type} [Field k] [IsAlgClosed k] {Q Q₂ : FinBimodCat k (vect k) (vect k)}
  [IsSemisimple Q.carrier]
  (W : (Q ⟶ regular (vect k)) × (Q ⟶ regular (vect k)) ⥤ (Q₂ ⟶ regular (vect k)))
  (P : (Q ⟶ regular (vect k)) → (Q₂ ⟶ Q)) (c : Composite Q Q Q₂)
  (hP : ∀ x, c.IsInduced (Composite.leftUnit Q) x (𝟙 Q) (P x))
  (hW : ∀ (x y : Q ⟶ regular (vect k)) (R : Q₂ ⟶ regular (vect k)),
    c.IsInduced (Composite.leftUnit (regular (vect k))) x y R → Nonempty (W.obj (x, y) ≅ R))
  (W₀ : (regular (vect k) ⟶ regular (vect k)) × (regular (vect k) ⟶ regular (vect k)) ⥤
    (regular (vect k) ⟶ regular (vect k)))
  (ι : ∀ a u, W.obj a ≫ W₀.obj u ≅ W.obj (a.1 ≫ u.1, a.2 ≫ u.2))
  (hι : ∀ {a a'} (φ : a ⟶ a') {u u'} (ψ : u ⟶ u'),
    (W.map φ ▷ W₀.obj u ≫ W.obj a' ◁ W₀.map ψ) ≫ (ι a' u').hom =
      (ι a u).hom ≫ W.map (Prod.mkHom (φ.1 ▷ u.1 ≫ a'.1 ◁ ψ.1) (φ.2 ▷ u.2 ≫ a'.2 ◁ ψ.2)))
  (hW₀ : ∀ φ : W₀.obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))) ⟶
    W₀.obj (𝟙 (regular (vect k)), 𝟙 (regular (vect k))), ∃ a : k, φ = a • 𝟙 _)
  {G : Type} [Group G] [Fintype G] {x y : Q ⟶ regular (vect k)}
  {A : G → (x ⟶ x)} {B : G → (y ⟶ y)}
  (hA : ∀ g h, A g ≫ A h = A (g * h)) (hA₁ : A 1 = 𝟙 x)
  (hAspan : ∀ φ, ∃ a : G → k, φ = ∑ g, a g • A g)
  (hB : ∀ g h, B g ≫ B h = B (g * h)) (hB₁ : B 1 = 𝟙 y)
  (hBspan : ∀ φ, ∃ a : G → k, φ = ∑ g, a g • B g) (hcard : (Fintype.card G : k) ≠ 0)

include hP hW hι hW₀ hA hA₁ hAspan hB hB₁ hBspan hcard

/-- **The cells of a slab and of its cut.** With the loops carried to labels isomorphic to the
pairs, these compose as pairs and span the cells of the slab; at an end isomorphic to the pair cut
at the selected label they span the cells into it and fix them on the first circle. -/
theorem pairCells_of_cut {s : regular (vect k) ⟶ Q} {t : Q ⟶ regular (vect k)}
    (adj : Bicategory.Adjunction s t) {σ : t ⟶ x} {r : x ⟶ t} (hσ : σ ≠ 0) (hr : σ ≫ r = 𝟙 t)
    (hσspan : ∀ v : t ⟶ x, ∃ a : k, v = a • σ) (hline : ∀ v : x ⟶ t, ∃ a : k, v = a • r)
    (hfix : ∀ g, σ ≫ A g = σ) {b₁ e₁ : Q₂ ⟶ regular (vect k)}
    (i₁ : b₁ ≅ W.obj (x, y)) (i₂ : e₁ ≅ W.obj (x, y)) :
    let M := fun g h => i₁.hom ≫ W.map (Prod.mkHom (A g) (B h)) ≫ i₁.inv
    (∀ g h g' h', M g h ≫ M g' h' = M (g * g') (h * h')) ∧
    (∀ φ : b₁ ⟶ e₁, ∃ a : G → G → k,
      φ = ∑ g, ∑ h, a g h • (M g h ≫ (i₁ ≪≫ i₂.symm).hom)) ∧
    ∀ {e₀ : Q₂ ⟶ regular (vect k)}, Nonempty (e₀ ≅ W.obj ((t ≫ s) ≫ x, y)) →
      (∃ Γ : b₁ ⟶ e₀, ∀ φ : b₁ ⟶ e₀, ∃ a : G → k, φ = ∑ h, a h • (M 1 h ≫ Γ)) ∧
      ∀ g (φ : b₁ ⟶ e₀), M g 1 ≫ φ = φ := by
  intro M
  have hrank : finrank k (t ⟶ x) = 1 :=
    finrank_eq_one σ hσ fun v => (hσspan v).imp fun _ h => h.symm
  obtain ⟨j⟩ := nonempty_cut_iso adj hrank
  have hAr : ∀ g, A g ≫ r = r := loop_comp_retraction hr hline hfix
  obtain ⟨hM, hspan, -⟩ := pairCells_of_isos W P c hP hW W₀ ι hι hW₀ hA hA₁ hAspan hB hB₁ hBspan
    hcard hr hAr i₁ i₂ (Iso.refl (W.obj (t, y)))
  refine ⟨hM, hspan, ?_⟩
  rintro e₀ ⟨i⟩
  obtain ⟨-, -, hcut, hcutfix⟩ := pairCells_of_isos W P c hP hW W₀ ι hι hW₀ hA hA₁ hAspan hB hB₁
    hBspan hcard hr hAr i₁ i₂ (i ≪≫ W.mapIso (Iso.prod j (Iso.refl y)))
  exact ⟨⟨_, hcut⟩, hcutfix⟩

end FusionFieldTheory.Handles.Tower
