/-
The cells of a slab at slices that are labels of pairs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SpanInputs

/-!
# The cells of a slab at slices of pairs

The slices of a slab with two circles are folds of labels of pairs, read through their two
projections by a functor of pairs.  If the projections of the loops of a slice are the loops of
the two circles, those of a second slice are the same and those of the cut one are the selected
label and the second circle, then the readings of the loops of the slice compose as pairs, span
the cells of the slab and those into the cut, and fix the latter on the first circle.

* `FusionFieldTheory.Handles.Tower.pairCells_of_projections`: **the cells at slices of pairs.**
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
  {S : Type*} [Category S] (F₀ F₁ : S ⥤ (Q ⟶ regular (vect k)))
  (Fm : S ⥤ (Q₂ ⟶ regular (vect k))) (η : F₀.prod' F₁ ⋙ W ≅ Fm)

include hP hW hι hW₀ hA hA₁ hAspan hB hB₁ hBspan hcard η

/-- **The cells at slices of pairs.** The readings of the loops of a slice compose as pairs, span
the cells to an isomorphic slice and, at a slice with the selected label and the second circle as
projections, span and fix the cells into it. -/
theorem pairCells_of_projections {b₁ e₁ : S} (ℓ : G → G → (b₁ ⟶ b₁)) (p : F₀.obj b₁ ≅ x)
    (q : F₁.obj b₁ ≅ y) (hp : ∀ g h, F₀.map (ℓ g h) ≫ p.hom = p.hom ≫ A g)
    (hq : ∀ g h, F₁.map (ℓ g h) ≫ q.hom = q.hom ≫ B h) (e : b₁ ≅ e₁) {t : Q ⟶ regular (vect k)}
    {σ : t ⟶ x} {r : x ⟶ t} (hr : σ ≫ r = 𝟙 t) (hfix : ∀ g, A g ≫ r = r) {e₀ : S}
    (p' : F₀.obj e₀ ≅ t) (q' : F₁.obj e₀ ≅ y) :
    let M := fun g h => Fm.map (ℓ g h)
    (∀ g h g' h', M g h ≫ M g' h' = M (g * g') (h * h')) ∧
    (∀ φ : Fm.obj b₁ ⟶ Fm.obj e₁, ∃ a : G → G → k,
      φ = ∑ g, ∑ h, a g h • (M g h ≫ Fm.map e.hom)) ∧
    (∃ Γ : Fm.obj b₁ ⟶ Fm.obj e₀, ∀ φ : Fm.obj b₁ ⟶ Fm.obj e₀, ∃ a : G → k,
      φ = ∑ h, a h • (M 1 h ≫ Γ)) ∧
    ∀ g (φ : Fm.obj b₁ ⟶ Fm.obj e₀), M g 1 ≫ φ = φ := by
  intro M
  let i₁ : Fm.obj b₁ ≅ W.obj (x, y) := (η.app b₁).symm ≪≫ W.mapIso (Iso.prod p q)
  let i₂ : Fm.obj e₁ ≅ W.obj (x, y) := (Fm.mapIso e).symm ≪≫ i₁
  have hMeq : ∀ g h, i₁.hom ≫ W.map (Prod.mkHom (A g) (B h)) ≫ i₁.inv = M g h := by
    intro g h
    have h₁ := η.hom.naturality (ℓ g h)
    have h₂ : W.map ((F₀.prod' F₁).map (ℓ g h)) ≫ W.map (Iso.prod p q).hom =
        W.map (Iso.prod p q).hom ≫ W.map (Prod.mkHom (A g) (B h)) :=
      (W.map_comp _ _).symm.trans ((congrArg W.map (Prod.ext (hp g h) (hq g h))).trans
        (W.map_comp _ _))
    change (η.inv.app b₁ ≫ W.map (Iso.prod p q).hom) ≫ W.map (Prod.mkHom (A g) (B h)) ≫
        W.map (Iso.prod p q).inv ≫ η.hom.app b₁ = Fm.map (ℓ g h)
    rw [Category.assoc, ← reassoc_of% h₂, ← W.map_comp_assoc (Iso.prod p q).hom, Iso.hom_inv_id,
      W.map_id, Category.id_comp]
    exact (congrArg (η.inv.app b₁ ≫ ·) h₁).trans (Iso.inv_hom_id_app_assoc η b₁ _)
  have hL : (i₁ ≪≫ i₂.symm).hom = Fm.map e.hom := by simp [i₂]
  obtain ⟨hM, hspan, hcut, hcutfix⟩ := pairCells_of_isos W P c hP hW W₀ ι hι hW₀ hA hA₁ hAspan hB
    hB₁ hBspan hcard hr hfix i₁ i₂ ((η.app e₀).symm ≪≫ W.mapIso (Iso.prod p' q'))
  rw [hL] at hspan
  simp only [hMeq] at hM hspan hcut hcutfix
  exact ⟨hM, hspan, ⟨_, hcut⟩, hcutfix⟩

end FusionFieldTheory.Handles.Tower
