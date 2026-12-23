import Canon.Lemmas.CategoryTheory.Monoidal.UniversalPairing

/-!
# Duals detected by a conservative family of monoidal functors

Let a family of monoidal functors out of `C` jointly detect isomorphisms and let `M` be an object
whose images have duals.  If every object has a universal pairing with `M` that the functors
carry to universal pairings, then `M` has a dual: the universal pairing into the unit induces
pairings into all objects whose comparison with the universal ones is invertible in every image.

## Main results

* `CategoryTheory.IsTransposeUniversal.isIso`: maps of universal pairings are invertible.
* `CategoryTheory.exists_exactPairing_of_jointlyConservative`: the criterion.
-/

universe w v v' u u'

namespace CategoryTheory

open Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A map of universal pairings into the same object is invertible. -/
lemma IsTransposeUniversal.isIso {R R' M W : C} {e : R ⊗ M ⟶ W} {e' : R' ⊗ M ⟶ W}
    (h : IsTransposeUniversal e) (h' : IsTransposeUniversal e') {θ : R ⟶ R'}
    (hθ : θ ▷ M ≫ e' = e) : IsIso θ := by
  obtain ⟨θ', hi, hθ'⟩ := h.exists_isIso h'
  obtain rfl : θ = θ' := (h' R).1 (hθ.trans hθ'.symm)
  exact hi

/-- A universal pairing of `M` into the unit is universal at every object, if `M` has a dual. -/
lemma IsTransposeUniversal.pairingAt_of_exactPairing {D d M : C} {e : D ⊗ M ⟶ 𝟙_ C}
    (h : IsTransposeUniversal e) [ExactPairing M d] (W : C) :
    IsTransposeUniversal (pairingAt e W) := by
  have hd : IsTransposeUniversal (ε_ M d) :=
    (isTransposeUniversal_pairingAt M d (𝟙_ C)).of_iso (λ_ d).inv (𝟙 _) (by
      rw [pairingAt_unit, comp_id, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
        id_comp])
  obtain ⟨θ, hi, hθ⟩ := h.exists_isIso hd
  exact (isTransposeUniversal_pairingAt M d W).pairingAt_of_iso θ hθ

/-- **Duals are detected by a conservative family of monoidal functors**, given universal
pairings that the functors preserve. -/
theorem exists_exactPairing_of_jointlyConservative {ι : Type w} {A : ι → Type u'}
    [∀ i, Category.{v'} (A i)] [∀ i, MonoidalCategory (A i)] (F : ∀ i, C ⥤ A i)
    [∀ i, (F i).Monoidal]
    (hF : ∀ {X Y : C} (f : X ⟶ Y), (∀ i, IsIso ((F i).map f)) → IsIso f) {M : C}
    (hM : ∀ i, ∃ d, Nonempty (ExactPairing ((F i).obj M) d))
    (h : ∀ W, ∃ (R : C) (e : R ⊗ M ⟶ W), IsTransposeUniversal e ∧
      ∀ i, IsTransposeUniversal (mapPairing (F i) e)) :
    ∃ D, Nonempty (ExactPairing M D) := by
  obtain ⟨D, e, -, he'⟩ := h (𝟙_ C)
  suffices hall : ∀ W, IsTransposeUniversal (pairingAt e W) from
    let ⟨P, _⟩ := exists_exactPairing_of_pairingAt e hall
    ⟨D, ⟨P⟩⟩
  intro W
  obtain ⟨R, g, hg, hg'⟩ := h W
  obtain ⟨θ, hθ⟩ := (hg (W ⊗ D)).2 (pairingAt e W)
  have hθ' : θ ▷ M ≫ g = pairingAt e W := hθ
  have : IsIso θ := hF θ fun i => by
    obtain ⟨d, ⟨P⟩⟩ := hM i
    have h₁ : IsTransposeUniversal (mapUnitPairing (F i) e) :=
      (he' i).of_iso (𝟙 _) (η (F i)) (by
        rw [id_whiskerRight, id_comp, mapPairing, assoc, mapUnitPairing])
    have h₂ : IsTransposeUniversal (mapPairing (F i) (pairingAt e W)) :=
      (h₁.pairingAt_of_exactPairing (d := d) ((F i).obj W)).of_iso (δ (F i) W D) (𝟙 _)
        (by rw [mapPairing_pairingAt, comp_id])
    refine h₂.isIso (hg' i) ?_
    rw [← hθ', show mapPairing (F i) (θ ▷ M ≫ g) = μ (F i) (W ⊗ D) M ≫ (F i).map (θ ▷ M ≫ g)
      from rfl, map_transpose, Functor.Monoidal.μ_δ_assoc]
  exact hg.of_iso θ (𝟙 W) (by rw [comp_id, hθ'])

end CategoryTheory
