import Canon.Lemmas.CategoryTheory.Monoidal.PairingValues
import Canon.Lemmas.CategoryTheory.MonoidalDual

/-!
# Values of twists by objects with duals

Twists `R a ⊗ D a ⟶ W` of an object `W` by pairings universal for transposition have, along maps
of the `D a`, unique compatible maps.  A monoidal functor to a preadditive monoidal category
sends points of the values of the `D a` to maps from the values of the twists to that of `W`,
compatibly; where a map of the `D a` is there a sum of products of forms and points, the map of
the twists is the corresponding sum.

## Main results

* `CategoryTheory.isTransposeUniversal_mapPairing_pairingAt`: images of twists stay universal.
* `CategoryTheory.exists_twistMaps`: the maps of the twists.
* `CategoryTheory.map_comp_pairingValue_mapPairing`, `CategoryTheory.exists_twistForms`: the
  maps at points and forms.
-/

universe v v' u u'

noncomputable section

namespace CategoryTheory

open Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {E : Type u'} [Category.{v'} E]
  [MonoidalCategory E]

/-- **Monoidal functors keep the twists by objects with duals universal.** -/
theorem isTransposeUniversal_mapPairing_pairingAt (F : C ⥤ E) [F.Monoidal] (M D : C)
    [ExactPairing M D] (W : C) :
    IsTransposeUniversal (mapPairing F (pairingAt (ε_ M D) W)) := by
  let := Functor.Monoidal.mapExactPairing F M D
  exact (isTransposeUniversal_pairingAt (F.obj M) (F.obj D) (F.obj W)).of_iso (δ F W D) (𝟙 _)
    (by rw [mapPairing_pairingAt, comp_id]; rfl)

/-- **The maps of the twists** along a diagram of the objects twisted by. -/
theorem exists_twistMaps {ι : Type*} [Preorder ι] (D : ι ⥤ C) {R : ι → C} {W : C}
    (e : ∀ a, R a ⊗ D.obj a ⟶ W) (he : ∀ a, IsTransposeUniversal (e a)) :
    ∃ m : ∀ {a b : ι}, a ≤ b → (R b ⟶ R a),
      (∀ {a b} (h : a ≤ b), m h ▷ D.obj a ≫ e a = R b ◁ D.map (homOfLE h) ≫ e b) ∧
      (∀ a, m (le_refl a) = 𝟙 _) ∧
      ∀ {a b c} (h : a ≤ b) (h' : b ≤ c), m h' ≫ m h = m (h.trans h') := by
  choose m hm using fun (a b : ι) (h : a ≤ b) =>
    (he a (R b)).2 (R b ◁ D.map (homOfLE h) ≫ e b)
  refine ⟨fun {a b} h => m a b h, fun {a b} h => hm a b h,
    fun a => (he a (R a)).1 ((hm a a le_rfl).trans ?_),
    fun {a b c} h h' => (he a (R c)).1 (Eq.trans ?_ (hm a c (h.trans h')).symm)⟩
  · change _ = 𝟙 (R a) ▷ D.obj a ≫ e a
    rw [show D.map (homOfLE (le_refl a)) = 𝟙 (D.obj a) from D.map_id a, MonoidalCategory.whiskerLeft_id,
      id_comp, id_whiskerRight, id_comp]
  · change (m b c h' ≫ m a b h) ▷ D.obj a ≫ e a = _
    have h₁ : m a b h ▷ D.obj a ≫ e a = R b ◁ D.map (homOfLE h) ≫ e b := hm a b h
    have h₂ : m b c h' ▷ D.obj b ≫ e b = R c ◁ D.map (homOfLE h') ≫ e c := hm b c h'
    rw [comp_whiskerRight, assoc, h₁, ← whisker_exchange_assoc, h₂,
      ← MonoidalCategory.whiskerLeft_comp_assoc, ← D.map_comp, homOfLE_comp]

variable (F : C ⥤ E) [F.Monoidal] {R R' M M' W : C}

/-- The image of a map of twists transposes the image of the map twisted by. -/
theorem map_whiskerRight_mapPairing {e : R ⊗ M ⟶ W} {e' : R' ⊗ M' ⟶ W} {f : R' ⟶ R} {g : M ⟶ M'}
    (h : f ▷ M ≫ e = R' ◁ g ≫ e') :
    F.map f ▷ F.obj M ≫ mapPairing F e = F.obj R' ◁ F.map g ≫ mapPairing F e' := by
  rw [mapPairing, mapPairing, μ_natural_left_assoc, μ_natural_right_assoc, ← F.map_comp,
    ← F.map_comp, h]

/-- **Maps of twists carry the maps at points to those at the images of the points.** -/
theorem map_comp_pairingValue_mapPairing {e : R ⊗ M ⟶ W} {e' : R' ⊗ M' ⟶ W} {f : R' ⟶ R}
    {g : M ⟶ M'} (h : f ▷ M ≫ e = R' ◁ g ≫ e') (v : 𝟙_ E ⟶ F.obj M) :
    F.map f ≫ pairingValue (mapPairing F e) v =
      pairingValue (mapPairing F e') (v ≫ F.map g) :=
  comp_pairingValue_of_transpose _ _ (map_whiskerRight_mapPairing F h) v

variable [Preadditive E] [MonoidalPreadditive E]

/-- **The maps at the forms**, and the maps of twists as sums. -/
theorem exists_twistForms {ι : Type*} [Preorder ι] (D : ι ⥤ C) {R : ι → C} {W : C}
    (e : ∀ a, R a ⊗ D.obj a ⟶ W) (he : ∀ a, IsTransposeUniversal (mapPairing F (e a)))
    (m : ∀ {a b : ι}, a ≤ b → (R b ⟶ R a))
    (hm : ∀ {a b} (h : a ≤ b), m h ▷ D.obj a ≫ e a = R b ◁ D.map (homOfLE h) ≫ e b)
    {Λ : Type*} {V Φ : ι → Type*} (app : ∀ a, Φ a → V a → Λ) (σ : Λ → (𝟙_ E ⟶ 𝟙_ E))
    (u : ∀ a, V a → (𝟙_ E ⟶ F.obj (D.obj a))) (ψ : ∀ a, Φ a → (F.obj (D.obj a) ⟶ 𝟙_ E))
    (huψ : ∀ a f v, u a v ≫ ψ a f = σ (app a f v)) :
    ∃ φ : ∀ a, Φ a → (F.obj W ⟶ F.obj (R a)),
      (∀ a f v, φ a f ≫ pairingValue (mapPairing F (e a)) (u a v) =
        (ρ_ (F.obj W)).inv ≫ F.obj W ◁ σ (app a f v) ≫ (ρ_ (F.obj W)).hom) ∧
      ∀ {a b} (h : a ≤ b) {k : ℕ} (f : Fin k → Φ a) (g : Fin k → V b),
        F.map (D.map (homOfLE h)) = ∑ l, ψ a (f l) ≫ u b (g l) →
          F.map (m h) = ∑ l, pairingValue (mapPairing F (e b)) (u b (g l)) ≫ φ a (f l) := by
  choose φ hφ using fun a (f : Φ a) => (he a).exists_formValue (ψ a f)
  refine ⟨φ, fun a f v => ?_, fun {a b} h k f g hg => ?_⟩
  · rw [formValue_comp_pairingValue (hφ a f), huψ]
  · exact (he a).eq_sum_pairingValue_comp (fun l => ψ a (f l)) (fun l => u b (g l))
      (fun l => φ a (f l)) (fun l => hφ a (f l)) hg (map_whiskerRight_mapPairing F (hm h))

end CategoryTheory

end
