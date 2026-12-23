import Canon.Lemmas.CategoryTheory.FiberedCategory.SectionArrows
import Canon.Lemmas.CategoryTheory.Monoidal.PairingValues

/-!
# Transport of the values of pairings

Transport of maps out of the values of sections respects composites.  If the comparisons of two
monoidal evaluations lift to the natural arrows of a monoidal category with monoidal projections
to both, squares at points give squares at the values of pairings at these points.

## Main results

* `CategoryTheory.SectionArrows.transportMap_composite`: transport of composites.
* `CategoryTheory.map_pairingValue_square`: squares at values of pairings.
-/

universe v v₁ v₂ v₃ v₄ v₅ v₆ u u₁ u₂ u₃ u₄ u₅ u₆

noncomputable section

namespace CategoryTheory

open Category MonoidalCategory Functor.LaxMonoidal

/-- Transport respects composites through a further section with cocartesian arrows. -/
theorem SectionArrows.transportMap_composite {C : Type u} [Category.{v} C] {𝒳 : Type u₁}
    [Category.{v₁} 𝒳] {E : C → Type u₂} [∀ c, Category.{v₂} (E c)] {S : Type u₃}
    [Category.{v₃} S] {π : 𝒳 ⥤ C} {κ : ∀ c, E c ⥤ 𝒳} {G : ∀ c, S ⥤ E c}
    (T : SectionArrows π κ G) (hκ : ∀ c, π.IsFibreModel c (κ c)) {x y : S}
    (hx : ∀ {c d : C} (θ : c ⟶ d), π.IsStronglyCocartesian θ ((T.arrow θ).app x))
    (hy : ∀ {c d : C} (θ : c ⟶ d), π.IsStronglyCocartesian θ ((T.arrow θ).app y))
    {c d : C} (θ : c ⟶ d) (M : S) (f : (G c).obj x ⟶ (G c).obj y)
    (g : (G c).obj y ⟶ (G c).obj M) :
    T.transportMap hκ hx θ M (f ≫ g) =
      T.transportMap hκ hx θ y f ≫ T.transportMap hκ hy θ M g :=
  T.transportMap_eq hκ hx (by
    rw [Functor.map_comp, assoc, T.map_comp_arrow hκ hy θ, ← assoc, T.map_comp_arrow hκ hx θ,
      assoc, Functor.map_comp])

variable {S : Type u₄} [Category.{v₄} S] [MonoidalCategory S] {R M W : S}
  {H : Type u₅} [Category.{v₅} H] [MonoidalCategory H]
  {A : Type u₆} [Category.{v₆} A] [MonoidalCategory A]
  (ρ : S ⥤ H) [ρ.Monoidal] {ρ₀ : H ⥤ A} [ρ₀.Monoidal] {G₀ : S ⥤ A} [G₀.Monoidal]

/-- A monoidal transformation to an evaluation carries the value of a pairing at a point to that
at the corresponding point. -/
theorem map_pairingValue_comp_app (α : ρ ⋙ ρ₀ ⟶ G₀) [NatTrans.IsMonoidal α] (e : R ⊗ M ⟶ W)
    (w : ρ.obj (𝟙_ S) ⟶ ρ.obj M) (u : G₀.obj (𝟙_ S) ⟶ G₀.obj M)
    (h : ρ₀.map w ≫ α.app M = α.app (𝟙_ S) ≫ u) :
    ρ₀.map (pairingValue (mapPairing ρ e) (ε ρ ≫ w)) ≫ α.app W =
      α.app R ≫ pairingValue (mapPairing G₀ e) (ε G₀ ≫ u) := by
  have he : mapPairing (ρ ⋙ ρ₀) e = mapPairing ρ₀ (mapPairing ρ e) := by
    simp [mapPairing]
  have hu : (ε ρ₀ ≫ ρ₀.map (ε ρ ≫ w)) ≫ α.app M = ε G₀ ≫ u := by
    rw [← NatTrans.IsMonoidal.unit (τ := α), assoc, assoc, ← h]
    simp
  rw [map_pairingValue, ← he, ← hu]
  exact (comp_pairingValue _ _ _ (whiskerRight_comp_mapPairing _ α e) _).symm

variable {A' : Type u₂} [Category.{v₂} A'] [MonoidalCategory A'] {ρ₁ : H ⥤ A'} [ρ₁.Monoidal]
  {G₁ : S ⥤ A'} [G₁.Monoidal] {𝒳 : Type u₁} [Category.{v₁} 𝒳] {K₀ : A ⥤ 𝒳} {K₁ : A' ⥤ 𝒳}

/-- **Squares at points give squares at the values of pairings.** -/
theorem map_pairingValue_square [ρ₀.Full] (α₀ : ρ ⋙ ρ₀ ≅ G₀) [NatTrans.IsMonoidal α₀.hom]
    (α₁ : ρ ⋙ ρ₁ ≅ G₁) [NatTrans.IsMonoidal α₁.hom] (a : G₀ ⋙ K₀ ⟶ G₁ ⋙ K₁)
    (σ : ρ₀ ⋙ K₀ ⟶ ρ₁ ⋙ K₁)
    (hσ : ∀ X, K₀.map (α₀.hom.app X) ≫ a.app X = σ.app (ρ.obj X) ≫ K₁.map (α₁.hom.app X))
    (e : R ⊗ M ⟶ W) (v₀ : G₀.obj (𝟙_ S) ⟶ G₀.obj M) (v₁ : G₁.obj (𝟙_ S) ⟶ G₁.obj M)
    (hv : K₀.map v₀ ≫ a.app M = a.app (𝟙_ S) ≫ K₁.map v₁)
    (huniq : ∀ u u' : G₁.obj (𝟙_ S) ⟶ G₁.obj M,
      a.app (𝟙_ S) ≫ K₁.map u = a.app (𝟙_ S) ≫ K₁.map u' → u = u') :
    K₀.map (pairingValue (mapPairing G₀ e) (ε G₀ ≫ v₀)) ≫ a.app W =
      a.app R ≫ K₁.map (pairingValue (mapPairing G₁ e) (ε G₁ ≫ v₁)) := by
  obtain ⟨w, hw⟩ := ρ₀.map_surjective (α₀.hom.app (𝟙_ S) ≫ v₀ ≫ α₀.inv.app M)
  have key : ∀ {X Y : S} (m : ρ.obj X ⟶ ρ.obj Y) (m₀ : G₀.obj X ⟶ G₀.obj Y)
      (m₁ : G₁.obj X ⟶ G₁.obj Y), ρ₀.map m ≫ α₀.hom.app Y = α₀.hom.app X ≫ m₀ →
      ρ₁.map m ≫ α₁.hom.app Y = α₁.hom.app X ≫ m₁ →
      K₀.map m₀ ≫ a.app Y = a.app X ≫ K₁.map m₁ := fun {X Y} m m₀ m₁ h₀ h₁ => by
    rw [← cancel_epi (K₀.map (α₀.hom.app X)), ← Functor.map_comp_assoc, ← h₀,
      Functor.map_comp_assoc, hσ, reassoc_of% hσ, ← Functor.map_comp, ← h₁, Functor.map_comp,
      ← assoc, ← assoc]
    exact congrArg (· ≫ K₁.map (α₁.hom.app Y)) (σ.naturality m)
  have h₀ : ρ₀.map w ≫ α₀.hom.app M = α₀.hom.app (𝟙_ S) ≫ v₀ := by simp [hw]
  have h₁ : ρ₁.map w ≫ α₁.hom.app M = α₁.hom.app (𝟙_ S) ≫ v₁ := by
    let u₁ := α₁.inv.app (𝟙_ S) ≫ ρ₁.map w ≫ α₁.hom.app M
    have hu : ρ₁.map w ≫ α₁.hom.app M = α₁.hom.app (𝟙_ S) ≫ u₁ := by simp [u₁]
    rw [hu, huniq u₁ v₁ ((key w v₀ u₁ h₀ hu).symm.trans hv)]
  exact key _ _ _ (map_pairingValue_comp_app ρ α₀.hom e w v₀ h₀)
    (map_pairingValue_comp_app ρ α₁.hom e w v₁ h₁)

end CategoryTheory
