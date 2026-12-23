import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.BraidValue
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.ReadValues
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.Values

/-!
# Cells of pairs of pants as values between lists

Let circles be composites of states with an elbow in the source of a pseudofunctor, and let two
states differ from each other and from a folded elbow by endomorphisms of the middle object. Then
the counit of the folded elbow with the elbow, whiskered between these isomorphisms, is a value
from a list of two circles to a list of one; dually for a unit.

## Main results

* `CobordismLow.Generation.isListValue_pair_singleton`,
  `CobordismLow.Generation.isListValue_singleton_pair`.
* `CobordismLow.Generation.exists_product_isListValue`,
  `CobordismLow.Generation.exists_coproduct_isListValue`.
-/

open CategoryTheory Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

noncomputable section

namespace CobordismLow.Generation

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  [Bicategory.Strict C] {F : Pseudofunctor B C} {u : B} {ι : Type*}

omit [Bicategory.Strict C] in
/-- An image between isomorphic 1-morphisms, read through their values, is the conjugate. -/
theorem map₂_conj {P P' Q' Q : u ⟶ u} (A : P ⟶ P') (g : P' ⟶ Q') (r : Q ≅ Q')
    {X Y : F.obj u ⟶ F.obj u} {a : F.map P' ⟶ X} (i : F.map Q' ≅ Y) {θ : X ⟶ Y}
    (hg : F.map₂ g = a ≫ θ ≫ i.inv) :
    F.map₂ (A ≫ g ≫ r.inv) ≫ F.map₂ r.hom ≫ i.hom = (F.map₂ A ≫ a) ≫ θ := by
  rw [← F.map₂_comp_assoc]
  simp [hg]

section Lists

variable {σ : ι → (u ⟶ u)} {c : ι → (F.obj u ⟶ F.obj u)} {e : ∀ x, F.map (σ x) ≅ c x}

/-- A value from a composite of two members to a member is a value between their lists. -/
theorem isListValue_pair_singleton {x y z : ι} {θ : c x ≫ c y ⟶ c z}
    (h : IsReadValue (compValueIso (e x) (e y)) (e z) θ) : IsListValue F σ e θ := by
  obtain ⟨g, hg⟩ := h
  refine ⟨[x, y], [z], by simp [listHom], by simp [listHom],
    σ x ◁ (ρ_ (σ y)).hom ≫ g ≫ (ρ_ (σ z)).inv, ?_⟩
  have hz : (listIso F σ e [z]).hom ≫ eqToHom (by simp [listHom] : listHom c [z] = c z) =
      F.map₂ (ρ_ (σ z)).hom ≫ (e z).hom :=
    congrArg Iso.hom (listIso_singleton (e := e) z)
  rw [← cancel_mono ((listIso F σ e [z]).hom ≫
    eqToHom (by simp [listHom] : listHom c [z] = c z))]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [hz, reassoc_of% (listIso_pair (F := F) (σ := σ) (e := e) x y)]
  exact map₂_conj _ g (ρ_ (σ z)) (e z) hg

/-- A value from a member to a composite of two members is a value between their lists. -/
theorem isListValue_singleton_pair {x y z : ι} {θ : c x ⟶ c y ≫ c z}
    (h : IsReadValue (e x) (compValueIso (e y) (e z)) θ) : IsListValue F σ e θ := by
  obtain ⟨g, hg⟩ := h
  refine ⟨[x], [y, z], by simp [listHom], by simp [listHom],
    (ρ_ (σ x)).hom ≫ g ≫ σ y ◁ (ρ_ (σ z)).inv, ?_⟩
  have hx : (listIso F σ e [x]).hom ≫ eqToHom (by simp [listHom] : listHom c [x] = c x) =
      F.map₂ (ρ_ (σ x)).hom ≫ (e x).hom :=
    congrArg Iso.hom (listIso_singleton (e := e) x)
  rw [← cancel_mono ((listIso F σ e [y, z]).hom ≫
    eqToHom (by simp [listHom] : listHom c [y, z] = c y ≫ c z))]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  rw [listIso_pair y z, reassoc_of% hx]
  exact (map₂_conj (ρ_ (σ x)).hom g (whiskerLeftIso (σ y) (ρ_ (σ z)))
    (compValueIso (e y) (e z)) hg)

end Lists

variable {p : B} {s : ι → (u ⟶ p)} {e₀ : p ⟶ u} {S : ι → (F.obj u ⟶ F.obj p)}
  {E : F.obj p ⟶ F.obj u} (es : ∀ n, F.map (s n) ≅ S n) (ee : F.map e₀ ≅ E) {t : p ⟶ p}
  {Q : F.obj p ⟶ F.obj p}

/-- The counit of a left adjoint of the elbow between isomorphisms of states gives a value from
two circles to one. -/
theorem exists_product_isListValue (et : F.map t ≅ Q) {x y z : ι}
    {l : u ⟶ p} {L : F.obj u ⟶ F.obj p}
    (el : F.map l ≅ L) (ε : e₀ ≫ l ⟶ 𝟙 p) (adj : L ⊣ E)
    (hε : F.map₂ ε ≫ (F.mapId p).hom = (compValueIso ee el).hom ≫ adj.counit)
    (σ₁ : s y ≅ l ≫ t) (σ₂ : s x ≫ t ≅ s z) :
    ∃ (J : S y ≅ L ≫ Q) (I : S x ≫ Q ≅ S z),
      IsListValue F (fun n ↦ s n ≫ e₀) (circleIso es ee)
        ((α_ (S x) E (S y ≫ E)).hom ≫ S x ◁ (α_ E (S y) E).inv ≫
          S x ◁ adj.homEquiv₁ J.hom ▷ E ≫ (α_ (S x) Q E).inv ≫ I.hom ▷ E) := by
  refine ⟨(es y).symm ≪≫ F.map₂Iso σ₁ ≪≫ compValueIso el et,
    (compValueIso (es x) et).symm ≪≫ F.map₂Iso σ₂ ≪≫ es z, isListValue_pair_singleton ?_⟩
  have hJ := isReadValue_map₂ (es y) (compValueIso el et) σ₁.hom
  have hI := isReadValue_map₂ (compValueIso (es x) et) (es z) σ₂.hom
  have hm : IsReadValue (compValueIso ee (es y)) et
      (adj.homEquiv₁ ((es y).inv ≫ F.map₂ σ₁.hom ≫ (compValueIso el et).hom)) := by
    rw [Adjunction.homEquiv₁_apply]
    exact (IsReadValue.whiskerLeft ee hJ).comp ((isReadValue_associator_inv ee el et).comp
      ((IsReadValue.whiskerRight et (isReadValue_of_eq ε hε)).comp (isReadValue_leftUnitor et)))
  exact (isReadValue_associator (es x) ee (compValueIso (es y) ee)).comp
    ((IsReadValue.whiskerLeft (es x) (isReadValue_associator_inv ee (es y) ee)).comp
      ((IsReadValue.whiskerLeft (es x) (IsReadValue.whiskerRight ee hm)).comp
        ((isReadValue_associator_inv (es x) et ee).comp (IsReadValue.whiskerRight ee hI))))

/-- The unit of a right adjoint of the elbow between isomorphisms of states gives a value from
one circle to two. -/
theorem exists_coproduct_isListValue (et : F.map t ≅ Q) {x y z : ι}
    {r : u ⟶ p} {R : F.obj u ⟶ F.obj p}
    (er : F.map r ≅ R) (η : 𝟙 p ⟶ e₀ ≫ r) (adj : E ⊣ R)
    (hη : F.map₂ η ≫ (compValueIso ee er).hom = (F.mapId p).hom ≫ adj.unit)
    (σ₁ : r ≫ t ≅ s z) (σ₂ : s x ≅ s y ≫ t) :
    ∃ (J : R ≫ Q ≅ S z) (I : S x ≅ S y ≫ Q),
      IsListValue F (fun n ↦ s n ≫ e₀) (circleIso es ee)
        (I.hom ▷ E ≫ (α_ (S y) Q E).hom ≫ S y ◁ adj.homEquiv₁.symm J.hom ▷ E ≫
          S y ◁ (α_ E (S z) E).hom ≫ (α_ (S y) E (S z ≫ E)).inv) := by
  refine ⟨(compValueIso er et).symm ≪≫ F.map₂Iso σ₁ ≪≫ es z,
    (es x).symm ≪≫ F.map₂Iso σ₂ ≪≫ compValueIso (es y) et, isListValue_singleton_pair ?_⟩
  have hJ := isReadValue_map₂ (compValueIso er et) (es z) σ₁.hom
  have hI := isReadValue_map₂ (es x) (compValueIso (es y) et) σ₂.hom
  have hm : IsReadValue et (compValueIso ee (es z))
      (adj.homEquiv₁.symm ((compValueIso er et).inv ≫ F.map₂ σ₁.hom ≫ (es z).hom)) := by
    rw [Adjunction.homEquiv₁_symm_apply]
    exact (isReadValue_leftUnitor_inv et).comp ((IsReadValue.whiskerRight et
      (isReadValue_of_eq η hη)).comp ((isReadValue_associator ee er et).comp
        (IsReadValue.whiskerLeft ee hJ)))
  exact (IsReadValue.whiskerRight ee hI).comp ((isReadValue_associator (es y) et ee).comp
    ((IsReadValue.whiskerLeft (es y) (IsReadValue.whiskerRight ee hm)).comp
      ((IsReadValue.whiskerLeft (es y) (isReadValue_associator ee (es z) ee)).comp
        (isReadValue_associator_inv (es y) ee (compValueIso (es z) ee)))))

end CobordismLow.Generation
