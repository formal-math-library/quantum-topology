import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionOfCounit
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Split counits along equivalences

If the counit of an adjunction has, naturally, a kernel given by a shift and is split, the same
holds of an adjunction that corresponds to it under equivalences commuting with the shifts.  So
a computation in monoidal homotopy categories gives one in homotopy categories of underlying
infinity-categories.

See more: Riehl, *Category theory in context*, Proposition 4.4.6.

## Main results

* `CategoryTheory.Adjunction.exists_splitting_counit_of_transport`;
* `CategoryTheory.Adjunction.exists_splitting_unit_of_transport`: the same for a unit.
-/

namespace CategoryTheory.Adjunction

open Category

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Preadditive B] [Preadditive D] [HasShift B ℤ] [HasShift D ℤ]
  {F₀ : A ⥤ B} {G₀ : B ⥤ A} {F : C ⥤ D} {G : D ⥤ C} (adj₀ : F₀ ⊣ G₀) (adj : F ⊣ G)

/-- **Split counits go along equivalences.** -/
theorem exists_splitting_counit_of_transport {U : A ⥤ C} [U.IsEquivalence] {U' : B ⥤ D}
    [U'.IsEquivalence] [U'.Additive] [U'.CommShift ℤ] (α : U ⋙ F ≅ F₀ ⋙ U') (n : ℤ)
    (h : ∃ (ι : shiftFunctor D n ⟶ G ⋙ F) (w : ∀ x, ι.app x ≫ adj.counit.app x = 0),
      ∀ x, Nonempty (ShortComplex.mk _ _ (w x)).Splitting) :
    ∃ (ι : shiftFunctor B n ⟶ G₀ ⋙ F₀) (w : ∀ x, ι.app x ≫ adj₀.counit.app x = 0),
      ∀ x, Nonempty (ShortComplex.mk _ _ (w x)).Splitting := by
  obtain ⟨ι, w, hw⟩ := h
  choose φ hφ using show ∀ x, ∃ φ : U.obj (G₀.obj x) ≅ G.obj (U'.obj x),
      F.map φ.hom ≫ adj.counit.app (U'.obj x) = α.hom.app (G₀.obj x) ≫ U'.map (adj₀.counit.app x)
    from fun x => exists_iso_of_universal_counit adj _
      (bijective_transport_counit (U := U) (U' := U') adj₀ α x)
  have hφn : ∀ {x y : B} (f : x ⟶ y),
      U.map (G₀.map f) ≫ (φ y).hom = (φ x).hom ≫ G.map (U'.map f) := fun {x y} f => by
    apply (adj.homEquiv _ _).symm.injective
    have h₁ := α.hom.naturality_assoc (G₀.map f) (U'.map (adj₀.counit.app y))
    simp only [Functor.comp_map] at h₁
    rw [adj.homEquiv_counit, adj.homEquiv_counit, F.map_comp, F.map_comp, assoc, assoc, hφ,
      adj.counit_naturality, reassoc_of% hφ x, h₁, ← U'.map_comp, ← U'.map_comp]
    exact congrArg (fun m => _ ≫ U'.map m) (adj₀.counit.naturality f)
  let θ : (G₀ ⋙ F₀) ⋙ U' ≅ U' ⋙ G ⋙ F :=
    NatIso.ofComponents (fun x => (α.app (G₀.obj x)).symm ≪≫ F.mapIso (φ x)) fun {x y} f => by
      have h₁ := α.inv.naturality_assoc (G₀.map f) (F.map (φ y).hom)
      simp only [Functor.comp_map] at h₁
      simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom, Functor.comp_map,
        assoc, h₁, ← F.map_comp, hφn f]
  have hθ : ∀ x, θ.hom.app x ≫ adj.counit.app (U'.obj x) = U'.map (adj₀.counit.app x) := fun x => by
    simp [θ, hφ x]
  let ι' : shiftFunctor B n ⋙ U' ⟶ (G₀ ⋙ F₀) ⋙ U' :=
    (U'.commShiftIso n).hom ≫ Functor.whiskerLeft U' ι ≫ θ.inv
  let ι₀ : shiftFunctor B n ⟶ G₀ ⋙ F₀ :=
    ((Functor.whiskeringRight B B D).obj U').preimage ι'
  have hι : ∀ x, U'.map (ι₀.app x) = ι'.app x := fun x =>
    congr_app (((Functor.whiskeringRight B B D).obj U').map_preimage ι') x
  have hθ' : ∀ x, θ.inv.app x ≫ U'.map (adj₀.counit.app x) = adj.counit.app (U'.obj x) := fun x =>
    (congrArg (_ ≫ ·) (hθ x).symm).trans (θ.inv_hom_id_app_assoc x _)
  have w₀ : ∀ x, ι₀.app x ≫ adj₀.counit.app x = 0 := fun x => U'.map_injective (by
    simp [hι, ι', hθ', w (U'.obj x)])
  refine ⟨ι₀, w₀, fun x => ?_⟩
  obtain ⟨S⟩ := hw (U'.obj x)
  refine ⟨⟨U'.preimage (θ.hom.app x ≫ S.r ≫ (U'.commShiftIso n).inv.app x),
    U'.preimage (S.s ≫ θ.inv.app x), U'.map_injective ?_, U'.map_injective ?_,
    U'.map_injective ?_⟩⟩
  · have h₁ : ι.app (U'.obj x) ≫ S.r = 𝟙 _ := S.f_r
    simp [hι, ι', reassoc_of% h₁]
  · have h₁ : S.s ≫ adj.counit.app (U'.obj x) = 𝟙 _ := S.s_g
    simp [hθ', h₁]
  · have h₁ := congrArg (fun m => θ.hom.app x ≫ m ≫ θ.inv.app x) S.id
    simp at h₁
    simp [hι, ι', ← hθ x]
    exact h₁

variable [Preadditive A] [Preadditive C]

omit [Preadditive B] [Preadditive D] [HasShift B ℤ] [HasShift D ℤ] in
/-- **Split units go along equivalences.** -/
theorem exists_splitting_unit_of_transport {U : A ⥤ C} [U.IsEquivalence] [U.Additive] {U' : B ⥤ D}
    [U'.Full] [U'.Faithful] (α : U ⋙ F ≅ F₀ ⋙ U') {x N : A}
    (h : ∃ (p : G₀.obj (F₀.obj x) ⟶ x) (r : G₀.obj (F₀.obj x) ⟶ N) (i : N ⟶ G₀.obj (F₀.obj x)),
      adj₀.unit.app x ≫ p = 𝟙 x ∧ i ≫ r = 𝟙 N ∧
        (p ≫ adj₀.unit.app x : _ ⟶ G₀.obj (F₀.obj x)) + r ≫ i = 𝟙 _) :
    ∃ (p : G.obj (F.obj (U.obj x)) ⟶ U.obj x) (r : G.obj (F.obj (U.obj x)) ⟶ U.obj N)
      (i : U.obj N ⟶ G.obj (F.obj (U.obj x))),
      adj.unit.app (U.obj x) ≫ p = 𝟙 _ ∧ i ≫ r = 𝟙 _ ∧
        (p ≫ adj.unit.app (U.obj x) : _ ⟶ G.obj (F.obj (U.obj x))) + r ≫ i = 𝟙 _ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : U.obj (G₀.obj (F₀.obj x)) ≅ G.obj (U'.obj (F₀.obj x)),
      F.map φ.hom ≫ adj.counit.app (U'.obj (F₀.obj x)) =
        α.hom.app (G₀.obj (F₀.obj x)) ≫ U'.map (adj₀.counit.app (F₀.obj x)) :=
    exists_iso_of_universal_counit adj _
      (bijective_transport_counit (U := U) (U' := U') adj₀ α (F₀.obj x))
  obtain ⟨p, r, i, hp, hr, hs⟩ := h
  let Φ : U.obj (G₀.obj (F₀.obj x)) ≅ G.obj (F.obj (U.obj x)) :=
    φ ≪≫ G.mapIso (α.app x).symm
  have hu : U.map (adj₀.unit.app x) ≫ Φ.hom = adj.unit.app (U.obj x) := by
    apply (adj.homEquiv _ _).symm.injective
    have h₁ := α.hom.naturality_assoc (adj₀.unit.app x) (U'.map (adj₀.counit.app (F₀.obj x)))
    simp only [Functor.comp_map, Functor.id_obj, Functor.comp_obj] at h₁
    simp only [adj.homEquiv_counit, Φ, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      F.map_comp, Category.assoc, adj.counit_naturality, reassoc_of% hφ]
    rw [reassoc_of% h₁, ← U'.map_comp_assoc, adj₀.left_triangle_components]
    simp
  refine ⟨Φ.inv ≫ U.map p, Φ.inv ≫ U.map r, U.map i ≫ Φ.hom, ?_, ?_, ?_⟩
  · simp [← hu, ← U.map_comp, hp]
  · simp [← U.map_comp, hr]
  · have h₁ := congrArg (fun m => Φ.inv ≫ U.map m ≫ Φ.hom) hs
    simp only [U.map_add, U.map_comp, U.map_id, Preadditive.comp_add, Preadditive.add_comp, assoc,
      id_comp, Iso.inv_hom_id] at h₁
    simpa [← hu] using h₁

end CategoryTheory.Adjunction
