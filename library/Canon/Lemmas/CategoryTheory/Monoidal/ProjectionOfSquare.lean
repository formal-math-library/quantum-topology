import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionOfCounit
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Projection maps carried along a square of monoidal functors

In a square of strong monoidal functors, commuting up to a monoidal isomorphism, a map whose
adjunct is the image of `e` tensored with an identity gives a projection map in the lower row, and
is invertible exactly when that is.  The upper corners may be categories of diagrams and the
vertical functors evaluations, so this reads the components of a projection transformation.

## Main results

* `CategoryTheory.exists_projection_of_square`: the projection map in the lower row.
* `CategoryTheory.isIso_iff_of_universal`: maps with the same adjunct are invertible together.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory

variable {E E' C D : Type*} [Category* E] [Category* E'] [Category* C] [Category* D]
  [MonoidalCategory E] [MonoidalCategory E'] [MonoidalCategory C] [MonoidalCategory D]
  {S : E ⥤ C} {S' : E' ⥤ D} {Φ' : E ⥤ E'} {Φ : C ⥤ D}
  [S.Monoidal] [S'.Monoidal] [Φ'.Monoidal] [Φ.Monoidal]
  (α : S ⋙ Φ ≅ Φ' ⋙ S') [NatTrans.IsMonoidal α.hom]

/-- The comparison of a square of monoidal functors on a tensor product. -/
theorem map_μ_comp_square (R B : E) :
    Φ.map (μ S R B) ≫ α.hom.app (R ⊗ B) =
      δ Φ (S.obj R) (S.obj B) ≫ (α.hom.app R ⊗ₘ α.hom.app B) ≫
        μ S' (Φ'.obj R) (Φ'.obj B) ≫ S'.map (μ Φ' R B) := by
  have h := NatTrans.IsMonoidal.tensor (τ := α.hom) R B
  simp only [Functor.comp_obj, comp_μ, Category.assoc] at h
  rw [← h, Functor.Monoidal.δ_μ_assoc]

/-- A map adjunct to the image of `e` tensored with an identity gives a projection map at the
images of the objects. -/
theorem exists_projection_of_square {M : E'} {R B : E} {T : C} (e : Φ'.obj R ⟶ M)
    (cT : Φ.obj T ⟶ S'.obj (M ⊗ Φ'.obj B))
    (hT : ∀ V, Function.Bijective fun x : V ⟶ T => Φ.map x ≫ cT)
    (t : S.obj (R ⊗ B) ⟶ T)
    (ht : Φ.map t ≫ cT = α.hom.app _ ≫ S'.map (δ Φ' R B ≫ e ▷ Φ'.obj B)) :
    ∃ (d : S.obj R ⊗ S.obj B ⟶ T) (c' : Φ.obj T ⟶ S'.obj M ⊗ Φ.obj (S.obj B)),
      (∀ V, Function.Bijective fun x : V ⟶ T => Φ.map x ≫ c') ∧
      Φ.map d ≫ c' = δ Φ (S.obj R) (S.obj B) ≫ (α.hom.app R ≫ S'.map e) ▷ Φ.obj (S.obj B) ∧
      (IsIso d ↔ IsIso t) := by
  let i : S'.obj (M ⊗ Φ'.obj B) ≅ S'.obj M ⊗ Φ.obj (S.obj B) :=
    (Functor.Monoidal.μIso S' M (Φ'.obj B)).symm ≪≫ whiskerLeftIso _ (α.app B).symm
  refine ⟨μ S R B ≫ t, cT ≫ i.hom, fun V => ?_, ?_,
    ⟨fun _ => IsIso.of_isIso_comp_left (μ S R B) t, fun _ => inferInstance⟩⟩
  · suffices h : (fun x : V ⟶ T => Φ.map x ≫ cT ≫ i.hom) =
        ⇑i.homToEquiv ∘ fun x => Φ.map x ≫ cT from h ▸ i.homToEquiv.bijective.comp (hT V)
    exact funext fun x => (Category.assoc _ _ _).symm
  · rw [Functor.map_comp, Category.assoc, reassoc_of% ht, reassoc_of% (map_μ_comp_square α R B)]
    have h₁ : S'.map (μ Φ' R B) ≫ S'.map (δ Φ' R B ≫ e ▷ Φ'.obj B) ≫ δ S' M (Φ'.obj B) =
        δ S' _ _ ≫ S'.map e ▷ S'.obj (Φ'.obj B) := by
      rw [← S'.map_comp_assoc, Functor.Monoidal.μ_δ_assoc, δ_natural_left]
    simp only [i, Iso.trans_hom, Iso.symm_hom, Functor.Monoidal.μIso_inv, whiskerLeftIso_hom,
      Iso.app_inv]
    rw [reassoc_of% h₁, Functor.Monoidal.μ_δ_assoc, ← whisker_exchange, tensorHom_def,
      Category.assoc]
    simp only [Functor.comp_obj, ← MonoidalCategory.whiskerLeft_comp_assoc,
      Iso.hom_inv_id_app, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      MonoidalCategory.comp_whiskerRight]

omit [S.Monoidal] [S'.Monoidal] [Φ'.Monoidal] in
/-- A projection map stays one when its objects are identified with others. -/
theorem exists_projection_of_eqToHom {R R₀ B B₀ T : C} {A A₀ : D} (hR : R = R₀) (hB : B = B₀)
    (hA : A = A₀) {c : Φ.obj R ⟶ A} {c₀ : Φ.obj R₀ ⟶ A₀}
    (hc : c = eqToHom (congrArg Φ.obj hR) ≫ c₀ ≫ eqToHom hA.symm)
    {d : R ⊗ B ⟶ T} {c' : Φ.obj T ⟶ A ⊗ Φ.obj B}
    (hc' : ∀ V, Function.Bijective fun x : V ⟶ T => Φ.map x ≫ c')
    (hd : Φ.map d ≫ c' = δ Φ R B ≫ c ▷ Φ.obj B) :
    ∃ (d₀ : R₀ ⊗ B₀ ⟶ T) (c₀' : Φ.obj T ⟶ A₀ ⊗ Φ.obj B₀),
      (∀ V, Function.Bijective fun x : V ⟶ T => Φ.map x ≫ c₀') ∧
      Φ.map d₀ ≫ c₀' = δ Φ R₀ B₀ ≫ c₀ ▷ Φ.obj B₀ ∧ (IsIso d₀ ↔ IsIso d) := by
  subst hR hB hA
  obtain rfl : c = c₀ := hc.trans ((Category.id_comp _).trans (Category.comp_id _))
  exact ⟨d, c', hc', hd, Iff.rfl⟩

omit [MonoidalCategory C] [MonoidalCategory D] [Φ.Monoidal] in
/-- Maps with the same adjunct are invertible together, whichever universal maps are used. -/
theorem isIso_iff_of_universal {X R₁ R₂ : C} {Y : D} (u₁ : Φ.obj R₁ ⟶ Y) (u₂ : Φ.obj R₂ ⟶ Y)
    (h₁ : ∀ V, Function.Bijective fun x : V ⟶ R₁ => Φ.map x ≫ u₁)
    (h₂ : ∀ V, Function.Bijective fun x : V ⟶ R₂ => Φ.map x ≫ u₂) (x₁ : X ⟶ R₁) (x₂ : X ⟶ R₂)
    (h : Φ.map x₁ ≫ u₁ = Φ.map x₂ ≫ u₂) : IsIso x₁ ↔ IsIso x₂ := by
  obtain ⟨k, hk⟩ := (h₂ R₁).2 u₁
  obtain ⟨l, hl⟩ := (h₁ R₂).2 u₂
  dsimp only at hk hl
  have : IsIso k := ⟨l, (h₁ R₁).1 (by simp [hl, hk]), (h₂ R₂).1 (by simp [hl, hk])⟩
  obtain rfl : x₁ ≫ k = x₂ := (h₂ X).1 (by simp [hk, h])
  exact ⟨fun _ => inferInstance, fun _ => IsIso.of_isIso_comp_right x₁ k⟩

end CategoryTheory
