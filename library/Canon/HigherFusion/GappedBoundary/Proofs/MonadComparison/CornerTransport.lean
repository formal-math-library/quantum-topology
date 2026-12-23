import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.CornerUnit
import Canon.HigherFusion.GappedBoundary.Proofs.MonadComparison.KuennethArrows

/-!
# Corners of retracts along squares of functors

A square of functors of two variables carries the natural endomorphism given by an endomorphism
of a right unit to the one given by its image, whatever the comparisons with the identities.  A
square with equivalences at the first variable and at the values carries the unique arrow in the
corner of a retract to the image of the retract.

## Main results

* `HigherFusion.map_rightCorner_app`: the image of the endomorphism.
* `HigherFusion.existsUnique_corner_of_squares`: the corner along a square.
-/

open CategoryTheory

noncomputable section

namespace HigherFusion

/-- Three squares side by side. -/
theorem comp_three_squares {A : Type*} [Category A] {a b c d a' b' c' d' : A} {m : a ⟶ a'}
    {m₁ : b ⟶ b'} {m₂ : c ⟶ c'} {m₃ : d ⟶ d'} {s : a ⟶ b} {t : b ⟶ c} {u : c ⟶ d} {s' : a' ⟶ b'}
    {t' : b' ⟶ c'} {u' : c' ⟶ d'} (h₁ : m ≫ s' = s ≫ m₁) (h₂ : m₁ ≫ t' = t ≫ m₂)
    (h₃ : m₂ ≫ u' = u ≫ m₃) : m ≫ s' ≫ t' ≫ u' = (s ≫ t ≫ u) ≫ m₃ := by
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃, Category.assoc, Category.assoc]

variable {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']

/-- **A square carries the endomorphism of a right unit to that of its image.** -/
theorem map_rightCorner_app {F : C × D ⥤ C} {F' : C' × D' ⥤ C'} (U : C ⥤ C') (V : D ⥤ D')
    (sq : F ⋙ U ≅ U.prod V ⋙ F') {d : D} {d' : D'} (jd : V.obj d ≅ d')
    (ρ : Prod.sectL C d ⋙ F ≅ 𝟭 C) (ρ' : Prod.sectL C' d' ⋙ F' ≅ 𝟭 C') (e : d ⟶ d) (x : C) :
    U.map ((rightCorner ρ e).app x) =
      (rightCorner ρ' (jd.inv ≫ V.map e ≫ jd.hom)).app (U.obj x) := by
  let i : F'.obj (U.obj x, d') ≅ U.obj x :=
    F'.mapIso ((Iso.refl (U.obj x)).prod jd.symm) ≪≫ (sq.app (x, d)).symm ≪≫
      U.mapIso (ρ.app x)
  refine Eq.trans ?_ (eq_rightCorner_app ρ' _ i)
  rw [eq_comm, Iso.inv_comp_eq]
  refine comp_three_squares (m₁ := F'.map (Prod.mkHom (U.map (𝟙 x)) (V.map e)))
    (m₂ := U.map (F.map (Prod.mkHom (𝟙 x) e))) ?_ (sq.inv.naturality (Prod.mkHom (𝟙 x) e)) ?_
  · exact (F'.map_comp _ _).symm.trans ((congrArg F'.map (Prod.ext (by simp) (by simp))).trans
      (F'.map_comp _ _))
  · rw [← eq_rightCorner_app ρ e (ρ.app x)]
    exact (U.map_comp _ _).symm.trans
      ((congrArg U.map (Iso.hom_inv_id_assoc (ρ.app x) _).symm).trans (U.map_comp _ _))

variable {E E' : Type*} [Category E] [Category E']

/-- **The corner of a retract along a square.** -/
theorem existsUnique_corner_of_squares (Φ : C × D ⥤ E) (Φ' : C' × D' ⥤ E') (T₁ : C ⥤ C')
    (T₂ : D ⥤ D') (T₃ : E ⥤ E') [T₃.IsEquivalence]
    (sq : Φ ⋙ T₃ ≅ T₁.prod T₂ ⋙ Φ') {y₀ y : D} [(Prod.sectL C y₀ ⋙ Φ).Full]
    [(Prod.sectL C y₀ ⋙ Φ).Faithful] (i : y₀ ⟶ y) (r : y ⟶ y₀) (hir : i ≫ r = 𝟙 y₀) {b : D'}
    (j : T₂.obj y ≅ b) (ε : 𝟭 E' ⟶ 𝟭 E')
    (hε : ∀ a, ε.app (Φ'.obj (a, b)) =
      Φ'.map (Prod.mkHom (𝟙 a) (j.inv ≫ T₂.map (r ≫ i) ≫ j.hom)))
    (G : C ⥤ E') (k : G ≅ T₁ ⋙ Prod.sectL C' b ⋙ Φ') (P Q : C) (g : G.obj P ⟶ G.obj Q) :
    ∃! f : P ⟶ Q, ε.app (G.obj P) ≫ G.map f = ε.app (G.obj P) ≫ g := by
  let κ : ∀ a, T₃.obj (Φ.obj (a, y)) ≅ G.obj a := fun a =>
    sq.app (a, y) ≪≫ Φ'.mapIso ((Iso.refl (T₁.obj a)).prod j) ≪≫ (k.app a).symm
  have hκ : ∀ {a a' : C} (f : a ⟶ a'),
      T₃.map (Φ.map (Prod.mkHom f (𝟙 y))) ≫ (κ a').hom = (κ a).hom ≫ G.map f := fun {a a'} f =>
    comp_three_squares (sq.hom.naturality (Prod.mkHom f (𝟙 y)))
      (m₂ := Φ'.map (Prod.mkHom (T₁.map f) (𝟙 b)))
      ((Φ'.map_comp _ _).symm.trans ((congrArg Φ'.map (Prod.ext (by simp) (by simp))).trans
        (Φ'.map_comp _ _))) (k.inv.naturality f)
  have hp : ∀ a, T₃.map (Φ.map (Prod.mkHom (𝟙 a) (r ≫ i))) ≫ (κ a).hom =
      (κ a).hom ≫ ε.app (G.obj a) := fun a =>
    comp_three_squares (sq.hom.naturality (Prod.mkHom (𝟙 a) (r ≫ i)))
      (m₂ := Φ'.map (Prod.mkHom (𝟙 (T₁.obj a)) (j.inv ≫ T₂.map (r ≫ i) ≫ j.hom)))
      ((Φ'.map_comp _ _).symm.trans ((congrArg Φ'.map (Prod.ext (by simp) (by simp))).trans
        (Φ'.map_comp _ _)))
      ((congrArg (· ≫ k.inv.app a) (hε (T₁.obj a)).symm).trans (ε.naturality (k.inv.app a)).symm)
  have hee : ∀ a, ε.app (G.obj a) ≫ ε.app (G.obj a) = ε.app (G.obj a) := fun a => by
    rw [← cancel_epi (κ a).hom, ← reassoc_of% hp a, ← hp a, ← T₃.map_comp_assoc, ← Φ.map_comp,
      mkHom_comp]
    simp [reassoc_of% hir]
  let f₀ := T₃.preimage ((κ P).hom ≫ ε.app (G.obj P) ≫ g ≫ (κ Q).inv)
  have hf₀ : T₃.map f₀ = (κ P).hom ≫ ε.app (G.obj P) ≫ g ≫ (κ Q).inv := T₃.map_preimage _
  have hl : Φ.map (Prod.mkHom (𝟙 P) (r ≫ i)) ≫ f₀ = f₀ := T₃.map_injective (by
    rw [T₃.map_comp, hf₀, reassoc_of% hp P, reassoc_of% hee P])
  have hr : f₀ ≫ Φ.map (Prod.mkHom (𝟙 Q) (r ≫ i)) = f₀ := T₃.map_injective (by
    rw [← cancel_mono (κ Q).hom, T₃.map_comp, hf₀]
    simp only [Category.assoc, hp Q, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    have hn : g ≫ ε.app (G.obj Q) = ε.app (G.obj P) ≫ g := ε.naturality g
    rw [hn, reassoc_of% hee P])
  have key : ∀ f : P ⟶ Q, Φ.map (Prod.mkHom f (r ≫ i)) = f₀ ↔
      ε.app (G.obj P) ≫ G.map f = ε.app (G.obj P) ≫ g := fun f => by
    rw [← T₃.map_injective_iff, hf₀, show Prod.mkHom f (r ≫ i) =
      Prod.mkHom (𝟙 P) (r ≫ i) ≫ Prod.mkHom f (𝟙 y) by simp, Φ.map_comp, T₃.map_comp,
      ← cancel_mono (κ Q).hom, Category.assoc, hκ f, reassoc_of% hp P]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact cancel_epi _
  obtain ⟨f, hf, huniq⟩ := existsUnique_retract_corner Φ i r hir f₀ hl hr
  exact ⟨f, (key f).1 hf, fun f' hf' => huniq f' ((key f').2 hf')⟩

end HigherFusion

end
