import Canon.Bridge.Proofs.TensorCat.TC.Universe.TensorMorita.Model.SegalLift

/-!
# Morphisms of level diagrams with given ends

Let a functor `F : A ⥤ D` be compatible with functors `P i : A ⥤ A₀ i` and `r i : D ⥤ D₀ i` and with
fully faithful functors `A₀ i ⥤ D₀ i`, and let isomorphisms out of the values of all `P i` lift if
they come from `D`.  If an object of `D` is isomorphic to a value of `F` and its images under `r i`
are values, then it is isomorphic to the value at an object with these images, by an isomorphism
that `r i` sends to identities.  This applies to the morphisms between two level diagrams and their
restrictions to distinct points.

## Main results

* `ComparisonTheorems.TCPresentation.exists_iso_of_lift`
* `ComparisonTheorems.TCPresentation.exists_iso_of_ends`
-/

universe w v u v₀ u₀ v₁ u₁ v₂ u₂

noncomputable section

open CategoryTheory Canon

namespace ComparisonTheorems.TCPresentation

section

variable {ι : Type*} {A : Type u₁} [Category.{v₁} A] {D : Type u} [Category.{v} D]
  {A₀ : ι → Type u₂} [∀ i, Category.{v₂} (A₀ i)] {D₀ : ι → Type u₀} [∀ i, Category.{v₀} (D₀ i)]
  {F : A ⥤ D} {P : ∀ i, A ⥤ A₀ i} {F₀ : ∀ i, A₀ i ⥤ D₀ i} {r : ∀ i, D ⥤ D₀ i}

private theorem map_eq_of_heq {B : Type u} [Category.{v} B] (H : A ⥤ B) {a b b' : A} {p : a ⟶ b}
    {q : a ⟶ b'} (hb : b = b') (h : p ≍ q) : H.map p = H.map q ≫ eqToHom (by rw [hb]) := by
  subst hb
  simp [eq_of_heq h]

/-- An object isomorphic to a value, with images that are values, is isomorphic to the value at an
object with these images, by an isomorphism with identities as images. -/
theorem exists_iso_of_lift [∀ i, (F₀ i).Full] [∀ i, (F₀ i).Faithful]
    (hr : ∀ i, F ⋙ r i = P i ⋙ F₀ i) {σ : D} {G : A} (α : F.obj G ≅ σ) (K : ∀ i, A₀ i)
    (hK : ∀ i, (r i).obj σ = (F₀ i).obj (K i))
    (lift : ∀ v : ∀ i, (P i).obj G ≅ K i,
      (∀ i, ∃ x y, (F₀ i).map (v i).hom = eqToHom x ≫ (r i).map α.hom ≫ eqToHom y) →
        ∃ (G' : A) (u : G ≅ G'), ∀ i, (P i).obj G' = K i ∧ (P i).map u.hom ≍ (v i).hom) :
    ∃ (G' : A) (α' : F.obj G' ≅ σ), ∀ i,
      (P i).obj G' = K i ∧ ∃ h, (r i).map α'.hom = eqToHom h := by
  have h (i) (G : A) : (r i).obj (F.obj G) = (F₀ i).obj ((P i).obj G) := Functor.congr_obj (hr i) G
  let v (i) : (P i).obj G ≅ K i :=
    (F₀ i).preimageIso (eqToIso (h i G).symm ≪≫ (r i).mapIso α ≪≫ eqToIso (hK i))
  obtain ⟨G', u, hu⟩ := lift v fun i => ⟨(h i G).symm, hK i, by simp [v]⟩
  have h' (i) : (r i).obj (F.obj G') = (r i).obj σ := by rw [hK, ← (hu i).1, h]
  refine ⟨G', F.mapIso u.symm ≪≫ α, fun i => ⟨(hu i).1, h' i, ?_⟩⟩
  have hu' : (r i).map (F.map u.hom) ≫ eqToHom (h' i) = (r i).map α.hom := by
    have e : (r i).map (F.map u.hom) = eqToHom (h i G) ≫ (F₀ i).map ((P i).map u.hom) ≫
        eqToHom (h i G').symm := Functor.congr_hom (hr i) u.hom
    rw [e, map_eq_of_heq (F₀ i) (hu i).1 (hu i).2]
    simp [v]
  rw [← cancel_epi ((r i).map (F.map u.hom)), hu', ← Functor.map_comp]
  simp

end

variable {k : Type w} [Field k] {m : ℕ} {P ι : Type} [Preorder P] {L L' : LevelData k m P}
  {f : ι → Fin 1 →o P} {D : Type u} [Category.{v} D] {D₀ : ι → Type u₀} [∀ i, Category.{v₀} (D₀ i)]
  {F : LevelHom L L' ⥤ D}
  {F₀ : ∀ i, LevelHom (L.pullback (ColourMap.id m) (f i)) (L'.pullback (ColourMap.id m) (f i)) ⥤
    D₀ i} {r : ∀ i, D ⥤ D₀ i}

/-- An object isomorphic to the value at a morphism of level diagrams, whose restrictions to some
points are values, is isomorphic to the value at one with these restrictions. -/
theorem exists_iso_of_ends (hf : Function.Injective fun i => f i 0) [∀ i, (F₀ i).Full]
    [∀ i, (F₀ i).Faithful]
    (hr : ∀ i, F ⋙ r i = LevelHom.pullbackFunctor (ColourMap.id m) (f i) ⋙ F₀ i) {σ : D}
    {G : LevelHom L L'} (α : F.obj G ≅ σ)
    (K : ∀ i, LevelHom (L.pullback (ColourMap.id m) (f i)) (L'.pullback (ColourMap.id m) (f i)))
    (hK : ∀ i, (r i).obj σ = (F₀ i).obj (K i)) :
    ∃ (G' : LevelHom L L') (α' : F.obj G' ≅ σ), ∀ i,
      G'.pullback (ColourMap.id m) (f i) = K i ∧ ∃ h, (r i).map α'.hom = eqToHom h :=
  exists_iso_of_lift hr α K hK fun v _ => G.exists_lift_points f hf K v

end ComparisonTheorems.TCPresentation
