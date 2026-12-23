/-
Morphisms between the values of a monoidal functor, tensored with objects of the source.
-/
import Canon.Lemmas.BraidedDualizability.BopDual.Frame
import Canon.Lemmas.PrTensor.ImageHalfBraiding
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.PrTensor.Central

/-!
# Balancings from central isomorphisms

For a monoidal functor `F : P ⥤ E` and a morphism `f : F q ⟶ F q'`, the morphisms
`imageLeft F p f : F (p ⊗ q) ⟶ F (p ⊗ q')` and `imageRight F f p` are `F p ◁ f` and `f ▷ F p`
seen between values of `F`; `imageInsert F p f r` is both at once.

A morphism `σ : F z ⟶ F z'` between values at two objects with half-braidings is crossed when
it commutes with their images. Then it can be moved across any factor
(`imageInsert_cross`).

For a crossed pair `σ : U (R w, 𝟙) ≅ U (𝟙, L w)` on a monoidal functor `U : C × D ⥤ E` this
gives the balancing `pairBalancing σ : U (c ⊗ R w, d) ≅ U (c, L w ⊗ d)`, compatible with the
tensor product in both pairs of variables (`IsCrossed.balancing_tensor_left`,
`IsCrossed.balancing_tensor_right`).
-/

namespace BraidedDualizability.BrDual

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v u v₁ u₁

variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P] {E : Type u} [Category.{v} E]
  [MonoidalCategory E] (F : P ⥤ E) [F.Monoidal]

/-- `F p ◁ f` as a morphism between values of `F`. -/
def imageLeft (p : P) {q q' : P} (f : F.obj q ⟶ F.obj q') : F.obj (p ⊗ q) ⟶ F.obj (p ⊗ q') :=
  δ F p q ≫ F.obj p ◁ f ≫ μ F p q'

/-- `f ▷ F p` as a morphism between values of `F`. -/
def imageRight {q q' : P} (f : F.obj q ⟶ F.obj q') (p : P) : F.obj (q ⊗ p) ⟶ F.obj (q' ⊗ p) :=
  δ F q p ≫ f ▷ F.obj p ≫ μ F q' p

/-- `F p ◁ (f ▷ F r)` as a morphism between values of `F`. -/
def imageInsert (p : P) {q q' : P} (f : F.obj q ⟶ F.obj q') (r : P) :
    F.obj (p ⊗ (q ⊗ r)) ⟶ F.obj (p ⊗ (q' ⊗ r)) :=
  imageLeft F p (imageRight F f r)

section

variable {p p' q q' q'' r r' : P}

theorem imageLeft_map (p : P) (g : q ⟶ q') : imageLeft F p (F.map g) = F.map (p ◁ g) :=
  (Functor.Monoidal.map_whiskerLeft F p g).symm

theorem imageRight_map (g : q ⟶ q') (p : P) : imageRight F (F.map g) p = F.map (g ▷ p) :=
  (Functor.Monoidal.map_whiskerRight F g p).symm

theorem imageLeft_comp (p : P) (f : F.obj q ⟶ F.obj q') (g : F.obj q' ⟶ F.obj q'') :
    imageLeft F p (f ≫ g) = imageLeft F p f ≫ imageLeft F p g := by
  simp [imageLeft]

theorem imageRight_comp (f : F.obj q ⟶ F.obj q') (g : F.obj q' ⟶ F.obj q'') (p : P) :
    imageRight F (f ≫ g) p = imageRight F f p ≫ imageRight F g p := by
  simp [imageRight]

theorem map_whiskerRight_imageLeft (g : p ⟶ p') (f : F.obj q ⟶ F.obj q') :
    F.map (g ▷ q) ≫ imageLeft F p' f = imageLeft F p f ≫ F.map (g ▷ q') := by
  simp only [imageLeft, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_left_assoc, ← Functor.LaxMonoidal.μ_natural_left,
    whisker_exchange_assoc]

theorem map_whiskerLeft_imageRight (f : F.obj q ⟶ F.obj q') (g : p ⟶ p') :
    F.map (q ◁ g) ≫ imageRight F f p' = imageRight F f p ≫ F.map (q' ◁ g) := by
  simp only [imageRight, Category.assoc]
  rw [← Functor.OplaxMonoidal.δ_natural_right_assoc, ← Functor.LaxMonoidal.μ_natural_right,
    ← whisker_exchange_assoc]

/-- Tensoring on two sides in turn commutes. -/
theorem imageRight_imageLeft (p : P) (f : F.obj q ⟶ F.obj q') (r : P) :
    imageRight F (imageLeft F p f) r ≫ F.map (α_ p q' r).hom =
      F.map (α_ p q r).hom ≫ imageLeft F p (imageRight F f r) := by
  simp only [imageLeft, imageRight, Functor.Monoidal.map_associator, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc]
  rw [associator_naturality_middle_assoc]

/-- Tensoring on the left twice is tensoring once with the product. -/
theorem imageLeft_imageLeft (p p' : P) (f : F.obj q ⟶ F.obj q') :
    imageLeft F (p ⊗ p') f ≫ F.map (α_ p p' q').hom =
      F.map (α_ p p' q).hom ≫ imageLeft F p (imageLeft F p' f) := by
  simp only [imageLeft, Functor.Monoidal.map_associator,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Functor.Monoidal.μ_δ_assoc,
    Functor.Monoidal.whiskerLeft_μ_δ_assoc]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc]

/-- Tensoring on the right twice is tensoring once with the product. -/
theorem imageRight_imageRight (f : F.obj q ⟶ F.obj q') (r r' : P) :
    imageRight F (imageRight F f r) r' ≫ F.map (α_ q' r r').hom =
      F.map (α_ q r r').hom ≫ imageRight F f (r ⊗ r') := by
  simp only [imageRight, Functor.Monoidal.map_associator, comp_whiskerRight,
    Category.assoc, Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.whiskerRight_μ_δ_assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc]

/-- Morphisms at two tensor factors commute. -/
theorem imageRight_comp_imageLeft {s s' : P} (f : F.obj q ⟶ F.obj q') (g : F.obj s ⟶ F.obj s') :
    imageRight F f s ≫ imageLeft F q' g = imageLeft F q g ≫ imageRight F f s' := by
  simp [imageLeft, imageRight, whisker_exchange_assoc]

/-- Insertion is natural in the three objects and in the inserted morphism. -/
theorem imageInsert_natural {s s' : P} (g : p ⟶ p') (a : q ⟶ s) (b : q' ⟶ s') (h : r ⟶ r')
    (f : F.obj q ⟶ F.obj q') (f' : F.obj s ⟶ F.obj s') (w : F.map a ≫ f' = f ≫ F.map b) :
    F.map (g ⊗ₘ (a ⊗ₘ h)) ≫ imageInsert F p' f' r' =
      imageInsert F p f r ≫ F.map (g ⊗ₘ (b ⊗ₘ h)) := by
  have e : F.map (a ⊗ₘ h) ≫ imageRight F f' r' = imageRight F f r ≫ F.map (b ⊗ₘ h) := by
    rw [tensorHom_def, tensorHom_def, F.map_comp, F.map_comp, Category.assoc,
      map_whiskerLeft_imageRight, ← imageRight_map, ← imageRight_map, ← Category.assoc,
      ← imageRight_comp, w, imageRight_comp, Category.assoc]
  rw [imageInsert, imageInsert, tensorHom_def g, tensorHom_def g, F.map_comp, F.map_comp,
    Category.assoc, ← imageLeft_map, ← imageLeft_map, ← imageLeft_comp, e, imageLeft_comp,
    ← Category.assoc, map_whiskerRight_imageLeft, Category.assoc]

/-- Insertion of a composite. -/
theorem imageInsert_comp (p : P) (f : F.obj q ⟶ F.obj q') (g : F.obj q' ⟶ F.obj q'') (r : P) :
    imageInsert F p (f ≫ g) r = imageInsert F p f r ≫ imageInsert F p g r := by
  rw [imageInsert, imageRight_comp, imageLeft_comp]
  rfl

/-- An insertion tensored on the left. -/
theorem imageInsert_assoc_left (p p' : P) (f : F.obj q ⟶ F.obj q') (r : P) :
    imageInsert F (p ⊗ p') f r ≫ F.map (α_ p p' (q' ⊗ r)).hom =
      F.map (α_ p p' (q ⊗ r)).hom ≫ imageLeft F p (imageInsert F p' f r) :=
  imageLeft_imageLeft F p p' (imageRight F f r)

/-- An insertion tensored on the right. -/
theorem imageRight_imageInsert (p : P) (f : F.obj q ⟶ F.obj q') (r r' : P) :
    imageRight F (imageInsert F p f r) r' ≫
        F.map ((α_ p (q' ⊗ r) r').hom ≫ p ◁ (α_ q' r r').hom) =
      F.map ((α_ p (q ⊗ r) r').hom ≫ p ◁ (α_ q r r').hom) ≫ imageInsert F p f (r ⊗ r') := by
  rw [imageInsert, imageInsert, F.map_comp, F.map_comp, ← imageLeft_map, ← imageLeft_map,
    ← Category.assoc, imageRight_imageLeft, Category.assoc, ← imageLeft_comp,
    imageRight_imageRight, imageLeft_comp, Category.assoc]

end

/-- The morphism `σ` commutes with the images of two half-braidings. -/
def IsCrossedImage {z z' : P} (h : HalfBraiding z) (h' : HalfBraiding z')
    (σ : F.obj z ⟶ F.obj z') : Prop :=
  ∀ p, σ ▷ F.obj p ≫ (TensorCat.imageHalfBraiding F h' p).hom =
    (TensorCat.imageHalfBraiding F h p).hom ≫ F.obj p ◁ σ

variable {F} {z z' : P} {h : HalfBraiding z} {h' : HalfBraiding z'} {σ : F.obj z ⟶ F.obj z'}

/-- A crossed morphism carries one half-braiding to the other between values of `F`. -/
theorem IsCrossedImage.imageRight_comp_map (hσ : IsCrossedImage F h h' σ) (p : P) :
    imageRight F σ p ≫ F.map (h'.β p).hom = F.map (h.β p).hom ≫ imageLeft F p σ := by
  have e := δ F z p ≫= (hσ p =≫ μ F p z')
  simpa [imageLeft, imageRight, TensorCat.imageHalfBraiding_hom] using e

/-- A crossed morphism moves past a factor. -/
theorem IsCrossedImage.imageInsert_cross (hσ : IsCrossedImage F h h' σ) (p q r : P) :
    imageInsert F p σ (q ⊗ r) ≫ F.map (p ◁ ((α_ z' q r).inv ≫ (h'.β q).hom ▷ r ≫
        (α_ q z' r).hom) ≫ (α_ p q (z' ⊗ r)).inv) =
      F.map (p ◁ ((α_ z q r).inv ≫ (h.β q).hom ▷ r ≫ (α_ q z r).hom) ≫
          (α_ p q (z ⊗ r)).inv) ≫ imageInsert F (p ⊗ q) σ r := by
  have e : imageRight F σ (q ⊗ r) ≫
      F.map ((α_ z' q r).inv ≫ (h'.β q).hom ▷ r ≫ (α_ q z' r).hom) =
      F.map ((α_ z q r).inv ≫ (h.β q).hom ▷ r ≫ (α_ q z r).hom) ≫
        imageLeft F q (imageRight F σ r) := by
    have e₁ := imageRight_imageRight F σ q r
    have e₂ : imageRight F σ (q ⊗ r) ≫ F.map (α_ z' q r).inv =
        F.map (α_ z q r).inv ≫ imageRight F (imageRight F σ q) r := by
      rw [← cancel_mono (F.map (α_ z' q r).hom), Category.assoc, Category.assoc, e₁,
        ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id, ← Category.assoc, ← F.map_comp,
        Iso.inv_hom_id, F.map_id, Category.id_comp]
    simp only [F.map_comp, Category.assoc, ← imageRight_map]
    rw [reassoc_of% e₂, ← Category.assoc (imageRight F (imageRight F σ q) r), ← imageRight_comp,
      hσ.imageRight_comp_map, imageRight_comp, Category.assoc, imageRight_imageLeft]
  have e' : imageLeft F p (imageLeft F q (imageRight F σ r)) ≫ F.map (α_ p q (z' ⊗ r)).inv =
      F.map (α_ p q (z ⊗ r)).inv ≫ imageInsert F (p ⊗ q) σ r := by
    rw [← cancel_mono (F.map (α_ p q (z' ⊗ r)).hom), Category.assoc, Category.assoc,
      imageInsert, imageLeft_imageLeft, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id,
      ← Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]
  rw [F.map_comp, F.map_comp, ← imageLeft_map, ← imageLeft_map, ← Category.assoc, imageInsert,
    ← imageLeft_comp, e, imageLeft_comp, Category.assoc, e', Category.assoc]

omit [MonoidalCategory P] [MonoidalCategory E] [F.Monoidal] in
/-- A natural family of maps between conjugates. -/
theorem eq_map_conj {a a' b b' : P} {x : F.obj a ⟶ F.obj a'} {y : F.obj b ⟶ F.obj b'}
    (i : a ≅ b) (j : a' ≅ b') (w : x ≫ F.map j.hom = F.map i.hom ≫ y) :
    x = F.map i.hom ≫ y ≫ F.map j.inv := by
  rw [← reassoc_of% w, ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.comp_id]

section Slide

variable (p r r₀ Y : P) {q P₀ : P} (H : r₀ ⊗ Y ≅ q ⊗ r) (G : p ⊗ q ≅ P₀)

/-- The rearrangement by which an inserted object passes the factor split off on its right. -/
def slideRightIso {x : P} (hx : HalfBraiding x) :
    (p ⊗ (x ⊗ r₀)) ⊗ Y ≅ P₀ ⊗ (x ⊗ r) :=
  α_ p (x ⊗ r₀) Y ≪≫ whiskerLeftIso p (α_ x r₀ Y ≪≫ whiskerLeftIso x H ≪≫ (α_ x q r).symm ≪≫
    whiskerRightIso (hx.β q) r ≪≫ α_ q x r) ≪≫ (α_ p q (x ⊗ r)).symm ≪≫
      whiskerRightIso G (x ⊗ r)

/-- A crossed morphism inserted and tensored on the right is inserted after passing a factor. -/
theorem IsCrossedImage.imageRight_slide (hσ : IsCrossedImage F h h' σ) :
    imageRight F (imageInsert F p σ r₀) Y =
      F.map (slideRightIso p r r₀ Y H G h).hom ≫ imageInsert F P₀ σ r ≫
        F.map (slideRightIso p r r₀ Y H G h').inv := by
  apply eq_map_conj
  have e₁ := imageRight_imageInsert F p σ r₀ Y
  have e₂ : F.map (p ◁ z ◁ H.hom) ≫ imageInsert F p σ (q ⊗ r) =
      imageInsert F p σ (r₀ ⊗ Y) ≫ F.map (p ◁ z' ◁ H.hom) := by
    simpa using imageInsert_natural F (𝟙 p) (𝟙 z) (𝟙 z') H.hom σ σ (by simp)
  have e₄ : F.map (G.hom ▷ (z ⊗ r)) ≫ imageInsert F P₀ σ r =
      imageInsert F (p ⊗ q) σ r ≫ F.map (G.hom ▷ (z' ⊗ r)) :=
    map_whiskerRight_imageLeft F G.hom (imageRight F σ r)
  simp only [slideRightIso, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom,
    MonoidalCategory.whiskerLeft_comp, F.map_comp, Category.assoc]
  rw [e₄]
  have e₃ := hσ.imageInsert_cross p q r
  simp only [MonoidalCategory.whiskerLeft_comp, F.map_comp, Category.assoc] at e₁ e₃
  rw [← reassoc_of% e₃, reassoc_of% e₂, reassoc_of% e₁]

variable (X p₀ : P) {R₀ : P} (H' : X ⊗ p₀ ≅ p ⊗ q) (G' : q ⊗ r ≅ R₀)

/-- The rearrangement by which an inserted object passes the factor split off on its left. -/
def slideLeftIso {x : P} (hx : HalfBraiding x) :
    X ⊗ (p₀ ⊗ (x ⊗ r)) ≅ p ⊗ (x ⊗ R₀) :=
  (α_ X p₀ (x ⊗ r)).symm ≪≫ whiskerRightIso H' (x ⊗ r) ≪≫ α_ p q (x ⊗ r) ≪≫
    whiskerLeftIso p ((α_ q x r).symm ≪≫ whiskerRightIso (hx.β q).symm r ≪≫ α_ x q r ≪≫
      whiskerLeftIso x G')

/-- A crossed morphism inserted and tensored on the left is inserted before passing a factor. -/
theorem IsCrossedImage.imageLeft_slide (hσ : IsCrossedImage F h h' σ) :
    imageLeft F X (imageInsert F p₀ σ r) =
      F.map (slideLeftIso p r X p₀ H' G' h).hom ≫ imageInsert F p σ R₀ ≫
        F.map (slideLeftIso p r X p₀ H' G' h').inv := by
  apply eq_map_conj
  let c (x : P) (hx : HalfBraiding x) : p ⊗ (x ⊗ (q ⊗ r)) ≅ (p ⊗ q) ⊗ (x ⊗ r) :=
    whiskerLeftIso p ((α_ x q r).symm ≪≫ whiskerRightIso (hx.β q) r ≪≫ α_ q x r) ≪≫
      (α_ p q (x ⊗ r)).symm
  have hc (x : P) (hx : HalfBraiding x) :
      (slideLeftIso p r X p₀ H' G' hx).hom = (α_ X p₀ (x ⊗ r)).inv ≫ H'.hom ▷ (x ⊗ r) ≫
        (c x hx).inv ≫ p ◁ x ◁ G'.hom := by
    simp [slideLeftIso, c]
  have e₃ : imageInsert F p σ (q ⊗ r) ≫ F.map (c z' h').hom =
      F.map (c z h).hom ≫ imageInsert F (p ⊗ q) σ r := hσ.imageInsert_cross p q r
  have e₃' : imageInsert F (p ⊗ q) σ r ≫ F.map (c z' h').inv =
      F.map (c z h).inv ≫ imageInsert F p σ (q ⊗ r) := by
    rw [← cancel_epi (F.map (c z h).hom), ← reassoc_of% e₃, ← F.map_comp, Iso.hom_inv_id,
      F.map_id, Category.comp_id, ← Category.assoc, ← F.map_comp, Iso.hom_inv_id, F.map_id,
      Category.id_comp]
  have e₁ : F.map (α_ X p₀ (z ⊗ r)).inv ≫ imageInsert F (X ⊗ p₀) σ r =
      imageLeft F X (imageInsert F p₀ σ r) ≫ F.map (α_ X p₀ (z' ⊗ r)).inv := by
    rw [← cancel_mono (F.map (α_ X p₀ (z' ⊗ r)).hom), Category.assoc, Category.assoc,
      imageInsert_assoc_left, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id,
      ← Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]
  have e₂ : F.map (p ◁ z ◁ G'.hom) ≫ imageInsert F p σ R₀ =
      imageInsert F p σ (q ⊗ r) ≫ F.map (p ◁ z' ◁ G'.hom) := by
    simpa using imageInsert_natural F (𝟙 p) (𝟙 z) (𝟙 z') G'.hom σ σ (by simp)
  have e₄ : F.map (H'.hom ▷ (z ⊗ r)) ≫ imageInsert F (p ⊗ q) σ r =
      imageInsert F (X ⊗ p₀) σ r ≫ F.map (H'.hom ▷ (z' ⊗ r)) :=
    map_whiskerRight_imageLeft F H'.hom (imageRight F σ r)
  rw [hc, hc]
  simp only [F.map_comp, Category.assoc]
  rw [e₂, ← reassoc_of% e₃', reassoc_of% e₄, reassoc_of% e₁]

end Slide

section Pair

universe v₂ u₂ v₃ u₃ v₄ u₄

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal sectLCompMonoidal
  sectRCompMonoidal

variable {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] {D : Type u₃} [Category.{v₃} D]
  [MonoidalCategory D] {W : Type u₄} [Category.{v₄} W]
  (U : C × D ⥤ E) [U.Monoidal] (R : W ⥤ Center C) (L : W ⥤ Center D)

/-- The half-braiding of `(R w, 𝟙)` in the product. -/
noncomputable abbrev sourceHalfBraiding (w : W) : HalfBraiding (((R.obj w).1, 𝟙_ D) : C × D) :=
  TensorCat.prodHalfBraiding (R.obj w).2 (𝟙_ (Center D)).2

/-- The half-braiding of `(𝟙, L w)` in the product. -/
noncomputable abbrev targetHalfBraiding (w : W) : HalfBraiding ((𝟙_ C, (L.obj w).1) : C × D) :=
  TensorCat.prodHalfBraiding (𝟙_ (Center C)).2 (L.obj w).2

variable {U R L}

/-- The isomorphism `U (R w, 𝟙) ≅ U (𝟙, L w)` of a pair at `w`. -/
def pairIso (σ : firstLeg R U ≅ secondLeg L U) (w : W) :
    U.obj ((R.obj w).1, 𝟙_ D) ≅ U.obj (𝟙_ C, (L.obj w).1) :=
  σ.app w

variable (σ : firstLeg R U ≅ secondLeg L U)

/-- The rearrangement `(c ⊗ x, d) ≅ (c, 𝟙) ⊗ ((x, 𝟙) ⊗ (𝟙, d))`. -/
def pairSource (c x : C) (d : D) :
    ((c ⊗ x, d) : C × D) ≅ (c, 𝟙_ D) ⊗ (((x, 𝟙_ D) : C × D) ⊗ (𝟙_ C, d)) :=
  Iso.prod (whiskerLeftIso c (ρ_ x).symm) ((λ_ d).symm ≪≫ (λ_ (𝟙_ D ⊗ d)).symm)

/-- The rearrangement `(c, y ⊗ d) ≅ (c, 𝟙) ⊗ ((𝟙, y) ⊗ (𝟙, d))`. -/
def pairTarget (c : C) (y d : D) :
    ((c, y ⊗ d) : C × D) ≅ (c, 𝟙_ D) ⊗ (((𝟙_ C, y) : C × D) ⊗ (𝟙_ C, d)) :=
  Iso.prod ((ρ_ c).symm ≪≫ whiskerLeftIso c (λ_ (𝟙_ C)).symm) (λ_ (y ⊗ d)).symm

/-- `σ w` inserted between `U p` and `U r`, as an isomorphism. -/
def pairInsertIso (p : C × D) (w : W) (r : C × D) :
    U.obj (p ⊗ (((R.obj w).1, 𝟙_ D) ⊗ r)) ≅ U.obj (p ⊗ ((𝟙_ C, (L.obj w).1) ⊗ r)) :=
  (Functor.Monoidal.μIso U p _).symm ≪≫ whiskerLeftIso (U.obj p)
    ((Functor.Monoidal.μIso U _ r).symm ≪≫ whiskerRightIso (pairIso σ w) (U.obj r) ≪≫
      Functor.Monoidal.μIso U _ r) ≪≫ Functor.Monoidal.μIso U p _

theorem pairInsertIso_hom (p : C × D) (w : W) (r : C × D) :
    (pairInsertIso σ p w r).hom = imageInsert U p (pairIso σ w).hom r := by
  simp [pairInsertIso, imageInsert, imageLeft, imageRight]

/-- The balancing of a pair: `U (c ⊗ R w, d) ≅ U (c, L w ⊗ d)`. -/
def pairBalancing (c : C) (w : W) (d : D) :
    U.obj (c ⊗ (R.obj w).1, d) ≅ U.obj (c, (L.obj w).1 ⊗ d) :=
  U.mapIso (pairSource c (R.obj w).1 d) ≪≫ pairInsertIso σ _ w _ ≪≫
    U.mapIso (pairTarget c (L.obj w).1 d).symm

theorem pairBalancing_hom (c : C) (w : W) (d : D) :
    (pairBalancing σ c w d).hom = U.map (pairSource c (R.obj w).1 d).hom ≫
      imageInsert U (c, 𝟙_ D) (pairIso σ w).hom (𝟙_ C, d) ≫
        U.map (pairTarget c (L.obj w).1 d).inv := by
  simp [pairBalancing, pairInsertIso_hom]

/-- The insertion between `U (c, 𝟙)` and `U (𝟙, d)` is the balancing. -/
theorem imageInsert_eq_pairBalancing (c : C) (w : W) (d : D) :
    imageInsert U (c, 𝟙_ D) (pairIso σ w).hom (𝟙_ C, d) =
      U.map (pairSource c (R.obj w).1 d).inv ≫ (pairBalancing σ c w d).hom ≫
        U.map (pairTarget c (L.obj w).1 d).hom := by
  simp [pairBalancing_hom, ← U.map_comp_assoc]

/-- The balancing of a pair is natural. -/
theorem pairBalancing_naturality {c c' : C} {w w' : W} {d d' : D} (f : c ⟶ c') (g : w ⟶ w')
    (h : d ⟶ d') :
    U.map (Prod.mkHom (f ⊗ₘ (R.map g).f) h) ≫ (pairBalancing σ c' w' d').hom =
      (pairBalancing σ c w d).hom ≫ U.map (Prod.mkHom f ((L.map g).f ⊗ₘ h)) := by
  have e := imageInsert_natural U (Prod.mkHom f (𝟙 (𝟙_ D)))
    (Prod.mkHom (R.map g).f (𝟙 (𝟙_ D))) (Prod.mkHom (𝟙 (𝟙_ C)) (L.map g).f)
    (Prod.mkHom (𝟙 (𝟙_ C)) h) (pairIso σ w).hom (pairIso σ w').hom (σ.hom.naturality g)
  have hs : Prod.mkHom (f ⊗ₘ (R.map g).f) h ≫ (pairSource c' (R.obj w').1 d').hom =
      (pairSource c (R.obj w).1 d).hom ≫ (Prod.mkHom f (𝟙 (𝟙_ D)) ⊗ₘ
        (Prod.mkHom (R.map g).f (𝟙 (𝟙_ D)) ⊗ₘ Prod.mkHom (𝟙 (𝟙_ C)) h)) := by
    ext <;> simp [pairSource]
    all_goals monoidal
  have ht : (Prod.mkHom f (𝟙 (𝟙_ D)) ⊗ₘ (Prod.mkHom (𝟙 (𝟙_ C)) (L.map g).f ⊗ₘ
      Prod.mkHom (𝟙 (𝟙_ C)) h)) ≫ (pairTarget c' (L.obj w').1 d').inv =
      (pairTarget c (L.obj w).1 d).inv ≫ Prod.mkHom f ((L.map g).f ⊗ₘ h) := by
    ext <;> simp [pairTarget]
    all_goals monoidal
  rw [pairBalancing_hom, pairBalancing_hom, ← U.map_comp_assoc, hs, U.map_comp_assoc,
    reassoc_of% e, ← U.map_comp, ht, U.map_comp]
  simp only [Category.assoc]

/-- The half-braiding of an object of the centre with the unit object. -/
theorem halfBraiding_unit (Z : Center C) : Z.2.β (𝟙_ C) = ρ_ Z.1 ≪≫ (λ_ Z.1).symm :=
  Iso.ext (TensorCat.halfBraiding_unit_hom Z.2)

/-- The half-braiding of `(R w, 𝟙)` componentwise. -/
theorem sourceHalfBraiding_β (w : W) (x : C × D) :
    (sourceHalfBraiding R w).β x = Iso.prod ((R.obj w).2.β x.1) (λ_ x.2 ≪≫ (ρ_ x.2).symm) :=
  rfl

/-- The half-braiding of `(𝟙, L w)` componentwise. -/
theorem targetHalfBraiding_β (w : W) (x : C × D) :
    (targetHalfBraiding L w).β x = Iso.prod (λ_ x.1 ≪≫ (ρ_ x.1).symm) ((L.obj w).2.β x.2) :=
  rfl

variable {σ} [MonoidalCategory W] [R.Monoidal] [L.Monoidal]

/-- The isomorphism of a crossed pair is crossed between values of the functor. -/
theorem IsCrossed.image (hσ : IsCrossed U σ) (w : W) :
    IsCrossedImage U (sourceHalfBraiding R w) (targetHalfBraiding L w) (pairIso σ w).hom :=
  fun p => by
  have e := hσ.cross w p
  rw [TensorCat.imageHalfBraiding_hom, TensorCat.imageHalfBraiding_hom, sourceHalfBraiding_β,
    targetHalfBraiding_β]
  exact e

/-- The balancing of a crossed pair is compatible with the tensor product in the first pair of
variables. -/
theorem IsCrossed.balancing_tensor_left (hσ : IsCrossed U σ) (c₁ c₂ : C) (w : W) (d₁ d₂ : D) :
    ((pairBalancing σ c₁ w d₁).hom ▷ U.obj (c₂, d₂)) ≫ μ U (c₁, (L.obj w).1 ⊗ d₁) (c₂, d₂) =
      μ U (c₁ ⊗ (R.obj w).1, d₁) (c₂, d₂) ≫
        U.map (Prod.mkHom ((α_ c₁ (R.obj w).1 c₂).hom ≫ (c₁ ◁ ((R.obj w).2.β c₂).hom) ≫
          (α_ c₁ c₂ (R.obj w).1).inv) (𝟙 (d₁ ⊗ d₂))) ≫
          (pairBalancing σ (c₁ ⊗ c₂) w (d₁ ⊗ d₂)).hom ≫
            U.map (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) (α_ (L.obj w).1 d₁ d₂).inv) := by
  let Y : C × D := (c₂, d₂)
  let P₁ : C × D := (c₁, 𝟙_ D)
  let r₀ : C × D := (𝟙_ C, d₁)
  let r : C × D := (𝟙_ C, d₁ ⊗ d₂)
  let H : r₀ ⊗ Y ≅ ((c₂, 𝟙_ D) : C × D) ⊗ r :=
    Iso.prod (λ_ c₂ ≪≫ (ρ_ c₂).symm) (λ_ (d₁ ⊗ d₂)).symm
  let G : P₁ ⊗ ((c₂, 𝟙_ D) : C × D) ≅ (c₁ ⊗ c₂, 𝟙_ D) :=
    Iso.prod (Iso.refl (c₁ ⊗ c₂)) (λ_ (𝟙_ D))
  have hS : (pairSource c₁ (R.obj w).1 d₁).hom ▷ Y ≫
      (slideRightIso P₁ r r₀ Y H G (sourceHalfBraiding R w)).hom =
      Prod.mkHom ((α_ c₁ (R.obj w).1 c₂).hom ≫ (c₁ ◁ ((R.obj w).2.β c₂).hom) ≫
        (α_ c₁ c₂ (R.obj w).1).inv) (𝟙 (d₁ ⊗ d₂)) ≫
        (pairSource (c₁ ⊗ c₂) (R.obj w).1 (d₁ ⊗ d₂)).hom := by
    ext <;> simp [pairSource, slideRightIso, sourceHalfBraiding_β, H, G, P₁, r₀, r, Y]
    all_goals monoidal
  have hT : (slideRightIso P₁ r r₀ Y H G (targetHalfBraiding L w)).inv ≫
      (pairTarget c₁ (L.obj w).1 d₁).inv ▷ Y =
      (pairTarget (c₁ ⊗ c₂) (L.obj w).1 (d₁ ⊗ d₂)).inv ≫
        Prod.mkHom (𝟙 (c₁ ⊗ c₂)) (α_ (L.obj w).1 d₁ d₂).inv := by
    rw [Iso.inv_comp_eq, ← cancel_epi ((pairTarget c₁ (L.obj w).1 d₁).hom ▷ Y),
      ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]
    ext <;> simp [pairTarget, slideRightIso, targetHalfBraiding_β, H, G, P₁, r₀, r, Y,
      halfBraiding_unit] <;> monoidal
  have e : (pairBalancing σ c₁ w d₁).hom ▷ U.obj Y ≫ μ U (c₁, (L.obj w).1 ⊗ d₁) Y =
      μ U (c₁ ⊗ (R.obj w).1, d₁) Y ≫ imageRight U (pairBalancing σ c₁ w d₁).hom Y := by
    simp [imageRight]
  refine e.trans (congrArg (μ U _ Y ≫ ·) ?_)
  rw [pairBalancing_hom, imageRight_comp, imageRight_comp, imageRight_map, imageRight_map,
    (hσ.image w).imageRight_slide P₁ r r₀ Y H G]
  simp only [Category.assoc]
  rw [← U.map_comp_assoc, hS, ← U.map_comp, hT, pairBalancing_hom]
  simp only [U.map_comp, Category.assoc]
  rfl

set_option maxRecDepth 2000 in
/-- The balancing of a crossed pair is compatible with the tensor product in the second pair of
variables. -/
theorem IsCrossed.balancing_tensor_right (hσ : IsCrossed U σ) (c₁ c₂ : C) (w : W) (d₁ d₂ : D) :
    (U.obj (c₁, d₁) ◁ (pairBalancing σ c₂ w d₂).hom) ≫ μ U (c₁, d₁) (c₂, (L.obj w).1 ⊗ d₂) =
      μ U (c₁, d₁) (c₂ ⊗ (R.obj w).1, d₂) ≫
        U.map (Prod.mkHom (α_ c₁ c₂ (R.obj w).1).inv (𝟙 (d₁ ⊗ d₂))) ≫
          (pairBalancing σ (c₁ ⊗ c₂) w (d₁ ⊗ d₂)).hom ≫
            U.map (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) ((α_ (L.obj w).1 d₁ d₂).inv ≫
              (((L.obj w).2.β d₁).hom ▷ d₂) ≫ (α_ d₁ (L.obj w).1 d₂).hom)) := by
  let X : C × D := (c₁, d₁)
  let P₂ : C × D := (c₂, 𝟙_ D)
  let p : C × D := (c₁ ⊗ c₂, 𝟙_ D)
  let r : C × D := (𝟙_ C, d₂)
  let H : X ⊗ P₂ ≅ p ⊗ ((𝟙_ C, d₁) : C × D) :=
    Iso.prod (ρ_ (c₁ ⊗ c₂)).symm (ρ_ d₁ ≪≫ (λ_ d₁).symm)
  let G : ((𝟙_ C, d₁) : C × D) ⊗ r ≅ (𝟙_ C, d₁ ⊗ d₂) :=
    Iso.prod (λ_ (𝟙_ C)) (Iso.refl (d₁ ⊗ d₂))
  have hS : X ◁ (pairSource c₂ (R.obj w).1 d₂).hom ≫
      (slideLeftIso p r X P₂ H G (sourceHalfBraiding R w)).hom =
      Prod.mkHom (α_ c₁ c₂ (R.obj w).1).inv (𝟙 (d₁ ⊗ d₂)) ≫
        (pairSource (c₁ ⊗ c₂) (R.obj w).1 (d₁ ⊗ d₂)).hom := by
    ext
    · simp only [pairSource, slideLeftIso, sourceHalfBraiding_β, halfBraiding_unit, H, G, P₂, p, r,
        X, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
        whiskerRightIso_hom, Iso.prod_hom, Iso.prod_inv, prod_comp_fst]
      dsimp
      simp only [Iso.prod_hom, Iso.prod_inv]
      monoidal
    · simp only [pairSource, slideLeftIso, sourceHalfBraiding_β, halfBraiding_unit, H, G, P₂, p, r,
        X, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
        whiskerRightIso_hom, Iso.prod_hom, Iso.prod_inv, prod_comp_snd]
      dsimp
      simp only [Iso.prod_hom, Iso.prod_inv]
      monoidal
  have hT : (slideLeftIso p r X P₂ H G (targetHalfBraiding L w)).inv ≫
      X ◁ (pairTarget c₂ (L.obj w).1 d₂).inv =
      (pairTarget (c₁ ⊗ c₂) (L.obj w).1 (d₁ ⊗ d₂)).inv ≫
        Prod.mkHom (𝟙 (c₁ ⊗ c₂)) ((α_ (L.obj w).1 d₁ d₂).inv ≫
          (((L.obj w).2.β d₁).hom ▷ d₂) ≫ (α_ d₁ (L.obj w).1 d₂).hom) := by
    ext <;> simp [pairTarget, slideLeftIso, targetHalfBraiding_β, H, G, P₂, p, r, X]
    all_goals monoidal
  have e : U.obj X ◁ (pairBalancing σ c₂ w d₂).hom ≫ μ U X (c₂, (L.obj w).1 ⊗ d₂) =
      μ U X (c₂ ⊗ (R.obj w).1, d₂) ≫ imageLeft U X (pairBalancing σ c₂ w d₂).hom := by
    simp [imageLeft]
  refine e.trans (congrArg (μ U X _ ≫ ·) ?_)
  rw [pairBalancing_hom, imageLeft_comp, imageLeft_comp, imageLeft_map, imageLeft_map,
    (hσ.image w).imageLeft_slide p r X P₂ H G]
  simp only [Category.assoc]
  rw [← U.map_comp_assoc, hS, ← U.map_comp, hT, pairBalancing_hom]
  simp only [U.map_comp, Category.assoc]
  rfl

end Pair

end BraidedDualizability.BrDual
