import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaMapPoints
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaRestriction

/-!
# Arrows of restrictions of a family as arrows of images of one object

For a family and an object with an arrow to its total, an arrow between two restrictions of the
family corresponds to an arrow between the two images of the object.  This is compatible with
composition, with further restriction and with maps of families of categories.

## Main definitions and results

* `HigherCat.GammaFibred.Fam.levelHom`: the comparison of an image with a restricted total.
* `HigherCat.GammaFibred.Fam.IsConjugateArrow`: the correspondence.
-/

universe u

open CategoryTheory

namespace HigherCat.GammaFibred.Fam

variable {K : Type} [Category.{0} K] {P : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P) {n m l : K} {X : Fam P n}
  {z : P.obj (((1 : ℕ) : SegalGamma), n)}

/-- The arrow from the image of an object to the total of a restriction, given by an arrow to the
total. -/
noncomputable def levelHom (t : z ⟶ X.total hP) (θ : n ⟶ m) :
    (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj z ⟶ (X.res θ).total hP :=
  (P.map (hom₂ (𝟙 _) θ)).toFunctor.map t ≫ resIso hP θ X

instance (t : z ⟶ X.total hP) [IsIso t] (θ : n ⟶ m) : IsIso (levelHom hP t θ) := by
  rw [levelHom]
  infer_instance

/-- These arrows compose along composites. -/
theorem map_levelHom (t : z ⟶ X.total hP) (θ : n ⟶ m) (ψ : m ⟶ l) :
    (P.map (hom₂ (𝟙 _) ψ)).toFunctor.map (levelHom hP t θ) ≫ resIso hP ψ (X.res θ) ≫
        eqToHom (congrArg (total hP) (res_res θ ψ X)) =
      eqToHom (map_map_total θ ψ z) ≫ levelHom hP t (θ ≫ ψ) := by
  have e : hom₂ (k := 1) (l := 1) (𝟙 _) (θ ≫ ψ) =
      hom₂ (k := 1) (l := 1) (𝟙 _) θ ≫ hom₂ (k := 1) (l := 1) (𝟙 _) ψ :=
    Prod.ext (Category.id_comp _).symm rfl
  have ht := Functor.congr_hom (congrArg Cat.Hom.toFunctor
    ((congrArg P.map e).trans (P.map_comp _ _))) t
  rw [levelHom, levelHom, Functor.map_comp, Category.assoc, map_resIso hP θ ψ X, ht]
  simp

/-- The arrow `g` between the images of `z` corresponds to the arrow `f` between the restrictions
of the family. -/
def IsConjugateArrow (t : z ⟶ X.total hP) (θ φ : n ⟶ m) (f : Mor hP m)
    (g : (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj z ⟶ (P.map (hom₂ (𝟙 _) φ)).toFunctor.obj z) :
    Prop :=
  ∃ (hs : f.src = X.res θ) (ht : f.tgt = X.res φ),
    g ≫ levelHom hP t φ = levelHom hP t θ ≫ eqToHom (congrArg (total hP) hs.symm) ≫ f.hom ≫
      eqToHom (congrArg (total hP) ht)

variable {hP} {t : z ⟶ X.total hP} {θ φ χ : n ⟶ m}
  {f f' : Mor hP m}
  {g : (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj z ⟶ (P.map (hom₂ (𝟙 _) φ)).toFunctor.obj z}

/-- An arrow of restrictions corresponds to some arrow of images. -/
theorem exists_isConjugateArrow (t : z ⟶ X.total hP) [IsIso t] (θ φ : n ⟶ m) (f : Mor hP m)
    (hs : f.src = X.res θ) (ht : f.tgt = X.res φ) : ∃ g, IsConjugateArrow hP t θ φ f g :=
  ⟨(levelHom hP t θ ≫ eqToHom (congrArg (total hP) hs.symm) ≫ f.hom ≫
      eqToHom (congrArg (total hP) ht)) ≫ inv (levelHom hP t φ), hs, ht, by simp⟩

/-- Corresponding arrows are unique. -/
theorem IsConjugateArrow.unique [IsIso t]
    {g' : (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj z ⟶ (P.map (hom₂ (𝟙 _) φ)).toFunctor.obj z}
    (h : IsConjugateArrow hP t θ φ f g) (h' : IsConjugateArrow hP t θ φ f g') : g = g' := by
  obtain ⟨_, _, e⟩ := h
  obtain ⟨_, _, e'⟩ := h'
  exact (cancel_mono _).1 (e.trans e'.symm)

/-- The identity corresponds to the identity. -/
theorem isConjugateArrow_one (t : z ⟶ X.total hP) (θ : n ⟶ m) :
    IsConjugateArrow hP t θ θ (Mor.one (X.res θ)) (𝟙 _) :=
  ⟨rfl, rfl, by simp [Mor.one]⟩

/-- Composites correspond to composites. -/
theorem IsConjugateArrow.comp
    {g' : (P.map (hom₂ (𝟙 _) φ)).toFunctor.obj z ⟶ (P.map (hom₂ (𝟙 _) χ)).toFunctor.obj z}
    (h : IsConjugateArrow hP t θ φ f g) (h' : IsConjugateArrow hP t φ χ f' g')
    (k : f.tgt = f'.src) : IsConjugateArrow hP t θ χ (Mor.comp f f' k) (g ≫ g') := by
  obtain ⟨A, B, f⟩ := f
  obtain ⟨B', D, f'⟩ := f'
  obtain ⟨hs, ht, e⟩ := h
  obtain ⟨hs', ht', e'⟩ := h'
  obtain rfl : A = X.res θ := hs
  obtain rfl : B = X.res φ := ht
  obtain rfl : B' = X.res φ := hs'
  obtain rfl : D = X.res χ := ht'
  refine ⟨rfl, rfl, ?_⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e e' ⊢
  simp [Category.assoc, e', reassoc_of% e, Mor.comp]

/-- An invertible arrow corresponds to an invertible one. -/
theorem IsConjugateArrow.isIso [IsIso t] (h : IsConjugateArrow hP t θ φ f g) (hf : IsIso f.hom) :
    IsIso g := by
  obtain ⟨hs, ht, e⟩ := h
  have : g = (levelHom hP t θ ≫ eqToHom (congrArg (total hP) hs.symm) ≫ f.hom ≫
      eqToHom (congrArg (total hP) ht)) ≫ inv (levelHom hP t φ) := by
    rw [← e]
    simp
  rw [this]
  infer_instance

/-- The image of a corresponding arrow corresponds to the restriction. -/
theorem IsConjugateArrow.resM (h : IsConjugateArrow hP t θ φ f g) (ψ : m ⟶ l) :
    IsConjugateArrow hP t (θ ≫ ψ) (φ ≫ ψ) (Mor.resM ψ f)
      (eqToHom (map_map_total θ ψ z).symm ≫ (P.map (hom₂ (𝟙 _) ψ)).toFunctor.map g ≫
        eqToHom (map_map_total φ ψ z)) := by
  obtain ⟨A, B, f⟩ := f
  obtain ⟨hs, ht, e⟩ := h
  obtain rfl : A = X.res θ := hs
  obtain rfl : B = X.res φ := ht
  refine ⟨res_res θ ψ X, res_res φ ψ X, ?_⟩
  show _ = _ ≫ eqToHom (congrArg (total hP) (res_res θ ψ X).symm) ≫ resHom hP ψ f ≫
    eqToHom (congrArg (total hP) (res_res φ ψ X))
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
  have e' := congrArg (fun a => (P.map (hom₂ (𝟙 _) ψ)).toFunctor.map a) e
  simp only [Functor.map_comp] at e'
  simp only [Category.assoc]
  rw [← map_levelHom hP t φ ψ, reassoc_of% e', ← reassoc_of% resIso_resHom hP ψ f]
  have k : levelHom hP t (θ ≫ ψ) = eqToHom (map_map_total θ ψ z).symm ≫
      (P.map (hom₂ (𝟙 _) ψ)).toFunctor.map (levelHom hP t θ) ≫ resIso hP ψ (X.res θ) ≫
        eqToHom (congrArg (total hP) (res_res θ ψ X)) := by
    rw [map_levelHom hP t θ ψ]
    simp
  rw [k]
  simp

section Map

variable {P' : SegalGamma × K ⥤ Cat.{u, u}} (hP' : HasSegalEquivalences P') (η : P ⟶ P')

/-- The image along a map and a natural transformation, in either order. -/
theorem map_app_obj (θ : n ⟶ m) (w : P.obj (((1 : ℕ) : SegalGamma), n)) :
    (η.app (((1 : ℕ) : SegalGamma), m)).toFunctor.obj
        ((P.map (hom₂ (𝟙 _) θ)).toFunctor.obj w) =
      (P'.map (hom₂ (𝟙 _) θ)).toFunctor.obj
        ((η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.obj w) :=
  congrArg (fun F : P.obj (((1 : ℕ) : SegalGamma), n) ⟶ P'.obj (((1 : ℕ) : SegalGamma), m) =>
    F.toFunctor.obj w) (η.naturality (hom₂ (𝟙 _) θ))

variable (hP)

/-- The comparisons of images of restricted totals commute with the comparisons of totals. -/
theorem map_resIso_mapTotal (θ : n ⟶ m) (X : Fam P n) :
    (η.app (((1 : ℕ) : SegalGamma), m)).toFunctor.map (resIso hP θ X) ≫
        mapTotal hP hP' η (X.res θ) =
      eqToHom (map_app_obj η θ (X.total hP)) ≫
        (P'.map (hom₂ (𝟙 _) θ)).toFunctor.map (mapTotal hP hP' η X) ≫
          resIso hP' θ (X.mapFam η) ≫ eqToHom (congrArg (total hP') (mapFam_res η θ X)) := by
  have hv : ∀ {c : SegalGamma × K} {a b : P'.obj c} (h : a = b),
      vert (eqToHom h) = eqToHom (congrArg (Grothendieck.mk c) h) := by
    intro c a b h
    subst h
    simp [vert_id]
  have hT : ∀ {A B : Fam P' m} (h : A = B),
      vert (eqToHom (congrArg (total hP') h)) = onTotal hP' (isFull_eqToHom hP' h) := by
    intro A B h
    subst h
    simp only [eqToHom_refl]
    rw [vert_id]
    exact (onTotal_id hP' A).symm
  have hb : IsFull hP' (resArr hP' θ (X.mapFam η) ≫
      eqToHom (congrArg (lift hP') (mapFam_res η θ X))) θ :=
    have h := (isFull_resArr hP' θ (X.mapFam η)).comp hP' (isFull_eqToHom hP' (mapFam_res η θ X))
    ⟨h.1, h.2.trans (Category.comp_id θ)⟩
  refine vert_injective (hom_ext_of_isCocart
    ((isCocart_push (hom₂ (𝟙 _) θ) (X.total hP)).map η) ?_ ?_)
  · rw [vert_base, vert_base]
  · rw [vert_comp, ← imageHom_vert, ← imageHom_comp_assoc, push_resIso,
      map_onTotal hP hP' η (isFull_resArr hP θ X) hb (map_resArr hP hP' η θ X),
      imageHom_push η _ _ (congrArg (Grothendieck.mk _) (map_app_obj η θ (X.total hP)).symm)]
    simp only [vert_comp, Category.assoc]
    rw [hv, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, hT (mapFam_res η θ X),
      reassoc_of% vert_push (hom₂ (𝟙 _) θ) (mapTotal hP hP' η X), push_resIso_assoc,
      onTotal_comp]
    exact congrArg (vert (mapTotal hP hP' η X) ≫ ·) (onTotal_congr hP' _ _ rfl)

variable {hP}

/-- Images of corresponding arrows correspond. -/
theorem IsConjugateArrow.map (h : IsConjugateArrow hP t θ φ f g)
    {z' : P'.obj (((1 : ℕ) : SegalGamma), n)}
    (hz : z' = (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.obj z) :
    IsConjugateArrow hP' (X := X.mapFam η)
      (eqToHom hz ≫ (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.map t ≫ mapTotal hP hP' η X)
      θ φ (Mor.map hP' η f)
      (eqToHom ((congrArg (P'.map (hom₂ (𝟙 _) θ)).toFunctor.obj hz).trans
          (map_app_obj η θ z).symm) ≫
        (η.app (((1 : ℕ) : SegalGamma), m)).toFunctor.map g ≫
          eqToHom ((map_app_obj η φ z).trans
            (congrArg (P'.map (hom₂ (𝟙 _) φ)).toFunctor.obj hz.symm))) := by
  subst hz
  obtain ⟨A, B, f⟩ := f
  obtain ⟨hs, ht, e⟩ := h
  obtain rfl : A = X.res θ := hs
  obtain rfl : B = X.res φ := ht
  refine ⟨(mapFam_res η θ X).symm, (mapFam_res η φ X).symm, ?_⟩
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at e
  have key : ∀ ψ : n ⟶ m,
      levelHom hP' (X := X.mapFam η)
          ((η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.map t ≫ mapTotal hP hP' η X) ψ =
        eqToHom (map_app_obj η ψ z).symm ≫
          (η.app (((1 : ℕ) : SegalGamma), m)).toFunctor.map (levelHom hP t ψ) ≫
            mapTotal hP hP' η (X.res ψ) ≫
              eqToHom (congrArg (total hP') (mapFam_res η ψ X).symm) := by
    intro ψ
    have hη := Functor.congr_hom (congrArg Cat.Hom.toFunctor (η.naturality (hom₂ (𝟙 _) ψ))) t
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_map] at hη
    rw [levelHom, levelHom, Functor.map_comp, Functor.map_comp, hη]
    simp only [Category.assoc]
    rw [reassoc_of% map_resIso_mapTotal hP hP' η ψ X]
    simp
  show _ = _ ≫ eqToHom (congrArg (total hP') (mapFam_res η θ X)) ≫ mapHom hP hP' η f ≫
    eqToHom (congrArg (total hP') (mapFam_res η φ X).symm)
  simp only [eqToHom_refl, Category.id_comp]
  rw [key θ, key φ]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Functor.map_comp_assoc, e, Functor.map_comp_assoc]
  simp [mapHom]

end Map

end HigherCat.GammaFibred.Fam
