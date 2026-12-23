import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaSquareData
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.WeakHom

/-!
# Maps of families of categories over Segal's category

A natural transformation of families of categories over `SegalGamma × K` with Segal equivalences
sends families of objects to families, strictly compatibly with restriction and concatenation,
and, through the comparison of the images of totals with totals of images, arrows of totals to
arrows of totals. So it gives a map of the data of squares.

## Main definitions

* `HigherCat.GammaFibred.Fam.mapFam`, `HigherCat.GammaFibred.Fam.mapTotal`
* `HigherCat.GammaFibred.Mor.map`
* `HigherCat.GammaFibred.squareDataHom`, with `HigherCat.GammaFibred.squareDataHom_comp`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.GammaFibred

section Base

variable {B : Type} [Category.{0} B] {P P' : B ⥤ Cat.{u, u}} (η : P ⟶ P')

/-- The image of an object of the category of elements. -/
abbrev image (X : Grothendieck P) : Grothendieck P' :=
  ⟨X.base, (η.app X.base).toFunctor.obj X.fiber⟩

/-- The image of an arrow of the category of elements. -/
def imageHom {X Y : Grothendieck P} (f : X ⟶ Y) : image η X ⟶ image η Y :=
  (Grothendieck.map η).map f

/-- The component of an image. -/
theorem imageHom_fiber {X Y : Grothendieck P} (f : X ⟶ Y)
    (h : (P'.map f.base).toFunctor.obj ((η.app X.base).toFunctor.obj X.fiber) =
      (η.app Y.base).toFunctor.obj ((P.map f.base).toFunctor.obj X.fiber)) :
    (imageHom η f).fiber = eqToHom h ≫ (η.app Y.base).toFunctor.map f.fiber := by
  show _ ≫ (η.app Y.base).toFunctor.map f.fiber = _
  simp [eqToHom_app]

/-- The base of an image. -/
theorem imageHom_base {X Y : Grothendieck P} (f : X ⟶ Y) : (imageHom η f).base = f.base :=
  rfl

/-- Images of composites. -/
@[reassoc]
theorem imageHom_comp {X Y Z : Grothendieck P} (f : X ⟶ Y) (g : Y ⟶ Z) :
    imageHom η (f ≫ g) = imageHom η f ≫ imageHom η g :=
  (Grothendieck.map η).map_comp f g

/-- Images of identifications. -/
theorem imageHom_eqToHom {X Y : Grothendieck P} (h : X = Y) :
    imageHom η (eqToHom h) = eqToHom (congrArg (image η) h) :=
  eqToHom_map (Grothendieck.map η) h

/-- The image of a cocartesian arrow is cocartesian. -/
theorem IsCocart.map {X Y : Grothendieck P} {f : X ⟶ Y} (hf : IsCocart f) :
    IsCocart (imageHom η f) := by
  have : IsIso f.fiber := hf
  change IsIso (imageHom η f).fiber
  have e := (congrArg (fun F : P.obj X.base ⟶ P'.obj Y.base => F.toFunctor.obj X.fiber)
    (η.naturality f.base)).symm
  rw [imageHom_fiber η f e]
  have : IsIso (eqToHom e) := (eqToIso e).isIso_hom
  exact IsIso.comp_isIso' this inferInstance

/-- The image of a push is a push. -/
theorem imageHom_push {c d : B} (t : c ⟶ d) (z : P.obj c)
    (h : (⟨d, (P'.map t).toFunctor.obj ((η.app c).toFunctor.obj z)⟩ : Grothendieck P') =
      ⟨d, (η.app d).toFunctor.obj ((P.map t).toFunctor.obj z)⟩) :
    imageHom η (push t z) = push t ((η.app c).toFunctor.obj z) ≫ eqToHom h := by
  have h' : (η.app d).toFunctor.obj ((P.map t).toFunctor.obj z) =
      (P'.map t).toFunctor.obj ((η.app c).toFunctor.obj z) :=
    congrArg (fun F : P.obj c ⟶ P'.obj d => F.toFunctor.obj z) (η.naturality t)
  refine Grothendieck.ext _ _ ?_ ?_
  · rw [imageHom_base, Grothendieck.comp_base, push_base, push_base, Grothendieck.base_eqToHom]
    exact (Category.comp_id t).symm
  · rw [imageHom_fiber η (push t z) h'.symm]
    simp only [Grothendieck.comp_fiber, push]
    erw [(η.app d).toFunctor.map_id, (P'.map (eqToHom h).base).toFunctor.map_id]
    simp
    exact (eqToHom_trans _ _).trans (eqToHom_trans _ _).symm

/-- The image of a vertical arrow is vertical. -/
theorem imageHom_vert {c : B} {z z' : P.obj c} (v : z ⟶ z') :
    imageHom η (vert v) = vert ((η.app c).toFunctor.map v) := by
  refine Grothendieck.ext _ _ rfl ?_
  rw [imageHom_fiber η (vert v) (congrArg (fun F : P.obj c ⟶ P'.obj c => F.toFunctor.obj z)
    (η.naturality (𝟙 c))).symm]
  simp [vert, eqToHom_map]
  exact eqToHom_trans_assoc _ _ _

/-- Images along composites. -/
theorem imageHom_comp_map {P'' : B ⥤ Cat.{u, u}} (η' : P' ⟶ P'') {X Y : Grothendieck P}
    (f : X ⟶ Y) : imageHom (η ≫ η') f = imageHom η' (imageHom η f) := by
  have e : ∀ {Q Q' : B ⥤ Cat.{u, u}} (θ : Q ⟶ Q') {b c : B} (t : b ⟶ c) (z : Q.obj b),
      (Q'.map t).toFunctor.obj ((θ.app b).toFunctor.obj z) =
        (θ.app c).toFunctor.obj ((Q.map t).toFunctor.obj z) := by
    intro Q Q' θ b c t z
    exact (congrArg (fun F : Q.obj b ⟶ Q'.obj c => F.toFunctor.obj z) (θ.naturality t)).symm
  refine Grothendieck.ext _ _ rfl ?_
  rw [imageHom_fiber (η ≫ η') f (e (η ≫ η') f.base X.fiber),
    imageHom_fiber η' (imageHom η f) (e η' f.base _), imageHom_fiber η f (e η f.base X.fiber)]
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) ((η'.app Y.base).toFunctor.map_comp
    (eqToHom (e η f.base X.fiber)) ((η.app Y.base).toFunctor.map f.fiber))).symm
  refine Eq.trans ?_ (congrArg (eqToHom _ ≫ ·) (congrArg (· ≫ _)
    (eqToHom_map (η'.app Y.base).toFunctor (e η f.base X.fiber)))).symm
  exact (eqToHom_trans_assoc _ _ (((η ≫ η').app Y.base).toFunctor.map f.fiber)).trans
    (eqToHom_trans_assoc _ _
      ((η'.app Y.base).toFunctor.map ((η.app Y.base).toFunctor.map f.fiber))).symm

end Base

variable {K : Type} [Category.{0} K] {P P' : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P) (hP' : HasSegalEquivalences P') (η : P ⟶ P')

namespace Fam

variable {n m : K}

/-- The family of the images of the entries. -/
abbrev mapFam (X : Fam P n) : Fam P' n :=
  ⟨X.len, fun a => (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.obj (X.obj a)⟩

/-- Images commute with restriction. -/
theorem mapFam_res (θ : n ⟶ m) (X : Fam P n) : (X.mapFam η).res θ = (X.res θ).mapFam η :=
  ext' rfl fun a => congrArg
    (fun F : P.obj (((1 : ℕ) : SegalGamma), n) ⟶ P'.obj (((1 : ℕ) : SegalGamma), m) =>
      F.toFunctor.obj (X.obj a)) (η.naturality (hom₂ (𝟙 _) θ)).symm

/-- Images commute with concatenation. -/
theorem mapFam_append (X Y : Fam P n) :
    (X.append Y).mapFam η = (X.mapFam η).append (Y.mapFam η) :=
  ext' rfl fun a => by
    refine Fin.addCases (fun b => ?_) (fun b => ?_) a <;> simp [mapFam]

/-- The image of the empty family is empty. -/
theorem mapFam_nil : (nil P n).mapFam η = nil P' n :=
  ext' rfl fun a => a.elim0

/-- The image of a pair is the pair of the images. -/
theorem mapFam_pair (x y : P.obj (((1 : ℕ) : SegalGamma), n)) :
    (pair x y).mapFam η = pair ((η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.obj x)
      ((η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.obj y) :=
  ext' rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))

/-- The comparison of the image of a lift with the lift of the image. -/
noncomputable def mapArr (X : Fam P n) :
    image η (X.lift hP) ⟶ (X.mapFam η).lift hP' :=
  toLift hP' (X := X.mapFam η) (hom₂ (𝟙 _) (𝟙 n))
    (fun a => imageHom η (X.proj hP a)) fun a =>
      (X.proj_base hP a).trans
        (Prod.ext (Category.id_comp _).symm (Category.id_comp _).symm)

/-- The entries of the comparison. -/
@[reassoc]
theorem mapArr_proj (X : Fam P n) (a : Fin X.len) :
    mapArr hP hP' η X ≫ (X.mapFam η).proj hP' a = imageHom η (X.proj hP a) :=
  toLift_proj hP' (X := X.mapFam η) _ _ _ a

/-- The base of the comparison. -/
theorem mapArr_base (X : Fam P n) : (mapArr hP hP' η X).base = hom₂ (𝟙 _) (𝟙 n) :=
  toLift_base hP' (X := X.mapFam η) _ _ _

/-- The comparison is cocartesian. -/
theorem isCocart_mapArr (X : Fam P n) : IsCocart (mapArr hP hP' η X) :=
  isCocart_of_proj hP' fun a => by
    rw [mapArr_proj]
    exact (isCocart_proj hP X a).map η

/-- The image of a total maps to the total of the image. -/
theorem exists_mapTotal (X : Fam P n) :
    ∃ t : (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.obj (X.total hP) ⟶
        (X.mapFam η).total hP',
      imageHom η (X.toTotal hP) ≫ vert t =
        mapArr hP hP' η X ≫ (X.mapFam η).toTotal hP' := by
  obtain ⟨g, hg, e⟩ := exists_factor ((isCocart_toTotal hP X).map η)
    (mapArr hP hP' η X ≫ (X.mapFam η).toTotal hP') (𝟙 _) (by
      rw [Grothendieck.comp_base, mapArr_base]
      exact Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
        ((Category.id_comp _).trans (Category.comp_id _).symm))
  obtain ⟨t, rfl⟩ := exists_vert_eq g hg
  exact ⟨t, e⟩

/-- The comparison of the image of a total with the total of the image. -/
noncomputable def mapTotal (X : Fam P n) :
    (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.obj (X.total hP) ⟶ (X.mapFam η).total hP' :=
  (exists_mapTotal hP hP' η X).choose

/-- The defining property of the comparison of totals. -/
@[reassoc]
theorem map_toTotal_mapTotal (X : Fam P n) :
    imageHom η (X.toTotal hP) ≫ vert (mapTotal hP hP' η X) =
      mapArr hP hP' η X ≫ (X.mapFam η).toTotal hP' :=
  (exists_mapTotal hP hP' η X).choose_spec

instance (X : Fam P n) : IsIso (mapTotal hP hP' η X) :=
  (isCocart_vert_iff _).1 (((isCocart_toTotal hP X).map η).of_comp (by
    rw [map_toTotal_mapTotal]
    exact (isCocart_mapArr hP hP' η X).comp (isCocart_toTotal hP' _)))

section Square

variable {X X' : Fam P n} {Y Y' : Fam P m} {α : X.lift hP ⟶ Y.lift hP}
  {α' : X'.lift hP ⟶ Y'.lift hP} {β : (X.mapFam η).lift hP' ⟶ (Y.mapFam η).lift hP'}
  {β' : (X'.mapFam η).lift hP' ⟶ (Y'.mapFam η).lift hP'} {θ : n ⟶ m}

/-- The images of arrows of totals are compared by the arrows of totals of the compared arrows
of lifts. -/
theorem map_onTotal (hα : IsFull hP α θ) (hβ : IsFull hP' β θ)
    (e : imageHom η α ≫ mapArr hP hP' η Y = mapArr hP hP' η X ≫ β) :
    imageHom η (onTotal hP hα) ≫ vert (mapTotal hP hP' η Y) =
      vert (mapTotal hP hP' η X) ≫ onTotal hP' hβ := by
  refine hom_ext_of_isCocart ((isCocart_toTotal hP X).map η) ?_ ?_
  · rw [Grothendieck.comp_base, Grothendieck.comp_base, vert_base, vert_base, onTotal_base]
    refine (Category.comp_id _).trans ((onTotal_base hP hα).trans (Category.id_comp _).symm)
  · rw [← imageHom_comp_assoc (η := η), toTotal_onTotal, imageHom_comp_assoc (η := η), map_toTotal_mapTotal,
      reassoc_of% e, map_toTotal_mapTotal_assoc, toTotal_onTotal]

end Square

/-- The image of an arrow of totals. -/
noncomputable def mapHom {X Y : Fam P n} (f : X.total hP ⟶ Y.total hP) :
    (X.mapFam η).total hP' ⟶ (Y.mapFam η).total hP' :=
  inv (mapTotal hP hP' η X) ≫ (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.map f ≫
    mapTotal hP hP' η Y

/-- The defining property of the image of an arrow of totals. -/
theorem mapTotal_mapHom {X Y : Fam P n} (f : X.total hP ⟶ Y.total hP) :
    mapTotal hP hP' η X ≫ mapHom hP hP' η f =
      (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.map f ≫ mapTotal hP hP' η Y :=
  IsIso.hom_inv_id_assoc _ _

/-- Images of squares are squares. -/
theorem IsSquare.map {X X' : Fam P n} {Y Y' : Fam P m} {α : X.lift hP ⟶ Y.lift hP}
    {α' : X'.lift hP ⟶ Y'.lift hP} {β : (X.mapFam η).lift hP' ⟶ (Y.mapFam η).lift hP'}
    {β' : (X'.mapFam η).lift hP' ⟶ (Y'.mapFam η).lift hP'} {θ : n ⟶ m}
    {hα : IsFull hP α θ} {hα' : IsFull hP α' θ} (hβ : IsFull hP' β θ) (hβ' : IsFull hP' β' θ)
    (e : imageHom η α ≫ mapArr hP hP' η Y = mapArr hP hP' η X ≫ β)
    (e' : imageHom η α' ≫ mapArr hP hP' η Y' = mapArr hP hP' η X' ≫ β')
    {f : X.total hP ⟶ X'.total hP} {g : Y.total hP ⟶ Y'.total hP}
    (s : IsSquare hP hα hα' f g) :
    IsSquare hP' hβ hβ' (mapHom hP hP' η f) (mapHom hP hP' η g) := by
  have := isIso_vert (mapTotal hP hP' η X)
  unfold IsSquare at s ⊢
  rw [← cancel_epi (vert (mapTotal hP hP' η X)), ← Category.assoc, ← vert_comp, mapTotal_mapHom,
    vert_comp, Category.assoc, ← map_onTotal hP hP' η hα' hβ' e',
    ← reassoc_of% map_onTotal hP hP' η hα hβ e, ← vert_comp, mapTotal_mapHom, vert_comp,
    ← imageHom_vert, ← imageHom_vert, ← imageHom_comp_assoc (η := η), ← imageHom_comp_assoc (η := η), s]

/-- The comparison of lifts commutes with restriction. -/
theorem map_resArr (θ : n ⟶ m) (X : Fam P n) :
    imageHom η (resArr hP θ X) ≫ mapArr hP hP' η (X.res θ) =
      mapArr hP hP' η X ≫ resArr hP' θ (X.mapFam η) ≫
        eqToHom (congrArg (lift hP') (mapFam_res η θ X)) := by
  refine hom_ext_entries hP' (X := (X.res θ).mapFam η) ?_ fun a => ?_
  · refine (congrArg₂ (· ≫ ·) (isFull_resArr hP θ X).2
      (congrArg Prod.snd (mapArr_base hP hP' η (X.res θ)))).trans ?_
    refine ((Category.comp_id θ).trans (Category.id_comp θ).symm).trans ?_
    exact (congrArg₂ (· ≫ ·) (congrArg Prod.snd (mapArr_base hP hP' η X))
      ((congrArg₂ (· ≫ ·) (isFull_resArr hP' θ (X.mapFam η)).2
        (eqToHom_base_snd hP' (mapFam_res η θ X))).trans (Category.comp_id θ))).symm
  · rw [Category.assoc, mapArr_proj, ← imageHom_comp, resArr_proj, imageHom_comp,
      Category.assoc, Category.assoc, eqToHom_proj hP' (mapFam_res η θ X),
      reassoc_of% resArr_proj hP' θ (X.mapFam η), ← mapArr_proj hP hP', imageHom_push,
      Category.assoc]
    rfl

/-- The comparison of lifts commutes with the arrow to the first block. -/
theorem map_leftArr (X Y : Fam P n) :
    imageHom η (leftArr hP X Y) ≫ mapArr hP hP' η X =
      mapArr hP hP' η (X.append Y) ≫ eqToHom (congrArg (lift hP') (mapFam_append η X Y)) ≫
        leftArr hP' (X.mapFam η) (Y.mapFam η) := by
  refine hom_ext_entries hP' (X := X.mapFam η) ?_ fun a => ?_
  · refine (congrArg₂ (· ≫ ·) (congrArg Prod.snd (leftArr_base hP X Y))
      (congrArg Prod.snd (mapArr_base hP hP' η X))).trans ?_
    refine (congrArg₂ (· ≫ ·) (congrArg Prod.snd (mapArr_base hP hP' η (X.append Y)))
      ((congrArg₂ (· ≫ ·) (eqToHom_base_snd hP' (mapFam_append η X Y))
        (congrArg Prod.snd (leftArr_base hP' _ _))).trans (Category.id_comp _))).symm
  · rw [Category.assoc, mapArr_proj, ← imageHom_comp, leftArr_proj, imageHom_comp,
      Category.assoc, Category.assoc, leftArr_proj,
      reassoc_of% eqToHom_proj hP' (mapFam_append η X Y), ← mapArr_proj hP hP',
      Category.assoc, imageHom_eqToHom, eqToHom_trans]
    rfl

/-- The comparison of lifts commutes with the arrow to the second block. -/
theorem map_rightArr (X Y : Fam P n) :
    imageHom η (rightArr hP X Y) ≫ mapArr hP hP' η Y =
      mapArr hP hP' η (X.append Y) ≫ eqToHom (congrArg (lift hP') (mapFam_append η X Y)) ≫
        rightArr hP' (X.mapFam η) (Y.mapFam η) := by
  refine hom_ext_entries hP' (X := Y.mapFam η) ?_ fun a => ?_
  · refine (congrArg₂ (· ≫ ·) (congrArg Prod.snd (rightArr_base hP X Y))
      (congrArg Prod.snd (mapArr_base hP hP' η Y))).trans ?_
    refine (congrArg₂ (· ≫ ·) (congrArg Prod.snd (mapArr_base hP hP' η (X.append Y)))
      ((congrArg₂ (· ≫ ·) (eqToHom_base_snd hP' (mapFam_append η X Y))
        (congrArg Prod.snd (rightArr_base hP' _ _))).trans (Category.id_comp _))).symm
  · rw [Category.assoc, mapArr_proj, ← imageHom_comp, rightArr_proj, imageHom_comp,
      Category.assoc, Category.assoc, rightArr_proj,
      reassoc_of% eqToHom_proj hP' (mapFam_append η X Y), ← mapArr_proj hP hP',
      Category.assoc, imageHom_eqToHom, eqToHom_trans]
    rfl

/-- The image of a pair is compared with the pair of the images. -/
theorem mapTotal_mergeHom (X Y : Fam P n) :
    (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.map (mergeHom hP X Y) ≫
        mapTotal hP hP' η (pair (X.total hP) (Y.total hP)) ≫
          totalHom hP' (isFull_eqToHom hP' (mapFam_pair η (X.total hP) (Y.total hP))) ≫
            pairHom hP' (mapTotal hP hP' η X) (mapTotal hP hP' η Y) =
      mapTotal hP hP' η (X.append Y) ≫
        totalHom hP' (isFull_eqToHom hP' (mapFam_append η X Y)) ≫
          mergeHom hP' (X.mapFam η) (Y.mapFam η) := by
  have he := isFull_eqToHom hP' (mapFam_pair η (X.total hP) (Y.total hP))
  have hf := isFull_eqToHom hP' (mapFam_append η X Y)
  have hT := isFull_pairArr hP' (vert (mapTotal hP hP' η X)) (vert (mapTotal hP hP' η Y))
    (vert_base _) (vert_base _)
  have hm := isFull_mergeArr hP' (X.mapFam η) (Y.mapFam η)
  refine vert_injective ?_
  simp only [vert_comp, mergeHom, pairHom, vert_totalHom, ← imageHom_vert, onTotal_comp]
  refine hom_ext_of_isCocart ((isCocart_toTotal hP (X.append Y)).map η) ?_ ?_
  · simp only [Grothendieck.comp_base, imageHom_base, vert_base, onTotal_base]
    exact Category.id_comp _
  · rw [← imageHom_comp_assoc (η := η), toTotal_onTotal, imageHom_comp_assoc (η := η),
      map_toTotal_mapTotal_assoc, map_toTotal_mapTotal_assoc, toTotal_onTotal, toTotal_onTotal,
      ← Category.assoc, ← Category.assoc, ← Category.assoc (mapArr hP hP' η (X.append Y))]
    refine congrArg (· ≫ _) (hom_ext_entries hP'
      (X := pair ((X.mapFam η).total hP') ((Y.mapFam η).total hP')) ?_ fun c => ?_)
    · refine (congrArg₂ (· ≫ ·) ((congrArg₂ (· ≫ ·) (isFull_mergeArr hP X Y).2
        (congrArg Prod.snd (mapArr_base hP hP' η _))).trans (Category.id_comp _))
        ((congrArg₂ (· ≫ ·) he.2 hT.2).trans (Category.id_comp _))).trans
        ((Category.id_comp _).trans ?_)
      exact ((congrArg₂ (· ≫ ·) (congrArg Prod.snd (mapArr_base hP hP' η (X.append Y)))
        ((congrArg₂ (· ≫ ·) hf.2 hm.2).trans (Category.id_comp _))).trans
          (Category.id_comp _)).symm
    · simp only [Category.assoc]
      rw [pairArr_proj, mergeArr_proj,
        reassoc_of% eqToHom_proj hP' (mapFam_pair η (X.total hP) (Y.total hP)),
        reassoc_of% mapArr_proj hP hP' η (pair (X.total hP) (Y.total hP)),
        ← imageHom_comp_assoc (η := η), mergeArr_proj]
      refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) c
      · change imageHom η (leftArr hP X Y ≫ X.toTotal hP) ≫ eqToHom rfl ≫
            vert (mapTotal hP hP' η X) =
          mapArr hP hP' η (X.append Y) ≫ eqToHom _ ≫
            leftArr hP' (X.mapFam η) (Y.mapFam η) ≫ (X.mapFam η).toTotal hP'
        rw [eqToHom_refl, Category.id_comp, imageHom_comp, Category.assoc, map_toTotal_mapTotal,
          reassoc_of% map_leftArr hP hP' η X Y]
      · change imageHom η (rightArr hP X Y ≫ Y.toTotal hP) ≫ eqToHom rfl ≫
            vert (mapTotal hP hP' η Y) =
          mapArr hP hP' η (X.append Y) ≫ eqToHom _ ≫
            rightArr hP' (X.mapFam η) (Y.mapFam η) ≫ (Y.mapFam η).toTotal hP'
        rw [eqToHom_refl, Category.id_comp, imageHom_comp, Category.assoc, map_toTotal_mapTotal,
          reassoc_of% map_rightArr hP hP' η X Y]

/-- The image of an arrow of pairs is compared with the arrow of pairs of the images. -/
theorem map_pairHom {x y x' y' : P.obj (((1 : ℕ) : SegalGamma), n)} (f : x ⟶ x') (g : y ⟶ y') :
    (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.map (pairHom hP f g) ≫
        mapTotal hP hP' η (pair x' y') ≫
          totalHom hP' (isFull_eqToHom hP' (mapFam_pair η x' y')) =
      mapTotal hP hP' η (pair x y) ≫ totalHom hP' (isFull_eqToHom hP' (mapFam_pair η x y)) ≫
        pairHom hP' ((η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.map f)
          ((η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.map g) := by
  let F := (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor
  have he := isFull_eqToHom hP' (mapFam_pair η x y)
  have he' := isFull_eqToHom hP' (mapFam_pair η x' y')
  have hp := isFull_pairArr hP (vert f) (vert g) (vert_base f) (vert_base g)
  have hq := isFull_pairArr hP' (vert (F.map f)) (vert (F.map g)) (vert_base _) (vert_base _)
  refine vert_injective ?_
  rw [vert_comp, vert_comp, vert_comp, vert_comp, ← imageHom_vert η (pairHom hP f g)]
  simp only [pairHom, vert_totalHom, onTotal_comp]
  refine hom_ext_of_isCocart ((isCocart_toTotal hP (pair x y)).map η) ?_ ?_
  · simp only [Grothendieck.comp_base, imageHom_base, vert_base, onTotal_base]
    exact (Category.id_comp _).trans (congrArg (fun t => 𝟙 _ ≫ hom₂ (𝟙 _) t) (Category.id_comp _).symm)
  · rw [← imageHom_comp_assoc (η := η), toTotal_onTotal, imageHom_comp_assoc (η := η),
      map_toTotal_mapTotal_assoc, map_toTotal_mapTotal_assoc, toTotal_onTotal, toTotal_onTotal,
      ← Category.assoc, ← Category.assoc, ← Category.assoc (mapArr hP hP' η (pair x y))]
    refine congrArg (· ≫ _) (hom_ext_entries hP' (X := pair (F.obj x') (F.obj y')) ?_ fun c => ?_)
    · exact (congrArg₂ (· ≫ ·) ((congrArg₂ (· ≫ ·) hp.2
        (congrArg Prod.snd (mapArr_base hP hP' η (pair x' y')))).trans (Category.id_comp _))
          he'.2).trans ((Category.id_comp _).trans ((congrArg₂ (· ≫ ·)
            (congrArg Prod.snd (mapArr_base hP hP' η (pair x y)))
            ((congrArg₂ (· ≫ ·) he.2 hq.2).trans (Category.id_comp _))).trans
              (Category.id_comp _)).symm)
    · simp only [Category.assoc]
      rw [pairArr_proj, eqToHom_proj hP' (mapFam_pair η x' y'),
        reassoc_of% eqToHom_proj hP' (mapFam_pair η x y),
        reassoc_of% mapArr_proj hP hP' η (pair x' y'),
        reassoc_of% mapArr_proj hP hP' η (pair x y),
        ← imageHom_comp_assoc (η := η), pairArr_proj, imageHom_comp_assoc (η := η)]
      refine congrArg (imageHom η _ ≫ ·) ?_
      refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) c
      · change imageHom η (vert f) ≫ eqToHom rfl = eqToHom rfl ≫ vert (F.map f)
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, imageHom_vert]
      · change imageHom η (vert g) ≫ eqToHom rfl = eqToHom rfl ≫ vert (F.map g)
        rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, imageHom_vert]

/-- The image of a tensor product is the tensor product of the images. -/
theorem mapHom_tenHom {X Y X' Y' : Fam P n} (f : X.total hP ⟶ X'.total hP)
    (g : Y.total hP ⟶ Y'.total hP) :
    mapHom hP hP' η (tenHom hP f g) ≫
        totalHom hP' (isFull_eqToHom hP' (mapFam_append η X' Y')) =
      totalHom hP' (isFull_eqToHom hP' (mapFam_append η X Y)) ≫
        tenHom hP' (mapHom hP hP' η f) (mapHom hP hP' η g) := by
  let F := (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor
  have hm := mapTotal_mergeHom hP hP' η X Y
  have hm' := mapTotal_mergeHom hP hP' η X' Y'
  have hp : F.map (pairHom hP f g) ≫ mapTotal hP hP' η (pair (X'.total hP) (Y'.total hP)) ≫
      totalHom hP' (isFull_eqToHom hP' (mapFam_pair η (X'.total hP) (Y'.total hP))) =
      mapTotal hP hP' η (pair (X.total hP) (Y.total hP)) ≫
        totalHom hP' (isFull_eqToHom hP' (mapFam_pair η (X.total hP) (Y.total hP))) ≫
          pairHom hP' (F.map f) (F.map g) :=
    map_pairHom hP hP' η f g
  rw [← cancel_epi (mapTotal hP hP' η (X.append Y)), reassoc_of% mapTotal_mapHom,
    ← cancel_mono (mergeHom hP' (X'.mapFam η) (Y'.mapFam η))]
  simp only [Category.assoc]
  rw [tenHom_mergeHom, ← hm', ← reassoc_of% hm, ← Functor.map_comp_assoc, tenHom_mergeHom,
    Functor.map_comp_assoc, reassoc_of% hp, pairHom_comp, pairHom_comp, mapTotal_mapHom,
    mapTotal_mapHom]

variable {P'' : SegalGamma × K ⥤ Cat.{u, u}} (hP'' : HasSegalEquivalences P'') (η' : P' ⟶ P'')

/-- Comparisons of lifts compose. -/
theorem mapArr_comp (X : Fam P n) :
    mapArr hP hP'' (η ≫ η') X =
      imageHom η' (mapArr hP hP' η X) ≫ mapArr hP' hP'' η' (X.mapFam η) := by
  refine hom_ext_entries hP'' (X := X.mapFam (η ≫ η')) ?_ fun a => ?_
  · exact (congrArg Prod.snd (mapArr_base hP hP'' _ X)).trans
      ((congrArg₂ (· ≫ ·) (congrArg Prod.snd (mapArr_base hP hP' η X))
        (congrArg Prod.snd (mapArr_base hP' hP'' η' _))).trans (Category.id_comp _)).symm
  · rw [mapArr_proj, imageHom_comp_map, ← mapArr_proj hP hP' η X a, imageHom_comp]
    exact (congrArg (imageHom η' _ ≫ ·) (mapArr_proj hP' hP'' η' (X.mapFam η) a).symm).trans
      (Category.assoc _ _ _).symm

/-- Comparisons of totals compose. -/
theorem mapTotal_comp (X : Fam P n) :
    mapTotal hP hP'' (η ≫ η') X =
      (η'.app (((1 : ℕ) : SegalGamma), n)).toFunctor.map (mapTotal hP hP' η X) ≫
        mapTotal hP' hP'' η' (X.mapFam η) := by
  refine vert_injective (hom_ext_of_isCocart ((isCocart_toTotal hP X).map (η ≫ η')) rfl ?_)
  refine (map_toTotal_mapTotal hP hP'' (η ≫ η') X).trans ?_
  rw [mapArr_comp hP hP' η hP'' η', imageHom_comp_map]
  let L := imageHom η' (imageHom η (X.toTotal hP))
  have h₁ : L ≫ vert ((η'.app (((1 : ℕ) : SegalGamma), n)).toFunctor.map
      (mapTotal hP hP' η X)) = imageHom η' (mapArr hP hP' η X ≫ (X.mapFam η).toTotal hP') :=
    ((congrArg (L ≫ ·) (imageHom_vert η' (mapTotal hP hP' η X)).symm).trans
      (imageHom_comp η' _ _).symm).trans (congrArg (imageHom η') (map_toTotal_mapTotal hP hP' η X))
  refine Eq.trans ?_ (congrArg (L ≫ ·) (vert_comp _ _)).symm
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ vert (mapTotal hP' hP'' η' (X.mapFam η)))
    (h₁.trans (imageHom_comp η' _ _))).symm
  refine (Category.assoc _ _ _).trans ((congrArg (imageHom η' (mapArr hP hP' η X) ≫ ·)
    (map_toTotal_mapTotal hP' hP'' η' (X.mapFam η)).symm).trans (Category.assoc _ _ _).symm)

end Fam

namespace Mor

variable {n m : K} {hP}

/-- The image of an arrow of totals, with its ends. -/
@[simps]
noncomputable def map (f : Mor hP n) : Mor hP' n :=
  ⟨f.src.mapFam η, f.tgt.mapFam η, Fam.mapHom hP hP' η f.hom⟩

/-- The image of an identity. -/
theorem map_one (X : Fam P n) : map hP' η (one (hP := hP) X) = one (X.mapFam η) := by
  simp [map, Fam.mapHom, one]

/-- The image of a composite. -/
theorem map_comp (f g : Mor hP n) (h : f.tgt = g.src) :
    map hP' η (comp f g h) = comp (map hP' η f) (map hP' η g) (congrArg (Fam.mapFam η) h) := by
  obtain ⟨X, Y, f⟩ := f
  obtain ⟨Y', Z, g⟩ := g
  obtain rfl : Y = Y' := h
  simp [map, comp, Fam.mapHom]

/-- Images along composites. -/
theorem map_comp_map {P'' : SegalGamma × K ⥤ Cat.{u, u}} (hP'' : HasSegalEquivalences P'')
    (η' : P' ⟶ P'') (f : Mor hP n) : map hP'' (η ≫ η') f = map hP'' η' (map hP' η f) := by
  refine congrArg (Mor.mk _ _) ?_
  simp only [map, Fam.mapHom, Fam.mapTotal_comp hP hP' η hP'' η']
  simp
  have key : ∀ {a b c a' b' c' : P''.obj (((1 : ℕ) : SegalGamma), n)} (s₁ : a ⟶ b) (s₂ : b ⟶ c)
      [IsIso s₁] [IsIso s₂] (m : a ⟶ a') (t₁ : a' ⟶ b') (t₂ : b' ⟶ c'),
      inv (s₁ ≫ s₂) ≫ m ≫ t₁ ≫ t₂ = inv s₂ ≫ inv s₁ ≫ m ≫ t₁ ≫ t₂ := by
    intros
    simp
  exact @key _ _ _ _ _ _ _ _ inferInstance
    (inferInstanceAs (IsIso (Fam.mapTotal hP' hP'' η' (f.src.mapFam η)))) _ _ _

open Fam in
/-- Images commute with restriction. -/
theorem map_resM (θ : n ⟶ m) (f : Mor hP n) :
    map hP' η (resM θ f) = resM θ (map hP' η f) := by
  have hb : ∀ W : Fam P n, IsFull hP' (resArr hP' θ (W.mapFam η) ≫
      eqToHom (congrArg (lift hP') (mapFam_res η θ W))) θ := fun W =>
    have h := (isFull_resArr hP' θ (W.mapFam η)).comp hP' (isFull_eqToHom hP' (mapFam_res η θ W))
    ⟨h.1, h.2.trans (Category.comp_id θ)⟩
  refine (ext_of_isSquare hP' (f := resM θ (map hP' η f)) (g := map hP' η (resM θ f))
    (isCocart_resArr hP' θ (f.src.mapFam η)) (isSquare_resHom hP' θ _) ?_
    (mapFam_res η θ f.src) (mapFam_res η θ f.tgt) rfl rfl (hβ := hb f.src) (hβ' := hb f.tgt)).symm
  exact (isSquare_resHom hP θ f.hom).map hP hP' η _ _ (map_resArr hP hP' η θ f.src)
    (map_resArr hP hP' η θ f.tgt)

open Fam in
/-- The image of a tensor product. -/
theorem map_tenM (f g : Mor hP n) :
    map hP' η (tenM f g) = tenM (map hP' η f) (map hP' η g) := by
  refine ext_of_isSquare hP' (f := map hP' η (tenM f g))
    (g := tenM (map hP' η f) (map hP' η g)) (isCocart_id _) (isSquare_self hP' _) ?_
    (mapFam_append η f.src g.src) (mapFam_append η f.tgt g.tgt) (Category.id_comp _)
    (Category.id_comp _) (hβ := isFull_eqToHom hP' (mapFam_append η f.src g.src))
    (hβ' := isFull_eqToHom hP' (mapFam_append η f.tgt g.tgt))
  show Fam.IsSquare hP' _ _ (mapHom hP hP' η (tenHom hP f.hom g.hom))
    (tenHom hP' (mapHom hP hP' η f.hom) (mapHom hP hP' η g.hom))
  unfold Fam.IsSquare
  rw [← vert_totalHom hP' (isFull_eqToHom hP' (mapFam_append η f.tgt g.tgt)),
    ← vert_totalHom hP' (isFull_eqToHom hP' (mapFam_append η f.src g.src)), ← vert_comp,
    ← vert_comp]
  exact congrArg vert (mapHom_tenHom hP hP' η f.hom g.hom)

end Mor

section SquareData

open PointedMorita

variable {P P' : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{u, u}} (hP : HasSegalEquivalences P)
  (hP' : HasSegalEquivalences P') (η : P ⟶ P')

/-- The map of the data of squares of a natural transformation. -/
noncomputable def squareDataHom : (squareData hP).Hom (squareData hP') where
  ob x := Fam.mapFam η x
  mor f := Mor.map hP' η f
  src_mor _ := rfl
  tgt_mor _ := rfl
  mor_one x := Mor.map_one hP' η x
  mor_comp f g h := Mor.map_comp hP' η f g h
  ob_res θ x := (Fam.mapFam_res η θ.op x).symm
  mor_resM θ f := Mor.map_resM hP' η θ.op f
  ob_unit _ := Fam.mapFam_nil η
  ob_ten x y := Fam.mapFam_append η x y
  mor_tenM f g := Mor.map_tenM hP' η f g

/-- The map of a composite transformation is the composite of the maps. -/
theorem squareDataHom_comp {P'' : SegalGamma × SimplexCategoryᵒᵖ ⥤ Cat.{u, u}}
    (hP'' : HasSegalEquivalences P'') (η' : P' ⟶ P'') :
    squareDataHom hP hP'' (η ≫ η') =
      (squareDataHom hP hP' η).comp (squareDataHom hP' hP'' η') :=
  SquareData.Hom.ext rfl (funext₂ fun _ f => Mor.map_comp_map hP' η hP'' η' f)

end SquareData

end HigherCat.GammaFibred
