import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaSquareData

/-!
# Families and arrows of points over many entries

An object over `(⟨k⟩, n)` of a family of categories over `SegalGamma × K` gives the family of its
images under the Segal maps, whose total is isomorphic to the image under the fold, compatibly
with the entries.  An arrow over `(⟨k⟩, n)` gives an arrow of totals, compatibly with
composition and, strictly, with restriction along maps of `K`.

## Main definitions and results

* `HigherCat.GammaFibred.Fam.ofPoint`, `HigherCat.GammaFibred.Fam.ofPointHom`
* `HigherCat.GammaFibred.Mor.ofArrow`, with `HigherCat.GammaFibred.Mor.resM_ofArrow`.
-/

universe u

open CategoryTheory

namespace HigherCat.GammaFibred

/-- Pushes are natural in arrows of the fibre. -/
theorem vert_push {B : Type} [Category.{0} B] {P : B ⥤ Cat.{u, u}} {c d : B} (t : c ⟶ d)
    {z z' : P.obj c} (v : z ⟶ z') :
    push t z ≫ vert ((P.map t).toFunctor.map v) = vert v ≫ push t z' := by
  refine Grothendieck.ext _ _ ?_ ?_
  · simp only [Grothendieck.comp_base, push_base, vert_base]
    exact (Category.comp_id t).trans (Category.id_comp t).symm
  · simp [push, vert, eqToHom_map]
    erw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans_assoc]

/-- Two composites of pushes over one composite agree. -/
theorem push_comm {B : Type} [Category.{0} B] {P : B ⥤ Cat.{u, u}} {b c c' d : B} (s : b ⟶ c)
    (t : c ⟶ d) (s' : b ⟶ c') (t' : c' ⟶ d) (e : s ≫ t = s' ≫ t') (z : P.obj b)
    (h : (⟨d, (P.map t).toFunctor.obj ((P.map s).toFunctor.obj z)⟩ : Grothendieck P) =
      ⟨d, (P.map t').toFunctor.obj ((P.map s').toFunctor.obj z)⟩) :
    push s z ≫ push t _ ≫ eqToHom h = push s' z ≫ push t' _ := by
  have h' : (⟨d, (P.map t').toFunctor.obj ((P.map s').toFunctor.obj z)⟩ : Grothendieck P) =
      ⟨d, (P.map (s' ≫ t')).toFunctor.obj z⟩ :=
    congrArg (fun F : P.obj b ⟶ P.obj d => (⟨d, F.toFunctor.obj z⟩ : Grothendieck P))
      (P.map_comp s' t').symm
  rw [← cancel_mono (eqToHom h'), Category.assoc, Category.assoc, Category.assoc, eqToHom_trans,
    push_comp s t _ e.symm z _, push_comp s' t' _ rfl z h']

variable {K : Type} [Category.{0} K] {P : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P)

namespace Fam

variable {k : ℕ} {n m : K}

/-- The family of the images of an object under the Segal maps. -/
abbrev ofPoint (z : P.obj ((k : SegalGamma), n)) : Fam P n :=
  ⟨k, fun a => (P.map (hom₂ (SegalGamma.segalMorphism k a) (𝟙 n))).toFunctor.obj z⟩

/-- The arrow of an object into the lift of the family of its images. -/
noncomputable def ofPointArr (z : P.obj ((k : SegalGamma), n)) :
    pt P k n z ⟶ (ofPoint z).lift hP :=
  toLift hP (X := ofPoint z) (𝟙 _) (fun _ => push _ z) fun _ => (Category.id_comp _).symm

/-- The entries of this arrow. -/
@[reassoc]
theorem ofPointArr_proj (z : P.obj ((k : SegalGamma), n)) (a : Fin k) :
    ofPointArr hP z ≫ (ofPoint z).proj hP a =
      push (hom₂ (SegalGamma.segalMorphism k a) (𝟙 n)) z :=
  toLift_proj hP (X := ofPoint z) _ _ _ a

/-- The base of this arrow. -/
theorem ofPointArr_base (z : P.obj ((k : SegalGamma), n)) : (ofPointArr hP z).base = 𝟙 _ :=
  toLift_base hP (X := ofPoint z) _ _ _

/-- This arrow is cocartesian. -/
theorem isCocart_ofPointArr (z : P.obj ((k : SegalGamma), n)) : IsCocart (ofPointArr hP z) :=
  isCocart_of_proj hP (X := ofPoint z) fun a => by
    rw [ofPointArr_proj]
    exact isCocart_push _ _

/-- The arrow of an object to the total of the family of its images lies over the fold. -/
theorem ofPointArr_toTotal_base (z : P.obj ((k : SegalGamma), n)) :
    (ofPointArr hP z ≫ (ofPoint z).toTotal hP).base =
      hom₂ (SegalGamma.foldMorphism k) (𝟙 n) := by
  rw [Grothendieck.comp_base, ofPointArr_base, toTotal_base]
  exact Category.id_comp _

/-- The arrow of an object to the total of the family of its images is cocartesian. -/
theorem isCocart_ofPointArr_toTotal (z : P.obj ((k : SegalGamma), n)) :
    IsCocart (ofPointArr hP z ≫ (ofPoint z).toTotal hP) :=
  (isCocart_ofPointArr hP z).comp (isCocart_toTotal hP _)

/-- The image under the fold maps to the total of the family of the images. -/
theorem exists_ofPointHom (z : P.obj ((k : SegalGamma), n)) :
    ∃ h : (P.map (hom₂ (SegalGamma.foldMorphism k) (𝟙 n))).toFunctor.obj z ⟶ (ofPoint z).total hP,
      push (hom₂ (SegalGamma.foldMorphism k) (𝟙 n)) z ≫ vert h =
        ofPointArr hP z ≫ (ofPoint z).toTotal hP := by
  obtain ⟨g, hg, e⟩ := exists_factor (isCocart_push (hom₂ (SegalGamma.foldMorphism k) (𝟙 n)) z)
    (ofPointArr hP z ≫ (ofPoint z).toTotal hP) (𝟙 _)
    ((ofPointArr_toTotal_base hP z).trans (Category.comp_id _).symm)
  obtain ⟨h, rfl⟩ := exists_vert_eq g hg
  exact ⟨h, e⟩

/-- The isomorphism of the image under the fold with the total of the family of the images. -/
noncomputable def ofPointHom (z : P.obj ((k : SegalGamma), n)) :
    (P.map (hom₂ (SegalGamma.foldMorphism k) (𝟙 n))).toFunctor.obj z ⟶ (ofPoint z).total hP :=
  (exists_ofPointHom hP z).choose

/-- The defining property of this isomorphism. -/
@[reassoc]
theorem push_ofPointHom (z : P.obj ((k : SegalGamma), n)) :
    push (hom₂ (SegalGamma.foldMorphism k) (𝟙 n)) z ≫ vert (ofPointHom hP z) =
      ofPointArr hP z ≫ (ofPoint z).toTotal hP :=
  (exists_ofPointHom hP z).choose_spec

instance (z : P.obj ((k : SegalGamma), n)) : IsIso (ofPointHom hP z) :=
  (isCocart_vert_iff _).1 ((isCocart_push _ z).of_comp (by
    rw [push_ofPointHom]
    exact isCocart_ofPointArr_toTotal hP z))

/-- The restriction of the family of an object is the family of the restriction. -/
theorem ofPoint_res (θ : n ⟶ m) (z : P.obj ((k : SegalGamma), n)) :
    (ofPoint z).res θ = ofPoint ((P.map (hom₂ (𝟙 _) θ)).toFunctor.obj z) := by
  refine ext' rfl fun a => ?_
  have e : hom₂ (SegalGamma.segalMorphism k a) (𝟙 n) ≫ hom₂ (𝟙 _) θ =
      hom₂ (𝟙 _) θ ≫ hom₂ (SegalGamma.segalMorphism k a) (𝟙 m) :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp θ).trans (Category.comp_id θ).symm)
  exact congrArg (fun F : P.obj ((k : SegalGamma), n) ⟶ P.obj (((1 : ℕ) : SegalGamma), m) =>
    F.toFunctor.obj z) ((P.map_comp _ _).symm.trans ((congrArg P.map e).trans (P.map_comp _ _)))

/-- The arrows into the lifts of the families commute with restriction. -/
theorem ofPointArr_resArr (θ : n ⟶ m) (z : P.obj ((k : SegalGamma), n)) :
    ofPointArr hP z ≫ resArr hP θ (ofPoint z) ≫
        eqToHom (congrArg (lift hP) (ofPoint_res θ z)) =
      push (hom₂ (𝟙 _) θ) z ≫ ofPointArr hP ((P.map (hom₂ (𝟙 _) θ)).toFunctor.obj z) := by
  refine hom_ext_entries hP ?_ fun a => ?_
  · refine (congrArg₂ (· ≫ ·) (congrArg Prod.snd (ofPointArr_base hP z))
      (congrArg₂ (· ≫ ·) (isFull_resArr hP θ (ofPoint z)).2
        (eqToHom_base_snd hP (ofPoint_res θ z)))).trans ?_
    refine ((Category.id_comp _).trans (Category.comp_id θ)).trans ?_
    exact ((congrArg (fun t => θ ≫ t) (congrArg Prod.snd (ofPointArr_base hP _))).trans
      (Category.comp_id θ)).symm
  · rw [Category.assoc, Category.assoc, eqToHom_proj hP (ofPoint_res θ z),
      reassoc_of% resArr_proj hP θ (ofPoint z), Category.assoc, ofPointArr_proj,
      ofPointArr_proj_assoc]
    exact push_comm _ _ _ _ (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp θ).trans (Category.comp_id θ).symm)) z _

end Fam

namespace Mor

open Fam

variable {k : ℕ} {n m : K} {z z' z'' : P.obj ((k : SegalGamma), n)}

/-- The arrow between the totals of the families of the ends of an arrow over `(⟨k⟩, n)`. -/
noncomputable def ofArrowHom (v : z ⟶ z') :
    (ofPoint z).total hP ⟶ (ofPoint z').total hP :=
  inv (ofPointHom hP z) ≫
    (P.map (hom₂ (SegalGamma.foldMorphism k) (𝟙 n))).toFunctor.map v ≫ ofPointHom hP z'

/-- The arrow of totals of an arrow over `(⟨k⟩, n)`. -/
noncomputable def ofArrow (v : z ⟶ z') : Mor hP n :=
  ⟨ofPoint z, ofPoint z', ofArrowHom hP v⟩

/-- The defining property of this arrow of totals. -/
theorem ofPointArr_ofArrow (v : z ⟶ z') :
    ofPointArr hP z ≫ (ofPoint z).toTotal hP ≫ vert (ofArrowHom hP v) =
      vert v ≫ ofPointArr hP z' ≫ (ofPoint z').toTotal hP := by
  rw [← push_ofPointHom_assoc, ← push_ofPointHom]
  rw [ofArrowHom]
  rw [← vert_comp, IsIso.hom_inv_id_assoc]
  rw [vert_comp]
  exact (reassoc_of% vert_push (hom₂ (SegalGamma.foldMorphism k) (𝟙 n)) v) (vert (ofPointHom hP z'))

/-- The arrow of an identity. -/
theorem ofArrow_id (z : P.obj ((k : SegalGamma), n)) :
    ofArrow hP (𝟙 z) = one (ofPoint z) := by
  simp [ofArrow, ofArrowHom, one]

/-- The arrow of a composite. -/
theorem ofArrow_comp (v : z ⟶ z') (w : z' ⟶ z'') :
    ofArrow hP (v ≫ w) = comp (ofArrow hP v) (ofArrow hP w) rfl := by
  simp [ofArrow, ofArrowHom, comp]

/-- The arrow of an invertible arrow is invertible. -/
theorem isIso_ofArrow (v : z ⟶ z') [IsIso v] : IsIso (ofArrow hP v).hom := by
  simp only [ofArrow, ofArrowHom]
  infer_instance

/-- Restriction of the arrow of totals of an arrow is the arrow of its restriction. -/
theorem resM_ofArrow (θ : n ⟶ m) (v : z ⟶ z') :
    resM θ (ofArrow hP v) = ofArrow hP ((P.map (hom₂ (𝟙 _) θ)).toFunctor.map v) := by
  have hb : ∀ w : P.obj ((k : SegalGamma), n), IsFull hP
      (resArr hP θ (ofPoint w) ≫ eqToHom (congrArg (Fam.lift hP) (ofPoint_res θ w))) θ := fun w =>
    have h := (isFull_resArr hP θ (ofPoint w)).comp hP (isFull_eqToHom hP (ofPoint_res θ w))
    ⟨h.1, h.2.trans (Category.comp_id θ)⟩
  refine ext_of_isSquare hP (f := resM θ (ofArrow hP v))
    (g := ofArrow hP ((P.map (hom₂ (𝟙 _) θ)).toFunctor.map v))
    (isCocart_resArr hP θ (ofPoint z)) (isSquare_resHom hP θ (ofArrowHom hP v)) ?_
    (ofPoint_res θ z) (ofPoint_res θ z') rfl rfl (hβ := hb z) (hβ' := hb z')
  change vert (ofArrowHom hP v) ≫ onTotal hP (hb z') =
    onTotal hP (hb z) ≫ vert (ofArrowHom hP ((P.map (hom₂ (𝟙 _) θ)).toFunctor.map v))
  refine hom_ext_of_isCocart (isCocart_ofPointArr_toTotal hP z) ?_ ?_
  · rw [Grothendieck.comp_base, Grothendieck.comp_base, vert_base, vert_base, onTotal_base,
      onTotal_base]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · simp only [Category.assoc]
    rw [reassoc_of% ofPointArr_ofArrow hP v, toTotal_onTotal, toTotal_onTotal_assoc]
    simp only [Category.assoc]
    rw [reassoc_of% ofPointArr_resArr hP θ z', reassoc_of% ofPointArr_resArr hP θ z,
      ofPointArr_ofArrow, reassoc_of% vert_push (hom₂ (𝟙 _) θ) v]

end Mor

end HigherCat.GammaFibred
