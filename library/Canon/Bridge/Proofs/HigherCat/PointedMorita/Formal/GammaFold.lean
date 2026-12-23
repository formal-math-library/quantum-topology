import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.GammaMapPoints

/-!
# Arrows between folds

An arrow between the images under the folds of an object over `(⟨k⟩, n)` and of one over
`(⟨l⟩, n)` gives an arrow between the totals of the families of their entries, compatibly with
composition, with restriction and with maps of families of categories. The one entry of a fold is
isomorphic to the entries, and an arrow of two entries is the tensor product of their two.

## Main definitions and results

* `HigherCat.GammaFibred.Fam.fold`, with `HigherCat.GammaFibred.Fam.fold_res`
* `HigherCat.GammaFibred.Mor.ofFold`, with `HigherCat.GammaFibred.Mor.resM_ofFold`,
  `HigherCat.GammaFibred.Mor.map_ofFold`, `HigherCat.GammaFibred.Mor.ofFold_ofArrow`
* `HigherCat.GammaFibred.Mor.foldIso`, `HigherCat.GammaFibred.Mor.ofArrow_two`.
-/

universe u

open CategoryTheory

namespace HigherCat.GammaFibred

variable {K : Type} [Category.{0} K] {P P' : SegalGamma × K ⥤ Cat.{u, u}}
  (hP : HasSegalEquivalences P)

/-- Vertical arrows of identifications are identifications. -/
theorem vert_eqToHom {B : Type} [Category.{0} B] {Q : B ⥤ Cat.{u, u}} {c : B} {a b : Q.obj c}
    (h : a = b) :
    vert (eqToHom h) =
      eqToHom (congrArg (fun y => (⟨c, y⟩ : Grothendieck Q)) h) := by
  subst h
  simp [vert_id]

namespace Fam

variable {k l : ℕ} {n m : K}

/-- The image of an object under the fold. -/
abbrev fold (z : P.obj ((k : SegalGamma), n)) : P.obj (((1 : ℕ) : SegalGamma), n) :=
  (P.map (hom₂ (SegalGamma.foldMorphism k) (𝟙 n))).toFunctor.obj z

/-- The fold of one entry is the entry. -/
theorem fold_one (e : P.obj (((1 : ℕ) : SegalGamma), n)) : fold e = e := by
  have h : SegalGamma.foldMorphism 1 = (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) :=
    SegalGamma.hom_ext (by decide)
  rw [fold, h]
  exact congrArg (fun F : P.obj (((1 : ℕ) : SegalGamma), n) ⟶ P.obj (((1 : ℕ) : SegalGamma), n) =>
    F.toFunctor.obj e) (P.map_id _)

/-- The entry of one entry is the entry. -/
theorem segal_one (e : P.obj (((1 : ℕ) : SegalGamma), n)) :
    (P.map (hom₂ (SegalGamma.segalMorphism 1 0) (𝟙 n))).toFunctor.obj e = e := by
  have h : SegalGamma.segalMorphism 1 0 = (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) :=
    SegalGamma.hom_ext (by decide)
  rw [h]
  exact congrArg (fun F : P.obj (((1 : ℕ) : SegalGamma), n) ⟶ P.obj (((1 : ℕ) : SegalGamma), n) =>
    F.toFunctor.obj e) (P.map_id _)

/-- The `a`th entry of an object. -/
abbrev entry (z : P.obj ((k : SegalGamma), n)) (a : Fin k) : P.obj (((1 : ℕ) : SegalGamma), n) :=
  (P.map (hom₂ (SegalGamma.segalMorphism k a) (𝟙 n))).toFunctor.obj z

/-- The family of an object of two entries is that of the two entries. -/
theorem ofPoint_two (z : P.obj (((2 : ℕ) : SegalGamma), n)) :
    ofPoint z = (ofPoint (entry z 0)).append (ofPoint (entry z 1)) := by
  refine ext' rfl fun a => ?_
  change Fin 2 at a
  fin_cases a
  · exact (segal_one _).symm
  · exact (segal_one _).symm

/-- The first block of the arrow into the lift of two entries. -/
theorem ofPointArr_leftArr (z : P.obj (((2 : ℕ) : SegalGamma), n)) :
    ofPointArr hP z ≫ eqToHom (congrArg (lift hP) (ofPoint_two z)) ≫
        leftArr hP (ofPoint (entry z 0)) (ofPoint (entry z 1)) =
      push (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 n)) z ≫ ofPointArr hP (entry z 0) := by
  refine hom_ext_entries hP (X := ofPoint (entry z 0)) ?_ fun a => ?_
  · exact (comp_base_snd (congrArg Prod.snd (ofPointArr_base hP z))
      (comp_base_snd (eqToHom_base_snd hP (ofPoint_two z))
        (congrArg Prod.snd (leftArr_base hP _ _)))).trans
      (comp_base_snd rfl (congrArg Prod.snd (ofPointArr_base hP (entry z 0)))).symm
  · change Fin 1 at a
    obtain rfl := Subsingleton.elim a 0
    rw [Category.assoc, Category.assoc, leftArr_proj, reassoc_of% eqToHom_proj hP (ofPoint_two z),
      Category.assoc, ofPointArr_proj, ofPointArr_proj_assoc, eqToHom_trans]
    have e : hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 n) = hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 n) ≫
        hom₂ (SegalGamma.segalMorphism 1 0) (𝟙 n) := by
      rw [show SegalGamma.segalMorphism 1 0 = (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ))
        from SegalGamma.hom_ext (by decide)]
      exact (Category.comp_id _).symm
    refine (congrArg (· ≫ eqToHom _) (push_comp (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 n))
      (hom₂ (SegalGamma.segalMorphism 1 0) (𝟙 n)) _ e z
      (congrArg (pt P 1 n) (segal_one (entry z 0)))).symm).trans ?_
    simp

/-- The second block of the arrow into the lift of two entries. -/
theorem ofPointArr_rightArr (z : P.obj (((2 : ℕ) : SegalGamma), n)) :
    ofPointArr hP z ≫ eqToHom (congrArg (lift hP) (ofPoint_two z)) ≫
        rightArr hP (ofPoint (entry z 0)) (ofPoint (entry z 1)) =
      push (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 n)) z ≫ ofPointArr hP (entry z 1) := by
  refine hom_ext_entries hP (X := ofPoint (entry z 1)) ?_ fun a => ?_
  · exact (comp_base_snd (congrArg Prod.snd (ofPointArr_base hP z))
      (comp_base_snd (eqToHom_base_snd hP (ofPoint_two z))
        (congrArg Prod.snd (rightArr_base hP _ _)))).trans
      (comp_base_snd rfl (congrArg Prod.snd (ofPointArr_base hP (entry z 1)))).symm
  · change Fin 1 at a
    obtain rfl := Subsingleton.elim a 0
    rw [Category.assoc, Category.assoc, rightArr_proj, reassoc_of% eqToHom_proj hP (ofPoint_two z),
      Category.assoc, ofPointArr_proj, ofPointArr_proj_assoc, eqToHom_trans]
    have e : hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 n) = hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 n) ≫
        hom₂ (SegalGamma.segalMorphism 1 0) (𝟙 n) := by
      rw [show SegalGamma.segalMorphism 1 0 = (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ))
        from SegalGamma.hom_ext (by decide)]
      exact (Category.comp_id _).symm
    refine (congrArg (· ≫ eqToHom _) (push_comp (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 n))
      (hom₂ (SegalGamma.segalMorphism 1 0) (𝟙 n)) _ e z
      (congrArg (pt P 1 n) (segal_one (entry z 1)))).symm).trans ?_
    simp

/-- The fold of a restriction is the restriction of the fold. -/
theorem fold_res (θ : n ⟶ m) (z : P.obj ((k : SegalGamma), n)) :
    (P.map (hom₂ (𝟙 _) θ)).toFunctor.obj (fold z) =
      fold ((P.map (hom₂ (𝟙 _) θ)).toFunctor.obj z) := by
  have e : hom₂ (SegalGamma.foldMorphism k) (𝟙 n) ≫ hom₂ (𝟙 _) θ =
      hom₂ (𝟙 _) θ ≫ hom₂ (SegalGamma.foldMorphism k) (𝟙 m) :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp θ).trans (Category.comp_id θ).symm)
  exact congrArg (fun F : P.obj ((k : SegalGamma), n) ⟶ P.obj (((1 : ℕ) : SegalGamma), m) =>
    F.toFunctor.obj z) ((P.map_comp _ _).symm.trans ((congrArg P.map e).trans (P.map_comp _ _)))

/-- The isomorphisms of folds with totals commute with restriction. -/
theorem ofPointHom_onTotal (θ : n ⟶ m) (z : P.obj ((k : SegalGamma), n))
    (h : IsFull hP (resArr hP θ (ofPoint z) ≫ eqToHom (congrArg (lift hP) (ofPoint_res θ z))) θ) :
    vert (ofPointHom hP z) ≫ onTotal hP h =
      push (hom₂ (𝟙 _) θ) (fold z) ≫ eqToHom (congrArg (pt P 1 m) (fold_res θ z)) ≫
        vert (ofPointHom hP ((P.map (hom₂ (𝟙 _) θ)).toFunctor.obj z)) := by
  refine hom_ext_of_isCocart (isCocart_push (hom₂ (SegalGamma.foldMorphism k) (𝟙 n)) z) ?_ ?_
  · rw [Grothendieck.comp_base, Grothendieck.comp_base, Grothendieck.comp_base, vert_base,
      vert_base, onTotal_base, Grothendieck.base_eqToHom, eqToHom_refl, push_base]
    exact (Category.id_comp _).trans
      ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (Category.comp_id _)).symm
  · rw [push_ofPointHom_assoc, toTotal_onTotal, Category.assoc,
      reassoc_of% ofPointArr_resArr hP θ z, ← push_ofPointHom]
    refine ((reassoc_of% push_comm (hom₂ (SegalGamma.foldMorphism k) (𝟙 n)) (hom₂ (𝟙 _) θ)
      (hom₂ (𝟙 _) θ) (hom₂ (SegalGamma.foldMorphism k) (𝟙 m)) ?_ z
      (congrArg (pt P 1 m) (fold_res θ z))) _).symm
    exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.id_comp θ).trans (Category.comp_id θ).symm)

end Fam

namespace Mor

open Fam

variable {k l r : ℕ} {n m : K} {z : P.obj ((k : SegalGamma), n)}
  {w : P.obj ((l : SegalGamma), n)} {x : P.obj ((r : SegalGamma), n)}

/-- The arrow of totals of an arrow between folds. -/
noncomputable def ofFold (v : fold z ⟶ fold w) : Mor hP n :=
  ⟨ofPoint z, ofPoint w, inv (ofPointHom hP z) ≫ v ≫ ofPointHom hP w⟩

/-- The arrow of totals of an identity of a fold. -/
theorem ofFold_id (z : P.obj ((k : SegalGamma), n)) :
    ofFold hP (𝟙 (fold z)) = one (ofPoint z) := by
  simp [ofFold, one]

/-- The arrow of totals of a composite. -/
theorem ofFold_comp (v : fold z ⟶ fold w) (v' : fold w ⟶ fold x) :
    ofFold hP (v ≫ v') = comp (ofFold hP v) (ofFold hP v') rfl := by
  simp [ofFold, comp]

/-- The arrow of totals of an invertible arrow is invertible. -/
theorem isIso_ofFold (v : fold z ⟶ fold w) [IsIso v] : IsIso (ofFold hP v).hom := by
  simp only [ofFold]
  infer_instance

/-- The arrow of totals of the fold of an arrow is that of the arrow. -/
theorem ofFold_ofArrow {z' : P.obj ((k : SegalGamma), n)} (v : z ⟶ z') :
    ofFold hP ((P.map (hom₂ (SegalGamma.foldMorphism k) (𝟙 n))).toFunctor.map v) =
      ofArrow hP v :=
  rfl

/-- Restriction of the arrow of totals of an arrow between folds. -/
theorem resM_ofFold (θ : n ⟶ m) (v : fold z ⟶ fold w) :
    resM θ (ofFold hP v) = ofFold hP (eqToHom (fold_res θ z).symm ≫
      (P.map (hom₂ (𝟙 _) θ)).toFunctor.map v ≫ eqToHom (fold_res θ w)) := by
  have hb : ∀ {j : ℕ} (y : P.obj ((j : SegalGamma), n)), IsFull hP
      (resArr hP θ (ofPoint y) ≫ eqToHom (congrArg (Fam.lift hP) (ofPoint_res θ y))) θ := fun y =>
    have h := (isFull_resArr hP θ (ofPoint y)).comp hP (isFull_eqToHom hP (ofPoint_res θ y))
    ⟨h.1, h.2.trans (Category.comp_id θ)⟩
  refine ext_of_isSquare hP (f := resM θ (ofFold hP v)) (g := ofFold hP _)
    (isCocart_resArr hP θ (ofPoint z)) (isSquare_resHom hP θ (ofFold hP v).hom) ?_
    (ofPoint_res θ z) (ofPoint_res θ w) rfl rfl (hβ := hb z) (hβ' := hb w)
  change vert (inv (ofPointHom hP z) ≫ v ≫ ofPointHom hP w) ≫ onTotal hP (hb w) =
    onTotal hP (hb z) ≫ vert (inv (ofPointHom hP _) ≫ (_ ≫ _ ≫ _) ≫ ofPointHom hP _)
  have := isIso_vert (ofPointHom hP z)
  rw [← cancel_epi (vert (ofPointHom hP z)), ← reassoc_of% vert_comp, IsIso.hom_inv_id_assoc,
    vert_comp, Category.assoc, ofPointHom_onTotal, reassoc_of% ofPointHom_onTotal hP θ z,
    ← vert_comp (ofPointHom hP _) (inv _ ≫ _), IsIso.hom_inv_id_assoc, vert_comp, vert_comp,
    vert_comp, vert_eqToHom, vert_eqToHom, Category.assoc, Category.assoc, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp, ← Category.assoc, ← vert_push (hom₂ (𝟙 _) θ) v,
    Category.assoc]

variable (hP' : HasSegalEquivalences P') (η : P ⟶ P')

/-- The image of a fold is the fold of the image. -/
theorem map_fold (z : P.obj ((k : SegalGamma), n)) :
    (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.obj (fold z) =
      fold ((η.app ((k : SegalGamma), n)).toFunctor.obj z) :=
  congrArg (fun F : P.obj ((k : SegalGamma), n) ⟶ P'.obj (((1 : ℕ) : SegalGamma), n) =>
    F.toFunctor.obj z) (η.naturality (hom₂ (SegalGamma.foldMorphism k) (𝟙 n)))

/-- The isomorphisms of folds with totals commute with maps. -/
theorem map_ofPointHom (z : P.obj ((k : SegalGamma), n)) :
    (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.map (ofPointHom hP z) ≫
        mapTotal hP hP' η (ofPoint z) ≫ totalHom hP' (isFull_eqToHom hP' (mapFam_ofPoint η z)) =
      eqToHom (map_fold η z) ≫ ofPointHom hP' ((η.app ((k : SegalGamma), n)).toFunctor.obj z) := by
  refine vert_injective ?_
  rw [vert_comp, vert_comp, vert_comp, vert_totalHom, ← imageHom_vert, vert_eqToHom]
  refine hom_ext_of_isCocart
    ((isCocart_push (hom₂ (SegalGamma.foldMorphism k) (𝟙 n)) z).map η) ?_ ?_
  · rw [Grothendieck.comp_base, Grothendieck.comp_base, Grothendieck.comp_base, imageHom_base,
      vert_base, vert_base, vert_base, onTotal_base, Grothendieck.base_eqToHom, eqToHom_refl]
    exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans rfl
  · rw [← imageHom_comp_assoc, push_ofPointHom, imageHom_comp_assoc, map_toTotal_mapTotal_assoc,
      toTotal_onTotal, reassoc_of% map_ofPointArr hP hP' η z, imageHom_push η, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, push_ofPointHom]
    exact congrArg (pt P' 1 n) (map_fold η z).symm

/-- The image of the arrow of totals of an arrow between folds. -/
theorem map_ofFold (v : fold z ⟶ fold w) :
    map hP' η (ofFold hP v) = ofFold hP' (eqToHom (map_fold η z).symm ≫
      (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor.map v ≫ eqToHom (map_fold η w)) := by
  let F := (η.app (((1 : ℕ) : SegalGamma), n)).toFunctor
  let z' := (η.app ((k : SegalGamma), n)).toFunctor.obj z
  let w' := (η.app ((l : SegalGamma), n)).toFunctor.obj w
  let e : fold z' ⟶ fold w' := eqToHom (map_fold η z).symm ≫ F.map v ≫ eqToHom (map_fold η w)
  suffices key : mapHom hP hP' η (inv (ofPointHom hP z) ≫ v ≫ ofPointHom hP w) ≫
      totalHom hP' (isFull_eqToHom hP' (mapFam_ofPoint η w)) =
        totalHom hP' (isFull_eqToHom hP' (mapFam_ofPoint η z)) ≫
          (inv (ofPointHom hP' z') ≫ e ≫ ofPointHom hP' w') from
    ext_of_totalHom (mapFam_ofPoint η z) (mapFam_ofPoint η w) key
  rw [← cancel_epi (mapTotal hP hP' η (ofPoint z)), reassoc_of% mapTotal_mapHom,
    ← cancel_epi (F.map (ofPointHom hP z)), reassoc_of% map_ofPointHom hP hP' η z,
    IsIso.hom_inv_id_assoc, ← Functor.map_comp_assoc, IsIso.hom_inv_id_assoc,
    Functor.map_comp_assoc, map_ofPointHom hP hP' η w]
  simp [e, z', w']

/-- The isomorphism of the one entry of the fold with the entries of an object. -/
noncomputable abbrev foldIso (z : P.obj ((k : SegalGamma), n)) : Mor hP n :=
  ofFold hP (eqToHom (fold_one (fold z)))

/-- Its inverse. -/
noncomputable abbrev foldIsoInv (z : P.obj ((k : SegalGamma), n)) : Mor hP n :=
  ofFold hP (eqToHom (fold_one (fold z)).symm)

/-- The two are inverse to each other. -/
theorem comp_foldIso (z : P.obj ((k : SegalGamma), n)) :
    comp (foldIso hP z) (foldIsoInv hP z) rfl = one (ofPoint (fold z)) ∧
      comp (foldIsoInv hP z) (foldIso hP z) rfl = one (ofPoint z) := by
  constructor <;> rw [← ofFold_comp, eqToHom_trans, eqToHom_refl, ofFold_id]

/-- Arrows between one entry and its fold intertwine the arrows of an arrow and of its fold. -/
theorem foldIso_comp_ofArrow {z' : P.obj ((k : SegalGamma), n)} (v : z ⟶ z') :
    comp (foldIso hP z) (ofArrow hP v) rfl =
      comp (ofArrow hP ((P.map (hom₂ (SegalGamma.foldMorphism k) (𝟙 n))).toFunctor.map v))
        (foldIso hP z') rfl := by
  let f := (P.map (hom₂ (SegalGamma.foldMorphism k) (𝟙 n))).toFunctor.map v
  have e : SegalGamma.foldMorphism 1 = (𝟙 _ : @Quiver.Hom SegalGamma _ (1 : ℕ) (1 : ℕ)) :=
    SegalGamma.hom_ext (by decide)
  have h : (P.map (hom₂ (SegalGamma.foldMorphism 1) (𝟙 n))).toFunctor.map f =
      eqToHom (fold_one (fold z)) ≫ f ≫ eqToHom (fold_one (fold z')).symm :=
    Functor.congr_hom (F := (P.map (hom₂ (SegalGamma.foldMorphism 1) (𝟙 n))).toFunctor)
      (G := 𝟭 _) ((congrArg (fun t => (P.map (hom₂ t (𝟙 n))).toFunctor) e).trans
        (congrArg Cat.Hom.toFunctor (P.map_id _))) f
  refine (ofFold_comp hP (eqToHom (fold_one (fold z))) f).symm.trans ?_
  refine Eq.trans (congrArg (ofFold hP) ?_)
    (ofFold_comp hP ((P.map (hom₂ (SegalGamma.foldMorphism 1) (𝟙 n))).toFunctor.map f)
      (eqToHom (fold_one (fold z'))))
  rw [h]
  simp [f]

/-- The arrow of an arrow of two entries is the tensor product of the arrows of the entries. -/
theorem ofArrow_two {y y' : P.obj (((2 : ℕ) : SegalGamma), n)} (v : y ⟶ y') :
    ofArrow hP v =
      tenM (ofArrow hP ((P.map (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 n))).toFunctor.map v))
        (ofArrow hP ((P.map (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 n))).toFunctor.map v)) := by
  let f := ofArrowHom hP ((P.map (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 n))).toFunctor.map v)
  let g := ofArrowHom hP ((P.map (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 n))).toFunctor.map v)
  suffices key : ofArrowHom hP v ≫ totalHom hP (isFull_eqToHom hP (ofPoint_two y')) =
      totalHom hP (isFull_eqToHom hP (ofPoint_two y)) ≫ tenHom hP f g from
    ext_of_totalHom (g := tenM (ofArrow hP _) (ofArrow hP _)) (ofPoint_two y) (ofPoint_two y') key
  rw [← cancel_mono (mergeHom hP (ofPoint (entry y' 0)) (ofPoint (entry y' 1))), Category.assoc,
    Category.assoc, tenHom_mergeHom]
  refine vert_injective ?_
  simp only [vert_comp, mergeHom, pairHom, vert_totalHom, onTotal_comp]
  refine hom_ext_of_isCocart (isCocart_ofPointArr_toTotal hP y) ?_ ?_
  · simp only [Grothendieck.comp_base, vert_base, onTotal_base]
    simp [hom₂]
  · rw [Category.assoc, reassoc_of% ofPointArr_ofArrow hP v, Category.assoc, toTotal_onTotal,
      toTotal_onTotal, ← Category.assoc (ofPointArr hP y'), ← Category.assoc (vert v),
      ← Category.assoc (ofPointArr hP y)]
    refine congrArg (· ≫ _) (hom_ext_entries hP
      (X := pair ((ofPoint (entry y' 0)).total hP) ((ofPoint (entry y' 1)).total hP)) ?_
      fun c => ?_)
    · have m := (isFull_mergeArr hP (ofPoint (entry y' 0)) (ofPoint (entry y' 1))).2
      refine (comp_base_snd rfl (comp_base_snd (congrArg Prod.snd (ofPointArr_base hP y'))
        (comp_base_snd (eqToHom_base_snd hP (ofPoint_two y')) m))).trans
        (comp_base_snd (congrArg Prod.snd (ofPointArr_base hP y))
          (comp_base_snd (eqToHom_base_snd hP (ofPoint_two y))
            (comp_base_snd (isFull_mergeArr hP _ _).2 (isFull_pairArr hP _ _ _ _).2))).symm
    · simp only [Category.assoc]
      rw [mergeArr_proj, pairArr_proj, mergeArr_proj_assoc]
      refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) c
      · change vert v ≫ ofPointArr hP y' ≫ eqToHom _ ≫ leftArr hP _ _ ≫ Fam.toTotal hP _ =
          ofPointArr hP y ≫ eqToHom _ ≫ (leftArr hP _ _ ≫ Fam.toTotal hP _) ≫ vert f
        rw [reassoc_of% ofPointArr_leftArr hP y', Category.assoc,
          reassoc_of% ofPointArr_leftArr hP y,
          ← reassoc_of% vert_push (hom₂ (SegalGamma.segalMorphism 2 0) (𝟙 n)) v,
          ← ofPointArr_ofArrow]
      · change vert v ≫ ofPointArr hP y' ≫ eqToHom _ ≫ rightArr hP _ _ ≫ Fam.toTotal hP _ =
          ofPointArr hP y ≫ eqToHom _ ≫ (rightArr hP _ _ ≫ Fam.toTotal hP _) ≫ vert g
        rw [reassoc_of% ofPointArr_rightArr hP y', Category.assoc,
          reassoc_of% ofPointArr_rightArr hP y,
          ← reassoc_of% vert_push (hom₂ (SegalGamma.segalMorphism 2 1) (𝟙 n)) v,
          ← ofPointArr_ofArrow]

end Mor

end HigherCat.GammaFibred
