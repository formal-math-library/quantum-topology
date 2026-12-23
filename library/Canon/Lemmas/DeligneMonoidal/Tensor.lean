/-
The tensor homomorphism of finite semisimple linear categories given by the Deligne product.
-/
import Canon.Lemmas.DeligneMonoidal.Points
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# The Deligne product as a homomorphism of bicategories

For 1-cells `F`, `G` the 1-cell `F ⊗ G` sends `x ⊠ y` to `F x ⊠ G y`, and for 2-cells `η`, `θ`
the component of `η ⊗ θ` at `x ⊠ y` is `η x ⊠ θ y`.  The comparisons with identities and
composites are identities on pure tensors.

* `Deligne.tensor`: this homomorphism `FinSemisimpleLinCat k × FinSemisimpleLinCat k ⥤ᵖ
  FinSemisimpleLinCat k`.
-/

universe w v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat.Deligne

variable {k : Type w} [Field k]
  {C C' C'' D D' D'' : FinSemisimpleLinCat.{w, v, u} k}

/-- The bilinear functor `(x, y) ↦ F x ⊠ G y`. -/
noncomputable abbrev tensorBilin (F : C ⟶ C') (G : D ⟶ D') :
    C.carrier ⥤ D.carrier ⥤ DeligneSum k C'.carrier D'.carrier :=
  F.functor ⋙ DeligneSum.boxCurried k C' D' ⋙
    (Functor.whiskeringLeft D.carrier D'.carrier _).obj G.functor

instance tensorBilin_bilinear (F : C ⟶ C') (G : D ⟶ D') :
    IsBilinearCurried k (tensorBilin F G) where
  add_left f f' y := by
    change ((DeligneSum.boxCurried k _ _).map (F.functor.map (f + f'))).app _ = _
    rw [F.functor.map_add]
    exact IsBilinearCurried.add_left (k := k) (B := DeligneSum.boxCurried k C' D') _ _ _
  smul_left a f y := by
    change ((DeligneSum.boxCurried k _ _).map (F.functor.map (a • f))).app _ = _
    rw [F.functor.map_smul]
    exact IsBilinearCurried.smul_left (k := k) (B := DeligneSum.boxCurried k C' D') _ _ _
  add_right x y y' g g' := by
    change ((DeligneSum.boxCurried k _ _).obj (F.functor.obj x)).map (G.functor.map (g + g')) = _
    rw [G.functor.map_add]
    exact IsBilinearCurried.add_right (k := k) (B := DeligneSum.boxCurried k C' D') _ _ _
  smul_right x y y' a g := by
    change ((DeligneSum.boxCurried k _ _).obj (F.functor.obj x)).map (G.functor.map (a • g)) = _
    rw [G.functor.map_smul]
    exact IsBilinearCurried.smul_right (k := k) (B := DeligneSum.boxCurried k C' D') _ _ _

variable [IsAlgClosed k]

/-- The tensor product `F ⊗ G` of two 1-cells. -/
noncomputable def tensorHom (F : C ⟶ C') (G : D ⟶ D') : prodObj C D ⟶ prodObj C' D' :=
  extendHom (tensorBilin F G)

instance tensorHom_additive (F : C ⟶ C') (G : D ⟶ D') : (tensorHom F G).functor.Additive :=
  Hom.additive _

instance tensorHom_linear (F : C ⟶ C') (G : D ⟶ D') : (tensorHom F G).functor.Linear k :=
  Hom.linear _

variable {I : Type u} [Category.{v} I]

/-- `F ⊗ G` carries pure tensors to the pure tensors of the images. -/
theorem tens_comp_tensorHom (F : C ⟶ C') (G : D ⟶ D') (P : I ⥤ C.carrier) (Q : I ⥤ D.carrier) :
    tens P Q ⋙ (tensorHom F G).functor = tens (P ⋙ F.functor) (Q ⋙ G.functor) := by
  refine (tens_comp_extend _ P Q).trans (CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (DeligneSum.box k C' D').map (Prod.mkHom (F.functor.map (P.map f)) (𝟙 _)) ≫
      (DeligneSum.box k C' D').map (Prod.mkHom (𝟙 _) (G.functor.map (Q.map f))) = _
  rw [← Functor.map_comp]
  exact congrArg (DeligneSum.box k C' D').map
    (Prod.ext (Category.comp_id _) (Category.id_comp _))

instance mapsToTensorHom (F : C ⟶ C') (G : D ⟶ D') (P : I ⥤ C.carrier) (Q : I ⥤ D.carrier)
    (P' : I ⥤ C'.carrier) (Q' : I ⥤ D'.carrier) [hF : MapsTo F P P'] [hG : MapsTo G Q Q'] :
    MapsTo (tensorHom F G) (tens P Q) (tens P' Q') :=
  ⟨(tens_comp_tensorHom F G P Q).trans (congrArg₂ tens hF.eq hG.eq)⟩

/-- `F ⊗ G` on a pure tensor of morphisms. -/
theorem tensorHom_map_box (F : C ⟶ C') (G : D ⟶ D') {x x' : C} {y y' : D} (f : x ⟶ x')
    (g : y ⟶ y') :
    (tensorHom F G).functor.map ((DeligneSum.box k C D).map (Prod.mkHom f g)) =
      (DeligneSum.box k C' D').map (Prod.mkHom (F.functor.map f) (G.functor.map g)) := by
  refine (DeligneSum.extend_map_box (tensorBilin F G) f g).trans ?_
  change (DeligneSum.box k C' D').map (Prod.mkHom (F.functor.map f) (𝟙 _)) ≫
      (DeligneSum.box k C' D').map (Prod.mkHom (𝟙 _) (G.functor.map g)) = _
  rw [← Functor.map_comp]
  simp

variable (C D) in
/-- All pure tensors `x ⊠ y`, as a family indexed by the pairs. -/
noncomputable abbrev pure₂ : C.carrier × D.carrier ⥤ (prodObj C D).carrier :=
  tens (CategoryTheory.Prod.fst C.carrier D.carrier) (CategoryTheory.Prod.snd C.carrier D.carrier)

/-- The pure tensors are dense. -/
theorem dense₂ : IsLinearDense k (pure₂ C D) :=
  DeligneSum.isLinearDense_box (C := C.carrier) (D := D.carrier) k

section Map₂

variable {F F' F'' : C ⟶ C'} {G G' G'' : D ⟶ D'}

/-- The tensor product `η ⊗ θ` of two 2-cells. -/
noncomputable def tensorHom₂ (η : F ⟶ F') (θ : G ⟶ G') : tensorHom F G ⟶ tensorHom F' G' :=
  (dense₂ (C := C) (D := D)).lift (F := (tensorHom F G).functor) (G := (tensorHom F' G').functor)
    { app := fun x =>
        (DeligneSum.box k C' D').map (Prod.mkHom (NatTrans.app η x.1) (NatTrans.app θ x.2))
      naturality := fun x x' f => by
        have h := fun (H : C ⟶ C') (K : D ⟶ D') => tensorHom_map_box H K f.1 f.2
        refine ((congrArg (· ≫ _) (h F G)).trans ?_).trans (congrArg (_ ≫ ·) (h F' G')).symm
        refine ((DeligneSum.box k C' D').map_comp _ _).symm.trans
          (Eq.trans ?_ ((DeligneSum.box k C' D').map_comp _ _))
        exact congrArg _ (Prod.ext (NatTrans.naturality η f.1) (NatTrans.naturality θ f.2)) }

theorem tensorHom₂_app (η : F ⟶ F') (θ : G ⟶ G') (x : C) (y : D) :
    NatTrans.app (tensorHom₂ η θ) ((DeligneSum.box k C D).obj (x, y)) =
      (DeligneSum.box k C' D').map (Prod.mkHom (NatTrans.app η x) (NatTrans.app θ y)) :=
  (dense₂ (C := C) (D := D)).lift_app (F := (tensorHom F G).functor)
    (G := (tensorHom F' G').functor) _ (x, y)

theorem EqAlong.tensorHom₂ {P : I ⥤ C.carrier} {Q : I ⥤ D.carrier} {η : F ⟶ F'} {θ : G ⟶ G'}
    (hη : EqAlong P η) (hθ : EqAlong Q θ) : EqAlong (tens P Q) (tensorHom₂ η θ) := fun i => by
  obtain ⟨h₁, e₁⟩ := hη i
  obtain ⟨h₂, e₂⟩ := hθ i
  refine ⟨congrArg₂ (fun a b => (DeligneSum.box k C' D').obj (a, b)) h₁ h₂, ?_⟩
  refine (tensorHom₂_app η θ (P.obj i) (Q.obj i)).trans ?_
  rw [e₁, e₂]
  have key : ∀ {a a' : C'.carrier} {b b' : D'.carrier} (ha : a = a') (hb : b = b'),
      (DeligneSum.box k C' D').map (Prod.mkHom (eqToHom ha) (eqToHom hb)) =
        eqToHom (congrArg₂ (fun a b => (DeligneSum.box k C' D').obj (a, b)) ha hb) := by
    rintro a _ b _ rfl rfl
    exact (DeligneSum.box k C' D').map_id (a, b)
  exact key h₁ h₂

theorem tensorHom₂_ext {α β : tensorHom F G ⟶ tensorHom F' G'}
    (h : ∀ (x : C) (y : D), NatTrans.app α ((DeligneSum.box k C D).obj (x, y)) =
      NatTrans.app β ((DeligneSum.box k C D).obj (x, y))) : α = β :=
  (dense₂ (C := C) (D := D)).ext (F := (tensorHom F G).functor) (G := (tensorHom F' G').functor)
    fun p => h p.1 p.2

theorem tensorHom₂_id : tensorHom₂ (𝟙 F) (𝟙 G) = 𝟙 (tensorHom F G) :=
  tensorHom₂_ext fun x y => by
    rw [tensorHom₂_app]
    exact (DeligneSum.box k C' D').map_id _

theorem tensorHom₂_comp (η : F ⟶ F') (η' : F' ⟶ F'') (θ : G ⟶ G') (θ' : G' ⟶ G'') :
    tensorHom₂ (η ≫ η') (θ ≫ θ') = tensorHom₂ η θ ≫ tensorHom₂ η' θ' :=
  tensorHom₂_ext fun x y => by
    refine (tensorHom₂_app _ _ x y).trans (Eq.trans ?_
      (congrArg₂ (· ≫ ·) (tensorHom₂_app η θ x y) (tensorHom₂_app η' θ' x y)).symm)
    exact (DeligneSum.box k C' D').map_comp
      (Prod.mkHom (NatTrans.app η x) (NatTrans.app θ y))
      (Prod.mkHom (NatTrans.app η' x) (NatTrans.app θ' y))

end Map₂

variable (C D) in
/-- The comparison `𝟙 ⊗ 𝟙 ≅ 𝟙`. -/
noncomputable def tensorId : tensorHom (𝟙 C) (𝟙 D) ≅ 𝟙 (prodObj C D) :=
  pureIso dense₂ _ _

/-- The comparison `(F ≫ F') ⊗ (G ≫ G') ≅ (F ⊗ G) ≫ (F' ⊗ G')`. -/
noncomputable def tensorComp (F : C ⟶ C') (F' : C' ⟶ C'') (G : D ⟶ D') (G' : D' ⟶ D'') :
    tensorHom (F ≫ F') (G ≫ G') ≅ tensorHom F G ≫ tensorHom F' G' :=
  pureIso dense₂ _ _

theorem eqAlong_tensorId (P : I ⥤ C.carrier) (Q : I ⥤ D.carrier) :
    EqAlong (tens P Q) (tensorId C D).hom := fun i => eqAlong_pureIso dense₂ _ _ (P.obj i, Q.obj i)

theorem eqAlong_tensorComp (F : C ⟶ C') (F' : C' ⟶ C'') (G : D ⟶ D') (G' : D' ⟶ D'')
    (P : I ⥤ C.carrier) (Q : I ⥤ D.carrier) :
    EqAlong (tens P Q) (tensorComp F F' G G').hom := fun i =>
  eqAlong_pureIso dense₂ _ _ (P.obj i, Q.obj i)

theorem tensorId_hom_app (x : C) (y : D) :
    NatTrans.app (tensorId C D).hom ((DeligneSum.box k C D).obj (x, y)) = 𝟙 _ := by
  obtain ⟨_, e⟩ := eqAlong_pureIso (dense₂ (C := C) (D := D)) (tensorHom (𝟙 C) (𝟙 D)) (𝟙 _) (x, y)
  exact e

theorem tensorComp_hom_app (F : C ⟶ C') (F' : C' ⟶ C'') (G : D ⟶ D') (G' : D' ⟶ D'')
    (x : C) (y : D) :
    NatTrans.app (tensorComp F F' G G').hom ((DeligneSum.box k C D).obj (x, y)) = 𝟙 _ := by
  obtain ⟨_, e⟩ := eqAlong_pureIso (dense₂ (C := C) (D := D))
    (tensorHom (F ≫ F') (G ≫ G')) (tensorHom F G ≫ tensorHom F' G') (x, y)
  exact e

theorem tensorComp_inv_app (F : C ⟶ C') (F' : C' ⟶ C'') (G : D ⟶ D') (G' : D' ⟶ D'')
    (x : C) (y : D) :
    NatTrans.app (tensorComp F F' G G').inv ((DeligneSum.box k C D).obj (x, y)) = 𝟙 _ := by
  obtain ⟨_, e⟩ := (eqAlong_pureIso (dense₂ (C := C) (D := D))
    (tensorHom (F ≫ F') (G ≫ G')) (tensorHom F G ≫ tensorHom F' G')).inv (x, y)
  exact e

theorem tensorHom₂_whiskerLeft (F : C ⟶ C') (G : D ⟶ D') {F' F'' : C' ⟶ C''} {G' G'' : D' ⟶ D''}
    (η : F' ⟶ F'') (θ : G' ⟶ G'') :
    tensorHom₂ (F ◁ η) (G ◁ θ) =
      (tensorComp F F' G G').hom ≫ tensorHom F G ◁ tensorHom₂ η θ ≫
        (tensorComp F F'' G G'').inv :=
  tensorHom₂_ext fun x y => by
    refine (tensorHom₂_app _ _ x y).trans ?_
    let p := (DeligneSum.box k C D).obj (x, y)
    change _ = NatTrans.app (tensorComp F F' G G').hom p ≫ NatTrans.app (tensorHom₂ η θ)
      ((tensorHom F G).functor.obj p) ≫ NatTrans.app (tensorComp F F'' G G'').inv p
    rw [tensorComp_hom_app, tensorComp_inv_app]
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact (tensorHom₂_app η θ (F.functor.obj x) (G.functor.obj y)).symm

theorem tensorHom₂_whiskerRight {F F' : C ⟶ C'} {G G' : D ⟶ D'} (η : F ⟶ F') (θ : G ⟶ G')
    (H : C' ⟶ C'') (K : D' ⟶ D'') :
    tensorHom₂ (η ▷ H) (θ ▷ K) =
      (tensorComp F H G K).hom ≫ tensorHom₂ η θ ▷ tensorHom H K ≫
        (tensorComp F' H G' K).inv :=
  tensorHom₂_ext fun x y => by
    refine (tensorHom₂_app _ _ x y).trans ?_
    let p := (DeligneSum.box k C D).obj (x, y)
    change _ = NatTrans.app (tensorComp F H G K).hom p ≫ (tensorHom H K).functor.map
      (NatTrans.app (tensorHom₂ η θ) p) ≫ NatTrans.app (tensorComp F' H G' K).inv p
    rw [tensorComp_hom_app, tensorComp_inv_app]
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact ((congrArg (tensorHom H K).functor.map (tensorHom₂_app η θ x y)).trans
      (tensorHom_map_box H K _ _)).symm

variable (k) in
/-- The Deligne product as a homomorphism of bicategories. -/
noncomputable def tensor :
    FinSemisimpleLinCat.{w, v, u} k × FinSemisimpleLinCat.{w, v, u} k ⥤ᵖ
      FinSemisimpleLinCat.{w, v, u} k where
  obj X := prodObj X.1 X.2
  map f := tensorHom f.1 f.2
  map₂ η := tensorHom₂ η.1 η.2
  map₂_id _ := tensorHom₂_id
  map₂_comp η θ := tensorHom₂_comp η.1 θ.1 η.2 θ.2
  mapId X := tensorId X.1 X.2
  mapComp f g := tensorComp f.1 g.1 f.2 g.2
  map₂_whisker_left f _ _ η := tensorHom₂_whiskerLeft f.1 f.2 η.1 η.2
  map₂_whisker_right η h := tensorHom₂_whiskerRight η.1 η.2 h.1 h.2
  map₂_associator f g h :=
    EqAlong.ext dense₂
      ((eqAlong_associator _ f.1 g.1 h.1).tensorHom₂ (eqAlong_associator _ f.2 g.2 h.2))
      ((eqAlong_tensorComp _ _ _ _ _ _).comp
        (((eqAlong_tensorComp f.1 g.1 f.2 g.2 _ _).whiskerRight _).comp
          ((eqAlong_associator _ _ _ _).comp
            ((EqAlong.whiskerLeft (eqAlong_tensorComp g.1 h.1 g.2 h.2 _ _).inv).comp
              (eqAlong_tensorComp _ _ _ _ _ _).inv))))
  map₂_left_unitor f :=
    EqAlong.ext dense₂
      ((eqAlong_leftUnitor _ f.1).tensorHom₂ (eqAlong_leftUnitor _ f.2))
      ((eqAlong_tensorComp _ _ _ _ _ _).comp
        (((eqAlong_tensorId _ _).whiskerRight _).comp (eqAlong_leftUnitor _ _)))
  map₂_right_unitor f :=
    EqAlong.ext dense₂
      ((eqAlong_rightUnitor _ f.1).tensorHom₂ (eqAlong_rightUnitor _ f.2))
      ((eqAlong_tensorComp _ _ _ _ _ _).comp
        ((EqAlong.whiskerLeft (eqAlong_tensorId _ _)).comp (eqAlong_rightUnitor _ _)))

end CategoryTheory.FinSemisimpleLinCat.Deligne
