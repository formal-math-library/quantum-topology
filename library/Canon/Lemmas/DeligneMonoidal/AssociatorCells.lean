/-
The reassociation functors of triple Deligne products.
-/
import Canon.Lemmas.DeligneMonoidal.Tensor

/-!
# Reassociation of triple Deligne products

`Deligne.assocHom` sends `(x ⊠ y) ⊠ z` to `x ⊠ (y ⊠ z)` and `Deligne.assocInvHom` sends it back.
Both are extensions of trilinear functors, so these are equalities of functors on pure tensors.
-/

universe w v u

open CategoryTheory Bicategory Limits TensorCat
open scoped CategoryTheory.Prod

namespace CategoryTheory.FinSemisimpleLinCat.Deligne

variable {k : Type w} [Field k] [IsAlgClosed k]
  (C D E : FinSemisimpleLinCat.{w, v, u} k)

/-- The trilinear functor `(x, y, z) ↦ x ⊠ (y ⊠ z)`. -/
noncomputable abbrev assocTrilin :
    C.carrier ⥤ D.carrier ⥤ E.carrier ⥤ (prodObj C (prodObj D E)).carrier :=
  DeligneSum.boxCurried k C (prodObj D E).carrier ⋙
    Functor.whiskeringRight E.carrier (prodObj D E).carrier (prodObj C (prodObj D E)).carrier ⋙
      (Functor.whiskeringLeft D.carrier (E.carrier ⥤ (prodObj D E).carrier) _).obj
        (DeligneSum.boxCurried k D E)

/-- The trilinear functor `(y, z, x) ↦ (x ⊠ y) ⊠ z`. -/
noncomputable abbrev assocInvTrilin :
    D.carrier ⥤ E.carrier ⥤ C.carrier ⥤ (prodObj (prodObj C D) E).carrier :=
  (DeligneSum.boxCurried k C D).flip ⋙
    Functor.whiskeringLeft C.carrier (prodObj C D).carrier (prodObj (prodObj C D) E).carrier ⋙
      (Functor.whiskeringLeft E.carrier ((prodObj C D).carrier ⥤ _) _).obj
        (DeligneSum.boxCurried k (prodObj C D).carrier E).flip

instance assocTrilin_bilinear : IsBilinearCurried k (assocTrilin C D E) where
  add_left f f' y := by
    refine NatTrans.ext (funext fun z => ?_)
    exact IsBilinearCurried.add_left (k := k)
      (B := DeligneSum.boxCurried k C (prodObj D E).carrier) f f' _
  smul_left a f y := by
    refine NatTrans.ext (funext fun z => ?_)
    exact IsBilinearCurried.smul_left (k := k)
      (B := DeligneSum.boxCurried k C (prodObj D E).carrier) a f _
  add_right x y y' g g' := by
    refine NatTrans.ext (funext fun z => ?_)
    exact (congrArg ((DeligneSum.boxCurried k C (prodObj D E).carrier).obj x).map
      (IsBilinearCurried.add_left (k := k) (B := DeligneSum.boxCurried k D E) g g' z)).trans
      (IsBilinearCurried.add_right (k := k) (B := DeligneSum.boxCurried k C _) x _ _)
  smul_right x y y' a g := by
    refine NatTrans.ext (funext fun z => ?_)
    exact (congrArg ((DeligneSum.boxCurried k C (prodObj D E).carrier).obj x).map
      (IsBilinearCurried.smul_left (k := k) (B := DeligneSum.boxCurried k D E) a g z)).trans
      (IsBilinearCurried.smul_right (k := k) (B := DeligneSum.boxCurried k C _) x a _)

instance assocInvTrilin_bilinear : IsBilinearCurried k (assocInvTrilin C D E) where
  add_left g g' z := by
    refine NatTrans.ext (funext fun x => ?_)
    exact (congrArg ((DeligneSum.boxCurried k (prodObj C D).carrier E).flip.obj z).map
      (IsBilinearCurried.add_right (k := k) (B := DeligneSum.boxCurried k C D) x g g')).trans
      (IsBilinearCurried.add_left (k := k) (B := DeligneSum.boxCurried k _ E) _ _ z)
  smul_left a g z := by
    refine NatTrans.ext (funext fun x => ?_)
    exact (congrArg ((DeligneSum.boxCurried k (prodObj C D).carrier E).flip.obj z).map
      (IsBilinearCurried.smul_right (k := k) (B := DeligneSum.boxCurried k C D) x a g)).trans
      (IsBilinearCurried.smul_left (k := k) (B := DeligneSum.boxCurried k _ E) a _ z)
  add_right y z z' h h' := by
    refine NatTrans.ext (funext fun x => ?_)
    exact IsBilinearCurried.add_right (k := k)
      (B := DeligneSum.boxCurried k (prodObj C D).carrier E) _ h h'
  smul_right y z z' a h := by
    refine NatTrans.ext (funext fun x => ?_)
    exact IsBilinearCurried.smul_right (k := k)
      (B := DeligneSum.boxCurried k (prodObj C D).carrier E) _ a h

/-- The extension in the first two variables of `(x, y, z) ↦ x ⊠ (y ⊠ z)`. -/
noncomputable abbrev assocBilin :
    (prodObj C D).carrier ⥤ E.carrier ⥤ (prodObj C (prodObj D E)).carrier :=
  DeligneSum.extend (k := k) (assocTrilin C D E)

/-- The extension in `y` and `z` of `(y, z, x) ↦ (x ⊠ y) ⊠ z`. -/
noncomputable abbrev assocInvBilin :
    (prodObj D E).carrier ⥤ C.carrier ⥤ (prodObj (prodObj C D) E).carrier :=
  DeligneSum.extend (k := k) (assocInvTrilin C D E)

instance assocBilin_bilinear : IsBilinearCurried k (assocBilin C D E) :=
  isBilinearCurried_extend _
    (fun x y => by
      have := IsBilinearCurried.additive_obj (k := k) (DeligneSum.boxCurried k D E) y
      have := IsBilinearCurried.additive_obj (k := k)
        (DeligneSum.boxCurried k C (prodObj D E).carrier) x
      exact inferInstanceAs ((DeligneSum.boxCurried k D E).obj y ⋙
        (DeligneSum.boxCurried k C (prodObj D E).carrier).obj x).Additive)
    (fun x y => by
      have := IsBilinearCurried.linear_obj (k := k) (DeligneSum.boxCurried k D E) y
      have := IsBilinearCurried.linear_obj (k := k)
        (DeligneSum.boxCurried k C (prodObj D E).carrier) x
      exact inferInstanceAs (((DeligneSum.boxCurried k D E).obj y ⋙
        (DeligneSum.boxCurried k C (prodObj D E).carrier).obj x).Linear k))

instance assocInvBilin_bilinear : IsBilinearCurried k (assocInvBilin C D E) :=
  isBilinearCurried_extend _
    (fun y z => by
      have := IsBilinearCurried.additive_obj (k := k) (DeligneSum.boxCurried k C D).flip y
      have := IsBilinearCurried.additive_obj (k := k)
        (DeligneSum.boxCurried k (prodObj C D).carrier E).flip z
      exact inferInstanceAs ((DeligneSum.boxCurried k C D).flip.obj y ⋙
        (DeligneSum.boxCurried k (prodObj C D).carrier E).flip.obj z).Additive)
    (fun y z => by
      have := IsBilinearCurried.linear_obj (k := k) (DeligneSum.boxCurried k C D).flip y
      have := IsBilinearCurried.linear_obj (k := k)
        (DeligneSum.boxCurried k (prodObj C D).carrier E).flip z
      exact inferInstanceAs (((DeligneSum.boxCurried k C D).flip.obj y ⋙
        (DeligneSum.boxCurried k (prodObj C D).carrier E).flip.obj z).Linear k))

/-- The reassociation `(C ⊠ D) ⊠ E ⟶ C ⊠ (D ⊠ E)`. -/
noncomputable def assocHom : prodObj (prodObj C D) E ⟶ prodObj C (prodObj D E) :=
  extendHom (assocBilin C D E)

/-- The reassociation `C ⊠ (D ⊠ E) ⟶ (C ⊠ D) ⊠ E`. -/
noncomputable def assocInvHom : prodObj C (prodObj D E) ⟶ prodObj (prodObj C D) E :=
  extendHom (assocInvBilin C D E).flip

instance assocHom_additive : (assocHom C D E).functor.Additive := Hom.additive _

instance assocHom_linear : (assocHom C D E).functor.Linear k := Hom.linear _

instance assocInvHom_additive : (assocInvHom C D E).functor.Additive := Hom.additive _

instance assocInvHom_linear : (assocInvHom C D E).functor.Linear k := Hom.linear _

variable {C D E} {x x' : C} {y y' : D} {z z' : E}

/-- The reassociation of a pure tensor of three morphisms. -/
theorem assocHom_map_box (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    (assocHom C D E).functor.map ((DeligneSum.box k (prodObj C D).carrier E).map
        (Prod.mkHom ((DeligneSum.box k C D).map (Prod.mkHom f g)) h)) =
      (DeligneSum.box k C (prodObj D E).carrier).map
        (Prod.mkHom f ((DeligneSum.box k D E).map (Prod.mkHom g h))) := by
  refine (DeligneSum.extend_map_box (assocBilin C D E) _ h).trans ?_
  have e := congrArg (fun t => NatTrans.app t z)
    (DeligneSum.extend_map_box (k := k) (assocTrilin C D E) f g)
  refine (congrArg (· ≫ _) e).trans ?_
  change ((DeligneSum.box k C (prodObj D E).carrier).map (Prod.mkHom f (𝟙 _)) ≫
      (DeligneSum.box k C (prodObj D E).carrier).map
        (Prod.mkHom (𝟙 _) ((DeligneSum.box k D E).map (Prod.mkHom g (𝟙 z))))) ≫
    (DeligneSum.box k C (prodObj D E).carrier).map
      (Prod.mkHom (𝟙 _) ((DeligneSum.box k D E).map (Prod.mkHom (𝟙 y') h))) = _
  rw [← Functor.map_comp, ← Functor.map_comp]
  simp [← Functor.map_comp]

/-- The inverse reassociation of a pure tensor of three morphisms. -/
theorem assocInvHom_map_box (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') :
    (assocInvHom C D E).functor.map ((DeligneSum.box k C (prodObj D E).carrier).map
        (Prod.mkHom f ((DeligneSum.box k D E).map (Prod.mkHom g h)))) =
      (DeligneSum.box k (prodObj C D).carrier E).map
        (Prod.mkHom ((DeligneSum.box k C D).map (Prod.mkHom f g)) h) := by
  refine (DeligneSum.extend_map_box (assocInvBilin C D E).flip f _).trans ?_
  have e := congrArg (fun t => NatTrans.app t x')
    (DeligneSum.extend_map_box (k := k) (assocInvTrilin C D E) g h)
  refine (congrArg (_ ≫ ·) e).trans ?_
  change (DeligneSum.box k (prodObj C D).carrier E).map
      (Prod.mkHom ((DeligneSum.box k C D).map (Prod.mkHom f (𝟙 y))) (𝟙 z)) ≫
    (DeligneSum.box k (prodObj C D).carrier E).map
        (Prod.mkHom ((DeligneSum.box k C D).map (Prod.mkHom (𝟙 x') g)) (𝟙 z)) ≫
      (DeligneSum.box k (prodObj C D).carrier E).map (Prod.mkHom (𝟙 _) h) = _
  rw [← Functor.map_comp, ← Functor.map_comp]
  simp [← Functor.map_comp]

variable {I : Type u} [Category.{v} I]

instance mapsToAssocHom (P : I ⥤ C.carrier) (Q : I ⥤ D.carrier) (R : I ⥤ E.carrier) :
    MapsTo (assocHom C D E) (tens (tens P Q) R) (tens P (tens Q R)) :=
  ⟨CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (assocHom_map_box (P.map f) (Q.map f) (R.map f)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

instance mapsToAssocInvHom (P : I ⥤ C.carrier) (Q : I ⥤ D.carrier) (R : I ⥤ E.carrier) :
    MapsTo (assocInvHom C D E) (tens P (tens Q R)) (tens (tens P Q) R) :=
  ⟨CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ f =>
    (assocInvHom_map_box (P.map f) (Q.map f) (R.map f)).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

variable (C D E) in
/-- All pure tensors `(x ⊠ y) ⊠ z`. -/
noncomputable abbrev pure₃ :
    (C.carrier × D.carrier) × E.carrier ⥤ (prodObj (prodObj C D) E).carrier :=
  tens (tens (CategoryTheory.Prod.fst (C.carrier × D.carrier) E.carrier ⋙
        CategoryTheory.Prod.fst C.carrier D.carrier)
      (CategoryTheory.Prod.fst (C.carrier × D.carrier) E.carrier ⋙
        CategoryTheory.Prod.snd C.carrier D.carrier))
    (CategoryTheory.Prod.snd (C.carrier × D.carrier) E.carrier)

variable (C D E) in
/-- All pure tensors `x ⊠ (y ⊠ z)`. -/
noncomputable abbrev pure₃' :
    C.carrier × D.carrier × E.carrier ⥤ (prodObj C (prodObj D E)).carrier :=
  tens (CategoryTheory.Prod.fst C.carrier (D.carrier × E.carrier))
    (tens (CategoryTheory.Prod.snd C.carrier (D.carrier × E.carrier) ⋙
        CategoryTheory.Prod.fst D.carrier E.carrier)
      (CategoryTheory.Prod.snd C.carrier (D.carrier × E.carrier) ⋙
        CategoryTheory.Prod.snd D.carrier E.carrier))

/-- The triple pure tensors are dense. -/
theorem dense₃ : IsLinearDense k (pure₃ C D E) :=
  DeligneSum.isLinearDense_prod (C := (prodObj C D).carrier) (D := E.carrier)
    (dense₂ (C := C) (D := D)) IsLinearDense.id

/-- The triple pure tensors with the other bracketing are dense. -/
theorem dense₃' : IsLinearDense k (pure₃' C D E) :=
  DeligneSum.isLinearDense_prod (C := C.carrier) (D := (prodObj D E).carrier)
    IsLinearDense.id (dense₂ (C := D) (D := E))

variable {C' D' E' : FinSemisimpleLinCat.{w, v, u} k}

/-- The naturality cell of the reassociation. -/
noncomputable def assocNatIso (F : C ⟶ C') (G : D ⟶ D') (K : E ⟶ E') :
    tensorHom (tensorHom F G) K ≫ assocHom C' D' E' ≅
      assocHom C D E ≫ tensorHom F (tensorHom G K) :=
  pureIso dense₃ _ _

/-- The naturality cell of the inverse reassociation. -/
noncomputable def assocInvNatIso (F : C ⟶ C') (G : D ⟶ D') (K : E ⟶ E') :
    tensorHom F (tensorHom G K) ≫ assocInvHom C' D' E' ≅
      assocInvHom C D E ≫ tensorHom (tensorHom F G) K :=
  pureIso dense₃' _ _

theorem eqAlong_assocNatIso (F : C ⟶ C') (G : D ⟶ D') (K : E ⟶ E') (P : I ⥤ C.carrier)
    (Q : I ⥤ D.carrier) (R : I ⥤ E.carrier) :
    EqAlong (tens (tens P Q) R) (assocNatIso F G K).hom := fun i =>
  eqAlong_pureIso dense₃ _ _ ((P.obj i, Q.obj i), R.obj i)

theorem eqAlong_assocInvNatIso (F : C ⟶ C') (G : D ⟶ D') (K : E ⟶ E') (P : I ⥤ C.carrier)
    (Q : I ⥤ D.carrier) (R : I ⥤ E.carrier) :
    EqAlong (tens P (tens Q R)) (assocInvNatIso F G K).hom := fun i =>
  eqAlong_pureIso dense₃' _ _ (P.obj i, Q.obj i, R.obj i)

theorem assocNatIso_app (F : C ⟶ C') (G : D ⟶ D') (K : E ⟶ E') (x : C) (y : D) (z : E) :
    NatTrans.app (assocNatIso F G K).hom ((DeligneSum.box k (prodObj C D).carrier E).obj
      ((DeligneSum.box k C D).obj (x, y), z)) = 𝟙 _ := by
  obtain ⟨_, e⟩ := eqAlong_pureIso (dense₃ (C := C) (D := D) (E := E))
    (tensorHom (tensorHom F G) K ≫ assocHom C' D' E')
    (assocHom C D E ≫ tensorHom F (tensorHom G K)) ((x, y), z)
  exact e

theorem assocInvNatIso_app (F : C ⟶ C') (G : D ⟶ D') (K : E ⟶ E') (x : C) (y : D) (z : E) :
    NatTrans.app (assocInvNatIso F G K).hom ((DeligneSum.box k C (prodObj D E).carrier).obj
      (x, (DeligneSum.box k D E).obj (y, z))) = 𝟙 _ := by
  obtain ⟨_, e⟩ := eqAlong_pureIso (dense₃' (C := C) (D := D) (E := E))
    (tensorHom F (tensorHom G K) ≫ assocInvHom C' D' E')
    (assocInvHom C D E ≫ tensorHom (tensorHom F G) K) (x, y, z)
  exact e

variable {F F' : C ⟶ C'} {G G' : D ⟶ D'} {K K' : E ⟶ E'}

/-- The reassociation commutes with the tensor of three 2-cells. -/
theorem assocNatIso_naturality (η : F ⟶ F') (θ : G ⟶ G') (κ : K ⟶ K') :
    tensorHom₂ (tensorHom₂ η θ) κ ▷ assocHom C' D' E' ≫ (assocNatIso F' G' K').hom =
      (assocNatIso F G K).hom ≫ assocHom C D E ◁ tensorHom₂ η (tensorHom₂ θ κ) := by
  refine cell_ext dense₃ fun i => ?_
  obtain ⟨⟨x, y⟩, z⟩ := i
  let p := (DeligneSum.box k (prodObj C D).carrier E).obj ((DeligneSum.box k C D).obj (x, y), z)
  change (assocHom C' D' E').functor.map (NatTrans.app (tensorHom₂ (tensorHom₂ η θ) κ) p) ≫
      NatTrans.app (assocNatIso F' G' K').hom p =
    NatTrans.app (assocNatIso F G K).hom p ≫
      NatTrans.app (tensorHom₂ η (tensorHom₂ θ κ)) ((assocHom C D E).functor.obj p)
  rw [assocNatIso_app, assocNatIso_app]
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  have hL : NatTrans.app (tensorHom₂ (tensorHom₂ η θ) κ) p =
      (DeligneSum.box k (prodObj C' D').carrier E').map (Prod.mkHom ((DeligneSum.box k C' D').map
        (Prod.mkHom (NatTrans.app η x) (NatTrans.app θ y))) (NatTrans.app κ z)) :=
    (tensorHom₂_app _ κ _ z).trans
      (congrArg (fun t => (DeligneSum.box k (prodObj C' D').carrier E').map
        (Prod.mkHom t (NatTrans.app κ z))) (tensorHom₂_app η θ x y))
  have hR := (tensorHom₂_app η (tensorHom₂ θ κ) x ((DeligneSum.box k D E).obj (y, z))).trans
    (congrArg (fun t => (DeligneSum.box k C' (prodObj D' E').carrier).map
      (Prod.mkHom (NatTrans.app η x) t)) (tensorHom₂_app θ κ y z))
  exact (congrArg (assocHom C' D' E').functor.map hL).trans
    ((assocHom_map_box _ _ _).trans hR.symm)

/-- The inverse reassociation commutes with the tensor of three 2-cells. -/
theorem assocInvNatIso_naturality (η : F ⟶ F') (θ : G ⟶ G') (κ : K ⟶ K') :
    tensorHom₂ η (tensorHom₂ θ κ) ▷ assocInvHom C' D' E' ≫ (assocInvNatIso F' G' K').hom =
      (assocInvNatIso F G K).hom ≫ assocInvHom C D E ◁ tensorHom₂ (tensorHom₂ η θ) κ := by
  refine cell_ext dense₃' fun i => ?_
  obtain ⟨x, y, z⟩ := i
  let p := (DeligneSum.box k C (prodObj D E).carrier).obj (x, (DeligneSum.box k D E).obj (y, z))
  change (assocInvHom C' D' E').functor.map (NatTrans.app (tensorHom₂ η (tensorHom₂ θ κ)) p) ≫
      NatTrans.app (assocInvNatIso F' G' K').hom p =
    NatTrans.app (assocInvNatIso F G K).hom p ≫
      NatTrans.app (tensorHom₂ (tensorHom₂ η θ) κ) ((assocInvHom C D E).functor.obj p)
  rw [assocInvNatIso_app, assocInvNatIso_app]
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  have hL : NatTrans.app (tensorHom₂ η (tensorHom₂ θ κ)) p =
      (DeligneSum.box k C' (prodObj D' E').carrier).map (Prod.mkHom (NatTrans.app η x)
        ((DeligneSum.box k D' E').map (Prod.mkHom (NatTrans.app θ y) (NatTrans.app κ z)))) :=
    (tensorHom₂_app η _ x _).trans
      (congrArg (fun t => (DeligneSum.box k C' (prodObj D' E').carrier).map
        (Prod.mkHom (NatTrans.app η x) t)) (tensorHom₂_app θ κ y z))
  have hR := (tensorHom₂_app (tensorHom₂ η θ) κ ((DeligneSum.box k C D).obj (x, y)) z).trans
    (congrArg (fun t => (DeligneSum.box k (prodObj C' D').carrier E').map
      (Prod.mkHom t (NatTrans.app κ z))) (tensorHom₂_app η θ x y))
  exact (congrArg (assocInvHom C' D' E').functor.map hL).trans
    ((assocInvHom_map_box _ _ _).trans hR.symm)

end CategoryTheory.FinSemisimpleLinCat.Deligne
