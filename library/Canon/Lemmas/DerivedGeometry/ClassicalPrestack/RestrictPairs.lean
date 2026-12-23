import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.RestrictFieldMap

/-!
# Pairs of morphisms to restrictions of prestacks

Let `V` and `W` be prestacks in groupoids on `k`-algebras and `K` an algebra over `k`.  Morphisms to
the restrictions of `V` and `W` to `K`-algebras give one to the restriction of their product.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.restrictPair u v`: the morphism given by two morphisms.

## Main results

* `DerivedGeometry.ClassicalPrestack.nonempty_hom_restrictPair`: pairs of isomorphic morphisms.
* `DerivedGeometry.ClassicalPrestack.comp_restrictFieldMap_prodLift` and
  `DerivedGeometry.ClassicalPrestack.restrictPair_comp_prodLift`: composites with restrictions of
  pairs.
-/

universe u

open CategoryTheory CommAlgCat

noncomputable section

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {K : Type u} [CommRing K] [Algebra k K]
  {V W W' : ClassicalPrestack k} {Y Y' : ClassicalPrestack K}

/-- Functors of points over the same algebras give one to the product. -/
def pairPoints {C : Type*} [Category* C] (F : C ⥤ V.obj) (G : C ⥤ W.obj)
    (h : F ⋙ V.p = G ⋙ W.p) : C ⥤ (V.prod W).obj where
  obj c :=
    { fst := F.obj c
      snd := G.obj c
      iso := eqToIso (Functor.congr_obj h c)
      isHomLift := IsHomLift.of_fac' (𝟭 _) _ _ rfl (Functor.congr_obj h c).symm
        ((Category.id_comp _).trans (Category.id_comp _)).symm }
  map {c d} φ :=
    { fst := F.map φ
      snd := G.map φ
      w := by
        have e := Functor.congr_hom h φ
        simp only [Functor.comp_map] at e
        change V.p.map (F.map φ) ≫ eqToHom (Functor.congr_obj h d) =
          eqToHom (Functor.congr_obj h c) ≫ W.p.map (G.map φ)
        simp [e] }
  map_id _ := FiberProductPoint.Hom.ext (F.map_id _) (G.map_id _)
  map_comp _ _ := FiberProductPoint.Hom.ext (F.map_comp _ _) (G.map_comp _ _)

/-- Transformations of functors of points that are identities on the algebras, in pairs. -/
def pairPointsHom {C : Type*} [Category* C] {F F' : C ⥤ V.obj} {G G' : C ⥤ W.obj}
    (h : F ⋙ V.p = G ⋙ W.p) (h' : F' ⋙ V.p = G' ⋙ W.p) (a : F ⟶ F') (b : G ⟶ G')
    (ha : ∀ c, ∃ e, V.p.map (a.app c) = eqToHom e) (hb : ∀ c, ∃ e, W.p.map (b.app c) = eqToHom e) :
    pairPoints F G h ⟶ pairPoints F' G' h' where
  app c := ⟨a.app c, b.app c, by
    obtain ⟨e, he⟩ := ha c
    obtain ⟨f, hf⟩ := hb c
    change V.p.map (a.app c) ≫ eqToHom (Functor.congr_obj h' c) =
      eqToHom (Functor.congr_obj h c) ≫ W.p.map (b.app c)
    rw [he, hf, eqToHom_trans, eqToHom_trans]⟩
  naturality _ _ φ := FiberProductPoint.Hom.ext (a.naturality φ) (b.naturality φ)

/-- The algebras of the points of a morphism to a restriction. -/
theorem comp_forgetScalars_comp (u : Y.toBasedCategory ⥤ᵇ (V.restrictField K).toBasedCategory) :
    (u.toFunctor ⋙ forgetScalars V) ⋙ V.p = Y.p ⋙ restrictScalarsAlgebraMap k K :=
  (congrArg (u.toFunctor ⋙ ·) (forgetScalars_comp V)).trans
    (congrArg (· ⋙ restrictScalarsAlgebraMap k K) u.w)

theorem comp_forgetScalars_comp_eq
    (u : Y.toBasedCategory ⥤ᵇ (V.restrictField K).toBasedCategory)
    (v : Y.toBasedCategory ⥤ᵇ (W.restrictField K).toBasedCategory) :
    (u.toFunctor ⋙ forgetScalars V) ⋙ V.p = (v.toFunctor ⋙ forgetScalars W) ⋙ W.p :=
  (comp_forgetScalars_comp u).trans (comp_forgetScalars_comp v).symm

/-- Morphisms to two restrictions give one to the restriction of the product. -/
def restrictPair (u : Y.toBasedCategory ⥤ᵇ (V.restrictField K).toBasedCategory)
    (v : Y.toBasedCategory ⥤ᵇ (W.restrictField K).toBasedCategory) :
    Y.toBasedCategory ⥤ᵇ ((V.prod W).restrictField K).toBasedCategory :=
  toRestrictField (pairPoints _ _ (comp_forgetScalars_comp_eq u v)) (comp_forgetScalars_comp u)

variable {u u' : Y.toBasedCategory ⥤ᵇ (V.restrictField K).toBasedCategory}
  {v v' : Y.toBasedCategory ⥤ᵇ (W.restrictField K).toBasedCategory}

/-- The transformation of points of a 2-morphism to a restriction is an identity on the algebras. -/
theorem exists_map_forgetScalars_eq_eqToHom (α : u ⟶ u') (y : Y.obj) :
    ∃ e, V.p.map ((forgetScalars V).map (α.toNatTrans.app y)) = eqToHom e := by
  obtain ⟨e, he⟩ := exists_map_eq_eqToHom _ (α.isHomLift' y)
  have h := Functor.congr_hom (forgetScalars_comp V) (α.toNatTrans.app y)
  rw [Functor.comp_map, Functor.comp_map, he, eqToHom_map, eqToHom_trans, eqToHom_trans] at h
  exact ⟨_, h⟩

/-- **Pairs of isomorphic morphisms are isomorphic.** -/
theorem nonempty_hom_restrictPair (hu : Nonempty (u ⟶ u')) (hv : Nonempty (v ⟶ v')) :
    Nonempty (restrictPair u v ⟶ restrictPair u' v') := by
  obtain ⟨α⟩ := hu
  obtain ⟨β⟩ := hv
  exact ⟨homToRestrictField
    (pairPointsHom (comp_forgetScalars_comp_eq u v) (comp_forgetScalars_comp_eq u' v')
      (Functor.whiskerRight α.toNatTrans (forgetScalars V))
      (Functor.whiskerRight β.toNatTrans (forgetScalars W))
      (exists_map_forgetScalars_eq_eqToHom α) (exists_map_forgetScalars_eq_eqToHom β))
    (exists_map_forgetScalars_eq_eqToHom α)⟩

theorem restrictPair_comp_fst :
    (restrictPair u v).comp (restrictFieldMap K (fiberProductFst V.toFinal W.toFinal)) = u :=
  eq_of_comp_forgetScalars rfl

theorem restrictPair_comp_snd :
    (restrictPair u v).comp (restrictFieldMap K (fiberProductSnd V.toFinal W.toFinal)) = v :=
  eq_of_comp_forgetScalars rfl

theorem comp_restrictPair (H : Y'.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    H.comp (restrictPair u v) = restrictPair (H.comp u) (H.comp v) :=
  eq_of_comp_forgetScalars rfl

/-- The composite with the restriction of a pair. -/
theorem comp_restrictFieldMap_prodLift (F : V.toBasedCategory ⥤ᵇ W.toBasedCategory)
    (G : V.toBasedCategory ⥤ᵇ W'.toBasedCategory) : u.comp (restrictFieldMap K (prodLift F G)) =
      restrictPair (u.comp (restrictFieldMap K F)) (u.comp (restrictFieldMap K G)) :=
  eq_of_comp_forgetScalars rfl

/-- The composite of a pair with the restriction of a morphism of the second prestacks. -/
theorem restrictPair_comp_prodLift (G : W.toBasedCategory ⥤ᵇ W'.toBasedCategory) :
    (restrictPair u v).comp (restrictFieldMap K (prodLift (fiberProductFst V.toFinal W.toFinal)
      ((fiberProductSnd V.toFinal W.toFinal).comp G))) =
        restrictPair u (v.comp (restrictFieldMap K G)) :=
  eq_of_comp_forgetScalars rfl

end DerivedGeometry.ClassicalPrestack

end
