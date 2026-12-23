import Canon.Lemmas.DerivedGeometry.SimplicialModules.SemilinearComplexes
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.InfinityCat.LocalizationAdjunction
import Mathlib.CategoryTheory.FiberedCategory.Cocartesian

/-!
# Transport of tuples along a map of simplicial algebras has a derived right adjoint

Chosen coCartesian lifts along a map of simplicial algebras give a functor of the tuples with
one position.  On localisations at the total quasi-isomorphisms it is left adjoint to the
resolution of the restricted complex.

## Main definitions and results

* `DerivedGeometry.SimplicialModuleTuple.pushFunctor φ`, with `pushUnit`.
* `DerivedGeometry.SimplicialModuleTuple.exists_adjunction_pushFunctor`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat DerivedGeometry.Koszul SimplicialDifferential
  SSet

namespace DerivedGeometry.SimplicialModuleTuple

/-- A natural family of maps to the values of a composite of three functors, after a fourth. -/
def mapFamily {C D V W E : Type*} [Category* C] [Category* D] [Category* V] [Category* W]
    [Category* E] {F : C ⥤ V} {P : C ⥤ D} {Q : D ⥤ W} {R : W ⥤ V} (S : V ⥤ E)
    (α : ∀ X, F.obj X ⟶ R.obj (Q.obj (P.obj X)))
    (h : ∀ {X Y : C} (g : X ⟶ Y), F.map g ≫ α Y = α X ≫ R.map (Q.map (P.map g))) :
    F ⋙ S ⟶ P ⋙ Q ⋙ R ⋙ S where
  app X := S.map (α X)
  naturality _ _ g := (S.map_comp _ _).symm.trans ((congrArg S.map (h g)).trans (S.map_comp _ _))

variable {k : Type u} [CommRing k] {A B : SimplicialObject (CommAlgCat.{u} k)} (φ : A ⟶ B)

/-- A map of algebras as a map of bases of tuples with one position. -/
abbrev pushBase : singleBase A ⟶ singleBase B :=
  (φ, 𝟙 (FinPtd.of.{u + 1} 1))

/-- Tuples of a fibre have lifts along every map of the base. -/
theorem exists_fibre_lift {i j : SimplicialObject (CommAlgCat.{u} k) × FinPtd.{u + 1}}
    (X : (base k).Fiber i) (f : i ⟶ j) :
    ∃ (Y : (base k).Fiber j) (η : X.1 ⟶ Y.1), (base k).IsStronglyCocartesian f η := by
  obtain ⟨X, rfl⟩ := X
  obtain ⟨Y, η, hη⟩ := X.exists_isStronglyCocartesian f
  exact ⟨⟨Y, @IsHomLift.codomain_eq _ _ _ _ (base k) _ _ _ _ f η hη.toIsHomLift⟩, η, hη⟩

/-- The value of transport. -/
noncomputable def pushObj (X : (base k).Fiber (singleBase A)) : (base k).Fiber (singleBase B) :=
  (exists_fibre_lift X (pushBase φ)).choose

/-- The chosen lift. -/
noncomputable def pushLift (X : (base k).Fiber (singleBase A)) : X.1 ⟶ (pushObj φ X).1 :=
  (exists_fibre_lift X (pushBase φ)).choose_spec.choose

instance isStronglyCocartesian_pushLift (X : (base k).Fiber (singleBase A)) :
    (base k).IsStronglyCocartesian (pushBase φ) (pushLift φ X) :=
  (exists_fibre_lift X (pushBase φ)).choose_spec.choose_spec

/-- A map over `A` followed by a lift. -/
theorem isHomLift_comp_pushLift {X Y : (base k).Fiber (singleBase A)} (g : X ⟶ Y) :
    (base k).IsHomLift (pushBase φ) (g.1 ≫ pushLift φ Y) := by
  have := g.2
  exact IsHomLift.comp_lift_id_left (base k) (pushBase φ) (pushLift φ Y) g.1

/-- Transport of a map. -/
noncomputable def pushMap {X Y : (base k).Fiber (singleBase A)} (g : X ⟶ Y) :
    (pushObj φ X).1 ⟶ (pushObj φ Y).1 :=
  have := isHomLift_comp_pushLift φ g
  Functor.IsCocartesian.map (base k) (pushBase φ) (pushLift φ X) (g.1 ≫ pushLift φ Y)

theorem isHomLift_pushMap {X Y : (base k).Fiber (singleBase A)} (g : X ⟶ Y) :
    (base k).IsHomLift (𝟙 (singleBase B)) (pushMap φ g) :=
  have := isHomLift_comp_pushLift φ g
  Functor.IsCocartesian.map_isHomLift (base k) (pushBase φ) (pushLift φ X) (g.1 ≫ pushLift φ Y)

theorem pushLift_comp_pushMap {X Y : (base k).Fiber (singleBase A)} (g : X ⟶ Y) :
    pushLift φ X ≫ pushMap φ g = g.1 ≫ pushLift φ Y :=
  have := isHomLift_comp_pushLift φ g
  Functor.IsCocartesian.fac (base k) (pushBase φ) (pushLift φ X) (g.1 ≫ pushLift φ Y)

/-- Maps out of a transported tuple over `B` are equal when they are after the lift. -/
theorem push_hom_ext {X : (base k).Fiber (singleBase A)} {Z : (base k).Fiber (singleBase B)}
    {g g' : pushObj φ X ⟶ Z} (h : pushLift φ X ≫ g.1 = pushLift φ X ≫ g'.1) : g = g' := by
  have := g.2
  have := g'.2
  exact Subtype.ext (Functor.IsCocartesian.ext (base k) (pushBase φ) (pushLift φ X) g.1 g'.1 h)

/-- **Transport along a map of simplicial algebras.** -/
noncomputable def pushFunctor :
    (base k).Fiber (singleBase A) ⥤ (base k).Fiber (singleBase B) where
  obj := pushObj φ
  map g := ⟨pushMap φ g, isHomLift_pushMap φ g⟩
  map_id X := push_hom_ext φ ((pushLift_comp_pushMap φ (𝟙 X)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm))
  map_comp {X Y Z} g g' := push_hom_ext φ ((pushLift_comp_pushMap φ (g ≫ g')).trans (by
    change (g.1 ≫ g'.1) ≫ pushLift φ Z = pushLift φ X ≫ pushMap φ g ≫ pushMap φ g'
    rw [← Category.assoc (pushLift φ X), pushLift_comp_pushMap, Category.assoc, Category.assoc,
      pushLift_comp_pushMap]))

/-- The lifts are natural. -/
noncomputable def pushUnit :
    𝟭 ((base k).Fiber (singleBase A)) ⋙ Functor.Fiber.fiberInclusion ⟶
      pushFunctor φ ⋙ Functor.Fiber.fiberInclusion where
  app := pushLift φ
  naturality _ _ g := (pushLift_comp_pushMap φ g).symm

/-- Transport keeps the total quasi-isomorphisms. -/
theorem verticalQuasiIso_pushFunctor_map {X Y : (base k).Fiber (singleBase A)} {g : X ⟶ Y}
    (hg : verticalQuasiIso k g.1) : verticalQuasiIso k ((pushFunctor φ).map g).1 :=
  (isStableVertical_verticalQuasiIso k).transport (pushBase φ) (pushLift φ X) (pushLift φ Y) g.1
    (pushMap φ g) (isStronglyCocartesian_pushLift φ X) (isStronglyCocartesian_pushLift φ Y)
    (isHomLift_pushMap φ g) (pushLift_comp_pushMap φ g) hg

/-- Restriction of tuples: the resolution of the restricted complex. -/
noncomputable abbrev restrictTuple :
    (base k).Fiber (singleBase B) ⥤ (base k).Fiber (singleBase A) :=
  fibreComplex B ⋙ restrictComplex φ ⋙ fibreResolution A

/-- Restriction keeps the total quasi-isomorphisms. -/
theorem verticalQuasiIso_restrictTuple_map {X Y : (base k).Fiber (singleBase B)} {g : X ⟶ Y}
    (hg : verticalQuasiIso k g.1) : verticalQuasiIso k ((restrictTuple φ).map g).1 :=
  verticalQuasiIso_fibreResolution_map
    (totalQuasiIsos_restrictComplex_map φ ((verticalQuasiIso_iff_fibreComplex g).1 hg))

/-- The map from the resolution of the restricted complex is natural. -/
theorem restrictCounit_naturality {Y Y' : (base k).Fiber (singleBase B)} (g : Y ⟶ Y') :
    ((restrictTuple φ).map g).1 ≫ restrictCounit φ Y' = restrictCounit φ Y ≫ g.1 := by
  refine (Category.assoc _ _ _).symm.trans ?_
  refine ((congrArg (· ≫ (tupleCounit Y').1)
    (resolvedScalars_naturality φ ((fibreComplex B).map g))).trans (Category.assoc _ _ _)).trans ?_
  exact (congrArg (resolvedScalars φ _ ≫ ·)
    (congrArg Subtype.val (tupleCounit_naturality g))).trans (Category.assoc _ _ _).symm

/-- The counit on a tuple over `B`. -/
noncomputable def pushCounitApp (Y : (base k).Fiber (singleBase B)) :
    (pushFunctor φ).obj ((restrictTuple φ).obj Y) ⟶ Y :=
  have := isHomLift_restrictCounit φ Y
  ⟨Functor.IsCocartesian.map (base k) (pushBase φ) (pushLift φ ((restrictTuple φ).obj Y))
    (restrictCounit φ Y), Functor.IsCocartesian.map_isHomLift (base k) (pushBase φ)
      (pushLift φ ((restrictTuple φ).obj Y)) (restrictCounit φ Y)⟩

theorem pushLift_comp_pushCounitApp (Y : (base k).Fiber (singleBase B)) :
    pushLift φ ((restrictTuple φ).obj Y) ≫ (pushCounitApp φ Y).1 = restrictCounit φ Y :=
  have := isHomLift_restrictCounit φ Y
  Functor.IsCocartesian.fac (base k) (pushBase φ) (pushLift φ ((restrictTuple φ).obj Y))
    (restrictCounit φ Y)

/-- Transport of a map to a restriction, then the counit. -/
theorem pushFunctor_map_comp_pushCounitApp {X : (base k).Fiber (singleBase A)}
    {Y : (base k).Fiber (singleBase B)} (g : X ⟶ (restrictTuple φ).obj Y)
    {h : (pushFunctor φ).obj X ⟶ Y} (e : g.1 ≫ restrictCounit φ Y = pushLift φ X ≫ h.1) :
    (pushFunctor φ).map g ≫ pushCounitApp φ Y = h :=
  push_hom_ext φ ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ (pushCounitApp φ Y).1) (pushLift_comp_pushMap φ g)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (g.1 ≫ ·) (pushLift_comp_pushCounitApp φ Y)).trans e))))

/-- The counit. -/
noncomputable def pushCounit : restrictTuple φ ⋙ pushFunctor φ ⟶ 𝟭 _ where
  app := pushCounitApp φ
  naturality Y _ g := pushFunctor_map_comp_pushCounitApp φ ((restrictTuple φ).map g)
    (h := pushCounitApp φ Y ≫ g) ((restrictCounit_naturality φ g).trans
      ((congrArg (· ≫ g.1) (pushLift_comp_pushCounitApp φ Y).symm).trans (Category.assoc _ _ _)))

/-- The complex of a tuple, to that of its transport restricted. -/
noncomputable def pushFlat (X : (base k).Fiber (singleBase A)) :
    (fibreComplex A).obj X ⟶
      (restrictComplex φ).obj ((fibreComplex B).obj ((pushFunctor φ).obj X)) :=
  flatHom φ (Y := (pushFunctor φ).obj X) (pushLift φ X)
    (isStronglyCocartesian_pushLift φ X).toIsHomLift

/-- The map of complexes to the restricted transport is natural. -/
theorem pushFlat_naturality {X Y : (base k).Fiber (singleBase A)} (g : X ⟶ Y) :
    (fibreComplex A).map g ≫ pushFlat φ Y =
      pushFlat φ X ≫ (restrictComplex φ).map ((fibreComplex B).map ((pushFunctor φ).map g)) := by
  have h := isHomLift_comp_pushLift φ g
  have e : pushLift φ X ≫ ((pushFunctor φ).map g).1 = g.1 ≫ pushLift φ Y := pushLift_comp_pushMap φ g
  exact (comp_flatHom φ (Y := (pushFunctor φ).obj Y) (pushLift φ Y) _ g h).trans
    ((flatHom_congr φ (Y := (pushFunctor φ).obj Y) _ h e.symm (e.symm ▸ h)).trans
      (flatHom_comp φ (Y := (pushFunctor φ).obj X) (pushLift φ X) _ ((pushFunctor φ).map g)
        (e.symm ▸ h)).symm)

/-- The resolved map to the restricted transport. -/
noncomputable def pushResolved :
    fibreComplex A ⋙ fibreResolution A ⟶ pushFunctor φ ⋙ restrictTuple φ :=
  mapFamily (fibreResolution A) (pushFlat φ) fun g => pushFlat_naturality φ g

/-- The counit at a transport, after the resolved map, is transport of the map to the tuple. -/
theorem pushFunctor_map_pushResolved_comp (X : (base k).Fiber (singleBase A)) :
    (pushFunctor φ).map ((pushResolved φ).app X) ≫ pushCounitApp φ ((pushFunctor φ).obj X) =
      (pushFunctor φ).map (tupleCounit X) :=
  pushFunctor_map_comp_pushCounitApp φ ((pushResolved φ).app X)
    ((fibreResolution_map_flatHom_comp_restrictCounit φ (Y := (pushFunctor φ).obj X)
      (pushLift φ X) _).trans (pushLift_comp_pushMap φ (tupleCounit X)).symm)

/-- The resolved map at a restriction, then the restricted counit, is the resolved counit. -/
theorem pushResolved_comp_restrictTuple_map (Y : (base k).Fiber (singleBase B)) :
    (pushResolved φ).app ((restrictTuple φ).obj Y) ≫ (restrictTuple φ).map (pushCounitApp φ Y) =
      (fibreResolution A).map
        ((resolutionCounit A).app ((restrictComplex φ).obj ((fibreComplex B).obj Y))) := by
  have h := isHomLift_restrictCounit φ Y
  have e := pushLift_comp_pushCounitApp φ Y
  have key : pushFlat φ ((restrictTuple φ).obj Y) ≫
      (restrictComplex φ).map ((fibreComplex B).map (pushCounitApp φ Y)) =
        (resolutionCounit A).app ((restrictComplex φ).obj ((fibreComplex B).obj Y)) :=
    (flatHom_comp φ _ _ (pushCounitApp φ Y) (e.symm ▸ h)).trans
      ((flatHom_congr φ _ _ e h).trans (flatHom_restrictCounit φ Y))
  exact ((fibreResolution A).map_comp _ _).symm.trans (congrArg (fibreResolution A).map key)

section Triangles

variable {C C' D E : Type*} [Category C] [Category C'] [Category D] [Category E] {Li : C ⥤ D}
  {Lj : C' ⥤ E}

/-- A triangle composite at a value of the left functor. -/
theorem isIso_left_triangle {F : C ⥤ C'} (Λ : D ⥤ E) (s : Li ⋙ Λ ≅ F ⋙ Lj) {x y z : C}
    (a : y ⟶ x) [IsIso (Li.map a)] (b : y ⟶ z) (c : F.obj z ⟶ F.obj x)
    (h : F.map b ≫ c = F.map a) [IsIso (Lj.map (F.map a))] :
    IsIso (Λ.map (inv (Li.map a) ≫ Li.map b) ≫ s.hom.app z ≫ Lj.map c) := by
  have hs : Λ.map (Li.map b) ≫ s.hom.app z = s.hom.app y ≫ Lj.map (F.map b) := s.hom.naturality b
  rw [Functor.map_comp, Functor.map_inv, Category.assoc, reassoc_of% hs, ← Functor.map_comp, h]
  infer_instance

/-- A triangle composite at a value of the right functor. -/
theorem isIso_right_triangle {G : C' ⥤ C} (Λ : E ⥤ D) (t : Lj ⋙ Λ ≅ G ⋙ Li) {y : C}
    {z w : C'} (a : y ⟶ G.obj w) [IsIso (Li.map a)] (b : y ⟶ G.obj z) (c : z ⟶ w)
    [IsIso (Li.map (b ≫ G.map c))] :
    IsIso ((inv (Li.map a) ≫ Li.map b) ≫ t.inv.app z ≫ Λ.map (Lj.map c)) := by
  have ht : t.inv.app z ≫ Λ.map (Lj.map c) = Li.map (G.map c) ≫ t.inv.app w :=
    (t.inv.naturality c).symm
  rw [Category.assoc, ht, ← Functor.map_comp_assoc]
  infer_instance

end Triangles

/-- **Transport along a map of simplicial algebras has a derived right adjoint.** -/
theorem exists_adjunction_pushFunctor {LA LB : SSet.QCat.{u + 1}}
    {i : nerveQCat ((base k).Fiber (singleBase A)) ⟶ LA}
    {j : nerveQCat ((base k).Fiber (singleBase B)) ⟶ LB}
    (hi : IsLocalizationAt
      (nerveEdges ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion)) i.hom)
    (hj : IsLocalizationAt
      (nerveEdges ((verticalQuasiIso k).inverseImage Functor.Fiber.fiberInclusion)) j.hom) :
    ∃ (L : LA ⟶ LB) (R : LB ⟶ LA),
      AreNaturallyEquivalent (i.hom ≫ L.hom) (nerveMap (pushFunctor φ) ≫ j.hom) ∧
        AreNaturallyEquivalent (j.hom ≫ R.hom) (nerveMap (restrictTuple φ) ≫ i.hom) ∧
          Nonempty (InfinityCat.Adjunction L R) := by
  have invA : ∀ {x y : (base k).Fiber (singleBase A)} (f : x ⟶ y), verticalQuasiIso k f.1 →
      IsIso ((localFunctor i).map f) :=
    fun f hf => isIso_localFunctor_map i f (hi.1 (nerve.edgeMk f).edge hf)
  have invB : ∀ {x y : (base k).Fiber (singleBase B)} (f : x ⟶ y), verticalQuasiIso k f.1 →
      IsIso ((localFunctor j).map f) :=
    fun f hf => isIso_localFunctor_map j f (hj.1 (nerve.edgeMk f).edge hf)
  have hτ : ∀ X : (base k).Fiber (singleBase A), verticalQuasiIso k (tupleCounit X).1 := fun X =>
    (verticalQuasiIso_iff_fibreComplex (tupleCounit X)).2 (by
      rw [fibreComplex_map_tupleCounit]
      exact quasiIso_le_totalQuasiIsos _ (quasiIso_resolutionCounit _))
  let τ : fibreComplex A ⋙ fibreResolution A ⟶ 𝟭 _ :=
    { app := tupleCounit, naturality := fun _ _ g => tupleCounit_naturality g }
  let tU := Functor.whiskerRight τ (localFunctor i)
  have : ∀ X, IsIso (tU.app X) := fun X => invA _ (hτ X)
  have : IsIso tU := NatIso.isIso_of_isIso_app _
  refine exists_adjunction_of_realised hi hj (pushFunctor φ) (restrictTuple φ)
    (fun x y f hf => hj.1 (nerve.edgeMk ((pushFunctor φ).map f)).edge
      (verticalQuasiIso_pushFunctor_map φ hf))
    (fun x y f hf => hi.1 (nerve.edgeMk ((restrictTuple φ).map f)).edge
      (verticalQuasiIso_restrictTuple_map φ hf))
    (θu := inv tU ≫ Functor.whiskerRight (pushResolved φ) (localFunctor i))
    ((IsRealised.map i τ).inv.comp (IsRealised.map i (pushResolved φ)))
    (θc := Functor.whiskerRight (pushCounit φ) (localFunctor j))
    (IsRealised.map j (pushCounit φ))
    (fun Λ s X => ?_) (fun Λ t Y => ?_)
  · have := invA _ (hτ X)
    have := invB _ (verticalQuasiIso_pushFunctor_map φ (hτ X))
    rw [NatTrans.comp_app, NatIso.isIso_inv_app]
    exact isIso_left_triangle Λ s (tupleCounit X) ((pushResolved φ).app X)
      (pushCounitApp φ (pushObj φ X)) (pushFunctor_map_pushResolved_comp φ X)
  · have := invA _ (hτ ((restrictTuple φ).obj Y))
    have := invA ((pushResolved φ).app ((restrictTuple φ).obj Y) ≫
        (restrictTuple φ).map (pushCounitApp φ Y)) (by
      rw [pushResolved_comp_restrictTuple_map]
      exact verticalQuasiIso_fibreResolution_map (quasiIso_le_totalQuasiIsos _
        (quasiIso_resolutionCounit ((restrictComplex φ).obj ((fibreComplex B).obj Y)))))
    rw [NatTrans.comp_app, NatIso.isIso_inv_app]
    exact isIso_right_triangle Λ t (tupleCounit ((restrictTuple φ).obj Y))
      ((pushResolved φ).app ((restrictTuple φ).obj Y)) (pushCounitApp φ Y)

end DerivedGeometry.SimplicialModuleTuple
