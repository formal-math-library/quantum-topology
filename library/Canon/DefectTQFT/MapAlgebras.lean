/-
The pseudofunctor on algebras and bimodules of a monoidal functor.
-/
import Canon.DefectTQFT.AlgebraBicategory
import Canon.Lemmas.Bimod.TensorPi
import Canon.Lemmas.DeligneProduct.Solvable.MapBimod
import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Algebras and bimodules along a functor

A lax monoidal functor whose comparisons `F X ⊗ F Y ⟶ F (X ⊗ Y)` are isomorphisms and which
preserves coequalisers sends algebras to algebras and bimodules to bimodules, compatibly with
composition.  The unit comparison need not be invertible, as for the inclusion of a component.

* `DefectTQFT.MapAlgebras.comparison F M N`: the isomorphism `F M ⊗_{F B} F N ≅ F (M ⊗_B N)`.
* `DefectTQFT.mapAlgebras F`: the pseudofunctor.
-/

universe v v' u u'

namespace DefectTQFT

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory.{v} C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory.{v'} D] (F : C ⥤ D) [F.LaxMonoidal]
  [∀ X Y : C, IsIso (μ F X Y)] [PreservesColimitsOfShape WalkingParallelPair F]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [HasCoequalizers D] [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : D, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

namespace MapAlgebras

variable {A B G H : Mon C}

/-- The image of a bimodule, `CategoryTheory.Functor.mapBimodObj`, with reducible components. -/
abbrev image (M : Bimod A B) : Bimod (F.mapMon.obj A) (F.mapMon.obj B) where
  X := F.obj M.X
  actLeft := μ F A.X M.X ≫ F.map M.actLeft
  actRight := μ F M.X B.X ≫ F.map M.actRight
  one_actLeft := (F.mapBimodObj M).one_actLeft
  left_assoc := (F.mapBimodObj M).left_assoc
  actRight_one := (F.mapBimodObj M).actRight_one
  right_assoc := (F.mapBimodObj M).right_assoc
  middle_assoc := (F.mapBimodObj M).middle_assoc

/-- The image of a morphism of bimodules. -/
abbrev imageMap {M N : Bimod A B} (f : M ⟶ N) : image F M ⟶ image F N where
  hom := F.map f.hom
  left_act_hom := (F.mapBimod.map f).left_act_hom
  right_act_hom := (F.mapBimod.map f).right_act_hom

/-- The image of the quotient morphism of a tensor product is an epimorphism. -/
instance epi_map_tensorπ (M : Bimod A B) (N : Bimod B G) : Epi (F.map (tensorπ M N)) :=
  inferInstanceAs (Epi (F.map (coequalizer.π _ _)))

/-- The canonical morphism `F M ⊗_{F B} F N ⟶ F (M ⊗_B N)`. -/
noncomputable def compHom (M : Bimod A B) (N : Bimod B G) :
    ((image F M).tensorBimod (image F N)).X ⟶ F.obj (M.tensorBimod N).X :=
  tensorDesc (image F M) (image F N) (μ F M.X N.X ≫ F.map (tensorπ M N)) (by
    change (μ F M.X B.X ≫ F.map M.actRight) ▷ F.obj N.X ≫ μ F M.X N.X ≫ F.map (tensorπ M N) =
      (α_ (F.obj M.X) (F.obj B.X) (F.obj N.X)).hom ≫
        F.obj M.X ◁ (μ F B.X N.X ≫ F.map N.actLeft) ≫ μ F M.X N.X ≫ F.map (tensorπ M N)
    rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← F.map_comp,
      tensorπ_condition, F.map_comp, F.map_comp, associativity_assoc,
      ← μ_natural_right_assoc, MonoidalCategory.whiskerLeft_comp, Category.assoc])

omit [PreservesColimitsOfShape WalkingParallelPair F] [∀ X Y : C, IsIso (μ F X Y)] in
/-- The canonical morphism on the quotient morphism. -/
@[reassoc]
theorem tensorπ_compHom (M : Bimod A B) (N : Bimod B G) :
    tensorπ (image F M) (image F N) ≫ compHom F M N =
      μ F M.X N.X ≫ F.map (tensorπ M N) :=
  tensorπ_tensorDesc _ _ _ _

/-- The inverse of the canonical morphism. -/
noncomputable def compInv (M : Bimod A B) (N : Bimod B G) :
    F.obj (M.tensorBimod N).X ⟶ ((image F M).tensorBimod (image F N)).X :=
  (PreservesCoequalizer.iso F _ _).inv ≫
    coequalizer.desc (inv (μ F M.X N.X) ≫ tensorπ (image F M) (image F N)) (by
      rw [← cancel_epi (μ F (M.X ⊗ B.X) N.X), ← cancel_epi (μ F M.X B.X ▷ F.obj N.X)]
      simp only [F.map_comp, Category.assoc]
      rw [← μ_natural_left_assoc, IsIso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
        associativity_assoc, ← μ_natural_right_assoc, IsIso.hom_inv_id_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc]
      exact tensorπ_condition (image F M) (image F N))

/-- The inverse on the image of the quotient morphism. -/
@[reassoc]
theorem map_tensorπ_compInv (M : Bimod A B) (N : Bimod B G) :
    F.map (tensorπ M N) ≫ compInv F M N =
      inv (μ F M.X N.X) ≫ tensorπ (image F M) (image F N) :=
  map_π_preserves_coequalizer_inv_desc F _ _ _ _

/-- The isomorphism `F M ⊗_{F B} F N ≅ F (M ⊗_B N)` of bimodules. -/
noncomputable def comparison (M : Bimod A B) (N : Bimod B G) :
    (image F M).tensorBimod (image F N) ≅ image F (M.tensorBimod N) :=
  Bimod.isoOfIso
    { hom := compHom F M N
      inv := compInv F M N
      hom_inv_id := by
        rw [← cancel_epi (tensorπ (image F M) (image F N)), tensorπ_compHom_assoc,
          map_tensorπ_compInv, IsIso.hom_inv_id_assoc, Category.comp_id]
      inv_hom_id := by
        rw [← cancel_epi (F.map (tensorπ M N)), map_tensorπ_compInv_assoc, tensorπ_compHom,
          IsIso.inv_hom_id_assoc, Category.comp_id] }
    (by
      refine (cancel_epi (F.obj A.X ◁ tensorπ (image F M) (image F N))).1 ?_
      change F.obj A.X ◁ tensorπ (image F M) (image F N) ≫
          ((image F M).tensorBimod (image F N)).actLeft ≫ compHom F M N =
        F.obj A.X ◁ tensorπ (image F M) (image F N) ≫ F.obj A.X ◁ compHom F M N ≫
          μ F A.X (M.tensorBimod N).X ≫ F.map (M.tensorBimod N).actLeft
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, tensorπ_compHom,
        MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, ← F.map_comp,
        whiskerLeft_tensorπ_actLeft, F.map_comp, F.map_comp, associativity_inv_assoc,
        ← μ_natural_left_assoc, ← comp_whiskerRight_assoc]
      refine (whiskerLeft_tensorπ_actLeft_assoc (image F M) (image F N) _).trans ?_
      rw [tensorπ_compHom]
      rfl)
    (by
      refine (cancel_epi (tensorπ (image F M) (image F N) ▷ F.obj G.X)).1 ?_
      change tensorπ (image F M) (image F N) ▷ F.obj G.X ≫
          ((image F M).tensorBimod (image F N)).actRight ≫ compHom F M N =
        tensorπ (image F M) (image F N) ▷ F.obj G.X ≫ compHom F M N ▷ F.obj G.X ≫
          μ F (M.tensorBimod N).X G.X ≫ F.map (M.tensorBimod N).actRight
      rw [← comp_whiskerRight_assoc, tensorπ_compHom, comp_whiskerRight, Category.assoc,
        μ_natural_left_assoc, ← F.map_comp, tensorπ_whiskerRight_actRight, F.map_comp,
        F.map_comp, associativity_assoc, ← μ_natural_right_assoc,
        ← MonoidalCategory.whiskerLeft_comp_assoc]
      refine (tensorπ_whiskerRight_actRight_assoc (image F M) (image F N) _).trans ?_
      rw [tensorπ_compHom]
      rfl)

/-- The image of the unit bimodule is the unit bimodule. -/
noncomputable def regularIso (A : Mon C) :
    image F (Bimod.regular A) ≅ Bimod.regular (F.mapMon.obj A) :=
  Bimod.isoOfIso (Iso.refl _)
    ((Category.comp_id _).trans
      ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).symm)
    ((Category.comp_id _).trans
      ((congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _)).symm)

/-- The comparison is natural in the second bimodule. -/
theorem whiskerLeft_comparison (M : Bimod A B) {N N' : Bimod B G} (g : N ⟶ N') :
    Bimod.whiskerLeft (image F M) (imageMap F g) ≫ (comparison F M N').hom =
      (comparison F M N).hom ≫ imageMap F (Bimod.whiskerLeft M g) := by
  ext
  refine (cancel_epi (tensorπ (image F M) (image F N))).1 ?_
  change _ ≫ (Bimod.whiskerLeft (image F M) (imageMap F g)).hom ≫ compHom F M N' =
    _ ≫ compHom F M N ≫ F.map (Bimod.whiskerLeft M g).hom
  rw [tensorπ_compHom_assoc, ← F.map_comp, tensorπ_whiskerLeft_hom, F.map_comp,
    ← μ_natural_right_assoc]
  refine (tensorπ_whiskerLeft_hom_assoc (image F M) (imageMap F g) _).trans ?_
  rw [tensorπ_compHom]

/-- The comparison is natural in the first bimodule. -/
theorem whiskerRight_comparison {M M' : Bimod A B} (f : M ⟶ M') (N : Bimod B G) :
    Bimod.whiskerRight (imageMap F f) (image F N) ≫ (comparison F M' N).hom =
      (comparison F M N).hom ≫ imageMap F (Bimod.whiskerRight f N) := by
  ext
  refine (cancel_epi (tensorπ (image F M) (image F N))).1 ?_
  change _ ≫ (Bimod.whiskerRight (imageMap F f) (image F N)).hom ≫ compHom F M' N =
    _ ≫ compHom F M N ≫ F.map (Bimod.whiskerRight f N).hom
  rw [tensorπ_compHom_assoc, ← F.map_comp, tensorπ_whiskerRight_hom, F.map_comp,
    ← μ_natural_left_assoc]
  refine (tensorπ_whiskerRight_hom_assoc (imageMap F f) (image F N) _).trans ?_
  rw [tensorπ_compHom]

/-- The comparison respects the associators. -/
theorem associator_comparison (M : Bimod A B) (N : Bimod B G) (L : Bimod G H) :
    Bimod.whiskerRight (comparison F M N).hom (image F L) ≫
        (comparison F (M.tensorBimod N) L).hom ≫
          imageMap F (Bimod.associatorBimod M N L).hom =
      (Bimod.associatorBimod (image F M) (image F N) (image F L)).hom ≫
        Bimod.whiskerLeft (image F M) (comparison F N L).hom ≫
          (comparison F M (N.tensorBimod L)).hom := by
  ext
  refine (cancel_epi (tensorπ ((image F M).tensorBimod (image F N))
    (image F L))).1 ?_
  refine (cancel_epi (tensorπ (image F M) (image F N) ▷ F.obj L.X)).1 ?_
  change _ ≫ _ ≫ (Bimod.whiskerRight (comparison F M N).hom (image F L)).hom ≫
      compHom F (M.tensorBimod N) L ≫ F.map (Bimod.associatorBimod M N L).hom.hom =
    _ ≫ _ ≫ (Bimod.associatorBimod _ _ _).hom.hom ≫
      (Bimod.whiskerLeft (image F M) (comparison F N L).hom).hom ≫
        compHom F M (N.tensorBimod L)
  refine Eq.trans (congrArg (_ ≫ ·)
    (tensorπ_whiskerRight_hom_assoc (comparison F M N).hom (image F L) _)) ?_
  refine Eq.trans ?_ (tensorπ_tensorπ_associator_hom_assoc
    (image F M) (image F N) (image F L) _).symm
  refine Eq.trans ?_ (congrArg (fun t => (α_ _ _ _).hom ≫
    (image F M).X ◁ tensorπ (image F N) (image F L) ≫ t)
      (tensorπ_whiskerLeft_hom_assoc (image F M) (comparison F N L).hom _)).symm
  change tensorπ (image F M) (image F N) ▷ F.obj L.X ≫ compHom F M N ▷ F.obj L.X ≫
      tensorπ (image F (M.tensorBimod N)) (image F L) ≫
        compHom F (M.tensorBimod N) L ≫ F.map (Bimod.associatorBimod M N L).hom.hom =
    (α_ (F.obj M.X) (F.obj N.X) (F.obj L.X)).hom ≫
      F.obj M.X ◁ tensorπ (image F N) (image F L) ≫ F.obj M.X ◁ compHom F N L ≫
        tensorπ (image F M) (image F (N.tensorBimod L)) ≫
          compHom F M (N.tensorBimod L)
  rw [tensorπ_compHom_assoc, tensorπ_compHom, ← comp_whiskerRight_assoc, tensorπ_compHom,
    comp_whiskerRight, Category.assoc, μ_natural_left_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, tensorπ_compHom,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right_assoc,
    ← associativity_assoc]
  simp only [← F.map_comp, tensorπ_tensorπ_associator_hom]

/-- The comparison respects the left unitors. -/
theorem leftUnitor_comparison (M : Bimod A B) :
    (comparison F (Bimod.regular A) M).hom ≫ imageMap F (Bimod.leftUnitorBimod M).hom =
      Bimod.whiskerRight (regularIso F A).hom (image F M) ≫
        (Bimod.leftUnitorBimod (image F M)).hom := by
  ext
  refine (cancel_epi (tensorπ (image F (Bimod.regular A)) (image F M))).1 ?_
  change _ ≫ compHom F (Bimod.regular A) M ≫ F.map (Bimod.leftUnitorBimod M).hom.hom = _
  rw [tensorπ_compHom_assoc, ← F.map_comp, tensorπ_leftUnitor_hom]
  refine Eq.trans ?_ (tensorπ_whiskerRight_hom_assoc (regularIso F A).hom _ _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (tensorπ_leftUnitor_hom (image F M))).symm
  exact ((congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _)).symm

/-- The comparison respects the right unitors. -/
theorem rightUnitor_comparison (M : Bimod A B) :
    (comparison F M (Bimod.regular B)).hom ≫ imageMap F (Bimod.rightUnitorBimod M).hom =
      Bimod.whiskerLeft (image F M) (regularIso F B).hom ≫
        (Bimod.rightUnitorBimod (image F M)).hom := by
  ext
  refine (cancel_epi (tensorπ (image F M) (image F (Bimod.regular B)))).1 ?_
  change _ ≫ compHom F M (Bimod.regular B) ≫ F.map (Bimod.rightUnitorBimod M).hom.hom = _
  rw [tensorπ_compHom_assoc, ← F.map_comp, tensorπ_rightUnitor_hom]
  refine Eq.trans ?_ (tensorπ_whiskerLeft_hom_assoc _ (regularIso F B).hom _).symm
  refine Eq.trans ?_ (congrArg (_ ≫ ·) (tensorπ_rightUnitor_hom (image F M))).symm
  exact ((congrArg (· ≫ _) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.id_comp _)).symm

end MapAlgebras

open MapAlgebras Bicategory

/-- The **pseudofunctor on algebras and bimodules** of a functor with invertible comparisons
`F X ⊗ F Y ≅ F (X ⊗ Y)` and a unit comparison: an algebra goes to its image, with unit the unit
comparison followed by the image of the unit, and a bimodule to its image. -/
noncomputable def mapAlgebras : Pseudofunctor (AlgebraBicat C) (AlgebraBicat D) where
  obj A := ⟨F.mapMon.obj A.toMon⟩
  map M := image F M
  map₂ f := imageMap F f
  map₂_id M := Bimod.hom_ext _ _ (F.map_id M.X)
  map₂_comp f g := Bimod.hom_ext _ _ (F.map_comp f.hom g.hom)
  mapId A := regularIso F A.toMon
  mapComp M N := (comparison F M N).symm
  map₂_whisker_left M _ _ g := by
    rw [Iso.symm_hom, Iso.eq_inv_comp, Iso.symm_inv]
    exact (whiskerLeft_comparison F M g).symm
  map₂_whisker_right f N := by
    rw [Iso.symm_hom, Iso.eq_inv_comp, Iso.symm_inv]
    exact (whiskerRight_comparison F f N).symm
  map₂_associator M N L := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_inv, Iso.symm_inv, Iso.eq_inv_comp,
      ← cancel_epi (Bicategory.whiskerRight (comparison F M N).hom _)]
    exact (associator_comparison F M N L).trans (Bicategory.hom_inv_whiskerRight_assoc
      (a := (⟨F.mapMon.obj _⟩ : AlgebraBicat D)) (b := ⟨F.mapMon.obj _⟩)
      (c := ⟨F.mapMon.obj _⟩) (comparison F M N) _ _).symm
  map₂_left_unitor M := by
    rw [Iso.symm_hom, Iso.eq_inv_comp]
    exact leftUnitor_comparison F M
  map₂_right_unitor M := by
    rw [Iso.symm_hom, Iso.eq_inv_comp]
    exact rightUnitor_comparison F M

end DefectTQFT
