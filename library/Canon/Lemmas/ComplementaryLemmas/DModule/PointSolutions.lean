import Canon.AlgebraicGeometry.DModule.RiemannHilbert
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The solutions of D-modules on a point

On a point the differential operators are the scalars, a D-module is a vector space `V`, and its
solutions are the linear forms on `V`.  The Riemann–Hilbert functor, on finite-dimensional spaces,
is an equivalence onto the complexes with a finite-dimensional space in degree zero.

## Main results

* `ComplementaryLemmas.solutionFunctorSingleIso`: if `𝒪` itself is a K-injective complex, then the
  solutions `RHom_𝒟(M, 𝒪)` of a module `M` are `Hom_𝒟(M, 𝒪)` in degree zero.
* `ComplementaryLemmas.PointSolutions.essImage_riemannHilbert`, `full_riemannHilbert` and
  `faithful_riemannHilbert`: the correspondence on a point.
-/

noncomputable section

open CategoryTheory Opposite Limits

universe w u

namespace ComplementaryLemmas

/-- A functor in degree `j`, read as a functor into complexes, has its values in degree `j`. -/
def asFunctorSingleIso {T V : Type*} [Category* T] [Category* V] [HasZeroMorphisms V]
    [HasZeroObject V] {ι : Type*} (c : ComplexShape ι) [DecidableEq ι] (j : ι) (G : T ⥤ V) :
    ((HomologicalComplex.single (T ⥤ V) c j).obj G).asFunctor ≅
      G ⋙ HomologicalComplex.single V c j :=
  NatIso.ofComponents
    (fun t => (HomologicalComplex.singleMapHomologicalComplex ((evaluation T V).obj t) c j).app G)
    (fun {s t} f => by
      ext i
      by_cases hi : i = j
      · subst hi
        have := (HomologicalComplex.singleObjXSelf c i G).hom.naturality f
        change (((HomologicalComplex.single (T ⥤ V) c i).obj G).X i).map f ≫
          ((HomologicalComplex.singleMapHomologicalComplex ((evaluation T V).obj t) c i).hom.app
            G).f i = ((HomologicalComplex.singleMapHomologicalComplex ((evaluation T V).obj s) c
              i).hom.app G).f i ≫ ((HomologicalComplex.single V c i).map (G.map f)).f i
        rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
          HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
          HomologicalComplex.single_map_f_self]
        simp only [evaluation_obj_map, reassoc_of% this]
        exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.inv_hom_id_assoc _ _))).symm
      · exact (HomologicalComplex.isZero_single_obj_X c j _ _ hi).eq_of_tgt _ _)

/-- A bifunctor `B` at an object `X` in degree `j`, followed by a functor `G` in each degree, has
the values `G (B X t)` in degree `j`. -/
def mapSingleIso {S T V W : Type*} [Category* S] [Category* T] [Category* V] [Category* W]
    [HasZeroMorphisms S] [HasZeroObject S] [HasZeroMorphisms V] [HasZeroObject V]
    [HasZeroMorphisms W] [HasZeroObject W] {ι : Type*} (c : ComplexShape ι) [DecidableEq ι] (j : ι)
    (B : S ⥤ T ⥤ V) [B.PreservesZeroMorphisms] (G : V ⥤ W) [G.PreservesZeroMorphisms] (X : S) :
    ((B.mapHomologicalComplex c).obj ((HomologicalComplex.single S c j).obj X)).asFunctor ⋙
      G.mapHomologicalComplex c ≅ (B.obj X ⋙ G) ⋙ HomologicalComplex.single W c j :=
  Functor.isoWhiskerRight
      (HomologicalComplex.complexOfFunctorsToFunctorToComplex.mapIso
        ((HomologicalComplex.singleMapHomologicalComplex B c j).app X) ≪≫
        asFunctorSingleIso c j (B.obj X)) (G.mapHomologicalComplex c) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (B.obj X)
      (HomologicalComplex.singleMapHomologicalComplex G c j) ≪≫ (Functor.associator _ _ _).symm

section

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {𝒟 : Sheaf J RingCat.{u}}
  {k : Type u} [CommRing k] (κ : (Functor.const Cᵒᵖ).obj (RingCat.of k) ⟶ 𝒟.obj)
  (hκ : ∀ (U : Cᵒᵖ) (c : k) (r : 𝒟.obj.obj U), (κ.app U).hom c * r = r * (κ.app U).hom c)
  [HasDerivedCategory.{w} (Sheaf J (ModuleCat.{u} k))]

/-- If `𝒪` itself is a K-injective complex, then the solutions `RHom_𝒟(M, 𝒪)` of a module `M` are
`Hom_𝒟(M, 𝒪)` in degree zero. -/
def solutionFunctorSingleIso (𝒪 : SheafOfModules.{u} 𝒟)
    [((CochainComplex.singleFunctor (SheafOfModules.{u} 𝒟) 0).obj 𝒪).IsKInjective] :
    SheafOfModules.solutionFunctor κ hκ ((CochainComplex.singleFunctor _ 0).obj 𝒪) ≅
      SheafOfModules.solutionSheaf κ hκ 𝒪 ⋙ DerivedCategory.singleFunctor _ 0 :=
  Functor.isoWhiskerRight (mapSingleIso (ComplexShape.up ℤ) 0
    (SheafOfModules.homPresheafBifunctor κ hκ).flip (presheafToSheaf J (ModuleCat.{u} k)) 𝒪)
    DerivedCategory.Q

end

namespace PointSolutions

/-- The site with one object and one map. -/
abbrev Point : Type u := Discrete PUnit.{u + 1}

/-- The object of the site. -/
abbrev pt : Point.{u}ᵒᵖ := op ⟨⟨⟩⟩

variable (k : Type u) [Field k]

/-- The differential operators on a point: the scalars. -/
def ring : Sheaf (⊥ : GrothendieckTopology Point.{u}) RingCat.{u} :=
  ⟨(Functor.const _).obj (RingCat.of k), Presheaf.isSheaf_bot _⟩

/-- The scalars among the differential operators. -/
def scalars : (Functor.const Point.{u}ᵒᵖ).obj (RingCat.of k) ⟶ (ring k).obj := 𝟙 _

theorem scalars_comm (U : Point.{u}ᵒᵖ) (c : k) (r : (ring k).obj.obj U) :
    ((scalars k).app U).hom c * r = r * ((scalars k).app U).hom c :=
  mul_comm (G := k) c r

/-- The vector space of a D-module on the point. -/
def fibre : SheafOfModules.{u} (ring k) ⥤ ModuleCat.{u} k :=
  SheafOfModules.evaluation (ring k) pt

theorem map_eq (M : SheafOfModules.{u} (ring k)) (f : pt.{u} ⟶ pt) (x : M.val.obj pt) :
    M.val.map f x = x := by
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  exact congrArg (fun t => t.hom x) (M.val.presheaf.map_id pt)

/-- The maps of D-modules on the point are the linear maps. -/
def fibreFullyFaithful : (fibre k).FullyFaithful where
  preimage {M N} φ := ⟨{
    app := fun U => by
      match U with
      | ⟨⟨⟨⟩⟩⟩ => exact φ
    naturality := by
      rintro ⟨⟨⟨⟩⟩⟩ ⟨⟨⟨⟩⟩⟩ f
      ext x
      exact (congrArg φ.hom (map_eq k M f x)).trans (map_eq k N f _).symm }⟩
  map_preimage _ := rfl
  preimage_map {M N} φ := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    rintro ⟨⟨⟨⟩⟩⟩
    rfl

instance : (fibre k).Full := (fibreFullyFaithful k).full

instance : (fibre k).Faithful := (fibreFullyFaithful k).faithful

theorem injective_vectorSpace (V : ModuleCat.{u} k) : Injective V where
  factors {X Y} g f _ := by
    obtain ⟨r, hr⟩ := f.hom.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 ((ModuleCat.mono_iff_injective f).1 inferInstance))
    refine ⟨ModuleCat.ofHom (g.hom ∘ₗ r), ModuleCat.hom_ext ?_⟩
    change (g.hom ∘ₗ r) ∘ₗ f.hom = g.hom
    rw [LinearMap.comp_assoc, hr, LinearMap.comp_id]

instance injective (N : SheafOfModules.{u} (ring k)) : Injective N where
  factors {X Y} g f _ := by
    have : Mono ((fibre k).map f) :=
      inferInstanceAs (Mono ((SheafOfModules.evaluation _ pt).map f))
    have := injective_vectorSpace k ((fibre k).obj N)
    refine ⟨(fibre k).preimage (Injective.factorThru ((fibre k).map g) ((fibre k).map f)),
      (fibre k).map_injective ?_⟩
    rw [Functor.map_comp, Functor.map_preimage, Injective.comp_factorThru]

/-- The functions on the point, as a complex of D-modules: a K-injective resolution of itself. -/
abbrev functions : CochainComplex (SheafOfModules.{u} (ring k)) ℤ :=
  (CochainComplex.singleFunctor _ 0).obj (SheafOfModules.unit (ring k))

instance : (functions k).IsKInjective := by
  have : (functions k).IsStrictlyGE 0 := inferInstance
  exact CochainComplex.isKInjective_of_injective _ 0

/-- The finite-dimensional D-modules on the point. -/
def finite : ObjectProperty (SheafOfModules.{u} (ring k)) :=
  fun M => Module.Finite k ((fibre k).obj M)

theorem over_preimage {M N : SheafOfModules.{u} (ring k)}
    (φ : M.over (unop pt) ⟶ N.over (unop pt)) :
    ((fibreFullyFaithful k).preimage (X := M) (Y := N)
      (φ.val.app (op (Over.mk (𝟙 (unop pt)))))).over (unop pt) = φ := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨⟨⟨⟨⟩⟩, ⟨⟨⟩⟩, f⟩⟩
  obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
  rfl

/-- The space of solutions of a D-module on the point. -/
def solutionAt : (SheafOfModules.{u} (ring k))ᵒᵖ ⥤ ModuleCat.{u} k :=
  SheafOfModules.solutionPresheaf (scalars k) (scalars_comm k) (SheafOfModules.unit (ring k)) ⋙
    (evaluation _ _).obj pt

/-- A solution is a linear form. -/
def form (M : SheafOfModules.{u} (ring k)) :
    (solutionAt k).obj (op M) ≃ₗ[k] Module.Dual k ((fibre k).obj M) where
  toFun φ := (SheafOfModules.Hom.val (X := M.over (unop pt))
    (Y := (SheafOfModules.unit (ring k)).over (unop pt)) φ |>.app (op (Over.mk (𝟙 (unop pt))))).hom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun ψ := ((fibreFullyFaithful k).preimage (X := M) (Y := SheafOfModules.unit (ring k))
    (ModuleCat.ofHom ψ)).over (unop pt)
  left_inv φ := over_preimage k φ
  right_inv _ := rfl

theorem form_map {M N : SheafOfModules.{u} (ring k)} (f : M ⟶ N)
    (φ : (solutionAt k).obj (op N)) (x : (fibre k).obj M) :
    form k M (((solutionAt k).map f.op).hom φ) x = form k N φ (((fibre k).map f).hom x) := rfl

instance : ((finite k).ι.op ⋙ solutionAt k).Faithful where
  map_injective {N M} f g h := by
    refine Quiver.Hom.unop_inj (ObjectProperty.hom_ext _ ((fibre k).map_injective
      (ModuleCat.hom_ext (LinearMap.ext fun x => ?_))))
    refine Module.eval_apply_injective k (LinearMap.ext fun ψ => ?_)
    have := congrArg (fun t => form k _ (t.hom ((form k _).symm ψ)) x) h
    have hf (a : M.unop.obj ⟶ N.unop.obj) : form k _ (((solutionAt k).map a.op).hom
        ((form k _).symm ψ)) x = ψ (((fibre k).map a).hom x) := by
      rw [form_map, LinearEquiv.apply_symm_apply]
    exact (hf f.unop.hom).symm.trans (this.trans (hf g.unop.hom))

instance : ((finite k).ι.op ⋙ solutionAt k).Full where
  map_surjective {N M} h := by
    have : Module.Finite k ((fibre k).obj N.unop.obj) := N.unop.property
    let h' : Module.Dual k ((fibre k).obj N.unop.obj) →ₗ[k]
        Module.Dual k ((fibre k).obj M.unop.obj) :=
      (form k _).toLinearMap ∘ₗ h.hom ∘ₗ (form k _).symm.toLinearMap
    let f : (fibre k).obj M.unop.obj →ₗ[k] (fibre k).obj N.unop.obj :=
      (Module.evalEquiv k _).symm.toLinearMap ∘ₗ h'.dualMap ∘ₗ Module.Dual.eval k _
    refine ⟨(ObjectProperty.homMk ((fibreFullyFaithful k).preimage (ModuleCat.ofHom f))).op,
      ModuleCat.hom_ext (LinearMap.ext fun φ => (form k _).injective (LinearMap.ext fun x => ?_))⟩
    have e : form k _ (((solutionAt k).map ((fibreFullyFaithful k).preimage
        (ModuleCat.ofHom f)).op).hom φ) x = form k _ φ (f x) := rfl
    refine e.trans ?_
    change form k _ φ ((Module.evalEquiv k ((fibre k).obj N.unop.obj)).symm _) = _
    refine (Module.apply_evalEquiv_symm_apply k ((fibre k).obj N.unop.obj) _ _).trans ?_
    change form k _ (h.hom ((form k _).symm (form k _ φ))) x = _
    rw [LinearEquiv.symm_apply_apply]

instance : ((evaluation Point.{u}ᵒᵖ (ModuleCat.{u} k)).obj pt).Faithful where
  map_injective h := NatTrans.ext (funext fun ⟨⟨⟨⟩⟩⟩ => h)

instance : ((evaluation Point.{u}ᵒᵖ (ModuleCat.{u} k)).obj pt).Full where
  map_surjective {P Q} h := by
    refine ⟨{ app := fun | ⟨⟨⟨⟩⟩⟩ => h, naturality := ?_ }, rfl⟩
    rintro ⟨⟨⟨⟩⟩⟩ ⟨⟨⟨⟩⟩⟩ f
    obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
    rw [P.map_id, Q.map_id, Category.id_comp, Category.comp_id]

instance : (presheafToSheaf (⊥ : GrothendieckTopology Point.{u}) (ModuleCat.{u} k)).IsEquivalence :=
  have : (sheafToPresheaf (⊥ : GrothendieckTopology Point.{u}) (ModuleCat.{u} k)).IsEquivalence :=
    inferInstanceAs (sheafBotEquivalence (C := Point.{u}) (ModuleCat.{u} k)).functor.IsEquivalence
  (sheafificationAdjunction _ _).isEquivalence_left_of_isEquivalence_right

/-- The solutions of the finite-dimensional D-modules, as presheaves. -/
abbrev finitePresheaf : (finite k).FullSubcategoryᵒᵖ ⥤ Point.{u}ᵒᵖ ⥤ ModuleCat.{u} k :=
  (finite k).ι.op ⋙ SheafOfModules.solutionPresheaf (scalars k) (scalars_comm k)
    (SheafOfModules.unit (ring k))

instance : (finitePresheaf k).Full :=
  Functor.Full.of_comp_faithful_iso (G := (evaluation Point.{u}ᵒᵖ (ModuleCat.{u} k)).obj pt)
    (Iso.refl ((finite k).ι.op ⋙ solutionAt k))

instance : (finitePresheaf k).Faithful :=
  Functor.Faithful.of_comp_iso (G := (evaluation Point.{u}ᵒᵖ (ModuleCat.{u} k)).obj pt)
    (Iso.refl ((finite k).ι.op ⋙ solutionAt k))

/-- The sheaf of solutions of a D-module on the point has the solutions as its sections. -/
def sectionsIso (M : (finite k).FullSubcategory) :
    ((presheafToSheaf (⊥ : GrothendieckTopology Point.{u}) _).obj
      ((finitePresheaf k).obj (op M))).obj.obj pt ≅ (solutionAt k).obj (op M.obj) :=
  ((evaluation Point.{u}ᵒᵖ (ModuleCat.{u} k)).obj pt).mapIso
    (asIso ((sheafificationAdjunction (⊥ : GrothendieckTopology Point.{u})
      (ModuleCat.{u} k)).unit.app ((finitePresheaf k).obj (op M)))).symm

/-- The D-module on the point with a given vector space. -/
def ofFibre (V : ModuleCat.{u} k) : SheafOfModules.{u} (ring k) where
  val :=
    { obj := fun _ => V
      map := fun _ => ModuleCat.ofHom (Y := (ModuleCat.restrictScalars (RingHom.id k)).obj V)
        { toFun := fun x => x, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  isSheaf := Presheaf.isSheaf_bot _

variable [HasDerivedCategory.{w} (Sheaf (⊥ : GrothendieckTopology Point.{u}) (ModuleCat.{u} k))]

/-- The Riemann–Hilbert functor on the finite-dimensional D-modules on the point. -/
abbrev riemannHilbert : (finite k).FullSubcategoryᵒᵖ ⥤
    DerivedCategory (Sheaf (⊥ : GrothendieckTopology Point.{u}) (ModuleCat.{u} k)) :=
  SheafOfModules.riemannHilbert (scalars k) (scalars_comm k) (functions k) (finite k) 0

/-- On the point the Riemann–Hilbert functor puts the solutions in degree zero. -/
def riemannHilbertIso : riemannHilbert k ≅
    (finitePresheaf k ⋙ presheafToSheaf _ _) ⋙ DerivedCategory.singleFunctor _ 0 :=
  Functor.isoWhiskerLeft (finite k).ι.op (Functor.isoWhiskerRight
    (solutionFunctorSingleIso (scalars k) (scalars_comm k) (SheafOfModules.unit (ring k))) _ ≪≫
    Functor.isoWhiskerLeft _ (shiftFunctorZero _ ℤ) ≪≫ Functor.rightUnitor _) ≪≫
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Functor.associator _ _ _).symm _

/-- Every linear map between solutions comes from a map of D-modules. -/
theorem full_riemannHilbert : (riemannHilbert k).Full :=
  Functor.Full.of_iso (riemannHilbertIso k).symm

/-- A map of D-modules is known by its effect on the solutions. -/
theorem faithful_riemannHilbert : (riemannHilbert k).Faithful :=
  Functor.Faithful.of_iso (riemannHilbertIso k).symm

/-- The complexes with a finite-dimensional space in degree zero. -/
def finiteInDegreeZero : ObjectProperty
    (DerivedCategory (Sheaf (⊥ : GrothendieckTopology Point.{u}) (ModuleCat.{u} k))) :=
  fun K => ∃ V : Sheaf (⊥ : GrothendieckTopology Point.{u}) (ModuleCat.{u} k),
    Module.Finite k (V.obj.obj pt) ∧ Nonempty (K ≅ (DerivedCategory.singleFunctor _ 0).obj V)

/-- Every finite-dimensional space in degree zero consists of the solutions of a D-module: of its
dual. -/
theorem essImage_riemannHilbert : (riemannHilbert k).essImage = finiteInDegreeZero k := by
  ext K
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    have : Module.Finite k ((fibre k).obj M.unop.obj) := M.unop.property
    exact ⟨_, Module.Finite.equiv ((sectionsIso k M.unop).toLinearEquiv ≪≫ₗ form k M.unop.obj).symm,
      ⟨e.symm ≪≫ (riemannHilbertIso k).app M⟩⟩
  · rintro ⟨V, hV, ⟨e⟩⟩
    let M : (finite k).FullSubcategory :=
      ⟨ofFibre k (ModuleCat.of k (Module.Dual k (V.obj.obj pt))),
        inferInstanceAs (Module.Finite k (Module.Dual k (V.obj.obj pt)))⟩
    let F := sheafToPresheaf (⊥ : GrothendieckTopology Point.{u}) (ModuleCat.{u} k) ⋙
      (evaluation Point.{u}ᵒᵖ (ModuleCat.{u} k)).obj pt
    exact ⟨op M, ⟨(riemannHilbertIso k).app (op M) ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
      (F.preimageIso (sectionsIso k M ≪≫
        (form k M.obj ≪≫ₗ (Module.evalEquiv k (V.obj.obj pt)).symm).toModuleIso)) ≪≫ e.symm⟩⟩

end PointSolutions

end ComplementaryLemmas
