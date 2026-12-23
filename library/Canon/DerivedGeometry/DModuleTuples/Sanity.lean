import Canon.DerivedGeometry.DModuleTuples
import Canon.Lemmas.AlgebraicGeometry.KFlatExamples
import Canon.Lemmas.ClassicalLanglands.KFlatUnit
import Canon.Lemmas.DerivedGeometry.AffineDerivationOperator
import Canon.Lemmas.DerivedGeometry.BaseDModule
import Canon.Lemmas.DerivedGeometry.DModuleExamples
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Descent.HorizontalFactor
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImageTensor.CoCartesianMaps
import Canon.Lemmas.FurtherNotions.KFlatTuples.HorizontalProduct
import Canon.Lemmas.FurtherNotions.KFlatTuples.QuasiIsomorphisms

/-!
# Tests for the category of operators of complexes of D-modules

* `O_X` in any degree is an entry of a tuple.  On `Spec ℤ`, the point `Spec 𝔽₂` (quasi-coherent,
  not K-flat) and the cone of the tower (K-flat sections, not quasi-coherent), with their only
  actions, are none.
* The product of functions, pulled back along any morphism to a smooth scheme, is horizontal in any
  number of variables; multiplied by the coordinate of the affine line it is not.
* On smooth schemes in characteristic zero a horizontal map in one variable is linear over all
  differential operators, and K-flat complexes have a tensor product of inverse images, out of which
  the maps of complexes of D-modules are the horizontal maps.
* A horizontal map takes horizontal sections to horizontal sections.  Multiplication by the
  coordinate of the affine line is linear over functions and does not, so it is no horizontal map
  and no morphism of tuples, while the identity is one.
* Forgetting the action is faithful; a single complex sits on its scheme with one point, and maps
  of complexes are read off faithfully from it.
* A tuple of maps of complexes over one scheme is a quasi-isomorphism exactly when each map is one.
  The zero endomorphism of a complex with cohomology is none; that of the cone of an identity is
  one and no isomorphism.  Forgetting an entry is none.
* Entries that the projection sends to the base point do not enter a map, and on smooth schemes in
  characteristic zero there are coCartesian maps over all morphisms of schemes and pointed sets.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.Scheme (GradedSection ComplexMultilinearMap KFlatTuple)

namespace DerivedGeometry.DModuleTuplesSanity

open DModuleExamples

variable {k : Type u} [CommRing k]

attribute [local instance] sectionsAlgebra

/-- `O_X` in degree zero is a K-flat complex of D-modules. -/
theorem isKFlatDModuleComplex_structure (X : Over (Spec (CommRingCat.of k))) :
    isKFlatDModuleComplex X (structureComplex X 0) :=
  Scheme.isKFlatQuasicoherent_of_iso
    ((HomologicalComplex.singleMapHomologicalComplex (forgetAction X) (ComplexShape.up ℤ) 0).app
        (structureModule X) ≪≫
      (HomologicalComplex.single _ (ComplexShape.up ℤ) 0).mapIso
        (forgetActionStructureModuleIso X)).symm
    (Scheme.isKFlatQuasicoherent_single_unit X.left)

/-- The cone of the identity of `O_X` has two terms and is a K-flat complex of D-modules. -/
theorem isKFlatDModuleComplex_cone (X : Over (Spec (CommRingCat.of k))) :
    isKFlatDModuleComplex X (CochainComplex.mappingCone (𝟙 (structureComplex X 0))) := by
  refine Scheme.isKFlatQuasicoherent_of_iso
    (CochainComplex.mappingCone.mapHomologicalComplexIso _ (forgetAction X)).symm ?_
  rw [CategoryTheory.Functor.map_id]
  exact Scheme.isKFlatQuasicoherent_cone_id _ (isKFlatDModuleComplex_structure X)

open KFlatExamples in
/-- The sheaf of the point `Spec 𝔽₂` with its only action is quasi-coherent and not K-flat. -/
theorem not_isKFlatDModuleComplex_point :
    ¬ isKFlatDModuleComplex (BaseDModule.base ℤ)
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        ((BaseDModule.withAction ℤ).obj pointSheaf)) := fun h =>
  not_isKFlat_pointSections
    ((Scheme.isKFlatQuasicoherent_of_iso (BaseDModule.forgetSingleWithActionIso ℤ pointSheaf 0)
      h).2 ⊤ (isAffineOpen_top (Spec (CommRingCat.of ℤ))))

open KFlatExamples in
/-- The cone of the tower with its only action has K-flat sections and is no complex of
quasi-coherent D-modules. -/
theorem not_isKFlatDModuleComplex_tower :
    ¬ isKFlatDModuleComplex (BaseDModule.base ℤ)
      (((BaseDModule.withAction ℤ).mapHomologicalComplex (ComplexShape.up ℤ)).obj towerCone) :=
  fun h => not_isQuasicoherent_cone
    (Scheme.isKFlatQuasicoherent_of_iso (forgetWithActionComplexIso towerCone) h).1

/-- A horizontal map in one variable takes a section killed by all vector fields to one. -/
theorem horizontal_map_of_horizontal {X : Over (Spec (CommRingCat.of k))}
    {K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
    (g : (forgetActionComplex X).obj K ⟶ (forgetActionComplex X).obj L)
    (hg : IsHorizontalMultilinear (f := 𝟙 X) (K := fun _ : Fin 1 => K) (L := L)
      (ComplexMultilinearMap.ofHom (K := fun _ : Fin 1 => (forgetActionComplex X).obj K) g))
    (U : X.left.Opens) (n : ℤ) (s : Γ(((forgetActionComplex X).obj K).X n, U))
    (hs : ∀ (U' : X.left.Opens) (h : U' ≤ U) (v : differentialOperatorsOn X U'),
      IsVectorField v → operatorSMul (K.X n) v (restrictDSection (K.X n) h s) = 0)
    (U' : X.left.Opens) (h : U' ≤ U) (v : differentialOperatorsOn X U') (hv : IsVectorField v) :
    operatorSMul (L.X n) v (restrictDSection (L.X n) h ((g.f n).app U s)) = 0 := by
  have := hg U (fun _ => ⟨n, s⟩) n (fun _ => 0) (fun _ => Fin.elim0) (fun _ => Fin.elim0)
    (fun _ U' h v hv => (hs U' h v hv).trans Finset.sum_empty.symm) U' h v hv
  refine Eq.trans (congrArg (fun z => operatorSMul (L.X n) v (restrictDSection (L.X n) h
    ((g.f n).app U z))) (GradedSection.component_self (⟨n, s⟩ :
      GradedSection ((forgetActionComplex X).obj K) U)).symm) (this.trans ?_)
  simp

section Multilinear

open FurtherNotions.KFlatTuples

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

/-- Along any morphism to a smooth scheme the product of functions, in any number of variables, is
horizontal. -/
theorem exists_product_horizontal (f : Y ⟶ X) (ι : Type) [Fintype ι] [LinearOrder ι] :
    ∃ φ : ComplexMultilinearMap f.left
        (fun _ : ι => (forgetActionComplex X).obj (functionsComplex X))
        ((forgetActionComplex Y).obj (functionsComplex Y)),
      IsHorizontalMultilinear (K := fun _ : ι => functionsComplex X) (L := functionsComplex Y) φ ∧
        ∀ (U : X.left.Opens) (d : ι → ℤ) (a : ι → Γ(X.left, U)),
          φ.app U (fun i => ⟨d i, a i⟩) (∑ i, d i) = f.left.app U (∏ i, a i) :=
  ⟨productMap f ι, isHorizontalMultilinear_productMap f ι, fun _ _ _ => if_pos rfl⟩

/-- On the affine line the product of functions, multiplied by the coordinate, is not horizontal. -/
theorem not_isHorizontalMultilinear_scaledProduct (ι : Type) [Fintype ι] [LinearOrder ι] :
    ¬ IsHorizontalMultilinear (f := 𝟙 (line k)) (K := fun _ : ι => functionsComplex (line k))
      (L := functionsComplex (line k))
      ((productMap (𝟙 (line k)) ι).postcomp
        (scaleComplex k ((forgetActionComplex (line k)).obj (functionsComplex (line k))))) :=
  not_isHorizontalMultilinear_scaled ι

variable [CharZero k]

/-- On a smooth scheme in characteristic zero a map of the underlying complexes is horizontal
exactly when it is linear over all differential operators. -/
theorem isHorizontalMultilinear_unary_iff
    {K L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf X)) ℤ}
    (φ : (forgetActionComplex X).obj K ⟶ (forgetActionComplex X).obj L) :
    IsHorizontalMultilinear (f := 𝟙 X) (K := fun _ : Fin 1 => K) (L := L)
        (ComplexMultilinearMap.ofHom (K := fun _ : Fin 1 => (forgetActionComplex X).obj K) φ) ↔
      ∃ g : K ⟶ L, (forgetActionComplex X).map g = φ :=
  isHorizontalMultilinear_ofHom_iff φ

/-- Complexes with K-flat underlying complexes have a tensor product of inverse images: a complex
of D-modules on the universal target of multilinear maps, out of which the maps of complexes of
D-modules are the horizontal maps. -/
theorem exists_tensorProduct [Smooth Y.hom] (f : Y ⟶ X) {ι : Type} [Fintype ι] [LinearOrder ι]
    (K : ι → (isKFlatDModuleComplex X).FullSubcategory) :
    ∃ (T : (isKFlatDModuleComplex Y).FullSubcategory)
      (u : ComplexMultilinearMap f.left (fun a => (forgetActionComplex X).obj (K a).obj)
        ((forgetActionComplex Y).obj T.obj)),
      u.IsUniversal ∧
        ∀ (L : CochainComplex (SheafOfModules.{u} (differentialOperatorSheaf Y)) ℤ)
          (φ : ComplexMultilinearMap f.left (fun a => (forgetActionComplex X).obj (K a).obj)
            ((forgetActionComplex Y).obj L)),
          IsHorizontalMultilinear (K := fun a => (K a).obj) φ ↔
            ∃! g : T.obj ⟶ L, u.postcomp ((forgetActionComplex Y).map g) = φ := by
  obtain ⟨T, u, hT, hu, hu'⟩ := exists_isUniversal_horizontal f (fun a => (K a).obj)
    fun a => (K a).property
  exact ⟨⟨T, hT⟩, u, hu, fun L φ => isHorizontalMultilinear_iff_existsUnique_postcomp hu hu' φ⟩

end Multilinear

section AffineLine

open Polynomial DifferentialOperatorSheafTests

variable (k : Type u) [Field k]

/-- `1` in the degree-zero term of `O` on the line. -/
def one : Γ(((forgetActionComplex (line k)).obj (structureComplex (line k) 0)).X 0, ⊤) :=
  ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (structureModule (line k))).inv.val.app
    (op ⊤)).hom (1 : Γ((line k).left, ⊤))

/-- Differential operators act on the sections of `O` in degree zero as on functions. -/
theorem operatorSMul_single {U : (line k).left.Opens} (v : differentialOperatorsOn (line k) U)
    (a : Γ((line k).left, U)) :
    operatorSMul ((structureComplex (line k) 0).X 0) v
        (((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (structureModule (line k))).inv.val.app (op U)).hom a) =
      ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (structureModule (line k))).inv.val.app (op U)).hom (v.1 ⟨U, le_rfl⟩ a) :=
  (LinearMap.map_smul ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (structureModule (line k))).inv.val.app (op U)).hom
      (show (differentialOperatorSheaf (line k)).obj.obj (op U) from v) a).symm

/-- Multiplication by the coordinate of the affine line, linear over functions, is no horizontal
map of `O`. -/
theorem not_isHorizontalMultilinear_coordinate :
    ¬ IsHorizontalMultilinear (f := 𝟙 (line k)) (K := fun _ : Fin 1 => structureComplex (line k) 0)
      (L := structureComplex (line k) 0)
      (ComplexMultilinearMap.ofHom
        (K := fun _ : Fin 1 => (forgetActionComplex (line k)).obj (structureComplex (line k) 0))
        (scaleComplex k ((forgetActionComplex (line k)).obj (structureComplex (line k) 0)))) := by
  intro hg
  have hd : IsVectorField (derivationOperator (k := k) (A := k[X]) Polynomial.derivative') :=
    fun V a b => germ_injective fun x => localDerivation_mul _ (germ a x) (germ b x)
  let e := (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (structureModule (line k))).inv
  have hres : ∀ (W : (line k).left.Opens) (z : Γ((line k).left, ⊤)),
      restrictDSection ((structureComplex (line k) 0).X 0) le_top ((e.val.app (op ⊤)).hom z) =
        (e.val.app (op W)).hom (restrictSections (line k) le_top z) := fun W z =>
    (PresheafOfModules.naturality_apply e.val (homOfLE (le_top : W ≤ ⊤)).op z).symm
  have h := horizontal_map_of_horizontal _ hg ⊤ 0 (one k) (fun U' hU' v hv => by
      have hv1 : v.1 ⟨U', le_rfl⟩ 1 = 0 := by
        simpa using hv ⟨U', le_rfl⟩ 1 1
      rw [one, hres U', map_one, operatorSMul_single, hv1]
      exact map_zero _) ⊤ le_rfl _ hd
  change operatorSMul _ _ (restrictDSection _ le_top
    (functionSMul ((structureComplex (line k) 0).X 0)
      (restrictSections (line k) le_top (coordinate k)) (one k))) = 0 at h
  rw [one, functionSMul, operatorSMul_single, hres ⊤, operatorSMul_single] at h
  have h1 : (derivationOperator (k := k) (A := k[X]) Polynomial.derivative').1 ⟨⊤, le_rfl⟩
      (restrictSections (line k) le_top
        ((mulOn (line k) ⊤ (restrictSections (line k) le_top (coordinate k))).1 ⟨⊤, le_rfl⟩ 1)) =
      1 := by
    change _ = (1 : Γ((line k).left, ⊤))
    simp only [mulOn, restrictSections_self, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      Algebra.lsmul_coe, smul_eq_mul, mul_one]
    exact (derivationOperator_apply _ _).trans (by simp)
  rw [h1] at h
  have h2 := congrArg ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
    (structureModule (line k))).hom.val.app (op ⊤)).hom h
  rw [map_zero] at h2
  have h3 : (1 : Γ((line k).left, ⊤)) = 0 :=
    (congrArg (fun t : structureModule (line k) ⟶ structureModule (line k) =>
      (t.val.app (op (⊤ : (line k).left.Opens))).hom (1 : Γ((line k).left, ⊤)))
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
        (structureModule (line k))).inv_hom_id).symm.trans h2
  exact one_ne_zero (α := k[X]) (by
    simpa using congrArg (Scheme.ΓSpecIso (CommRingCat.of k[X])).hom.hom h3)

/-- On the affine line forgetting the action is not full: multiplication by the coordinate is a
morphism of tuples of complexes of quasi-coherent sheaves and comes from none of D-modules. -/
theorem forget_not_full {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (hP : P (line k)) :
    ¬ (DModuleTuple.forget (P := P)).Full := by
  intro hfull
  let A : DModuleTuple P := ⟨⟨line k, hP⟩, 1, fun _ => ⟨_, isKFlatDModuleComplex_structure _⟩⟩
  let g := KFlatTuple.ofHoms (X := A.base)
    (K := A.toKFlatTuple.complex) (L := A.toKFlatTuple.complex) fun _ =>
      ObjectProperty.homMk (scaleComplex k _)
  obtain ⟨F, hF⟩ := hfull.map_surjective (X := A) (Y := A) g
  have hH : DModuleTuple.IsHorizontal (A := A) (B := A) g := hF ▸ F.2
  exact not_isHorizontalMultilinear_coordinate k fun U x n r c m hx U' h v hv => by
    refine (hH ⟨0, Nat.one_pos⟩ U (fun i => x i.1) n (fun i => r i.1) (fun i => c i.1)
      (fun i => m i.1) (fun i => hx i.1) U' h v hv).trans ?_
    let : Unique {i : Fin 1 // g.index i = some (⟨0, Nat.one_pos⟩ : Fin 1)} :=
      KFlatTuple.uniqueFiber _
    rw [Fintype.sum_unique, Fin.sum_univ_one]
    rfl

end AffineLine

variable {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}

/-- Forgetting the action is faithful. -/
theorem forget_faithful : (DModuleTuple.forget (P := P)).Faithful :=
  ⟨fun h => Subtype.ext h⟩

/-- There are tuples of every length on every scheme: copies of `O`. -/
theorem exists_tuple (X : P.FullSubcategory) (n : ℕ) :
    ∃ A : DModuleTuple P, A.base = X ∧ A.arity = n :=
  ⟨⟨X, n, fun _ => ⟨_, isKFlatDModuleComplex_structure X.obj⟩⟩, rfl, rfl⟩

/-- A single complex lies over its scheme and one point, and its maps over identities. -/
theorem proj_single (X : P.FullSubcategory) {K L : (isKFlatDModuleComplex X.obj).FullSubcategory}
    (φ : K ⟶ L) :
    DModuleTuple.proj.obj ((DModuleTuple.single X).obj K) = (op X, InfinityCat.FinPtd.of 1) ∧
      (DModuleTuple.proj.map ((DModuleTuple.single X).map φ)).1 = 𝟙 (op X) ∧
      ∀ i, (DModuleTuple.proj.map ((DModuleTuple.single X).map φ)).2 i = some i :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- The complex of a tuple of length one is the given one, and a map of complexes is read off
from its morphism of tuples on homogeneous sections. -/
theorem single_map_value (X : P.FullSubcategory)
    {K L : (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : K ⟶ L) (U : X.obj.left.Opens)
    (n : ℤ) (s : Γ(((forgetActionComplex X.obj).obj K.obj).X n, U)) :
    (((DModuleTuple.single X).map φ).1.map ⟨0, Nat.one_pos⟩).app U (fun _ => ⟨n, s⟩) n =
      (((forgetActionComplex X.obj).map φ.hom).f n).app U s :=
  congrArg ((((forgetActionComplex X.obj).map φ.hom).f n).app U)
    (GradedSection.component_self (⟨n, s⟩ :
      GradedSection ((forgetActionComplex X.obj).obj K.obj) U))

/-- Placing complexes in tuples of length one is faithful. -/
theorem single_faithful (X : P.FullSubcategory) : (DModuleTuple.single X).Faithful where
  map_injective {K L φ ψ} h := by
    have h' := congrFun (KFlatTuple.ofHoms_injective
      (a₁ := fun _ : Fin 1 => (underlyingKFlat X.obj).map φ) (congrArg Subtype.val h)) 0
    exact ObjectProperty.hom_ext _ ((forgetActionComplex X.obj).map_injective
      (congrArg (fun t => t.hom) h'))

/-- Maps of complexes of D-modules over one scheme are a quasi-isomorphism of tuples exactly when
each of them is a quasi-isomorphism of complexes. -/
theorem quasiIso_iff (X : P.FullSubcategory) {n : ℕ}
    {K L : Fin n → (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : ∀ i, K i ⟶ L i)
    (F : (⟨X, n, K⟩ : DModuleTuple P) ⟶ ⟨X, n, L⟩)
    (hF : F.1 = KFlatTuple.ofHoms fun i => (underlyingKFlat X.obj).map (φ i)) :
    DModuleTuple.quasiIso P F ↔ ∀ i, QuasiIso ((forgetActionComplex X.obj).map (φ i).hom) := by
  change KFlatTuple.quasiIso P F.1 ↔ _
  rw [hF]
  exact FurtherNotions.KFlatTuples.quasiIso_ofHoms_iff _

/-- A quasi-isomorphism of complexes is a quasi-isomorphism of tuples of length one. -/
theorem quasiIso_single (X : P.FullSubcategory)
    {K L : (isKFlatDModuleComplex X.obj).FullSubcategory} (φ : K ⟶ L)
    (hφ : QuasiIso ((forgetActionComplex X.obj).map φ.hom)) :
    DModuleTuple.quasiIso P ((DModuleTuple.single X).map φ) :=
  (quasiIso_iff X (fun _ => φ) _ rfl).2 fun _ => hφ

/-- On a complex with cohomology zero is a map over the identities and no quasi-isomorphism. -/
theorem not_quasiIso_zero (X : P.FullSubcategory)
    (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (n : ℤ)
    (hK : ¬ IsZero (((forgetActionComplex X.obj).obj K.obj).homology n)) :
    ¬ DModuleTuple.quasiIso P
      ((DModuleTuple.single X).map (ObjectProperty.homMk 0 : K ⟶ K)) := by
  intro h
  have h' : QuasiIso ((forgetActionComplex X.obj).map (0 : K.obj ⟶ K.obj)) :=
    (quasiIso_iff X (fun _ : Fin 1 => ObjectProperty.homMk 0) _ rfl).1 h 0
  rw [Functor.map_zero] at h'
  exact FurtherNotions.KFlatTuples.not_quasiIso_zero hK h'

/-- A quasi-isomorphism over the identities need not be an isomorphism: zero on the cone of the
identity of `O`. -/
theorem exists_quasiIso_not_isIso (X : P.FullSubcategory) [Nonempty X.obj.left] :
    ∃ (K : (isKFlatDModuleComplex X.obj).FullSubcategory) (φ : K ⟶ K),
      DModuleTuple.quasiIso P ((DModuleTuple.single X).map φ) ∧
        ¬ IsIso ((DModuleTuple.single X).map φ) := by
  let O := structureComplex X.obj 0
  let K : (isKFlatDModuleComplex X.obj).FullSubcategory := ⟨_, isKFlatDModuleComplex_cone X.obj⟩
  let z : K ⟶ K := ObjectProperty.homMk 0
  refine ⟨K, z, (quasiIso_iff X (fun _ : Fin 1 => z) _ rfl).2 fun _ => ?_, fun hiso => ?_⟩
  · have h : Homotopy (𝟙 K.obj) 0 := CochainComplex.mappingCone.liftHomotopy _ _ _
      (CochainComplex.mappingCone.snd _) 0 (by simp) (by simp)
    refine ⟨fun n => (quasiIsoAt_iff_isIso_homologyMap _ n).2 ?_⟩
    have e : HomologicalComplex.homologyMap ((forgetActionComplex X.obj).map z.hom) n = 𝟙 _ :=
      (((forgetAction X.obj).mapHomotopy h).homologyMap_eq n).symm.trans
        (((forgetActionComplex X.obj).map_id _).symm ▸ HomologicalComplex.homologyMap_id _ n)
    exact e ▸ inferInstance
  · have hz : (DModuleTuple.single X).map z = 𝟙 _ := by
      rw [← cancel_epi ((DModuleTuple.single X).map z), ← Functor.map_comp, Category.comp_id]
      exact congrArg _ (ObjectProperty.hom_ext _ zero_comp)
    have := single_faithful X
    have h0 : 𝟙 K.obj = 0 := congrArg (fun t => t.hom) ((DModuleTuple.single X).map_injective
      (hz.trans ((DModuleTuple.single X).map_id _).symm)).symm
    have h1 : 𝟙 (O.X 0) = 0 := by
      rw [← CochainComplex.mappingCone.inl_v_fst_v (𝟙 O) 0 (-1) (by decide),
        ← Category.comp_id ((CochainComplex.mappingCone.inl (𝟙 O)).v 0 (-1) (by decide)),
        show 𝟙 _ = (0 : _ ⟶ _) from congrArg (fun t => t.f (-1)) h0, comp_zero, zero_comp]
    have h2 := congrArg (fun t : structureModule X.obj ⟶ structureModule X.obj =>
      (t.val.app (op (⊤ : X.obj.left.Opens))).hom (1 : Γ(X.obj.left, ⊤)))
      ((((IsZero.iff_id_eq_zero _).2 h1).of_iso (HomologicalComplex.singleObjXSelf
        (ComplexShape.up ℤ) 0 (structureModule X.obj)).symm).eq_of_src (𝟙 _) 0)
    have : Nonempty (⊤ : X.obj.left.Opens) := ⟨⟨Classical.arbitrary X.obj.left, trivial⟩⟩
    exact one_ne_zero (α := Γ(X.obj.left, ⊤)) h2

/-- Forgetting the only entry of a tuple is horizontal and is no quasi-isomorphism. -/
theorem exists_not_quasiIso (A : DModuleTuple P) (h : A.arity = 1) :
    ∃ F : A ⟶ (⟨A.base, 0, Fin.elim0⟩ : DModuleTuple P), ¬ DModuleTuple.quasiIso P F := by
  refine ⟨⟨{ base := 𝟙 A.base.obj, index := fun _ => none, map := fun j => Fin.elim0 j },
    fun j => Fin.elim0 j⟩, ?_⟩
  rintro ⟨X, n, K, L, φ, -, ⟨e⟩⟩
  let a := Arrow.leftFunc.mapIso e
  let b := Arrow.rightFunc.mapIso e
  have hn : n = 0 := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · exact hn
    have h1 := congrArg (fun f => f.index ⟨0, hn⟩) b.inv_hom_id
    change (b.inv.index ⟨0, hn⟩).bind b.hom.index = some ⟨0, hn⟩ at h1
    rcases hb : b.inv.index ⟨0, hn⟩ with _ | z
    · rw [hb] at h1
      exact nomatch h1
    · exact Fin.elim0 z
  subst hn
  have h2 := congrArg (fun f => f.index (⟨0, by omega⟩ : Fin A.arity)) a.hom_inv_id
  change (a.hom.index (⟨0, by omega⟩ : Fin A.arity)).bind a.inv.index = some _ at h2
  rcases ha : a.hom.index (⟨0, by omega⟩ : Fin A.arity) with _ | z
  · rw [ha] at h2
    exact nomatch h2
  · exact Fin.elim0 z

/-- An entry that the projection sends to the base point does not enter a map: two maps out of
`(K, 0)` over the identity that drop `K` are equal. -/
theorem eq_of_proj_drop (X : P.FullSubcategory)
    (K Z L : (isKFlatDModuleComplex X.obj).FullSubcategory) (hZ : IsZero Z.obj)
    (F G : (⟨X, 2, ![K, Z]⟩ : DModuleTuple P) ⟶ (DModuleTuple.single X).obj L)
    (hF : DModuleTuple.proj.map F = (𝟙 (op X), (![none, some 0] : Fin 2 → Option (Fin 1))))
    (hG : DModuleTuple.proj.map G = (𝟙 (op X), (![none, some 0] : Fin 2 → Option (Fin 1)))) :
    F = G := by
  have hval : ∀ {Y : P.FullSubcategory} {b : Y.obj ⟶ X.obj} {α : Fin 2 → Option (Fin 1)}
      (_ : α = ![none, some 0]) {M : (isKFlatDModuleComplex Y.obj).FullSubcategory} (j : Fin 1)
      (φ : ComplexMultilinearMap b.left (fun i : {i : Fin 2 // α i = some j} =>
        (forgetActionComplex X.obj).obj (![K, Z] i.1).obj) ((forgetActionComplex Y.obj).obj M.obj))
      U x n, φ.app U x n = 0 := by
    rintro Y b _ rfl M j φ U x n
    let a : {i : Fin 2 // (![none, some 0] : Fin 2 → Option (Fin 1)) i = some j} :=
      ⟨1, congrArg some (Subsingleton.elim _ _)⟩
    have hz : ∀ d (s : Γ(((forgetActionComplex X.obj).obj Z.obj).X d, U)), s = 0 := fun d s =>
      congrArg (fun t => t.app U s) (((HomologicalComplex.eval _ _ d).map_isZero
        ((forgetActionComplex X.obj).map_isZero hZ)).eq_of_src (𝟙 _) 0)
    have e : (0 : Γ(X.obj.left, U)) • (x a).2 = (x a).2 := (hz _ _).trans (hz _ _).symm
    have h := φ.map_smul U x a (x a).1 0 (x a).2 n
    rw [e, map_zero] at h
    exact (congrArg (fun t => φ.app U t n) (Function.update_eq_self a x)).symm.trans
      (h.trans (zero_smul _ _))
  obtain ⟨⟨b, α, φ⟩, h⟩ := F
  obtain ⟨⟨b', α', φ'⟩, h'⟩ := G
  obtain rfl : b = b' := congrArg (fun t => t.1.unop.hom) (hF.trans hG.symm)
  obtain rfl : α = α' := congrArg Prod.snd (hF.trans hG.symm)
  have hα : α = (![none, some 0] : Fin 2 → Option (Fin 1)) := congrArg Prod.snd hF
  refine Subtype.ext (congrArg (KFlatTuple.Hom.mk b α) (funext fun j =>
    ComplexMultilinearMap.ext (funext fun U => funext fun x => funext fun n => ?_)))
  exact (hval hα j (φ j) U x n).trans (hval hα j (φ' j) U x n).symm

/-- On smooth schemes in characteristic zero every tuple has coCartesian maps over all morphisms of
schemes and all maps of pointed sets: tensor products of inverse images. -/
theorem exists_isStronglyCocartesian {k : Type u} [Field k] [CharZero k]
    {P : ObjectProperty (Over (Spec (CommRingCat.of k)))} (hP : ∀ X, P X → Smooth X.hom)
    (A : DModuleTuple P) {Y : P.FullSubcategory} (f : Y ⟶ A.base) {n : ℕ}
    (α : Fin A.arity → Option (Fin n)) :
    ∃ (L : Fin n → (isKFlatDModuleComplex Y.obj).FullSubcategory) (φ : A ⟶ ⟨Y, n, L⟩),
      DModuleTuple.proj.map φ = (f.op, α) ∧
        (DModuleTuple.proj.{u} (P := P)).IsStronglyCocartesian
          ((DModuleTuple.proj.{u} (P := P)).map φ) φ := by
  obtain ⟨L, φ, hφ, hu⟩ := DModuleTuple.exists_lift_isUniversal hP A
    (b := (op Y, InfinityCat.FinPtd.of n)) (f.op, α)
  exact ⟨L, φ, hφ, DModuleTuple.isStronglyCocartesian_of_isUniversal hP φ hu⟩

end DerivedGeometry.DModuleTuplesSanity

end
