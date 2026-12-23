import Canon.Lemmas.ClassicalLanglands.KFlatFamily.Transports
import Canon.Lemmas.DerivedGeometry.SchemeLineBundles.SheafFunctor
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.QCohComparison.SingleTuples

/-!
# The values of a map of complexes at affine points

At an affine point a map of K-flat complexes on a scheme has the edge of modules of the global
sections of its inverse image.

## Main results

* `DerivedGeometry.isCoCartesianEdge_tupleValues_single_iff`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  InfinityCat InfinityCat.RelativeLocalization SSet

noncomputable section

namespace DerivedGeometry

section

variable {k : Type u} [CommRing k] (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
  {X : (qcsSchemes k).FullSubcategory}

/-- An affine point of a scheme, as a map of quasi-compact separated schemes. -/
abbrev affinePointHom (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements) :
    ((affineSchemes k).obj x.1).unop ⟶ X :=
  ObjectProperty.homMk x.2

/-- **At an affine point a map of complexes is its inverse image**, up to isomorphisms. -/
theorem TuplePoint.exists_pullback_map_single
    {K L : (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory} (φ : K ⟶ L)
    (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements) :
    ∃ (e : (pullback le_rfl c).obj ((TuplePoint.single le_rfl X).obj (x, K)) ≅
        (Scheme.KFlatTuple.single ((affineSchemes k).obj x.1).unop).obj
          ((Scheme.kFlatPullback (affinePointHom x).hom.left).obj K))
      (e' : (pullback le_rfl c).obj ((TuplePoint.single le_rfl X).obj (x, L)) ≅
        (Scheme.KFlatTuple.single ((affineSchemes k).obj x.1).unop).obj
          ((Scheme.kFlatPullback (affinePointHom x).hom.left).obj L)),
      (pullback le_rfl c).map ((TuplePoint.single le_rfl X).map
        ((𝟙 x, φ) : (x, K) ⟶ (x, L))) ≫ e'.hom =
        e.hom ≫ (Scheme.KFlatTuple.single ((affineSchemes k).obj x.1).unop).map
          ((Scheme.kFlatPullback (affinePointHom x).hom.left).map φ) := by
  let p := Scheme.KFlatTuple.proj.{u} (P := qcsSchemes k)
  let z : (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory → Comma p (𝟭 _) := fun K =>
    (arrow le_rfl).obj ((TuplePoint.single le_rfl X).obj (x, K))
  let ψ : ∀ K, (z K).left ⟶ (Scheme.KFlatTuple.single ((affineSchemes k).obj x.1).unop).obj
      ((Scheme.kFlatPullback (affinePointHom x).hom.left).obj K) := fun K =>
    Scheme.KFlatTuple.pullbackHom (affinePointHom x) K
  have hψ : ∀ K, p.IsStronglyCocartesian (z K).hom (ψ K) := fun K =>
    Scheme.KFlatTuple.isStronglyCocartesian_pullbackHom (affinePointHom x) K
  let e := fun K => Functor.IsCocartesian.codomainUniqueUpToIso p (z K).hom (c.lift (z K)) (ψ K)
  let θ := (arrow le_rfl).map ((TuplePoint.single le_rfl X).map ((𝟙 x, φ) : (x, K) ⟶ (x, L)))
  let R : (qcsSchemes k).FullSubcategoryᵒᵖ × FinPtd.{u + 1} :=
    ((affineSchemes k).obj x.1, FinPtd.of 1)
  have hr : θ.right = 𝟙 R := Prod.ext ((affineSchemes k).map_id x.1) rfl
  have h₁ : p.IsHomLift (𝟙 R) (c.mapLift θ) :=
    hr ▸ (inferInstance : p.IsHomLift θ.right (c.mapLift θ))
  have h₂ : ∀ K, p.IsHomLift (𝟙 R) (e K).hom := fun K =>
    Functor.IsCocartesian.map_isHomLift p (z K).hom (c.lift (z K)) (ψ K)
  have h₃ : p.IsHomLift (𝟙 R) (c.mapLift θ ≫ (e L).hom) :=
    have := h₂ L
    IsHomLift.comp_lift_id_right p (𝟙 R) (c.mapLift θ) (e L).hom
  let ν := (Scheme.KFlatTuple.single ((affineSchemes k).obj x.1).unop).map
    ((Scheme.kFlatPullback (affinePointHom x).hom.left).map φ)
  have h₄ : p.IsHomLift (𝟙 R) ν := Scheme.KFlatTuple.isHomLift_ofHoms _
  have h₅ : p.IsHomLift (𝟙 R) ((e K).hom ≫ ν) :=
    have := h₂ K
    IsHomLift.comp_lift_id_right p (𝟙 R) (e K).hom ν
  refine ⟨e K, e L, @Functor.IsCocartesian.ext _ _ _ _ p _ _ _ _ (z K).hom (c.lift (z K)) _ _ _ _
    h₃ h₅ ?_⟩
  have hK : c.lift (z K) ≫ (e K).hom = ψ K :=
    Functor.IsCocartesian.fac p (z K).hom (c.lift (z K)) (ψ K)
  have hL : c.lift (z L) ≫ (e L).hom = ψ L :=
    Functor.IsCocartesian.fac p (z L).hom (c.lift (z L)) (ψ L)
  refine (c.lift_mapLift_assoc θ (e L).hom).trans ((congrArg (θ.left ≫ ·) hL).trans ?_)
  refine Eq.trans ?_ ((congrArg (· ≫ ν) hK).symm.trans (Category.assoc _ _ _))
  exact (Scheme.KFlatTuple.pullbackTrans (affinePointHom x)).naturality φ

end

variable {k : Type u} [Field k] [CharZero k]

/-- Isomorphic maps of tuples have coCartesian edges of global sections together. -/
theorem isCoCartesianEdge_sections_iff {P : ObjectProperty (Over (Spec (CommRingCat.of k)))}
    {A A' B B' : Scheme.KFlatTuple P} {f : A ⟶ B} {g : A' ⟶ B'} (e : A ≅ A') (e' : B ≅ B')
    (h : f ≫ e'.hom = e.hom ≫ g) :
    IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge
        ((ModuleTuple.toSemifreeTuples k).map (Scheme.KFlatTuple.sectionsTupleMap f))) ↔
      IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge
        ((ModuleTuple.toSemifreeTuples k).map (Scheme.KFlatTuple.sectionsTupleMap g))) := by
  have key : ∀ {A A' B B' : Scheme.KFlatTuple P} {f : A ⟶ B} {g : A' ⟶ B'} (e : A ≅ A')
      (e' : B ≅ B') (_ : f ≫ e'.hom = e.hom ≫ g),
      IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge
        ((ModuleTuple.toSemifreeTuples k).map (Scheme.KFlatTuple.sectionsTupleMap f))) →
      IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge
        ((ModuleTuple.toSemifreeTuples k).map (Scheme.KFlatTuple.sectionsTupleMap g))) := by
    intro A A' B B' f g e e' h hf
    let F := Scheme.KFlatTuple.globalSections P ⋙ ModuleTuple.toSemifreeTuples k
    have hg : F.map g = (F.mapIso e).symm.hom ≫ F.map f ≫ (F.mapIso e').hom := by
      rw [← F.mapIso_symm, F.mapIso_hom, F.mapIso_hom, ← F.map_comp, ← F.map_comp, h]
      exact congrArg F.map (e.inv_hom_id_assoc g).symm
    refine (congrArg (fun t => IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge t))
      hg).mpr (isCoCartesianEdge_edge_iso_comp _ _ _ hf)
  exact ⟨key e e' h, key e.symm e'.symm ((e.eq_inv_comp).2 (by
    rw [← Category.assoc, ← h, Category.assoc, e'.symm_hom, e'.hom_inv_id, Category.comp_id]))⟩

/-- The edge of a diagram on spectra is coCartesian exactly when that of global sections is. -/
theorem isCoCartesianEdge_affineFamily_iff {C : Type (u + 1)} [Category.{u} C]
    (G : C ⥤ Scheme.KFlatTuple (qcsSchemes k)) (b : C ⥤ CommAlgCat.{u} k × FinPtd.{u + 1})
    (h : G ⋙ Scheme.KFlatTuple.proj = b ⋙ (affineSchemes k).prod (𝟭 FinPtd.{u + 1}))
    {c d : C} (f : c ⟶ d) :
    IsCoCartesianEdge (moduleFamilyProj k)
        ((affineFamily G b h).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) ↔
      IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge
        ((ModuleTuple.toSemifreeTuples k).map
          (Scheme.KFlatTuple.sectionsTupleMap (G.map f)))) := by
  refine ⟨fun hf => ?_, isCoCartesianEdge_affineFamily_of_sections G b h f⟩
  let F := ModuleTuple.toSemifreeTuples k
  let e := Functor.isoWhiskerRight (affineTuplesIso G b h) F
  have hmap : F.map (Scheme.KFlatTuple.sectionsTupleMap (G.map f)) =
      (e.app c).hom ≫ (affineModel G b h).map f ≫ (e.app d).symm.hom :=
    (((e.app d).eq_comp_inv).2 (e.hom.naturality f)).trans (Category.assoc _ _ _)
  have hedge : (affineFamily G b h).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      SemifreeTuples.edge ((affineModel G b h).map f) :=
    congrArg ((SemifreeTuples.toFamily k).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  change IsCoCartesianEdge _ (SemifreeTuples.edge (F.map _))
  rw [hmap]
  exact isCoCartesianEdge_edge_iso_comp _ _ _ (hedge ▸ hf)

variable (c : CocartesianLifts (Scheme.KFlatTuple.proj (P := qcsSchemes k)))
  {X : (qcsSchemes k).FullSubcategory}
  {K L : (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory}

/-- The value of a map of complexes at an affine point, as an edge of modules. -/
theorem tupleValues_single (φ : K ⟶ L)
    (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements)
    (w : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
      kFlatFibre X : SSet.{u + 1}) _⦋1⦌) (hx : w.1 = ComposableArrows.mk₁ (𝟙 x))
    (hφ : w.2.1 = ComposableArrows.mk₁ ((Scheme.KFlatTuple.single X).map φ)) :
    (tupleValues c X).app (op ⦋1⦌) w =
      (TuplePoint.family le_rfl c).app (op ⦋1⦌) (ComposableArrows.mk₁
        ((TuplePoint.single le_rfl X).map ((𝟙 x, φ) : (x, K) ⟶ (x, L)))) := by
  have hmk : ∀ {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] (F : C ⥤ D) {a b : C}
      (f : a ⟶ b), ComposableArrows.mk₁ (F.map f) = ComposableArrows.mk₁ f ⋙ F := fun F _ _ f =>
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  let y : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
      nerve (Scheme.isKFlatQuasicoherent X.obj.left).FullSubcategory : SSet.{u + 1}) _⦋1⦌ :=
    (ComposableArrows.mk₁ (𝟙 x), ComposableArrows.mk₁ φ)
  have h₁ : (pointPairs.atScheme X).app (op ⦋1⦌) w = (pointPairs.single X).app (op ⦋1⦌) y :=
    Subtype.ext (Prod.ext (hφ.trans (hmk (Scheme.KFlatTuple.single X) φ))
      (congrArg ((diagramMappingSimplex.inclusion (affinePointsDiagram (qcsSchemes k)) X).app _) hx))
  have h₂ : (pointPairs.toTuplePoint _ le_rfl).app (op ⦋1⦌) ((pointPairs.single X).app (op ⦋1⦌) y) =
      ComposableArrows.mk₁ ((TuplePoint.single le_rfl X).map ((𝟙 x, φ) : (x, K) ⟶ (x, L))) := by
    refine (congrArg (fun f => f.app (op ⦋1⦌) y) (pointPairs.single_toTuplePoint le_rfl X)).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  rw [tupleValues, pointPairs.family, NatTrans.comp_app_apply, NatTrans.comp_app_apply, h₁, h₂]

/-- **The value of a map of complexes at an affine point is coCartesian** exactly when the edge of
the global sections of its inverse image is. -/
theorem isCoCartesianEdge_tupleValues_single_iff (φ : K ⟶ L)
    (x : ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements)
    (w : (nerve ((Scheme.schemePoints (CommRingCat.of k)).obj X.obj).Elements ⊗
      kFlatFibre X : SSet.{u + 1}) _⦋1⦌) (hx : w.1 = ComposableArrows.mk₁ (𝟙 x))
    (hφ : w.2.1 = ComposableArrows.mk₁ ((Scheme.KFlatTuple.single X).map φ)) :
    IsCoCartesianEdge (moduleFamilyProj k) ((tupleValues c X).app (op ⦋1⦌) w) ↔
      IsCoCartesianEdge (moduleFamilyProj k) (SemifreeTuples.edge
        ((ModuleTuple.toSemifreeTuples k).map (Scheme.KFlatTuple.sectionsTupleMap
          ((Scheme.KFlatTuple.single ((affineSchemes k).obj x.1).unop).map
            ((Scheme.kFlatPullback (affinePointHom x).hom.left).map φ))))) := by
  obtain ⟨e, e', h⟩ := TuplePoint.exists_pullback_map_single c φ x
  rw [tupleValues_single c φ x w hx hφ]
  exact (isCoCartesianEdge_affineFamily_iff _ _ _ _).trans (isCoCartesianEdge_sections_iff e e' h)

end DerivedGeometry
