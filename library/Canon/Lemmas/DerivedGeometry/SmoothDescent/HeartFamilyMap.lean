import Canon.DerivedGeometry.DG.AlgebraOf
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartIndexedModules
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.PairSimplices
import Canon.Lemmas.InfinityCat.LocalizationNerve
import Canon.Lemmas.InfinityCat.MarkedArrowExtension
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# Homology in degree zero of the modules along a diagram of algebras

Let `g` be a diagram of semifree algebras on a category whose homology rings in degree zero are
identified with a diagram `r` of rings.  The modules over the algebras of `g` map to the indexed
modules over `r` by their homology in degree zero, over the index category.

## Main definitions and results

* `DerivedGeometry.DiagramRings g r`: the identification of the rings.
* `DerivedGeometry.DiagramRings.exists_homologyMap`: the map of families.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {I : Type (u + 1)} [SmallCategory I]

/-- An identification of the homology in degree zero of a diagram of semifree algebras on a
category with a diagram of rings. -/
structure DiagramRings (g : nerve I ⟶ DGAlgebra k) (r : I ⥤ CommAlgCat.{u} k) : Type (u + 1) where
  /-- The identification at an index. -/
  iso : ∀ a, r.obj a ≅
    CommAlgCat.of k (algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a))).1.zeroHomology
  natural : ∀ {a b : I} (θ : a ⟶ b) (φ : (algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a))).1 ⟶
      (algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm b))).1),
    (algebraEdge φ).edge = g.app (op ⦋1⦌) (ComposableArrows.mk₁ θ) →
      r.map θ ≫ (iso b).hom = (iso a).hom ≫ CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ)

namespace SemifreePair

/-- The algebra of the pair of a single module is that below it. -/
theorem alg_ofVertex_eq_algebraOf (v : (singleModules k : SSet.{u + 1}) _⦋0⦌) :
    (ofVertex v).alg = algebraOf ((singleModulesProj k).app _ v) :=
  congrArg (fun S => algebraOf ((singleModulesProj k).app _ S)) (toSingle_ofVertex v)

/-- The edge of algebras below an edge of single modules is that of the map of its pairs. -/
theorem algebraEdge_edgeMap {a b : (singleModules k : SSet.{u + 1}) _⦋0⦌} (e : Edge a b) :
    (algebraEdge (algMap (edgeMap e))).edge = (singleModulesProj k).app _ e.edge :=
  (toAlgebra_edge (edgeMap e)).symm.trans (congrArg _ (edge_edgeMap e))

end SemifreePair

open MappingFamily (family toBase toFamily toFamily_comp)

namespace DiagramRings

variable {g : nerve I ⟶ DGAlgebra k} {r : I ⥤ CommAlgCat.{u} k} (D : DiagramRings g r)

/-- The identification of rings, read at an equal algebra. -/
noncomputable def isoAt {a : I} {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (h : R = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a))) :
    r.obj a ≅ CommAlgCat.of k R.1.zeroHomology :=
  D.iso a ≪≫ eqToIso (congrArg
    (fun S : {R : CommDGAlgCat.{u} k // IsSemifree R} => CommAlgCat.of k S.1.zeroHomology) h.symm)

theorem isoAt_natural {a b : I} (θ : a ⟶ b) {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : R.1 ⟶ S.1) (hR : R = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a)))
    (hS : S = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm b)))
    (hφ : (algebraEdge φ).edge = g.app (op ⦋1⦌) (ComposableArrows.mk₁ θ)) :
    r.map θ ≫ (D.isoAt hS).hom =
      (D.isoAt hR).hom ≫ CommAlgCat.ofHom (CommDGAlgCat.zeroHomologyMap φ) := by
  subst hR hS
  simpa [isoAt] using D.natural θ φ hφ

variable (g) in
/-- The index of a module along the diagram. -/
noncomputable abbrev index (x : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌) : I :=
  nerveEquiv ((toBase (singleModulesProj k) g).app _ x)

theorem alg_ofVertex_toFamily (x : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌) :
    (SemifreePair.ofVertex ((toFamily (singleModulesProj k) g).app _ x)).alg =
      algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm (index g x))) :=
  (SemifreePair.alg_ofVertex_eq_algebraOf _).trans (congrArg algebraOf
    ((ConcreteCategory.congr_hom (NatTrans.congr_app (toFamily_comp _ g) _) x).trans
      (congrArg (g.app _) (nerveEquiv.symm_apply_apply _).symm)))

/-- The homology in degree zero of a pair over the algebra at an index. -/
noncomputable abbrev objAt {a : I} (X : SemifreePair k)
    (h : X.alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a))) : IndexedModule r :=
  ⟨a, X.ringHomology, D.isoAt h⟩

/-- The homology in degree zero of a map of pairs over the algebras along an arrow. -/
noncomputable abbrev homAt {a b : I} (θ : a ⟶ b) {X Y : SemifreePair k} (f : X ⟶ Y)
    (hX : X.alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a)))
    (hY : Y.alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm b)))
    (hf : (algebraEdge (SemifreePair.algMap f)).edge = g.app (op ⦋1⦌) (ComposableArrows.mk₁ θ)) :
    D.objAt X hX ⟶ D.objAt Y hY :=
  ⟨θ, SemifreePair.ringHomologyMap f, D.isoAt_natural θ _ hX hY hf⟩

/-- The homology of a map of pairs depends on the two arrows alone. -/
theorem mk₁_homAt_congr {a b a' b' : I} {θ : a ⟶ b} {θ' : a' ⟶ b'} {X Y X' Y' : SemifreePair k}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} (hθ : Arrow.mk θ = Arrow.mk θ') (hf : Arrow.mk f = Arrow.mk f')
    (hX : X.alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a)))
    (hY : Y.alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm b)))
    (h : (algebraEdge (SemifreePair.algMap f)).edge = g.app (op ⦋1⦌) (ComposableArrows.mk₁ θ))
    (hX' : X'.alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a')))
    (hY' : Y'.alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm b')))
    (h' : (algebraEdge (SemifreePair.algMap f')).edge = g.app (op ⦋1⦌) (ComposableArrows.mk₁ θ')) :
    ComposableArrows.mk₁ (D.homAt θ f hX hY h) =
      ComposableArrows.mk₁ (D.homAt θ' f' hX' hY' h') := by
  obtain rfl : a = a' := congrArg (fun q : Arrow I => q.left) hθ
  obtain rfl : b = b' := congrArg (fun q : Arrow I => q.right) hθ
  obtain rfl : θ = θ' := Arrow.mk_injective _ _ hθ
  obtain rfl : X = X' := congrArg (fun q : Arrow (SemifreePair k) => q.left) hf
  obtain rfl : Y = Y' := congrArg (fun q : Arrow (SemifreePair k) => q.right) hf
  obtain rfl : f = f' := Arrow.mk_injective _ _ hf
  rfl

/-- The homology in degree zero of a module along the diagram. -/
noncomputable abbrev homologyObj (x : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌) :
    IndexedModule r :=
  D.objAt _ (alg_ofVertex_toFamily x)

/-- The edge of algebras below an edge of modules along the diagram. -/
theorem algebraEdge_edgeMap_toFamily
    {x y : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌} (e : Edge x y) :
    (algebraEdge (SemifreePair.algMap
        (SemifreePair.edgeMap (e.map (toFamily (singleModulesProj k) g))))).edge =
      g.app (op ⦋1⦌)
        (ComposableArrows.mk₁ (nerve.homEquiv (e.map (toBase (singleModulesProj k) g)))) := by
  refine (SemifreePair.algebraEdge_edgeMap _).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (toFamily_comp _ g) _) e.edge).trans
    (congrArg (g.app _) ?_)
  change (e.map (toBase (singleModulesProj k) g)).edge = _
  exact ((nerve.mk₁_homEquiv_apply (C := I) _).trans (ComposableArrows.mk₁_hom _)).symm

/-- The homology in degree zero of an edge of modules along the diagram. -/
noncomputable def homologyHom {x y : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌}
    (e : Edge x y) : D.homologyObj x ⟶ D.homologyObj y :=
  D.homAt (nerve.homEquiv (e.map (toBase (singleModulesProj k) g)))
    (SemifreePair.edgeMap (e.map (toFamily (singleModulesProj k) g)))
    (alg_ofVertex_toFamily x) (alg_ofVertex_toFamily y) (algebraEdge_edgeMap_toFamily e)

/-- The homology of an edge is that of any map of pairs and arrow with its two images. -/
theorem mk₁_homologyHom {x y : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌}
    (e : Edge x y) {a b : I} (θ : a ⟶ b)
    (hθ : (toBase (singleModulesProj k) g).app _ e.edge = ComposableArrows.mk₁ θ)
    {X Y : SemifreePair k} (f : X ⟶ Y)
    (hf : SemifreePair.edge f = ((toFamily (singleModulesProj k) g).app _ e.edge).1)
    (hX : X.alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm a)))
    (hY : Y.alg = algebraOf (g.app (op ⦋0⦌) (nerveEquiv.symm b)))
    (h : (algebraEdge (SemifreePair.algMap f)).edge = g.app (op ⦋1⦌) (ComposableArrows.mk₁ θ)) :
    ComposableArrows.mk₁ (D.homologyHom e) = ComposableArrows.mk₁ (D.homAt θ f hX hY h) :=
  D.mk₁_homAt_congr (ComposableArrows.arrowEquiv.symm.injective
      (((nerve.mk₁_homEquiv_apply (C := I) (e.map (toBase (singleModulesProj k) g))).trans
        (ComposableArrows.mk₁_hom _)).trans hθ))
    (SemifreePair.arrowMk_edgeMap (e.map (toFamily (singleModulesProj k) g)) f hf)
    (alg_ofVertex_toFamily x) (alg_ofVertex_toFamily y) (algebraEdge_edgeMap_toFamily e) hX hY h

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- The homology of an identity edge is the identity. -/
theorem homologyHom_id (x : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌) :
    D.homologyHom (Edge.id x) = 𝟙 _ := by
  have hb : ∀ {v : (nerve I) _⦋0⦌} (e : Edge v v), e.edge = (nerve I).σ 0 v →
      nerve.homEquiv e = 𝟙 (nerveEquiv v) := fun {v} e he => by
    obtain rfl : e = Edge.id v := Edge.ext he
    exact nerve.homEquiv_id v
  have hv : ∀ {v : (singleModules k : SSet.{u + 1}) _⦋0⦌} (e : Edge v v),
      e.edge = (singleModules k : SSet.{u + 1}).σ 0 v →
      SemifreePair.ringHomologyMap (SemifreePair.edgeMap e) = 𝟙 _ := fun {v} e he => by
    obtain rfl : e = Edge.id v := Edge.ext he
    exact SemifreePair.ringHomologyMap_edgeMap_id v
  refine IndexedModule.hom_ext
    (hb _ (σ_naturality_apply (toBase (singleModulesProj k) g) 0 x)) fun m => ?_
  exact congrArg (fun q : RingModule.Hom _ _ => q.map m)
    (hv _ (σ_naturality_apply (toFamily (singleModulesProj k) g) 0 x))

/-- The homology of edges composes along two-simplices. -/
theorem homologyHom_comp {x y z : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌}
    {e₀₁ : Edge x y} {e₁₂ : Edge y z} {e₀₂ : Edge x z} (h : Edge.CompStruct e₀₁ e₁₂ e₀₂) :
    D.homologyHom e₀₁ ≫ D.homologyHom e₁₂ = D.homologyHom e₀₂ :=
  IndexedModule.hom_ext (nerve.homEquiv_comp (h.map _)) fun m =>
    congrArg (fun q : RingModule.Hom _ _ => q.map m)
      (ringHomologyMap_edgeMap_comp (h.map (toFamily (singleModulesProj k) g)))

/-- Homology in degree zero, on the homotopy category of the modules along the diagram. -/
noncomputable def homologyFunctor :
    ((truncation 2).obj
      (family (singleModulesProj k) g : SSet.{u + 1})).HomotopyCategory ⥤ IndexedModule r :=
  Truncated.HomotopyCategory.lift D.homologyObj (fun e => D.homologyHom (Edge.ofTruncated e))
    (fun x => D.homologyHom_id x)
    (fun h => D.homologyHom_comp (Edge.CompStruct.ofTruncated h))

/-- **The modules along the diagram map to the indexed modules by homology in degree zero.** -/
theorem exists_homologyMap :
    ∃ Θ : (family (singleModulesProj k) g : SSet.{u + 1}) ⟶ nerve (IndexedModule r),
      Θ ≫ nerveMap (IndexedModule.proj r) = toBase (singleModulesProj k) g ∧
      (∀ x, Θ.app _ x = nerveEquiv.symm (D.homologyObj x)) ∧
      ∀ {x y : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌} (e : Edge x y),
        Θ.app _ e.edge = ComposableArrows.mk₁ (D.homologyHom e) := by
  obtain ⟨η, hη⟩ :=
    exists_toNerve_homotopyCategory (family (singleModulesProj k) g : SSet.{u + 1})
  have hedge : ∀ {x y : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌} (e : Edge x y),
      (η ≫ nerveMap D.homologyFunctor).app _ e.edge =
        ComposableArrows.mk₁ (D.homologyHom e) := fun {x y} e => by
    have h : η.app _ e.edge = ComposableArrows.mk₁
        (Truncated.HomotopyCategory.homMk e.toTruncated) :=
      ((nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)).symm.trans
        (congrArg (fun q : Arrow _ => ComposableArrows.mk₁ q.hom) (hη e))
    rw [NatTrans.comp_app_apply, h, nerveMap_app_mk₁]
    refine congrArg ComposableArrows.mk₁ ?_
    exact Category.id_comp _
  refine ⟨η ≫ nerveMap D.homologyFunctor, nerve_hom_ext_of_edges fun z => ?_, fun x => ?_, hedge⟩
  · rw [NatTrans.comp_app_apply,
      show (η ≫ nerveMap D.homologyFunctor).app _ z = _ from hedge (Edge.mk' z), nerveMap_app_mk₁]
    exact (nerve.mk₁_homEquiv_apply _).trans (ComposableArrows.mk₁_hom _)
  · have h := hedge (Edge.id x)
    have e : (η ≫ nerveMap D.homologyFunctor).app _ x =
        (nerve (IndexedModule r)).δ 1 ((η ≫ nerveMap D.homologyFunctor).app _ (Edge.id x).edge) :=
      ((congrArg _ (Edge.id x).src_eq.symm)).trans (δ_naturality_apply _ 1 _)
    rw [e, h]
    exact ComposableArrows.ext₀ rfl

end DiagramRings

end DerivedGeometry
