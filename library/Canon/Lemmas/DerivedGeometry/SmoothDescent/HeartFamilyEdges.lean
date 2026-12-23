import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilySegal
import Canon.Lemmas.DerivedGeometry.EtaleLift.FlatComposition
import Canon.Lemmas.DerivedGeometry.FlatDescent.CellHomology
import Canon.Lemmas.DerivedGeometry.FlatDescent.RestrictionEquivalence
import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartFibre
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.ChartLocality
import Canon.Lemmas.InfinityCat.LinearAdjoint.ActionSpan
import Canon.Lemmas.InfinityCat.MarkedDescent.SliceTransport

/-!
# Modules generated at the roots of a diagram

A diagram of algebras has flat roots when every index receives an arrow from a root and all
arrows out of roots are flat.  The modules pushed forward from discrete modules at roots are
discrete, and along coCartesian edges between them homology in degree zero exhibits base changes.

## Main definitions and results

* `DerivedGeometry.FlatRoots g Roots`; `DerivedGeometry.rootModules g Roots` and
  `DerivedGeometry.rootIndexedModules r Roots`.
* `DerivedGeometry.FlatRoots.isBaseChange_homologyHom`: coCartesian edges exhibit base changes.
-/

universe u

open CategoryTheory Opposite Simplicial SSet InfinityCat

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {I : Type (u + 1)} [SmallCategory I]

namespace IndexedModule

variable {r : I ⥤ CommAlgCat.{u} k} {x y z : IndexedModule r}

/-- An arrow that exhibits a base change. -/
def IsBaseChange (f : x ⟶ y) : Prop :=
  f.map.semilinear.IsSemilinearBaseChange

theorem IsBaseChange.comp {f : x ⟶ y} {g : y ⟶ z} (hf : IsBaseChange f) (hg : IsBaseChange g) :
    IsBaseChange (f ≫ g) := by
  have : RingHomCompTriple f.map.ring.hom.toRingHom g.map.ring.hom.toRingHom
      (f ≫ g).map.ring.hom.toRingHom := ⟨rfl⟩
  exact (LinearMap.IsSemilinearBaseChange.comp
    (χ := (f ≫ g).map.ring.hom.toRingHom) hf hg).congr rfl fun _ => rfl

theorem IsBaseChange.of_comp {f : x ⟶ y} {g : y ⟶ z} (hf : IsBaseChange f)
    (hfg : IsBaseChange (f ≫ g)) : IsBaseChange g := by
  have : RingHomCompTriple f.map.ring.hom.toRingHom g.map.ring.hom.toRingHom
      (f ≫ g).map.ring.hom.toRingHom := ⟨rfl⟩
  exact LinearMap.IsSemilinearBaseChange.of_comp (χ := (f ≫ g).map.ring.hom.toRingHom) hf
    (hfg.congr rfl fun _ => rfl)

theorem isBaseChange_of_iso (e : x ≅ y) : IsBaseChange e.hom := by
  let er : x.value.ring ≅ y.value.ring :=
    ⟨e.hom.map.ring, e.inv.map.ring, congrArg (fun q : x ⟶ x => q.map.ring) e.hom_inv_id,
      congrArg (fun q : y ⟶ y => q.map.ring) e.inv_hom_id⟩
  have : IsIso e.hom.map.ring := er.isIso_hom
  exact LinearMap.IsSemilinearBaseChange.of_bijective
    (ConcreteCategory.bijective_of_isIso e.hom.map.ring) (addEquivOfIso e).bijective

/-- Two base changes of one module along one arrow are isomorphic over the identity. -/
theorem exists_iso_of_isBaseChange {x y z : IndexedModule r} {f : x ⟶ y} {g : x ⟶ z}
    (hf : IsBaseChange f) (hg : IsBaseChange g) (h : y.base = z.base)
    (hb : f.base ≫ eqToHom h = g.base) :
    ∃ j : y ≅ z, j.hom.base = eqToHom h ∧ f ≫ j.hom = g := by
  have hf' := isCoCartesianEdge_of_isSemilinearBaseChange _ hf
  have hg' := isCoCartesianEdge_of_isSemilinearBaseChange _ hg
  rw [isCoCartesianEdge_nerveMap_mk₁_iff] at hf' hg'
  obtain ⟨j, ⟨hj, hfj⟩, -⟩ := hf' g (eqToHom h) hb
  obtain ⟨j', ⟨hj', hgj⟩, -⟩ := hg' f (eqToHom h.symm) (by
    change g.base ≫ eqToHom h.symm = f.base
    rw [← hb, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  refine ⟨⟨j, j', ?_, ?_⟩, hj, hfj⟩
  · refine (hf' f (𝟙 y.base) (Category.comp_id f.base)).unique ⟨?_, ?_⟩
      ⟨rfl, Category.comp_id _⟩
    · change j.base ≫ j'.base = 𝟙 y.base
      rw [show j.base = eqToHom h from hj, show j'.base = eqToHom h.symm from hj', eqToHom_trans,
        eqToHom_refl]
    · rw [← Category.assoc, hfj, hgj]
  · refine (hg' g (𝟙 z.base) (Category.comp_id g.base)).unique ⟨?_, ?_⟩
      ⟨rfl, Category.comp_id _⟩
    · change j'.base ≫ j.base = 𝟙 z.base
      rw [show j.base = eqToHom h from hj, show j'.base = eqToHom h.symm from hj', eqToHom_trans,
        eqToHom_refl]
    · rw [← Category.assoc, hgj, hfj]

end IndexedModule

open MappingFamily (family toBase toFamily isPullback_toFamily_toBase)

/-- The roots of a diagram of algebras: every index receives an arrow from one, and the arrows
out of them are flat. -/
structure FlatRoots (g : nerve I ⟶ DGAlgebra k) (Roots : Set I) : Prop where
  exists_arrow : ∀ a, ∃ a₀ ∈ Roots, Nonempty (a₀ ⟶ a)
  isFlatMap : ∀ {a b : I} (θ : a ⟶ b) {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (φ : R.1 ⟶ S.1), a ∈ Roots →
      (algebraEdge φ).edge = g.app (op ⦋1⦌) (ComposableArrows.mk₁ θ) → CommDGAlgCat.IsFlatMap φ

variable (g : nerve I ⟶ DGAlgebra k)

/-- The modules that receive a coCartesian edge from a discrete module at a root. -/
def rootModules (Roots : Set I) :
    Set ((family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌) :=
  {x | ∃ y, DiagramRings.index g y ∈ Roots ∧ IsDiscreteModule y ∧ ∃ e : Edge y x,
    IsCoCartesianEdge (toBase (singleModulesProj k) g) e.edge}

/-- The indexed modules that are a base change of one at a root. -/
def rootIndexedModules (r : I ⥤ CommAlgCat.{u} k) (Roots : Set I) :
    Set ((nerve (IndexedModule r)) _⦋0⦌) :=
  {M | ∃ (N : IndexedModule r) (f : N ⟶ nerveEquiv M),
    N.base ∈ Roots ∧ IndexedModule.IsBaseChange f}

variable [Algebra ℚ k]

/-- The modules along a diagram are cofibred over the indices. -/
theorem isCoCartesianFibration_familyToBase :
    IsCoCartesianFibration (toBase (singleModulesProj k) g) :=
  .of_isPullback (isPullback_toFamily_toBase _ g)
    (.of_isPullback (isPullback_moduleOneProj (k := k))
      (isCoCartesianFamily_moduleFamilyProj k).1)

namespace FlatRoots

variable {g} {r : I ⥤ CommAlgCat.{u} k} {Roots : Set I} (hR : FlatRoots g Roots)
  (D : DiagramRings g r) {x y z : (family (singleModulesProj k) g : SSet.{u + 1}) _⦋0⦌}

include hR

/-- Along an edge out of a root, coCartesian means base change of homology. -/
theorem isCoCartesianEdge_iff (e : Edge x y) (hx : DiagramRings.index g x ∈ Roots) :
    IsCoCartesianEdge (toBase (singleModulesProj k) g) e.edge ↔
      ∀ n, (DGModule.homologyMapAlong
        (SemifreePair.algMap (SemifreePair.edgeMap (e.map (toFamily (singleModulesProj k) g))))
        (DGModuleOver.Hom.map (SemifreePair.edgeMap (e.map (toFamily (singleModulesProj k) g))))
        n).IsSemilinearBaseChange := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hM := (isCoCartesianFamily_moduleFamilyProj k).1
  have h₁ : IsCoCartesianFibration (singleModulesProj k) :=
    .of_isPullback (isPullback_moduleOneProj (k := k)) hM
  rw [← InfinityCat.Straightening.isCoCartesianEdge_app_iff_of_isPullback h₁
      (isPullback_toFamily_toBase _ g),
    isCoCartesianEdge_singleModules_iff hM,
    ← SemifreePair.isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange _
      (hR.isFlatMap _ _ hx (DiagramRings.algebraEdge_edgeMap_toFamily e)),
    SemifreePair.edge_edgeMap]
  rfl

/-- A coCartesian edge out of a discrete module at a root ends at a discrete one. -/
theorem isDiscreteModule_target (e : Edge x y) (hx : DiagramRings.index g x ∈ Roots)
    (hd : IsDiscreteModule x)
    (he : IsCoCartesianEdge (toBase (singleModulesProj k) g) e.edge) :
    IsDiscreteModule y := fun n hn => by
  have := (DGModule.homologyVanishes_iff_subsingleton n).1 (hd n hn)
  exact (DGModule.homologyVanishes_iff_subsingleton n).2
    ((hR.isCoCartesianEdge_iff e hx).1 he n).subsingleton

/-- A coCartesian edge out of a root has a base change in degree zero. -/
theorem isBaseChange_homologyHom_of_root (e : Edge x y) (hx : DiagramRings.index g x ∈ Roots)
    (he : IsCoCartesianEdge (toBase (singleModulesProj k) g) e.edge) :
    IndexedModule.IsBaseChange (D.homologyHom e) :=
  ((hR.isCoCartesianEdge_iff e hx).1 he 0).congr rfl fun _ => rfl

theorem isDiscreteModule_of_mem (hx : x ∈ rootModules g Roots) : IsDiscreteModule x :=
  let ⟨_, hy, hd, e, he⟩ := hx
  hR.isDiscreteModule_target e hy hd he

omit hR in
/-- Edges of modules along the diagram compose. -/
theorem exists_comp (e : Edge x y) (f : Edge y z) :
    ∃ c : Edge x z, Nonempty (Edge.CompStruct e f c) ∧
      (IsCoCartesianEdge (toBase (singleModulesProj k) g) e.edge →
        IsCoCartesianEdge (toBase (singleModulesProj k) g) f.edge →
          IsCoCartesianEdge (toBase (singleModulesProj k) g) c.edge) := by
  have hp := (isCoCartesianFibration_familyToBase g).1
  obtain ⟨h, ⟨s⟩⟩ := exists_compStruct (E := nerve I) (e.map (toBase (singleModulesProj k) g))
    (f.map (toBase (singleModulesProj k) g))
  obtain ⟨c, -, ⟨t⟩⟩ := exists_compStruct_over e f s
  refine ⟨c, ⟨t⟩, fun he hf => ?_⟩
  rw [← t.d₁]
  exact IsCoCartesianEdge.long_of_triangle hp t.simplex (by rwa [t.d₂]) (by rwa [t.d₀])

omit hR in
/-- The root modules are closed under coCartesian edges. -/
theorem mem_rootModules (e : Edge x y) (hx : x ∈ rootModules g Roots)
    (he : IsCoCartesianEdge (toBase (singleModulesProj k) g) e.edge) :
    y ∈ rootModules g Roots := by
  obtain ⟨w, hw, hd, d, hd'⟩ := hx
  obtain ⟨c, -, hc⟩ := exists_comp d e
  exact ⟨w, hw, hd, c, hc hd' he⟩

/-- **Along a coCartesian edge of root modules homology in degree zero is a base change.** -/
theorem isBaseChange_homologyHom (e : Edge x y) (hx : x ∈ rootModules g Roots)
    (he : IsCoCartesianEdge (toBase (singleModulesProj k) g) e.edge) :
    IndexedModule.IsBaseChange (D.homologyHom e) := by
  obtain ⟨w, hw, -, d, hd'⟩ := hx
  obtain ⟨c, ⟨t⟩, hc⟩ := exists_comp d e
  refine (hR.isBaseChange_homologyHom_of_root D d hw hd').of_comp ?_
  rw [D.homologyHom_comp t]
  exact hR.isBaseChange_homologyHom_of_root D c hw (hc hd' he)

end FlatRoots

omit [Algebra ℚ k] in
/-- The indexed root modules are closed under coCartesian arrows. -/
theorem isPushforwardClosed_rootIndexedModules (r : I ⥤ CommAlgCat.{u} k) (Roots : Set I) :
    IsPushforwardClosed (nerveMap (IndexedModule.proj r)) (rootIndexedModules r Roots) := by
  intro e he hM
  obtain ⟨M, M', f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨N, h, hN, hh⟩ := hM
  exact ⟨N, h ≫ f, hN, hh.comp ((IndexedModule.isCoCartesianEdge_iff f).1 he)⟩

end DerivedGeometry
