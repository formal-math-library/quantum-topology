import Canon.Lemmas.DerivedGeometry.ModuleDescentUnits

/-!
# Maps of base changes

For `c = g ∘ f` the base change of a module along `f` maps to that along `c`.  The isomorphisms of a
descent datum at the ends of a map of points correspond under these maps.

## Main definitions and results

* `DerivedGeometry.DescentPullback.baseMap h M`: the map, linear over `g`.
* `DerivedGeometry.DescentPullback.iso_oneTmul_of_overEdges`: the isomorphisms along a map of
  points.
* `DerivedGeometry.ModuleDescentDatum.isoMk`: isomorphisms of descent data.
-/

universe u

open CategoryTheory SSet Simplicial

namespace DerivedGeometry

namespace DescentPullback

variable {R S T T' : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing T'] {f : R →+* S}
  {g : S →+* T} {c : R →+* T} {M : ModuleCat.{u} R}

/-- The map of base changes as a semilinear map. -/
noncomputable def baseMap (h : c = g.comp f) (M : ModuleCat.{u} R) :
    ((ModuleCat.extendScalars.{u, u, u} f).obj M : ModuleCat.{u} S) →ₛₗ[g]
      ((ModuleCat.extendScalars.{u, u, u} c).obj M : ModuleCat.{u} T) where
  toFun := extendScalarsMap h M
  map_add' := map_add (extendScalarsMap h M).hom
  map_smul' s a := map_smul (extendScalarsMap h M).hom s a

theorem baseMap_oneTmul (h : c = g.comp f) (M : ModuleCat.{u} R) (m : M) :
    baseMap h M (ModuleCat.oneTmul f M m) = ModuleCat.oneTmul c M m :=
  extendScalarsMap_one_tmul h M m

/-- Maps of base changes compose. -/
theorem baseMap_baseMap {e : T →+* T'} {d : R →+* T'} (h : c = g.comp f) (he : d = e.comp c)
    (h' : d = (e.comp g).comp f) (M : ModuleCat.{u} R)
    (a : (ModuleCat.extendScalars.{u, u, u} f).obj M) :
    baseMap he M (baseMap h M a) = baseMap h' M a :=
  LinearMap.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul f M).hom_ext
    (g := (baseMap he M).compAlong (baseMap h M) rfl) (g' := baseMap h' M) fun m => by
      rw [LinearMap.compAlong_apply, baseMap_oneTmul, baseMap_oneTmul, baseMap_oneTmul]) a

theorem baseMap_congr {g' : S →+* T} (hg : g = g') (h : c = g.comp f) (h' : c = g'.comp f)
    (M : ModuleCat.{u} R) (a : (ModuleCat.extendScalars.{u, u, u} f).obj M) :
    baseMap h M a = baseMap h' M a := by
  subst hg
  rfl

/-- A map of modules commutes with the maps of base changes. -/
theorem baseMap_map (h : c = g.comp f) {M' : ModuleCat.{u} R} (t : M ⟶ M')
    (a : (ModuleCat.extendScalars.{u, u, u} f).obj M) :
    baseMap h M' ((ModuleCat.extendScalars f).map t a) =
      (ModuleCat.extendScalars c).map t (baseMap h M a) :=
  LinearMap.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul f M).hom_ext
    (g := (baseMap h M').compAlong ((ModuleCat.extendScalars f).map t).hom
      (RingHom.comp_id g).symm)
    (g' := ((ModuleCat.extendScalars c).map t).hom.compAlong (baseMap h M)
      (RingHom.id_comp g).symm) fun m => by
      rw [LinearMap.compAlong_apply, LinearMap.compAlong_apply, baseMap_oneTmul]
      exact baseMap_oneTmul h M' (t m)) a

/-- Base change along the identity of the ring changes nothing. -/
theorem baseMap_self (h : f = (RingHom.id S).comp f) (M : ModuleCat.{u} R)
    (a : (ModuleCat.extendScalars.{u, u, u} f).obj M) : baseMap h M a = a :=
  LinearMap.congr_fun ((ModuleCat.isSemilinearBaseChange_oneTmul f M).hom_ext
    (g := baseMap h M) (g' := LinearMap.id) fun m => baseMap_oneTmul h M m) a

end DescentPullback

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {q : Y ⟶ B} {ι : Type (u + 1)} {v : ι → Y _⦋0⦌} [Fact (leftFibrations q)]

/-- Along edges of two points of a datum over one edge, the isomorphism at the ends is the image
of that at the starts. -/
theorem DescentPullback.iso_oneTmul_of_overEdges (D : ModuleDescentDatum π q v) {i j : ι}
    {z₀ z : Y _⦋0⦌} (x₀ : PointOver v i z₀) (y₀ : PointOver v j z₀)
    (x : PointOver v i z) (y : PointOver v j z)
    (ω₁ : SSet.Edge x₀.1 x.1) (ω₂ : SSet.Edge y₀.1 y.1) (E : SSet.Edge z₀ z)
    (h₁ : (ω₁.map (atlasMap v i)).edge = E.edge)
    (h₂ : (ω₂.map (atlasMap v j)).edge = E.edge) (m : D.obj i) :
    (D.iso i j z x y).hom (ModuleCat.oneTmul (projectionMap π q v x) (D.obj i) m) =
      baseMap (projectionMap_comp π q v ω₂ E h₂) (D.obj j)
        ((D.iso i j z₀ x₀ y₀).hom
          (ModuleCat.oneTmul (projectionMap π q v x₀) (D.obj i) m)) := by
  let w : (overlap v i j : SSet.{u + 1}) _⦋0⦌ := ⟨(z₀, x₀.1, y₀.1), x₀.2, y₀.2⟩
  let w' : (overlap v i j : SSet.{u + 1}) _⦋0⦌ := ⟨(z, x.1, y.1), x.2, y.2⟩
  let e : SSet.Edge w w' := SSet.Edge.mk ⟨(E.edge, ω₁.edge, ω₂.edge), h₁, h₂⟩
    (Subtype.ext (Prod.ext E.src_eq (Prod.ext ω₁.src_eq ω₂.src_eq)))
    (Subtype.ext (Prod.ext E.tgt_eq (Prod.ext ω₁.tgt_eq ω₂.tgt_eq)))
  exact (congrArg (D.glue i j w').hom (baseMap_oneTmul (overlap.projectionMap_fst π q e)
    (D.obj i) m).symm).trans (ConcreteCategory.congr_hom (D.natural i j w w' e) _).symm

/-- Isomorphisms of the modules that commute with the gluing give one of descent data. -/
def ModuleDescentDatum.isoMk {D D' : ModuleDescentDatum π q v} (a : ∀ i, D.obj i ≅ D'.obj i)
    (h : ∀ i j (w : (overlap v i j : SSet.{u + 1}) _⦋0⦌),
      (ModuleCat.extendScalars (projectionMap π q v (overlap.fst w))).map (a i).hom ≫
        (D'.glue i j w).hom = (D.glue i j w).hom ≫
          (ModuleCat.extendScalars (projectionMap π q v (overlap.snd w))).map (a j).hom) :
    D ≅ D' where
  hom := ⟨fun i => (a i).hom, h⟩
  inv := ⟨fun i => (a i).inv, fun i j w => by
    rw [← Functor.mapIso_inv, ← Functor.mapIso_inv, Iso.inv_comp_eq, ← Category.assoc,
      Iso.eq_comp_inv]
    exact (h i j w).symm⟩
  hom_inv_id := ModuleDescentDatum.Hom.ext (funext fun i => (a i).hom_inv_id)
  inv_hom_id := ModuleDescentDatum.Hom.ext (funext fun i => (a i).inv_hom_id)

end DerivedGeometry
