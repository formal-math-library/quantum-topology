import Canon.Lemmas.DerivedGeometry.ModuleDescentBaseChange
import Canon.Lemmas.DerivedGeometry.ModuleDescentUnits

/-!
# Descent data of modules over the ground ring

The pullbacks of a module over the ground ring to the members of an atlas, with the canonical
isomorphisms on the overlaps, form a descent datum.

## Main definitions and results

* `DerivedGeometry.groundDatum π q v M`: the datum, with `groundDatum_glue`.
* `DerivedGeometry.groundFunctor π q v`: the functor `M ↦ groundDatum π q v M`.
-/

universe u

open CategoryTheory SSet Simplicial

noncomputable section

namespace DerivedGeometry

/-- Base change in two steps on the elements of the module. -/
theorem baseChangeIso_oneTmul {R S T : Type u} [CommRing R] [CommRing S] [CommRing T] {f : R →+* S}
    {g : S →+* T} {c : R →+* T} (h : c = g.comp f) (M : ModuleCat.{u} R) (m : M) :
    (baseChangeIso h M).hom (ModuleCat.oneTmul g _ (ModuleCat.oneTmul f M m)) =
      ModuleCat.oneTmul c M m := by
  subst h
  exact (congrArg _ (ModuleCat.extendScalarsComp_hom_app_one_tmul f g M m).symm).trans
    (ConcreteCategory.congr_hom ((ModuleCat.extendScalarsComp f g).hom_inv_id_app M) _)

variable {k : Type u} [CommRing k] {B Y : SSet.{u + 1}} (π : B ⟶ nerve (CommAlgCat.{u} k))
  (q : Y ⟶ B) {ι : Type (u + 1)} (v : ι → Y _⦋0⦌)

/-- The maps of rings of the points of the members are maps of algebras. -/
theorem algebraMap_eq_comp_projectionMap {i : ι} {z : Y _⦋0⦌} (x : PointOver v i z) :
    algebraMap k (pointRing π q z) = (projectionMap π q v x).comp (algebraMap k _) :=
  RingHom.ext fun r => (AlgHom.commutes (CommAlgCat.Hom.hom (pointMap π q _)) r).symm

variable [Fact (leftFibrations q)]

/-- The pullbacks of a module over the ground ring, with the canonical isomorphisms. -/
def groundDatum (M : ModuleCat.{u} k) : ModuleDescentDatum π q v where
  obj i := (ModuleCat.extendScalars (algebraMap k (pointRing π q (v i)))).obj M
  glue i j w := baseChangeIso (algebraMap_eq_comp_projectionMap π q v (overlap.fst w)) M ≪≫
    (baseChangeIso (algebraMap_eq_comp_projectionMap π q v (overlap.snd w)) M).symm
  natural i j w w' e := by
    have hg : algebraMap k (pointRing π q w'.1.1) =
        (pointMap π q (overlap.edge e)).hom.toRingHom.comp (algebraMap k _) :=
      RingHom.ext fun r => (AlgHom.commutes (CommAlgCat.Hom.hom (pointMap π q _)) r).symm
    have h₀ := baseChangeIso_natural (algebraMap_eq_comp_projectionMap π q v (overlap.fst w))
      (algebraMap_eq_comp_projectionMap π q v (overlap.fst w'))
      (overlap.projectionMap_fst π q e) hg M
    have h₁ := baseChangeIso_natural (algebraMap_eq_comp_projectionMap π q v (overlap.snd w))
      (algebraMap_eq_comp_projectionMap π q v (overlap.snd w'))
      (overlap.projectionMap_snd π q e) hg M
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
    rw [← reassoc_of% h₀]
    congr 1
    rw [Iso.inv_comp_eq, reassoc_of% h₁, ← Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  cocycle i j l w := by
    have h {X X₁ X₂ X₃ : ModuleCat.{u} (pointRing π q w.1.1)} (a : X₁ ≅ X) (b : X₂ ≅ X)
        (c : X₃ ≅ X) : (a ≪≫ c.symm).hom = (a ≪≫ b.symm).hom ≫ (b ≪≫ c.symm).hom := by simp
    exact h _ (baseChangeIso (algebraMap_eq_comp_projectionMap π q v
      (overlap.snd (tripleOverlap.p₁₂ w))) M) _

/-- The isomorphisms fix the elements of the module. -/
theorem groundDatum_glue (M : ModuleCat.{u} k) {i j : ι}
    (w : (overlap v i j : SSet.{u + 1}) _⦋0⦌) (m : M) :
    ((groundDatum π q v M).glue i j w).hom (ModuleCat.oneTmul (projectionMap π q v (overlap.fst w))
        _ (ModuleCat.oneTmul (algebraMap k (pointRing π q (v i))) M m)) =
      ModuleCat.oneTmul (projectionMap π q v (overlap.snd w))
        _ (ModuleCat.oneTmul (algebraMap k (pointRing π q (v j))) M m) := by
  have e := baseChangeIso_oneTmul (algebraMap_eq_comp_projectionMap π q v (overlap.snd w)) M m
  refine (congrArg _ (baseChangeIso_oneTmul
    (algebraMap_eq_comp_projectionMap π q v (overlap.fst w)) M m)).trans ?_
  exact (congrArg _ e.symm).trans (ConcreteCategory.congr_hom (baseChangeIso _ M).hom_inv_id _)

/-- The functor of the pullbacks of modules over the ground ring. -/
def groundFunctor : ModuleCat.{u} k ⥤ ModuleDescentDatum π q v where
  obj := groundDatum π q v
  map {M M'} t :=
    { hom := fun i => (ModuleCat.extendScalars (algebraMap k (pointRing π q (v i)))).map t
      comm := fun i j w => by
        refine ModuleCat.hom_ext (((ModuleCat.isSemilinearBaseChange_oneTmul
          (projectionMap π q v (overlap.fst w)) _).compAlong
            (ModuleCat.isSemilinearBaseChange_oneTmul (algebraMap k _) M) rfl).hom_ext fun m => ?_)
        have h {l : ι} (f : pointRing π q (v l) →+* pointRing π q w.1.1) (m : M) :
            (ModuleCat.extendScalars f).map ((ModuleCat.extendScalars (algebraMap k _)).map t)
                (ModuleCat.oneTmul f _ (ModuleCat.oneTmul (algebraMap k _) M m)) =
              ModuleCat.oneTmul f _ (ModuleCat.oneTmul (algebraMap k _) M' (t m)) :=
          (ModuleCat.ExtendScalars.map_tmul f _ 1 _).trans
            (congrArg (ModuleCat.oneTmul f _) (ModuleCat.ExtendScalars.map_tmul _ t 1 m))
        refine (congrArg ((groundDatum π q v M').glue i j w).hom (h _ m)).trans ?_
        refine (groundDatum_glue π q v M' w (t m)).trans ((h _ m).symm.trans ?_)
        exact congrArg _ (groundDatum_glue π q v M w m).symm }
  map_id M := ModuleDescentDatum.Hom.ext (funext fun i =>
    (ModuleCat.extendScalars (algebraMap k (pointRing π q (v i)))).map_id M)
  map_comp f g := ModuleDescentDatum.Hom.ext (funext fun i =>
    (ModuleCat.extendScalars (algebraMap k (pointRing π q (v i)))).map_comp f g)

end DerivedGeometry
