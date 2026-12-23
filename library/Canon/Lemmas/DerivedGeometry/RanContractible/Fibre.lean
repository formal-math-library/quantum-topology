import Canon.Lemmas.DerivedGeometry.RanContractible.Points
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Module.Shrink

/-!
# Restriction to the fibres of the two projections

The restriction to the fibre over `(A, s)` of a pullback from the second factor is its image under
`W → A ⊗ W`; that of a pullback from the first factor vanishes in positive degree; restrictions to
fibres are natural in the point.

## Main results

* `DerivedGeometry.RanContractible.fibre_pullback_snd`
* `DerivedGeometry.RanContractible.fibre_pullback_fst`
* `DerivedGeometry.RanContractible.fibre_naturality`
-/

universe u

open CategoryTheory Limits Opposite TensorProduct Abelian

noncomputable section

namespace DerivedGeometry.RanContractible

variable {k : Type u} [CommRing k]

attribute [local instance 2000] Functor.hasLimits_moduleCat_succ

variable {G : Algebras k ⥤ Type u}

/-- On the fibre over `a` a pullback from the second factor is its image under `W → A ⊗ W`. -/
theorem fibre_pullback_snd (a : Points G) {W : ModuleCat.{u + 1} k} {n : ℕ}
    (z : Cohomology G W n) :
    fibre a (pullback (pairs.snd G) z) = (cohomologyFunctor G n).map (unit a.1 W) z := by
  let F := adjoinPoint a ⋙ CategoryOfElements.map (pairs.snd G)
  let θ : 𝟭 (Points G ⥤ ModuleCat.{u + 1} k) ⟶
      (Functor.whiskeringLeft (Points G) (Points G) (ModuleCat.{u + 1} k)).obj F :=
    (Functor.whiskeringLeft (Points G) (Points G) (ModuleCat.{u + 1} k)).map (adjoinInr a)
  have hone : θ.app (one G) = 𝟙 _ := rfl
  have hW : θ.app ((sections G).obj W) ≫ (fibreIso a W).hom =
      (sections G).map (unit a.1 W) := by
    apply NatTrans.ext
    funext y
    refine ModuleCat.hom_ext (TensorProduct.ext' fun b w => ?_)
    rfl
  have h := Ext.mapExactFunctor_natTrans θ z
  rw [Ext.mapExactFunctor_id, hone, Ext.mk₀_id_comp] at h
  change ((z.mapExactFunctor (restrict (pairs.snd G))).mapExactFunctor (restrictFibre a)).comp
    (Ext.mk₀ (fibreIso a W).hom) (add_zero n) = _
  rw [← Ext.mapExactFunctor_comp_functor]
  refine (congrArg (fun e : Ext _ _ n => e.comp (Ext.mk₀ (fibreIso a W).hom) (add_zero n))
    h.symm).trans ?_
  refine (Ext.comp_assoc_of_second_deg_zero _ _ _ (add_zero n)).trans ?_
  refine (congrArg (fun f => z.comp f (add_zero n)) (Ext.mk₀_comp_mk₀ _ _)).trans ?_
  exact congrArg (fun f => z.comp (Ext.mk₀ f) (add_zero n)) hW

/-- On the fibre over `a` a pullback from the first factor vanishes in positive degree. -/
theorem fibre_pullback_fst (a : Points G) {W : ModuleCat.{u + 1} k} {n : ℕ}
    (z : Cohomology G W (n + 1)) : fibre a (pullback (pairs.fst G) z) = 0 := by
  let F := adjoinPoint a ⋙ CategoryOfElements.map (pairs.fst G)
  let ev := (evaluation (Points G) (ModuleCat.{u + 1} k)).obj a
  let θ : ev ⋙ Functor.const (Points G) ⟶
      (Functor.whiskeringLeft (Points G) (Points G) (ModuleCat.{u + 1} k)).obj F :=
    { app := fun X =>
        { app := fun y => X.map ((adjoinInl a).app y)
          naturality := fun y y' g => by
            change 𝟙 (X.obj a) ≫ X.map ((adjoinInl a).app y') =
              X.map ((adjoinInl a).app y) ≫ X.map (F.map g)
            rw [Category.id_comp, ← X.map_comp]
            exact congrArg X.map ((Category.id_comp _).symm.trans ((adjoinInl a).naturality g)) }
      naturality := fun X Y φ => by
        apply NatTrans.ext
        funext y
        exact (φ.naturality ((adjoinInl a).app y)).symm }
  have hone : θ.app (one G) = 𝟙 _ := rfl
  have : (Functor.const (Points G) : ModuleCat.{u + 1} k ⥤ _).Additive :=
    { map_add := by intros; rfl }
  have : Projective (ev.obj (one G)) :=
    (IsProjective.iff_projective (ULift.{u + 1} k)).1 (Module.Projective.of_equiv
      ULift.moduleEquiv.symm)
  have : EnoughProjectives (ModuleCat.{u + 1} k) := inferInstance
  have : HasExt.{u + 1} (ModuleCat.{u + 1} k) := hasExt_of_enoughProjectives _
  have hz : z.mapExactFunctor (ev ⋙ Functor.const (Points G)) = 0 := by
    rw [Ext.mapExactFunctor_comp_functor, Ext.eq_zero_of_projective (z.mapExactFunctor ev),
      Ext.mapExactFunctor_zero]
  have h := Ext.mapExactFunctor_natTrans θ z
  rw [hz, hone, Ext.zero_comp, Ext.mk₀_id_comp] at h
  change ((z.mapExactFunctor (restrict (pairs.fst G))).mapExactFunctor (restrictFibre a)).comp
    (Ext.mk₀ (fibreIso a W).hom) (add_zero _) = 0
  rw [← Ext.mapExactFunctor_comp_functor]
  refine (congrArg (fun e : Ext _ _ (n + 1) => e.comp (Ext.mk₀ (fibreIso a W).hom) (add_zero _))
    h.symm).trans ?_
  exact Ext.zero_comp _ _ _ _ _

theorem map_map_apply {A B C : Algebras k} (f : A ⟶ B) (g : B ⟶ C) (s : G.obj A) :
    G.map g (G.map f s) = G.map (f ≫ g) s :=
  congr($((G.map_comp f g).symm) s)

/-- The transformation of adjoining functors given by a map of points. -/
def adjoinPointMap {a a' : Points G} (f : a ⟶ a') : adjoinPoint a ⟶ adjoinPoint a' where
  app y := ⟨tensorMap f.1 (𝟙 y.1), by
    refine Prod.ext ?_ ?_
    · change G.map (tensorMap f.1 (𝟙 y.1)) (G.map (tensorInl a.1 y.1) a.2) =
        G.map (tensorInl a'.1 y.1) a'.2
      exact (map_map_apply _ _ _).trans ((congr(G.map $(tensorInl_map f.1 (𝟙 y.1)) a.2)).trans
        ((map_map_apply _ _ _).symm.trans (congrArg _ f.2)))
    · change G.map (tensorMap f.1 (𝟙 y.1)) (G.map (tensorInr a.1 y.1) y.2) =
        G.map (tensorInr a'.1 y.1) y.2
      exact (map_map_apply _ _ _).trans (congr(G.map
        $((tensorInr_map f.1 (𝟙 y.1)).trans (Category.id_comp _)) y.2))⟩
  naturality y y' g := by
    apply CategoryOfElements.ext
    change tensorMap (𝟙 a.1) g.1 ≫ tensorMap f.1 (𝟙 y'.1) =
      tensorMap f.1 (𝟙 y.1) ≫ tensorMap (𝟙 a'.1) g.1
    rw [← tensorMap_comp, ← tensorMap_comp, Category.id_comp, Category.comp_id, Category.id_comp,
      Category.comp_id]

/-- The restrictions to fibres of a class are natural in the point. -/
theorem fibre_naturality {a a' : Points G} (f : a ⟶ a') {W : ModuleCat.{u + 1} k} {n : ℕ}
    (x : Cohomology (pairs G) W n) :
    (cohomologyFunctor G n).map ((coeff.obj W).map f.1) (fibre a x) = fibre a' x := by
  let θ : restrictFibre a ⟶ restrictFibre (G := G) a' :=
    (Functor.whiskeringLeft (Points G) (Points (pairs G)) (ModuleCat.{u + 1} k)).map
      (adjoinPointMap f)
  have hone : θ.app (one (pairs G)) = 𝟙 _ := rfl
  have hW : θ.app ((sections (pairs G)).obj W) ≫ (fibreIso a' W).hom =
      (fibreIso a W).hom ≫ (sections G).map ((coeff.obj W).map f.1) := by
    apply NatTrans.ext
    funext y
    refine ModuleCat.hom_ext (TensorProduct.ext (TensorProduct.ext ?_))
    ext x b w
    rfl
  have h := Ext.mapExactFunctor_natTrans θ x
  rw [hone, Ext.mk₀_id_comp] at h
  change ((x.mapExactFunctor (restrictFibre a)).comp (Ext.mk₀ (fibreIso a W).hom) (add_zero n)).comp
      (Ext.mk₀ ((sections G).map ((coeff.obj W).map f.1))) (add_zero n) =
    (x.mapExactFunctor (restrictFibre a')).comp (Ext.mk₀ (fibreIso a' W).hom) (add_zero n)
  rw [Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, ← hW, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc_of_second_deg_zero]
  exact congrArg (fun e : Ext _ _ n => e.comp (Ext.mk₀ (fibreIso a' W).hom) (add_zero n)) h

end DerivedGeometry.RanContractible
