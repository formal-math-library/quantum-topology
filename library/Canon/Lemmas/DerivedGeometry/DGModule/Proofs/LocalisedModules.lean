import Canon.DerivedGeometry.DG.ModuleFamily.Proofs.DiscreteAlgebra
import Canon.Lemmas.DerivedGeometry.DGModule.BarReplacement.Linear
import Canon.Lemmas.DerivedGeometry.DGModule.NerveClasses
import Canon.Lemmas.DerivedGeometry.DGModule.PairEdges

/-!
# Modules over a semifree algebra are dg modules up to quasi-isomorphism

Over a field of characteristic zero the infinity-category of modules over a semifree algebra is the
category of all dg modules over it, with the quasi-isomorphisms inverted.  A dg module goes to its
semifree resolutions.

## Main results

* `DerivedGeometry.exists_isLocalizationAt_moduleCategory`.
-/

universe v u

open CategoryTheory Simplicial SSet InfinityCat CobordismGeneral.Localisation

/-- A localisation of the nerve of `B` at `S` is one of the nerve of `A` at `T`, if `A` and `B` have
functors in both directions that respect the classes, with natural transformations in the classes
from the composites to the identities. -/
theorem InfinityCat.isLocalizationAt_nerveMap_comp_of_replacement {A B : Type u} [Category.{v} A]
    [Category.{v} B] {D : SSet.{max u v}} [Quasicategory D] {S : MorphismProperty B}
    {T : MorphismProperty A} {loc : nerve B ⟶ D} (hloc : IsLocalizationAt (nerveEdges S) loc)
    (r : A ⥤ B) (s : B ⥤ A) (hr : ∀ ⦃X Y : A⦄ (f : X ⟶ Y), T f → S (r.map f))
    (hs : ∀ ⦃X Y : B⦄ (f : X ⟶ Y), S f → T (s.map f)) (α : r ⋙ s ⟶ 𝟭 A) (hα : ∀ a, T (α.app a))
    (β : s ⋙ r ⟶ 𝟭 B) (hβ : ∀ b, S (β.app b)) :
    IsLocalizationAt (nerveEdges T) (nerveMap r ≫ loc) :=
  isLocalizationAt_nerveMap_comp_of_natEquiv hloc r s hr hs
    (fun _ _ i hi => natEquiv_symm <| by
      have h := natEquiv_nerveMap_comp_of_app (loc := i) hi α hα
      exact h)
    (natEquiv_symm <| by
      have h := natEquiv_nerveMap_comp_of_app (loc := loc) hloc.1 β hβ
      exact h)

namespace DerivedGeometry

variable {k : Type u} [Field k]

/-- **All dg modules, localised at the quasi-isomorphisms**, are the modules over a semifree
algebra.  A dg module goes to its semifree resolutions. -/
theorem exists_isLocalizationAt_moduleCategory [CharZero k]
    (R : {R : CommDGAlgCat.{u} k // IsSemifree R}) :
    ∃ i : nerve (DGModule R.1.obj) ⟶ moduleCategory R,
      IsLocalizationAt (nerveEdges (DGModule.quasiIsomorphisms R.1.obj)) i ∧
      ∀ (P : SemifreeModule R.1.obj) (M : DGModule R.1.obj) (p : P.toDGModule ⟶ M),
        DGModule.quasiIsomorphisms R.1.obj p →
          Nonempty (hoObj (i.app _ (nerveEquiv.symm M)) ≅ hoObj (moduleObject R P)) := by
  obtain ⟨Q, p, hp⟩ := exists_semifreeResolution_functor R.1
  let β : inducedFunctor _ ⋙ Q ⟶ 𝟭 _ :=
    { app := fun P => InducedCategory.homMk (p.app P.toDGModule)
      naturality := fun P P' f => InducedCategory.hom_ext (p.naturality f.hom) }
  have hQ {M N} (f : M ⟶ N) (hf : DGModule.quasiIsomorphisms R.1.obj f) :
      SemifreeModuleCat.quasiIsomorphisms R.1.obj (Q.map f) :=
    (DGModule.quasiIsomorphisms R.1.obj).of_postcomp _ (p.app N) (hp N)
      ((p.naturality f).symm ▸ (DGModule.quasiIsomorphisms R.1.obj).comp_mem _ _ (hp M) hf)
  have hiso {P P' : SemifreeModuleCat R.1.obj} {f : P ⟶ P'}
      (hf : SemifreeModuleCat.quasiIsomorphisms R.1.obj f) : IsIso ((hoModules R).map f) :=
    SemifreePair.isIso_homMk_chainMapEdge_ofHom hf
  have h := isLocalizationAt_nerveMap_comp_of_replacement (isLocalizationAt_semifreeModules R) Q
    (inducedFunctor _) (fun _ _ => hQ) (fun _ _ _ hf => hf) p hp β fun P => hp P.toDGModule
  have h' : IsLocalizationAt (nerveEdges (DGModule.quasiIsomorphisms R.1.obj))
      (nerveMap Q ≫ nerveToModules R) := by
    have h' := isLocalizationAt_comp_of_isEquivalence h
      (isEquivalence_of_isIso (toModuleCategory R))
    rwa [Category.assoc, Category.assoc] at h'
  refine ⟨_, h', fun P M f hf => ?_⟩
  have hf := hiso (hQ f hf)
  have hP := hiso (f := β.app P) (hp P.toDGModule)
  have e : (nerveMap Q).app (.op ⦋0⦌) (nerveEquiv.symm M) = nerveEquiv.symm (Q.obj M) :=
    ComposableArrows.ext₀ rfl
  have e : (nerveMap Q ≫ nerveToModules R).app (.op ⦋0⦌) (nerveEquiv.symm M) =
      moduleObject R (Q.obj M) :=
    (congrArg ((nerveToModules R).app (.op ⦋0⦌)) e).trans (nerveToModules_obj (Q.obj M))
  rw [e]
  exact ⟨(@asIso _ _ _ _ _ hf).symm ≪≫ @asIso _ _ _ _ _ hP⟩

end DerivedGeometry
