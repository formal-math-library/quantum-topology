import Canon.Lemmas.AdditionalLemmas.GlobalSections.StrictProducts
import Canon.Lemmas.DerivedGeometry.DGModule.DiscreteColimits
import Canon.Lemmas.DerivedGeometry.DGModule.MappingHomotopy
import Canon.Lemmas.DerivedGeometry.DGModule.SigmaMapping

/-!
# Finite products of semifree modules

A finite direct sum of semifree modules is their product in the simplicial category of semifree
modules, strictly.

## Main results

* `AdditionalLemmas.sComp_sigmaProj_bijective`
* `AdditionalLemmas.exists_rightAdjoint_of_modules`
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet DerivedGeometry DGModule

noncomputable section

namespace AdditionalLemmas

open SemifreeModule (sigma sigmaIncl sigmaDesc)

variable {k : Type u} [CommRing k] {J : Type u}

section

variable {A : DGAlgCat.{u} k} (X : J → SemifreeModule A)

open Classical in
/-- The projection of a direct sum to a summand. -/
def sigmaProj (j : J) : (sigma X).toDGModule ⟶ (X j).toDGModule :=
  sigmaDesc X fun i => if h : i = j then eqToHom (congrArg (fun i => (X i).toDGModule) h) else 0

/-- The projection to a summand is the identity on it. -/
theorem sigmaIncl_proj (j : J) : sigmaIncl X j ≫ sigmaProj X j = 𝟙 _ :=
  (SemifreeModule.sigmaIncl_desc X _ j).trans (dif_pos rfl)

/-- The projection to a summand is zero on the others. -/
theorem sigmaIncl_proj_of_ne {i j : J} (h : i ≠ j) : sigmaIncl X i ≫ sigmaProj X j = 0 :=
  (SemifreeModule.sigmaIncl_desc X _ i).trans (dif_neg h)

/-- The direct sum is made up of its summands. -/
theorem sum_sigmaProj_incl [Fintype J] : ∑ j, sigmaProj X j ≫ sigmaIncl X j = 𝟙 _ :=
  SemifreeModule.sigma_hom_ext X fun i => by
    rw [Preadditive.comp_sum, Finset.sum_eq_single i (fun j _ h => ?_)
      fun h => absurd (Finset.mem_univ _) h, ← Category.assoc, sigmaIncl_proj, Category.id_comp,
      Category.comp_id]
    rw [← Category.assoc, sigmaIncl_proj_of_ne X h.symm, Limits.zero_comp]

end

variable [Finite J]

/-- At every level a map to a finite direct sum is the family of its components. -/
theorem levelHom_sigmaProj_bijective {R : CommDGAlgCat.{u} k} (X : J → SemifreeModule R.obj)
    (N : SemifreeModule R.obj) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (g : LevelHom N (sigma X) d) j => g ≫ levelHom (sigmaProj X j) d := by
  cases nonempty_fintype J
  let L {M N : SemifreeModule R.obj} : (M.toDGModule ⟶ N.toDGModule) →+ LevelHom M N d :=
    AddMonoidHom.mk' (levelHom · d) levelHom_add
  have h : ∑ j, levelHom (sigmaProj X j) d ≫ levelHom (sigmaIncl X j) d = 𝟙 _ := by
    refine .trans ?_ ((map_sum L _ _).symm.trans ((congrArg L (sum_sigmaProj_incl X)).trans
      levelHom_id))
    exact Finset.sum_congr rfl fun j _ => (levelHom_comp _ _).symm
  refine ⟨fun f g e => ?_, fun g => ⟨∑ j, g j ≫ levelHom (sigmaIncl X j) d, funext fun i => ?_⟩⟩
  · rw [← Category.comp_id f, ← Category.comp_id g, ← h, Preadditive.comp_sum, Preadditive.comp_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (congrFun e j)
  · have hi (j) : levelHom (sigmaIncl X j) d ≫ levelHom (sigmaProj X i) d =
        L (sigmaIncl X j ≫ sigmaProj X i) := (levelHom_comp _ _).symm
    refine (Preadditive.sum_comp _ _ _).trans ((Finset.sum_eq_single i (fun j _ h => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_)
    · rw [Category.assoc, hi, sigmaIncl_proj_of_ne X h, map_zero, Limits.comp_zero]
    · rw [Category.assoc, hi, sigmaIncl_proj]
      exact (congrArg (_ ≫ ·) levelHom_id).trans (Category.comp_id _)

/-- **A finite direct sum of semifree modules is their product**: the projections identify the
mapping object into it with the product of those into the summands. -/
theorem sComp_sigmaProj_bijective {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    (X : J → SemifreeModule R.1.obj) (N : (semifreeModules R).Obj) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective
      fun (F : (sHom N (show (semifreeModules R).Obj from sigma X)).obj d) j =>
        CoherentNerve.sComp F (CoherentNerve.constSimplex
          (moduleHom (N := (show (semifreeModules R).Obj from X j)) (sigmaProj X j)) d) := by
  have key (F : (sHom N (show (semifreeModules R).Obj from sigma X)).obj d) (j : J) :
      toMapSimplex (CoherentNerve.sComp F (CoherentNerve.constSimplex
        (moduleHom (N := (show (semifreeModules R).Obj from X j)) (sigmaProj X j)) d)) =
        toMapSimplex F ≫ levelHom (sigmaProj X j) d :=
    (toMapSimplex_sComp _ _).trans (congrArg (_ ≫ ·) (toMapSimplex_constSimplex_moduleHom _))
  obtain ⟨hinj, hsurj⟩ := levelHom_sigmaProj_bijective X N d
  refine ⟨fun F G h => toMapSimplex_injective (hinj (funext fun j => ?_)), fun f => ?_⟩
  · exact (key F j).symm.trans ((congrArg toMapSimplex (congrFun h j)).trans (key G j))
  · obtain ⟨g, hg⟩ := hsurj fun j => toMapSimplex (f j)
    obtain ⟨F, rfl⟩ := toMapSimplex_surjective g
    exact ⟨F, funext fun j => toMapSimplex_injective ((key F j).trans (congrFun hg j))⟩

omit [Finite J] in
/-- **The diagonal of the modules has a right adjoint**, their product. -/
theorem exists_rightAdjoint_of_modules {R : {R : CommDGAlgCat.{u} k // IsSemifree R}} {m : ℕ}
    {M N : QCat.{u + 1}} {F : M ⟶ N} {p : Fin m → (N.obj ⟶ M.obj)}
    (hp : IsIso (Limits.Pi.lift p)) (hF : ∀ i, F.hom ≫ p i = 𝟙 _) {E : M.obj ⟶ moduleCategory R}
    (hE : InfinityCat.IsEquivalence E) : ∃ G, Nonempty (InfinityCat.Adjunction F G) := by
  have := M.property
  have := quasicategory_moduleCategory R
  have : Quasicategory (SimplicialNerve (semifreeModules R).Obj) :=
    CoherentNerve.quasicategory_simplicialNerve
  refine exists_rightAdjoint_of_copies (C := (semifreeModules R).Obj)
    (P := fun X => sigma fun j : ULift.{u} (Fin m) => X.mem j.down)
    (π := fun X i => moduleHom (sigmaProj (fun j : ULift.{u} (Fin m) => X.mem j.down) (.up i)))
    (fun X N d => ?_) hp hF (hE.comp (InfinityCat.isEquivalence_of_isIso (moduleNerveIso R).inv))
  exact (Equiv.piCongrLeft' _ Equiv.ulift).bijective.comp
    (sComp_sigmaProj_bijective (fun j : ULift.{u} (Fin m) => X.mem j.down) N d)

end AdditionalLemmas
