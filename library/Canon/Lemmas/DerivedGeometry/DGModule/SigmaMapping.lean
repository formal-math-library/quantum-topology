import Canon.Lemmas.DerivedGeometry.DGModule.CellPushout
import Canon.Lemmas.DerivedGeometry.DGModule.MappingEquiv

/-!
# Maps out of a coproduct of semifree modules

At every level a map out of a coproduct of semifree modules is the family of its composites with
the inclusions, so the coproduct is one in the simplicial category of semifree modules, strictly.

## Main results

* `DerivedGeometry.DGModule.levelHom_sigmaIncl_bijective`: on simplices of maps of modules.
* `DerivedGeometry.sComp_sigmaIncl_bijective`: on the mapping objects.
-/

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory

namespace DerivedGeometry

namespace DGModule

open SemifreeModule (sigma sigmaIncl)

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {J : Type u}
  (X : J → SemifreeModule R.obj) {N : SemifreeModule R.obj} {d : SimplexCategoryᵒᵖ}

/-- Maps that send the generators of the `X j` bijectively to those of `Q` identify, at every
level, the maps out of `Q` with the families of maps out of the `X j`. -/
theorem levelHom_bijective_of_gens {Q : SemifreeModule R.obj}
    (incl : ∀ j, (X j).toDGModule ⟶ Q.toDGModule) (jm : (Σ j, (X j).basis) → Q.basis)
    (hb : Function.Bijective jm)
    (hi : ∀ j i, (incl j).toLinearMap ((X j).gen i).val = (Q.gen (jm ⟨j, i⟩)).val)
    (hdeg : ∀ p, Q.degree (jm p) = (X p.1).degree p.2) :
    Function.Bijective fun (g : LevelHom Q N d) j => levelHom (incl j) d ≫ g := by
  let e : (Σ j, (X j).basis) ≃ Q.basis := Equiv.ofBijective jm hb
  let P := levelMod Q d
  have hl : ∀ j i, (levelHom (incl j) d).toLinearMap ((levelMod (X j) d).gen i).val =
      (P.gen (e ⟨j, i⟩)).val := fun j i => levelHom_gen_of_gen _ (hi j i)
  refine ⟨fun g g' h => P.hom_ext fun x => ?_, fun f => ?_⟩
  · obtain ⟨⟨j, i⟩, rfl⟩ := e.surjective x
    have := congrArg (fun t : LevelHom (X j) N d => t.toLinearMap ((levelMod (X j) d).gen i).val)
      (congrFun h j)
    simp only [comp_apply] at this
    exact (congrArg g.toLinearMap (hl j i)).symm.trans
      (this.trans (congrArg g'.toLinearMap (hl j i)))
  · let v₀ : (Σ j, (X j).basis) → (levelMod N d).toDGModule.carrier :=
      fun p => (f p.1).toLinearMap ((levelMod (X p.1) d).gen p.2).val
    let v : Q.basis → (levelMod N d).toDGModule.carrier := fun x => v₀ (e.symm x)
    have hv : ∀ p, v (e p) = v₀ p := fun p => congrArg v₀ (e.symm_apply_apply p)
    let E : (P.basis →₀ (levelAlg R d).carrier) →ₗ[(levelAlg R d).carrier]
        (levelMod N d).toDGModule.carrier := Finsupp.linearCombination _ v
    have hE : ∀ j x,
        E ((levelHom (incl j) d).toLinearMap x) = (f j).toLinearMap x := fun j x => by
      refine LinearMap.congr_fun (f := E.comp (levelHom (incl j) d).toLinearMap)
        (Finsupp.lhom_ext' fun i => LinearMap.ext_ring ?_) x
      show E ((levelHom (incl j) d).toLinearMap ((levelMod (X j) d).gen i).val) = _
      rw [hl]
      exact ((Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)).trans (hv ⟨j, i⟩)
    refine ⟨P.lift (N := (levelMod N d).toDGModule) v (fun x => ?_) (fun x => ?_),
      funext fun j => DGModule.hom_ext fun x => hE j x⟩
    · obtain ⟨⟨j, i⟩, rfl⟩ := e.surjective x
      rw [hv]
      exact (hdeg ⟨j, i⟩).symm ▸ (f j).map_mem ((levelMod (X j) d).gen_mem i)
    · obtain ⟨⟨j, i⟩, rfl⟩ := e.surjective x
      rw [hv]
      refine ((f j).map_d _).symm.trans ((hE j _).symm.trans (congrArg E ?_))
      exact ((levelHom (incl j) d).map_d _).trans
        ((congrArg P.toDGModule.d (hl j i)).trans (P.d_gen _))

/-- A simplex of maps out of a coproduct is the family of its composites with the inclusions. -/
theorem levelHom_sigmaIncl_bijective :
    Function.Bijective fun (g : LevelHom (sigma X) N d) j =>
      levelHom (sigmaIncl X j) d ≫ g :=
  levelHom_bijective_of_gens X _ id Function.bijective_id (SemifreeModule.sigmaIncl_gen X)
    fun _ => rfl

end DGModule

variable {k : Type u} [CommRing k] {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}

/-- Maps that send the generators of the `X j` bijectively to those of `Q` identify the mapping
objects out of `Q` with the products of those out of the `X j`. -/
theorem sComp_bijective_of_gens {J : Type u} (X : J → SemifreeModule R.1.obj)
    {Q : SemifreeModule R.1.obj} (incl : ∀ j, (X j).toDGModule ⟶ Q.toDGModule)
    (jm : (Σ j, (X j).basis) → Q.basis) (hb : Function.Bijective jm)
    (hi : ∀ j i, (incl j).toLinearMap ((X j).gen i).val = (Q.gen (jm ⟨j, i⟩)).val)
    (hdeg : ∀ p, Q.degree (jm p) = (X p.1).degree p.2)
    (N : (semifreeModules R).Obj) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective
      fun (F : (sHom (show (semifreeModules R).Obj from Q) N).obj d) j =>
        CoherentNerve.sComp (CoherentNerve.constSimplex
          (moduleHom (M := (show (semifreeModules R).Obj from X j))
            (N := (show (semifreeModules R).Obj from Q)) (incl j)) d) F := by
  have key : ∀ (F : (sHom (show (semifreeModules R).Obj from Q) N).obj d) j,
      toMapSimplex (CoherentNerve.sComp (CoherentNerve.constSimplex
        (moduleHom (M := (show (semifreeModules R).Obj from X j))
          (N := (show (semifreeModules R).Obj from Q)) (incl j)) d) F) =
        DGModule.levelHom (incl j) d ≫ toMapSimplex F := fun F j =>
    (toMapSimplex_sComp _ _).trans
      (congrArg (· ≫ toMapSimplex F) (toMapSimplex_constSimplex_moduleHom _))
  obtain ⟨hinj, hsurj⟩ :=
    DGModule.levelHom_bijective_of_gens X (N := N) (d := d) incl jm hb hi hdeg
  refine ⟨fun F G h => toMapSimplex_injective (hinj (funext fun j => ?_)), fun f => ?_⟩
  · exact (key F j).symm.trans ((congrArg toMapSimplex (congrFun h j)).trans (key G j))
  · obtain ⟨g, hg⟩ := hsurj fun j => toMapSimplex (f j)
    obtain ⟨F, rfl⟩ := toMapSimplex_surjective
      (M := (show (semifreeModules R).Obj from Q)) g
    exact ⟨F, funext fun j => toMapSimplex_injective ((key F j).trans (congrFun hg j))⟩

/-- The inclusions of the summands identify the mapping object out of a coproduct of semifree
modules with the product of the mapping objects out of the summands. -/
theorem sComp_sigmaIncl_bijective {J : Type u} (X : J → SemifreeModule R.1.obj)
    (N : (semifreeModules R).Obj) (d : SimplexCategoryᵒᵖ) :
    Function.Bijective
      fun (F : (sHom (show (semifreeModules R).Obj from SemifreeModule.sigma X) N).obj d) j =>
        CoherentNerve.sComp (CoherentNerve.constSimplex
          (moduleHom (M := (show (semifreeModules R).Obj from X j))
            (SemifreeModule.sigmaIncl X j)) d) F :=
  sComp_bijective_of_gens X _ id Function.bijective_id (SemifreeModule.sigmaIncl_gen X)
    (fun _ => rfl) N d

end DerivedGeometry
