import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentObjects
import Canon.Lemmas.DerivedGeometry.SingularSupport.JetExtension

/-!
# The properties of singular support of coherent objects over one semifree model

For a semifree algebra with finitely generated homology of degree zero and perfect differentials
of Tor amplitude `[0, 1]`, the jets, the action of the classes of degree two, its naturality, the
finiteness of maps between coherent modules and the criterion for perfectness are collected in
the form in which they are used over the models of an animated algebra.

* `DerivedGeometry.DG.coherent_clauses`: the five properties.
-/

universe u

open CategoryTheory

namespace DerivedGeometry.DG

open DGModule

/-- The five properties of singular support over one semifree model. -/
theorem coherent_clauses {k : Type u} [Field k] [Algebra ℚ k] {R : CommDGAlgCat.{u} k}
    [Fact (IsSemifree R)] (hR : IsSemifree R) [Algebra.FiniteType k (CommDGAlgCat.zeroHomology R)]
    (hA : (differentials R).IsPerfectOfTorAmplitude 0 1) :
    (∀ F : SemifreeModule R.obj,
        Function.Injective (jetInclusion F).1 ∧ Function.Surjective (jetProjection F).1 ∧
        (∀ z, (jetProjection F).1 z = 0 ↔ ∃ w, (jetInclusion F).1 w = z) ∧
        ∀ s ∈ gradedHom F.toDGModule (jets F) 0,
          (jetProjection F).1.comp s = AddMonoidHom.id _ →
          ∀ a : homCycles F.toDGModule ((differentials R).tensorSemifree F) (-1),
            (jetInclusion F).1.comp a.1 = homD F.toDGModule (jets F) 0 s →
              homClass a = atiyahClass F) ∧
      (∀ (F G : SemifreeModule R.obj) (ξ : DegreeTwoClass R) (n : ℤ)
          (y : homHomology F.toDGModule G.toDGModule n),
        SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R) (DegreeTwoClass R) ξ •
            DirectSum.of (fun m => homHomology F.toDGModule G.toDGModule m) n y =
          DirectSum.of _ (n - 2)
            (homComp (show -2 + n = n - 2 by omega) y (contractAtiyah F ξ)) ∧
        homComp (show n + -2 = n - 2 by omega) (contractAtiyah G ξ) y =
          homComp (show -2 + n = n - 2 by omega) y (contractAtiyah F ξ)) ∧
      (∀ (F F' G G' : SemifreeModule R.obj) (f : homHomology F'.toDGModule F.toDGModule 0)
          (g : homHomology G.toDGModule G'.toDGModule 0) (s : SingularityRing R)
          (x : TotalHom F G),
        TotalHom.postcomp g (s • x) = s • TotalHom.postcomp g x ∧
          TotalHom.precomp f (s • x) = s • TotalHom.precomp f x) ∧
      (∀ F G : SemifreeModule R.obj, F.toDGModule.IsCoherent → G.toDGModule.IsCoherent →
        Module.Finite (SingularityRing R) (TotalHom F G)) ∧
      ∀ F : SemifreeModule R.obj, F.toDGModule.IsCoherent →
        (F.toDGModule.IsPerfect ↔ singularSupport F ⊆ zeroSectionLocus R) := by
  refine ⟨fun F => ?_, fun F G ξ n y => ⟨ι_smul_of .., contractAtiyah_natural _ _ ξ y⟩,
    fun F F' G G' f g s x => ⟨TotalHom.postcomp_smul g s x, TotalHom.precomp_smul f s x⟩,
    fun F G hF hG => finite_totalHom_of_isCoherent hR hA hF hG,
    fun F hF => singularSupport_eq_mapSupport hF ▸ isPerfect_iff_mapSupport_subset hR hA hF⟩
  exact ⟨inclusionMap_injective F,
    fun x => ⟨sectionMap F x, DFunLike.congr_fun (projectionMap_comp_sectionMap F) x⟩,
    inclusionMap_exact_projectionMap F, fun s hs hps a ha => homClass_eq_atiyahClass F hs hps ha⟩

end DerivedGeometry.DG
