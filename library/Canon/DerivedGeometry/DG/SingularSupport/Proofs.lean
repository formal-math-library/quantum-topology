import Canon.Bridge.Proofs.DerivedGeometry.SemifreeModels
import Canon.DerivedGeometry.DG.SingularSupport.Statements
import Canon.Lemmas.DerivedGeometry.SingularSupport.CoherentClauses

/-!
# Proof of the properties of singular support of coherent complexes

The statement is in `Canon.DerivedGeometry.DG.SingularSupport.Statements`.  An animated algebra is
a sifted colimit of polynomial algebras, so the cell algebra of such a diagram is a semifree model
of it, and the properties are proved over any semifree model.

## Main result

* `DerivedGeometry.DG.singular_support_of_coherent_objects_proved`.
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry.DG

open DGModule

-- The type is the statement's, so it names the auxiliary proofs inside that statement.
set_option linter.auxLemma false in
/-- A proof of `singular_support_of_coherent_objects`.

Route: semifree models are `exists_semifreeModel`, over
`isMooreEquivalence_cellPoints`; the jets and the action are `homClass_eq_atiyahClass`,
`contractAtiyah_natural`, `TotalHom.postcomp_smul` and `TotalHom.precomp_smul`.  Theorem 4.1.8 is
`finite_totalHom_of_isCoherent`.  Departure from Appendix D: a coherent module is replaced by one
with finitely many cells in each degree (`exists_finiteCells_equiv`) and classes of degree two
are coned off one at a time (`SemifreeModule.exists_coneStep`,
`TotalHom.finite_of_precomp`), down to a module on which all act nilpotently.  Theorem 4.2.6 on
coherent objects is `isPerfect_iff_mapSupport_subset`, in terms of endomorphisms by Lemma 4.1.7,
which is `singularSupport_eq_mapSupport`.  Departure from Section 5.7: no
Koszul duality; a module of cells on which the classes act nilpotently has bounded residues at
the maximal ideals (`FreeGenerators.homologyVanishes_residue`), so it is a retract of a finite
one (`SemifreeModule.isRetractOfFinite_of_nilpotent`). -/
theorem singular_support_of_coherent_objects_proved (k : Type u) [Field k] [CharZero k]
    (A : (animatedAlgebras k) _⦋0⦌) :
    (∃ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      ∃ e : SSet.Edge ((toAnimated k).app _ (algebraVertex R)) A,
        SSet.IsInvertibleEdge _ e.edge) ∧
    ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
      haveI : Fact (IsSemifree R.1) := ⟨R.2⟩;
      (∃ e : SSet.Edge ((toAnimated k).app _ (algebraVertex R)) A,
        SSet.IsInvertibleEdge _ e.edge) →
      Algebra.FiniteType k (CommDGAlgCat.zeroHomology R.1) →
      (differentials R.1).IsPerfectOfTorAmplitude 0 1 →
      (∀ F : SemifreeModule R.1.obj,
        Function.Injective (jetInclusion F).1 ∧ Function.Surjective (jetProjection F).1 ∧
        (∀ z, (jetProjection F).1 z = 0 ↔ ∃ w, (jetInclusion F).1 w = z) ∧
        ∀ s ∈ gradedHom F.toDGModule (jets F) 0,
          (jetProjection F).1.comp s = AddMonoidHom.id _ →
          ∀ a : homCycles F.toDGModule ((differentials R.1).tensorSemifree F) (-1),
            (jetInclusion F).1.comp a.1 = homD F.toDGModule (jets F) 0 s →
              homClass a = atiyahClass F) ∧
      (∀ (F G : SemifreeModule R.1.obj) (ξ : DegreeTwoClass R.1) (n : ℤ)
          (y : homHomology F.toDGModule G.toDGModule n),
        SymmetricAlgebra.ι (CommDGAlgCat.zeroHomology R.1) (DegreeTwoClass R.1) ξ •
            DirectSum.of (fun m => homHomology F.toDGModule G.toDGModule m) n y =
          DirectSum.of _ (n - 2)
            (homComp (show -2 + n = n - 2 from Decidable.byContradiction fun a =>
              singular_support_of_coherent_objects._proof_1 n a) y (contractAtiyah F ξ)) ∧
        homComp (show n + -2 = n - 2 from Decidable.byContradiction fun a =>
              singular_support_of_coherent_objects._proof_2 n a) (contractAtiyah G ξ) y =
          homComp (show -2 + n = n - 2 from Decidable.byContradiction fun a =>
              singular_support_of_coherent_objects._proof_1 n a) y (contractAtiyah F ξ)) ∧
      (∀ (F F' G G' : SemifreeModule R.1.obj) (f : homHomology F'.toDGModule F.toDGModule 0)
          (g : homHomology G.toDGModule G'.toDGModule 0) (s : SingularityRing R.1)
          (x : TotalHom F G),
        TotalHom.postcomp g (s • x) = s • TotalHom.postcomp g x ∧
          TotalHom.precomp f (s • x) = s • TotalHom.precomp f x) ∧
      (∀ F G : SemifreeModule R.1.obj, F.toDGModule.IsCoherent → G.toDGModule.IsCoherent →
        Module.Finite (SingularityRing R.1) (TotalHom F G)) ∧
      ∀ F : SemifreeModule R.1.obj, F.toDGModule.IsCoherent →
        (F.toDGModule.IsPerfect ↔ singularSupport F ⊆ zeroSectionLocus R.1) := by
  have := animatedAlgebras.quasicategory k
  exact ⟨exists_semifreeModel A, fun R _ _ hA => coherent_clauses R.2 hA⟩

end DerivedGeometry.DG
