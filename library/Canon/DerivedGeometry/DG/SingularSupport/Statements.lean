import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.DerivedGeometry.DG.Coherent
import Canon.DerivedGeometry.DG.Comparison
import Canon.DerivedGeometry.DG.ModuleObjects
import Canon.DerivedGeometry.DG.Perfect
import Canon.DerivedGeometry.DG.SingularSupport

/-!
# Singular support of coherent complexes: statement
-/

universe u

open CategoryTheory Simplicial

namespace DerivedGeometry.DG

open DGModule

/-- Singular support of coherent complexes over an animated algebra `A` over a field `k` of
characteristic zero, written over the semifree models of `A`, which exist.  Let `A` have finitely
generated `π₀` and perfect cotangent complex of cohomological Tor amplitude `-1` to `0`.  The
jets of a module `F` are an extension of `F` by `L ⊗ F`, whose boundary is the Atiyah class
`a_F`; a class `ξ : L → A[1]` acts on the graded maps by composition with `(ξ ⊗ 1) a_F`, on either
side, and this gives modules over the symmetric algebra of these classes, naturally in both
arguments.  For coherent modules the total module is finitely generated, and a coherent module is
perfect if and only if the support of its total module of endomorphisms, which is its singular
support, lies in the zero section.

First proved or stated (we believe): Arinkin, Gaitsgory (2015), Singular support of coherent sheaves and the geometric Langlands conjecture; Gulliksen (1974), A change of ring theorem with applications to Poincaré series and intersection multiplicity [underlying finiteness theorem for classical complete intersections].
See more: arinkin-gaitsgory-singular-support p.34
Convention: modules over A are the semifree dg modules over a model R of A, maps F → G[n] being homology classes of maps of homological degree -n, and the cotangent complex is the module of differentials of R.
Catalogue: qt-thm-w-gl-singular-support-of-coherent-objects -/
theorem singular_support_of_coherent_objects (k : Type u) [Field k] [CharZero k]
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
            (homComp (show -2 + n = n - 2 by omega) y (contractAtiyah F ξ)) ∧
        homComp (show n + -2 = n - 2 by omega) (contractAtiyah G ξ) y =
          homComp (show -2 + n = n - 2 by omega) y (contractAtiyah F ξ)) ∧
      (∀ (F F' G G' : SemifreeModule R.1.obj) (f : homHomology F'.toDGModule F.toDGModule 0)
          (g : homHomology G.toDGModule G'.toDGModule 0) (s : SingularityRing R.1)
          (x : TotalHom F G),
        TotalHom.postcomp g (s • x) = s • TotalHom.postcomp g x ∧
          TotalHom.precomp f (s • x) = s • TotalHom.precomp f x) ∧
      (∀ F G : SemifreeModule R.1.obj, F.toDGModule.IsCoherent → G.toDGModule.IsCoherent →
        Module.Finite (SingularityRing R.1) (TotalHom F G)) ∧
      ∀ F : SemifreeModule R.1.obj, F.toDGModule.IsCoherent →
        (F.toDGModule.IsPerfect ↔ singularSupport F ⊆ zeroSectionLocus R.1) :=
  sorry

end DerivedGeometry.DG
