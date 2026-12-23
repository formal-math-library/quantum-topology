import Canon.Lemmas.DerivedGeometry.DG.ModuleDegrees
import Canon.Lemmas.DerivedGeometry.FlatDescent.CellHomology
import Canon.Lemmas.DerivedGeometry.FlatDescent.VertexAugmentation

/-!
# Diagrams of modules over flat diagrams of algebras

Let the edges of a coherent diagram of modules be coCartesian.  An arrow whose map of algebras is
flat acts by base change on homology, and pushouts of the rings `H₀` of the algebras are pushouts
of its homology rings of degree zero.  So over an augmented diagram of algebras with faithfully
flat augmentation, flat first cofaces and pushouts on the first vertices and cofaces, the cones of
the elements at the initial object are a quasi-isomorphism on vertices.

## Main results

* `DerivedGeometry.ModuleDiagram.toAlgebra_simplex_mk₁`: the algebra of an edge;
* `DerivedGeometry.ModuleDiagram.isSemilinearBaseChange_homologyMap`,
  `DerivedGeometry.ModuleDiagram.isPushout_zeroMap`, `faithfullyFlat_zeroMap`: the translation;
* `DerivedGeometry.ModuleDiagram.isQuasiIsoAtVertices_apexConeMap_of_isFlatMap`.
-/

universe u

open CategoryTheory Opposite Simplicial InfinityCat CoherentNerve CommDGAlgCat

namespace DerivedGeometry.ModuleDiagram

variable {k : Type u} [CommRing k] {P : Type u} [Category.{u} P] (D : ModuleDiagram k P)

/-- The map of algebras of an arrow. -/
noncomputable abbrev algebraHom {p q : P} (g : p ⟶ q) : (D.pair p).alg.1 ⟶ (D.pair q).alg.1 :=
  SemifreePair.algMap (D.arrow g)

/-- The algebra of the edge of an arrow is the edge of its map of algebras. -/
theorem toAlgebra_simplex_mk₁ {p q : P} (g : p ⟶ q) :
    (moduleFamilyToAlgebra k).app (op ⦋1⦌) (D.simplex (ComposableArrows.mk₁ g)) =
      (algebraEdge (D.algebraHom g)).edge := by
  rw [← D.edge_arrow]
  exact SemifreePair.moduleFamilyToAlgebra_edge _

variable [Algebra ℚ k]

/-- A coCartesian arrow over a flat map acts by base change on homology. -/
theorem isSemilinearBaseChange_homologyMap {p q : P} (g : p ⟶ q)
    (hg : IsFlatMap (D.algebraHom g))
    (hco : IsCoCartesianEdge (moduleFamilyProj k) (D.simplex (ComposableArrows.mk₁ g))) (e : ℤ) :
    (D.homologyMap g e).IsSemilinearBaseChange :=
  (SemifreePair.isCoCartesianEdge_edge_proj_iff_isSemilinearBaseChange (D.arrow g) hg).1
    ((D.edge_arrow g).symm ▸ hco) e

omit [Algebra ℚ k]

/-- A pushout of the rings `H₀` is one of the homology rings of degree zero. -/
theorem isPushout_zeroMap {p q q' r : P} (a : p ⟶ q) (b : p ⟶ q') (c : q ⟶ r) (d : q' ⟶ r)
    (h : IsPushout (zeroRingMap (D.algebraHom a)) (zeroRingMap (D.algebraHom b))
      (zeroRingMap (D.algebraHom c)) (zeroRingMap (D.algebraHom d))) :
    IsPushout (CommRingCat.ofHom (D.zeroMap a)) (CommRingCat.ofHom (D.zeroMap b))
      (CommRingCat.ofHom (D.zeroMap c)) (CommRingCat.ofHom (D.zeroMap d)) := by
  have hsq : ∀ {x y : P} (g : x ⟶ y),
      CommRingCat.ofHom (D.zeroMap g) ≫ (zeroClassEquiv (D.pair y).alg.1).toCommRingCatIso.hom =
        (zeroClassEquiv (D.pair x).alg.1).toCommRingCatIso.hom ≫ zeroRingMap (D.algebraHom g) :=
    fun g => CommRingCat.hom_ext (RingHom.ext fun r =>
      zeroClassEquiv_zeroHomologyMap (D.algebraHom g) r)
  exact h.of_iso' (zeroClassEquiv (D.pair p).alg.1).toCommRingCatIso
    (zeroClassEquiv (D.pair q).alg.1).toCommRingCatIso
    (zeroClassEquiv (D.pair q').alg.1).toCommRingCatIso
    (zeroClassEquiv (D.pair r).alg.1).toCommRingCatIso
    (hsq a).symm (hsq b).symm (hsq c).symm (hsq d).symm

/-- Faithful flatness on `H₀` is faithful flatness of the map of homology rings. -/
theorem faithfullyFlat_zeroMap {p q : P} (g : p ⟶ q)
    (hg : (homologyZeroMap (D.algebraHom g)).FaithfullyFlat) : (D.zeroMap g).FaithfullyFlat := by
  have h : D.zeroMap g = ((zeroClassEquiv (D.pair q).alg.1).symm.toRingHom.comp
      (homologyZeroMap (D.algebraHom g))).comp (zeroClassEquiv (D.pair p).alg.1).toRingHom :=
    RingHom.ext fun r => ((zeroClassEquiv (D.pair q).alg.1).symm_apply_eq.2
      (zeroClassEquiv_zeroHomologyMap (D.algebraHom g) r).symm).symm
  rw [h]
  exact RingHom.FaithfullyFlat.respectsIso.2 _ _ (RingHom.FaithfullyFlat.respectsIso.1 _ _ hg)

variable [Algebra ℚ k] (D : ModuleDiagram k (WithInitial SmallSimplex.{u}))

/-- **Along a faithfully flat augmented diagram of algebras** the cones of the elements at the
initial object of a diagram with coCartesian edges are a quasi-isomorphism on vertices. -/
theorem isQuasiIsoAtVertices_apexConeMap_of_isFlatMap
    (hff : IsFaithfullyFlatMap (D.algebraHom (augmentationArrow ⦋0⦌)))
    (hδ : ∀ n : ℕ, IsFlatMap
      (D.algebraHom (simplexArrow WithInitial.incl (SimplexCategory.δ (0 : Fin (n + 2))))))
    (hpush : ∀ n : ℕ, IsPushout (zeroRingMap (D.algebraHom (augmentationArrow ⦋0⦌)))
      (zeroRingMap (D.algebraHom (augmentationArrow ⦋n⦌)))
      (zeroRingMap (D.algebraHom (simplexArrow WithInitial.incl (firstVertex (n + 1)))))
      (zeroRingMap
        (D.algebraHom (simplexArrow WithInitial.incl (SimplexCategory.δ (0 : Fin (n + 2)))))))
    (hco : ∀ x : ComposableArrows (WithInitial SmallSimplex.{u}) 1,
      IsCoCartesianEdge (moduleFamilyProj k) (D.simplex x)) :
    IsQuasiIsoAtVertices D.complex.apexConeMap := by
  let F : SmallSimplex.{u} ⥤ WithInitial SmallSimplex.{u} := WithInitial.incl
  have hp := fun n : ℕ => D.isPushout_zeroMap (augmentationArrow ⦋0⦌) (augmentationArrow ⦋n⦌)
    (simplexArrow F (firstVertex (n + 1)))
    (simplexArrow F (SimplexCategory.δ (0 : Fin (n + 2)))) (hpush n)
  have hb := fun (n : ℕ) (e : ℤ) => D.isSemilinearBaseChange_homologyMap
    (simplexArrow F (SimplexCategory.δ (0 : Fin (n + 2)))) (hδ n) (hco _) e
  have hs := fun e : ℤ => D.isSemilinearBaseChange_homologyMap (augmentationArrow ⦋0⦌)
    ⟨RingHom.FaithfullyFlat.flat hff.1, hff.2⟩ (hco _) e
  exact D.isQuasiIsoAtVertices_apexConeMap hp hb (D.faithfullyFlat_zeroMap _ hff.1) hs

end DerivedGeometry.ModuleDiagram
