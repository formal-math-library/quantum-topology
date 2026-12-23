import Canon.Lemmas.DerivedGeometry.AlgebraEdges
import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolvedPoints
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.SupportConditions.CartesianHom.InitialFibre
import Canon.Lemmas.InfinityCat.ColimitSkeleta.GluingNatural
import Canon.Lemmas.InfinityCat.Corepresenting

/-!
# The discrete ground ring is the initial animated algebra

The discrete animated algebra of the ground ring is initial.  Over a `ℚ`-algebra the animated
algebra of the ground dg algebra has no higher homotopy and the ground ring as components, so it
is equivalent to that algebra and initial too, whether or not dg algebras model animated
algebras.

## Main results

* `DerivedGeometry.isStronglyInitial_ofAlgebraFunctor_ground`
* `DerivedGeometry.isStronglyInitial_toAnimated_ground`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

/-- An invertible edge gives an isomorphism of algebras of components. -/
theorem nonempty_iso_piZeroObj {A B : (animatedAlgebras k) _⦋0⦌} {e : SSet.Edge A B}
    (I : e.InvStruct) : Nonempty (piZeroObj A ≅ piZeroObj B) :=
  ⟨{ hom := nerve.homEquiv (e.map (animatedAlgebras.piZero k))
     inv := nerve.homEquiv ((I.map (animatedAlgebras.piZero k)).inv)
     hom_inv_id := (nerve.homEquiv_comp (I.map (animatedAlgebras.piZero k)).homInvId).trans
      (nerve.homEquiv_id _)
     inv_hom_id := (nerve.homEquiv_comp (I.map (animatedAlgebras.piZero k)).invHomId).trans
      (nerve.homEquiv_id _) }⟩

variable (k) [Algebra ℚ k]

/-- The animated algebra of the ground dg algebra is discrete. -/
theorem toAnimated_ground_mem_discreteAnimatedObjects :
    (toAnimated k).app _ (algebraVertex (groundSemifree k)) ∈ discreteAnimatedObjects k := by
  refine (mem_discreteAnimatedObjects_iff k _).2
    ⟨(InfinityCat.vertex_mem_fullSubcomplex_iff _).1
      ((toAnimated k).app _ (algebraVertex (groundSemifree k))).2,
    (animatedAlgebras.isTruncated_zero_iff _).1
      (isTruncated_toAnimated_of_boundaries k _ fun n hn c => ?_)⟩
  obtain ⟨hc, -⟩ := CommDGAlgCat.mem_homogeneousCycles.1 c.2
  rw [eq_zero_of_mem_groundDeg k (show (n : ℤ) ≠ 0 by omega) hc]
  exact zero_mem _

omit [Algebra ℚ k] in
/-- The discrete animated algebra of the ground ring is strongly initial. -/
theorem isStronglyInitial_ofAlgebraFunctor_ground :
    IsStronglyInitial ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k k))) := by
  refine (congrArg (IsStronglyInitial (X := animatedAlgebras k)) ?_).mpr
    (animatedAlgebras.isStronglyInitial_ofAlgebra (k := k))
  refine Subtype.ext ((SSet.diagramVertex_homOfVertex_eq _).symm.trans
    (congrArg SSet.diagramVertex ?_))
  exact (homOfVertex_curry (algebraPointsMap k) _).trans (algebraPointsMap_const k _)

/-- The animated algebra of the ground dg algebra has the ground ring as components. -/
theorem bijective_algebraMap_piZeroObj_ground : Function.Bijective (algebraMap k
    (piZeroObj ((toAnimated k).app _ (algebraVertex (groundSemifree k))))) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun c => ?_⟩
  · rw [← (piZeroClass (algebraVertex (groundSemifree k)) (0 : Fin 1)).commutes x] at hx
    obtain ⟨b, hb, e⟩ := (piZeroClass_eq_zero_iff _ _ _).1 hx
    exact (map_zero (groundAlgebra k).obj.d).symm.trans
      ((congrArg _ (eq_zero_of_mem_groundDeg k one_ne_zero hb).symm).trans e) |>.symm
  · obtain ⟨a, rfl⟩ := surjective_piZeroClass (algebraVertex (groundSemifree k)) (0 : Fin 1) c
    exact ⟨(show k from a.1),
      ((piZeroClass _ _).commutes (show k from a.1)).symm.trans (congrArg _ (Subtype.ext rfl))⟩

/-- **The animated algebra of the ground dg algebra is strongly initial.** -/
theorem isStronglyInitial_toAnimated_ground :
    IsStronglyInitial ((toAnimated k).app _ (algebraVertex (groundSemifree k))) := by
  have := animatedAlgebras.quasicategory k
  let a := animatedAlgebras.ofAlgebraFunctor k
  let x := (toAnimated k).app _ (algebraVertex (groundSemifree k))
  have hm : x ∈ (essentialImage a).obj (op ⦋0⦌) :=
    (essentialImage_ofAlgebraFunctor k).symm ▸ (vertex_mem_fullSubcomplex_iff _).2
      (toAnimated_ground_mem_discreteAnimatedObjects k)
  obtain ⟨v, e, he⟩ := (vertex_mem_fullSubcomplex_iff _).1 hm
  obtain ⟨c, rfl⟩ : ∃ c, v = ComposableArrows.mk₀ c := ⟨_, ComposableArrows.ext₀ rfl⟩
  obtain ⟨I⟩ := he.nonempty_invStruct
  -- the components of `x` are the algebra `c` and also the ground ring
  obtain ⟨j⟩ := nonempty_iso_piZeroObj I
  let q : CommAlgCat.of k k ≅ piZeroObj x := CommAlgCat.isoMk
    (AlgEquiv.ofBijective (Algebra.ofId k _) (bijective_algebraMap_piZeroObj_ground k))
  let i : CommAlgCat.of k k ≅ c := q ≪≫ j.symm ≪≫ piZeroOfAlgebraIso c
  let J : (nerve.edgeMk i.hom).InvStruct :=
    { inv := nerve.edgeMk i.inv
      homInvId := (nerve.edgeMk_id (CommAlgCat.of k k)) ▸
        ((nerve.nonempty_compStruct_iff _ _ _).2 i.hom_inv_id).some
      invHomId := (nerve.edgeMk_id c) ▸
        ((nerve.nonempty_compStruct_iff _ _ _).2 i.inv_hom_id).some }
  exact ((isStronglyInitial_ofAlgebraFunctor_ground k).of_invStruct (J.map a)).of_invStruct I

end DerivedGeometry

end
