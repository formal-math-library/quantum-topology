import Canon.DerivedGeometry.AlgebrasAgree
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.EssentialImage
import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteObjects
import Canon.Lemmas.DerivedGeometry.AnimatedDG.PiZeroAdjunction
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscretePartEquivalence
import Canon.Lemmas.InfinityCat.AdjunctionPostcomp
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.SpacesEdgeEquivalence

/-!
# Ordinary algebras among animated algebras

The embedding of commutative algebras in animated algebras is fully faithful, its essential image
consists of the animated algebras with discrete values, and `π₀` is its left adjoint.

## Main results

* `DerivedGeometry.isFullyFaithful_ofAlgebraFunctor`
* `DerivedGeometry.essentialImage_ofAlgebraFunctor`
* `DerivedGeometry.exists_adjunction_piZero`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet CoherentNerve InfinityCat

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k]

/-- An animated algebra is discrete exactly when its values are homotopy equivalent to their
spaces of components. -/
theorem mem_discreteAnimatedObjects_iff (A : (animatedAlgebras k) _⦋0⦌) :
    A ∈ discreteAnimatedObjects k ↔
      (animatedAlgebras.ι k).app _ A ∈ discreteVertices k := by
  constructor
  · intro h
    refine ⟨(InfinityCat.vertex_mem_fullSubcomplex_iff _).1 A.2, fun a => ?_⟩
    obtain ⟨R, rfl⟩ : ∃ R, a = opVertex R :=
      ⟨(AsSmall.down.obj (a.obj 0)).unop, ComposableArrows.ext₀ rfl⟩
    exact (isDiscrete_iff_isHomotopyEquivalence_componentsUnit _ _ rfl).1 (h R)
  · intro h R
    exact (isDiscrete_iff_isHomotopyEquivalence_componentsUnit (valueKan k _ (opVertex R)) _
      rfl).2 (h.2 (opVertex R))

/-- The value at a vertex of the index is evaluation there. -/
theorem evalVertex_app_eq_homOfVertex {O X : SSet.{u}} (a : O _⦋0⦌)
    (v : ((ihom O).obj X) _⦋0⦌) :
    (InfinityCat.evalVertex X a).app _ v = (SSet.homOfVertex v).app _ a := by
  change ((ihom.ev O).app X).app _ ((SSet.const a : (ihom O).obj X ⟶ O).app _ v, v) =
    ((ihom.ev O).app X).app _ (a,
      (yonedaEquiv.symm v).app _ ((stdSimplex.isTerminalObj₀.from O).app _ a))
  refine congrArg _ (Prod.ext (SSet.const_app_vertex _ _) ?_)
  exact ((congrArg (fun φ => φ.app _ ((stdSimplex.isTerminalObj₀.from O).app _ a))
    (SSet.yonedaEquiv_symm_zero v)).trans (SSet.const_app_vertex _ _)).symm

/-- The discrete animated algebra of an algebra is discrete. -/
theorem ofAlgebraFunctor_mem_discreteAnimatedObjects
    (c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) :
    (animatedAlgebras.ofAlgebraFunctor k).app _ c ∈ discreteAnimatedObjects k := by
  obtain ⟨J, hJ, -⟩ := exists_isEquivalence_toDiscrete k
  refine (mem_discreteAnimatedObjects_iff k _).2 ?_
  exact Set.mem_of_eq_of_mem (congrArg (fun φ => φ.app _ c) hJ).symm
    ((InfinityCat.vertex_mem_fullSubcomplex_iff _).1 (J.app _ c).2)

/-- Discreteness of animated algebras is carried along invertible edges. -/
theorem mem_discreteAnimatedObjects_of_isInvertibleEdge {A B : (animatedAlgebras k) _⦋0⦌}
    {e : Edge A B} (he : IsInvertibleEdge e) (hA : A ∈ discreteAnimatedObjects k) :
    B ∈ discreteAnimatedObjects k := fun R => by
  let φ : animatedAlgebras k ⟶ SSet.infinityCategoryOfSpaces.{u} :=
    animatedAlgebras.ι k ≫ InfinityCat.evalVertex _ (opVertex R)
  have h := hA R
  rw [← evalVertex_app_eq_homOfVertex] at h ⊢
  exact (he.map φ).isDiscrete h

/-- The discrete animated algebras are those equivalent to the algebras of ordinary algebras. -/
theorem essentialImage_ofAlgebraFunctor :
    essentialImage (animatedAlgebras.ofAlgebraFunctor k) =
      InfinityCat.fullSubcomplex _ (discreteAnimatedObjects k) := by
  refine congrArg (InfinityCat.fullSubcomplex _) (Set.ext fun A => ⟨?_, fun hA => ?_⟩)
  · rintro ⟨c, e, he⟩
    exact mem_discreteAnimatedObjects_of_isInvertibleEdge k he
      (ofAlgebraFunctor_mem_discreteAnimatedObjects k c)
  · obtain ⟨J, hJ, -, -, G, -, H, h₀, h₁, hH⟩ := exists_isEquivalence_toDiscrete k
    let D := InfinityCat.fullSubcomplex (presheafQCat k).obj (discreteVertices k)
    let d : (D : SSet.{u + 1}) _⦋0⦌ := ⟨(animatedAlgebras.ι k).app _ A,
      (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 ((mem_discreteAnimatedObjects_iff k A).1 hA)⟩
    let i : (D : SSet.{u + 1}) ⟶ animatedAlgebras k :=
      Subcomplex.homOfLE fun m x hx v => (hx v).1
    have hi : J ≫ i = animatedAlgebras.ofAlgebraFunctor k :=
      (cancel_mono (InfinityCat.fullSubcomplex (presheafQCat k).obj (animatedVertices k)).ι).1
        ((Category.assoc _ _ _).trans hJ)
    let E := Edge.mk' (yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ H))
    have hs : (D : SSet.{u + 1}).δ 1 (yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ H)) =
        J.app _ (G.app _ d) :=
      (InfinityCat.δ_one_component H d).trans (congrArg (fun φ => φ.app _ d) h₀)
    have ht : (D : SSet.{u + 1}).δ 0 (yonedaEquiv (lift (SSet.const d) (𝟙 Δ[1]) ≫ H)) = d :=
      (InfinityCat.δ_zero_component H d).trans (congrArg (fun φ => φ.app _ d) h₁)
    refine ⟨G.app _ d, Edge.mk (i.app _ E.edge) ?_ ?_,
      isInvertibleEdge_of_edge_eq (f := E.map i) rfl ((hH d).map i)⟩
    · exact (δ_naturality_apply i 1 E.edge).symm.trans
        ((congrArg (i.app _) hs).trans (congrArg (fun φ => φ.app _ (G.app _ d)) hi))
    · exact (δ_naturality_apply i 0 E.edge).symm.trans (congrArg (i.app _) ht)

/-- The embedding of algebras followed by the components of values. -/
theorem ofAlgebraFunctor_componentsModel :
    animatedAlgebras.ofAlgebraFunctor k ≫ (componentsModel k).hom =
      nerveMap ((AlgebraPresheaf.IsProductPreserving k).lift (animatedAlgebras.componentsPoints k)
        (animatedAlgebras.isProductPreserving_componentsPoints k)) :=
  (lift_comp_lift_fullToNerve (componentsValues_mem k) (animatedAlgebras.ofAlgebraFunctor k)
    (animatedAlgebras.range_ofAlgebraFunctor_le k) _).symm.trans
      (animatedAlgebras.ofAlgebraToDiscrete_discreteToPresheaves k)

/-- The embedding of commutative algebras in animated algebras is fully faithful. -/
theorem isFullyFaithful_ofAlgebraFunctor :
    InfinityCat.IsFullyFaithful (animatedAlgebras.ofAlgebraFunctor k) := by
  obtain ⟨adj⟩ := nonempty_adjunction_piZero k
  have hq : Quasicategory (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) := inferInstance
  let P := AlgebraPresheaf.IsProductPreserving k
  let L := P.lift (animatedAlgebras.componentsPoints k)
    (animatedAlgebras.isProductPreserving_componentsPoints k)
  have e : L ≅ AlgebraPresheaf.toPresheaves k :=
    NatIso.ofComponents (fun A => P.isoMk ((animatedAlgebras.componentsPointsIso k).app A))
      fun g => ObjectProperty.hom_ext _
        ((animatedAlgebras.componentsPointsIso k).hom.naturality g)
  have hnat : AreNaturallyEquivalent
      (animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k)
      (𝟙 (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) := by
    have h : animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k =
        nerveMap (L ⋙ AlgebraPresheaf.toAlgebra k) :=
      (congrArg (animatedAlgebras.ofAlgebraFunctor k ≫ ·) (piZero_eq k)).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ nerveMap (AlgebraPresheaf.toAlgebra k))
            (ofAlgebraFunctor_componentsModel k)).trans rfl))
    rw [h]
    exact CoherentNerve.areNaturallyEquivalent_nerveMap
      (Functor.isoWhiskerRight e _ ≪≫ AlgebraPresheaf.toAlgebraPointsIso k :
        L ⋙ AlgebraPresheaf.toAlgebra k ≅ 𝟭 _)
  obtain ⟨η⟩ := hnat.nonempty_iso_hoFunctor
  rw [hoFunctor.map_comp, hoFunctor.map_id] at η
  exact adj.isFullyFaithful_of_iso η

/-- `π₀` is left adjoint to the embedding of commutative algebras. -/
theorem exists_adjunction_piZero :
    ∃ (hA : Quasicategory (animatedAlgebras k))
      (hB : Quasicategory (nerve (CommAlgCat.{u} k) : SSet.{u + 1})),
      Nonempty (InfinityCat.Adjunction (C := ⟨animatedAlgebras k, hA⟩)
        (D := ⟨nerve (CommAlgCat.{u} k), hB⟩)
          (InducedCategory.homMk (animatedAlgebras.piZero k))
          (InducedCategory.homMk (animatedAlgebras.ofAlgebraFunctor k))) :=
  ⟨(animatedQCat k).property, (nerveQCat (CommAlgCat.{u} k)).property, nonempty_adjunction_piZero k⟩

end DerivedGeometry

end
