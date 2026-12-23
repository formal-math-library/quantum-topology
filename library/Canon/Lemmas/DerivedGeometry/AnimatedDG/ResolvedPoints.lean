import Canon.Lemmas.DerivedGeometry.AnimatedDG.DiscreteClauses
import Canon.Lemmas.DerivedGeometry.DG.ResolvedAlgebras
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.Discrete
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedHomology
import Canon.Lemmas.DerivedGeometry.RanContractible.ResolutionPiZero

/-!
# The animated algebra of a resolved ordinary algebra is discrete

The functorial semifree resolution of commutative algebras, followed by the comparison with
animated algebras, is naturally equivalent to the discrete embedding: the resolution has no
homology in positive degrees, so it lands among the discrete animated algebras, and `π₀` of it is
the inclusion of algebras.

## Main definitions and results

* `DerivedGeometry.resolvedPoints`: the resolution, as a map `nerve CommAlgCat ⟶ DGAlgebra`.
* `DerivedGeometry.isTruncated_resolvedPoints`: it lands among the discrete animated algebras.
* `DerivedGeometry.areNaturallyEquivalent_resolvedPoints_toAnimated`: the natural equivalence.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The semifree resolution of a commutative algebra, as a semifree algebra. -/
abbrev resolvedObj (R : CommAlgCat.{u} k) : (semifreeAlgebras k).Obj :=
  ⟨semifreeResolution ((degreeZeroAlgebras k).obj R), isSemifree_semifreeResolution _⟩

/-- The semifree resolutions of commutative algebras, in the simplicial category of semifree
algebras. -/
def resolvedSemifree : CommAlgCat.{u} k ⥤ (semifreeAlgebras k).Obj where
  obj R := resolvedObj k R
  map {R S} f := homOfMap (X := resolvedObj k R) (Y := resolvedObj k S)
    (resolutionMap ((degreeZeroAlgebras k).map f))
  map_id R :=
    (congrArg (homOfMap (X := resolvedObj k R) (Y := resolvedObj k R))
      ((congrArg resolutionMap ((degreeZeroAlgebras k).map_id R)).trans
        (resolutionMap_id _))).trans homOfMap_id
  map_comp {R S T} f g :=
    (congrArg (homOfMap (X := resolvedObj k R) (Y := resolvedObj k T))
      ((congrArg resolutionMap ((degreeZeroAlgebras k).map_comp f g)).trans
        (resolutionMap_comp _ _))).trans
      (homOfMap_comp (X := resolvedObj k R) (Y := resolvedObj k S) (Z := resolvedObj k T) _ _)

/-- The semifree resolution, as a map from the nerve of commutative algebras to commutative dg
algebras. -/
def resolvedPoints : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ DGAlgebra k :=
  nerveMap (resolvedSemifree k) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj

/-- A cycle of positive degree in the resolution of an algebra bounds. -/
theorem mem_homogeneousBoundaries_resolvedAlgebras (R : CommAlgCat.{u} k) {n : ℕ} (hn : 0 < n)
    (c : CommDGAlgCat.homogeneousCycles (resolvedObj k R).1 (n : ℤ)) :
    c.1 ∈ CommDGAlgCat.homogeneousBoundaries (resolvedObj k R).1 (n : ℤ) := by
  obtain ⟨hc, hdc⟩ := CommDGAlgCat.mem_homogeneousCycles.1 c.2
  let A := semifreeResolution ((degreeZeroAlgebras k).obj R)
  have hq : (resolutionProj ((degreeZeroAlgebras k).obj R)).hom.toAlgHom c.1 = 0 :=
    CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (A := R) (n := (n : ℤ)) (by omega)
      ((resolutionProj ((degreeZeroAlgebras k).obj R)).hom.map_mem hc)
  obtain ⟨b, -, hdb⟩ := resolutionProj_exists_primitive _ c.1 hq hdc
  refine CommDGAlgCat.mem_homogeneousBoundaries.2
    ⟨(DirectSum.decompose A.obj.deg b ((n : ℤ) + 1)).1, Submodule.coe_mem _, ?_⟩
  refine (CommDGAlgCat.d_decompose (A := A) b ((n : ℤ) + 1)).trans ?_
  rw [add_sub_cancel_right, hdb]
  exact DirectSum.decompose_of_mem_same _ hc

/-- A dg algebra whose cycles of positive degree bound gives a `0`-truncated animated algebra. -/
theorem isTruncated_toAnimated_of_boundaries (σ : (DGAlgebra k) _⦋0⦌)
    (h : ∀ n : ℕ, 0 < n → ∀ c : CommDGAlgCat.homogeneousCycles (simplexAlgebra σ 0).1 (n : ℤ),
      c.1 ∈ CommDGAlgCat.homogeneousBoundaries (simplexAlgebra σ 0).1 (n : ℤ)) :
    animatedAlgebras.IsTruncated 0 ((toAnimated k).app _ σ) := by
  intro n hn
  exact (homotopyGroupEquiv (m := op ⦋0⦌) σ (0 : Fin 1) n).symm.toEquiv.subsingleton_congr.2
    (subsingleton_of_forall_eq 0 fun x => by
      obtain ⟨z, rfl⟩ := CommDGAlgCat.toHomologyModule_surjective _ x
      exact (CommDGAlgCat.toHomologyModule_eq_zero_iff z).2 (h n hn z))

/-- The algebra at the vertex of a resolved algebra is the resolution. -/
theorem simplexAlgebra_resolvedPoints (R : CommAlgCat.{u} k) :
    simplexAlgebra ((resolvedPoints k).app (op ⦋0⦌) (ComposableArrows.mk₀ R)) (0 : Fin 1) =
      resolvedObj k R := by
  rfl

/-- The animated algebra of the resolution of an algebra has no higher homotopy. -/
theorem isTruncated_resolvedPoints
    (c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) :
    animatedAlgebras.IsTruncated 0 ((toAnimated k).app _ ((resolvedPoints k).app _ c)) := by
  obtain ⟨R, rfl⟩ : ∃ R, c = ComposableArrows.mk₀ R := ⟨_, ComposableArrows.ext₀ rfl⟩
  refine isTruncated_toAnimated_of_boundaries k _ fun n hn => ?_
  rw [simplexAlgebra_resolvedPoints]
  exact mem_homogeneousBoundaries_resolvedAlgebras k R hn

/-- The resolved algebras land among the animated algebras with homotopy discrete values. -/
theorem resolvedPoints_mem_discreteVertices
    (c : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) _⦋0⦌) :
    (animatedAlgebras.ι k).app _ ((toAnimated k).app _ ((resolvedPoints k).app _ c)) ∈
      discreteVertices k :=
  ⟨(InfinityCat.vertex_mem_fullSubcomplex_iff _).1
      ((toAnimated k).app _ ((resolvedPoints k).app _ c)).2,
    (animatedAlgebras.isTruncated_zero_iff _).1 (isTruncated_resolvedPoints k c)⟩

/-- The components of the points of a resolution are the points of the algebra, naturally. -/
def resolvedPiZeroIso : resolvedSemifree k ⋙ RanContractible.semifreePiZero k ≅ 𝟭 _ :=
  Functor.isoWhiskerRight
    (NatIso.ofComponents
      (fun R => (AlgebraPresheaf.IsProductPreserving k).isoMk
        (NatIso.ofComponents
          (fun a => Equiv.toIso (Equiv.ofBijective
            (RanContractible.componentsValue (B := R) (X := (resolvedObj k R).1)
              (resolutionProj ((degreeZeroAlgebras k).obj R)) a.unop)
            (RanContractible.bijective_componentsValue (B := R) _
              (resolvedObj k R).2
              (surjective_resolutionProj _ fun _ hm _ hb =>
                CommDGAlgCat.eq_zero_of_mem_degreeZeroDeg (k := k) (A := R) hm.ne hb)
              (resolutionProj_exists_primitive _) a.unop)))
          fun f => ConcreteCategory.hom_ext _ _ fun c =>
            RanContractible.componentsValue_precomp _ f c))
      fun {R S} f => by
        apply ObjectProperty.hom_ext
        ext a c
        induction c using SSet.π₀.rec with
        | mk g =>
          refine RanContractible.pointsValue_postcomp (B := R) (X := (resolvedObj k R).1)
            (resolutionProj ((degreeZeroAlgebras k).obj R)) (C := S) (Y := (resolvedObj k S).1)
            (resolutionProj ((degreeZeroAlgebras k).obj S)) _ f ?_ a.unop g
          exact (resolutionMap_proj ((degreeZeroAlgebras k).map f)).trans (congrArg (_ ≫ ·)
            (ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun _ => rfl)))) :
      resolvedSemifree k ⋙ (AlgebraPresheaf.IsProductPreserving k).lift
          (RanContractible.componentsPoints k)
          (RanContractible.isProductPreserving_componentsPoints k) ≅
        AlgebraPresheaf.toPresheaves k)
    (AlgebraPresheaf.toAlgebra k) ≪≫ AlgebraPresheaf.toAlgebraPointsIso k

/-- The nerves of two functors whose composite is isomorphic to the identity compose to a map
naturally equivalent to the identity. -/
private theorem areNaturallyEquivalent_nerveMap_comp_id {A B : Type (u + 1)} [Category.{u} A]
    [Category.{u} B] {F : A ⥤ B} {G : B ⥤ A} (e : F ⋙ G ≅ 𝟭 A) :
    AreNaturallyEquivalent (nerveMap F ≫ nerveMap G) (𝟙 _) :=
  CoherentNerve.areNaturallyEquivalent_nerveMap e

/-- `π₀` of the animated algebras of the resolutions is the inclusion of algebras. -/
theorem areNaturallyEquivalent_resolvedPoints_piZero :
    AreNaturallyEquivalent
      (resolvedPoints k ≫ toAnimated k ≫ animatedAlgebras.piZero k) (𝟙 _) := by
  refine cast (congrArg (AreNaturallyEquivalent · _) ((congrArg (nerveMap (resolvedSemifree k) ≫ ·)
    (RanContractible.ofNerve_piZero k)).symm.trans (Category.assoc _ _ _).symm)) ?_
  exact areNaturallyEquivalent_nerveMap_comp_id (resolvedPiZeroIso k)

omit [Algebra ℚ k] in
/-- `π₀` of the discrete animated algebra is the algebra. -/
theorem areNaturallyEquivalent_ofAlgebraFunctor_piZero :
    AreNaturallyEquivalent (animatedAlgebras.ofAlgebraFunctor k ≫ animatedAlgebras.piZero k)
      (𝟙 (nerve (CommAlgCat.{u} k) : SSet.{u + 1})) := by
  let P := AlgebraPresheaf.IsProductPreserving k
  rw [piZero_eq]
  refine cast (congrArg (AreNaturallyEquivalent · _) ((congrArg (· ≫ _)
    (ofAlgebraFunctor_componentsModel k)).symm.trans (Category.assoc _ _ _))) ?_
  exact CoherentNerve.areNaturallyEquivalent_nerveMap
    (Functor.isoWhiskerRight
      (NatIso.ofComponents (fun A => P.isoMk ((animatedAlgebras.componentsPointsIso k).app A))
        (fun g => ObjectProperty.hom_ext _
          ((animatedAlgebras.componentsPointsIso k).hom.naturality g)) :
        P.lift (animatedAlgebras.componentsPoints k)
          (animatedAlgebras.isProductPreserving_componentsPoints k) ≅
            AlgebraPresheaf.toPresheaves k) _ ≪≫ AlgebraPresheaf.toAlgebraPointsIso k)

/-- **The animated algebra of the resolution of an algebra is its discrete animated algebra**,
naturally in the algebra. -/
theorem areNaturallyEquivalent_resolvedPoints_toAnimated :
    AreNaturallyEquivalent (resolvedPoints k ≫ toAnimated k)
      (animatedAlgebras.ofAlgebraFunctor k) := by
  have hq : Quasicategory (presheafQCat k).obj := (presheafQCat k).property
  have := animatedAlgebras.quasicategory k
  let D := InfinityCat.fullSubcomplex (presheafQCat k).obj (discreteVertices k)
  obtain ⟨J, hJ, -, -, G, -, hGJ⟩ := exists_isEquivalence_toDiscrete k
  let r : (nerve (CommAlgCat.{u} k) : SSet.{u + 1}) ⟶ (D : SSet.{u + 1}) :=
    Subcomplex.lift (resolvedPoints k ≫ toAnimated k ≫ animatedAlgebras.ι k)
      (range_le_fullSubcomplex _ fun c => resolvedPoints_mem_discreteVertices k c)
  let i : (D : SSet.{u + 1}) ⟶ animatedAlgebras k :=
    Subcomplex.homOfLE fun m x hx v => (hx v).1
  have hi : J ≫ i = animatedAlgebras.ofAlgebraFunctor k :=
    (cancel_mono (InfinityCat.fullSubcomplex (presheafQCat k).obj (animatedVertices k)).ι).1
      ((Category.assoc _ _ _).trans hJ)
  have hr : r ≫ i = resolvedPoints k ≫ toAnimated k :=
    (cancel_mono (InfinityCat.fullSubcomplex (presheafQCat k).obj (animatedVertices k)).ι).1
      ((Category.assoc _ _ _).trans
        ((Subcomplex.lift_ι _ _).trans (Category.assoc _ _ _).symm))
  -- the resolution is the discrete algebra of some algebra, which is then its components
  have h₁ : AreNaturallyEquivalent (resolvedPoints k ≫ toAnimated k)
      ((r ≫ G) ≫ animatedAlgebras.ofAlgebraFunctor k) := by
    rw [← hr, ← hi]
    have h := ((hGJ.comp_left r).comp_right i).symm
    simpa using h
  have h₂ : AreNaturallyEquivalent (r ≫ G) (𝟙 _) := by
    refine AreNaturallyEquivalent.trans ?_
      (((h₁.comp_right (animatedAlgebras.piZero k)).symm.trans ?_))
    · simpa using ((areNaturallyEquivalent_ofAlgebraFunctor_piZero k).comp_left (r ≫ G)).symm
    · simpa using areNaturallyEquivalent_resolvedPoints_piZero k
  refine h₁.trans ?_
  simpa using h₂.comp_right (animatedAlgebras.ofAlgebraFunctor k)

end DerivedGeometry

end
