import Canon.Bridge.Proofs.DerivedGeometry.ReducedPoints.PointsToLimit
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.InfinityCat.AugmentedSections

/-!
# D-modules depend only on the points over reduced algebras of finite type

For prestacks locally almost of finite type, pullback to the points over reduced algebras of
finite type is a symmetric monoidal equivalence with the limit, and a map that is an equivalence on
these points gives one on D-modules.

## Main results

* `ReducedPoints.dmodToLimit_clauses`: the limit over the points.
* `ReducedPoints.dmodPullback_clauses`: maps of prestacks.
-/

universe u

open CategoryTheory Simplicial Opposite Limits
open DerivedGeometry

namespace ReducedPoints

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **D-modules as the limit over reduced points.**  For a prestack locally almost of finite type
the points over reduced algebras of finite type extend along arrows, and pullback along them is a
symmetric monoidal equivalence with the limit. -/
theorem dmodToLimit_clauses {Y : Prestack k} (hY : Prestack.IsLocallyAlmostOfFiniteType Y) :
    let f := Prestack.restrictedPoints.point Y (fgReducedMap k)
    (∃ ev, Prestack.IsPointExtension f ev) ∧
      ∀ (ev : (arrowsFrom (f ≫ Y.proj) : SSet.{u + 1}) ⟶ Y.points)
        (h : Prestack.IsPointExtension f ev),
        InfinityCat.IsSymmetricMonoidal (Prestack.dmodProj Y) ∧
        InfinityCat.IsSymmetricMonoidal (dmodLimitProj (f ≫ Y.proj)) ∧
        InfinityCat.IsSymMonFunctor (Prestack.dmodProj Y) (dmodLimitProj (f ≫ Y.proj))
          (Prestack.dmodToLimit f ev h) ∧
        InfinityCat.IsEquivalence (Prestack.dmodToLimit f ev h) := by
  refine ⟨Prestack.exists_isPointExtension _, fun ev h => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := isSymMonFunctor_dmodToLimit h
  exact ⟨h₁, h₂, h₃, isEquivalence_dmodToLimit h fun A _ =>
    isWeakEquivalence_fibreMap_pointExtension Y A
      (isWeakEquivalence_subalgebras_of_laft (hY.2 0) A) h⟩

/-- **D-modules see only reduced points.**  A map of prestacks locally almost of finite type that
is an equivalence on the points over reduced algebras of finite type gives a symmetric monoidal
equivalence of D-modules. -/
theorem dmodPullback_clauses {X Y : Prestack k} (f : X ⟶ Y)
    (hX : Prestack.IsLocallyAlmostOfFiniteType X) (hY : Prestack.IsLocallyAlmostOfFiniteType Y)
    (hf : ∀ B, SSet.IsWeakEquivalence (Prestack.pointsAtMap f ((fgReducedMap k).app _ B))) :
    InfinityCat.IsSymMonFunctor (Prestack.dmodProj Y) (Prestack.dmodProj X)
        (Prestack.dmodPullback f) ∧
      InfinityCat.IsEquivalence (Prestack.dmodPullback f) := by
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  have := InfinityCat.quasicategory_tensor_NFin (DGAlgebra k)
  have := hq.1.1
  have : SSet.Quasicategory (moduleFamily k) :=
    SSet.quasicategory_of_innerFibration (moduleFamilyProj k)
  have hfg : ∀ B : CommAlgCat.{u} k, Algebra.FiniteType k B → IsReduced B →
      HigherCat.IsWeakEquivalence (SSet.pullbackFibreMap (Prestack.Hom.points f)
        (Prestack.Hom.points_proj f) (SSet.const (X := Δ[0]) (discreteAlgebra B))) := by
    intro B hB hB'
    let b : (nerve (fgReduced k).FullSubcategory : SSet.{u + 1}) _⦋0⦌ :=
      nerveEquiv.symm ⟨B, hB, hB'⟩
    have hb : (fgReducedMap k).app _ b = discreteAlgebra B :=
      congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    have hw := CobordismProgram.isWeakEquivalence_of_sSet (hf b)
    rw [hb] at hw
    let c : (animatedAlgebras k) _⦋0⦌ := discreteAlgebra B
    let eX := (InfinityCat.isPullback_fibre_point X.proj c).isoPullback
    let eY := (InfinityCat.isPullback_fibre_point Y.proj c).isoPullback
    have e : SSet.pullbackFibreMap (Prestack.Hom.points f) (Prestack.Hom.points_proj f)
        (SSet.const (X := Δ[0]) c) = eX.inv ≫ Prestack.pointsAtMap f c ≫ eY.hom := by
      rw [Iso.eq_inv_comp]
      refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, Category.assoc, SSet.pullbackFibreMap_fst,
        IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_fst_assoc,
        Prestack.pointsAtMap, InfinityCat.fibreMap, SSet.Subcomplex.lift_ι]
    rw [e]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      (hw.comp (HigherCat.isWeakEquivalence_of_isIso _))
  refine ⟨Prestack.isSymMonFunctor_pullback hq (Prestack.deRhamMap f),
    (Prestack.isEquivalence_pullback_of_fibrewise (Prestack.deRhamMap f) fun A => ?_).1⟩
  refine isWeakEquivalence_fibre_deRhamMap f A ?_
  rw [const_comp_reducedPoints]
  have : IsReduced ((CommAlgCat.nilradicalReduction k).obj
      (nerveEquiv ((animatedAlgebras.piZero k).app _ A))) := isReduced_quotient_nilradical
  exact isWeakEquivalence_fibre_of_subalgebras _ X.property Y.property _
    (Prestack.Hom.points_proj f) (isWeakEquivalence_subalgebras_of_laft (hX.2 0) _)
    (isWeakEquivalence_subalgebras_of_laft (hY.2 0) _) hfg

end ReducedPoints
