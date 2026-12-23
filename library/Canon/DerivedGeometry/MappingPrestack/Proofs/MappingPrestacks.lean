import Canon.Bridge.Proofs.DerivedGeometry.MappingPrestack.SectionsFinality
import Canon.DerivedGeometry.MappingPrestack.Proofs.FirstClauses
import Canon.DerivedGeometry.MappingPrestack.Proofs.SectionsExist
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Proofs.IntersectionCoverDiagonal
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Proofs.GroundMapsOnPoint
import Canon.Lemmas.DerivedGeometry.MappingPrestack.Proofs.SectionsFibres
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeHalf

/-!
# Mapping prestacks: proof of the theorem

## Main results

* `DerivedGeometry.mapping_prestacks_proved`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat

namespace DerivedGeometry

/-- Maps into mapping prestacks, their descent, and maps into the affine line as global sections.

Route: currying is composition with evaluation, a homotopy equivalence for left fibrations
(`isEquivalence_uncurryMap`), in place of the freeness of presheaves under colimits (Higher topos
theory, Theorem 5.1.5.6); the mapping stack is descent of the target along the slices
(`isDerivedStack_mappingPrestack`); animated algebras are modelled by semifree dg algebras
(`isEquivalence_toAnimated`); global sections exist by small mapping spaces
(`mappingPrestack_exists_sections`).  For the last clause the stack has affine diagonal
(`hasAffineDiagonal_of_hasAffineIntersectionCover`), so is perfect
(`PerfectStacks.isPerfectStack_of_hasFiniteAffineOpenCover`, Ben-Zvi–Francis–Nadler 3.19); then
pushforward to the point is pointwise (`Prestack.hasPointwisePushforward_toPoint`, their 3.10), so
its counit at the structure sheaf is final at every algebra
(`Prestack.isWeakEquivalence_edgeValues`) and the comparison with maps into the affine line is an
equivalence on every fibre (`Prestack.isEquivalenceOver_sectionsComparison_of_transport`).  This
base change argument stands in place of a computation of sections on the intersections of the
cover. -/
theorem mapping_prestacks_proved (k : Type u) [Field k] [CharZero k] :
    (∀ Z W : Prestack k,
      SSet.leftFibrations (mappingFibration Z.obj W.obj).hom ∧
      (∀ T : Prestack k,
        InfinityCat.IsEquivalence (mappingFibration.uncurryMap T.obj Z.obj W.obj)) ∧
      ∀ (T T' : Prestack k) (g : T.obj ⟶ T'.obj),
        mappingFibration.uncurryMap T'.obj Z.obj W.obj ≫
            SSet.overSHomPrecomp ((Over.pullback Z.proj ⋙ Over.map Z.proj).map g) W.obj =
          SSet.overSHomPrecomp g (mappingFibration Z.obj W.obj) ≫
            mappingFibration.uncurryMap T.obj Z.obj W.obj) ∧
    (∀ Z W : Prestack k, IsDerivedStack W.obj → IsDerivedStack (mappingFibration Z.obj W.obj)) ∧
    InfinityCat.IsEquivalence (toAnimated k) ∧
    ∀ (Z : Prestack k) (f : Z ⟶ Prestack.point k), IsDerivedStack Z.obj →
      HasAffineIntersectionCover (animatedAlgebras.piZero k) Z.proj →
      (∃ (O : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
          (s : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌),
        IsUnitVertex (Prestack.qcohProj Z) O.1 ∧
          IsRightAdjointValueAt (Prestack.underlyingPullback f) O s) ∧
      ∀ (O : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌)
          (s : (Prestack.QCoh (Prestack.point k) : SSet.{u + 1}) _⦋0⦌),
        IsUnitVertex (Prestack.qcohProj Z) O.1 →
          IsRightAdjointValueAt (Prestack.underlyingPullback f) O s →
          ∃ e : ((Over.pullback (toAnimated k)).obj (mappingFibration Z.obj
              (Prestack.Spec (animatedAlgebras.ofAlgebra
                (MvPolynomial (Fin 1) k))).obj)).left ⟶
              (mapsFromGround (Prestack.values s)).left,
            IsEquivalenceOver
              ((Over.pullback (toAnimated k)).obj (mappingFibration Z.obj
                (Prestack.Spec (animatedAlgebras.ofAlgebra (MvPolynomial (Fin 1) k))).obj)).hom
              (mapsFromGround (Prestack.values s)).hom e := by
  obtain ⟨hA, hB, hT'⟩ := mappingPrestack_firstClauses (k := k)
  refine ⟨hA, hB, hT', fun Z f hZ hcov => ⟨mappingPrestack_exists_sections k Z f hcov,
    fun O s hO hs => ?_⟩⟩
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  have hT := isEquivalence_toAnimated k
  obtain rfl : f = Prestack.toPoint Z := by
    ext1
    ext1
    exact (Category.comp_id _).symm.trans (Over.w f.hom)
  have hp := PerfectStacks.isPerfectStack_of_hasFiniteAffineOpenCover Z
    (hasAffineDiagonal_of_hasAffineIntersectionCover hZ hcov)
    (hcov.imp fun n ⟨P, h₁, _, h₃⟩ => ⟨P, h₁, h₃⟩)
  obtain ⟨w, hw⟩ := Prestack.exists_finalEdge_toPoint Z hp.2.1 hp.2.2.1 hO hs
  obtain ⟨L, hL₁, u, e, hL₀, hL, hu, he⟩ :=
    Prestack.exists_sectionsComparison hT (Prestack.toPoint Z) w
  exact Prestack.exists_isEquivalenceOver_values s
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (IsPullback.of_hasPullback _ _)
      (mappingFibration.leftFibrations_hom (Prestack.Spec (animatedAlgebras.ofAlgebra _)).2))
    (Prestack.exists_isEquivalenceOver_of_sectionsComparison hT
      (Prestack.isEquivalenceOver_sectionsComparison_of_transport w L hL₁ hL₀ hL u hu e he
        fun A => Prestack.isWeakEquivalence_edgeValues Z hp.2.1 hp.2.2.1 w hw A))

end DerivedGeometry
