import Canon.DerivedGeometry.DeRham
import Canon.Lemmas.DerivedGeometry.PullbackEquivalence
import Canon.Lemmas.DerivedGeometry.ReducedPoints.IndexCocone
import Canon.Lemmas.InfinityCat.Filtered.ColimitComparison

/-!
# Maps of de Rham prestacks are determined on reduced algebras of finite type

The points of a de Rham prestack over `A` are the points over the reduced quotient of `π₀ A`.
For prestacks that take the cocone of the subalgebras of finite type of a reduced algebra to a
colimit, a map that is a weak equivalence on reduced algebras of finite type is one on all
reduced algebras, so it induces an equivalence of D-modules.

## Main results

* `ReducedPoints.isWeakEquivalence_fibre_of_subalgebras`: from finite type to all reduced algebras.
* `ReducedPoints.isWeakEquivalence_fibre_deRhamMap`: the points of de Rham prestacks.
* `ReducedPoints.isEquivalence_dmodPullback_of_reduced`: the equivalence of D-modules.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open DerivedGeometry

namespace ReducedPoints

variable {k : Type u} [CommRing k]

/-- A map of left fibrations that take the cocone of the subalgebras of finite type of a reduced
algebra `A` to a colimit, and is a weak equivalence over the reduced algebras of finite type, is
one over `A`. -/
theorem isWeakEquivalence_fibre_of_subalgebras (A : CommAlgCat.{u} k) [IsReduced A]
    {Y Y' : SSet.{u + 1}} {p : Y ⟶ animatedAlgebras k} {p' : Y' ⟶ animatedAlgebras k}
    (hp : SSet.leftFibrations p) (hp' : SSet.leftFibrations p') (φ : Y ⟶ Y') (hφ : φ ≫ p' = p)
    (hw : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p
      ((snd (Δ[0] : SSet.{u + 1}) _ ≫ subMap A) ▷ Δ[1] ≫ indexCocone A))
        SSet.ι₀))
    (hw' : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p'
      ((snd (Δ[0] : SSet.{u + 1}) _ ≫ subMap A) ▷ Δ[1] ≫ indexCocone A))
        SSet.ι₀))
    (hfib : ∀ B : CommAlgCat.{u} k, Algebra.FiniteType k B → IsReduced B →
      HigherCat.IsWeakEquivalence
        (SSet.pullbackFibreMap φ hφ (SSet.const (X := Δ[0]) (discreteAlgebra B)))) :
    HigherCat.IsWeakEquivalence
      (SSet.pullbackFibreMap φ hφ (SSet.const (X := Δ[0]) (discreteAlgebra A))) := by
  have hK : HigherCat.IsWeakEquivalence (toUnit (nerve (SubIndex A) : SSet.{u + 1})) := by
    have h := CobordismProgram.isWeakEquivalence_of_sSet
      (SSet.isContractible_of_finite_nullhomotopic (exists_homotopy_const_sub A))
    rw [toUnit_unique (toUnit _) (SSet.stdSimplex.isTerminalObj₀.from _ ≫ toUnit _)]
    exact h.comp SSet.Eventual.isWeakEquivalence_toUnit_point
  refine SSet.Eventual.isWeakEquivalence_fibre_apex hp hp' φ hφ ?_ hK
    (nerveEquiv.symm (AsSmall.up.obj ⟨⊥, Subalgebra.fg_bot⟩)) hw hw' fun t => ?_
  · rw [SSet.ι₁_comp_assoc, ι₁_indexCocone, SSet.comp_const]
  · let B : Index A := (subFunctor A).obj (nerveEquiv t.2)
    have e : (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ SSet.ι₀ ≫
        (snd (Δ[0] : SSet.{u + 1}) _ ≫ subMap A) ▷ Δ[1] ≫ indexCocone A =
        SSet.const (discreteAlgebra B.obj.left) := by
      rw [SSet.ι₀_comp_assoc, indexCocone, InfinityCat.ι₀_nerveCocone_assoc]
      refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
      exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
        (ComposableArrows.ext₀ rfl)
    rw [e]
    exact hfib _ B.property.1 B.property.2

/-- A map of de Rham prestacks is a weak equivalence over `A` when the map of prestacks is one
over the reduced quotient of `π₀ A`. -/
theorem isWeakEquivalence_fibre_deRhamMap {Y Z : Prestack k} (f : Y ⟶ Z)
    (A : (animatedAlgebras k) _⦋0⦌)
    (h : HigherCat.IsWeakEquivalence (SSet.pullbackFibreMap (Prestack.Hom.points f)
      (Prestack.Hom.points_proj f)
      (SSet.const (X := Δ[0]) A ≫ animatedAlgebras.reducedPoints k))) :
    HigherCat.IsWeakEquivalence (SSet.pullbackFibreMap (Prestack.Hom.points (Prestack.deRhamMap f))
      (Prestack.Hom.points_proj (Prestack.deRhamMap f)) (SSet.const (X := Δ[0]) A)) := by
  let c : (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k := SSet.const A
  have sq := (IsPullback.of_hasPullback (Prestack.deRham Y).proj c).paste_horiz
    (isPullback_fibreProduct Y.proj (animatedAlgebras.reducedPoints k))
  have sq' := (IsPullback.of_hasPullback (Prestack.deRham Z).proj c).paste_horiz
    (isPullback_fibreProduct Z.proj (animatedAlgebras.reducedPoints k))
  have e : SSet.pullbackFibreMap (Prestack.Hom.points (Prestack.deRhamMap f))
      (Prestack.Hom.points_proj (Prestack.deRhamMap f)) c = sq.isoPullback.hom ≫
        SSet.pullbackFibreMap (Prestack.Hom.points f) (Prestack.Hom.points_proj f)
          (c ≫ animatedAlgebras.reducedPoints k) ≫ sq'.isoPullback.inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, SSet.pullbackFibreMap_fst, sq'.isoPullback_hom_fst,
        sq.isoPullback_hom_fst_assoc]
      have hd : Prestack.Hom.points (Prestack.deRhamMap f) ≫
          (fibreProduct Z.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _ =
          ((fibreProduct Y.proj (animatedAlgebras.reducedPoints k)).ι ≫ fst _ _) ≫
            Prestack.Hom.points f := by
        change Subfunctor.lift _ (Prestack.range_deRhamMap_le f) ≫ Subfunctor.ι _ ≫ fst _ _ = _
        rw [Subfunctor.lift_ι_assoc, Category.assoc, Category.assoc, whiskerRight_fst]
      exact (SSet.pullbackFibreMap_fst_assoc _ _ c _).trans
        ((congrArg (pullback.fst _ c ≫ ·) hd).trans (Category.assoc _ _ _).symm)
    · rw [Category.assoc, Category.assoc, SSet.pullbackFibreMap_snd, sq'.isoPullback_hom_snd,
        sq.isoPullback_hom_snd, SSet.pullbackFibreMap_snd]
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso _).comp
    (h.comp (HigherCat.isWeakEquivalence_of_isIso _))

/-- The reduced points of an animated algebra `A` are those over the reduced quotient of `π₀ A`. -/
theorem const_comp_reducedPoints (A : (animatedAlgebras k) _⦋0⦌) :
    (SSet.const A : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ animatedAlgebras.reducedPoints k =
      SSet.const (discreteAlgebra ((CommAlgCat.nilradicalReduction k).obj
        (nerveEquiv ((animatedAlgebras.piZero k).app _ A)))) := by
  rw [animatedAlgebras.reducedPoints, animatedAlgebras.reducedPiZero, SSet.const_comp]
  refine congrArg SSet.const ?_
  exact congrArg ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌))
    (ComposableArrows.ext₀ rfl)

/-- A map of prestacks that is a weak equivalence over all reduced algebras induces an equivalence
of D-modules. -/
theorem isEquivalence_dmodPullback_of_reduced [Algebra ℚ k]
    [SSet.InnerFibration (moduleFamilyProj k)] [SSet.Quasicategory (moduleFamily k)]
    {Y Z : Prestack k} (f : Y ⟶ Z)
    (h : ∀ B : CommAlgCat.{u} k, IsReduced B →
      HigherCat.IsWeakEquivalence (SSet.pullbackFibreMap (Prestack.Hom.points f)
        (Prestack.Hom.points_proj f) (SSet.const (X := Δ[0]) (discreteAlgebra B)))) :
    InfinityCat.IsEquivalence
      (InfinityCat.underlyingMap (Prestack.dmodPullback f) (Prestack.dmodPullback_proj f) :
        (Prestack.DMod Z : SSet.{u + 1}) ⟶ Prestack.DMod Y) := by
  refine Prestack.isEquivalence_underlying_pullback_of_fibrewise (Prestack.deRhamMap f) fun A =>
    isWeakEquivalence_fibre_deRhamMap f A ?_
  rw [const_comp_reducedPoints]
  exact h _ isReduced_quotient_nilradical

end ReducedPoints
