import Canon.Bridge.Proofs.InfinityCat.LinearColimits.Balanced
import Canon.Lemmas.InfinityCat.Proofs.GeneratedConservative
import Canon.Lemmas.InfinityCat.RelativeTensor.Restriction
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Colimits and conservativity of restriction along a balanced functor

Colimits of colimit-preserving functors and of balanced functors are computed object by object, so
restriction along a balanced functor `P : M ×_A N ⟶ T` preserves them; it is conservative when
`P` meets a set of objects that generates `T` under small colimits (Ben-Zvi, Francis and Nadler,
*Integral transforms and Drinfeld centers*, proof of Theorem 4.7).

## Main results

* `InfinityCat.preservesSmallColimits_balancedRestriction`
* `InfinityCat.isConservative_balancedRestriction`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A M N T E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {l : N ⟶ A}
  [Quasicategory T] [Quasicategory E] {P : pullback r l ⟶ T}

/-- The colimit-preserving functors are those preserving the colimits of each small shape. -/
theorem cocontinuousFunctors_eq_colimitPreserving :
    cocontinuousFunctors.{w} T E =
      fullSubcomplex _ (colimitPreserving (fun K => ∀ n, Small.{w} (K.obj n)) T E) :=
  congrArg (fullSubcomplex _) (Set.ext fun F => by
    rw [Set.mem_ofPred_eq, preservesSmallColimits_iff]
    rfl)

/-- **Restriction along a balanced functor preserves small colimits.** -/
theorem preservesSmallColimits_balancedRestriction
    (hbar : IsCoCartesianFibration (barToBase p r l))
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    (hP : IsBalancedCocontinuous.{w} p r l P) :
    SSet.PreservesSmallColimits.{w} (balancedRestriction hP E) := by
  refine (preservesSmallColimits_iff _).2 fun K hK => preservesColimitsOfShape_of_exists _ ?_
  suffices H : ∀ d : K ⟶ (cocontinuousFunctors.{w} T E : SSet.{u}),
      ∃ (h : K ⊗ Δ[1] ⟶ (cocontinuousFunctors.{w} T E : SSet.{u}))
        (x : (cocontinuousFunctors.{w} T E : SSet.{u}) _⦋0⦌), ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
          ∀ t : T _⦋0⦌, IsColimitCocone (h ≫ (cocontinuousFunctors.{w} T E).ι ≫ SSet.evalAt E t)
            ((SSet.evalAt E t).app _ x.1) by
    intro d
    obtain ⟨h, x, hd, hh, hev⟩ := H d
    refine ⟨h, x, hd, hh, (isColimitCocone_balancedFunctors_of_evalAt hbar
      (c := h ≫ balancedRestriction hP E) (ι₁_comp_comp_eq_const _ hh.1) fun k => ?_).1⟩
    have e : (balancedRestriction hP E ≫ (balancedFunctors.{w} p r l E).ι) ≫ SSet.evalAt E k.1 =
        (cocontinuousFunctors.{w} T E).ι ≫ SSet.evalAt E (P.app _ k.1) := by
      rw [balancedRestriction_ι, Category.assoc, pre_app_comp_evalAt]
    convert hev (P.app _ k.1) using 1
    · rw [Category.assoc, Category.assoc, ← Category.assoc _ _ (SSet.evalAt E k.1), e]
    · exact congrArg (fun φ => φ.app _ x) e
  rw [cocontinuousFunctors_eq_colimitPreserving]
  exact exists_isColimitCocone_colimitPreserving (hE K hK)

/-- **Restriction along a balanced functor is conservative** when the values of the functor meet,
up to equivalence, a set of objects generating its target under small colimits. -/
theorem isConservative_balancedRestriction (hP : IsBalancedCocontinuous.{w} p r l P)
    {S : Set (T _⦋0⦌)}
    (hS : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) S)
    (hPS : ∀ s ∈ S, ∃ (k : (pullback r l) _⦋0⦌) (f : Edge (P.app _ k) s), IsInvertibleEdge f) :
    IsConservative (balancedRestriction hP E) := fun _ _ e he =>
  hS.isConservative_cocontinuous_pre (E := E) P hPS e
    (isInvertibleEdge_of_edge_eq (f := (e.map (balancedRestriction hP E)).map
      (balancedFunctors.{w} p r l E).ι) rfl (he.map _))

end InfinityCat
