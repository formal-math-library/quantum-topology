import Canon.Lemmas.DerivedGeometry.NilpotentInvariance
import Canon.Lemmas.DerivedGeometry.DeRhamPoint
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# D-modules on a fat point

D-modules do not see nilpotent functions.  So for an algebra `A` whose reduced quotient is the
ground ring, such as the dual numbers over a field, the pullback of D-modules from the point to
`Spec A` is an equivalence.

## Main results

* `ComplementaryLemmas.ContractiblePrestack.isEquivalence_of_trivialFibrations`: prestacks with one point
  in every reduced algebra.
* `ComplementaryLemmas.ContractiblePrestack.isEquivalence_spec_of_bijective`
* `ComplementaryLemmas.ContractiblePrestack.isEquivalence_spec_dualNumber`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas.ContractiblePrestack

/-- If a prestack has contractible spaces of points, then the pullback of sheaves from the point is
an equivalence. -/
theorem isEquivalence_toPoint_of_trivialFibrations {k : Type u} [CommRing k] [Algebra ℚ k]
    {Y : Prestack k} (hY : trivialFibrations Y.proj) :
    InfinityCat.IsEquivalence (underlyingPullback (toPoint Y)) := by
  have := animatedAlgebras.quasicategory k
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_dgAlgebra k
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1} : SSet.{u + 1}) := quasicategory_tensor_NFin _
  have : Quasicategory (moduleFamily k) := quasicategory_of_innerFibration (moduleFamilyProj k)
  have : InnerFibration Y.proj := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  exact isEquivalence_underlyingPullback_of_isEquivalence _
    (isEquivalence_of_trivialFibration Y.proj fun n => hY _ inferInstance)

/-- If the de Rham prestack has contractible spaces of points, then the pullback of D-modules from
the point is an equivalence. -/
theorem isEquivalence_of_trivialFibrations {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
    (hY : trivialFibrations (deRham Y).proj) :
    InfinityCat.IsEquivalence (underlyingPullback (deRhamMap (toPoint Y))) := by
  refine (isEquivalence_toPoint_of_trivialFibrations
    (trivialFibrations_deRham _ trivialFibrations_point)).of_comp_left ?_
  rw [← underlyingPullback_comp]
  exact isEquivalence_toPoint_of_trivialFibrations hY

section Spec

variable {k : Type u} [CommRing k] [Algebra ℚ k] (A : Type u) [CommRing A] [Algebra k A]

/-- **D-modules on the spectrum of an algebra whose reduced quotient is the ground ring** are those
on the point. -/
theorem isEquivalence_spec_of_bijective
    (h : Function.Bijective (algebraMap k (A ⧸ nilradical A))) :
    InfinityCat.IsEquivalence (underlyingPullback
      (deRhamMap (toPoint (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) A))))) := by
  have hA : (animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (CommAlgCat.of k A)) = animatedAlgebras.ofAlgebra A := Subtype.ext
    ((SSet.diagramVertex_homOfVertex_eq _).symm.trans (congrArg SSet.diagramVertex
      ((homOfVertex_curry (algebraPointsMap k) _).trans (algebraPointsMap_const k _))))
  rw [← hA]
  refine isEquivalence_of_trivialFibrations (trivialFibrations_deRham_spec _ fun S hS => ?_)
  let e : k ≃ₐ[k] A ⧸ nilradical A := AlgEquiv.ofBijective (Algebra.ofId k _) h
  refine ⟨⟨⟨CommAlgCat.ofHom ((Algebra.ofId k S).comp
    (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k (nilradical A))))⟩, fun f =>
      CommAlgCat.hom_ext (AlgHom.ext fun a => ?_)⟩⟩
  obtain ⟨c, hc⟩ := e.surjective (Ideal.Quotient.mk _ a)
  have ha : a - algebraMap k A c ∈ nilradical A := Ideal.Quotient.eq.1 hc.symm
  have hf : f.hom a = algebraMap k S c := by
    rw [← f.hom.commutes, ← sub_eq_zero, ← map_sub]
    exact ((mem_nilradical.1 ha).map f.hom).eq_zero
  exact hf.trans (congrArg (algebraMap k S)
    ((e.symm_apply_apply c).symm.trans (congrArg e.symm hc)))

end Spec

/-- The pullback of D-modules from the point to the spectrum of the dual numbers is an
equivalence. -/
theorem isEquivalence_spec_dualNumber (k : Type u) [Field k] [CharZero k] :
    InfinityCat.IsEquivalence (underlyingPullback (deRhamMap
      (toPoint (Prestack.Spec (animatedAlgebras.ofAlgebra (k := k) (DualNumber k)))))) := by
  have : Nontrivial (DualNumber k ⧸ nilradical (DualNumber k)) :=
    Ideal.Quotient.nontrivial_iff.2 ((Ideal.ne_top_iff_one _).2 fun h => not_isNilpotent_one h)
  refine isEquivalence_spec_of_bijective _ ⟨(algebraMap k _).injective, fun a => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h : TrivSqZeroExt.inl a.fst - a = TrivSqZeroExt.inr (-a.snd) :=
    TrivSqZeroExt.ext (by simp) (by simp)
  refine ⟨a.fst, Ideal.Quotient.eq.2 (mem_nilradical.2 ⟨2, ?_⟩)⟩
  exact (congrArg (· ^ 2) h).trans ((sq _).trans (TrivSqZeroExt.inr_mul_inr k _ _))

end ComplementaryLemmas.ContractiblePrestack

end
