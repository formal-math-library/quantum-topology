import Canon.Lemmas.ComplementaryLemmas.MicroSupport.AffineSpace
import Canon.Lemmas.ComplementaryLemmas.SingularSupport.MicroSupport

/-!
# The singular support of a constant sheaf on affine space

## Main results

* `ComplementaryLemmas.AllSheaves.singSupp_constantSheaf`: it is the zero section.
-/

universe w

open AlgebraicGeometry CategoryTheory DerivedCategory MicrolocalSheaf
open ComplementaryLemmas.AffineScheme
open TopCat.Sheaf.Microlocal

noncomputable section

namespace ComplementaryLemmas

attribute [local instance] sectionAlgebra

variable {Y : Over (Spec (.of ℂ))} [IsAffine Y.left] {n : ℕ}
  (ε : MvPolynomial (Fin n) ℂ ≃ₐ[ℂ] Γ(Y.left, ⊤))

omit [IsAffine Y.left] in
/-- The coordinates generate the algebra of functions on affine space. -/
theorem adjoin_coordinate : Algebra.adjoin ℂ (Set.range fun i => ε (.X i)) = ⊤ := by
  have h : MvPolynomial.aeval (fun i => ε (.X i)) = ε.toAlgHom :=
    MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ i
  rw [Algebra.adjoin_range_eq_range_aeval, h, AlgHom.range_eq_top]
  exact ε.surjective

/-- Every vector is the vector of coordinates of a complex point of affine space. -/
theorem surjective_affineMap : Function.Surjective (affineMap fun i => ε (.X i)) := fun v =>
  ⟨(CotangentVector.AffineSpace.point ε v).toComplexPoint, (globalTuple_toComplexPoint _ _).trans
    (funext fun i => (CotangentVector.AffineSpace.valueHom_point ε v (.X i)).trans
      (MvPolynomial.eval_X i))⟩

variable {e : Type} [Field e]
  [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} e) X)]

include ε in
/-- The singular support of a constant sheaf on affine space is the zero section. -/
theorem AllSheaves.singSupp_constantSheaf (A : ModuleCat.{0} e) [Nontrivial A] :
    singSupp ((singleFunctor _ 0).obj (constantSheafObj e _ A) :
      Scheme.AllSheaves.{w} e Y.left Y.hom) = CotangentVector.zeroSection Y := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro ⟨y, ξ⟩ h
    obtain ⟨c, rfl⟩ := CotangentVector.exists_eq_sum_differentialAt
      (CotangentVector.AffineSpace.span_D_coordinate ε) y ξ
    rw [mem_singSupp_iff_mem_microSupport (adjoin_coordinate ε)] at h
    have hc : realCovector c = 0 := eq_zero_of_mem_microSupport_pushforward _
      (surjective_affineMap ε) ⟨0, 0, fun x i hi => (moduleStalk e x).map_isZero
        (hi.elim (fun hi => isZero_of_isGE _ 0 i hi) fun hi => isZero_of_isLE _ 0 i hi)⟩ isOpen_univ
          (isLocallyConstantOn_homology_constantSheafObj _ A) trivial h
    obtain rfl : c = 0 := realCovector_injective (hc.trans realCovector_zero.symm)
    change ∑ i, (0 : Fin n → ℂ) i • differentialAt (ε (.X i)) y trivial = 0
    exact Finset.sum_eq_zero fun i _ => zero_smul ℂ _
  · rintro ⟨y, ξ⟩ (h : ξ = 0)
    subst h
    exact zero_mem_singSupp (n := 0) (not_isZero_stalk_constantSheafObj
      (X := .of (Scheme.ComplexPoints (R := ℂ) Y.left Y.hom)) A y.toComplexPoint)

end ComplementaryLemmas
