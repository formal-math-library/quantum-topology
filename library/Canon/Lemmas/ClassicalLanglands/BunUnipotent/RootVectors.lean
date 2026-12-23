import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Exponential
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.RadicalPresented

/-!
# Root vectors of the unipotent radical

The functions on the unipotent radical of a Borel subgroup of a connected reductive group have one
generator for each positive root. Its dual tangent vector spans the root line.

## Main results

* `HopfAlgebra.BorelTorus.existsUnique_degree_eq`: one generator for each positive root.
* `HopfAlgebra.BorelTorus.exists_smul_radicalTangent`: its dual tangent vector spans the root line.
-/

noncomputable section

universe u v

namespace HopfAlgebra.BorelTorus

open PositiveGradedBialgebra WithConv

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] [DecidableEq X] (P : BorelTorus k H X) [P.radical.IsHopfIdeal k]
  (hG : IsReductive k H) {deg : X →+ ℤ} {I : Type v}
  (G : Generators (k := k) (CharacterAction.conjugation P.isNormalised_radical).grading I)
  (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [DecidableEq X] in
/-- Convolution powers of tangent vectors of the radical. -/
theorem pow_toForm_radicalTangent (ξ : PointDerivation k (H ⧸ P.radical)) (n : ℕ) (f : H) :
    (toConv (PointDerivation.toForm k H (P.radicalTangent ξ)) ^ n).ofConv f =
      (toConv (PointDerivation.toForm k (H ⧸ P.radical) ξ) ^ n).ofConv
        (Ideal.Quotient.mk P.radical f) := by
  have h : toConv (PointDerivation.toForm k H (P.radicalTangent ξ)) ^ n =
      toConv ((toConv (PointDerivation.toForm k (H ⧸ P.radical) ξ) ^ n).ofConv ∘ₗ
        (Bialgebra.Quotient.mkBialgHom (R := k) P.radical).toCoalgHom.toLinearMap) := by
    induction n with
    | zero =>
      refine WithConv.ext (LinearMap.ext fun f => ?_)
      simp [LinearMap.convOne_def]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      exact (congrArg toConv (LinearMap.convMul_comp_coalgHom_distrib _ _ _)).symm
  exact congrArg (fun g => g.ofConv f) h

include hG hA in
/-- Every positive root is the degree of one generator. -/
theorem existsUnique_degree_eq [Finite I] {α : X} (hα : α ∈ P.positiveRoots) :
    ∃! i, G.degree i = α := by
  obtain ⟨-, -, -, h, -⟩ := P.exists_isPositiveGrading_radical hG
  have h₁ := G.finrank_degreeDerivations hA α
  rw [h α hα] at h₁
  obtain ⟨h₂, ⟨⟨i, hi⟩⟩⟩ := Nat.card_eq_one_iff_unique.1 h₁.symm
  exact ⟨i, hi, fun j hj => congrArg Subtype.val (h₂.elim ⟨j, hj⟩ ⟨i, hi⟩)⟩

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The dual tangent vector of a generator is a weight vector. -/
theorem radicalTangent_dualVector_mem (i : I) :
    P.radicalTangent (G.dualVector hA i) ∈ P.weightSpace (G.degree i) :=
  (P.mem_degreeDerivations_radical_iff _ _).1 (G.dualVector_mem hA i)

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The dual tangent vector of a generator is not zero. -/
theorem radicalTangent_dualVector_ne_zero (i : I) : P.radicalTangent (G.dualVector hA i) ≠ 0 :=
  (map_ne_zero_iff _ P.radicalTangent_injective).2 fun h => by
    simpa [h] using G.toForm_dualVector_self hA i

include hG hA in
/-- The degrees of the generators are positive roots. -/
theorem degree_mem_positiveRoots (i : I) : G.degree i ∈ P.positiveRoots := by
  obtain ⟨-, -, -, -, h⟩ := P.exists_isPositiveGrading_radical hG
  by_contra hi
  have h₁ := G.dualVector_mem hA i
  rw [h _ hi, Submodule.mem_bot] at h₁
  simpa [h₁] using G.toForm_dualVector_self hA i

include hG in
/-- The weight space of a generator is the line of its dual tangent vector. -/
theorem exists_smul_radicalTangent (i : I) {ξ : PointDerivation k H}
    (hξ : ξ ∈ P.weightSpace (G.degree i)) :
    ∃ c : k, c • P.radicalTangent (G.dualVector hA i) = ξ := by
  obtain rfl | hξ₀ := eq_or_ne ξ 0
  · exact ⟨0, zero_smul _ _⟩
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hG.exists_rootDecomposition P.torus_surjective fun _ hξ =>
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hG hξ
  have key {η : PointDerivation k H} (hη : η ∈ P.weightSpace (G.degree i)) (hη₀ : η ≠ 0) :
      ∃ j, R.root j = G.degree i ∧ η ∈ Submodule.span k {F.rootVec j} :=
    (F.eigen_cases hη₀ (P.mem_weightSpace_iff_forall_lie.1 hη)).resolve_left fun h =>
      G.degree_ne_zero i h.1
  obtain ⟨j, hj, h₁⟩ := key hξ hξ₀
  obtain ⟨j', hj', h₂⟩ := key (P.radicalTangent_dualVector_mem G hA i)
    (P.radicalTangent_dualVector_ne_zero G hA i)
  obtain rfl := R.root.injective (hj.trans hj'.symm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h₁
  obtain ⟨c', hc'⟩ := Submodule.mem_span_singleton.1 h₂
  have h₃ : c' ≠ 0 := fun h =>
    P.radicalTangent_dualVector_ne_zero G hA i (by rw [← hc', h, zero_smul])
  exact ⟨c / c', by rw [← hc', smul_smul, div_mul_cancel₀ _ h₃, hc]⟩

end HopfAlgebra.BorelTorus
