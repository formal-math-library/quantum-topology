import Canon.DerivedGeometry.QuasiSmooth.SingularityIdeal

/-!
# The locus of the singularity ideal

Let `φ` be a map from `U = Spec R` to affine space.  The singularity ideal cuts out the covectors at
the zeros of `φ` whose pullback along `φ` is zero.

## Main results

* `DerivedGeometry.singularityIdeal_le_ker_iff_forall_derivation`.
-/

universe u v w

open MvPolynomial

namespace DerivedGeometry

/-- **The locus of the singularity ideal**: a pair `(z, ξ)` with values in `S`, of a zero `z` of `φ`
and a covector `ξ`, lies on it exactly if the pullback `∑ ξ_i dφ_i` of the covector vanishes on
every tangent vector of `U` at `z`, a derivation of `R` with values in `S`. -/
theorem singularityIdeal_le_ker_iff_forall_derivation (k : Type u) [CommRing k] {R : Type v}
    [CommRing R] [Algebra k R] [Module.Projective R Ω[R⁄k]] {ι : Type w} [Fintype ι] (φ : ι → R)
    {S : Type*} [CommRing S] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    (g : MvPolynomial ι (R ⧸ Ideal.span (Set.range φ)) →+* S)
    (hg : ∀ r, g (C (Ideal.Quotient.mk _ r)) = algebraMap R S r) :
    singularityIdeal k φ ≤ RingHom.ker g ↔
      ∀ D : Derivation k R S, ∑ i, g (X i) * D (φ i) = 0 := by
  classical
  simp only [singularityIdeal, Ideal.span_le, Set.range_subset_iff, SetLike.mem_coe,
    RingHom.mem_ker, map_sum, map_mul, hg]
  refine ⟨fun h D => ?_, fun h D => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans
    (h ((Algebra.linearMap R S).compDer D))⟩
  obtain ⟨s, hs⟩ := Module.projective_def'.1 (inferInstance : Module.Projective R Ω[R⁄k])
  let d := KaehlerDifferential.D k R
  let T := Finset.univ.biUnion fun i => (s (d (φ i))).support
  have hD (i : ι) : D (φ i) =
      ∑ ω ∈ T, algebraMap R S (s (d (φ i)) ω) * D.liftKaehlerDifferential ω := by
    have hd : Finsupp.linearCombination R id (s (d (φ i))) = d (φ i) :=
      LinearMap.congr_fun hs (d (φ i))
    refine (D.liftKaehlerDifferential_comp_D _).symm.trans ((congrArg _ hd.symm).trans ?_)
    rw [Finsupp.linearCombination_apply, map_finsuppSum]
    refine (Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem
      (fun i => (s (d (φ i))).support) (Finset.mem_univ i)) _ fun ω _ => by simp).trans ?_
    exact Finset.sum_congr rfl fun ω _ => by rw [map_smul, Algebra.smul_def]; rfl
  simp only [hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ω _ => ?_
  have hω := h (((Finsupp.lapply ω).comp s).compDer d)
  refine Eq.trans ?_ ((congrArg (· * D.liftKaehlerDifferential ω) hω).trans (zero_mul _))
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

end DerivedGeometry
