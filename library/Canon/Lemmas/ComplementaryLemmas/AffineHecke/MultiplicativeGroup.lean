/-
The multiplicative group as a connected reductive linear group.
-/
import Canon.AlgebraicGeometry.Group.Linear.Torus
import Canon.AlgebraicGeometry.Group.Representation
import Canon.Lemmas.AlgebraicGroup.ClosedEmbedding
import Canon.Lemmas.AlgebraicGroup.GeneralLinear

/-!
# The multiplicative group is reductive

The multiplicative group over a field acts faithfully on the line by homotheties. So it is a linear
group. It is smooth, connected and commutative, hence its own Borel subgroup, and it has no unipotent
point but the identity, hence is reductive.

## Main results

* `ComplementaryLemmas.BasicAffine.isClosedEmbedding_homotheties`: the action on the line is faithful.
* `ComplementaryLemmas.BasicAffine.isReductive_multiplicativeGroup`: the group is reductive.
* `ComplementaryLemmas.BasicAffine.isBorel_whole`: it is its own Borel subgroup.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry.AffineGroupScheme Module.GeneralLinearBasis

namespace ComplementaryLemmas.BasicAffine

universe u

variable (K : Type u) [Field K]

/-- The multiplicative group acts on the line by homotheties. -/
def homotheties : Representation (multiplicativeGroup K) K where
  app R := GrpCat.ofHom (homothety K R)
  naturality R _ φ := GrpCat.hom_ext (MonoidHom.ext fun u : Rˣ => (map_homothety φ.hom u).symm)

/-- This representation is faithful. -/
theorem isClosedEmbedding_homotheties : IsClosedEmbedding (homotheties K) := by
  rw [isClosedEmbedding_iff_surjective _ (multiplicativeGroupCorepresentableBy K)
    (corep (Module.Basis.singleton (Fin 1) K))]
  let A := MonoidAlgebra K (Multiplicative ℤ)
  let u : Aˣ := (multiplicativeGroupCorepresentableBy K).homEquiv (𝟙 (CommAlgCat.of K A))
  let f : CoordRing K 1 →ₐ[K] A :=
    (points K 1 A).symm (matEquiv (Module.Basis.singleton (Fin 1) K) A (homothety K A u))
  change Function.Surjective f
  have hu : (u : A) ∈ f.range :=
    ⟨_, points_symm_matEquiv_homothety_false (Module.Basis.singleton (Fin 1) K) A u 0 0⟩
  have hu' : ((u⁻¹ : Aˣ) : A) ∈ f.range :=
    ⟨_, points_symm_matEquiv_homothety_true (Module.Basis.singleton (Fin 1) K) A u 0 0⟩
  have hn (n : ℤ) : ((u ^ n : Aˣ) : A) ∈ f.range := by
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · simpa using pow_mem hu n
    · simpa using pow_mem hu' n
  rw [← AlgHom.range_eq_top, eq_top_iff]
  intro p _
  induction p using MonoidAlgebra.induction_on with
  | of n =>
    let χ := ((MonoidAlgebra.lift K A (Multiplicative ℤ)).symm (AlgHom.id K A)).toHomUnits
    have h : ((χ n : Aˣ) : A) ∈ f.range := by
      rw [χ.apply_mint]
      exact hn n.toAdd
    exact h
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | smul c x hx => exact Subalgebra.smul_mem _ (hx trivial) c

theorem isLinear_multiplicativeGroup : IsLinear (multiplicativeGroup K) :=
  ⟨K, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, homotheties K,
    isClosedEmbedding_homotheties K⟩

theorem isSmooth_multiplicativeGroup : IsSmooth (multiplicativeGroup K) := by
  let e := CommAlgCat.algEquivOfIso (multiplicativeGroupCorepresentableBy K).isoCoreprX
  have h : Algebra.IsGeometricallyReduced K (MonoidAlgebra K (Multiplicative ℤ)) := by
    rw [Algebra.isGeometricallyReduced_field_iff]
    exact isReduced_of_injective (MonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K))
      (MonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K)).injective
  exact ⟨Algebra.FiniteType.equiv
    (inferInstanceAs (Algebra.FiniteType K (MonoidAlgebra K (Multiplicative ℤ)))) e,
    .of_injective e.symm.toAlgHom e.symm.injective⟩

theorem isConnected_multiplicativeGroup : IsConnected (multiplicativeGroup K) := by
  let e := PrimeSpectrum.homeomorphOfRingEquiv
    (CommAlgCat.algEquivOfIso (multiplicativeGroupCorepresentableBy K).isoCoreprX).toRingEquiv
  exact e.connectedSpace_iff.mp inferInstance

theorem isReductive_multiplicativeGroup [PerfectField K] :
    AlgebraicGroup.IsReductive (multiplicativeGroup K) := by
  refine ⟨(isSmooth_multiplicativeGroup K).1, (isSmooth_multiplicativeGroup K).2,
    fun I H _ _ _ _ hu => (Subgroup.eq_bot_iff_forall _).2 fun h hh => ?_⟩
  let F := AlgebraicClosure K
  have : Nontrivial (TensorProduct K F K) :=
    (Algebra.TensorProduct.rid K K F).toEquiv.nontrivial
  have hn : IsNilpotent (algebraMap F (Module.End F (TensorProduct K F K))
      (Units.val (α := F) h - 1)) := by
    rw [map_sub, map_one]
    exact hu h hh K (homotheties K)
  exact Units.ext (sub_eq_zero.1 ((IsNilpotent.map_iff (algebraMap F _).injective).1 hn).eq_zero)

/-- The multiplicative group is its own Borel subgroup. -/
def whole : ClosedSubgroup (multiplicativeGroup K) where
  group := multiplicativeGroup K
  ι := 𝟙 _
  isClosedEmbedding := isClosedEmbedding_id _

theorem isBorel_whole : (whole K).IsBorel :=
  ⟨isSmooth_multiplicativeGroup K, isConnected_multiplicativeGroup K,
    Group.isSolvable_of_comm fun a b => @mul_comm (AlgebraicClosure K)ˣ _ a b,
    fun _ _ _ _ _ _ x _ => ⟨x, rfl⟩⟩

end ComplementaryLemmas.BasicAffine
