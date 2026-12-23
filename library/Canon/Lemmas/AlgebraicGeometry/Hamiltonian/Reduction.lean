/-
Hamiltonian reduction at zero of a Hamiltonian action of a smooth group.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Action
import Canon.Lemmas.InvariantTheory.Comodule.PoissonReduction

/-!
# Reduction at zero

For a Hamiltonian action of a smooth group `G` on `A` the ideal `I` spanned by the comoment map
is stable, and the functions whose classes modulo `I` are invariant are closed under the bracket
and bracket `I` into itself.  The invariants of `A ⧸ I` inherit the bracket and the Hamiltonian
actions of the groups whose actions commute with that of `G` and fix its comoment map, their
comoment maps being invariant.

## Main definitions

* `HamiltonianAction.zeroFibreIdeal`: the ideal of the zero fibre of the moment map.
* `HamiltonianAction.reducedAlgebra`: the invariants on the zero fibre.

## Main results

* `HamiltonianAction.exists_reducedBracket`: the reduced Poisson bracket.
* `HamiltonianAction.exists_residual`: the residual Hamiltonian action.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule

namespace HamiltonianAction

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
  {G K : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]

/-- The ideal of the zero fibre of the moment map. -/
def zeroFibreIdeal (d : HamiltonianAction P G) : Ideal A :=
  Ideal.span (Set.range d.comoment)

/-- The ideal of the zero fibre is stable. -/
theorem isStable_zeroFibreIdeal (d : HamiltonianAction P G) :
    d.coaction.IsStable (d.zeroFibreIdeal.restrictScalars ℂ) :=
  d.isAlgebraCoaction.isStable_span_of_forall_point <| by
    rintro g _ ⟨ξ, rfl⟩
    rw [← act_eq_reynolds, act_comoment_adjoint]
    exact Ideal.subset_span ⟨_, rfl⟩

/-- The invariants on the zero fibre. -/
def reducedAlgebra (d : HamiltonianAction P G) : Subalgebra ℂ (A ⧸ d.zeroFibreIdeal) :=
  (d.isAlgebraCoaction.isAlgebraCoaction_quotient _
    d.isStable_zeroFibreIdeal).invariantSubalgebra

/-- A point acts on a class through the representative. -/
theorem quotient_reynolds_mk (d : HamiltonianAction P G) (φ : G.functions →ₗ[ℂ] ℂ) (z : A) :
    (d.isAlgebraCoaction.quotient _ d.isStable_zeroFibreIdeal).reynolds φ
        (Ideal.Quotient.mk d.zeroFibreIdeal z) =
      Ideal.Quotient.mk d.zeroFibreIdeal (d.coaction.reynolds φ z) :=
  ((d.isAlgebraCoaction.isEquivariant_mk _ d.isStable_zeroFibreIdeal).reynolds_apply φ z).symm

/-- A class is invariant exactly when every point moves a representative within the ideal. -/
theorem mk_mem_reducedAlgebra (d : HamiltonianAction P G) {z : A} :
    Ideal.Quotient.mk d.zeroFibreIdeal z ∈ d.reducedAlgebra ↔
      ∀ g, d.act g z - z ∈ d.zeroFibreIdeal := by
  constructor
  · intro h g
    have h' : Ideal.Quotient.mk d.zeroFibreIdeal z ∈
        (d.isAlgebraCoaction.quotient _ d.isStable_zeroFibreIdeal).invariants := h
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, act_eq_reynolds, ← quotient_reynolds_mk,
      reynolds_point_of_mem_invariants _ g h', sub_self]
  · intro h
    refine mem_invariants_of_forall_point
      (P := d.isAlgebraCoaction.quotient _ d.isStable_zeroFibreIdeal) fun g ↦ ?_
    rw [quotient_reynolds_mk, ← act_eq_reynolds]
    exact Ideal.Quotient.eq.mpr (h g)

/-- An element with invariant class brackets the ideal of the zero fibre into itself. -/
theorem bracket_mem_zeroFibreIdeal (d : HamiltonianAction P G) {z : A}
    (hz : Ideal.Quotient.mk d.zeroFibreIdeal z ∈ d.reducedAlgebra) {i : A}
    (hi : i ∈ d.zeroFibreIdeal) : P.bracket z i ∈ d.zeroFibreIdeal := by
  refine P.bracket_mem_span ?_ hi
  rintro _ ⟨ξ, rfl⟩
  rw [P.bracket_swap, bracket_comoment_eq_infinitesimal, Ideal.neg_mem_iff]
  refine Ideal.Quotient.eq_zero_iff_mem.mp ?_
  exact (d.quotient_reynolds_mk _ z).symm.trans (infinitesimal_of_mem_invariants
    (d.isAlgebraCoaction.quotient _ d.isStable_zeroFibreIdeal) (isPointDerivation_toForm ξ) hz)

/-- The class of a bracket depends only on the classes, among those that are invariant. -/
theorem mk_bracket_congr (d : HamiltonianAction P G) {z z' w w' : A}
    (hz : Ideal.Quotient.mk d.zeroFibreIdeal z ∈ d.reducedAlgebra)
    (hw : Ideal.Quotient.mk d.zeroFibreIdeal w ∈ d.reducedAlgebra)
    (hzz : Ideal.Quotient.mk d.zeroFibreIdeal z = Ideal.Quotient.mk _ z')
    (hww : Ideal.Quotient.mk d.zeroFibreIdeal w = Ideal.Quotient.mk _ w') :
    Ideal.Quotient.mk d.zeroFibreIdeal (P.bracket z w) =
      Ideal.Quotient.mk _ (P.bracket z' w') := by
  rw [Ideal.Quotient.eq]
  rw [show P.bracket z w - P.bracket z' w' = P.bracket z (w - w') + P.bracket (z - z') w' by
    simp only [map_sub, LinearMap.sub_apply]; abel, P.bracket_swap (z - z') w']
  rw [hww] at hw
  exact add_mem (d.bracket_mem_zeroFibreIdeal hz (Ideal.Quotient.eq.mp hww))
    (neg_mem (d.bracket_mem_zeroFibreIdeal hw (Ideal.Quotient.eq.mp hzz)))

/-- A bracket of elements with invariant classes has invariant class. -/
theorem mk_bracket_mem (d : HamiltonianAction P G) {z w : A}
    (hz : Ideal.Quotient.mk d.zeroFibreIdeal z ∈ d.reducedAlgebra)
    (hw : Ideal.Quotient.mk d.zeroFibreIdeal w ∈ d.reducedAlgebra) :
    Ideal.Quotient.mk d.zeroFibreIdeal (P.bracket z w) ∈ d.reducedAlgebra := by
  refine d.mk_mem_reducedAlgebra.mpr fun g ↦ ?_
  rw [act_bracket_apply, ← Ideal.Quotient.eq]
  have hz' := Ideal.Quotient.eq.mpr (d.mk_mem_reducedAlgebra.mp hz g)
  have hw' := Ideal.Quotient.eq.mpr (d.mk_mem_reducedAlgebra.mp hw g)
  exact d.mk_bracket_congr (hz' ▸ hz) (hw' ▸ hw) hz' hw'

/-- The reduced Poisson bracket. -/
theorem exists_reducedBracket (d : HamiltonianAction P G) :
    ∃ Q : PoissonAlgebra ℂ d.reducedAlgebra, ∀ (x y : d.reducedAlgebra) (z w : A),
      Ideal.Quotient.mk d.zeroFibreIdeal z = x → Ideal.Quotient.mk d.zeroFibreIdeal w = y →
        (Q.bracket x y : A ⧸ d.zeroFibreIdeal) = Ideal.Quotient.mk _ (P.bracket z w) := by
  let S := d.reducedAlgebra.comap (Ideal.Quotient.mkₐ ℂ d.zeroFibreIdeal)
  let π : S →ₐ[ℂ] d.reducedAlgebra :=
    ((Ideal.Quotient.mkₐ ℂ d.zeroFibreIdeal).comp S.val).codRestrict _ fun z ↦ z.2
  have hπ : Function.Surjective π := fun x ↦ by
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective x.1
    exact ⟨⟨z, show Ideal.Quotient.mk d.zeroFibreIdeal z ∈ d.reducedAlgebra from hz ▸ x.2⟩,
      Subtype.ext hz⟩
  obtain ⟨Q, hQ⟩ := P.exists_mapOfSurjective S (fun z hz w hw ↦ d.mk_bracket_mem hz hw) π hπ
    fun z w hw ↦ Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr (d.bracket_mem_zeroFibreIdeal z.2
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hw))))
  refine ⟨Q, fun x y z w hz hw ↦ ?_⟩
  have hzS : z ∈ S := show Ideal.Quotient.mk d.zeroFibreIdeal z ∈ d.reducedAlgebra from hz ▸ x.2
  have hwS : w ∈ S := show Ideal.Quotient.mk d.zeroFibreIdeal w ∈ d.reducedAlgebra from hw ▸ y.2
  rw [show x = π ⟨z, hzS⟩ from Subtype.ext hz.symm, show y = π ⟨w, hwS⟩ from Subtype.ext hw.symm,
    hQ]
  rfl

/-- The invariants on the zero fibre are of finite type when there is a normalised integral. -/
theorem finiteType_reducedAlgebra [Algebra.FiniteType ℂ A] (d : HamiltonianAction P G)
    {μ : G.functions →ₗ[ℂ] ℂ} (hμ : IsNormalizedIntegral μ) :
    Algebra.FiniteType ℂ d.reducedAlgebra :=
  haveI : Algebra.FiniteType ℂ (A ⧸ d.zeroFibreIdeal) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ d.zeroFibreIdeal)
      Ideal.Quotient.mk_surjective
  (Subalgebra.fg_iff_finiteType _).mp (fg_invariantSubalgebra
    (d.isAlgebraCoaction.isAlgebraCoaction_quotient _ d.isStable_zeroFibreIdeal) hμ)

/-- The residual Hamiltonian action on the reduction. -/
theorem exists_residual [Algebra.Smooth ℂ K.functions] (d : HamiltonianAction P G)
    (b : HamiltonianAction P K) (hcomm : ∀ g g' x, d.act g (b.act g' x) = b.act g' (d.act g x))
    (hbd : ∀ g' ξ, b.act g' (d.comoment ξ) = d.comoment ξ)
    (hdb : ∀ g η, d.act g (b.comoment η) = b.comoment η)
    {Q : PoissonAlgebra ℂ d.reducedAlgebra}
    (hQ : ∀ (x y : d.reducedAlgebra) (z w : A),
      Ideal.Quotient.mk d.zeroFibreIdeal z = x → Ideal.Quotient.mk d.zeroFibreIdeal w = y →
        (Q.bracket x y : A ⧸ d.zeroFibreIdeal) = Ideal.Quotient.mk _ (P.bracket z w)) :
    ∃ c : HamiltonianAction Q K,
      (∀ g (x : d.reducedAlgebra) z, Ideal.Quotient.mk d.zeroFibreIdeal z = x →
        (c.act g x : A ⧸ d.zeroFibreIdeal) = Ideal.Quotient.mk _ (b.act g z)) ∧
      ∀ η, (c.comoment η : A ⧸ d.zeroFibreIdeal) = Ideal.Quotient.mk _ (b.comoment η) := by
  have hI' : b.coaction.IsStable (d.zeroFibreIdeal.restrictScalars ℂ) :=
    b.isAlgebraCoaction.isStable_span_of_forall_point <| by
      rintro g _ ⟨ξ, rfl⟩
      rw [← act_eq_reynolds, hbd]
      exact Ideal.subset_span ⟨_, rfl⟩
  have hq := b.isAlgebraCoaction.isAlgebraCoaction_quotient _ hI'
  have hS : (b.isAlgebraCoaction.quotient _ hI').IsStable
      (Subalgebra.toSubmodule d.reducedAlgebra) :=
    isStable_invariants_of_commute ((d.commutes b hcomm).quotient _ _ _ d.isStable_zeroFibreIdeal
      hI')
  let T := hq.restrict d.reducedAlgebra hS
  have hT : ∀ (φ : K.functions →ₗ[ℂ] ℂ) (x : d.reducedAlgebra) z,
      Ideal.Quotient.mk d.zeroFibreIdeal z = x →
        (T.reynolds φ x : A ⧸ d.zeroFibreIdeal) =
          Ideal.Quotient.mk _ (b.coaction.reynolds φ z) := fun φ x z hz ↦ by
    refine ((hq.isEquivariant_val _ hS).reynolds_apply φ x).trans ?_
    rw [show d.reducedAlgebra.val.toLinearMap x = Ideal.Quotient.mk _ z from hz.symm]
    exact ((b.isAlgebraCoaction.isEquivariant_mk _ hI').reynolds_apply φ z).symm
  let n : K.LieAlg →ₗ[ℂ] d.reducedAlgebra :=
    LinearMap.codRestrict (Subalgebra.toSubmodule d.reducedAlgebra)
      ((Ideal.Quotient.mkₐ ℂ d.zeroFibreIdeal).toLinearMap ∘ₗ b.comoment)
      fun η ↦ d.mk_mem_reducedAlgebra.mpr fun g ↦ by simp [hdb g η]
  have hn : ∀ η, (n η : A ⧸ d.zeroFibreIdeal) = Ideal.Quotient.mk _ (b.comoment η) :=
    fun η ↦ rfl
  refine ⟨⟨T, (hq.isAlgebraCoaction_restrict _ hS).coact_one,
    (hq.isAlgebraCoaction_restrict _ hS).coact_mul, fun g x y ↦ ?_, n, fun ξ η ↦ ?_,
    fun g η ↦ ?_, fun η x ↦ ?_⟩, fun g x z hz ↦ ?_, hn⟩
  · obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective x.1
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective y.1
    refine Subtype.ext ?_
    refine (hT _ _ _ (hQ x y z w hz hw).symm).trans ?_
    rw [← act_eq_reynolds, act_bracket_apply]
    exact (hQ _ _ _ _ ((act_eq_reynolds b g z).symm ▸ (hT _ x z hz).symm)
      ((act_eq_reynolds b g w).symm ▸ (hT _ y w hw).symm)).symm
  · refine Subtype.ext ?_
    rw [hn, b.comoment_lie]
    exact (hQ (n ξ) (n η) _ _ (hn ξ).symm (hn η).symm).symm
  · refine Subtype.ext ((hT _ _ _ (hn η).symm).trans ?_)
    rw [← act_eq_reynolds, act_comoment_adjoint, hn]
  · obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective x.1
    refine Subtype.ext ?_
    rw [hQ (n η) x _ z (hn η).symm hz, bracket_comoment_eq_infinitesimal]
    exact (hT _ x z hz).symm
  · rw [act_eq_reynolds, act_eq_reynolds]
    exact hT _ x z hz

end HamiltonianAction
