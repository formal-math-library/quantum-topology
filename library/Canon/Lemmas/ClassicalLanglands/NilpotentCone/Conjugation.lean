/-
The nilpotent cone as the saturation of a nilradical, and its irreducibility.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Density
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.FaithfulComodule
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.NilpotentConjugate
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.RootExponentials
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.InvariantTheory.Restriction.Image

/-!
# The nilpotent cone is the saturation of a nilradical

Let `G = Spec H` be connected reductive in characteristic zero.  An element of the nilpotent cone
lies in the derived algebra and has nilpotent bracket, so it is conjugate into the span `n` of the
positive root vectors; conversely the elements of `n` and their conjugates are nilpotent.  So the
cone is the image of `G × n`, and its vanishing ideal is prime.

## Main results

* `HopfAlgebra.IsReductive.mem_derivedSeries_of_mem_nilpotentCone`: the semisimple part of `g`.
* `HopfAlgebra.IsReductive.nilpotentCone_eq`: the cone is `Ad G · n`.
* `HopfAlgebra.IsReductive.isPrime_vanishingIdeal_nilpotentCone`: it is irreducible.
-/

noncomputable section

open WithConv Module CategoryTheory

universe u v

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type v} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The nilpotent cone is stable under the adjoint representation. -/
theorem lieAdjointRepresentation_mem_nilpotentCone (g : WithConv (H →ₐ[k] k))
    {ξ : PointDerivation k H} (hξ : ξ ∈ nilpotentCone k H) :
    lieAdjointRepresentation k H g ξ ∈ nilpotentCone k H := fun M => by
  rw [LinearMap.isNilpotent_iff_charpoly, charpoly_action_adjointRepresentation]
  exact (LinearMap.isNilpotent_iff_charpoly _).1 (hξ M)

omit [Algebra.FiniteType k H] in
/-- The sums of eigenvectors of positive integral eigenvalue of a bracket lie in the cone. -/
theorem mem_nilpotentCone_of_mem_iSup_pos (h : PointDerivation k H) {ξ : PointDerivation k H}
    (hξ : ξ ∈ ⨆ (z : ℤ) (_ : 0 < z),
      (LieAlgebra.ad k (PointDerivation k H) h).maxGenEigenspace (z : k)) :
    ξ ∈ nilpotentCone k H := fun M => by
  rw [action_eq_lieAction]
  exact LieModule.isNilpotent_toEnd_of_mem_iSup_pos k (M := M) h hξ

variable [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The derived algebra acts without trace. -/
theorem trace_lieAction_eq_zero_of_mem_derivedSeries (M : FDComod k H) {ξ : PointDerivation k H}
    (hξ : ξ ∈ LieAlgebra.derivedSeries k (PointDerivation k H) 1) :
    LinearMap.trace k M (FDComod.lieAction M ξ) = 0 := by
  rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
    LieAlgebra.derivedSeriesOfIdeal_zero, ← LieSubmodule.mem_toSubmodule,
    LieSubmodule.lieIdeal_oper_eq_linear_span'] at hξ
  induction hξ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, -, b, -, rfl⟩ := hx
    rw [LieHom.map_lie, Ring.lie_def, map_sub, LinearMap.trace_mul_comm, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul c x _ hx => rw [map_smul, map_smul, hx, smul_zero]

include hH in
/-- An element of the cone lies in the derived algebra: its central part acts on each simple
representation by a scalar without trace. -/
theorem IsReductive.mem_derivedSeries_of_mem_nilpotentCone {ξ : PointDerivation k H}
    (hξ : ξ ∈ nilpotentCone k H) : ξ ∈ LieAlgebra.derivedSeries k (PointDerivation k H) 1 := by
  have hcompl := LieAlgebra.isCompl_center_derivedSeries_of_radical_eq_center hH.radical_eq_center
  obtain ⟨c, hc, x, hx, rfl⟩ := (LieSubmodule.mem_sup _ _ ξ).1
    (hcompl.sup_eq_top ▸ LieSubmodule.mem_top ξ)
  suffices c = 0 by rw [this, zero_add]; exact hx
  refine hH.eq_zero_of_forall_simple fun Z hZ => ?_
  obtain ⟨a, ha⟩ := hH.exists_lieAction_eq_smul_of_mem_center hc Z
  have hca : FDComod.lieAction Z c = a • (1 : Module.End k Z) := LinearMap.ext fun z => ha z
  have htr := (LinearMap.isNilpotent_trace_of_isNilpotent (hξ Z)).eq_zero
  rw [action_eq_lieAction, map_add, map_add, trace_lieAction_eq_zero_of_mem_derivedSeries Z hx,
    add_zero, hca, map_smul, LinearMap.trace_one, smul_eq_mul] at htr
  rw [hca, (mul_eq_zero.1 htr).resolve_right (Nat.cast_ne_zero.2 (FDComod.finrank_ne_zero_of_simple Z)),
    zero_smul]

variable {c : Submodule k (PointDerivation k H)} {m : ℕ} {e : Fin m → PointDerivation k H}
  {α : Fin m → Dual k c} {r : ℕ} {n : Submodule k (PointDerivation k H)}

include hH in
/-- **The nilpotent cone is the saturation of the nilradical `n`.** -/
theorem IsReductive.nilpotentCone_eq (hc : LieAlgebra.IsRootSpanned c e α) (b : Basis (Fin r) k c)
    (hint : ∀ l i, ∃ z : ℤ, α l (b i) = z)
    (hW : ∀ x : c, (∀ l, ∃ z : ℤ, z ≠ 0 ∧ α l x = z) → ∃ g, ∃ x' : c,
      lieAdjointRepresentation k H g (x : PointDerivation k H) = x' ∧
        ∀ l, (∃ z : ℤ, 0 < z ∧ α l x' = z) → e l ∈ n)
    (h : PointDerivation k H) (hn : n ≤ ⨆ (z : ℤ) (_ : 0 < z),
      (LieAlgebra.ad k (PointDerivation k H) h).maxGenEigenspace (z : k)) :
    nilpotentCone k H =
      {ξ | ∃ g, ∃ η ∈ n, lieAdjointRepresentation k H g η = ξ} := by
  refine Set.Subset.antisymm (fun ξ hξ => ?_) ?_
  · obtain ⟨g, hg⟩ := hc.exists_conj_mem hasExponentials_adjointRepresentation
      (fun g x y => PointDerivation.adjoint_bracket g.ofConv x y) hH.radical_eq_center b hint hW
      (hH.mem_derivedSeries_of_mem_nilpotentCone hξ) (isNilpotent_ad_of_mem_nilpotentCone hξ)
    exact ⟨g⁻¹, _, hg, Representation.inv_self_apply _ _ _⟩
  · rintro _ ⟨g, η, hη, rfl⟩
    exact lieAdjointRepresentation_mem_nilpotentCone g (mem_nilpotentCone_of_mem_iSup_pos h (hn hη))

end HopfAlgebra

namespace HopfAlgebra

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

omit [CharZero k] [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Every linear form on the Lie algebra is the evaluation at a function. -/
theorem exists_toForm_apply_eq (l : Dual k (PointDerivation k H)) :
    ∃ f : H, ∀ ξ, PointDerivation.toForm k H ξ f = l ξ := by
  let ev : H →ₗ[k] Dual k (PointDerivation k H) := (PointDerivation.toForm k H).flip
  have hbot : ev.range.dualCoannihilator = ⊥ := (Submodule.eq_bot_iff _).2 fun ξ hξ =>
    PointDerivation.ext fun f => by
      rw [map_zero, LinearMap.zero_apply]
      exact (Submodule.mem_dualCoannihilator ξ).1 hξ _ ⟨f, rfl⟩
  obtain ⟨f, hf⟩ : l ∈ ev.range := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := ev.range), hbot,
      Submodule.dualAnnihilator_bot]
    exact Submodule.mem_top
  exact ⟨f, fun ξ => LinearMap.congr_fun hf ξ⟩

/-- The image of `G × n` under the adjoint action has prime vanishing ideal in coordinates. -/
theorem isPrime_vanishingIdeal_saturation {ι : Type*} [Fintype ι]
    (b : Basis ι k (PointDerivation k H)) (n : Submodule k (PointDerivation k H)) :
    (MvPolynomial.vanishingIdeal k (b.equivFun ''
      {ξ | ∃ g, ∃ η ∈ n, lieAdjointRepresentation k H g η = ξ})).IsPrime := by
  have : IsDomain H := isDomain_of_connectedSpace k H
  choose f hf using fun i => exists_toForm_apply_eq (b.coord i)
  let v := Module.finBasis k n
  let Φ : ι → MvPolynomial (Fin (finrank k n)) H := fun i =>
    ∑ j, MvPolynomial.C (adjointCoefficient (v j : PointDerivation k H) (f i)) * MvPolynomial.X j
  have hΦ : ∀ (g : H →ₐ[k] k) (y : Fin (finrank k n) → k),
      (fun i => MvPolynomial.eval₂ g.toRingHom y (Φ i)) =
        b.equivFun (lieAdjointRepresentation k H (toConv g) (v.equivFun.symm y : n)) := fun g y => by
    funext i
    have he : b.equivFun (lieAdjointRepresentation k H (toConv g) (v.equivFun.symm y : n)) i =
        PointDerivation.toForm k H (PointDerivation.adjoint g (v.equivFun.symm y : n)) (f i) := by
      rw [hf]
      rfl
    rw [he, Basis.equivFun_symm_apply, MvPolynomial.eval₂_sum]
    simp only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smul_eq_mul, mul_comm (y j)]
      exact congrArg (· * y j) (apply_adjointCoefficient g _ _)
  convert MvPolynomial.isPrime_vanishingIdeal_range_eval₂ (k := k) Φ using 2
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨g, η, hη, rfl⟩, rfl⟩
    exact ⟨(g.ofConv, v.equivFun ⟨η, hη⟩), by
      simp only [hΦ, toConv_ofConv, LinearEquiv.symm_apply_apply]⟩
  · rintro _ ⟨⟨g, y⟩, rfl⟩
    exact ⟨_, ⟨toConv g, _, (v.equivFun.symm y).2, rfl⟩, (hΦ g y).symm⟩

/-- **The nilpotent cone is irreducible.** -/
theorem IsReductive.isPrime_vanishingIdeal_nilpotentCone (hH : IsReductive k H)
    {c : Submodule k (PointDerivation k H)} {m : ℕ} {e : Fin m → PointDerivation k H}
    {α : Fin m → Dual k c} {r : ℕ} {n : Submodule k (PointDerivation k H)}
    (hc : LieAlgebra.IsRootSpanned c e α) (bc : Basis (Fin r) k c)
    (hint : ∀ l i, ∃ z : ℤ, α l (bc i) = z)
    (hW : ∀ x : c, (∀ l, ∃ z : ℤ, z ≠ 0 ∧ α l x = z) → ∃ g, ∃ x' : c,
      lieAdjointRepresentation k H g (x : PointDerivation k H) = x' ∧
        ∀ l, (∃ z : ℤ, 0 < z ∧ α l x' = z) → e l ∈ n)
    (h : PointDerivation k H) (hn : n ≤ ⨆ (z : ℤ) (_ : 0 < z),
      (LieAlgebra.ad k (PointDerivation k H) h).maxGenEigenspace (z : k))
    {ι : Type*} [Fintype ι] (b : Basis ι k (PointDerivation k H)) :
    (MvPolynomial.vanishingIdeal k (b.equivFun '' nilpotentCone k H)).IsPrime := by
  rw [hH.nilpotentCone_eq hc bc hint hW h hn]
  exact isPrime_vanishingIdeal_saturation b n

end HopfAlgebra
