/-
The twisted intersection form of a compact 4-manifold with boundary, on its twisted homology.
-/
import Canon.Lemmas.CassonGordon.Proofs.TwistedDuality.Perfect
import Canon.Lemmas.CassonGordon.Twisted.Cohomology
import Canon.Lemmas.CassonGordon.Twisted.TorsionClasses
import Canon.Lemmas.Checks.Knot.CassonGordonWitt
import Canon.Lemmas.Knot.IntersectionMatrixBasis
import Canon.Lemmas.LinearAlgebra.FractionFieldForm
import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The twisted intersection form on twisted homology

The twisted intersection matrices of a compact oriented 4-manifold with boundary are read on
relative cocycles.  Here they are seen to be the matrices of a form on the twisted homology of
degree two over the rational functions: the cap with a fundamental cycle is an isomorphism, and the
value of the form on two classes is the value on the second one of a relative cocycle dual to the
first.

## Main definitions

* `Knot.CassonGordon.IsDual`: a class is dual to a relative cocycle.

## Main results

* `Knot.CassonGordon.exists_basis_iff`: relative cocycles are a basis exactly when the classes dual
  to them are one.
* `Knot.CassonGordon.exists_twistedHomology_form`: the form and its matrices.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open scoped LaurentPolynomial Manifold ContDiff TensorProduct

noncomputable section

namespace Knot.CassonGordon

open IsTwistedIntersectionMatrix
open FarTopology.CG.Anchor (twistedCap TwistedHomology functional functional_mk
  linearCombination_twistedCap twistedBoundary_twistedCap)
open Checks.CassonGordonTau (RationalFunctions involution involution_algebraMap
  involution_involution)

/-- A sesquilinear form with a hermitian matrix in a basis is hermitian. -/
theorem isSymm_of_basis {V ι : Type*} [AddCommGroup V] [Module RationalFunctions V] [Fintype ι]
    {B : V →ₛₗ[involution] V →ₗ[RationalFunctions] RationalFunctions}
    (v : Module.Basis ι RationalFunctions V)
    (h : ∀ i j, involution (B (v i) (v j)) = B (v j) (v i)) : B.IsSymm := by
  refine ⟨fun x y => ?_⟩
  rw [← v.sum_repr x, ← v.sum_repr y]
  simp only [map_sum, LinearMap.sum_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_mul,
    involution_involution, h, RingHom.id_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

variable {W : Type} [TopologicalSpace W] {m : ℕ} {a : singularCochain W (ZMod m × ℤ) 1}
  {z : singularChain W 4}

section Relative

variable {S : Set W} (ha : a ∈ singularCocyclesB ℤ W (ZMod m × ℤ) 1)
  (hz : singularChainBoundary W 4 z ∈ singularChainsIn W S 3)
include ha hz

/-- The intersection number of a cocycle with a relative coboundary is zero. -/
theorem twistedPairing_eq_zero_of_mem_twistedCoboundaries
    {φ ψ : singularCochain W ℂ[T;T⁻¹] 2} (hφ : φ ∈ twistedCoboundaries S a)
    (hψ : twistedCoboundary a ψ = 0) : twistedPairing a z ψ φ = 0 := by
  obtain ⟨η, hη, rfl⟩ := hφ
  have hS : twistedCoboundary a η ∈ relativeCochains ℤ W ℂ[T;T⁻¹] S 2 :=
    mem_relativeCochains_iff_forall.2 fun σ hσ => by
      have h := fun f : Fin 2 → Fin 3 =>
        mem_relativeCochains_iff_forall.1 hη _ (forall_toMap_reindex_mem hσ f)
      rw [← reindex_id σ, twistedCoboundary_one, h, h, h, mul_zero, sub_zero, add_zero]
  rw [← conjugate_conjugate (twistedPairing a z ψ _), conjugate_twistedPairing ha hz hS
    (twistedCoboundary_twistedCoboundary ha η) hψ,
    twistedPairing_twistedCoboundary_left ha hz hη hψ, conjugate_zero]

/-- The cap of a relative cocycle is a cycle. -/
theorem twistedCap_mem_ker {φ : singularCochain W ℂ[T;T⁻¹] 2} (hφ : φ ∈ twistedCocycles S a) :
    twistedCap a z φ ∈ LinearMap.ker (twistedBoundary (multiplier a) 2) :=
  twistedBoundary_twistedCap ha hz hφ.1 hφ.2

end Relative

variable [ChartedSpace (EuclideanHalfSpace 4) W]

variable (a z) in
/-- A class of twisted homology is dual to a relative cocycle when every cocycle has on it the value
of its intersection number with that one. -/
def IsDual (φ : singularCochain W ℂ[T;T⁻¹] 2) (x : TwistedHomology a) : Prop :=
  φ ∈ twistedCocycles ((𝓡∂ 4).boundary W) a ∧
    ∀ ψ (hψ : twistedCoboundary a ψ = 0), functional hψ x = twistedPairing a z ψ φ

/-- Duality is conjugate linear. -/
theorem IsDual.sum {ι : Type*} [Fintype ι] {φ : ι → singularCochain W ℂ[T;T⁻¹] 2}
    {y : ι → TwistedHomology a} (h : ∀ i, IsDual a z (φ i) (y i)) (b : ι → ℂ[T;T⁻¹]) :
    IsDual a z (∑ i, b i • φ i) (∑ i, conjugate (b i) • y i) := by
  refine ⟨sum_mem (S := cocyclesModule ((𝓡∂ 4).boundary W) a) fun i _ =>
    (cocyclesModule _ a).smul_mem (b i) (h i).1, fun ψ hψ => ?_⟩
  rw [map_sum, twistedPairing_sum_right]
  simp only [map_smul, (h _).2 _ hψ, smul_eq_mul]

/-- Duality respects differences of multiples. -/
theorem IsDual.smul_sub {φ ψ : singularCochain W ℂ[T;T⁻¹] 2} {x y : TwistedHomology a}
    (h : IsDual a z φ x) (h' : IsDual a z ψ y) (c : ℂ[T;T⁻¹]) :
    IsDual a z (c • φ - ψ) (conjugate c • x - y) := by
  have h1 := IsDual.sum (φ := ![φ, ψ]) (y := ![x, y]) (Fin.forall_fin_two.2 ⟨h, h'⟩) ![c, -1]
  have h2 : conjugate (-1) = -1 := (map_neg conjugateHom 1).trans (congrArg _ (map_one _))
  simpa [Fin.sum_univ_two, h2, ← sub_eq_add_neg] using h1

variable [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W}

/-- Every relative cocycle has a dual class. -/
theorem exists_isDual_right (ha : a ∈ singularCocyclesB ℤ W (ZMod m × ℤ) 1)
    (hz : Manifold.IsFundamentalCycle oW z) {φ : singularCochain W ℂ[T;T⁻¹] 2}
    (hφ : φ ∈ twistedCocycles ((𝓡∂ 4).boundary W) a) : ∃ x, IsDual a z φ x :=
  have h := twistedCap_mem_ker ha hz.2.1 hφ
  ⟨Submodule.Subquotient.mk h, hφ, fun ψ hψ =>
    (functional_mk hψ ⟨_, h⟩).trans (linearCombination_twistedCap a z ψ φ)⟩

variable [T2Space W] [CompactSpace W] (ha : a ∈ singularCocyclesB ℤ W (ZMod m × ℤ) 1)
  (hz : Manifold.IsFundamentalCycle oW z)
include ha hz

/-- Every class has a dual relative cocycle. -/
theorem exists_isDual_left (x : TwistedHomology a) : ∃ φ, IsDual a z φ x := by
  obtain ⟨n, hn, rfl⟩ := x.exists_mk
  obtain ⟨φ, hφ, h⟩ := exists_twistedPairing_eq hz ha hn
  exact ⟨φ, hφ, fun ψ hψ => (functional_mk hψ ⟨n, hn⟩).trans (h ψ hψ).symm⟩

variable [NeZero m]

/-- A class vanishes over the rational functions exactly when the relative cocycle dual to it
does. -/
theorem IsDual.one_tmul_eq_zero_iff {φ : singularCochain W ℂ[T;T⁻¹] 2} {x : TwistedHomology a}
    (h : IsDual a z φ x) : (1 : RationalFunctions) ⊗ₜ[ℂ[T;T⁻¹]] x = 0 ↔
      ∃ s : ℂ[T;T⁻¹], s ≠ 0 ∧ s • φ ∈ twistedCoboundaries ((𝓡∂ 4).boundary W) a := by
  have : IsManifold (𝓡∂ 4) 1 W := .of_le (n := ∞) (by simp)
  have : CompactSpace ((𝓡∂ 4).boundary W) :=
    isCompact_iff_compactSpace.1 ((𝓡∂ 4).isClosed_boundary (n := 1) one_ne_zero).isCompact
  refine ⟨fun h0 => exists_smul_mem_twistedCoboundaries (convexModel_manifold (𝓡∂ 4)) ha
    (convexModel_boundary_halfSpace (n := 4) (W := W)) fun c hc =>
      linearCombination_eq_zero_of_twistedPairing hz ha h.1 (fun ψ hψ =>
        (h.2 ψ hψ).symm.trans (TensorProduct.dual_eq_zero h0 (functional hψ))) hc,
    fun ⟨s, hs, hsφ⟩ => ?_⟩
  obtain ⟨n, hn, rfl⟩ := x.exists_mk
  refine one_tmul_eq_zero_of_forall_cocycle (convexModel_manifold (𝓡∂ 4)) ha _ hn fun ψ hψ => ?_
  have h1 := twistedPairing_eq_zero_of_mem_twistedCoboundaries ha hz.2.1 hsφ hψ
  have h2 := twistedPairing_sum_right (a := a) (z := z) (Finset.univ : Finset Unit) (fun _ => s) ψ
    fun _ => φ
  simp only [Finset.univ_unique, Finset.sum_singleton] at h2
  rw [h2, ← h.2 ψ hψ] at h1
  exact (mul_eq_zero.1 h1).resolve_left fun h3 => hs (by
    rw [← conjugate_conjugate s, h3, conjugate_zero])

variable {k : ℕ} {φ : Fin k → singularCochain W ℂ[T;T⁻¹] 2} {y : Fin k → TwistedHomology a}

/-- Relative cocycles are a basis over the rational functions exactly when the classes dual to them
are one. -/
theorem exists_basis_iff (h : ∀ i, IsDual a z (φ i) (y i)) :
    ((∀ ψ ∈ twistedCocycles ((𝓡∂ 4).boundary W) a, ∃ (c : ℂ[T;T⁻¹]) (b : Fin k → ℂ[T;T⁻¹]),
        c ≠ 0 ∧ (fun σ => c * ψ σ - ∑ i, b i * φ i σ) ∈
          twistedCoboundaries ((𝓡∂ 4).boundary W) a) ∧
      ∀ b : Fin k → ℂ[T;T⁻¹], (fun σ => ∑ i, b i * φ i σ) ∈
        twistedCoboundaries ((𝓡∂ 4).boundary W) a → b = 0) ↔
    ∃ v : Module.Basis (Fin k) RationalFunctions
      (RationalFunctions ⊗[ℂ[T;T⁻¹]] TwistedHomology a), ∀ i, v i = 1 ⊗ₜ y i := by
  have hne : ∀ {c : ℂ[T;T⁻¹]}, c ≠ 0 → conjugate c ≠ 0 := fun {c} hc h => hc (by
    rw [← conjugate_conjugate c, h, conjugate_zero])
  have hsum : ∀ b : Fin k → ℂ[T;T⁻¹], (fun σ => ∑ i, b i * φ i σ) = ∑ i, b i • φ i := fun b =>
    funext fun σ => by simp
  have hsub : ∀ (c : ℂ[T;T⁻¹]) (b : Fin k → ℂ[T;T⁻¹]) (ψ : singularCochain W ℂ[T;T⁻¹] 2),
      (fun σ => c * ψ σ - ∑ i, b i * φ i σ) = c • ψ - ∑ i, b i • φ i := fun c b ψ =>
    funext fun σ => by simp
  simp only [hsum, hsub]
  refine ⟨fun ⟨hspan, hind⟩ => TensorProduct.exists_basis_eq
    (Fintype.linearIndependent_iff.2 fun b hb => ?_) fun x => ?_,
    fun ⟨v, hv⟩ => ⟨fun ψ hψ => ?_, fun b hb => ?_⟩⟩
  · simp only [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum] at hb
    have h1 := IsDual.sum h fun i => conjugate (b i)
    simp only [conjugate_conjugate] at h1
    obtain ⟨s, hs, hsφ⟩ := (h1.one_tmul_eq_zero_iff ha hz).1 hb
    have h2 := hind (fun i => s * conjugate (b i)) (by
      simpa only [Finset.smul_sum, smul_smul] using hsφ)
    exact fun i => by_contra fun h => mul_ne_zero hs (hne h) (congrFun h2 i)
  · obtain ⟨ψ, hψ⟩ := exists_isDual_left ha hz x
    obtain ⟨c, b, hc, hcb⟩ := hspan ψ hψ.1
    refine ⟨conjugate c, fun i => conjugate (b i), hne hc, ?_⟩
    have h1 := ((hψ.smul_sub (IsDual.sum h b) c).one_tmul_eq_zero_iff ha hz).2
      ⟨1, one_ne_zero, by rwa [one_smul]⟩
    simpa only [TensorProduct.tmul_sub, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
      sub_eq_zero] using h1
  · obtain ⟨x, hx⟩ := exists_isDual_right ha hz hψ
    obtain ⟨c, b, hc, hcb⟩ :=
      Submodule.exists_smul_eq_sum_of_mem_span (L := ℂ[T;T⁻¹]) (v.mem_span (1 ⊗ₜ x))
    have h1 := hx.smul_sub (IsDual.sum h fun i => conjugate (b i)) (conjugate c)
    simp only [conjugate_conjugate] at h1
    obtain ⟨s, hs, hsφ⟩ := (h1.one_tmul_eq_zero_iff ha hz).1 (by
      simp only [TensorProduct.tmul_sub, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
        sub_eq_zero, hcb, hv])
    refine ⟨s * conjugate c, fun i => s * conjugate (b i), mul_ne_zero hs (hne hc), ?_⟩
    simpa only [_root_.smul_sub, Finset.smul_sum, smul_smul] using hsφ
  · have h1 := ((IsDual.sum h b).one_tmul_eq_zero_iff ha hz).2 ⟨1, one_ne_zero, by rwa [one_smul]⟩
    have h2 := Fintype.linearIndependent_iff.1 v.linearIndependent
      (fun i => algebraMap ℂ[T;T⁻¹] RationalFunctions (conjugate (b i))) (by
        simpa only [TensorProduct.tmul_sum, TensorProduct.tmul_smul, algebraMap_smul, hv] using h1)
    exact funext fun i => by_contra fun h => hne h
      (IsFractionRing.injective _ RationalFunctions ((h2 i).trans (map_zero _).symm))

/-- **The twisted intersection form.**  Twisted homology over the rational functions has a hermitian
form, whose value on two classes is that of a relative cocycle dual to the first on the second.  The
twisted intersection matrices are exactly its matrices in the bases that consist of classes. -/
theorem exists_twistedHomology_form :
    ∃ B : RationalFunctions ⊗[ℂ[T;T⁻¹]] TwistedHomology a →ₛₗ[involution]
        RationalFunctions ⊗[ℂ[T;T⁻¹]] TwistedHomology a →ₗ[RationalFunctions] RationalFunctions,
      B.IsSymm ∧
      (∀ φ x (h : IsDual a z φ x) x', B (1 ⊗ₜ x) (1 ⊗ₜ x') =
        algebraMap ℂ[T;T⁻¹] RationalFunctions (functional h.1.2 x')) ∧
      ∀ (k : ℕ) (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]), Knot.IsTwistedIntersectionMatrix oW a z A ↔
        ∃ (y : Fin k → TwistedHomology a) (v : Module.Basis (Fin k) RationalFunctions
            (RationalFunctions ⊗[ℂ[T;T⁻¹]] TwistedHomology a)), (∀ i, v i = 1 ⊗ₜ y i) ∧
          ∀ i j, B (v i) (v j) = algebraMap ℂ[T;T⁻¹] RationalFunctions (A i j) := by
  have : IsManifold (𝓡∂ 4) 1 W := .of_le (n := ∞) (by simp)
  have : CompactSpace ((𝓡∂ 4).boundary W) :=
    isCompact_iff_compactSpace.1 ((𝓡∂ 4).isClosed_boundary (n := 1) one_ne_zero).isCompact
  obtain ⟨k₀, A₀, -, -, φ₀, hφ₀, -, hbasis⟩ := exists_isTwistedIntersectionMatrix
    (convexModel_manifold (𝓡∂ 4)) ha (convexModel_boundary_halfSpace (n := 4) (W := W)) z
  choose y₀ hy₀ using fun i => exists_isDual_right ha hz (hφ₀ i)
  obtain ⟨v₀, hv₀⟩ := (exists_basis_iff ha hz hy₀).1 hbasis
  obtain ⟨B, hB₀⟩ := TensorProduct.exists_form_eq involution v₀ fun i => functional (hy₀ i).1.2
  have hB : ∀ φ x (h : IsDual a z φ x) x', B (1 ⊗ₜ x) (1 ⊗ₜ x') =
      algebraMap ℂ[T;T⁻¹] RationalFunctions (functional h.1.2 x') := fun φ x h x' => by
    obtain ⟨c, b, hc, hcb⟩ := hbasis.1 φ h.1
    have h0 : (fun σ => c * φ σ - ∑ i, b i * φ₀ i σ) = c • φ - ∑ i, b i • φ₀ i :=
      funext fun σ => by simp
    rw [h0] at hcb
    have h1 : conjugate c • (1 : RationalFunctions) ⊗ₜ[ℂ[T;T⁻¹]] x =
        ∑ i, conjugate (b i) • v₀ i := by
      have h2 := ((h.smul_sub (IsDual.sum hy₀ b) c).one_tmul_eq_zero_iff ha hz).2
        ⟨1, one_ne_zero, by rwa [one_smul]⟩
      simpa only [TensorProduct.tmul_sub, TensorProduct.tmul_sum, TensorProduct.tmul_smul,
        sub_eq_zero, hv₀] using h2
    have h2 := B.map_algebraMap_mul_eq_sum h1 (1 ⊗ₜ x')
    simp only [involution_algebraMap, conjugate_conjugate, hB₀, ← map_mul, ← map_sum] at h2
    have h3 : c * functional h.1.2 x' = ∑ i, b i * functional (hy₀ i).1.2 x' := by
      obtain ⟨ψ, hψ⟩ := exists_isDual_left ha hz x'
      obtain ⟨η, hη, he⟩ := hcb
      have h4 := twistedPairing_sum_left (a := a) (z := z) Finset.univ ![c, -1]
        ![φ, ∑ i, b i • φ₀ i] ψ
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, neg_smul, one_smul,
        ← sub_eq_add_neg, ← he, twistedPairing_twistedCoboundary_left ha hz.2.1 hη hψ.1.2,
        twistedPairing_sum_left, neg_mul, one_mul] at h4
      simp only [hψ.2 _ h.1.2, hψ.2 _ (hy₀ _).1.2]
      exact sub_eq_zero.1 h4.symm
    rw [← h3, map_mul] at h2
    exact mul_left_cancel₀ (fun h0 => hc
      (IsFractionRing.injective _ RationalFunctions (h0.trans (map_zero _).symm))) h2
  refine ⟨B, isSymm_of_basis v₀ fun i j => ?_, hB, fun k A =>
    ⟨fun ⟨_, _, _, _, _, φ, hφ, hA, hbasis⟩ => ?_, fun ⟨y, v, hv, hA⟩ => ?_⟩⟩
  · rw [hv₀, hv₀, hB _ _ (hy₀ i), hB _ _ (hy₀ j), (hy₀ j).2, (hy₀ i).2, involution_algebraMap,
      conjugate_twistedPairing ha hz.2.1 (hφ₀ j).1 (hφ₀ j).2 (hφ₀ i).2]
  · choose y hy using fun i => exists_isDual_right ha hz (hφ i)
    obtain ⟨v, hv⟩ := (exists_basis_iff ha hz hy).1 hbasis
    refine ⟨y, v, hv, fun i j => ?_⟩
    rw [hv, hv, hB _ _ (hy i), (hy j).2, hA]
  · choose φ hφ using fun i => exists_isDual_left ha hz (y i)
    refine ⟨‹_›, ‹_›, hz, NeZero.pos m, ha, φ, fun i => (hφ i).1, fun i j => ?_,
      (exists_basis_iff ha hz hφ).2 ⟨v, hv⟩⟩
    refine IsFractionRing.injective _ RationalFunctions ?_
    rw [← hA, hv, hv, hB _ _ (hφ i), (hφ j).2]

end Knot.CassonGordon
