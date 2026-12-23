/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Cluster.TropicalSemifield
import Canon.Lemmas.Cluster.CoefficientTransfer.Products
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.RingTheory.AlgebraicIndependent.Defs
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# A seed whose coefficients are further variables

An algebraically independent family of labels and boundary elements in a field is the image of the
cluster and the generators of the tropical semifield of a seed with any exchange matrix and any
matrix of coefficient exponents.

## Main results

* `Cluster.linearIndependent_prod_zpow`: Laurent monomials in an algebraically independent family.
* `Cluster.exists_seed_of_algebraicIndependent`: the seed.
* `Cluster.SemifieldSeed.laurentEval_mem_span_of_map`,
  `Cluster.SemifieldSeed.linearIndependent_laurentEval_of_map`: integer combinations with
  monomials in the boundary weights at such a seed.
-/

noncomputable section

namespace Cluster

open ClusterAlgebra MvPolynomial

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {K : Type*} [Field K]

/-- The Laurent monomials in an algebraically independent family are independent. -/
theorem linearIndependent_prod_zpow {σ : Type*} [Fintype σ] {w : σ → K}
    (hw : AlgebraicIndependent ℤ w) :
    LinearIndependent ℤ fun k : σ → ℤ => ∏ l, w l ^ k l := by
  classical
  rw [linearIndependent_iff']
  intro s g hg k hk
  let N : σ → ℕ := fun l => ∑ k ∈ s, (k l).natAbs
  let ex : (σ → ℤ) → σ →₀ ℕ := fun k =>
    Finsupp.equivFunOnFinite.symm fun l => (k l + N l).toNat
  have hex : ∀ k ∈ s, ∀ l, ((k l + N l).toNat : ℤ) = k l + N l := fun k hk l => by
    have : (k l).natAbs ≤ N l :=
      Finset.single_le_sum (f := fun k : σ → ℤ => (k l).natAbs) (fun _ _ => Nat.zero_le _) hk
    omega
  let p : MvPolynomial σ ℤ := ∑ k ∈ s, monomial (ex k) (g k)
  have hp : aeval w p = 0 := by
    have hterm : ∀ k ∈ s, aeval w (monomial (ex k) (g k)) =
        (g k • ∏ l, w l ^ k l) * ∏ l, w l ^ (N l : ℤ) := fun k hk => by
      rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun l => by simp), smul_mul_assoc,
        ← Finset.prod_mul_distrib, zsmul_eq_mul]
      congr 1
      refine Finset.prod_congr rfl fun l _ => ?_
      rw [← zpow_add₀ (hw.ne_zero l), ← hex k hk l, zpow_natCast]
      simp [ex]
    simp only [p, map_sum]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hg, zero_mul]
  have h0 : p = 0 := hw (hp.trans (map_zero _).symm)
  have hc := congrArg (coeff (ex k)) h0
  simp only [p, coeff_sum, coeff_monomial, coeff_zero] at hc
  rw [Finset.sum_eq_single_of_mem k hk] at hc
  · simpa using hc
  · intro k' hk' hne
    rw [if_neg fun he => hne (funext fun l => ?_)]
    have h := congrArg (fun f => ((f l : ℕ) : ℤ)) he
    simp only [ex, Finsupp.equivFunOnFinite_symm_apply_apply] at h
    rw [hex k' hk' l, hex k hk l] at h
    omega

/-- **An algebraically independent family of labels is the image of a seed** with any exchange
matrix, whose coefficients are any monomials in the boundary elements. -/
theorem exists_seed_of_algebraicIndependent {w : ι ⊕ κ → K} (hw : AlgebraicIndependent ℤ w)
    {B : Matrix ι ι ℤ} (hB : B.IsSkewSymmetrizable) (C : Matrix κ ι ℤ) :
    ∃ (S : SemifieldSeed (FreeTropicalSemifield κ)
        (AmbientField (FreeTropicalSemifield κ) ι) ι)
      (f : AmbientField (FreeTropicalSemifield κ) ι →+* K),
      S.B = B ∧ (∀ j, S.y j = ∏ s, FreeTropicalSemifield.generator s ^ C s j) ∧
        (∀ i, f (S.x i) = w (Sum.inl i)) ∧
        (∀ p : FreeTropicalSemifield κ,
          f (SemifieldSeed.coeff p) = ∏ s, w (Sum.inr s) ^ (Multiplicative.toAdd p) s) ∧
        IsTropicalSemifield (P := FreeTropicalSemifield κ) FreeTropicalSemifield.generator := by
  classical
  let P := FreeTropicalSemifield κ
  let R := MvPolynomial ι (MonoidAlgebra ℤ P)
  let b : P →* K :=
    { toFun := fun p => ∏ s, w (Sum.inr s) ^ (Multiplicative.toAdd p) s
      map_one' := by simp
      map_mul' := fun p q => by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun s _ => zpow_add₀ (hw.ne_zero _) _ _ }
  let ψ : MonoidAlgebra ℤ P →+* K := (MonoidAlgebra.lift ℤ K P b).toRingHom
  let Φ : R →+* K := eval₂Hom ψ fun i => w (Sum.inl i)
  let e : (ι →₀ ℕ) × P → ι ⊕ κ → ℤ := fun m =>
    Sum.elim (fun i => (m.1 i : ℤ)) fun s => (Multiplicative.toAdd m.2) s
  have he : Function.Injective e := fun m m' h => Prod.ext
    (Finsupp.ext fun i => Nat.cast_inj.1 (congrFun h (Sum.inl i)))
    (Multiplicative.toAdd.injective (Finsupp.ext fun s => congrFun h (Sum.inr s)))
  have hli := (linearIndependent_prod_zpow hw).comp e he
  have hΦ : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero _).2 fun p hp => ?_
    have hsum : ∑ m ∈ p.support.sigma (fun d => (p.coeff d).coeff.support),
        (p.coeff m.1).coeff m.2 • ∏ l, w l ^ e (m.1, m.2) l = 0 := by
      rw [← hp]
      conv_rhs => rw [p.as_sum]
      rw [map_sum, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [eval₂Hom_monomial]
      conv_rhs => rw [← MonoidAlgebra.sum_coeff_single (p.coeff d)]
      rw [Finsupp.sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp [ψ, b, e, Fintype.prod_sum_type, Finsupp.prod_fintype, zsmul_eq_mul, mul_assoc,
        mul_comm (∏ i, w (Sum.inl i) ^ d i)]
    refine MvPolynomial.ext _ _ fun d => ?_
    rw [coeff_zero, ← MonoidAlgebra.coeff_eq_zero]
    refine Finsupp.ext fun q => ?_
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hne
    let sp := (p.support.sigma fun d => (p.coeff d).coeff.support).image fun m => (m.1, m.2)
    have h := linearIndependent_iff'.1 hli sp (fun m => (p.coeff m.1).coeff m.2) (by
      rw [Finset.sum_image fun m _ m' _ h => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact Sigma.ext h1 (heq_of_eq h2)]
      exact hsum) (d, q)
      (Finset.mem_image.2 ⟨⟨d, q⟩, Finset.mem_sigma.2 ⟨mem_support_iff.2 fun h => hne (by
        simp [h]), Finsupp.mem_support_iff.2 hne⟩, rfl⟩)
    exact hne h
  let F := AmbientField P ι
  let f : F →+* K := IsFractionRing.lift (A := R) hΦ
  have hf : ∀ r : R, f (algebraMap R F r) = Φ r := IsFractionRing.lift_algebraMap hΦ
  have haeval : ∀ r : R, aeval (AmbientField.var : ι → F) r = algebraMap R F r := fun r => by
    induction r using MvPolynomial.induction_on with
    | C a => rw [aeval_C, ← algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X]; rfl
  have hx : AlgebraicIndependent (MonoidAlgebra ℤ P) (AmbientField.var : ι → F) :=
    (injective_iff_map_eq_zero _).2 fun r hr =>
      IsFractionRing.injective R F (((haeval r).symm.trans hr).trans (map_zero _).symm)
  refine ⟨{ x := AmbientField.var
            y := fun j => ∏ s, FreeTropicalSemifield.generator s ^ C s j
            B := B
            algebraicIndependent := hx
            generates := ?_
            skewSymmetrizable := hB }, f, rfl, fun _ => rfl, fun i => ?_, fun p => ?_,
    ⟨MulEquiv.refl _, fun _ => rfl, fun _ _ => rfl⟩⟩
  · set Z := Subfield.closure
      (Set.range (algebraMap (MonoidAlgebra ℤ P) F) ∪ Set.range (AmbientField.var : ι → F))
    have hZ : ∀ r : R, algebraMap R F r ∈ Z := fun r => by
      induction r using MvPolynomial.induction_on with
      | C a =>
        rw [← algebraMap_eq, ← IsScalarTower.algebraMap_apply]
        exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul]
        exact mul_mem hp (Subfield.subset_closure (Or.inr ⟨i, rfl⟩))
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨u, v, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    exact div_mem (hZ u) (hZ v)
  · exact (hf _).trans (eval₂Hom_X' _ _ i)
  · refine (congrArg f (IsScalarTower.algebraMap_apply (MonoidAlgebra ℤ P) R F _)).trans ?_
    refine (hf _).trans ((eval₂Hom_C _ _ _).trans ?_)
    show ψ (MonoidAlgebra.single p 1) = _
    simp [ψ, b]

namespace SemifieldSeed

variable {F : Type*} [Field F] [Algebra (MonoidAlgebra ℤ (FreeTropicalSemifield κ)) F]
  (S : SemifieldSeed (FreeTropicalSemifield κ) F ι) (f : F →+* K) {b : κ → K}
  (hf : ∀ p : FreeTropicalSemifield κ, f (coeff p) = ∏ s, b s ^ (Multiplicative.toAdd p) s)
  {J : Type*} {v : J → K} {D : J → AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))}
  {r : J → FreeTropicalSemifield κ} (hv : ∀ j, v j = f (coeff (r j) * S.laurentEval (D j)))

include hf hv in
/-- An integer combination of monomials in the boundary weights times the values is a combination
over the coefficients at the seed. -/
theorem laurentEval_mem_span_of_map {X : AddMonoidAlgebra ℤ ((ι → ℤ) × (ι → ℤ))}
    {q : FreeTropicalSemifield κ}
    (hX : f (coeff q * S.laurentEval X) ∈ Submodule.span ℤ
      (Set.range fun t : J × (κ → ℤ) => (∏ s, b s ^ t.2 s) * v t.1)) :
    S.laurentEval X ∈ Submodule.span (MonoidAlgebra ℤ (FreeTropicalSemifield κ))
      (Set.range fun j => S.laurentEval (D j)) := by
  set N := Submodule.span (MonoidAlgebra ℤ (FreeTropicalSemifield κ))
    (Set.range fun j => S.laurentEval (D j))
  have hle : Submodule.span ℤ (Set.range fun t : J × (κ → ℤ) => (∏ s, b s ^ t.2 s) * v t.1) ≤
      (N.restrictScalars ℤ).map f.toAddMonoidHom.toIntLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨j, k⟩, rfl⟩
    refine Submodule.mem_map.2
      ⟨coeff (Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm k) * r j) *
        S.laurentEval (D j), ?_, ?_⟩
    · rw [coeff_mul_eq_smul]
      exact N.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
    · simp [map_mul, hf, hv, mul_assoc]
  obtain ⟨x, hx, hfx⟩ := hle hX
  have hmem : coeff q⁻¹ * x ∈ N := by
    rw [coeff_mul_eq_smul]
    exact N.smul_mem _ hx
  rwa [show x = coeff q * S.laurentEval X from f.injective hfx, ← mul_assoc, ← map_mul,
    inv_mul_cancel, map_one, one_mul] at hmem

include hf hv in
/-- **Independence of the monomials in the boundary weights times the values is independence over
the coefficients at the seed.** -/
theorem linearIndependent_laurentEval_of_map
    (h : LinearIndependent ℤ fun t : J × (κ → ℤ) => (∏ s, b s ^ t.2 s) * v t.1) :
    LinearIndependent (MonoidAlgebra ℤ (FreeTropicalSemifield κ))
      fun j => S.laurentEval (D j) := by
  refine linearIndependent_of_coeff_mul
    (LinearIndependent.of_comp f.toAddMonoidHom.toIntLinearMap ?_)
  let e : J × FreeTropicalSemifield κ → J × (κ → ℤ) := fun t =>
    (t.1, ⇑(Multiplicative.toAdd (t.2 * (r t.1)⁻¹)))
  have he : Function.Injective e := by
    rintro ⟨j, q⟩ ⟨j', q'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 := Multiplicative.toAdd.injective (DFunLike.coe_injective h2)
    obtain rfl : j = j' := h1
    exact Prod.ext rfl (mul_right_cancel h3)
  have heq : (fun t : J × FreeTropicalSemifield κ => f (coeff t.2 * S.laurentEval (D t.1))) =
      (fun t : J × (κ → ℤ) => (∏ s, b s ^ t.2 s) * v t.1) ∘ e := funext fun t => by
    show f _ = (∏ s, _) * v t.1
    rw [hv, ← hf, ← map_mul f, ← mul_assoc, ← map_mul, inv_mul_cancel_right]
  have h' := h.comp e he
  rw [← heq] at h'
  exact h' 

end SemifieldSeed

end Cluster
