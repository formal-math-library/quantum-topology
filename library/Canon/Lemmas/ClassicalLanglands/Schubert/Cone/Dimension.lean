/-
Dimensions of irreducible closed sets and of images of polynomial maps.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Cone.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Dimension in affine space

The dimension of irreducible closed sets is strictly monotone, and the closure of the image of
`kᵐ` under a polynomial map is irreducible of dimension at most `m`, and exactly `m` when the map
is injective.

## Main results

* `AffineVariety.dimNat_lt`: strict monotonicity.
* `AffineVariety.dimNat_closure_range_le`: images are at most as large as their source.
* `AffineVariety.dimNat_closure_range_eq`: injective images are exactly as large.
-/

open MvPolynomial TopologicalSpace

namespace AffineVariety

variable {k : Type*} [Field k] {σ τ : Type*}

attribute [local instance] zariskiTopology

/-- The dimension of a subset of affine space as a natural number, zero for the empty set. -/
noncomputable def dimNat (Z : Set (σ → k)) : ℕ := ((topologicalKrullDim Z).unbotD 0).toNat

/-- Evaluating a substituted polynomial. -/
theorem eval_aeval (Φ : τ → MvPolynomial σ k) (x : σ → k) (p : MvPolynomial τ k) :
    eval x (aeval Φ p) = eval (fun i => eval x (Φ i)) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add F G hF hG => rw [map_add, map_add, map_add, hF, hG]
  | mul_X F i hF => rw [map_mul, map_mul, map_mul, hF, aeval_X, eval_X]

/-- A polynomial map is continuous. -/
theorem continuous_polynomialMap (Φ : τ → MvPolynomial σ k) :
    Continuous fun (x : σ → k) i => eval x (Φ i) := by
  refine continuous_iff_isClosed.2 fun Z hZ => ?_
  obtain ⟨S, rfl⟩ := (isClosed_iff_isAlgebraicSet _).1 hZ
  refine (isClosed_iff_isAlgebraicSet _).2 ⟨aeval Φ '' S, Set.ext fun x => ?_⟩
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.forall_mem_image, eval_aeval]

variable [IsAlgClosed k] [Finite σ]

/-- The natural dimension of a non-empty closed set is its dimension. -/
theorem topologicalKrullDim_eq_dimNat {Z : Set (σ → k)} (hZ : IsClosed Z) (hne : Z.Nonempty) :
    topologicalKrullDim Z = (dimNat Z : WithBot ℕ∞) := by
  obtain ⟨n, hn⟩ := exists_natCast_eq_topologicalKrullDim hZ hne
  rw [dimNat, hn]
  rfl

/-- The natural dimension of an irreducible closed set is the dimension of its coordinate ring. -/
theorem ringKrullDim_eq_dimNat {Z : Set (σ → k)} (hZ : IsClosed Z) (hne : Z.Nonempty) :
    ringKrullDim (MvPolynomial σ k ⧸ vanishingIdeal k Z) = (dimNat Z : WithBot ℕ∞) := by
  rw [← topologicalKrullDim_eq hZ, topologicalKrullDim_eq_dimNat hZ hne]

/-- The dimension of irreducible closed sets is strictly monotone. -/
theorem dimNat_lt {C D : Set (σ → k)} (hCc : IsClosed C) (hCi : IsIrreducible C)
    (hDc : IsClosed D) (hDi : IsIrreducible D) (h : C ⊂ D) : dimNat C < dimNat D := by
  have := isPrime_vanishingIdeal hCi
  have := isPrime_vanishingIdeal hDi
  have hle : vanishingIdeal k D ≤ vanishingIdeal k C := vanishingIdeal_anti_mono (k := k) h.le
  set q := (vanishingIdeal k C).map (Ideal.Quotient.mk (vanishingIdeal k D))
  have : q.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hle
  have hq : q ≠ ⊥ := fun hq => h.ne <| by
    rw [← zeroLocus_vanishingIdeal hCc, ← zeroLocus_vanishingIdeal hDc]
    refine congrArg (zeroLocus k) (le_antisymm ?_ hle)
    rwa [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker] at hq
  have hdim := Algebra.FiniteType.height_add_ringKrullDim_quotient k q
  rw [ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hle),
    ringKrullDim_eq_dimNat hCc hCi.nonempty, ringKrullDim_eq_dimNat hDc hDi.nonempty] at hdim
  have h1 : 1 ≤ q.height := by rwa [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 (q.height_ne_top (Ideal.IsPrime.ne_top ‹_›))
  rw [← hm] at hdim h1
  have h2 : m + dimNat C = dimNat D := by exact_mod_cast hdim
  have h3 : 1 ≤ m := by exact_mod_cast h1
  omega

/-- The dimension of irreducible closed sets is monotone. -/
theorem dimNat_mono {C D : Set (σ → k)} (hCc : IsClosed C) (hCi : IsIrreducible C)
    (hDc : IsClosed D) (hDi : IsIrreducible D) (h : C ⊆ D) : dimNat C ≤ dimNat D := by
  rcases h.eq_or_ssubset with rfl | h'
  · exact le_rfl
  · exact (dimNat_lt hCc hCi hDc hDi h').le

/-- The zeros of a polynomial on an irreducible closed set have dimension at least one less
around each irreducible closed set inside. -/
theorem exists_superset_dimNat_le {C D : Set (σ → k)} (hCc : IsClosed C) (hCi : IsIrreducible C)
    (f : MvPolynomial σ k) (hDi : IsIrreducible D) (hDC : D ⊆ C)
    (hDf : ∀ x ∈ D, eval x f = 0) :
    ∃ E, IsClosed E ∧ IsIrreducible E ∧ D ⊆ E ∧ E ⊆ {x ∈ C | eval x f = 0} ∧
      dimNat C ≤ dimNat E + 1 := by
  obtain ⟨E, hEc, hEi, hDE, hE, hdim⟩ := exists_superset_dim_le hCc hCi f hDi hDC hDf
  rw [topologicalKrullDim_eq_dimNat hCc hCi.nonempty,
    topologicalKrullDim_eq_dimNat hEc hEi.nonempty] at hdim
  exact ⟨E, hEc, hEi, hDE, hE, by exact_mod_cast hdim⟩

omit [Finite σ] in
/-- Affine space is irreducible. -/
theorem isIrreducible_univ [Finite τ] : IsIrreducible (Set.univ : Set (τ → k)) := by
  have : (⊥ : Ideal (MvPolynomial τ k)).IsPrime := Ideal.isPrime_bot
  simpa using isIrreducible_zeroLocus (⊥ : Ideal (MvPolynomial τ k))

section Image

variable [Finite τ] (Φ : σ → MvPolynomial τ k)

omit [Finite σ] in
/-- The image of affine space under a polynomial map is irreducible. -/
theorem isIrreducible_range : IsIrreducible (Set.range fun (x : τ → k) i => eval x (Φ i)) := by
  rw [← Set.image_univ]
  exact isIrreducible_univ.image _ (continuous_polynomialMap Φ).continuousOn

omit [IsAlgClosed k] [Finite σ] [Finite τ] in
/-- The vanishing ideal of the image of a polynomial map is its kernel. -/
theorem vanishingIdeal_range [Infinite k] :
    vanishingIdeal k (Set.range fun (x : τ → k) i => eval x (Φ i)) =
        RingHom.ker (aeval (R := k) Φ) := by
  ext p
  rw [RingHom.mem_ker, mem_vanishingIdeal_iff]
  refine ⟨fun hp => MvPolynomial.funext fun x => ?_, ?_⟩
  · rw [eval_aeval, map_zero, ← aeval_apply_eq_eval]
    exact hp _ ⟨x, rfl⟩
  · rintro hp _ ⟨x, rfl⟩
    rw [aeval_apply_eq_eval, ← eval_aeval, hp, map_zero]

/-- The coordinate ring of the image closure, as the quotient by the kernel. -/
theorem ringKrullDim_ker_aeval :
    ringKrullDim (MvPolynomial σ k ⧸ RingHom.ker (aeval (R := k) Φ)) =
      (dimNat (closure (Set.range fun (x : τ → k) i => eval x (Φ i))) : WithBot ℕ∞) := by
  rw [← ringKrullDim_eq_dimNat isClosed_closure (isIrreducible_range Φ).closure.nonempty]
  have h : RingHom.ker (aeval (R := k) Φ) =
      vanishingIdeal k (closure (Set.range fun (x : τ → k) i => eval x (Φ i))) := by
    rw [← vanishingIdeal_range, closure_eq]
    exact ((zeroLocus_vanishingIdeal_galoisConnection (k := k) (K := k) (σ := σ)).u_l_u_eq_u
      _).symm
  exact ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq h)

/-- The closure of the image of affine space has at most its dimension. -/
theorem dimNat_closure_range_le :
    dimNat (closure (Set.range fun (x : τ → k) i => eval x (Φ i))) ≤ Nat.card τ := by
  have hinj := Ideal.kerLiftAlg_injective (aeval (R := k) Φ)
  have hdom : IsDomain (MvPolynomial σ k ⧸ RingHom.ker (aeval (R := k) Φ)) :=
    hinj.isDomain (Ideal.kerLiftAlg (aeval (R := k) Φ)).toRingHom
  obtain ⟨n, hn, hn'⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k
    (A := MvPolynomial σ k ⧸ RingHom.ker (aeval (R := k) Φ))
  rw [ringKrullDim_ker_aeval] at hn'
  have hle := lift_trdeg_le_of_injective (Ideal.kerLiftAlg (aeval (R := k) Φ)) hinj
  rw [hn, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_natCast, ← Nat.cast_card,
    Cardinal.lift_natCast, Cardinal.lift_natCast, Nat.cast_le] at hle
  have h2 : dimNat (closure (Set.range fun (x : τ → k) i => eval x (Φ i))) = n := by
    exact_mod_cast hn'
  omega

/-- The closure of the image of affine space under an injective polynomial map has its
dimension. -/
theorem dimNat_closure_range_eq (hinj : Function.Injective fun (x : τ → k) i => eval x (Φ i)) :
    dimNat (closure (Set.range fun (x : τ → k) i => eval x (Φ i))) = Nat.card τ := by
  classical
  refine le_antisymm (dimNat_closure_range_le Φ) ?_
  let B := MvPolynomial σ k ⧸ RingHom.ker (aeval (R := k) Φ)
  let g : B →ₐ[k] MvPolynomial τ k := Ideal.kerLiftAlg (aeval (R := k) Φ)
  have : IsDomain B := (Ideal.kerLiftAlg_injective (aeval (R := k) Φ)).isDomain g.toRingHom
  let _ : Algebra B (MvPolynomial τ k) := g.toRingHom.toAlgebra
  -- the origin and its image
  let P : Ideal (MvPolynomial τ k) := vanishingIdeal k {(0 : τ → k)}
  let p : Ideal B := P.under B
  obtain ⟨s, hs, hcard⟩ := p.exists_finset_card_eq_height_of_isNoetherianRing
  have hg : ∀ F, g (Ideal.Quotient.mk _ F) = aeval Φ F := fun F => Ideal.kerLiftAlg_mk _ F
  have hpmem : ∀ F, Ideal.Quotient.mk _ F ∈ p ↔ eval (0 : τ → k) (aeval Φ F) = 0 := fun F => by
    rw [Ideal.mem_comap, mem_vanishingIdeal_singleton_iff, aeval_apply_eq_eval, ← hg F]
    rfl
  have hrad : P ≤ (p.map (algebraMap B (MvPolynomial τ k))).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k)]
    refine vanishingIdeal_anti_mono (k := k) fun z hz => Set.mem_singleton_iff.2 ?_
    refine hinj (_root_.funext fun i => ?_)
    have h := hz _ (Ideal.mem_map_of_mem (algebraMap B (MvPolynomial τ k))
      ((hpmem (X i - C (eval (0 : τ → k) (Φ i)))).2 (by simp)))
    rw [show algebraMap B (MvPolynomial τ k)
        (Ideal.Quotient.mk _ (X i - C (eval (0 : τ → k) (Φ i)))) =
      aeval Φ (X i - C (eval (0 : τ → k) (Φ i))) from hg _, aeval_apply_eq_eval] at h
    simpa [sub_eq_zero] using h
  have hmin : P ∈ (Ideal.span ((s.image (algebraMap B (MvPolynomial τ k)) : Finset _) :
      Set (MvPolynomial τ k))).minimalPrimes := by
    rw [Finset.coe_image, ← Ideal.map_span]
    refine ⟨⟨inferInstance, Ideal.map_le_iff_le_comap.2 hs.1.2⟩, fun Q hQ hQP => ?_⟩
    have := hQ.1
    have hpQ : p ≤ Q.comap (algebraMap B (MvPolynomial τ k)) :=
      hs.2 ⟨inferInstance, Ideal.map_le_iff_le_comap.1 hQ.2⟩ (Ideal.comap_mono hQP)
    exact hrad.trans ((Ideal.radical_mono (Ideal.map_le_iff_le_comap.2 hpQ)).trans
      hQ.1.radical.le)
  have h1 := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
  rw [MvPolynomial.height_eq_natCard_of_isMaximal P] at h1
  have h2 : (p.height : WithBot ℕ∞) ≤ ringKrullDim B := Ideal.height_le_ringKrullDim_of_ne_top
    (Ideal.IsPrime.ne_top inferInstance)
  rw [ringKrullDim_ker_aeval] at h2
  have h3 : (Nat.card τ : ℕ∞) ≤ p.height :=
    hcard ▸ h1.trans (by exact_mod_cast Finset.card_image_le)
  have h4 := (WithBot.coe_le_coe.2 h3).trans h2
  exact_mod_cast h4

end Image

end AffineVariety
