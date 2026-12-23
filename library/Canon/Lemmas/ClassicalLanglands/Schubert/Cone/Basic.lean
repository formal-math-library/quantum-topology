/-
The Zariski topology of affine space: prime ideals, Noetherianity and dimension.
-/
import Canon.AffineVariety.Zariski
import Canon.Lemmas.RingTheory.AffineDimension.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Topology.KrullDimension
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Separation.Basic

/-!
# The Zariski topology of affine space

Over an algebraically closed field and in finitely many variables the irreducible closed subsets
of affine space correspond to the prime ideals, so the space is Noetherian and the Krull dimension
of a closed subset is that of its coordinate ring.

## Main results

* `AffineVariety.noetherianSpace`: affine space is Noetherian.
* `AffineVariety.topologicalKrullDim_eq`: dimension of a closed subset.
* `AffineVariety.exists_natCast_eq_topologicalKrullDim`: it is a natural number unless empty.
* `AffineVariety.exists_superset_dim_le`: a hypersurface takes at most one from the dimension.
-/

open MvPolynomial Order TopologicalSpace

namespace AffineVariety

variable {k : Type*} [Field k] {σ : Type*}

attribute [local instance] zariskiTopology

/-- Evaluation as an algebra map and as a ring map agree. -/
theorem aeval_apply_eq_eval (x : σ → k) (p : MvPolynomial σ k) : aeval x p = eval x p :=
  RingHom.congr_fun (coe_aeval_eq_eval x) p

/-- A zero locus of an ideal is closed. -/
theorem isClosed_zeroLocus (I : Ideal (MvPolynomial σ k)) : IsClosed (zeroLocus k I) :=
  (isClosed_iff_isAlgebraicSet _).2 ⟨I, Set.ext fun x => by
    simp [mem_zeroLocus_iff]⟩

/-- The zeros of a polynomial form a closed set. -/
theorem isClosed_setOf_eval_eq_zero (f : MvPolynomial σ k) : IsClosed {x | eval x f = 0} :=
  (isClosed_iff_isAlgebraicSet _).2 ⟨{f}, by simp⟩

/-- The closure of a set is the zero locus of its vanishing ideal. -/
theorem closure_eq (V : Set (σ → k)) : closure V = zeroLocus k (vanishingIdeal k V) := by
  refine Set.Subset.antisymm
      (closure_minimal (zeroLocus_vanishingIdeal_le V) (isClosed_zeroLocus _))
    fun x hx => ?_
  obtain ⟨S, hS⟩ := (isClosed_iff_isAlgebraicSet _).1 (isClosed_closure (s := V))
  refine hS.superset fun p hp => ?_
  have h := hx p fun y hy => (by rw [aeval_apply_eq_eval]; exact hS.subset (subset_closure hy) p hp)
  rwa [aeval_apply_eq_eval] at h

/-- A closed set is the zero locus of its vanishing ideal. -/
theorem zeroLocus_vanishingIdeal {Z : Set (σ → k)} (hZ : IsClosed Z) :
    zeroLocus k (vanishingIdeal k Z) = Z := by
  rw [← closure_eq, hZ.closure_eq]

/-- Points are closed. -/
theorem t1Space : T1Space (σ → k) := ⟨fun a => (isClosed_iff_isAlgebraicSet _).2
  ⟨Set.range fun i => X i - C (a i), Set.ext fun x => by
    simp [sub_eq_zero, _root_.funext_iff]⟩⟩

/-- The vanishing ideal of an irreducible set is prime. -/
theorem isPrime_vanishingIdeal {Z : Set (σ → k)} (hZ : IsIrreducible Z) :
    (vanishingIdeal k Z).IsPrime := by
  refine Ideal.isPrime_iff.2 ⟨fun h => ?_, fun {p q} hpq => ?_⟩
  · obtain ⟨x, hx⟩ := hZ.nonempty
    have := (h ▸ Submodule.mem_top : (1 : MvPolynomial σ k) ∈ vanishingIdeal k Z) x hx
    simp at this
  · have hsub : Z ⊆ {x | eval x p = 0} ∪ {x | eval x q = 0} := fun x hx => by
      simpa [coe_aeval_eq_eval] using hpq x hx
    rcases isPreirreducible_iff_isClosed_union_isClosed.1 hZ.2 _ _
      (isClosed_setOf_eval_eq_zero p) (isClosed_setOf_eval_eq_zero q) hsub with h | h
    · exact Or.inl fun x hx => by simpa [coe_aeval_eq_eval] using h hx
    · exact Or.inr fun x hx => by simpa [coe_aeval_eq_eval] using h hx

variable [IsAlgClosed k] [Finite σ]

/-- The zero locus of a prime ideal is irreducible. -/
theorem isIrreducible_zeroLocus (P : Ideal (MvPolynomial σ k)) [P.IsPrime] :
    IsIrreducible (zeroLocus k P) := by
  refine ⟨Set.nonempty_iff_ne_empty.2 fun h => ?_, ?_⟩
  · have h1 := IsPrime.vanishingIdeal_zeroLocus (K := k) P
    rw [h, vanishingIdeal_empty] at h1
    exact Ideal.IsPrime.ne_top ‹_› h1.symm
  · rw [isPreirreducible_iff_isClosed_union_isClosed]
    intro A B hA hB hsub
    by_contra h
    push Not at h
    obtain ⟨⟨x, hx, hxA⟩, ⟨y, hy, hyB⟩⟩ := Set.not_subset.1 h.1, Set.not_subset.1 h.2
    rw [← zeroLocus_vanishingIdeal hA, mem_zeroLocus_iff] at hxA
    rw [← zeroLocus_vanishingIdeal hB, mem_zeroLocus_iff] at hyB
    push Not at hxA hyB
    obtain ⟨p, hp, hpx⟩ := hxA
    obtain ⟨q, hq, hqy⟩ := hyB
    have hpq : p * q ∈ P := by
      rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) P]
      intro z hz
      rcases hsub hz with hzA | hzB
      · rw [map_mul, hp z hzA, zero_mul]
      · rw [map_mul, hq z hzB, mul_zero]
    rcases Ideal.IsPrime.mem_or_mem ‹_› hpq with h' | h'
    · exact hpx (hx p h')
    · exact hqy (hy q h')

/-- The irreducible closed sets correspond, with inclusions reversed, to the prime ideals. -/
noncomputable def irreducibleClosedsEquiv :
    IrreducibleCloseds (σ → k) ≃o (PrimeSpectrum (MvPolynomial σ k))ᵒᵈ where
  toFun Z := OrderDual.toDual ⟨vanishingIdeal k Z, isPrime_vanishingIdeal Z.isIrreducible⟩
  invFun P := ⟨zeroLocus k (OrderDual.ofDual P).asIdeal,
    have := (OrderDual.ofDual P).isPrime; isIrreducible_zeroLocus _, isClosed_zeroLocus _⟩
  left_inv Z := IrreducibleCloseds.ext (zeroLocus_vanishingIdeal Z.isClosed)
  right_inv P := by
    have := (OrderDual.ofDual P).isPrime
    exact congrArg OrderDual.toDual (PrimeSpectrum.ext (IsPrime.vanishingIdeal_zeroLocus _))
  map_rel_iff' {Z W} := by
    refine ⟨fun h => ?_, fun h => vanishingIdeal_anti_mono (k := k) h⟩
    change (Z : Set (σ → k)) ⊆ W
    rw [← zeroLocus_vanishingIdeal Z.isClosed, ← zeroLocus_vanishingIdeal W.isClosed]
    exact zeroLocus_anti_mono h

omit [IsAlgClosed k] in
/-- Affine space is Noetherian. -/
theorem noetherianSpace : NoetherianSpace (σ → k) := by
  refine ((noetherianSpace_TFAE (σ → k)).out 0 1).2 ?_
  refine StrictMono.wellFoundedLT (f := fun Z : Closeds (σ → k) =>
    OrderDual.toDual (vanishingIdeal k (Z : Set (σ → k)))) fun Z W h => ?_
  refine lt_of_le_of_ne (vanishingIdeal_anti_mono (k := k) h.le) fun he => h.ne ?_
  ext1
  rw [← zeroLocus_vanishingIdeal Z.isClosed, ← zeroLocus_vanishingIdeal W.isClosed]
  exact congrArg (zeroLocus k) (OrderDual.toDual.injective he)

/-- A set whose trace on a subset is irreducible pulls back to an irreducible subset of it. -/
theorem isIrreducible_preimage_val {X : Type*} [TopologicalSpace X] {S C : Set X}
    (hC : IsIrreducible (C ∩ S)) : IsIrreducible (Subtype.val ⁻¹' C : Set S) := by
  refine ⟨?_, fun u v hu hv => ?_⟩
  · obtain ⟨x, hxC, hxS⟩ := hC.nonempty
    exact ⟨⟨x, hxS⟩, hxC⟩
  obtain ⟨u', hu', rfl⟩ := isOpen_induced_iff.1 hu
  obtain ⟨v', hv', rfl⟩ := isOpen_induced_iff.1 hv
  rintro ⟨a, haC, hau⟩ ⟨b, hbC, hbv⟩
  obtain ⟨z, ⟨hzC, hzS⟩, hz⟩ := hC.2 u' v' hu' hv' ⟨a, ⟨haC, a.2⟩, hau⟩ ⟨b, ⟨hbC, b.2⟩, hbv⟩
  exact ⟨⟨z, hzS⟩, hzC, hz⟩

/-- The Krull dimension of a closed set is that of its coordinate ring. -/
theorem topologicalKrullDim_eq {Z : Set (σ → k)} (hZ : IsClosed Z) :
    topologicalKrullDim Z = ringKrullDim (MvPolynomial σ k ⧸ vanishingIdeal k Z) := by
  rw [topologicalKrullDim, ringKrullDim, krullDim_eq_of_orderIso
    (vanishingIdeal k Z).primeSpectrumQuotientOrderIsoZeroLocus]
  refine Eq.trans ?_ krullDim_orderDual
  refine le_antisymm (krullDim_le_of_strictMono (fun W => OrderDual.toDual
    (⟨OrderDual.ofDual (irreducibleClosedsEquiv
      (IrreducibleCloseds.map Subtype.val continuous_subtype_val W)), ?_⟩ :
      PrimeSpectrum.zeroLocus (vanishingIdeal k Z : Set _))) fun W W' h => ?_) ?_
  · exact vanishingIdeal_anti_mono (k := k)
      (closure_minimal (Subtype.coe_image_subset Z W) hZ)
  · exact OrderDual.toDual_lt_toDual.2 (show (_ : PrimeSpectrum _) < _ from
      irreducibleClosedsEquiv.strictMono
        (IrreducibleCloseds.map_strictMono_of_isInducing Topology.IsInducing.subtypeVal h))
  · have hsub : ∀ P : PrimeSpectrum.zeroLocus (vanishingIdeal k Z : Set (MvPolynomial σ k)),
        zeroLocus k P.1.asIdeal ⊆ Z := fun P =>
      (zeroLocus_anti_mono P.2).trans (zeroLocus_vanishingIdeal hZ).le
    refine krullDim_le_of_strictMono (fun P =>
      (⟨Subtype.val ⁻¹' zeroLocus k (OrderDual.ofDual P).1.asIdeal,
        isIrreducible_preimage_val (by
          rw [Set.inter_eq_left.2 (hsub _)]
          have := (OrderDual.ofDual P).1.isPrime
          exact isIrreducible_zeroLocus _),
        (isClosed_zeroLocus _).preimage continuous_subtype_val⟩ : IrreducibleCloseds Z))
      fun P Q h => ?_
    refine lt_of_le_of_ne (fun x hx => zeroLocus_anti_mono (K := k) h.le hx) fun he => h.ne ?_
    have he' : (Subtype.val ⁻¹' zeroLocus k (OrderDual.ofDual P).1.asIdeal : Set Z) =
        Subtype.val ⁻¹' zeroLocus k (OrderDual.ofDual Q).1.asIdeal :=
      congrArg (fun W : IrreducibleCloseds Z => (W : Set Z)) he
    rw [Set.preimage_eq_preimage' (by simpa using hsub _) (by simpa using hsub _)] at he'
    have := (OrderDual.ofDual P).1.isPrime
    have := (OrderDual.ofDual Q).1.isPrime
    refine OrderDual.ofDual.injective (Subtype.ext (PrimeSpectrum.ext ?_))
    rw [← IsPrime.vanishingIdeal_zeroLocus (K := k) (OrderDual.ofDual P).1.asIdeal, he',
      IsPrime.vanishingIdeal_zeroLocus]

/-- The dimension of a non-empty closed set is a natural number. -/
theorem exists_natCast_eq_topologicalKrullDim {Z : Set (σ → k)} (hZ : IsClosed Z)
    (hne : Z.Nonempty) : ∃ n : ℕ, topologicalKrullDim Z = n := by
  rw [topologicalKrullDim_eq hZ]
  have : Nontrivial (MvPolynomial σ k ⧸ vanishingIdeal k Z) := by
    refine Ideal.Quotient.nontrivial_iff.2 fun h => ?_
    rw [← zeroLocus_vanishingIdeal hZ, h, zeroLocus_top] at hne
    simp at hne
  exact Algebra.FiniteType.exists_natCast_eq_ringKrullDim k

/-- The zeros of a polynomial on an irreducible closed set have dimension at least one less
around each irreducible closed set inside. -/
theorem exists_superset_dim_le {C D : Set (σ → k)} (hCc : IsClosed C) (hCi : IsIrreducible C)
    (f : MvPolynomial σ k) (hDi : IsIrreducible D) (hDC : D ⊆ C)
    (hDf : ∀ x ∈ D, eval x f = 0) :
    ∃ E, IsClosed E ∧ IsIrreducible E ∧ D ⊆ E ∧ E ⊆ {x ∈ C | eval x f = 0} ∧
      topologicalKrullDim C ≤ topologicalKrullDim E + 1 := by
  set P := vanishingIdeal k C
  have : P.IsPrime := isPrime_vanishingIdeal hCi
  let A := MvPolynomial σ k ⧸ P
  have : IsNoetherianRing A := inferInstance
  set Q := (vanishingIdeal k D).map (Ideal.Quotient.mk P)
  have := isPrime_vanishingIdeal hDi
  have hPD : P ≤ vanishingIdeal k D := vanishingIdeal_anti_mono (k := k) hDC
  have : Q.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hPD
  have hfQ : Ideal.span {Ideal.Quotient.mk P f} ≤ Q :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ fun x hx => by
      simpa [coe_aeval_eq_eval] using hDf x hx)
  obtain ⟨q, hq, hqQ⟩ := Ideal.exists_minimalPrimes_le hfQ
  have : q.IsPrime := hq.1.1
  set q' := q.comap (Ideal.Quotient.mk P) with hq'
  have : q'.IsPrime := Ideal.IsPrime.comap _
  have hPq : P ≤ q' := fun p hp => by
    simp [q', Ideal.Quotient.eq_zero_iff_mem.2 hp]
  refine ⟨zeroLocus k q', isClosed_zeroLocus _, isIrreducible_zeroLocus _, ?_, ?_, ?_⟩
  · intro x hx p hp
    have h1 : Ideal.Quotient.mk P p ∈ Q := hqQ hp
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h1
    obtain ⟨p', hp', he⟩ := h1
    have he' : aeval x (p' - p) = 0 := (Ideal.Quotient.eq.1 he : p' - p ∈ P) x (hDC hx)
    rwa [map_sub, hp' x hx, zero_sub, neg_eq_zero] at he'
  · intro x hx
    have hxC : x ∈ C := by
      rw [← zeroLocus_vanishingIdeal hCc]
      exact zeroLocus_anti_mono hPq hx
    refine ⟨hxC, ?_⟩
    have := hx f (hq.1.2 (Ideal.mem_span_singleton_self _))
    rwa [aeval_apply_eq_eval] at this
  · rw [topologicalKrullDim_eq hCc, topologicalKrullDim_eq (isClosed_zeroLocus _),
      IsPrime.vanishingIdeal_zeroLocus, ← Algebra.FiniteType.height_add_ringKrullDim_quotient k q]
    have he : ringKrullDim (A ⧸ q) = ringKrullDim (MvPolynomial σ k ⧸ q') := by
      rw [← ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPq)]
      exact ringKrullDim_eq_of_ringEquiv (Ideal.quotEquivOfEq
        (Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective q).symm)
    rw [he, add_comm]
    gcongr
    have hsp : (Ideal.span {Ideal.Quotient.mk P f}).IsPrincipal := ⟨_, rfl⟩
    exact_mod_cast Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq

end AffineVariety
