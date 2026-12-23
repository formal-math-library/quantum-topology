import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Polynomial.Quotient

/-!
# Hypersurfaces over a discrete valuation ring

A hypersurface whose equation does not vanish modulo the maximal ideal is flat; its base changes
are hypersurfaces; and `R[t₀, …, t_n]/(t₀ - π)` is a polynomial ring.
-/

universe u

open CategoryTheory Limits IsLocalRing MvPolynomial

namespace ComplementaryLemmas

/-- A hypersurface over a discrete valuation ring whose equation does not vanish modulo the
maximal ideal is flat. -/
theorem flat_quotient_mvPolynomial {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {σ : Type*} (F : MvPolynomial σ R)
    (hF : MvPolynomial.map (residue R) F ≠ 0) :
    Module.Flat R (MvPolynomial σ R ⧸ Ideal.span {F}) := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hC (G : MvPolynomial σ R) : MvPolynomial.map (residue R) G = 0 ↔ C π ∣ G := by
    rw [C_dvd_iff_map_hom_eq_zero (residue R) π]
    intro c
    rw [residue_eq_zero_iff, hπ.maximalIdeal_eq, Ideal.mem_span_singleton]
  have key (x : MvPolynomial σ R ⧸ Ideal.span {F}) (hx : π • x = 0) : x = 0 := by
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨H, hH⟩ : F ∣ C π * G := by
      rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_mul, ← hx]
      exact (Algebra.smul_def π (Ideal.Quotient.mk (Ideal.span {F}) G)).symm
    have h1 : MvPolynomial.map (residue R) H = 0 := by
      have := congrArg (MvPolynomial.map (residue R)) hH
      rw [map_mul, map_mul, (hC (C π)).2 dvd_rfl, zero_mul] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hF
    obtain ⟨H', rfl⟩ := (hC H).1 h1
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    refine ⟨H', mul_left_cancel₀ ((map_ne_zero_iff _ (C_injective σ R)).2 hπ.ne_zero) ?_⟩
    rw [hH, mul_left_comm]
  have : Module.IsTorsionFree R (MvPolynomial σ R ⧸ Ideal.span {F}) := by
    refine ⟨fun r hr ↦ ?_⟩
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr.ne_zero hπ
    exact (u.isSMulRegular _).mul ((IsSMulRegular.of_right_eq_zero_of_smul key).pow n)
  infer_instance

/-- Modulo the maximal ideal the equation `∏_{i ∈ s} t_i = q`, `q` in the maximal ideal, becomes
`∏_{i ∈ s} t_i = 0`. -/
theorem map_residue_prod_sub {R : Type*} [CommRing R] [IsLocalRing R] {q : R}
    (hq : q ∈ maximalIdeal R) {σ : Type*} (s : Finset σ) :
    MvPolynomial.map (residue R) (∏ i ∈ s, X i - C q) = ∏ i ∈ s, X i := by
  rw [map_sub, map_C, (residue_eq_zero_iff q).2 hq, map_zero, sub_zero, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ map_X _ i

/-- The base change along `R → k` of the hypersurface `F = 0` is the hypersurface given by the
image of `F`. -/
theorem isPushout_hypersurface {R k : Type u} [CommRing R] [CommRing k] (f : R →+* k) {σ : Type}
    {F : MvPolynomial σ R} {F' : MvPolynomial σ k} (hF : MvPolynomial.map f F = F') :
    ∃ m : (MvPolynomial σ R ⧸ Ideal.span {F}) →+* (MvPolynomial σ k ⧸ Ideal.span {F'}),
      IsPushout (CommRingCat.ofHom (algebraMap R (MvPolynomial σ R ⧸ Ideal.span {F})))
        (CommRingCat.ofHom f) (CommRingCat.ofHom m)
        (CommRingCat.ofHom (algebraMap k (MvPolynomial σ k ⧸ Ideal.span {F'}))) := by
  subst hF
  have hle : Ideal.span {F} ≤ (Ideal.span {MvPolynomial.map f F}).comap (MvPolynomial.map f) := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
    exact Ideal.mem_span_singleton_self _
  refine ⟨Ideal.quotientMap _ (MvPolynomial.map f) hle, ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _
    (fun s ↦ CommRingCat.ofHom (Ideal.Quotient.lift _ (eval₂Hom s.inr.hom fun i ↦
      s.inl.hom (Ideal.Quotient.mk _ (X i))) ?_)) ?_ ?_ ?_⟩⟩⟩
  · ext r
    change Ideal.Quotient.mk _ (MvPolynomial.map f (C r)) = Ideal.Quotient.mk _ (C (f r))
    rw [map_C]
  · intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have hs : (eval₂Hom s.inr.hom fun i ↦ s.inl.hom (Ideal.Quotient.mk _ (X i))).comp
        (MvPolynomial.map f) = s.inl.hom.comp (Ideal.Quotient.mk (Ideal.span {F})) := by
      refine MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_
      · have := congrArg (fun g ↦ g.hom r) s.condition
        rw [RingHom.comp_apply, map_C, coe_eval₂Hom, eval₂_C]
        exact this.symm
      · rw [RingHom.comp_apply, map_X, coe_eval₂Hom, eval₂_X, RingHom.comp_apply]
    have := congrArg (fun g ↦ g F) hs
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.mem_span_singleton_self F), map_zero] at this
    rw [map_mul, this, mul_zero]
  · intro s
    refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext
      (MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_))
    · change eval₂ _ _ (MvPolynomial.map f (C r)) = s.inl.hom (Ideal.Quotient.mk _ (C r))
      rw [map_C, eval₂_C]
      exact (congrArg (fun g ↦ g.hom r) s.condition).symm
    · change eval₂ _ _ (MvPolynomial.map f (X i)) = s.inl.hom (Ideal.Quotient.mk _ (X i))
      rw [map_X, eval₂_X]
  · intro s
    ext r
    exact eval₂_C _ _ r
  · intro s m h1 h2
    refine CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext
      (MvPolynomial.ringHom_ext (fun r ↦ ?_) fun i ↦ ?_))
    · refine Eq.trans ?_ (eval₂_C _ _ r).symm
      exact congrArg (fun g ↦ g.hom r) h2
    · refine Eq.trans ?_ (eval₂_X _ _ i).symm
      rw [← h1]
      change _ = m.hom (Ideal.Quotient.mk _ (MvPolynomial.map f (X i)))
      rw [map_X]
      rfl

/-- The local model with one factor, `R[t₀, …, t_n]/(t₀ - π)`, is the polynomial ring
`R[t₁, …, t_n]`. -/
noncomputable def smoothModelEquiv {R : Type*} [CommRing R] (π : R) (n : ℕ) :
    (MvPolynomial (Fin (n + 1)) R ⧸
      Ideal.span {∏ i ∈ ({0} : Finset (Fin (n + 1))), X i - C π}) ≃ₐ[R] MvPolynomial (Fin n) R :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ _ (aeval (Fin.cases (C π) X)) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      rw [map_mul, map_sub, Finset.prod_singleton, aeval_X, aeval_C, Fin.cases_zero,
        algebraMap_eq, sub_self, mul_zero])
    (aeval fun i ↦ Ideal.Quotient.mk _ (X i.succ))
    (algHom_ext fun i ↦ (congrArg _ (aeval_X _ i)).trans (aeval_X _ i.succ))
    (Ideal.Quotient.algHom_ext _ (algHom_ext fun i ↦ by
      induction i using Fin.cases with
      | zero =>
        change aeval _ (aeval (Fin.cases (C π) X) (X 0)) = Ideal.Quotient.mk _ (X 0)
        rw [aeval_X, Fin.cases_zero, aeval_C]
        refine (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ?_)).symm
        rw [Finset.prod_singleton, algebraMap_eq]
      | succ i =>
        change aeval _ (aeval (Fin.cases (C π) X) (X i.succ)) = Ideal.Quotient.mk _ (X i.succ)
        rw [aeval_X, Fin.cases_succ, aeval_X]))

end ComplementaryLemmas
