/-
The coordinate algebra of the arcs of a connected smooth affine scheme is a domain.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Twisted.ArcDensity
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenComponents

/-!
# The arcs of a connected smooth affine scheme form an integral scheme

Scaling the parameter, `g(t) ↦ g(st)`, contracts the jets of `Spec H` to `Spec H` itself, so the
jets have no other idempotents than those of `H`.  For `H` a smooth domain the jets are smooth and
connected, hence integral, and so is the union of the jet algebras.

## Main results

* `Algebra.isDomain_of_smooth_of_isIdempotentElem`: a connected smooth algebra over an algebraically
  closed field is a domain.
* `AlgebraicGeometry.JetAlgebra.isDomain`: so are the jets of positive order of a smooth domain.
* `AlgebraicGeometry.ArcCoordinateRing.eq_zero_or_eq_zero_of_mul_eq_zero`: the arcs too.
-/

noncomputable section

universe u

open MvPolynomial

/-- An idempotent polynomial is constant. -/
theorem Polynomial.eq_C_coeff_zero_of_isIdempotentElem {A : Type*} [CommRing A] {p : Polynomial A}
    (hp : IsIdempotentElem p) : p = Polynomial.C (p.coeff 0) := by
  set d := p - Polynomial.C (p.coeff 0) with hd
  have h0 : p.coeff 0 * p.coeff 0 = p.coeff 0 := by
    rw [← Polynomial.mul_coeff_zero, hp.eq]
  have hC : Polynomial.C (p.coeff 0) * Polynomial.C (p.coeff 0) = Polynomial.C (p.coeff 0) := by
    rw [← map_mul, h0]
  -- a difference of idempotents is its own cube, and this one is divisible by the variable
  have h3 : d * d * d = d := by
    rw [hd]
    linear_combination (p + 1 - 3 * Polynomial.C (p.coeff 0)) * hp.eq +
      (3 * p - 1 - Polynomial.C (p.coeff 0)) * hC
  have hpow : ∀ n, d ^ (2 * n + 1) = d := by
    intro n
    induction n with
    | zero => rw [Nat.mul_zero, zero_add, pow_one]
    | succ n ih => rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega, pow_add, ih, pow_two,
        ← mul_assoc, h3]
  have hX : Polynomial.X ∣ d := Polynomial.X_dvd_iff.2 (by simp [d])
  refine sub_eq_zero.1 (Polynomial.ext fun n ↦ ?_)
  rw [Polynomial.coeff_zero]
  have hn := pow_dvd_pow_of_dvd hX (2 * n + 1)
  rw [hpow n] at hn
  exact Polynomial.X_pow_dvd_iff.1 hn n (by omega)

/-- A smooth algebra over an algebraically closed field without idempotents other than `0` and `1`
is a domain. -/
theorem Algebra.isDomain_of_smooth_of_isIdempotentElem (k : Type u) [Field k] [IsAlgClosed k]
    {A : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] [Nontrivial A]
    (h : ∀ e : A, IsIdempotentElem e → e = 0 ∨ e = 1) : IsDomain A := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsReduced A := ⟨fun x hx ↦
    HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := k) (c := x)
      fun φ ↦ (hx.map φ).eq_zero⟩
  have hq : ∀ q : PrimeSpectrum A, IsDomain (Localization.AtPrime q.asIdeal) := fun q ↦ by
    have := Algebra.isRegularLocalRing_of_mem_smoothLocus k q
      (by rw [Algebra.smoothLocus_eq_univ_iff.mpr inferInstance]; trivial)
    exact IsRegularLocalRing.isDomain _
  obtain ⟨Z, hZ⟩ : ∃ Z, Z ∈ irreducibleComponents (PrimeSpectrum A) :=
    ⟨_, irreducibleComponent_mem_irreducibleComponents (Classical.arbitrary _)⟩
  have hopen : IsOpen Z := isOpen_of_mem_irreducibleComponents_of_nhds (fun q ↦ by
    obtain ⟨s, hqs, hs⟩ := PrimeSpectrum.exists_isPreirreducible_basicOpen q (A := A)
    exact ⟨_, (PrimeSpectrum.basicOpen s).isOpen, hqs, hs⟩) hZ
  obtain ⟨e, he, rfl⟩ :=
    PrimeSpectrum.isClopen_iff.1 ⟨isClosed_of_mem_irreducibleComponents Z hZ, hopen⟩
  rcases h e he with rfl | rfl
  · rw [PrimeSpectrum.basicOpen_zero] at hZ
    exact absurd hZ.1.nonempty Set.not_nonempty_empty
  · rw [PrimeSpectrum.basicOpen_one] at hZ
    have : IrreducibleSpace (PrimeSpectrum A) :=
      (irreducibleSpace_def _).2 hZ.1
    have := PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical.1 this
    rw [nilradical_eq_zero, Submodule.zero_eq_bot] at this
    exact IsDomain.of_bot_isPrime A

namespace AlgebraicGeometry

variable {k H : Type u} [CommRing H]

namespace JetAlgebra

variable [CommRing k] [Algebra k H] {m : ℕ}

/-- The constant jet at a point. -/
private theorem exists_constant (hm : 0 < m) :
    ∃ σ : H →ₐ[k] JetAlgebra k H m, ∀ a, σ a = coordinate a 0 := by
  refine ⟨AlgHom.ofLinearMap
    { toFun := fun a ↦ coordinate a 0
      map_add' := fun a b ↦ coordinate_add a b 0
      map_smul' := fun c a ↦ coordinate_smul c a 0 }
    ((coordinate_one hm).trans (if_pos rfl)) (fun a b ↦ ?_), fun _ ↦ rfl⟩
  change coordinate (a * b) 0 = _
  rw [coordinate_mul a b hm]
  simp

/-- The jets of positive order have no idempotents beyond those of `H`. -/
theorem eq_zero_or_eq_one_of_isIdempotentElem (hm : 0 < m)
    (hH : ∀ e : H, IsIdempotentElem e → e = 0 ∨ e = 1) {e : JetAlgebra k H m}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  obtain ⟨σ, hσ⟩ := exists_constant (k := k) (H := H) hm
  obtain ⟨π, hπ⟩ := exists_of_truncated (k := k) (m := m) (C := H)
    (fun a ↦ PowerSeries.C a) (fun a b n _ ↦ by simp)
    (fun c a n _ ↦ by simp [PowerSeries.coeff_C])
    (fun n _ ↦ by simp) (fun a b n _ ↦ by simp)
  obtain ⟨s, hs⟩ := exists_of_truncated (k := k) (m := m) (C := Polynomial (JetAlgebra k H m))
    (fun a ↦ PowerSeries.mk fun n ↦ Polynomial.C (coordinate a n) * Polynomial.X ^ n)
    (fun a b n _ ↦ by simp [coordinate_add, add_mul])
    (fun c a n _ ↦ by simp [coordinate_smul, Polynomial.smul_C, ← smul_mul_assoc])
    (fun n hn ↦ by
      simp [coordinate_one hn, PowerSeries.coeff_one]
      split <;> simp [*])
    (fun a b n hn ↦ by
      simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, coordinate_mul a b hn, map_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      rw [map_mul, ← hq, pow_add]
      ring)
  -- evaluated at `1` the family is the identity, at `0` it is the constant jet at the centre
  have h1 : ((Polynomial.aeval (1 : JetAlgebra k H m)).restrictScalars k).comp s = AlgHom.id k _ :=
    algHom_ext fun a n hn ↦ by simp [hs a n hn]
  have h0 : ((Polynomial.aeval (0 : JetAlgebra k H m)).restrictScalars k).comp s = σ.comp π :=
    algHom_ext fun a n hn ↦ by
      rcases n with _ | n
      · simp [hs a 0 hn, hπ a 0 hn, hσ]
      · simp [hs a _ hn, hπ a _ hn]
  have hc := Polynomial.eq_C_coeff_zero_of_isIdempotentElem (he.map s)
  have he' : e = σ (π e) := by
    have h1e := AlgHom.congr_fun h1 e
    have h0e := AlgHom.congr_fun h0 e
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, AlgHom.id_apply] at h1e h0e
    rw [hc, Polynomial.aeval_C] at h1e h0e
    exact h1e.symm.trans h0e
  rcases hH _ (he.map π) with h | h <;> rw [he', h]
  · exact Or.inl (map_zero σ)
  · exact Or.inr (map_one σ)

/-- The jets of positive order of a smooth domain over an algebraically closed field form a
domain. -/
theorem isDomain {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [IsDomain H] [Algebra k H]
    [Algebra.Smooth k H] {m : ℕ} (hm : 0 < m) : IsDomain (JetAlgebra k H m) := by
  have := finiteType (k := k) (H := H) (m := m)
  have := formallySmooth (k := k) (H := H) hm
  have : Algebra.Smooth k (JetAlgebra k H m) :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  obtain ⟨π, -⟩ := exists_of_truncated (k := k) (m := m) (C := H)
    (fun a ↦ PowerSeries.C a) (fun a b n _ ↦ by simp)
    (fun c a n _ ↦ by simp [PowerSeries.coeff_C])
    (fun n _ ↦ by simp) (fun a b n _ ↦ by simp)
  have : Nontrivial (JetAlgebra k H m) := π.toRingHom.domain_nontrivial
  exact Algebra.isDomain_of_smooth_of_isIdempotentElem k fun e he ↦
    eq_zero_or_eq_one_of_isIdempotentElem hm
      (fun _ hf ↦ IsIdempotentElem.iff_eq_zero_or_one.1 hf) he

end JetAlgebra

namespace ArcCoordinateRing

/-- The images of the jet algebras increase. -/
theorem ofJet_range_mono [CommRing k] [Algebra k H] {m m' : ℕ} (h : m ≤ m') :
    (ofJet k H m).range ≤ (ofJet k H m').range := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨algebraMap k _ c,
      ((ofJet k H m').commutes c).trans ((ofJet k H m).commutes c).symm⟩
  | add p q hp hq => rw [map_add, map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul]
    refine mul_mem hp ⟨JetAlgebra.coordinate i.1 i.2.1, ?_⟩
    have e : Ideal.Quotient.mk (Ideal.span (jetRelations k H m)) (X i) =
        JetAlgebra.coordinate i.1 i.2.1 := by
      rw [JetAlgebra.coordinate, jetSymbol, dif_pos i.2.2]
    change ofJet k H m' _ = ofJet k H m _
    rw [e]
    exact (ofJet_coordinate _ (i.2.2.trans_le h)).trans (ofJet_coordinate _ i.2.2).symm

/-- The arc algebra of a smooth domain over an algebraically closed field has no zero divisors. -/
theorem eq_zero_or_eq_zero_of_mul_eq_zero {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [IsDomain H] [Algebra k H] [Algebra.Smooth k H] {x y : ArcCoordinateRing k H} (h : x * y = 0) :
    x = 0 ∨ y = 0 := by
  obtain ⟨m₁, hm₁, x₁, rfl⟩ := exists_ofJet_eq x
  obtain ⟨m₂, hm₂, y₂, rfl⟩ := exists_ofJet_eq y
  obtain ⟨x', hx⟩ := ofJet_range_mono (le_max_left m₁ m₂) ⟨x₁, rfl⟩
  obtain ⟨y', hy⟩ := ofJet_range_mono (le_max_right m₁ m₂) ⟨y₂, rfl⟩
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hx hy
  have hm : 0 < max m₁ m₂ := lt_max_of_lt_left hm₁
  have := JetAlgebra.isDomain (k := k) (H := H) hm
  have := JetAlgebra.finiteType (k := k) (H := H) (m := max m₁ m₂)
  have := JetAlgebra.formallySmooth (k := k) (H := H) hm
  have : Algebra.Smooth k (JetAlgebra k H (max m₁ m₂)) :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  rw [← hx, ← hy, ← map_mul] at h
  have h0 : x' * y' = 0 :=
    HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := k) fun φ ↦ by
    obtain ⟨ψ, rfl⟩ := exists_comp_ofJet hm φ
    rw [AlgHom.comp_apply, h, map_zero]
  rcases mul_eq_zero.1 h0 with rfl | rfl
  · exact Or.inl (hx.symm.trans (map_zero _))
  · exact Or.inr (hy.symm.trans (map_zero _))

end ArcCoordinateRing

end AlgebraicGeometry
