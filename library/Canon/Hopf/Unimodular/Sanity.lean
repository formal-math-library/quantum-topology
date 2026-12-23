/-
Tests for unimodular finite-dimensional quasi-Hopf algebras.
-/
import Canon.Hopf.Integral
import Canon.Hopf.QuasiHopfAlgebra.Sanity
import Canon.Hopf.Unimodular
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.LarsonSweedler
import Canon.Lemmas.Hopf.NicholsTwoRibbon
import Canon.Lemmas.Hopf.SweedlerIntegral

/-!
# Tests for `Hopf.QuasiHopfAlgebra.IsUnimodular`

* The definition in terms of elements. Every antipode of a quasi-Hopf algebra preserves the
  counit and exchanges the left and the right integrals, so that the two spaces have the same
  dimension and either inclusion between them is already unimodularity.
* Unimodularity is unchanged by twists and by isomorphisms, hence by twist equivalence. A left
  integral with non-zero counit, the semisimple case, forces it.
* For a finite-dimensional Hopf algebra, read as a quasi-Hopf algebra with associator `1`, the
  notion is `Hopf.IsUnimodular`, and it says that the distinguished character is the counit.
* Examples: group algebras of finite groups, with the sum of the group elements as integral;
  the functions on the group of order two with its non-trivial associator, whose integrals are
  the multiples of the indicator of the identity; Nichols' Hopf algebra `E(2)`.
* Non-example: Sweedler's four-dimensional Hopf algebra, whose left integrals are the multiples
  of `x + g x` and whose right integrals are the multiples of `x - g x`.
-/

namespace Hopf

namespace QuasiHopfAlgebra

open TensorProduct QuasiBialgebra

universe u v w

section Antipode

variable {k : Type u} {H : Type v} [CommRing k] [Ring H] [Algebra k H]

/-- Every antipode `(S, α, β)` of a quasi-bialgebra preserves the counit: `ε (S a) = ε a`. -/
theorem counit_antipode {Q : QuasiBialgebra k H} {S : H →ₗ[k] H} {α β : H}
    (h : Q.IsAntipode S α β) (a : H) : Q.counit (S a) = Q.counit a := by
  obtain ⟨-, -, h3, -, h5, -⟩ := h
  have e1 : ∀ t : H ⊗[k] H, Q.counit (mulInsertTwo S α LinearMap.id t) =
      Q.counit α * Q.counit (S (Algebra.TensorProduct.rid k k H
        (Algebra.TensorProduct.map (AlgHom.id k H) Q.counit t))) := fun t => by
    induction t with
    | zero => simp
    | tmul a b => simp [mulInsertTwo_tmul]; ring
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  have e2 : ∀ t : (H ⊗[k] H) ⊗[k] H,
      Q.counit (mulInsertThree LinearMap.id β S α LinearMap.id t) =
        Q.counit α * Q.counit (mulInsertThree LinearMap.id β S 1 LinearMap.id t) := fun t => by
    induction t with
    | zero => simp
    | tmul z c =>
      induction z with
      | zero => simp
      | tmul a b => simp [mulInsertThree_tmul]; ring
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, mul_add]
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
  have hα : IsUnit (Q.counit α) := by
    have h1 := e2 Q.associator.val
    rw [h5, map_one] at h1
    exact IsUnit.of_mul_eq_one _ h1.symm
  have h2 := e1 (Q.comul a)
  rw [h3, Q.comul_counit, map_smul, smul_eq_mul, mul_comm] at h2
  exact (hα.mul_right_injective h2).symm

/-- An antipode with bijective map sends the left integrals onto the right integrals: `Λ` is
a left integral exactly when `S Λ` is a right integral. -/
theorem antipode_mem_rightIntegrals_iff {Q : QuasiBialgebra k H} {S : H →ₗ[k] H} {α β : H}
    (h : Q.IsAntipode S α β) (hS : Function.Bijective S) (Λ : H) :
    S Λ ∈ Q.counit.rightIntegrals ↔ Λ ∈ Q.counit.leftIntegrals := by
  constructor
  · intro hΛ x
    apply hS.1
    rw [h.2.1, hΛ (S x), counit_antipode h, map_smul]
  · intro hΛ y
    obtain ⟨x, rfl⟩ := hS.2 y
    rw [← h.2.1, hΛ x, counit_antipode h, map_smul]

/-- An antipode with bijective map sends the right integrals onto the left integrals. -/
theorem antipode_mem_leftIntegrals_iff {Q : QuasiBialgebra k H} {S : H →ₗ[k] H} {α β : H}
    (h : Q.IsAntipode S α β) (hS : Function.Bijective S) (Λ : H) :
    S Λ ∈ Q.counit.leftIntegrals ↔ Λ ∈ Q.counit.rightIntegrals := by
  constructor
  · intro hΛ x
    apply hS.1
    rw [h.2.1, hΛ (S x), counit_antipode h, map_smul]
  · intro hΛ y
    obtain ⟨x, rfl⟩ := hS.2 y
    rw [← h.2.1, hΛ x, counit_antipode h, map_smul]

/-- In a quasi-Hopf algebra the left and the right integrals form modules of the same rank:
an antipode exchanges them. -/
theorem finrank_leftIntegrals (Q : QuasiHopfAlgebra k H) :
    Module.finrank k Q.counit.leftIntegrals = Module.finrank k Q.counit.rightIntegrals := by
  obtain ⟨S, α, β, h, hS⟩ := exists_isAntipode_bijective Q
  have hmap : Q.counit.leftIntegrals.map (LinearEquiv.ofBijective S hS).toLinearMap =
      Q.counit.rightIntegrals := by
    ext Λ
    constructor
    · rintro ⟨Λ', hΛ', rfl⟩
      exact (antipode_mem_rightIntegrals_iff h hS Λ').2 hΛ'
    · intro hΛ
      obtain ⟨Λ', rfl⟩ := hS.2 Λ
      exact ⟨Λ', (antipode_mem_rightIntegrals_iff h hS Λ').1 hΛ, rfl⟩
  rw [← hmap]
  exact (LinearEquiv.finrank_map_eq (LinearEquiv.ofBijective S hS) _).symm

end Antipode

section General

variable {k : Type u} {H : Type v} {H' : Type w} [Field k] [Ring H] [Algebra k H]
  [FiniteDimensional k H] [Ring H'] [Algebra k H'] [FiniteDimensional k H']

/-- Unimodularity in terms of elements: `x * Λ = ε x • Λ` for all `x` exactly when
`Λ * x = ε x • Λ` for all `x`. -/
theorem isUnimodular_iff_forall (Q : QuasiHopfAlgebra k H) :
    Q.IsUnimodular ↔
      ∀ Λ : H, (∀ x : H, x * Λ = Q.counit x • Λ) ↔ ∀ x : H, Λ * x = Q.counit x • Λ :=
  SetLike.ext_iff

/-- One inclusion is enough: a finite-dimensional quasi-Hopf algebra is unimodular as soon as
each of its left integrals is a right integral. -/
theorem isUnimodular_iff_le (Q : QuasiHopfAlgebra k H) :
    Q.IsUnimodular ↔ Q.counit.leftIntegrals ≤ Q.counit.rightIntegrals :=
  ⟨fun h => le_of_eq h, fun h => Submodule.eq_of_le_of_finrank_eq h (finrank_leftIntegrals Q)⟩

/-- The other inclusion is enough as well. -/
theorem isUnimodular_iff_ge (Q : QuasiHopfAlgebra k H) :
    Q.IsUnimodular ↔ Q.counit.rightIntegrals ≤ Q.counit.leftIntegrals :=
  ⟨fun h => le_of_eq h.symm,
    fun h => (Submodule.eq_of_le_of_finrank_eq h (finrank_leftIntegrals Q).symm).symm⟩

/-- A twist changes neither the algebra nor the counit, so the twist `H^J` of a quasi-Hopf
algebra `H` is unimodular exactly when `H` is. -/
theorem isUnimodular_iff_of_isTwistBy {Q Q' : QuasiHopfAlgebra k H} {J : (H ⊗[k] H)ˣ}
    (h : Q.toQuasiBialgebra.IsTwistBy J Q'.toQuasiBialgebra) :
    Q'.IsUnimodular ↔ Q.IsUnimodular := by
  have hc : Q'.counit = Q.counit := h.2.1
  rw [IsUnimodular, IsUnimodular, hc]

/-- Twist equivalent quasi-Hopf algebras, whose categories of representations are equivalent
tensor categories, are unimodular together. -/
theorem isUnimodular_iff_of_isTwistEquivalent {Q : QuasiHopfAlgebra k H}
    {Q' : QuasiHopfAlgebra k H'}
    (h : Q.toQuasiBialgebra.IsTwistEquivalent Q'.toQuasiBialgebra) :
    Q.IsUnimodular ↔ Q'.IsUnimodular := by
  obtain ⟨J, QJ, e, hJ, -, hε, -⟩ := h
  have hc : ∀ x : H, Q'.counit (e x) = Q.counit x := fun x => by
    have h1 : Q'.counit (e x) = QJ.counit x := hε x
    rw [h1, hJ.2.1]
  have hl : ∀ Λ : H, e Λ ∈ Q'.counit.leftIntegrals ↔ Λ ∈ Q.counit.leftIntegrals := fun Λ => by
    constructor
    · intro hΛ x
      apply e.injective
      rw [map_mul, hΛ (e x), hc, map_smul]
    · intro hΛ y
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [← map_mul, hΛ x, hc, map_smul]
  have hr : ∀ Λ : H, e Λ ∈ Q'.counit.rightIntegrals ↔ Λ ∈ Q.counit.rightIntegrals := fun Λ => by
    constructor
    · intro hΛ x
      apply e.injective
      rw [map_mul, hΛ (e x), hc, map_smul]
    · intro hΛ y
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [← map_mul, hΛ x, hc, map_smul]
  constructor
  · intro hQ
    ext Λ'
    obtain ⟨Λ, rfl⟩ := e.surjective Λ'
    rw [hl, hr, hQ]
  · intro hQ
    ext Λ
    rw [← hl, ← hr, hQ]

/-- The semisimple case: a quasi-Hopf algebra with a left integral of non-zero counit and a
non-zero right integral is unimodular, and its integrals are the multiples of that one. -/
theorem isUnimodular_of_counit_ne_zero (Q : QuasiHopfAlgebra k H) {Λ Λ' : H}
    (hΛ : Λ ∈ Q.counit.leftIntegrals) (hΛ' : Λ' ∈ Q.counit.rightIntegrals)
    (h : Q.counit Λ ≠ 0) (h' : Λ' ≠ 0) :
    Q.IsUnimodular ∧ Q.counit.leftIntegrals = Submodule.span k {Λ} := by
  have e1 : Q.counit Λ • Λ' = Q.counit Λ' • Λ := (hΛ' Λ).symm.trans (hΛ Λ')
  have h0 : Q.counit Λ' ≠ 0 := by
    intro h0
    rw [h0, zero_smul] at e1
    exact h' ((smul_eq_zero.1 e1).resolve_left h)
  have hr : Λ ∈ Q.counit.rightIntegrals := by
    have e2 : Λ = (Q.counit Λ')⁻¹ • Q.counit Λ • Λ' := by
      rw [e1, smul_smul, inv_mul_cancel₀ h0, one_smul]
    rw [e2]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hΛ')
  have hspan : ∀ I : H, Q.counit Λ • I = Q.counit I • Λ → I ∈ Submodule.span k {Λ} :=
    fun I hI => Submodule.mem_span_singleton.2 ⟨(Q.counit Λ)⁻¹ * Q.counit I, by
      rw [mul_smul, ← hI, smul_smul, inv_mul_cancel₀ h, one_smul]⟩
  have hl : Q.counit.leftIntegrals = Submodule.span k {Λ} :=
    le_antisymm (fun I hI => hspan I ((hI Λ).symm.trans (hr I)))
      ((Submodule.span_singleton_le_iff_mem _ _).2 hΛ)
  refine ⟨?_, hl⟩
  rw [IsUnimodular, hl]
  exact le_antisymm ((Submodule.span_singleton_le_iff_mem _ _).2 hr)
    fun I hI => hspan I ((hI Λ).symm.trans (hΛ I))

end General

section HopfAlgebra

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- Link. On a finite-dimensional Hopf algebra, read as a quasi-Hopf algebra with its own
comultiplication and counit and the associator `1`, unimodularity is that of
`Hopf.IsUnimodular`. -/
theorem isUnimodular_iff_of_eq_ofBialgebra (Q : QuasiHopfAlgebra k H)
    (hQ : Q.toQuasiBialgebra = ofBialgebra k H) : Q.IsUnimodular ↔ Hopf.IsUnimodular k H := by
  have hc : Q.counit = Bialgebra.counitAlgHom k H := congrArg QuasiBialgebra.counit hQ
  rw [isUnimodular_iff_forall, hc]
  rfl

variable (k H) in
/-- Every finite-dimensional Hopf algebra over a field is a quasi-Hopf algebra of the kind
that the definition is about: its antipode is bijective. -/
theorem exists_eq_ofBialgebra : ∃ Q : QuasiHopfAlgebra k H,
    Q.toQuasiBialgebra = ofBialgebra k H ∧ (Q.IsUnimodular ↔ Hopf.IsUnimodular k H) := by
  obtain ⟨Q, hQ, -⟩ := exists_of_hopfAlgebra k H (Hopf.antipode_bijective k H)
  exact ⟨Q, hQ, isUnimodular_iff_of_eq_ofBialgebra Q hQ⟩

/-- The definition by the distinguished character. A non-zero left integral `Λ` of a
finite-dimensional Hopf algebra determines a character `α` by `Λ * x = α x • Λ`, and the
algebra is unimodular exactly when `α` is the counit. -/
theorem isUnimodular_iff_algHom_eq_counit (Q : QuasiHopfAlgebra k H)
    (hQ : Q.toQuasiBialgebra = ofBialgebra k H) {Λ : H} (hΛ : Λ ∈ Q.counit.leftIntegrals)
    (h0 : Λ ≠ 0) :
    (∃ α : H →ₐ[k] k, ∀ x : H, Λ * x = α x • Λ) ∧
      ∀ α : H →ₐ[k] k, (∀ x : H, Λ * x = α x • Λ) → (Q.IsUnimodular ↔ α = Q.counit) := by
  have hc : Q.counit = Bialgebra.counitAlgHom k H := congrArg QuasiBialgebra.counit hQ
  have hΛ' : Hopf.IsLeftIntegral k Λ := by
    rw [hc] at hΛ
    exact hΛ
  refine ⟨hΛ'.exists_algHom_mul h0, fun α hα => ?_⟩
  rw [isUnimodular_iff_of_eq_ofBialgebra Q hQ,
    Hopf.isUnimodular_iff_algHom_eq_counit hΛ' h0 hα, hc, AlgHom.ext_iff]
  rfl

/-- A finite-dimensional Hopf algebra is unimodular as soon as one non-zero left integral is a
right integral; a non-zero left integral always exists. -/
theorem isUnimodular_iff_exists (Q : QuasiHopfAlgebra k H)
    (hQ : Q.toQuasiBialgebra = ofBialgebra k H) :
    (∃ Λ : H, Λ ≠ 0 ∧ Λ ∈ Q.counit.leftIntegrals) ∧
      (Q.IsUnimodular ↔
        ∃ Λ : H, Λ ≠ 0 ∧ Λ ∈ Q.counit.leftIntegrals ∧ Λ ∈ Q.counit.rightIntegrals) := by
  have hc : Q.counit = Bialgebra.counitAlgHom k H := congrArg QuasiBialgebra.counit hQ
  rw [isUnimodular_iff_of_eq_ofBialgebra Q hQ, Hopf.isUnimodular_iff_exists, hc]
  exact ⟨Hopf.exists_isLeftIntegral_ne_zero k H, Iff.rfl⟩

end HopfAlgebra

section Examples

variable (k : Type u) [Field k]

/-- The group algebra of a finite group is a unimodular quasi-Hopf algebra, whatever the
characteristic: the sum of the group elements is a non-zero left and right integral, of counit
the order of the group. -/
theorem isUnimodular_monoidAlgebra (G : Type v) [Group G] [Fintype G]
    (Q : QuasiHopfAlgebra k (MonoidAlgebra k G))
    (hQ : Q.toQuasiBialgebra = ofBialgebra k (MonoidAlgebra k G)) :
    Q.IsUnimodular ∧ groupSum k G ∈ Q.counit.leftIntegrals ∧
      groupSum k G ∈ Q.counit.rightIntegrals ∧ groupSum k G ≠ 0 ∧
      Q.counit (groupSum k G) = (Fintype.card G : k) := by
  have hc : Q.counit = Bialgebra.counitAlgHom k (MonoidAlgebra k G) :=
    congrArg QuasiBialgebra.counit hQ
  refine ⟨(isUnimodular_iff_of_eq_ofBialgebra Q hQ).2 isUnimodular_groupAlgebra, ?_, ?_, ?_, ?_⟩
  · rw [hc]
    exact isLeftIntegral_groupSum
  · rw [hc]
    exact isRightIntegral_groupSum
  · intro h0
    have h1 := groupSum_coeff (R := k) (1 : G)
    rw [h0] at h1
    simp at h1
  · rw [hc]
    exact counit_groupSum

/-- A unimodular quasi-Hopf algebra that is not commutative: the rational group algebra of
the symmetric group on three letters, where the sum of the six permutations is a non-zero
integral of counit `6`. -/
theorem exists_isUnimodular_perm_three :
    ∃ Q : QuasiHopfAlgebra ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))),
      Q.toQuasiBialgebra = ofBialgebra ℚ (MonoidAlgebra ℚ (Equiv.Perm (Fin 3))) ∧
      Q.IsUnimodular ∧ groupSum ℚ (Equiv.Perm (Fin 3)) ∈ Q.counit.leftIntegrals ∧
      groupSum ℚ (Equiv.Perm (Fin 3)) ≠ 0 ∧
      Q.counit (groupSum ℚ (Equiv.Perm (Fin 3))) = 6 ∧
      MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ) *
          MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) 1 ≠
        MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : ℚ) *
          MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) 1 := by
  obtain ⟨Q, hQ⟩ := exists_monoidAlgebra ℚ (Equiv.Perm (Fin 3))
  obtain ⟨h1, h2, -, h4, h5⟩ := isUnimodular_monoidAlgebra ℚ (Equiv.Perm (Fin 3)) Q hQ
  refine ⟨Q, hQ, h1, h2, h4, ?_, ?_⟩
  · rw [h5, Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial]
  · rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul, Ne,
      MonoidAlgebra.single_left_inj one_ne_zero]
    decide

/-- The functions on a finite group `G` with a 3-cocycle as associator form a unimodular
quasi-Hopf algebra: the integrals, left or right, are the multiples of the indicator of the
identity of `G`. -/
theorem isUnimodular_of_eq_ofCocycle {G : Type v} [Fintype G] [DecidableEq G] [Group G]
    (ω : G → G → G → kˣ)
    (hω : ∀ a b c d, ω a b (c * d) * ω (a * b) c d = ω b c d * ω a (b * c) d * ω a b c)
    (hn : ∀ a c, ω a 1 c = 1) (Q : QuasiHopfAlgebra k (G → k))
    (hQ : Q.toQuasiBialgebra = ofCocycle ω hω hn) :
    Q.IsUnimodular ∧ Q.counit.leftIntegrals = Submodule.span k {Pi.single 1 1} := by
  have hc : ∀ f : G → k, Q.counit f = f 1 := fun f => by
    have h1 : Q.counit = (ofCocycle ω hω hn).counit := congrArg QuasiBialgebra.counit hQ
    rw [h1]
    rfl
  have hl : (Pi.single 1 1 : G → k) ∈ Q.counit.leftIntegrals := fun f => by
    funext g
    by_cases hg : g = 1
    · subst hg
      simp [hc]
    · simp [hc, Pi.single_eq_of_ne hg]
  have hr : (Pi.single 1 1 : G → k) ∈ Q.counit.rightIntegrals := fun f => by
    rw [mul_comm]
    exact hl f
  refine isUnimodular_of_counit_ne_zero Q hl hr ?_ ?_
  · rw [hc, Pi.single_eq_same]
    exact one_ne_zero
  · intro h0
    have h1 := congrFun h0 1
    simp at h1

/-- A unimodular quasi-Hopf algebra that is not a Hopf algebra: the functions on the group of
order two with the associator of value `-1` at `(-1, -1, -1)`. -/
theorem exists_isUnimodular_sign (h : (-1 : k) ≠ 1) :
    ∃ Q : QuasiHopfAlgebra k (ℤˣ → k), Q.toQuasiBialgebra = signQuasiBialgebra k ∧
      Q.associator ≠ 1 ∧ Q.IsUnimodular ∧
      Q.counit.leftIntegrals = Submodule.span k {Pi.single 1 1} := by
  obtain ⟨Q, hQ, hne, -⟩ := exists_sign h
  exact ⟨Q, hQ, hne, isUnimodular_of_eq_ofCocycle k _ _ _ Q hQ⟩

/-- Nichols' Hopf algebra `E(2)` is a unimodular quasi-Hopf algebra outside the semisimple
case: `x y + c x y` is a left and a right integral and its counit is zero. -/
theorem exists_isUnimodular_nicholsTwo :
    ∃ Q : QuasiHopfAlgebra k (NicholsTwo k), Q.toQuasiBialgebra = ofBialgebra k (NicholsTwo k) ∧
      Q.IsUnimodular ∧ NicholsTwo.xy + NicholsTwo.cxy ∈ Q.counit.leftIntegrals ∧
      NicholsTwo.xy + NicholsTwo.cxy ∈ Q.counit.rightIntegrals ∧
      Q.counit (NicholsTwo.xy + NicholsTwo.cxy) = 0 := by
  obtain ⟨Q, hQ, hU⟩ := exists_eq_ofBialgebra k (NicholsTwo k)
  have hc : Q.counit = Bialgebra.counitAlgHom k (NicholsTwo k) :=
    congrArg QuasiBialgebra.counit hQ
  refine ⟨Q, hQ, hU.2 NicholsTwo.isUnimodular, ?_, ?_, ?_⟩
  · rw [hc]
    exact NicholsTwo.mul_integral
  · rw [hc]
    exact NicholsTwo.integral_mul
  · rw [hc]
    exact NicholsTwo.counit_integral

/-- Sweedler's four-dimensional Hopf algebra over a field where `2 ≠ 0` is not unimodular:
`x + g x` is a left integral and not a right one, `x - g x` a right integral and not a left
one. -/
theorem not_isUnimodular_sweedler (h2 : (2 : k) ≠ 0) (Q : QuasiHopfAlgebra k (Sweedler k))
    (hQ : Q.toQuasiBialgebra = ofBialgebra k (Sweedler k)) :
    ¬ Q.IsUnimodular ∧ Sweedler.x + Sweedler.gx ∈ Q.counit.leftIntegrals ∧
      Sweedler.x + Sweedler.gx ∉ Q.counit.rightIntegrals ∧
      Sweedler.x - Sweedler.gx ∈ Q.counit.rightIntegrals ∧
      Sweedler.x - Sweedler.gx ∉ Q.counit.leftIntegrals := by
  have hc : Q.counit = Bialgebra.counitAlgHom k (Sweedler k) :=
    congrArg QuasiBialgebra.counit hQ
  have hl : Sweedler.x + Sweedler.gx ∈ Q.counit.leftIntegrals := by
    rw [hc]
    exact Sweedler.mul_x_add_gx
  have hr : Sweedler.x + Sweedler.gx ∉ Q.counit.rightIntegrals := by
    rw [hc]
    exact fun h => Sweedler.x_add_gx_mul_g_ne h2 (h Sweedler.g)
  refine ⟨fun hU => hr (hU ▸ hl), hl, hr, ?_, ?_⟩
  · rw [hc]
    exact Sweedler.x_sub_gx_mul
  · rw [hc]
    exact fun h => Sweedler.g_mul_x_sub_gx_ne h2 (h Sweedler.g)

/-- Sweedler's Hopf algebra over the rationals is a finite-dimensional quasi-Hopf algebra that
is not unimodular. -/
theorem exists_not_isUnimodular_sweedler :
    ∃ Q : QuasiHopfAlgebra ℚ (Sweedler ℚ),
      Q.toQuasiBialgebra = ofBialgebra ℚ (Sweedler ℚ) ∧ ¬ Q.IsUnimodular := by
  obtain ⟨Q, hQ, -⟩ := exists_eq_ofBialgebra ℚ (Sweedler ℚ)
  exact ⟨Q, hQ, (not_isUnimodular_sweedler ℚ two_ne_zero Q hQ).1⟩

end Examples

end QuasiHopfAlgebra

end Hopf
