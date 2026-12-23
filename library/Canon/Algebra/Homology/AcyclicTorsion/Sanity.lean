import Canon.Algebra.Homology.AcyclicTorsion
import Canon.Lemmas.KTheory.BaseChangeIso
import Canon.Lemmas.KTheory.BaseChangeTwoTerm
import Canon.Lemmas.KTheory.LinkedSimple
import Canon.Lemmas.KTheory.SumTwoTerm
import Canon.Lemmas.KTheory.TorsionExists
import Canon.Lemmas.KTheory.TorsionTwoTerm
import Canon.Lemmas.KTheory.TwistedSimple
import Canon.Lemmas.KTheory.TwistedSimpleBasis
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# Tests for the torsion of a based complex and for the Reidemeister torsion

The first part is about `BasedChainComplex.IsTorsion`.  The torsion is shown to be well defined:
two simple stabilizations of one complex give the same class.  It is computed on the simple
complexes, on every complex that is isomorphic to a simple one, and on the complexes `R → R`,
`x ↦ a x`: these have a torsion exactly when `a` is a unit, the class of `a` in the degrees `1`
and `0` and its inverse one degree higher; for an automorphism `e` of `R^r` the two-term complex
`R^r → R^r` has the class of `e` or its inverse, and so has every based complex with two terms
whose differential is an isomorphism `e`, in its own bases.  A complex that has a torsion is acyclic, the complex
with `R` in one degree only has none, a chain isomorphism multiplies the torsion by its own, and
over a ring with invariant basis number every chain isomorphism from a simple complex to a sum
with a simple complex computes it, and the complexes that have a torsion are exactly the acyclic
ones.  A short part shows that the base change used below is
`C ⊗_S R` with the induced bases, by its universal property.

The second part is about `BasedChainComplex.IsReidemeisterTorsion`.  It is well defined, it
exists when `C ⊗_S R` is acyclic and `R` is not the zero ring, for the identity of the ring it is
the determinant of the torsion, and for the complex `S → S`,
`x ↦ a x`, it exists exactly when the image of `a` is a unit, and is then the class of that
image up to sign: over `ℚ` the complex `ℤ → ℤ`, `x ↦ 2 x`, has the Reidemeister torsion `2`,
which is not trivial, while over `ℤ` it has no torsion and over `ℤ/2` no Reidemeister torsion;
the complex `ℤ[t, t⁻¹] → ℤ[t, t⁻¹]`, `x ↦ (t - 1) x`, has the Reidemeister torsion `2` for
`t ↦ -1` and none for `t ↦ 1`.

The third part computes Reidemeister torsions of complexes of higher rank and with more terms.
A based complex with two terms, in its own bases, has the determinant of the image of the matrix
of its differential, or the inverse, according to the parity of the degree; the complex
`S^r → S^r`, `x ↦ a x`, has the `r`-th power of the image of `a`, so `ℤ² → ℤ²`, `x ↦ 3 x`, has
`9` over `ℚ` and not `3`, and the complex `ℤ² → ℤ²` with the matrix `(1 2; 3 4)` has `2`, the
determinant up to sign.  If the basis vectors of the degree `m` of a complex with two terms are
multiplied by units `w m`, the determinant is multiplied by the `r`-th power of
`f (w (n + 1)) / f (w n)`, with `r` the rank: the complex `ℚ → ℚ`, `x ↦ x`, has the Reidemeister
torsion `2` when the basis vector of the degree `1` is doubled.  The complex `S → S → S → S` with
the differentials `a₃`, `a₂`, `a₁`, whose ranks and differentials are checked against
`IsFourTerm`, has the product of the images of `a₁` and `a₃` when the image of `a₂` vanishes:
the product of the torsions of its two halves.  For the complex over `ℤ[ℤ/p]` with the
differentials `t - 1`, `1 + t + ⋯ + t ^ (p - 1)` and `t ^ r - 1`, the shape of the cellular chain
complex of the universal cover of a lens space, and a character `t ↦ ζ`, this is the class of
`(ζ ^ r - 1) (ζ - 1)`; for `p = 2` and `ζ = -1`, the real projective space, it is `4`.
The Reidemeister torsion is multiplicative on the direct sums of complexes with two terms, with
the bases of the summands combined: the direct sum of `ℤ → ℤ`, `x ↦ 2 x`, and `ℤ → ℤ`,
`x ↦ 3 x`, has `6` over `ℚ` and not `5`.
By the universal property of the base change, the Reidemeister torsion of `C` is the determinant
of the torsion of every based complex over `R` that is `C ⊗_S R` with the induced bases.
-/

noncomputable section

namespace BasedChainComplex.AcyclicTorsionSanity

universe u v

open AlgebraicKTheory

section IsTorsion

variable {R : Type u} [Ring R]

/-- Well defined (the independence of the choices that the source presupposes; Davis–Kirk,
Theorem 11.14): a based complex has at most one torsion. -/
theorem isTorsion_unique (C : BasedChainComplex R) (τ τ' : ReducedK₁ R) (h : C.IsTorsion τ)
    (h' : C.IsTorsion τ') : τ = τ' := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨s', rfl⟩ := h'
  exact isoTorsion_eq_of_simpleStabilization C s s'

/-- Value: a based complex with a chain isomorphism `ψ` from a simple complex, of equal ranks,
has the torsion `τ(ψ)`. -/
theorem isTorsion_of_iso_simple (C : BasedChainComplex R) (k : ℤ → ℕ)
    (hk : (Function.support k).Finite) (ψ : (simple (R := R) k hk).complex ≅ C.complex)
    (h : ∀ n, (simple (R := R) k hk).rank n = C.rank n) : C.IsTorsion (isoTorsion ψ h) :=
  ⟨SimpleStabilization.ofIso k hk ψ h, SimpleStabilization.isoTorsion_ofIso k hk ψ h⟩

/-- Value: a simple complex has the trivial torsion. -/
theorem isTorsion_simple (k : ℤ → ℕ) (hk : (Function.support k).Finite) :
    (simple (R := R) k hk).IsTorsion 1 := by
  have h := isTorsion_of_iso_simple (simple (R := R) k hk) k hk (CategoryTheory.Iso.refl _)
    (fun _ => rfl)
  rwa [isoTorsion_eq_one_of_forall _ _ fun n => ⟨Equiv.refl _, fun i => rfl⟩] at h

/-- Value, example and non-example: the complex `R → R`, `x ↦ a x`, in the degrees `1` and `0`
has a torsion exactly when `a` is a unit, and its torsion is then the class of `a`. -/
theorem isTorsion_scaledSimple_iff (a : R) (τ : ReducedK₁ R) :
    (scaledSimple (oneRank 1) (oneRank_finite 1) a).IsTorsion τ ↔
      ∃ u : Rˣ, (u : R) = a ∧ τ = ReducedK₁.unitClass u := by
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨u, hu⟩ := isUnit_of_simpleStabilization_scaledSimple a s
    exact ⟨u, hu, isoTorsion_eq_unitClass_of_scaledSimple a u hu s⟩
  · rintro ⟨u, rfl, rfl⟩
    exact ⟨scaledSimpleStab (oneRank 1) (oneRank_finite 1) u,
      isoTorsion_scaledSimpleStab_oneRank u⟩

/-- Value (Davis–Kirk, Theorem 11.12 (3), for the standard based modules): if the ranks `k`
vanish outside the degree `n + 1`, the complex `R^r → R^r`, `x ↦ e x`, in the degrees `n + 1` and
`n`, for an automorphism `e`, has the torsion `[e]` for even `n` and `[e]⁻¹` for odd `n`. -/
theorem isTorsion_twistedSimple_of_eq_zero (k : ℤ → ℕ) (hk : (Function.support k).Finite)
    (e : ∀ m, (Fin (k m) → Rᵐᵒᵖ) ≃ₗ[Rᵐᵒᵖ] (Fin (k m) → Rᵐᵒᵖ)) (n : ℤ)
    (h0 : ∀ m, m ≠ n + 1 → k m = 0) :
    (twistedSimple k hk fun m => (e m).toLinearMap).IsTorsion
      ((QuotientGroup.mk (BasedModule.k1Class
        ⟨Fin (k (n + 1)) → Rᵐᵒᵖ, k (n + 1), Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1)))⟩
        ⟨Fin (k (n + 1)) → Rᵐᵒᵖ, k (n + 1), Pi.basisFun Rᵐᵒᵖ (Fin (k (n + 1)))⟩
        (e (n + 1)) rfl) : ReducedK₁ R) ^ ((n.negOnePow : ℤˣ) : ℤ)) :=
  ⟨twistedSimpleStab k hk e, isoTorsion_twistedSimpleStab_of_eq_zero k hk e n h0⟩

/-- Value (Davis–Kirk, Theorem 11.12 (3), for arbitrary bases): a based complex that vanishes
outside the degrees `n + 1` and `n`, and whose differential `C_{n+1} → C_n` is an isomorphism
`e`, has the torsion `[e]` for even `n` and `[e]⁻¹` for odd `n`, where `[e]` is the class of
the matrix of `e` in the bases of `C`. -/
theorem isTorsion_of_two_term (C : BasedChainComplex R) (n : ℤ)
    (h0 : ∀ m, m ≠ n + 1 → m ≠ n → C.rank m = 0) (hr : C.rank (n + 1) = C.rank n)
    (e : C.complex.X (n + 1) ≃ₗ[Rᵐᵒᵖ] C.complex.X n)
    (he : ∀ x, e x = (C.complex.d (n + 1) n).hom x) :
    C.IsTorsion
      ((QuotientGroup.mk (BasedModule.k1Class
        ⟨C.complex.X (n + 1), C.rank (n + 1), C.basis (n + 1)⟩
        ⟨C.complex.X n, C.rank n, C.basis n⟩ e hr) : ReducedK₁ R) ^ ((n.negOnePow : ℤˣ) : ℤ)) :=
  exists_simpleStabilization_of_two_term C n h0 hr e he

/-- The sign of the degree: one degree higher, in the degrees `2` and `1`, the complex `R → R`,
`x ↦ u x`, for a unit `u` has the inverse class as its torsion. -/
theorem isTorsion_scaledSimple_two (u : Rˣ) :
    (scaledSimple (oneRank 2) (oneRank_finite 2) (u : R)).IsTorsion (ReducedK₁.unitClass u)⁻¹ :=
  ⟨scaledSimpleStab (oneRank 2) (oneRank_finite 2) u, isoTorsion_scaledSimpleStab_oneRank_two u⟩

/-- Example: the complex `ℚ → ℚ`, `x ↦ 2 x`, in the degrees `1` and `0` has the class of `2` as
its torsion. -/
theorem isTorsion_scaledSimple_rat_two :
    (scaledSimple (oneRank 1) (oneRank_finite 1) (2 : ℚ)).IsTorsion
      (ReducedK₁.unitClass (Units.mk0 (2 : ℚ) two_ne_zero)) :=
  (isTorsion_scaledSimple_iff (2 : ℚ) _).2 ⟨Units.mk0 (2 : ℚ) two_ne_zero, rfl, rfl⟩

/-- The torsion is not a trivial invariant: the torsion of the acyclic complex `ℚ → ℚ`,
`x ↦ 2 x`, is not the unit of the group. -/
theorem not_isTorsion_scaledSimple_rat_two_one :
    ¬ (scaledSimple (oneRank 1) (oneRank_finite 1) (2 : ℚ)).IsTorsion 1 := fun h =>
  ReducedK₁.unitClass_two_ne_one (isTorsion_unique _ _ _ isTorsion_scaledSimple_rat_two h)

/-- Non-example: the complex `ℤ → ℤ`, `x ↦ 2 x`, is not acyclic and has no torsion. -/
theorem not_isTorsion_scaledSimple_int_two (τ : ReducedK₁ ℤ) :
    ¬ (scaledSimple (oneRank 1) (oneRank_finite 1) (2 : ℤ)).IsTorsion τ := fun h => by
  obtain ⟨u, hu, -⟩ := (isTorsion_scaledSimple_iff (2 : ℤ) τ).1 h
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact absurd hu (by norm_num)
  · exact absurd hu (by norm_num)

/-- Non-example: over a nontrivial ring the complex with `R` in the degree `0` only, which is
not acyclic, has no torsion. -/
theorem not_isTorsion_zeroDiff [Nontrivial R] (τ : ReducedK₁ R) :
    ¬ (zeroDiff (R := R) (oneRank 0) (oneRank_finite 0)).IsTorsion τ := fun ⟨s, _⟩ =>
  not_nonempty_simpleStabilization_zeroDiff ⟨s⟩

/-- The hypothesis of the source is forced: a based complex that has a torsion is acyclic. -/
theorem acyclic_of_isTorsion (C : BasedChainComplex R) (τ : ReducedK₁ R) (h : C.IsTorsion τ) :
    C.complex.Acyclic := by
  obtain ⟨s, -⟩ := h
  exact s.acyclic

/-- Property: a chain isomorphism `φ : C ≅ D` of based complexes of equal ranks multiplies the
torsion by `τ(φ)`. -/
theorem isTorsion_of_iso (C D : BasedChainComplex R) (φ : C.complex ≅ D.complex)
    (h : ∀ n, C.rank n = D.rank n) (τ : ReducedK₁ R) (hτ : C.IsTorsion τ) :
    D.IsTorsion (τ * isoTorsion φ h) := by
  obtain ⟨s, rfl⟩ := hτ
  exact ⟨s.transport φ h, SimpleStabilization.isoTorsion_transport s φ h⟩

/-- The notion of the source is given back: over a ring with invariant basis number, every
chain isomorphism `f` from a simple complex `E` to the sum of `C` and a simple complex `F` has
equal ranks, and `τ(f)` is the torsion of `C`. -/
theorem isTorsion_of_iso_simple_sum [InvariantBasisNumber Rᵐᵒᵖ] (C : BasedChainComplex R)
    (k l : ℤ → ℕ) (hk : (Function.support k).Finite) (hl : (Function.support l).Finite)
    (f : (simple (R := R) k hk).complex ≅ (C.sum (simple l hl)).complex) :
    ∃ h : ∀ n, (simple (R := R) k hk).rank n = (C.sum (simple l hl)).rank n,
      C.IsTorsion (isoTorsion f h) :=
  ⟨rank_eq_of_iso f, ⟨⟨k, hk, l, hl, f, rank_eq_of_iso f⟩, rfl⟩⟩

/-- Existence, which the source presupposes (Davis–Kirk, Theorem 11.14): over a ring with
invariant basis number, an acyclic based complex has exactly one torsion. -/
theorem existsUnique_isTorsion [InvariantBasisNumber Rᵐᵒᵖ] (C : BasedChainComplex R)
    (hC : C.complex.Acyclic) : ∃! τ : ReducedK₁ R, C.IsTorsion τ := by
  obtain ⟨s⟩ := C.nonempty_simpleStabilization_of_acyclic hC
  exact ⟨_, ⟨s, rfl⟩, fun τ hτ => isTorsion_unique C _ _ hτ ⟨s, rfl⟩⟩

/-- Over a ring with invariant basis number, the based complexes that have a torsion are
exactly the acyclic ones. -/
theorem exists_isTorsion_iff [InvariantBasisNumber Rᵐᵒᵖ] (C : BasedChainComplex R) :
    (∃ τ : ReducedK₁ R, C.IsTorsion τ) ↔ C.complex.Acyclic :=
  ⟨fun ⟨τ, hτ⟩ => acyclic_of_isTorsion C τ hτ, fun hC => (existsUnique_isTorsion C hC).exists⟩

end IsTorsion

section BaseChange

variable {S : Type v} [Ring S] {R : Type u} [Ring R]

/-- The complex `C.baseChange f` that enters the Reidemeister torsion is `C ⊗_S R` with the
induced bases, by its universal property: for every based complex `D` over `R` with the ranks of
`C` and maps `F n : C_n → D_n`, semilinear over `f`, that commute with the differentials and send
the basis of `C` to the basis of `D`, there is a chain isomorphism `φ : C ⊗_S R ≅ D` with
`φ (x ⊗ 1) = F x`, where `x ⊗ 1` is `BasedChainComplex.baseChangeUnit`. -/
theorem exists_baseChange_iso (f : S →+* R) (C : BasedChainComplex S) (D : BasedChainComplex R)
    (h : ∀ n, C.rank n = D.rank n) (F : ∀ n, C.complex.X n →ₛₗ[RingHom.op f] D.complex.X n)
    (hF : ∀ n i, F n (C.basis n i) = D.basis n (finCongr (h n) i))
    (hd : ∀ n x, (D.complex.d (n + 1) n).hom (F (n + 1) x) = F n ((C.complex.d (n + 1) n).hom x)) :
    ∃ φ : (C.baseChange f).complex ≅ D.complex,
      ∀ n x, (φ.hom.f n).hom (baseChangeUnit f C n x) = F n x :=
  ⟨baseChangeIso f C D h F hF hd, baseChangeIso_hom_baseChangeUnit f C D h F hF hd⟩

end BaseChange

section IsReidemeisterTorsion

variable {S : Type v} [Ring S] {R : Type u} [CommRing R]

/-- Well defined: a based complex has at most one Reidemeister torsion with respect to a ring
homomorphism. -/
theorem isReidemeisterTorsion_unique (C : BasedChainComplex S) (f : S →+* R)
    (Δ Δ' : Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) (h : C.IsReidemeisterTorsion f Δ)
    (h' : C.IsReidemeisterTorsion f Δ') : Δ = Δ' := by
  obtain ⟨τ, hτ, rfl⟩ := h
  obtain ⟨τ', hτ', rfl⟩ := h'
  rw [isTorsion_unique _ τ τ' hτ hτ']

/-- The hypothesis of the source is forced: if `C` has a Reidemeister torsion with respect to
`f`, then `C ⊗_S R` is acyclic. -/
theorem acyclic_baseChange_of_isReidemeisterTorsion (C : BasedChainComplex S) (f : S →+* R)
    (Δ : Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) (h : C.IsReidemeisterTorsion f Δ) :
    (C.baseChange f).complex.Acyclic := by
  obtain ⟨τ, hτ, -⟩ := h
  exact acyclic_of_isTorsion _ τ hτ

/-- Existence under the hypothesis of the source: over a nontrivial commutative ring `R`, if
`C ⊗_S R` is acyclic, then `C` has exactly one Reidemeister torsion with respect to `f`. -/
theorem existsUnique_isReidemeisterTorsion [Nontrivial R] (C : BasedChainComplex S)
    (f : S →+* R) (hC : (C.baseChange f).complex.Acyclic) :
    ∃! Δ : Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ), C.IsReidemeisterTorsion f Δ := by
  obtain ⟨τ, hτ, -⟩ := existsUnique_isTorsion (C.baseChange f) hC
  exact ⟨_, ⟨τ, hτ, rfl⟩, fun Δ hΔ => isReidemeisterTorsion_unique C f _ _ hΔ ⟨τ, hτ, rfl⟩⟩

/-- The determinant that enters the Reidemeister torsion: on the class of an invertible matrix
it is the class of the determinant of the matrix. -/
theorem det_mk_of (n : ℕ) (A : GL (Fin n) R) :
    ReducedK₁.det R (QuotientGroup.mk
      (QuotientGroup.mk (Matrix.StableGeneralLinearGroup.of R n A))) =
      QuotientGroup.mk (Matrix.GeneralLinearGroup.det A) :=
  rfl

/-- Value: with respect to the identity of a commutative ring, the Reidemeister torsion is the
determinant of the torsion of the complex itself. -/
theorem isReidemeisterTorsion_id_iff (C : BasedChainComplex R)
    (Δ : Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) :
    C.IsReidemeisterTorsion (RingHom.id R) Δ ↔
      ∃ τ : ReducedK₁ R, C.IsTorsion τ ∧ ReducedK₁.det R τ = Δ := by
  constructor
  · rintro ⟨τ, ⟨s', rfl⟩, rfl⟩
    obtain ⟨s, hs⟩ := exists_simpleStabilization_of_baseChange_id C s'
    exact ⟨_, ⟨s, rfl⟩, by rw [hs]⟩
  · rintro ⟨τ, ⟨s, rfl⟩, rfl⟩
    obtain ⟨s', hs'⟩ := exists_simpleStabilization_baseChange_id C s
    exact ⟨_, ⟨s', rfl⟩, by rw [hs']⟩

/-- Value, example and non-example: the complex `S → S`, `x ↦ a x`, in the degrees `1` and `0`
has a Reidemeister torsion with respect to `f : S → R` exactly when `f a` is a unit of `R`, and
it is then the class of `f a` up to sign. -/
theorem isReidemeisterTorsion_scaledSimple_iff (f : S →+* R) (a : S)
    (Δ : Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) :
    (scaledSimple (oneRank 1) (oneRank_finite 1) a).IsReidemeisterTorsion f Δ ↔
      ∃ u : Rˣ, (u : R) = f a ∧ Δ = QuotientGroup.mk u := by
  constructor
  · rintro ⟨τ, ⟨s, rfl⟩, rfl⟩
    obtain ⟨u, hu, hs⟩ := exists_unit_of_simpleStabilization_baseChange_scaledSimple f a s
    exact ⟨u, hu.symm, by rw [hs, ReducedK₁.det_unitClass]⟩
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨s, hs⟩ := exists_simpleStabilization_baseChange_scaledSimple f a u hu.symm
    exact ⟨_, ⟨s, rfl⟩, by rw [hs, ReducedK₁.det_unitClass]⟩

/-- Example: the complex `ℤ → ℤ`, `x ↦ 2 x`, which is not acyclic, becomes acyclic over `ℚ`, and
its Reidemeister torsion with respect to `ℤ → ℚ` is the class of `2`. -/
theorem isReidemeisterTorsion_int_two :
    (scaledSimple (oneRank 1) (oneRank_finite 1) (2 : ℤ)).IsReidemeisterTorsion
      (Int.castRingHom ℚ) (QuotientGroup.mk (Units.mk0 (2 : ℚ) two_ne_zero)) :=
  (isReidemeisterTorsion_scaledSimple_iff _ _ _).2
    ⟨Units.mk0 (2 : ℚ) two_ne_zero, by norm_num, rfl⟩

/-- The Reidemeister torsion is not a trivial invariant: that of `ℤ → ℤ`, `x ↦ 2 x`, over `ℚ`
is not the unit class. -/
theorem not_isReidemeisterTorsion_int_two_one :
    ¬ (scaledSimple (oneRank 1) (oneRank_finite 1) (2 : ℤ)).IsReidemeisterTorsion
      (Int.castRingHom ℚ) 1 := fun h =>
  mk_two_ne_one (isReidemeisterTorsion_unique _ _ _ _ isReidemeisterTorsion_int_two h)

/-- Only up to sign: the complex `ℤ → ℤ`, `x ↦ -2 x`, has the same Reidemeister torsion over
`ℚ` as `x ↦ 2 x`. -/
theorem isReidemeisterTorsion_int_neg_two :
    (scaledSimple (oneRank 1) (oneRank_finite 1) (-2 : ℤ)).IsReidemeisterTorsion
      (Int.castRingHom ℚ) (QuotientGroup.mk (Units.mk0 (2 : ℚ) two_ne_zero)) :=
  (isReidemeisterTorsion_scaledSimple_iff _ _ _).2
    ⟨-Units.mk0 (2 : ℚ) two_ne_zero, by norm_num, (mk_units_eq_iff _ _).2 (Or.inr rfl)⟩

/-- Example (the shape of the cellular chain complex of the universal cover of the circle): the
complex `ℤ[t, t⁻¹] → ℤ[t, t⁻¹]`, `x ↦ (t - 1) x`, in the degrees `1` and `0` has, with respect
to the ring homomorphism `ℤ[t, t⁻¹] → ℚ`, `t ↦ -1`, the class of `2` as its Reidemeister
torsion. -/
theorem isReidemeisterTorsion_circle_neg_one :
    (scaledSimple (oneRank 1) (oneRank_finite 1)
      (MonoidAlgebra.of ℤ (Multiplicative ℤ) (Multiplicative.ofAdd 1) - 1)).IsReidemeisterTorsion
      (MonoidAlgebra.lift ℤ ℚ (Multiplicative ℤ)
        ((Units.coeHom ℚ).comp (zpowersHom ℚˣ (-1)))).toRingHom
      (QuotientGroup.mk (Units.mk0 (2 : ℚ) two_ne_zero)) :=
  (isReidemeisterTorsion_scaledSimple_iff _ _ _).2
    ⟨-Units.mk0 (2 : ℚ) two_ne_zero, by
      rw [map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_of,
        MonoidHom.comp_apply, zpowersHom_apply, toAdd_ofAdd, zpow_one, map_one]
      norm_num, (mk_units_eq_iff _ _).2 (Or.inr rfl)⟩

/-- Non-example: with respect to the ring homomorphism `ℤ[t, t⁻¹] → ℚ`, `t ↦ 1`, the same complex
`x ↦ (t - 1) x` gets the zero differential and has no Reidemeister torsion. -/
theorem not_isReidemeisterTorsion_circle_one (Δ : ℚˣ ⧸ Subgroup.zpowers (-1 : ℚˣ)) :
    ¬ (scaledSimple (oneRank 1) (oneRank_finite 1)
      (MonoidAlgebra.of ℤ (Multiplicative ℤ) (Multiplicative.ofAdd 1) - 1)).IsReidemeisterTorsion
      (MonoidAlgebra.lift ℤ ℚ (Multiplicative ℤ) 1).toRingHom Δ := fun h => by
  obtain ⟨u, hu, -⟩ := (isReidemeisterTorsion_scaledSimple_iff _ _ _).1 h
  rw [map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_of,
    MonoidHom.one_apply, map_one, sub_self] at hu
  exact u.ne_zero hu

/-- Non-example: over `ℤ/2` the complex `ℤ → ℤ`, `x ↦ 2 x`, has the zero differential, is not
acyclic, and has no Reidemeister torsion. -/
theorem not_isReidemeisterTorsion_int_two_zmod
    (Δ : (ZMod 2)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod 2)ˣ)) :
    ¬ (scaledSimple (oneRank 1) (oneRank_finite 1) (2 : ℤ)).IsReidemeisterTorsion
      (Int.castRingHom (ZMod 2)) Δ := fun h => by
  obtain ⟨u, hu, -⟩ := (isReidemeisterTorsion_scaledSimple_iff _ _ _).1 h
  exact u.ne_zero (hu.trans (by decide))

end IsReidemeisterTorsion

section HigherRank

variable {S : Type v} [Ring S] {R : Type u} [CommRing R]

/-- Value for matrices of any size and arbitrary bases (Davis–Kirk, Theorem 11.12 (3), after
the base change): let the based complex `C` over `S` vanish outside the degrees `n + 1` and
`n`, with equal ranks there, and let `U` be an invertible matrix over `R` whose entries are the
images under `f` of the entries of the matrix of the differential in the bases of `C`.  Then
the Reidemeister torsion of `C` with respect to `f` is the class of `det U` for even `n` and of
its inverse for odd `n`. -/
theorem isReidemeisterTorsion_of_two_term (f : S →+* R) (C : BasedChainComplex S) (n : ℤ)
    (h0 : ∀ m, m ≠ n + 1 → m ≠ n → C.rank m = 0) (hr : C.rank (n + 1) = C.rank n)
    (U : GL (Fin (C.rank (n + 1))) R)
    (hU : ∀ i j, (U : Matrix (Fin (C.rank (n + 1))) (Fin (C.rank (n + 1))) R) i j =
      f (MulOpposite.unop ((C.basis n).repr
        ((C.complex.d (n + 1) n).hom (C.basis (n + 1) j)) (finCongr hr i)))) :
    C.IsReidemeisterTorsion f
      ((QuotientGroup.mk (Matrix.GeneralLinearGroup.det U) : Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) ^
        ((n.negOnePow : ℤˣ) : ℤ)) := by
  obtain ⟨s, hs⟩ := exists_simpleStabilization_baseChange_of_two_term f C n h0 hr U hU
  exact ⟨_, ⟨s, rfl⟩, (congrArg (ReducedK₁.det R) hs).trans (by rw [map_zpow]; rfl)⟩

/-- Value for scalar matrices of any size, in any degree: if the ranks `k` vanish outside the
degree `n + 1` and `f a = u` is a unit, the complex `S^r → S^r`, `x ↦ a x`, with `r = k (n + 1)`,
in the degrees `n + 1` and `n` has the Reidemeister torsion `u ^ r` for even `n` and its
inverse for odd `n`. -/
theorem isReidemeisterTorsion_scaledSimple_of_eq_zero (f : S →+* R) (k : ℤ → ℕ)
    (hk : (Function.support k).Finite) (a : S) (u : Rˣ) (hu : f a = u) (n : ℤ)
    (h0 : ∀ m, m ≠ n + 1 → k m = 0) :
    (scaledSimple k hk a).IsReidemeisterTorsion f
      ((QuotientGroup.mk (u ^ k (n + 1)) : Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) ^
        ((n.negOnePow : ℤˣ) : ℤ)) := by
  obtain ⟨s, hs⟩ := exists_simpleStabilization_baseChange_scaledSimple_of_eq_zero f k hk a u hu
    n h0
  exact ⟨_, ⟨s, rfl⟩, (congrArg (ReducedK₁.det R) hs).trans (by
    rw [map_zpow, ReducedK₁.det_scalarClass])⟩

/-- The ranks `2` in the degree `1` and `0` in the other degrees. -/
def twoAtOne : ℤ → ℕ := fun m => if m = 1 then 2 else 0

/-- The ranks `twoAtOne` have finite support. -/
theorem twoAtOne_finite : (Function.support twoAtOne).Finite :=
  (Set.finite_singleton (1 : ℤ)).subset fun m hm => by
    by_contra h
    exact hm (if_neg h)

/-- Example of rank two: the complex `ℤ² → ℤ²`, `x ↦ 3 x`, in the degrees `1` and `0` has, over
`ℚ`, the Reidemeister torsion `9`, the determinant of the matrix of its differential. -/
theorem isReidemeisterTorsion_int_three_twoAtOne :
    (scaledSimple twoAtOne twoAtOne_finite (3 : ℤ)).IsReidemeisterTorsion (Int.castRingHom ℚ)
      (QuotientGroup.mk (Units.mk0 (9 : ℚ) (by norm_num))) := by
  have h := isReidemeisterTorsion_scaledSimple_of_eq_zero (Int.castRingHom ℚ) twoAtOne
    twoAtOne_finite (3 : ℤ) (Units.mk0 (3 : ℚ) three_ne_zero) (by norm_num) 0
    (fun m hm => if_neg fun h => hm (by omega))
  rw [Int.negOnePow_zero, Units.val_one, zpow_one,
    show twoAtOne ((0 : ℤ) + 1) = 2 from if_pos (zero_add 1)] at h
  have h9 : Units.mk0 (3 : ℚ) three_ne_zero ^ 2 = Units.mk0 (9 : ℚ) (by norm_num) :=
    Units.ext (by norm_num)
  rwa [h9] at h

/-- The determinant, not an entry of the matrix: the Reidemeister torsion of `ℤ² → ℤ²`,
`x ↦ 3 x`, over `ℚ` is not the class of `3`. -/
theorem not_isReidemeisterTorsion_int_three_twoAtOne :
    ¬ (scaledSimple twoAtOne twoAtOne_finite (3 : ℤ)).IsReidemeisterTorsion (Int.castRingHom ℚ)
      (QuotientGroup.mk (Units.mk0 (3 : ℚ) three_ne_zero)) := fun h => by
  have h1 := isReidemeisterTorsion_unique _ _ _ _ isReidemeisterTorsion_int_three_twoAtOne h
  rcases (mk_units_eq_iff _ _).1 h1 with h2 | h2
  · exact absurd (congrArg Units.val h2) (by norm_num)
  · exact absurd (congrArg Units.val h2) (by norm_num)

/-- The based complex `ℤ² → ℤ²` in the degrees `1` and `0` whose differential has the matrix
`(1 2; 3 4)` in the standard bases. -/
def intMatrixComplex : BasedChainComplex ℤ :=
  twistedSimple twoAtOne twoAtOne_finite fun m =>
    Matrix.vecMulLinear (Matrix.of fun i j : Fin (twoAtOne m) =>
      MulOpposite.op (1 + ((i : ℕ) : ℤ) + 2 * ((j : ℕ) : ℤ)))

/-- Example with a matrix that is not scalar: the differential of `intMatrixComplex` has the
matrix `(1 2; 3 4)` in the bases of the complex, and over `ℚ` the Reidemeister torsion is the
class of `2`: the determinant `1 · 4 - 2 · 3 = -2` up to sign. -/
theorem isReidemeisterTorsion_intMatrixComplex :
    (∀ i j : Fin 2, MulOpposite.unop ((intMatrixComplex.basis 0).repr
        ((intMatrixComplex.complex.d 1 0).hom (intMatrixComplex.basis 1 j)) i) =
          (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ) i j) ∧
      intMatrixComplex.IsReidemeisterTorsion (Int.castRingHom ℚ)
        (QuotientGroup.mk (Units.mk0 (2 : ℚ) two_ne_zero)) := by
  have hrepr : ∀ i j : Fin 2, (intMatrixComplex.basis 0).repr
      ((intMatrixComplex.complex.d 1 0).hom (intMatrixComplex.basis 1 j)) i =
        MulOpposite.op ((!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ) i j) := by
    intro i j
    have h := twistedSimple_repr_d_basis twoAtOne twoAtOne_finite
      (fun m => Matrix.vecMulLinear (Matrix.of fun i j : Fin (twoAtOne m) =>
        MulOpposite.op (1 + ((i : ℕ) : ℤ) + 2 * ((j : ℕ) : ℤ)))) 0
      (if_neg (by norm_num)) (if_neg (by norm_num)) rfl i j
    refine h.trans ?_
    rw [Matrix.vecMulLinear_apply, Matrix.single_one_vecMul]
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨fun i j => congrArg MulOpposite.unop (hrepr i j), ?_⟩
  have hc : ∀ i j : Fin 2, (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℚ) i j =
      (((!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ℚ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  have hdet : Matrix.det (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) ℚ) = -2 := by
    rw [Matrix.det_fin_two_of]
    norm_num
  obtain ⟨U, hU⟩ : ∃ U : GL (Fin 2) ℚ, (U : Matrix (Fin 2) (Fin 2) ℚ) = !![1, 2; 3, 4] :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ (hdet.trans_ne (by norm_num)), rfl⟩
  have h := isReidemeisterTorsion_of_two_term (Int.castRingHom ℚ) intMatrixComplex 0
    (fun m h1 h2 => by
      show twoAtOne m + twoAtOne (m + 1) = 0
      rw [show twoAtOne m = 0 from if_neg fun h => h1 (by omega),
        show twoAtOne (m + 1) = 0 from if_neg fun h => h2 (by omega)])
    rfl U
    (fun i j => (congrFun (congrFun hU i) j).trans ((hc i j).trans
      (congrArg (fun x => Int.castRingHom ℚ (MulOpposite.unop x)) (hrepr i j)).symm))
  rw [Int.negOnePow_zero, Units.val_one, zpow_one] at h
  have hmk : (QuotientGroup.mk (Matrix.GeneralLinearGroup.det U) :
      ℚˣ ⧸ Subgroup.zpowers (-1 : ℚˣ)) = QuotientGroup.mk (Units.mk0 (2 : ℚ) two_ne_zero) :=
    (mk_units_eq_iff _ _).2 (Or.inr (Units.ext (by
      show (2 : ℚ) = -Matrix.det (U : Matrix (Fin 2) (Fin 2) ℚ)
      rw [hU, hdet, neg_neg])))
  exact hmk ▸ h

end HigherRank

section ChangeOfBases

variable {S : Type v} [Ring S] {R : Type u} [CommRing R]

/-- The based complex `C` with every basis vector of the degree `m` multiplied by the unit
`w m`. -/
def rescale (C : BasedChainComplex S) (w : ℤ → Sˣ) : BasedChainComplex S :=
  { C with
    basis := fun m => (C.basis m).unitsSMul fun _ => Units.opEquiv.symm (MulOpposite.op (w m)) }

/-- Change of bases: if the basis vectors of the degree `m` of a based complex with two terms, as
in `isReidemeisterTorsion_of_two_term`, are multiplied by the units `w m`, the determinant in
the Reidemeister torsion is multiplied by the `r`-th power of `f (w (n + 1)) / f (w n)`, where
`r` is the rank. -/
theorem isReidemeisterTorsion_rescale_of_two_term (f : S →+* R) (C : BasedChainComplex S)
    (n : ℤ) (h0 : ∀ m, m ≠ n + 1 → m ≠ n → C.rank m = 0) (hr : C.rank (n + 1) = C.rank n)
    (U : GL (Fin (C.rank (n + 1))) R)
    (hU : ∀ i j, (U : Matrix (Fin (C.rank (n + 1))) (Fin (C.rank (n + 1))) R) i j =
      f (MulOpposite.unop ((C.basis n).repr
        ((C.complex.d (n + 1) n).hom (C.basis (n + 1) j)) (finCongr hr i))))
    (w : ℤ → Sˣ) :
    (rescale C w).IsReidemeisterTorsion f
      ((QuotientGroup.mk ((Units.map (f : S →* R) (w (n + 1)) / Units.map (f : S →* R) (w n)) ^
        C.rank (n + 1) * Matrix.GeneralLinearGroup.det U) : Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) ^
          ((n.negOnePow : ℤˣ) : ℤ)) := by
  have hU' : ∀ i j : Fin (C.rank (n + 1)),
      ((scalarUnit (C.rank (n + 1))
        (Units.map (f : S →* R) (w (n + 1)) / Units.map (f : S →* R) (w n)) * U :
          GL (Fin (C.rank (n + 1))) R) : Matrix (Fin (C.rank (n + 1))) (Fin (C.rank (n + 1))) R)
        i j = f (MulOpposite.unop
          (((C.basis n).unitsSMul fun _ => Units.opEquiv.symm (MulOpposite.op (w n))).repr
            ((C.complex.d (n + 1) n).hom (((C.basis (n + 1)).unitsSMul fun _ =>
              Units.opEquiv.symm (MulOpposite.op (w (n + 1)))) j)) (finCongr hr i))) := by
    intro i j
    rw [scalarUnit_mul_apply, hU, repr_unitsSMul_const, Module.Basis.unitsSMul_apply,
      Units.smul_def, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
      MulOpposite.unop_mul, MulOpposite.unop_mul, map_mul, map_mul, div_eq_mul_inv,
      Units.val_mul, Units.coe_map_inv, Units.coe_map]
    have h1 : MulOpposite.unop
        (((Units.opEquiv.symm (MulOpposite.op (w n)))⁻¹ : (Sᵐᵒᵖ)ˣ) : Sᵐᵒᵖ) =
          (((w n)⁻¹ : Sˣ) : S) := rfl
    have h2 : MulOpposite.unop
        ((Units.opEquiv.symm (MulOpposite.op (w (n + 1))) : (Sᵐᵒᵖ)ˣ) : Sᵐᵒᵖ) =
          ((w (n + 1) : Sˣ) : S) := rfl
    rw [h1, h2]
    simp only [MonoidHom.coe_coe]
    ring
  have h : (rescale C w).IsReidemeisterTorsion f
      ((QuotientGroup.mk (Matrix.GeneralLinearGroup.det (scalarUnit (C.rank (n + 1))
        (Units.map (f : S →* R) (w (n + 1)) / Units.map (f : S →* R) (w n)) * U)) :
          Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) ^ ((n.negOnePow : ℤˣ) : ℤ)) :=
    isReidemeisterTorsion_of_two_term f (rescale C w) n h0 hr _ hU'
  rwa [map_mul, det_scalarUnit] at h

/-- Example of a change of bases: the complex `ℚ → ℚ`, `x ↦ x`, in the degrees `1` and `0`, with
the basis vector of the degree `1` doubled, has the Reidemeister torsion `2`, while with the
standard bases it has the Reidemeister torsion `1`. -/
theorem isReidemeisterTorsion_rescale_rat_two :
    (rescale (scaledSimple (oneRank 1) (oneRank_finite 1) (1 : ℚ))
        fun m => if m = 1 then Units.mk0 (2 : ℚ) two_ne_zero else 1).IsReidemeisterTorsion
        (RingHom.id ℚ) (QuotientGroup.mk (Units.mk0 (2 : ℚ) two_ne_zero)) ∧
      (scaledSimple (oneRank 1) (oneRank_finite 1) (1 : ℚ)).IsReidemeisterTorsion
        (RingHom.id ℚ) 1 := by
  refine ⟨?_, (isReidemeisterTorsion_scaledSimple_iff _ _ _).2 ⟨1, rfl, rfl⟩⟩
  have h := isReidemeisterTorsion_rescale_of_two_term (RingHom.id ℚ)
    (scaledSimple (oneRank 1) (oneRank_finite 1) (1 : ℚ)) 0
    (fun m h1 h2 => by
      show oneRank 1 m + oneRank 1 (m + 1) = 0
      rw [show oneRank 1 m = 0 from if_neg fun h => h1 (by omega),
        show oneRank 1 (m + 1) = 0 from if_neg fun h => h2 (by omega)])
    rfl 1
    (fun i j => by
      have hi : (i : ℕ) < 1 := i.isLt
      have hj : (j : ℕ) < 1 := j.isLt
      have hij : i = j := Fin.ext (by omega)
      have h := twistedSimple_repr_d_basis (oneRank 1) (oneRank_finite 1)
        (fun m => scaleMap (oneRank 1 m) (1 : ℚ)) 0 (if_neg (by norm_num)) (if_neg (by norm_num))
        rfl i j
      refine Eq.trans ?_ (congrArg (fun x => RingHom.id ℚ (MulOpposite.unop x)) h).symm
      rw [hij, Units.val_one, Matrix.one_apply_eq, scaleMap_apply, Pi.single_eq_same, one_mul,
        MulOpposite.unop_op, map_one])
    (fun m => if m = 1 then Units.mk0 (2 : ℚ) two_ne_zero else 1)
  rw [Int.negOnePow_zero, Units.val_one, zpow_one, if_pos (zero_add (1 : ℤ)),
    if_neg (by norm_num : ¬ ((0 : ℤ) = 1)), map_one, map_one, div_one, mul_one] at h
  have hr1 : (scaledSimple (oneRank 1) (oneRank_finite 1) (1 : ℚ)).rank (0 + 1) = 1 := rfl
  rw [hr1, pow_one] at h
  exact h

end ChangeOfBases

section LensSpace

variable {S : Type v} [Ring S] {R : Type u} [CommRing R]

/-- `IsFourTerm C a₁ a₂ a₃`: the based complex `C` is `S → S → S → S` in the degrees `3`, `2`,
`1`, `0` with the differentials `x ↦ a₃ x`, `x ↦ a₂ x`, `x ↦ a₁ x`: the ranks are one in these
degrees and zero in the others, and each differential sends the basis vector to the basis
vector one degree lower, multiplied by `a₃`, `a₂`, `a₁`. -/
def IsFourTerm (C : BasedChainComplex S) (a₁ a₂ a₃ : S) : Prop :=
  (∀ m, C.rank m = if 0 ≤ m ∧ m ≤ 3 then 1 else 0) ∧
    (∀ i j, (C.complex.d 1 0).hom (C.basis 1 i) = MulOpposite.op a₁ • C.basis 0 j) ∧
    (∀ i j, (C.complex.d 2 1).hom (C.basis 2 i) = MulOpposite.op a₂ • C.basis 1 j) ∧
    ∀ i j, (C.complex.d 3 2).hom (C.basis 3 i) = MulOpposite.op a₃ • C.basis 2 j

/-- Value, with more than two terms (the product of the torsions of the two halves): the
complex `BasedChainComplex.fourTerm`, for `a₁ a₂ = 0` and `a₂ a₃ = 0`, is `S → S → S → S` with
the differentials `a₃`, `a₂`, `a₁`; if `f` sends `a₂` to zero and `a₁`, `a₃` to the units `u₁`,
`u₃`, its Reidemeister torsion is the class of `u₁ u₃`: the product of the Reidemeister
torsions of `x ↦ a₁ x` in the degrees `1`, `0` and of `x ↦ a₃ x` in the degrees `3`, `2`. -/
theorem isReidemeisterTorsion_fourTerm (f : S →+* R) (a₁ a₂ a₃ : S) (h₁₂ : a₁ * a₂ = 0)
    (h₂₃ : a₂ * a₃ = 0) (u₁ u₃ : Rˣ) (h₁ : f a₁ = u₁) (h₂ : f a₂ = 0) (h₃ : f a₃ = u₃) :
    IsFourTerm (fourTerm a₁ a₂ a₃ h₁₂ h₂₃) a₁ a₂ a₃ ∧
      (fourTerm a₁ a₂ a₃ h₁₂ h₂₃).IsReidemeisterTorsion f (QuotientGroup.mk (u₁ * u₃)) := by
  refine ⟨⟨fourTerm_rank a₁ a₂ a₃ h₁₂ h₂₃, fourTerm_d_one a₁ a₂ a₃ h₁₂ h₂₃,
    fourTerm_d_two a₁ a₂ a₃ h₁₂ h₂₃, fourTerm_d_three a₁ a₂ a₃ h₁₂ h₂₃⟩, ?_⟩
  obtain ⟨s, hs⟩ :=
    exists_simpleStabilization_baseChange_fourTerm f a₁ a₂ a₃ h₁₂ h₂₃ u₁ u₃ h₁ h₂ h₃
  exact ⟨_, ⟨s, rfl⟩, (congrArg (ReducedK₁.det R) hs).trans (by
    rw [map_mul, ReducedK₁.det_unitClass, ReducedK₁.det_unitClass]
    rfl)⟩

/-- The generator `t` of the group ring `ℤ[ℤ/p]`. -/
abbrev lensGenerator (p : ℕ) : MonoidAlgebra ℤ (Multiplicative (ZMod p)) :=
  MonoidAlgebra.of ℤ (Multiplicative (ZMod p)) (Multiplicative.ofAdd 1)

/-- The shape of the cellular chain complex of the universal cover of the lens space `L(p, q)`,
for `q r ≡ 1` modulo `p`, with one cell in each of the dimensions `0`, `1`, `2`, `3` (Davis–Kirk,
(11.7)): the complex `ℤ[ℤ/p] → ℤ[ℤ/p] → ℤ[ℤ/p] → ℤ[ℤ/p]` with the differentials `t - 1`,
`1 + t + ⋯ + t ^ (p - 1)` and `t ^ r - 1`. -/
def lensComplex (p r : ℕ) : BasedChainComplex (MonoidAlgebra ℤ (Multiplicative (ZMod p))) :=
  fourTerm (lensGenerator p ^ r - 1) (∑ i ∈ Finset.range p, lensGenerator p ^ i)
    (lensGenerator p - 1) (of_ofAdd_one_pow_sub_one_mul_norm p r)
    (norm_mul_of_ofAdd_one_sub_one p)

/-- Example (Davis–Kirk, Section 11.6, the Reidemeister torsion of the lens spaces): the complex
`lensComplex p r` has the stated ranks and differentials, and for a character `t ↦ ζ` of `ℤ/p`
with values in `R` such that `ζ ^ r - 1` and `ζ - 1` are units, its Reidemeister torsion is the
class of `(ζ ^ r - 1) (ζ - 1)`. -/
theorem isReidemeisterTorsion_lensComplex (p r : ℕ) (φ : Multiplicative (ZMod p) →* R)
    (u₁ u₃ : Rˣ) (h₁ : (u₁ : R) = φ (Multiplicative.ofAdd 1) ^ r - 1)
    (h₃ : (u₃ : R) = φ (Multiplicative.ofAdd 1) - 1) :
    IsFourTerm (lensComplex p r) (lensGenerator p ^ r - 1)
        (∑ i ∈ Finset.range p, lensGenerator p ^ i) (lensGenerator p - 1) ∧
      (lensComplex p r).IsReidemeisterTorsion
        (MonoidAlgebra.lift ℤ R (Multiplicative (ZMod p)) φ).toRingHom
        (QuotientGroup.mk (u₁ * u₃)) := by
  refine ⟨⟨fourTerm_rank _ _ _ _ _, fourTerm_d_one _ _ _ _ _, fourTerm_d_two _ _ _ _ _,
    fourTerm_d_three _ _ _ _ _⟩, ?_⟩
  obtain ⟨s, hs⟩ := exists_simpleStabilization_baseChange_lens p r φ u₁ u₃ h₁ h₃
  exact ⟨_, ⟨s, rfl⟩, (congrArg (ReducedK₁.det R) hs).trans (by
    rw [map_mul, ReducedK₁.det_unitClass, ReducedK₁.det_unitClass]
    rfl)⟩

/-- Example: for `p = 2` and `r = 1`, the shape of the complex of the real projective space of
dimension three, and the character `t ↦ -1` with values in `ℚ`, the Reidemeister torsion is the
class of `(-1 - 1) (-1 - 1) = 4`. -/
theorem isReidemeisterTorsion_lensComplex_two :
    (lensComplex 2 1).IsReidemeisterTorsion
      (MonoidAlgebra.lift ℤ ℚ (Multiplicative (ZMod 2))
        (AddChar.zmodChar 2 (by norm_num : (-1 : ℚ) ^ 2 = 1)).toMonoidHom).toRingHom
      (QuotientGroup.mk (Units.mk0 (4 : ℚ) four_ne_zero)) := by
  have h := (isReidemeisterTorsion_lensComplex 2 1
    (AddChar.zmodChar 2 (by norm_num : (-1 : ℚ) ^ 2 = 1)).toMonoidHom
    (Units.mk0 (-2 : ℚ) (by norm_num)) (Units.mk0 (-2 : ℚ) (by norm_num))
    (by
      rw [AddChar.toMonoidHom_apply, toAdd_ofAdd, AddChar.zmodChar_apply]
      norm_num [ZMod.val_one])
    (by
      rw [AddChar.toMonoidHom_apply, toAdd_ofAdd, AddChar.zmodChar_apply]
      norm_num [ZMod.val_one])).2
  have h4 : Units.mk0 (-2 : ℚ) (by norm_num) * Units.mk0 (-2 : ℚ) (by norm_num) =
      Units.mk0 (4 : ℚ) four_ne_zero := Units.ext (by norm_num)
  rwa [h4] at h

end LensSpace

section DirectSum

variable {S : Type v} [Ring S] {R : Type u} [CommRing R]

/-- Multiplicativity on direct sums, for complexes with two terms: let `C` and `D` vanish outside
the degrees `n + 1` and `n`, and let `f` send the matrices of their differentials, in their
bases, to invertible matrices `U` and `V`.  If `Δ` and `Δ'` are the Reidemeister torsions of `C`
and `D`, then `Δ Δ'` is the Reidemeister torsion of the direct sum `C ⊕ D`. -/
theorem isReidemeisterTorsion_sum_of_two_term (f : S →+* R) (C D : BasedChainComplex S) (n : ℤ)
    (h0C : ∀ m, m ≠ n + 1 → m ≠ n → C.rank m = 0) (h0D : ∀ m, m ≠ n + 1 → m ≠ n → D.rank m = 0)
    (hrC : C.rank (n + 1) = C.rank n) (hrD : D.rank (n + 1) = D.rank n)
    (U : GL (Fin (C.rank (n + 1))) R) (V : GL (Fin (D.rank (n + 1))) R)
    (hU : ∀ i j, (U : Matrix (Fin (C.rank (n + 1))) (Fin (C.rank (n + 1))) R) i j =
      f (MulOpposite.unop ((C.basis n).repr
        ((C.complex.d (n + 1) n).hom (C.basis (n + 1) j)) (finCongr hrC i))))
    (hV : ∀ i j, (V : Matrix (Fin (D.rank (n + 1))) (Fin (D.rank (n + 1))) R) i j =
      f (MulOpposite.unop ((D.basis n).repr
        ((D.complex.d (n + 1) n).hom (D.basis (n + 1) j)) (finCongr hrD i))))
    (Δ Δ' : Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) (hΔ : C.IsReidemeisterTorsion f Δ)
    (hΔ' : D.IsReidemeisterTorsion f Δ') : (C.sum D).IsReidemeisterTorsion f (Δ * Δ') := by
  rw [isReidemeisterTorsion_unique C f Δ _ hΔ
      (isReidemeisterTorsion_of_two_term f C n h0C hrC U hU),
    isReidemeisterTorsion_unique D f Δ' _ hΔ'
      (isReidemeisterTorsion_of_two_term f D n h0D hrD V hV)]
  have hr : (C.sum D).rank (n + 1) = (C.sum D).rank n := congrArg₂ (· + ·) hrC hrD
  obtain ⟨W, hW, hdet⟩ := exists_matrix_sum_of_two_term f C D n hrC hrD hr U V hU hV
  have h := isReidemeisterTorsion_of_two_term f (C.sum D) n (fun m h1 h2 => by
    show C.rank m + D.rank m = 0
    rw [h0C m h1 h2, h0D m h1 h2]) hr W hW
  have hz : ∀ (x y : Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) (k : ℤ), (x * y) ^ k = x ^ k * y ^ k :=
    fun x y k => mul_zpow x y k
  rw [hdet, QuotientGroup.mk_mul, hz] at h
  exact h

/-- The direct sum of the complexes `S → S`, `x ↦ a x`, and `S → S`, `x ↦ b x`, in the degrees
`1` and `0`: if `f a = u` and `f b = v` are units, its Reidemeister torsion is the class of the
product `u v`. -/
theorem isReidemeisterTorsion_sum_scaledSimple (f : S →+* R) (a b : S) (u v : Rˣ)
    (hu : f a = u) (hv : f b = v) :
    ((scaledSimple (oneRank 1) (oneRank_finite 1) a).sum
        (scaledSimple (oneRank 1) (oneRank_finite 1) b)).IsReidemeisterTorsion f
      (QuotientGroup.mk (u * v)) := by
  have h0 : ∀ (c : S) (m : ℤ), m ≠ 0 + 1 → m ≠ 0 →
      (scaledSimple (oneRank 1) (oneRank_finite 1) c).rank m = 0 := fun c m h1 h2 => by
    show oneRank 1 m + oneRank 1 (m + 1) = 0
    rw [show oneRank 1 m = 0 from if_neg fun h => h1 (by omega),
      show oneRank 1 (m + 1) = 0 from if_neg fun h => h2 (by omega)]
  exact isReidemeisterTorsion_sum_of_two_term f _ _ 0 (h0 a) (h0 b) rfl rfl _ _
    (scalarUnit_apply_scaledSimple_oneRank f a u hu)
    (scalarUnit_apply_scaledSimple_oneRank f b v hv) (QuotientGroup.mk u) (QuotientGroup.mk v)
    ((isReidemeisterTorsion_scaledSimple_iff _ _ _).2 ⟨u, hu.symm, rfl⟩)
    ((isReidemeisterTorsion_scaledSimple_iff _ _ _).2 ⟨v, hv.symm, rfl⟩)

/-- Example: the direct sum of the complexes `ℤ → ℤ`, `x ↦ 2 x`, and `ℤ → ℤ`, `x ↦ 3 x`, has
the Reidemeister torsion `6` over `ℚ`, the product of the Reidemeister torsions `2` and `3` of
the summands. -/
theorem isReidemeisterTorsion_sum_int_two_three :
    ((scaledSimple (oneRank 1) (oneRank_finite 1) (2 : ℤ)).sum
        (scaledSimple (oneRank 1) (oneRank_finite 1) (3 : ℤ))).IsReidemeisterTorsion
      (Int.castRingHom ℚ) (QuotientGroup.mk (Units.mk0 (6 : ℚ) (by norm_num))) := by
  have h := isReidemeisterTorsion_sum_scaledSimple (Int.castRingHom ℚ) 2 3
    (Units.mk0 (2 : ℚ) two_ne_zero) (Units.mk0 (3 : ℚ) three_ne_zero) (by norm_num)
    (by norm_num)
  rwa [show Units.mk0 (2 : ℚ) two_ne_zero * Units.mk0 (3 : ℚ) three_ne_zero =
    Units.mk0 (6 : ℚ) (by norm_num) from Units.ext (by norm_num)] at h

/-- The product and not the sum: the class of `5` is not the Reidemeister torsion over `ℚ` of
the direct sum of `ℤ → ℤ`, `x ↦ 2 x`, and `ℤ → ℤ`, `x ↦ 3 x`. -/
theorem not_isReidemeisterTorsion_sum_int_two_three :
    ¬ ((scaledSimple (oneRank 1) (oneRank_finite 1) (2 : ℤ)).sum
        (scaledSimple (oneRank 1) (oneRank_finite 1) (3 : ℤ))).IsReidemeisterTorsion
      (Int.castRingHom ℚ) (QuotientGroup.mk (Units.mk0 (5 : ℚ) (by norm_num))) := fun h => by
  have h1 := isReidemeisterTorsion_unique _ _ _ _ isReidemeisterTorsion_sum_int_two_three h
  rcases (mk_units_eq_iff _ _).1 h1 with h2 | h2
  · exact absurd (congrArg Units.val h2) (by norm_num)
  · exact absurd (congrArg Units.val h2) (by norm_num)

end DirectSum

section UniversalProperty

variable {S : Type v} [Ring S] {R : Type u} [CommRing R]

/-- The base change inside the Reidemeister torsion, by its universal property: let `D` be a
based complex over `R` with the ranks of `C`, and `F n : C_n → D_n` maps, semilinear over `f`,
that commute with the differentials and send the basis of `C` to the basis of `D`, so that `D`
is `C ⊗_S R` with the induced bases.  Then the Reidemeister torsion of `C` with respect to `f`
is the determinant of the torsion of `D`. -/
theorem isReidemeisterTorsion_iff_of_semilinear (f : S →+* R) (C : BasedChainComplex S)
    (D : BasedChainComplex R) (h : ∀ n, C.rank n = D.rank n)
    (F : ∀ n, C.complex.X n →ₛₗ[RingHom.op f] D.complex.X n)
    (hF : ∀ n i, F n (C.basis n i) = D.basis n (finCongr (h n) i))
    (hd : ∀ n x, (D.complex.d (n + 1) n).hom (F (n + 1) x) = F n ((C.complex.d (n + 1) n).hom x))
    (Δ : Rˣ ⧸ Subgroup.zpowers (-1 : Rˣ)) :
    C.IsReidemeisterTorsion f Δ ↔ ∃ τ : ReducedK₁ R, D.IsTorsion τ ∧ ReducedK₁.det R τ = Δ := by
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    have h1 := isTorsion_of_iso (C.baseChange f) D (baseChangeIso f C D h F hF hd) h τ hτ
    rw [isoTorsion_baseChangeIso, mul_one] at h1
    exact ⟨τ, h1, rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    have h1 := isTorsion_of_iso D (C.baseChange f) (baseChangeIso f C D h F hF hd).symm
      (fun n => (h n).symm) τ hτ
    rw [isoTorsion_baseChangeIso_symm, mul_one] at h1
    exact ⟨τ, h1, rfl⟩

end UniversalProperty

end BasedChainComplex.AcyclicTorsionSanity

end
