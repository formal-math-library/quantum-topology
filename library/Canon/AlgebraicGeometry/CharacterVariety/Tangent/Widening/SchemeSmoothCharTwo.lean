import Canon.AlgebraicGeometry.CharacterVariety.Tangent
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.MvPolynomial
import Mathlib.RingTheory.DedekindDomain.Dvr

noncomputable section

open MvPolynomial LaurentPolynomial

namespace Matrix.GeneralLinearGroup.TangentWideningSchemeSmooth

/-- `2 = 0` in the algebraic closure of `𝔽₂`.
Catalogue: qt-def-scheme-smooth-representation. -/
theorem two_eq_zero_algebraicClosure : (2 : AlgebraicClosure (ZMod 2)) = 0 :=
  CharTwo.two_eq_zero

/-- The field of the instance is not `ℂ`: there is no ring isomorphism from the algebraic closure
of `𝔽₂` onto `ℂ`, since `2 = 0` on one side and `2 ≠ 0` on the other.
Catalogue: qt-def-scheme-smooth-representation. -/
theorem not_nonempty_ringEquiv_complex :
    ¬ Nonempty (AlgebraicClosure (ZMod 2) ≃+* ℂ) := by
  rintro ⟨e⟩
  have h := congrArg e two_eq_zero_algebraicClosure
  rw [map_ofNat, map_zero] at h
  exact two_ne_zero h

variable (k : Type) [Field k] [IsAlgClosed k]

/-- A polynomial in the entry of a `1 × 1` matrix that vanishes on `GL₁(k)` is `0`: the vanishing
ideal of `GL₁(k) ⊆ 𝔸¹` is zero, `k` being infinite.
Catalogue: qt-def-scheme-smooth-representation. -/
theorem eq_zero_of_mem_vanishingIdeal {q : MvPolynomial (Fin 1 × Fin 1) k}
    (hq : q ∈ vanishingIdeal k {x : Fin 1 × Fin 1 → k | ∃ g ∈ (⊤ : Subgroup (GL (Fin 1) k)),
      x = fun ij => (g : Matrix (Fin 1) (Fin 1) k) ij.1 ij.2}) : q = 0 :=
  MvPolynomial.eq_of_eval_eq_on_gl fun g => by
    rw [map_zero]
    exact (mem_vanishingIdeal_iff).1 hq _ ⟨g, Subgroup.mem_top g, rfl⟩

/-- Every invertible `1 × 1` matrix over a `k`-algebra `A` is an `A`-point of `GL₁`.
Catalogue: qt-def-scheme-smooth-representation. -/
def topPoints (A : Type) [CommRing A] [Algebra k A] :
    GL (Fin 1) A →* points (⊤ : Subgroup (GL (Fin 1) k)) A :=
  MonoidHom.codRestrict (MonoidHom.id _) _ fun _ _ hq => by
    rw [eq_zero_of_mem_vanishingIdeal k hq, map_zero]

/-- The unit `[a] ∈ GL₁(A)` of a unit `a` of `A`.
Catalogue: qt-def-scheme-smooth-representation. -/
def unitGL (A : Type) [CommRing A] : Aˣ →* GL (Fin 1) A :=
  Units.map (Matrix.scalar (Fin 1) : A →+* Matrix (Fin 1) (Fin 1) A).toMonoidHom

/-- The entry of `[a]`.
Catalogue: qt-def-scheme-smooth-representation. -/
theorem unitGL_apply (A : Type) [CommRing A] (a : Aˣ) (i j : Fin 1) :
    ((unitGL A a : GL (Fin 1) A) : Matrix (Fin 1) (Fin 1) A) i j = a := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
  simp [unitGL]

/-- `γ ↦ T^γ`, the monomials of `k[T, T⁻¹]` as units.
Catalogue: qt-def-scheme-smooth-representation. -/
def tPow : Multiplicative ℤ →* (LaurentPolynomial k)ˣ where
  toFun γ := ⟨T (Multiplicative.toAdd γ), T (-Multiplicative.toAdd γ),
    by rw [← T_add, add_neg_cancel, T_zero], by rw [← T_add, neg_add_cancel, T_zero]⟩
  map_one' := Units.ext T_zero
  map_mul' γ δ := Units.ext (T_add _ _)

/-- The universal point of the torus: `γ ↦ [T^γ] ∈ GL₁(k[T, T⁻¹])`.
Catalogue: qt-def-scheme-smooth-representation. -/
def laurentRep :
    Multiplicative ℤ →* points (⊤ : Subgroup (GL (Fin 1) k)) (LaurentPolynomial k) :=
  (topPoints k _).comp ((unitGL _).comp (tPow k))

/-- `R(ℤ, GL₁) → k[T, T⁻¹]`, `x^γ ↦ T^γ`.
Catalogue: qt-def-scheme-smooth-representation. -/
def toLaurent :
    RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) k)) →ₐ[k]
      LaurentPolynomial k :=
  RepresentationAlgebra.lift (laurentRep k)

/-- `x^γ ↦ T^γ`.
Catalogue: qt-def-scheme-smooth-representation. -/
theorem toLaurent_mk (γ : Multiplicative ℤ) (i j : Fin 1) :
    toLaurent k (Ideal.Quotient.mk _ (X (γ, i, j))) = T (Multiplicative.toAdd γ) :=
  (aeval_X _ _).trans (unitGL_apply _ _ _ _)

/-- `γ ↦ x^γ`, the coordinate of the universal representation of `ℤ` in `GL₁`.
Catalogue: qt-def-scheme-smooth-representation. -/
def coord :
    Multiplicative ℤ →* RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) k)) where
  toFun γ := Ideal.Quotient.mk _ (X (γ, (0 : Fin 1), (0 : Fin 1)))
  map_one' := by
    have h := congrFun (congrFun (RepresentationAlgebra.universalMatrix_one
      (G := (⊤ : Subgroup (GL (Fin 1) k))) (Γ := Multiplicative ℤ)) 0) 0
    rw [Matrix.one_apply_eq] at h
    exact h
  map_mul' γ δ := by
    have h := congrFun (congrFun (RepresentationAlgebra.universalMatrix_mul
      (G := (⊤ : Subgroup (GL (Fin 1) k))) γ δ) 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_one] at h
    exact h

omit [IsAlgClosed k] in
/-- `coord γ = x^γ₀₀`.
Catalogue: qt-def-scheme-smooth-representation. -/
theorem coord_apply (γ : Multiplicative ℤ) :
    coord k γ = Ideal.Quotient.mk _ (X (γ, (0 : Fin 1), (0 : Fin 1))) :=
  rfl

/-- `k[T, T⁻¹] → R(ℤ, GL₁)`, `T^γ ↦ x^γ`.
Catalogue: qt-def-scheme-smooth-representation. -/
def ofLaurent :
    LaurentPolynomial k →ₐ[k]
      RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) k)) :=
  AddMonoidAlgebra.lift k _ ℤ (coord k)

/-- `R(ℤ, GL₁) ≃ k[T, T⁻¹]`: the representation scheme of `ℤ` in `GL₁` is the torus.
Catalogue: qt-def-scheme-smooth-representation. -/
def laurentEquiv :
    RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) k)) ≃ₐ[k]
      LaurentPolynomial k :=
  AlgEquiv.ofAlgHom (toLaurent k) (ofLaurent k)
    ((AddMonoidAlgebra.lift k _ ℤ).symm.injective (MonoidHom.ext fun γ => by
      change toLaurent k (ofLaurent k (AddMonoidAlgebra.single (Multiplicative.toAdd γ) 1)) =
        AddMonoidAlgebra.single (Multiplicative.toAdd γ) 1
      rw [ofLaurent, AddMonoidAlgebra.lift_single, one_smul, ofAdd_toAdd, coord_apply,
        toLaurent_mk]
      rfl))
    (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun x => by
      obtain ⟨γ, i, j⟩ := x
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      change ofLaurent k (toLaurent k (Ideal.Quotient.mk _ (X (γ, 0, 0)))) =
        Ideal.Quotient.mk _ (X (γ, 0, 0))
      rw [toLaurent_mk, ofLaurent, LaurentPolynomial.T, AddMonoidAlgebra.lift_single, one_smul,
        ofAdd_toAdd, coord_apply]))

omit [IsAlgClosed k] in
/-- `k[T, T⁻¹]`, the localization of `k[X]` away from `X`, is a Dedekind domain.
Catalogue: qt-def-scheme-smooth-representation. -/
theorem isDedekindDomain_laurent : IsDedekindDomain (LaurentPolynomial k) :=
  IsLocalization.isDedekindDomain (Polynomial k)
    (powers_le_nonZeroDivisors_of_noZeroDivisors Polynomial.X_ne_zero) _

/-- `R(ℤ, GL₁)` is a regular ring: all its local rings are regular.
Catalogue: qt-def-scheme-smooth-representation. -/
theorem isRegularRing_int_gl1 :
    IsRegularRing (RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) k))) :=
  have := isDedekindDomain_laurent k
  IsRegularRing.of_ringEquiv (laurentEquiv k).symm.toRingEquiv

/-- Every representation `ℤ → GL₁(k)` is scheme smooth, `k` any algebraically closed field.
Catalogue: qt-def-scheme-smooth-representation. -/
theorem isSchemeSmoothRep_int_gl1 (ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) k))) :
    IsSchemeSmoothRep ρ := by
  have := isRegularRing_int_gl1 k
  have := RingHom.ker_isPrime (repPoint ρ)
  unfold IsSchemeSmoothRep
  exact IsRegularRing.isRegularLocalRing_localization _

omit [IsAlgClosed k] in
/-- `r_ρ(x^γ₀₀) = ρ(γ)₀₀`: the `k`-point of `ρ` reads the entry of `ρ(γ)`.
Catalogue: qt-def-scheme-smooth-representation. -/
theorem repPoint_mk_int (ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) k)))
    (γ : Multiplicative ℤ) :
    repPoint ρ (Ideal.Quotient.mk _ (X (γ, (0 : Fin 1), (0 : Fin 1)))) =
      ((ρ γ : GL (Fin 1) k) : Matrix (Fin 1) (Fin 1) k) 0 0 :=
  aeval_X _ _

/-- `x^1 - 1 ≠ 0` in `R(ℤ, GL₁)`: it goes to `T - 1 ≠ 0` in `k[T, T⁻¹]`.
Catalogue: qt-def-scheme-smooth-representation. -/
theorem mk_sub_one_ne_zero :
    (Ideal.Quotient.mk _ (X (Multiplicative.ofAdd (1 : ℤ), (0 : Fin 1), (0 : Fin 1))) - 1 :
      RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) k))) ≠ 0 := by
  intro h
  have h2 := congrArg (toLaurent k) h
  rw [map_sub, map_zero (toLaurent k), map_one (toLaurent k), sub_eq_zero, toLaurent_mk,
    ← T_zero] at h2
  have h3 := congrArg LaurentPolynomial.degree h2
  rw [degree_T, degree_T, toAdd_ofAdd] at h3
  exact one_ne_zero (WithBot.coe_injective h3)

/-- Non-degeneracy: at the trivial representation `ρ = 1` of `ℤ` in `GL₁(k)` the local ring of
`Hom(ℤ, GL₁)` is not a field: its maximal ideal is not `0`.
Catalogue: qt-def-scheme-smooth-representation. -/
theorem maximalIdeal_ne_bot_int_gl1 :
    (have := RingHom.ker_isPrime (repPoint (1 : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) k))))
    IsLocalRing.maximalIdeal (Localization.AtPrime
      (RingHom.ker (repPoint (1 : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) k)))))) ≠ ⊥) := by
  set P := RingHom.ker (repPoint (1 : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) k))))
  have : P.IsPrime := RingHom.ker_isPrime _
  set y : RepresentationAlgebra (Multiplicative ℤ) (⊤ : Subgroup (GL (Fin 1) k)) :=
    Ideal.Quotient.mk _ (X (Multiplicative.ofAdd (1 : ℤ), (0 : Fin 1), (0 : Fin 1))) - 1 with hy
  have hyP : y ∈ P := by
    rw [RingHom.mem_ker, hy, map_sub, map_one (repPoint _), repPoint_mk_int]
    simp
  have hy0 : algebraMap _ (Localization.AtPrime P) y ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl _ y).1 h0
    have h := congrArg (laurentEquiv k) hm
    rw [map_mul, map_zero] at h
    rcases mul_eq_zero.1 h with h | h
    · exact m.2 (by rw [(laurentEquiv k).map_eq_zero_iff.1 h]; exact P.zero_mem)
    · exact mk_sub_one_ne_zero k ((laurentEquiv k).map_eq_zero_iff.1 h)
  intro _ hbot
  have hmem : algebraMap _ (Localization.AtPrime P) y ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ hyP
  rw [hbot, Ideal.mem_bot] at hmem
  exact hy0 hmem

/-- The witness. (1) At `k = K₂`, the algebraic closure of `𝔽₂`, `G = GL₁(K₂)`, `Γ = ℤ`: every
representation is scheme smooth, `r_ρ(x^γ₀₀) = ρ(γ)₀₀`, and at `ρ = 1` the local ring is not a
field; (2) at that same instance the field is not `ℂ`.
Catalogue: qt-def-scheme-smooth-representation. -/
theorem widening_isSchemeSmoothRep_charTwo :
    (∀ ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))),
      IsSchemeSmoothRep ρ) ∧
    (∀ (ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))))
      (γ : Multiplicative ℤ),
      repPoint ρ (Ideal.Quotient.mk _ (X (γ, (0 : Fin 1), (0 : Fin 1)))) =
        ((ρ γ : GL (Fin 1) (AlgebraicClosure (ZMod 2))) :
          Matrix (Fin 1) (Fin 1) (AlgebraicClosure (ZMod 2))) 0 0) ∧
    (have := RingHom.ker_isPrime (repPoint (1 : Multiplicative ℤ →*
      (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2))))))
    IsLocalRing.maximalIdeal (Localization.AtPrime (RingHom.ker (repPoint (1 : Multiplicative ℤ →*
      (⊤ : Subgroup (GL (Fin 1) (AlgebraicClosure (ZMod 2)))))))) ≠ ⊥) ∧
    ¬ Nonempty (AlgebraicClosure (ZMod 2) ≃+* ℂ) :=
  ⟨isSchemeSmoothRep_int_gl1 _, repPoint_mk_int _, maximalIdeal_ne_bot_int_gl1 _,
    not_nonempty_ringEquiv_complex⟩

/-- The printed case given back: every representation `ℤ → GL₁(ℂ)` is scheme smooth.
Catalogue: qt-def-scheme-smooth-representation. -/
theorem isSchemeSmoothRep_int_gl1_complex
    (ρ : Multiplicative ℤ →* (⊤ : Subgroup (GL (Fin 1) ℂ))) : IsSchemeSmoothRep ρ :=
  isSchemeSmoothRep_int_gl1 ℂ ρ

end Matrix.GeneralLinearGroup.TangentWideningSchemeSmooth
