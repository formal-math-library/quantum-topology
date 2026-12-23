/-
Homomorphisms from a group ring to rational functions that factor through Laurent polynomials.
-/
import Canon.Lemmas.Alexander.FoxCalculus
import Canon.LinkPoly.QDegree
import Mathlib.FieldTheory.RatFunc.Degree

/-!
# Coefficients in `ℚ(X)` through `ℤ[t, t⁻¹]`

* `Alexander.laurentToRatFunc`: the ring homomorphism `ℤ[t, t⁻¹] → ℚ(X)` with `t ↦ X`; it is
  injective (`Alexander.laurentToRatFunc_injective`).
* `Alexander.exists_monoidHom_eq_comp_groupRingHom`: a ring homomorphism `φ : ℤ[G] → ℚ(X)` that
  maps the group `G` onto the powers of `X` is the composite of `laurentToRatFunc` with the ring
  homomorphism `ℤ[G] → ℤ[t, t⁻¹]` induced by a surjective homomorphism from `G` to the infinite
  cyclic group.
-/

open scoped LaurentPolynomial

namespace Alexander

variable {G : Type*} [Group G]

/-- The powers `X ^ k`, `k ∈ ℤ`, of the indeterminate of `ℚ(X)` are pairwise distinct. -/
private theorem ratFunc_X_zpow_injective :
    Function.Injective fun k : ℤ => (RatFunc.X : RatFunc ℚ) ^ k := by
  have hdeg : ∀ k : ℤ, RatFunc.intDegree ((RatFunc.X : RatFunc ℚ) ^ k) = k := by
    have hnat : ∀ n : ℕ, RatFunc.intDegree ((RatFunc.X : RatFunc ℚ) ^ n) = n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) RatFunc.X_ne_zero,
          ih, RatFunc.intDegree_X]
        push_cast
        rfl
    intro k
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · rw [zpow_natCast, hnat]
    · rw [zpow_neg, zpow_natCast, RatFunc.intDegree_inv, hnat]
  intro k l h
  have := congrArg RatFunc.intDegree h
  simpa only [hdeg] using this

/-- The ring homomorphism `ℤ[t, t⁻¹] → ℚ(X)` with `t ↦ X`: a Laurent polynomial with integer
coefficients read as a rational function. -/
noncomputable def laurentToRatFunc : ℤ[T;T⁻¹] →+* RatFunc ℚ :=
  LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

/-- The homomorphism `t ↦ X` is the one that reads the link polynomials as rational
functions. -/
theorem laurentToRatFunc_eq_toRatFunc : laurentToRatFunc = LinkPoly.toRatFunc := by
  unfold laurentToRatFunc LinkPoly.toRatFunc
  congr 1
  exact RingHom.ext_int _ _

/-- The monomial `t ^ n` is sent to `X ^ n`. -/
theorem laurentToRatFunc_T (n : ℤ) :
    laurentToRatFunc (LaurentPolynomial.T n) = RatFunc.X ^ n := by
  unfold laurentToRatFunc
  rw [LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

/-- On polynomials, `t ↦ X` is the inclusion of the polynomials into the rational functions
after reading the integer coefficients as rational numbers. -/
theorem laurentToRatFunc_toLaurent (p : Polynomial ℤ) :
    laurentToRatFunc (Polynomial.toLaurent p) =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
  unfold laurentToRatFunc
  rw [LaurentPolynomial.eval₂_toLaurent, ← RatFunc.aeval_X_left_eq_algebraMap]
  simp only [Units.val_mk0, Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

/-- A non-zero Laurent polynomial with integer coefficients is a non-zero rational function. -/
theorem laurentToRatFunc_injective : Function.Injective laurentToRatFunc := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨n, p, hp⟩ := LaurentPolynomial.exists_T_pow f
  have h1 : laurentToRatFunc (Polynomial.toLaurent p) = 0 := by
    rw [hp, map_mul, hf, zero_mul]
  rw [laurentToRatFunc_toLaurent, map_eq_zero_iff _ (RatFunc.algebraMap_injective ℚ)] at h1
  have h2 : p = 0 :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (h1.trans
      (Polynomial.map_zero _).symm)
  rw [h2, map_zero] at hp
  have h3 : f * LaurentPolynomial.T n * LaurentPolynomial.T (-n) = 0 := by
    rw [← hp, zero_mul]
  rwa [mul_assoc, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero,
    mul_one] at h3

/-- **A ring homomorphism `ℤ[G] → ℚ(X)` that maps `G` onto the powers of `X` factors through
`ℤ[t, t⁻¹]`**: it is the composite of `t ↦ X` with the ring homomorphism induced by a surjective
homomorphism `ψ` from `G` to the infinite cyclic group. -/
theorem exists_monoidHom_eq_comp_groupRingHom (φ : MonoidAlgebra ℤ G →+* RatFunc ℚ)
    (hφ : Set.range (fun g : G => φ (MonoidAlgebra.of ℤ G g)) =
      Set.range fun k : ℤ => (RatFunc.X : RatFunc ℚ) ^ k) :
    ∃ ψ : G →* Multiplicative ℤ, Function.Surjective ψ ∧
      φ = laurentToRatFunc.comp (groupRingHom ψ) := by
  have hex : ∀ g : G, ∃ k : ℤ, (RatFunc.X : RatFunc ℚ) ^ k = φ (MonoidAlgebra.of ℤ G g) := by
    intro g
    have : φ (MonoidAlgebra.of ℤ G g) ∈ Set.range fun k : ℤ => (RatFunc.X : RatFunc ℚ) ^ k :=
      hφ ▸ Set.mem_range_self g
    exact this
  choose k hk using hex
  have hmul : ∀ g h : G, k (g * h) = k g + k h := by
    intro g h
    refine ratFunc_X_zpow_injective ?_
    change (RatFunc.X : RatFunc ℚ) ^ k (g * h) = RatFunc.X ^ (k g + k h)
    rw [hk, map_mul, map_mul, zpow_add₀ RatFunc.X_ne_zero, hk, hk]
  let ψ : G →* Multiplicative ℤ := MonoidHom.mk' (fun g => Multiplicative.ofAdd (k g))
    fun g h => by rw [hmul]; rfl
  have hψ : ∀ g, Multiplicative.toAdd (ψ g) = k g := fun g => rfl
  refine ⟨ψ, ?_, ?_⟩
  · intro n
    have : (RatFunc.X : RatFunc ℚ) ^ (Multiplicative.toAdd n) ∈
        Set.range (fun g : G => φ (MonoidAlgebra.of ℤ G g)) :=
      hφ ▸ Set.mem_range_self (Multiplicative.toAdd n)
    obtain ⟨g, hg⟩ := this
    refine ⟨g, ?_⟩
    have h1 : k g = Multiplicative.toAdd n := ratFunc_X_zpow_injective ((hk g).trans hg)
    exact Multiplicative.toAdd.injective ((hψ g).trans h1)
  · refine MonoidAlgebra.ringHom_ext (fun b => ?_) (fun g => ?_)
    · have : (MonoidAlgebra.single (1 : G) b : MonoidAlgebra ℤ G) = (b : MonoidAlgebra ℤ G) := by
        rw [← zsmul_one (b : ℤ), MonoidAlgebra.one_def, MonoidAlgebra.smul_single, smul_eq_mul,
          mul_one]
      rw [this, map_intCast, map_intCast]
    · have h1 : (MonoidAlgebra.single g (1 : ℤ) : MonoidAlgebra ℤ G) = MonoidAlgebra.of ℤ G g :=
        rfl
      rw [h1, RingHom.comp_apply, groupRingHom_of, laurentToRatFunc_T, hψ, hk]

end Alexander
