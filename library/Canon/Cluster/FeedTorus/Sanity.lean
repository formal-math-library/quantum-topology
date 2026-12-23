import Canon.Cluster.FeedTorus
import Canon.Cluster.Feed.Sanity
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

/-!
# Tests for `Cluster.Feed.torusPoisson`

The coordinates `B_k` and `X_k` of the feed torus are characters: invertible elements of the
coordinate ring that the comultiplication of the torus sends to `B_k ⊗ B_k` and `X_k ⊗ X_k`.
Together with their inverses they generate the coordinate ring, in which the element `(a, x)` of
the lattice is the Laurent monomial `∏ B_k ^ a k * ∏ X_k ^ x k`. Their brackets are
`{B_k, B_l} = 0`, `{X_k, B_l} = d_k⁻¹ δ_kl X_k B_l` and `{X_k, X_l} = ε_kl d_l⁻¹ X_k X_l`, and a
Poisson structure on the coordinate ring is determined by the brackets of the coordinates: the
Poisson structure of the feed torus is the only one with these brackets. The form of the feed
torus is non-degenerate. For the feed of type `B₂` over the rational numbers,
`{X_0, X_1} = X_0 X_1`, `{X_1, B_1} = 1/2 X_1 B_1`, and `{X_0, B_0} = X_0 B_0` is not zero.
-/

namespace Cluster.Feed.torusPoisson

open Cluster.FeedTorus

section Torus

variable (R : Type*) [CommRing R] {I : Type*} [DecidableEq I]

/-- The inverse of the coordinate `B_k`: the character of `(-e_k, 0)`. -/
noncomputable def invB (k : I) : AddMonoidAlgebra R ((I → ℤ) × (I → ℤ)) :=
  AddMonoidAlgebra.single (-Pi.single k 1, 0) 1

/-- The inverse of the coordinate `X_k`: the character of `(0, -e_k)`. -/
noncomputable def invX (k : I) : AddMonoidAlgebra R ((I → ℤ) × (I → ℤ)) :=
  AddMonoidAlgebra.single (0, -Pi.single k 1) 1

/-- The coordinate `B_k` is invertible. -/
theorem invB_mul_coordB (k : I) : invB R k * coordB R k = 1 := by
  rw [invB, coordB, AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
  congr 1
  ext j <;> simp

/-- The coordinate `X_k` is invertible. -/
theorem invX_mul_coordX (k : I) : invX R k * coordX R k = 1 := by
  rw [invX, coordX, AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
  congr 1
  ext j <;> simp

/-- The coordinate `B_k` is a character of the torus: the comultiplication of the coordinate
ring sends it to `B_k ⊗ B_k`. -/
theorem comul_coordB (k : I) :
    Coalgebra.comul (R := R) (coordB R k) = coordB R k ⊗ₜ[R] coordB R k := by
  rw [coordB, AddMonoidAlgebra.comul_single]
  simp

/-- The coordinate `X_k` is a character of the torus: the comultiplication of the coordinate
ring sends it to `X_k ⊗ X_k`. -/
theorem comul_coordX (k : I) :
    Coalgebra.comul (R := R) (coordX R k) = coordX R k ⊗ₜ[R] coordX R k := by
  rw [coordX, AddMonoidAlgebra.comul_single]
  simp

variable [Fintype I]

/-- Every element of the lattice `ℤ^I × ℤ^I` is the combination of the basis vectors `(e_k, 0)`
and `(0, e_k)` with its coordinates as coefficients. -/
theorem eq_sum_zsmul (m : (I → ℤ) × (I → ℤ)) :
    m = ∑ k, m.1 k • ((Pi.single k 1, 0) : (I → ℤ) × (I → ℤ)) +
      ∑ k, m.2 k • ((0, Pi.single k 1) : (I → ℤ) × (I → ℤ)) := by
  ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

/-- The coordinates `B_k`, `X_k` and their inverses generate the coordinate ring of the feed
torus: they form a coordinate system. -/
theorem adjoin_coord :
    Algebra.adjoin R (Set.range (coordB R (I := I)) ∪ Set.range (invB R) ∪
      (Set.range (coordX R) ∪ Set.range (invX R))) = ⊤ := by
  set S := Algebra.adjoin R (Set.range (coordB R (I := I)) ∪ Set.range (invB R) ∪
      (Set.range (coordX R) ∪ Set.range (invX R))) with hS
  let T : AddSubmonoid ((I → ℤ) × (I → ℤ)) :=
    { carrier := {m | AddMonoidAlgebra.single m (1 : R) ∈ S}
      add_mem' := fun {m n} hm hn => by
        have h := S.mul_mem hm hn
        rwa [AddMonoidAlgebra.single_mul_single, mul_one] at h
      zero_mem' := S.one_mem }
  have hz : ∀ g : (I → ℤ) × (I → ℤ), g ∈ T → -g ∈ T → ∀ n : ℤ, n • g ∈ T := by
    intro g hg hg' n
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [natCast_zsmul]
      exact T.nsmul_mem hg n
    · rw [neg_smul, ← smul_neg, natCast_zsmul]
      exact T.nsmul_mem hg' n
  have hB : ∀ k : I, ((Pi.single k 1, 0) : (I → ℤ) × (I → ℤ)) ∈ T := fun k =>
    Algebra.subset_adjoin (Or.inl (Or.inl ⟨k, rfl⟩))
  have hB' : ∀ k : I, -((Pi.single k 1, 0) : (I → ℤ) × (I → ℤ)) ∈ T := fun k => by
    have h : AddMonoidAlgebra.single (-((Pi.single k 1, 0) : (I → ℤ) × (I → ℤ))) (1 : R) ∈ S := by
      rw [Prod.neg_mk, neg_zero]
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨k, rfl⟩))
    exact h
  have hX : ∀ k : I, ((0, Pi.single k 1) : (I → ℤ) × (I → ℤ)) ∈ T := fun k =>
    Algebra.subset_adjoin (Or.inr (Or.inl ⟨k, rfl⟩))
  have hX' : ∀ k : I, -((0, Pi.single k 1) : (I → ℤ) × (I → ℤ)) ∈ T := fun k => by
    have h : AddMonoidAlgebra.single (-((0, Pi.single k 1) : (I → ℤ) × (I → ℤ))) (1 : R) ∈ S := by
      rw [Prod.neg_mk, neg_zero]
      exact Algebra.subset_adjoin (Or.inr (Or.inr ⟨k, rfl⟩))
    exact h
  have hT : ∀ m : (I → ℤ) × (I → ℤ), m ∈ T := fun m => by
    rw [eq_sum_zsmul m]
    exact T.add_mem (T.sum_mem fun k _ => hz _ (hB k) (hB' k) _)
      (T.sum_mem fun k _ => hz _ (hX k) (hX' k) _)
  rw [eq_top_iff]
  intro x _
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem (hx trivial) (hy trivial)
  | single m r =>
    have h := S.smul_mem (hT m) r
    rwa [AddMonoidAlgebra.smul_single', mul_one] at h

/-- The coordinate `B_k` as an invertible element of the coordinate ring. -/
noncomputable def unitB (k : I) : (AddMonoidAlgebra R ((I → ℤ) × (I → ℤ)))ˣ :=
  ⟨coordB R k, invB R k, (mul_comm _ _).trans (invB_mul_coordB R k), invB_mul_coordB R k⟩

/-- The coordinate `X_k` as an invertible element of the coordinate ring. -/
noncomputable def unitX (k : I) : (AddMonoidAlgebra R ((I → ℤ) × (I → ℤ)))ˣ :=
  ⟨coordX R k, invX R k, (mul_comm _ _).trans (invX_mul_coordX R k), invX_mul_coordX R k⟩

/-- The element `(a, x)` of the lattice `ℤ^I × ℤ^I` gives the Laurent monomial
`∏ B_k ^ a k * ∏ X_k ^ x k` in the coordinates. -/
theorem single_eq_prod (m : (I → ℤ) × (I → ℤ)) :
    AddMonoidAlgebra.single m (1 : R) =
      (((∏ k, unitB R k ^ m.1 k) * ∏ k, unitX R k ^ m.2 k :
        (AddMonoidAlgebra R ((I → ℤ) × (I → ℤ)))ˣ) : AddMonoidAlgebra R ((I → ℤ) × (I → ℤ))) := by
  set φ : Multiplicative ((I → ℤ) × (I → ℤ)) →* (AddMonoidAlgebra R ((I → ℤ) × (I → ℤ)))ˣ :=
    (AddMonoidAlgebra.of R ((I → ℤ) × (I → ℤ))).toHomUnits with hφ
  have hB : ∀ k : I, unitB R k = φ (Multiplicative.ofAdd (Pi.single k 1, 0)) := fun k =>
    Units.ext rfl
  have hX : ∀ k : I, unitX R k = φ (Multiplicative.ofAdd (0, Pi.single k 1)) := fun k =>
    Units.ext rfl
  simp only [hB, hX, ← map_zpow, ← map_prod, ← map_mul, ← ofAdd_zsmul, ← ofAdd_sum, ← ofAdd_add]
  rw [← eq_sum_zsmul m]
  rfl

end Torus

section Uniqueness

variable {R : Type*} [CommRing R] {I : Type*} [DecidableEq I] [Fintype I]

/-- The bracket of a Poisson algebra is skew-symmetric. -/
theorem bracket_swap {A : Type*} [CommRing A] [Algebra R A] (P : PoissonAlgebra R A) (a b : A) :
    P.bracket a b = -P.bracket b a := by
  have h := P.bracket_self (a + b)
  simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- The bracket with a fixed element of a Poisson algebra, as a derivation. -/
noncomputable def ad {A : Type*} [CommRing A] [Algebra R A] (P : PoissonAlgebra R A) (a : A) :
    Derivation R A A :=
  Derivation.mk' (P.bracket a) fun b c => by
    rw [P.leibniz, smul_eq_mul, smul_eq_mul]
    ring

/-- Two derivations of the coordinate ring of the feed torus with the same values on the
coordinates `B_k` and `X_k` are equal. -/
theorem derivation_ext
    {D₁ D₂ : Derivation R (AddMonoidAlgebra R ((I → ℤ) × (I → ℤ)))
      (AddMonoidAlgebra R ((I → ℤ) × (I → ℤ)))}
    (hB : ∀ k, D₁ (coordB R k) = D₂ (coordB R k)) (hX : ∀ k, D₁ (coordX R k) = D₂ (coordX R k)) :
    D₁ = D₂ := by
  refine Derivation.ext_of_adjoin_eq_top _ (adjoin_coord R) ?_
  rintro _ ((⟨k, rfl⟩ | ⟨k, rfl⟩) | (⟨k, rfl⟩ | ⟨k, rfl⟩))
  · exact hB k
  · rw [D₁.leibniz_of_mul_eq_one (invB_mul_coordB R k),
      D₂.leibniz_of_mul_eq_one (invB_mul_coordB R k), hB k]
  · exact hX k
  · rw [D₁.leibniz_of_mul_eq_one (invX_mul_coordX R k),
      D₂.leibniz_of_mul_eq_one (invX_mul_coordX R k), hX k]

/-- A Poisson structure on the coordinate ring of the feed torus is determined by the brackets
of the coordinates `B_k` and `X_k`. -/
theorem eq_of_bracket_coord
    (P Q : PoissonAlgebra R (AddMonoidAlgebra R ((I → ℤ) × (I → ℤ))))
    (hBB : ∀ k l, P.bracket (coordB R k) (coordB R l) = Q.bracket (coordB R k) (coordB R l))
    (hXB : ∀ k l, P.bracket (coordX R k) (coordB R l) = Q.bracket (coordX R k) (coordB R l))
    (hXX : ∀ k l, P.bracket (coordX R k) (coordX R l) = Q.bracket (coordX R k) (coordX R l)) :
    P = Q := by
  have h1B : ∀ l, ad P (coordB R l) = ad Q (coordB R l) := fun l =>
    derivation_ext (fun k => hBB l k) fun k => by
      change P.bracket (coordB R l) (coordX R k) = Q.bracket (coordB R l) (coordX R k)
      rw [bracket_swap P, bracket_swap Q, hXB k l]
  have h1X : ∀ l, ad P (coordX R l) = ad Q (coordX R l) := fun l =>
    derivation_ext (fun k => hXB l k) fun k => hXX l k
  have h2 : ∀ b, ad P b = ad Q b := fun b =>
    derivation_ext
      (fun k => by
        change P.bracket b (coordB R k) = Q.bracket b (coordB R k)
        rw [bracket_swap P, bracket_swap Q]
        exact congrArg Neg.neg (congrArg (fun D => D b) (h1B k)))
      (fun k => by
        change P.bracket b (coordX R k) = Q.bracket b (coordX R k)
        rw [bracket_swap P, bracket_swap Q]
        exact congrArg Neg.neg (congrArg (fun D => D b) (h1X k)))
  have h3 : P.bracket = Q.bracket :=
    LinearMap.ext fun b => LinearMap.ext fun c => congrArg (fun D => D c) (h2 b)
  cases P
  cases Q
  cases h3
  rfl

end Uniqueness

section Brackets

variable (R : Type*) [CommRing R] [Algebra ℚ R] {I : Type*} [DecidableEq I] [Fintype I]
  (i : Feed I)

omit [DecidableEq I] in
/-- The bracket of two terms: the bracket of the monomials with exponents `u` and `v` is the
monomial with exponent `u + v` multiplied by the value of the form. -/
theorem bracket_single_single (u v : (I → ℤ) × (I → ℤ)) (r s : R) :
    (i.torusPoisson R).bracket (AddMonoidAlgebra.single u r) (AddMonoidAlgebra.single v s) =
      AddMonoidAlgebra.single (u + v) (algebraMap ℚ R (i.form u v) * r * s) :=
  i.torusBracket_single_single R u v r s

/-- The form vanishes on the exponents of two coordinates `B_k`, `B_l`. -/
theorem form_B_B (k l : I) : i.form (Pi.single k 1, 0) (Pi.single l 1, 0) = 0 := by
  simp [form]

/-- The form on the exponents of the coordinates `X_k` and `B_l` is `d_k⁻¹ δ_kl`. -/
theorem form_X_B (k l : I) :
    i.form (0, Pi.single k 1) (Pi.single l 1, 0) = if k = l then (i.d k : ℚ)⁻¹ else 0 := by
  simp only [form, Pi.zero_apply, Int.cast_zero, sub_zero, mul_zero, Finset.sum_const_zero,
    add_zero]
  rw [Finset.sum_eq_single k]
  · by_cases h : k = l
    · subst h
      simp
    · simp [h]
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- The form on the exponents of the coordinates `X_k` and `X_l` is `ε_kl d_l⁻¹`. -/
theorem form_X_X (k l : I) :
    i.form (0, Pi.single k 1) (0, Pi.single l 1) = (i.ε k l : ℚ) / i.d l := by
  simp only [form, Pi.zero_apply, Int.cast_zero, zero_mul, mul_zero, sub_zero, zero_div,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single l]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ l) h
  · intro j _ hj
    refine Finset.sum_eq_zero fun m _ => ?_
    simp [Pi.single_apply, hj]
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- The coordinates `B_k` commute for the bracket: `{B_k, B_l} = 0`. -/
theorem bracket_coordB_coordB (k l : I) :
    (i.torusPoisson R).bracket (coordB R k) (coordB R l) = 0 := by
  rw [coordB, coordB, bracket_single_single, form_B_B]
  simp

/-- The bracket `{X_k, B_l} = d_k⁻¹ δ_kl X_k B_l`. -/
theorem bracket_coordX_coordB (k l : I) :
    (i.torusPoisson R).bracket (coordX R k) (coordB R l) =
      algebraMap ℚ R (if k = l then (i.d k : ℚ)⁻¹ else 0) • (coordX R k * coordB R l) := by
  rw [coordX, coordB, bracket_single_single, form_X_B, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.smul_single', mul_assoc]

/-- The bracket `{B_l, X_k} = -d_k⁻¹ δ_kl X_k B_l`. -/
theorem bracket_coordB_coordX (k l : I) :
    (i.torusPoisson R).bracket (coordB R l) (coordX R k) =
      -(algebraMap ℚ R (if k = l then (i.d k : ℚ)⁻¹ else 0) • (coordX R k * coordB R l)) := by
  rw [bracket_swap, bracket_coordX_coordB]

/-- The bracket `{X_k, X_l} = ε_kl d_l⁻¹ X_k X_l`. -/
theorem bracket_coordX_coordX (k l : I) :
    (i.torusPoisson R).bracket (coordX R k) (coordX R l) =
      algebraMap ℚ R ((i.ε k l : ℚ) / i.d l) • (coordX R k * coordX R l) := by
  rw [coordX, coordX, bracket_single_single, form_X_X, AddMonoidAlgebra.single_mul_single,
    AddMonoidAlgebra.smul_single', mul_assoc]

/-- The Poisson structure of the feed torus is the only Poisson structure on its coordinate
ring with `{B_k, B_l} = 0`, `{X_k, B_l} = d_k⁻¹ δ_kl X_k B_l` and
`{X_k, X_l} = ε_kl d_l⁻¹ X_k X_l`. -/
theorem eq_torusPoisson (P : PoissonAlgebra R (AddMonoidAlgebra R ((I → ℤ) × (I → ℤ))))
    (hBB : ∀ k l, P.bracket (coordB R k) (coordB R l) = 0)
    (hXB : ∀ k l, P.bracket (coordX R k) (coordB R l) =
      algebraMap ℚ R (if k = l then (i.d k : ℚ)⁻¹ else 0) • (coordX R k * coordB R l))
    (hXX : ∀ k l, P.bracket (coordX R k) (coordX R l) =
      algebraMap ℚ R ((i.ε k l : ℚ) / i.d l) • (coordX R k * coordX R l)) :
    P = i.torusPoisson R :=
  eq_of_bracket_coord P (i.torusPoisson R)
    (fun k l => (hBB k l).trans (bracket_coordB_coordB R i k l).symm)
    (fun k l => (hXB k l).trans (bracket_coordX_coordB R i k l).symm)
    (fun k l => (hXX k l).trans (bracket_coordX_coordX R i k l).symm)

/-- The form of the feed torus is non-degenerate: the Poisson structure is symplectic. -/
theorem exists_form_ne_zero {u : (I → ℤ) × (I → ℤ)} (hu : u ≠ 0) :
    ∃ v, i.form u v ≠ 0 := by
  by_cases h2 : u.2 = 0
  · have h1 : u.1 ≠ 0 := fun h1 => hu (Prod.ext h1 h2)
    obtain ⟨k, hk⟩ := Function.ne_iff.mp h1
    refine ⟨(0, Pi.single k 1), ?_⟩
    have h : i.form u (0, Pi.single k 1) = -((u.1 k : ℚ) / i.d k) := by
      simp only [form, h2, Pi.zero_apply, Int.cast_zero, zero_mul, mul_zero, zero_sub,
        Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single k]
      · simp [neg_div]
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_univ k) h
    rw [h]
    exact neg_ne_zero.mpr (div_ne_zero (Int.cast_ne_zero.mpr hk)
      (Nat.cast_ne_zero.mpr (i.d_pos k).ne'))
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp h2
    refine ⟨(Pi.single k 1, 0), ?_⟩
    have h : i.form u (Pi.single k 1, 0) = (u.2 k : ℚ) / i.d k := by
      simp only [form, Pi.zero_apply, Int.cast_zero, mul_zero, sub_zero, Finset.sum_const_zero,
        add_zero]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_univ k) h
    rw [h]
    exact div_ne_zero (Int.cast_ne_zero.mpr hk) (Nat.cast_ne_zero.mpr (i.d_pos k).ne')

end Brackets

/-! ### The feed of type `B₂` -/

/-- For the feed of type `B₂` over the rational numbers, `{X_0, X_1} = X_0 X_1`. -/
theorem bracket_b2_X0_X1 :
    (b2.torusPoisson ℚ).bracket (coordX ℚ 0) (coordX ℚ 1) = coordX ℚ 0 * coordX ℚ 1 := by
  rw [bracket_coordX_coordX]
  simp [b2]

/-- For the feed of type `B₂` over the rational numbers, `{X_1, X_0} = -X_1 X_0`. -/
theorem bracket_b2_X1_X0 :
    (b2.torusPoisson ℚ).bracket (coordX ℚ 1) (coordX ℚ 0) = -(coordX ℚ 1 * coordX ℚ 0) := by
  rw [bracket_coordX_coordX]
  simp [b2]

/-- For the feed of type `B₂` over the rational numbers, `{X_1, B_1} = 1/2 X_1 B_1`. -/
theorem bracket_b2_X1_B1 :
    (b2.torusPoisson ℚ).bracket (coordX ℚ 1) (coordB ℚ 1) =
      (1 / 2 : ℚ) • (coordX ℚ 1 * coordB ℚ 1) := by
  rw [bracket_coordX_coordB]
  simp [b2]

/-- For the feed of type `B₂` over the rational numbers, `{X_0, B_0} = X_0 B_0`. -/
theorem bracket_b2_X0_B0 :
    (b2.torusPoisson ℚ).bracket (coordX ℚ 0) (coordB ℚ 0) = coordX ℚ 0 * coordB ℚ 0 := by
  rw [bracket_coordX_coordB]
  simp [b2]

/-- For the feed of type `B₂` the coordinates `X_0` and `B_1` commute for the bracket. -/
theorem bracket_b2_X0_B1 :
    (b2.torusPoisson ℚ).bracket (coordX ℚ 0) (coordB ℚ 1) = 0 := by
  rw [bracket_coordX_coordB]
  simp

/-- The Poisson structure of the feed torus is not zero: for the feed of type `B₂` the
coordinates `X_0` and `B_0` do not commute for the bracket. -/
theorem bracket_b2_X0_B0_ne_zero :
    (b2.torusPoisson ℚ).bracket (coordX ℚ 0) (coordB ℚ 0) ≠ 0 := by
  rw [bracket_b2_X0_B0, coordX, coordB, AddMonoidAlgebra.single_mul_single]
  simp

/-- A bracket of elements that are not monomials, for the feed of type `B₂`:
`{X_0 + B_0, X_0 B_0} = X_0² B_0 - X_0 B_0²`. -/
theorem bracket_b2_add :
    (b2.torusPoisson ℚ).bracket (coordX ℚ 0 + coordB ℚ 0) (coordX ℚ 0 * coordB ℚ 0) =
      coordX ℚ 0 ^ 2 * coordB ℚ 0 - coordX ℚ 0 * coordB ℚ 0 ^ 2 := by
  have h1 := bracket_b2_X0_B0
  have h2 : (b2.torusPoisson ℚ).bracket (coordB ℚ 0) (coordX ℚ 0) =
      -(coordX ℚ 0 * coordB ℚ 0) := by
    rw [bracket_swap, h1]
  rw [map_add, LinearMap.add_apply, (b2.torusPoisson ℚ).leibniz, (b2.torusPoisson ℚ).leibniz,
    (b2.torusPoisson ℚ).bracket_self, (b2.torusPoisson ℚ).bracket_self, h1, h2]
  ring

end Cluster.Feed.torusPoisson
