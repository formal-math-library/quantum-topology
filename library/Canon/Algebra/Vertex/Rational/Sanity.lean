import Canon.Algebra.Vertex.Rational
import Canon.Geometry.Manifold.Bordism.DisjointUnion.Sanity
import Canon.Lemmas.RiemannSurface.SphereBundle
import Canon.Lemmas.Vertex.BosonAlgebra
import Canon.Lemmas.Vertex.MovingPoints
import Canon.Models.CommutativeChiralAlgebra
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.RingTheory.Ideal.Basic

noncomputable section

open VertexOperator Topology Filter
open scoped MatrixGroups ComplexConjugate UpperHalfPlane Manifold ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `C(x, 3) = x (x - 1) (x - 2) / 6` for the binomial coefficient of `ℂ`. -/
theorem Ring.choose_three_complex (x : ℂ) : Ring.choose x 3 = x * (x - 1) * (x - 2) / 6 := by
  rw [Ring.choose_eq_smul, smul_eq_mul, ← Polynomial.aeval_eq_smeval, Polynomial.aeval_def,
    ← Polynomial.eval_map, descPochhammer_map]
  simp only [Nat.factorial, Nat.succ_eq_add_one, Nat.reduceAdd, zero_add, mul_one, Nat.reduceMul,
    Nat.cast_ofNat, descPochhammer_succ_eval, descPochhammer_one, Polynomial.eval_X, Nat.cast_one]
  ring

namespace ChiralAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (A : ChiralAlgebra V)

/-- The commutator formula (4.18) `[a_(m), b_(n)] = ∑ⱼ C(m,j) (a_(j) b)_(m+n-j)`: the case `r = 0`
of the Borcherds identity.
Catalogue: qt-con-modes-of-a-chiral-field-and-the-commutator-algebra. -/
theorem lie_ncoeff_apply (a b : V) (m n : ℤ) (v : V) :
    ⁅ncoeff (A.field a) m, ncoeff (A.field b) n⁆ v =
      ∑ᶠ j : ℕ,
        Ring.choose (m : ℂ) j • ncoeff (A.field (ncoeff (A.field a) j b)) (m + n - j) v := by
  have h := A.borcherds a b v m n 0
  simp only [zero_add, add_zero, Int.cast_zero] at h
  rw [h, finsum_eq_single _ 0 ?_]
  · simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      pow_zero, Ring.choose_zero_right', zero_add, mul_one, CharP.cast_eq_zero, sub_zero, add_zero,
      zpow_ofNat, one_smul]
  · intro j hj
    rw [Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul]

/-- The modes `L_n = W^n` of `T(z) = Y(ω, z)` (`h = 2`) satisfy the Virasoro algebra
`[L_m, L_n] = (m - n) L_{m+n} + (c/12)(m³ - m) δ_{m+n,0}`.
Catalogue: qt-con-modes-of-a-chiral-field-and-the-commutator-algebra. -/
theorem lie_mode_conformalVector (m n : ℤ) :
    ⁅A.mode A.conformalVector 2 m, A.mode A.conformalVector 2 n⁆ =
      ((m - n : ℤ) : ℂ) • A.mode A.conformalVector 2 (m + n) +
        (if m + n = 0 then ((m ^ 3 - m : ℤ) : ℂ) / 12 * A.centralCharge else 0) •
          (1 : Module.End ℂ V) := by
  ext v
  simp only [mode]
  rw [A.lie_ncoeff_apply, finsum_eq_finsetSum_of_support_subset (s := Finset.range 4) _ ?_]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat, sub_zero]
    rw [A.translation, A.ncoeff_one_conformalVector, A.ncoeff_two_conformalVector,
      A.ncoeff_three_conformalVector,
      show m + 2 - 1 + (n + 2 - 1) - 1 = m + n + 2 - 1 by ring]
    simp only [map_smul, map_zero, LinearMap.smul_apply, Pi.smul_apply, Pi.zero_apply,
      LinearMap.zero_apply, smul_zero, Ring.choose_zero_right, Ring.choose_one_right, one_smul,
      LinearMap.add_apply, Module.End.one_apply, Ring.choose_three_complex, A.ncoeff_field_vacuum]
    by_cases h : m + n = 0
    · rw [if_pos (show m + 2 - 1 + (n + 2 - 1) - 3 = -1 by omega), if_pos h,
        Module.End.one_apply]
      push_cast
      module
    · rw [if_neg (show ¬(m + 2 - 1 + (n + 2 - 1) - 3 = -1) by omega), if_neg h,
        LinearMap.zero_apply, smul_zero, smul_zero]
      push_cast
      module
  · intro j hj
    rw [Function.mem_support] at hj
    by_contra hj4
    apply hj
    have h4 : (4 : ℤ) ≤ j := by simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hj4; omega
    simp only [Int.cast_sub, Int.cast_add, Int.cast_ofNat, Int.cast_one,
      A.ncoeff_conformalVector_of_four_le j h4, map_zero, Pi.zero_apply, LinearMap.zero_apply,
      smul_zero]

/-- Degenerate case: the zero space carries no chiral algebra (the vacuum is nonzero).
Catalogue: qt-def-chiral-algebra. -/
theorem nontrivial (A : ChiralAlgebra V) : Nontrivial V := ⟨⟨A.vacuum, 0, A.vacuum_ne_zero⟩⟩

/-- The vacuum is `sl₂`-invariant: `L_n |0⟩ = 0` for every `n ≥ -1`.
Catalogue: qt-def-chiral-algebra. -/
theorem mode_conformalVector_vacuum (n : ℤ) (hn : -1 ≤ n) :
    A.mode A.conformalVector 2 n A.vacuum = 0 :=
  A.ncoeff_vacuum_of_nonneg _ _ (by omega)

/-- The identity field `Y(|0⟩, z)` has weight `0` and the single mode `W^0 = 1`.
Catalogue: qt-con-modes-of-a-chiral-field-and-the-commutator-algebra. -/
theorem mode_vacuum (n : ℤ) : A.mode A.vacuum 0 n = if n = 0 then 1 else 0 := by
  rw [mode, A.ncoeff_field_vacuum]
  by_cases h : n = 0
  · rw [if_pos (show n + 0 - 1 = -1 by omega), if_pos h]
  · rw [if_neg (show ¬(n + 0 - 1 = -1) by omega), if_neg h]

/-- The vertex algebra of a chiral algebra has the same vacuum and fields, and its translation is
the Virasoro mode `L₋₁`. -/
theorem toVertexAlgebra_translation :
    A.toVertexAlgebra.vacuum = A.vacuum ∧ A.toVertexAlgebra.Y = A.field ∧
      A.toVertexAlgebra.translation = A.mode A.conformalVector 2 (-1) :=
  ⟨rfl, rfl, rfl⟩

/-- In the vertex algebra of a chiral algebra the translation of the conformal vector is
`L₋₁ ω`, of weight three: `L₀ (T ω) = 3 T ω`. -/
theorem toVertexAlgebra_translation_conformalVector :
    A.mode A.conformalVector 2 0 (A.toVertexAlgebra.translation A.conformalVector) =
      (3 : ℂ) • A.toVertexAlgebra.translation A.conformalVector := by
  have h := LinearMap.congr_fun (A.lie_mode_conformalVector 0 (-1)) A.conformalVector
  simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
    zero_add, sub_neg_eq_add, Int.cast_one,
    one_smul, show ¬((-1 : ℤ) = 0) by decide, if_false, zero_smul, add_zero] at h
  have h0 : A.mode A.conformalVector 2 0 A.conformalVector = (2 : ℂ) • A.conformalVector :=
    A.ncoeff_one_conformalVector
  rw [h0, map_smul, sub_eq_iff_eq_add] at h
  change A.mode A.conformalVector 2 0 (A.mode A.conformalVector 2 (-1) A.conformalVector) =
    (3 : ℂ) • A.mode A.conformalVector 2 (-1) A.conformalVector
  rw [h]
  module

/-- Every mode `W^n` of every chiral field lies in the commutator algebra.
Catalogue: qt-con-modes-of-a-chiral-field-and-the-commutator-algebra. -/
theorem mode_mem_modeAlgebra (a : V) (h n : ℤ) : A.mode a h n ∈ A.modeAlgebra :=
  LieSubalgebra.subset_lieSpan ⟨(a, n + h - 1), rfl⟩

/-- The identity operator (the mode `W^0` of the identity field) lies in the commutator algebra.
Catalogue: qt-con-modes-of-a-chiral-field-and-the-commutator-algebra. -/
theorem one_mem_modeAlgebra : (1 : Module.End ℂ V) ∈ A.modeAlgebra := by
  have h := A.mode_mem_modeAlgebra A.vacuum 0 0
  rwa [A.mode_vacuum, if_pos rfl] at h

/-- The commutator algebra is generated by the modes: every element of it preserves each subspace
`N ⊆ V` stable under all modes `a_(n)` (false for all of `End V` once `0 ≠ N ≠ V`).
Catalogue: qt-con-modes-of-a-chiral-field-and-the-commutator-algebra. -/
theorem apply_mem_of_mem_modeAlgebra (N : Submodule ℂ V)
    (hN : ∀ (a : V) (n : ℤ), ∀ x ∈ N, ncoeff (A.field a) n x ∈ N) :
    ∀ f ∈ A.modeAlgebra, ∀ x ∈ N, f x ∈ N := by
  let L : LieSubalgebra ℂ (Module.End ℂ V) :=
    { carrier := {f | ∀ x ∈ N, f x ∈ N}
      add_mem' := fun hf hg x hx => N.add_mem (hf x hx) (hg x hx)
      zero_mem' := fun x _ => N.zero_mem
      smul_mem' := fun c f hf x hx => N.smul_mem c (hf x hx)
      lie_mem' := fun {f g} hf hg x hx => by
        rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
          Module.End.mul_apply]
        exact N.sub_mem (hf _ (hg x hx)) (hg _ (hf x hx)) }
  have hle : A.modeAlgebra ≤ L := by
    rw [modeAlgebra, LieSubalgebra.lieSpan_le]
    rintro _ ⟨p, rfl⟩
    exact fun x hx => hN p.1 p.2 x hx
  exact fun f hf => hle hf

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The chiral algebra acts on itself: the orbit `[φ₀]` of the identity is `A` itself.
Catalogue: qt-def-action-of-the-chiral-algebra-on-non-chiral-primary-fields. -/
theorem isRepresentation_field : A.IsRepresentation A.field :=
  ⟨A.ncoeff_field_vacuum, A.borcherds⟩

/-- Non-instance: the zero action on `M ≠ 0` is not a representation (`Y_M(|0⟩, z)` must be `1`).
Catalogue: qt-def-action-of-the-chiral-algebra-on-non-chiral-primary-fields. -/
theorem not_isRepresentation_zero [Nontrivial M] :
    ¬A.IsRepresentation (0 : V →ₗ[ℂ] VertexOperator ℂ M) := by
  intro h
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have h1 := (LinearMap.congr_fun (h.1 (-1)) x).symm
  simp only [Int.reduceNeg, ↓reduceIte, Module.End.one_apply, LinearMap.zero_apply, map_zero,
    Pi.zero_apply] at h1
  exact hx h1

/-- The vacuum is a highest weight vector of weight `0` for `A` acting on itself.
Catalogue: qt-def-action-of-the-chiral-algebra-on-non-chiral-primary-fields. -/
theorem isHighestWeightVector_vacuum : A.IsHighestWeightVector A.field A.vacuum 0 :=
  ⟨A.vacuum_ne_zero, by rw [A.ncoeff_vacuum_of_nonneg _ 1 zero_le_one, zero_smul],
    fun a ha _ n hn => A.ncoeff_vacuum_of_nonneg a _ (by omega)⟩

/-- Non-instance: the vacuum has `L_0`-weight `0`, so it is no highest weight vector of weight
`h ≠ 0`.
Catalogue: qt-def-action-of-the-chiral-algebra-on-non-chiral-primary-fields. -/
theorem not_isHighestWeightVector_vacuum {h : ℂ} (hh : h ≠ 0) :
    ¬A.IsHighestWeightVector A.field A.vacuum h := by
  rintro ⟨-, h0, -⟩
  rw [A.ncoeff_vacuum_of_nonneg _ 1 zero_le_one] at h0
  exact A.vacuum_ne_zero ((smul_eq_zero.mp h0.symm).resolve_left hh)

/-- Degenerate case: the zero vector is no highest weight vector, of any weight.
Catalogue: qt-def-action-of-the-chiral-algebra-on-non-chiral-primary-fields. -/
theorem not_isHighestWeightVector_zero (YM : V →ₗ[ℂ] VertexOperator ℂ M) (h : ℂ) :
    ¬A.IsHighestWeightVector YM 0 h :=
  fun hv => hv.1 rfl

/-- Degenerate case: the zero module is not irreducible.
Catalogue: qt-def-action-of-the-chiral-algebra-on-non-chiral-primary-fields. -/
theorem not_isIrreducible_punit (YM : V →ₗ[ℂ] VertexOperator ℂ PUnit) : ¬IsIrreducible YM :=
  fun h => not_nontrivial PUnit h.1

/-- Every action on the line `ℂ` is irreducible (its only subspaces are `0` and `ℂ`).
Catalogue: qt-def-action-of-the-chiral-algebra-on-non-chiral-primary-fields. -/
theorem isIrreducible_complex (YM : V →ₗ[ℂ] VertexOperator ℂ ℂ) : IsIrreducible YM :=
  ⟨inferInstance, fun N _ => eq_bot_or_eq_top N⟩

/-- Non-instance: the zero action on `ℂ²` is reducible, since the line `ℂ × 0` is stable under
every mode and is neither `0` nor `ℂ²`.
Catalogue: qt-def-action-of-the-chiral-algebra-on-non-chiral-primary-fields. -/
theorem not_isIrreducible_zero_prod :
    ¬IsIrreducible (0 : V →ₗ[ℂ] VertexOperator ℂ (ℂ × ℂ)) := by
  rintro ⟨-, h⟩
  rcases h (LinearMap.range (LinearMap.inl ℂ ℂ ℂ)) (fun a n x _ => by
      rw [LinearMap.zero_apply, map_zero, Pi.zero_apply, LinearMap.zero_apply]
      exact Submodule.zero_mem _) with h0 | h0
  · have : ((1 : ℂ), (0 : ℂ)) ∈ LinearMap.range (LinearMap.inl ℂ ℂ ℂ) := ⟨1, rfl⟩
    rw [h0, Submodule.mem_bot] at this
    simp only [Prod.mk_eq_zero, one_ne_zero, false_and] at this
  · have : ((0 : ℂ), (1 : ℂ)) ∈ LinearMap.range (LinearMap.inl ℂ ℂ ℂ) := h0 ▸ Submodule.mem_top
    obtain ⟨y, hy⟩ := this
    simp only [LinearMap.inl_apply, Prod.mk.injEq, zero_ne_one, and_false] at hy

/-- A highest weight vector is Virasoro-primary: `L_n v = ω_(n+1) v = 0` for `n > 0` (the
annihilation clause at the conformal vector `ω`, of weight `2`).
Catalogue: qt-def-action-of-the-chiral-algebra-on-non-chiral-primary-fields. -/
theorem IsHighestWeightVector.ncoeff_conformalVector_add_one {YM : V →ₗ[ℂ] VertexOperator ℂ M}
    {v : M} {h : ℂ} (hv : A.IsHighestWeightVector YM v h) (n : ℤ) (hn : 0 < n) :
    ncoeff (YM A.conformalVector) (n + 1) v = 0 := by
  have := hv.2.2 A.conformalVector 2 (by exact_mod_cast A.ncoeff_one_conformalVector) n hn
  rwa [show n + ((2 : ℕ) : ℤ) - 1 = n + 1 by push_cast; ring] at this

/-- A highest weight vector is killed by the zero mode of the field of every state of weight `0`:
with the vacuum alone in weight `0`, the field of the identity has no pole at it. -/
theorem IsHighestWeightVector.ncoeff_zero_of_weight_zero {YM : V →ₗ[ℂ] VertexOperator ℂ M}
    {v : M} {h : ℂ} (hv : A.IsHighestWeightVector YM v h) {a : V}
    (ha : ncoeff (A.field A.conformalVector) 1 a = 0) : ncoeff (YM a) 0 v = 0 := by
  simpa using hv.2.2 a 0 (by simpa using ha) 1 one_pos

/-- The commutator formula on a representation `Y_M`:
`[a_(m), b_(n)] = ∑ⱼ C(m,j) (a_(j) b)_(m+n-j)` on `M`, the case `r = 0` of the Borcherds identity.
Catalogue: qt-def-action-of-the-chiral-algebra-on-non-chiral-primary-fields. -/
theorem IsRepresentation.lie_ncoeff_apply {YM : V →ₗ[ℂ] VertexOperator ℂ M}
    (hYM : A.IsRepresentation YM) (a b : V) (m n : ℤ) (v : M) :
    ⁅ncoeff (YM a) m, ncoeff (YM b) n⁆ v =
      ∑ᶠ j : ℕ, Ring.choose (m : ℂ) j • ncoeff (YM (ncoeff (A.field a) j b)) (m + n - j) v := by
  have h := hYM.2 a b v m n 0
  simp only [zero_add, add_zero, Int.cast_zero] at h
  rw [h, finsum_eq_single _ 0 ?_]
  · simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, Module.End.mul_apply,
      pow_zero, Ring.choose_zero_right', zero_add, mul_one, CharP.cast_eq_zero, sub_zero, add_zero,
      zpow_ofNat, one_smul]
  · intro j hj
    rw [Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), mul_zero, zero_smul]

/-- The binomial coefficient of `ℂ` at a negative integer,
`C(-k-1, j) = (-1)^j C(k+j, j)`. -/
theorem choose_neg_natCast_sub_one (k j : ℕ) :
    Ring.choose (-(k : ℂ) - 1) j = (-1) ^ j * ((k + j).choose j : ℂ) := by
  rw [show -(k : ℂ) - 1 = -((k + 1 : ℕ) : ℂ) by push_cast; ring, Ring.choose_neg,
    show ((k + 1 : ℕ) : ℂ) + j - 1 = ((k + j : ℕ) : ℂ) by push_cast; ring, Ring.choose_natCast,
    Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_negOnePow_natCast, smul_eq_mul]

/-- A sum over `j : ℕ` of terms supported at `(j : ℤ) = k`. -/
theorem finsum_ite_natCast_eq (k : ℤ) (f : ℕ → ℂ) :
    ∑ᶠ j : ℕ, (if (j : ℤ) = k then f j else 0) = if 0 ≤ k then f k.toNat else 0 := by
  split_ifs with hk
  · rw [finsum_eq_single _ k.toNat fun j hj => if_neg (by omega), if_pos (by omega)]
  · exact finsum_eq_zero_of_forall_eq_zero fun j => if_neg (by omega)

/-- The Borcherds identity of the trivial vertex algebra, `C(m, -1-r)` against
`(-1)^q C(r, q)` at `m + n + r = -2`. -/
theorem choose_borcherds_trivial (m n r : ℤ) (h : m + n + r = -2) :
    (if 0 ≤ -1 - r then Ring.choose (m : ℂ) (-1 - r).toNat else 0) =
      (if 0 ≤ -1 - n then (-1) ^ (-1 - n).toNat * Ring.choose (r : ℂ) (-1 - n).toNat else 0) -
        (-1 : ℂ) ^ r *
          (if 0 ≤ -1 - m then (-1) ^ (-1 - m).toNat * Ring.choose (r : ℂ) (-1 - m).toNat
            else 0) := by
  rcases le_or_gt 0 r with hr | hr
  · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hr
    rw [if_neg (show ¬0 ≤ -1 - (r : ℤ) by omega), Int.cast_natCast, zpow_natCast]
    rcases le_or_gt 0 m with hm | hm
    · rw [if_neg (show ¬0 ≤ -1 - m by omega), mul_zero, sub_zero,
        if_pos (show 0 ≤ -1 - n by omega), Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
    · rcases le_or_gt 0 n with hn | hn
      · rw [if_neg (show ¬0 ≤ -1 - n by omega), zero_sub, if_pos (show 0 ≤ -1 - m by omega),
          Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero, mul_zero, neg_zero]
      · obtain ⟨p, hp⟩ : ∃ p : ℕ, -1 - m = p := ⟨(-1 - m).toNat, by omega⟩
        obtain ⟨q, hq⟩ : ∃ q : ℕ, -1 - n = q := ⟨(-1 - n).toNat, by omega⟩
        obtain rfl : r = p + q := by omega
        rw [if_pos (show 0 ≤ -1 - m by omega), if_pos (show 0 ≤ -1 - n by omega), hp, hq,
          Int.toNat_natCast, Int.toNat_natCast,
          Ring.choose_natCast, Ring.choose_natCast, Nat.choose_symm_add]
        have h2 : (-1 : ℂ) ^ (p + q) * (-1) ^ p = (-1) ^ q := by
          rw [pow_add, mul_right_comm, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow,
            one_mul]
        linear_combination ((p + q).choose q : ℂ) * h2
  · obtain ⟨s, hs⟩ : ∃ s : ℕ, -1 - r = s := ⟨(-1 - r).toNat, by omega⟩
    have hr' : r = -(s : ℤ) - 1 := by omega
    have hz : (-1 : ℂ) ^ r = -(-1) ^ s := by
      rw [hr', zpow_sub₀ (neg_ne_zero.mpr one_ne_zero), zpow_neg, zpow_natCast, zpow_one,
        ← inv_pow, inv_neg_one, div_neg, div_one]
    have hc (j : ℕ) : Ring.choose (r : ℂ) j = (-1) ^ j * ((s + j).choose j : ℂ) := by
      rw [hr', Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one,
        choose_neg_natCast_sub_one]
    rw [if_pos (show 0 ≤ -1 - r by omega), hs, Int.toNat_natCast, hz, hc, hc]
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [Int.cast_natCast, Ring.choose_natCast, if_neg (show ¬0 ≤ -1 - (m : ℤ) by omega),
        mul_zero, sub_zero]
      rcases le_or_gt 0 n with hn | hn
      · rw [if_neg (show ¬0 ≤ -1 - n by omega), Nat.choose_eq_zero_of_lt (by omega),
          Nat.cast_zero]
      · obtain ⟨q, hq⟩ : ∃ q : ℕ, -1 - n = q := ⟨(-1 - n).toNat, by omega⟩
        obtain rfl : m = q + s := by omega
        rw [if_pos (show 0 ≤ -1 - n by omega), hq, Int.toNat_natCast, ← mul_assoc, ← pow_add,
          ← two_mul, pow_mul,
          neg_one_sq, one_pow, one_mul, Nat.add_comm s q, Nat.choose_symm_add]
    · obtain ⟨p, hp⟩ : ∃ p : ℕ, -1 - m = p := ⟨(-1 - m).toNat, by omega⟩
      have hm' : m = -(p : ℤ) - 1 := by omega
      rw [if_pos (show 0 ≤ -1 - m by omega), if_neg (show ¬0 ≤ -1 - n by omega), hp,
        Int.toNat_natCast, hm', Int.cast_sub,
        Int.cast_neg, Int.cast_natCast, Int.cast_one, choose_neg_natCast_sub_one,
        Nat.add_comm s p, Nat.choose_symm_add]
      have h2 : (-1 : ℂ) ^ p * (-1) ^ p = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      linear_combination (-(-1) ^ s * ((p + s).choose s : ℂ)) * h2

/-- A function on `ℕ` supported at `(j : ℤ) = k` has finite support. -/
theorem finite_support_ite_natCast_eq (k : ℤ) (f : ℕ → ℂ) :
    (Function.support fun j : ℕ => if (j : ℤ) = k then f j else 0).Finite :=
  (Set.finite_singleton k.toNat).subset fun j hj => by
    by_contra h
    exact hj (if_neg (by rw [Set.mem_singleton_iff] at h; omega))

/-- The coefficients of the identity field on `ℂ` are bounded below. -/
theorem bddBelow_idCoeff (x : ℂ) :
    BddBelow (Function.support fun y : ℤ => (if y = 0 then (1 : Module.End ℂ ℂ) else 0) x) :=
  ⟨0, fun k hk => by
    by_contra h
    exact hk (show (if k = 0 then (1 : Module.End ℂ ℂ) else 0) x = 0 by
      rw [if_neg (by omega)]; rfl)⟩

/-- The identity field on `ℂ`. -/
def idField : VertexOperator ℂ ℂ :=
  VertexOperator.of_coeff (fun k => if k = 0 then 1 else 0) bddBelow_idCoeff

/-- The modes of the identity field. -/
theorem ncoeff_idField (n : ℤ) : ncoeff idField n = if n = -1 then 1 else 0 := by
  rw [idField, ncoeff_of_coeff]
  by_cases h : n = -1
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

/-- The state-field map `a ↦ a • 1` of the trivial vertex algebra `ℂ`. -/
def trivialField : ℂ →ₗ[ℂ] VertexOperator ℂ ℂ := LinearMap.toSpanSingleton ℂ _ idField

/-- The modes of `Y(a, z) = a` on a vector. -/
theorem ncoeff_trivialField_apply (a : ℂ) (n : ℤ) (v : ℂ) :
    ncoeff (trivialField a) n v = if n = -1 then a * v else 0 := by
  rw [trivialField, LinearMap.toSpanSingleton_apply, map_smul, Pi.smul_apply, LinearMap.smul_apply,
    ncoeff_idField]
  split_ifs
  · rw [Module.End.one_apply, smul_eq_mul]
  · rw [LinearMap.zero_apply, smul_zero]

/-- The modes of `Y(a, z) = a`. -/
theorem ncoeff_trivialField (a : ℂ) (n : ℤ) :
    ncoeff (trivialField a) n = if n = -1 then a • (1 : Module.End ℂ ℂ) else 0 := by
  ext
  rw [ncoeff_trivialField_apply]
  split_ifs
  · rw [LinearMap.smul_apply, Module.End.one_apply, smul_eq_mul]
  · rfl

/-- Inhabitant: the trivial vertex algebra `ℂ` (`|0⟩ = 1`, `Y(a, z) = a`, `ω = 0`, `c = 0`), the
simple Virasoro vacuum module `L(0, 0)`; every law is proved, the Borcherds identity through
`choose_borcherds_trivial`.
Catalogue: qt-def-chiral-algebra. -/
def trivialChiralAlgebra : ChiralAlgebra ℂ where
  vacuum := 1
  field := trivialField
  conformalVector := 0
  centralCharge := 0
  vacuum_ne_zero := one_ne_zero
  ncoeff_field_vacuum n := by rw [ncoeff_trivialField, one_smul]
  ncoeff_neg_one_vacuum a := by rw [ncoeff_trivialField_apply, if_pos rfl, mul_one]
  ncoeff_vacuum_of_nonneg a n hn := by rw [ncoeff_trivialField_apply, if_neg (by omega)]
  borcherds a b v m n r := by
    have hL (j : ℕ) : Ring.choose (m : ℂ) j •
        ncoeff (trivialField (ncoeff (trivialField a) (r + j) b)) (m + n - j) v =
          if (j : ℤ) = -1 - r then
            (if m + n + r = -2 then Ring.choose (m : ℂ) j * (a * b * v) else 0) else 0 := by
      simp only [ncoeff_trivialField_apply]
      split_ifs <;> first | omega | simp only [smul_eq_mul, mul_assoc, zero_mul, mul_zero]
    have hR (j : ℕ) : ((-1) ^ j * Ring.choose (r : ℂ) j) •
        (ncoeff (trivialField a) (m + r - j) (ncoeff (trivialField b) (n + j) v) -
          (-1 : ℂ) ^ r • ncoeff (trivialField b) (n + r - j) (ncoeff (trivialField a) (m + j) v)) =
          (if (j : ℤ) = -1 - n then (if m + n + r = -2 then
            (-1) ^ j * Ring.choose (r : ℂ) j * (a * b * v) else 0) else 0) +
          (if (j : ℤ) = -1 - m then (if m + n + r = -2 then
            -((-1 : ℂ) ^ r * ((-1) ^ j * Ring.choose (r : ℂ) j)) * (a * b * v) else 0) else 0) := by
      simp only [ncoeff_trivialField_apply]
      split_ifs <;> first | omega | (simp only [smul_eq_mul, mul_zero, sub_zero, zero_sub,
        add_zero, zero_add] <;> ring)
    rw [finsum_congr hL, finsum_congr hR, finsum_add_distrib (finite_support_ite_natCast_eq _ _)
      (finite_support_ite_natCast_eq _ _), finsum_ite_natCast_eq, finsum_ite_natCast_eq,
      finsum_ite_natCast_eq]
    have hc := choose_borcherds_trivial m n r
    by_cases hs : m + n + r = -2
    · have hc := hc hs
      simp only [if_pos hs] at hc ⊢
      split_ifs at hc ⊢ <;> linear_combination (a * b * v) * hc
    · simp only [if_neg hs, ite_self, add_zero]
  ncoeff_one_conformalVector := by
    simp only [map_zero, Pi.zero_apply, smul_zero]
  ncoeff_two_conformalVector := by simp only [map_zero, Pi.zero_apply]
  ncoeff_three_conformalVector := by
    simp only [map_zero, Pi.zero_apply, zero_div, zero_smul]
  ncoeff_conformalVector_of_four_le j _ := by simp only [map_zero, Pi.zero_apply]
  translation a n := by
    refine LinearMap.ext fun v => ?_
    simp only [ncoeff_trivialField_apply, LinearMap.smul_apply, zero_mul, ite_self, smul_ite,
      smul_zero]
    split_ifs with h
    · rw [show n = 0 by omega, Int.cast_zero, neg_zero, zero_smul]
    · rfl
  iSup_eigenspace := by
    refine eq_top_iff.mpr fun x _ => Submodule.mem_iSup_of_mem 0 ?_
    simp only [map_zero, Pi.zero_apply, CharP.cast_eq_zero, Module.End.eigenspace_zero,
      LinearMap.ker_zero, Submodule.mem_top]

/-- The chiral algebra laws are jointly satisfiable: `ℂ` carries the trivial chiral algebra.
Catalogue: qt-def-chiral-algebra. -/
theorem nonempty_chiralAlgebra_complex : Nonempty (ChiralAlgebra ℂ) := ⟨trivialChiralAlgebra⟩

end ChiralAlgebra

namespace CFT

/-- A finite sum of holomorphic times antiholomorphic functions near `x` is continuous at `x`. -/
theorem continuousAt_of_eq_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {ι : Type*}
    [Fintype ι] {G : E → ℂ} {U : Set E} {F F' : ι → E → ℂ} (hF : ∀ I, AnalyticOnNhd ℂ (F I) U)
    (hF' : ∀ I, AnalyticOnNhd ℂ (F' I) U) (hG : ∀ y ∈ U, G y = ∑ I, F I y * conj (F' I y))
    {x : E} (hx : U ∈ 𝓝 x) : ContinuousAt G x := by
  have hc : ContinuousOn (fun y => ∑ I, F I y * conj (F' I y)) U :=
    continuousOn_finsetSum _ fun I _ => (hF I).continuousOn.mul
      (Complex.continuous_conj.comp_continuousOn (hF' I).continuousOn)
  exact (hc.congr fun y hy => hG y hy).continuousAt hx

/-- Non-instance: no finite sum `∑ F_I · conj ∘ F'_I` of holomorphic functions is `|z|` near `0`:
such a sum is `ℝ`-differentiable there, while `|·|` on the real line is not. -/
theorem not_eq_sum_norm {ι : Type*} [Fintype ι] {U : Set ℂ} (hU : U ∈ 𝓝 0) (F F' : ι → ℂ → ℂ)
    (hF : ∀ I, AnalyticOnNhd ℂ (F I) U) (hF' : ∀ I, AnalyticOnNhd ℂ (F' I) U)
    (hG : ∀ z ∈ U, ((‖z‖ : ℝ) : ℂ) = ∑ I, F I z * conj (F' I z)) : False := by
  refine not_differentiableAt_abs_zero ?_
  have h0 : (0 : ℂ) ∈ U := mem_of_mem_nhds hU
  have hS : DifferentiableAt ℝ (fun z => ∑ I, F I z * conj (F' I z)) 0 :=
    DifferentiableAt.fun_sum fun I _ =>
      ((hF I 0 h0).differentiableAt.restrictScalars ℝ).mul
        (Complex.conjCLE.differentiableAt.comp 0
          ((hF' I 0 h0).differentiableAt.restrictScalars ℝ))
  have hG : DifferentiableAt ℝ (fun z : ℂ => ((‖z‖ : ℝ) : ℂ)) 0 :=
    hS.congr_of_eventuallyEq (mem_of_superset hU fun z hz => hG z hz)
  have hG' : DifferentiableAt ℝ (fun z : ℂ => ((‖z‖ : ℝ) : ℂ)) (Complex.ofRealCLM 0) := by
    rwa [map_zero]
  have h := Complex.reCLM.differentiableAt.comp (0 : ℝ)
    (hG'.comp (0 : ℝ) Complex.ofRealCLM.differentiableAt)
  have habs : (abs : ℝ → ℝ) =
      ⇑Complex.reCLM ∘ (fun z : ℂ => ((‖z‖ : ℝ) : ℂ)) ∘ ⇑Complex.ofRealCLM := by
    funext t
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.reCLM_apply,
      Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs]
  rw [habs]
  exact h

/-- `exp (z z̄) = ∑ₙ zⁿ z̄ⁿ / n!` is no finite sum of holomorphic times antiholomorphic functions near `0`.
From `exp (z z̄) = ∑ F_I(z) g_I(z̄)` (`g_I = conj ∘ F'_I ∘ conj`), the identity theorem in one
variable gives `exp (z w) = ∑ F_I(z) g_I(w)` at `z = a i`, `w = b i` (`a`, `b` small and real).
At `a = j p`, `b = k p` (`j, k ≤ N = #I`) the left side is the invertible Vandermonde matrix
`(exp (-p²))^{jk}` of size `N + 1`, the right side a product through `I`, of rank `≤ N`. -/
theorem not_eq_sum_exp_mul_conj {ι : Type*} [Fintype ι] {U : Set ℂ} (hU : U ∈ 𝓝 0)
    (F F' : ι → ℂ → ℂ) (hF : ∀ I, AnalyticOnNhd ℂ (F I) U) (hF' : ∀ I, AnalyticOnNhd ℂ (F' I) U)
    (hG : ∀ z ∈ U, Complex.exp (z * conj z) = ∑ I, F I z * conj (F' I z)) : False := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  let f := F
  let g : ι → ℂ → ℂ := fun I w => conj (F' I (conj w))
  have hf : ∀ I, DifferentiableOn ℂ (f I) (Metric.ball 0 ρ) := fun I =>
    ((hF I).mono hball).differentiableOn
  have hg : ∀ I, DifferentiableOn ℂ (g I) (Metric.ball 0 ρ) := fun I w hw => by
    have hw' : conj w ∈ U := hball (by
      rwa [Metric.mem_ball, dist_zero_right, Complex.norm_conj, ← dist_zero_right])
    have h := (hF' I (conj w) hw').differentiableAt.conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableWithinAt
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) ρ,
      Complex.exp (z * conj z) = ∑ I, f I z * g I (conj z) := fun z hz => by
    rw [hG z (hball hz)]
    simp only [f, g, Complex.conj_conj]
  have hmaps : ∀ s : ℂ, ‖s‖ < ρ / 2 →
      Set.MapsTo (fun w => w + s) (Metric.ball 0 (ρ / 2)) (Metric.ball 0 ρ) :=
    fun s hs w hw => by
      rw [Metric.mem_ball, dist_zero_right] at hw ⊢
      linarith [norm_add_le w s]
  have hext : ∀ a b : ℝ, |a| < ρ / 2 → |b| < ρ / 2 →
      Complex.exp (a * Complex.I * (b * Complex.I)) =
        ∑ I, f I (a * Complex.I) * g I (b * Complex.I) := by
    intro a b ha hb
    set c : ℝ := (a - b) / 2
    have hc : ‖(c : ℂ) * Complex.I‖ < ρ / 2 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      simp only [c, abs_div, abs_two]
      linarith [abs_sub a b]
    have hc' : ‖-((c : ℂ) * Complex.I)‖ < ρ / 2 := by rwa [norm_neg]
    let φ : ℂ → ℂ := fun w => Complex.exp ((w + c * Complex.I) * (w + -(c * Complex.I))) -
      ∑ I, f I (w + c * Complex.I) * g I (w + -(c * Complex.I))
    have hφ : DifferentiableOn ℂ φ (Metric.ball 0 (ρ / 2)) := by
      refine DifferentiableOn.sub (by fun_prop) (DifferentiableOn.fun_sum fun I _ => ?_)
      exact ((hf I).comp (differentiableOn_id.add_const _) (hmaps _ hc)).mul
        ((hg I).comp (differentiableOn_id.add_const _) (hmaps _ hc'))
    have hreal : ∀ t : ℝ, |t| < ρ / 2 → φ t = 0 := by
      intro t ht
      have ht' : (t : ℂ) ∈ Metric.ball 0 (ρ / 2) := by
        rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      have hconj : (t : ℂ) + -(c * Complex.I) = conj ((t : ℂ) + c * Complex.I) := by
        rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
          mul_neg]
      simp only [φ]
      rw [hconj, hsum _ (hmaps _ hc ht'), sub_self]
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), φ w = 0 := by
      have htend : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
            nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun t ht => Complex.ofReal_ne_zero.2 ht)
      refine htend.frequently (Eventually.frequently ?_)
      refine eventually_nhdsWithin_of_eventually_nhds
        (Metric.eventually_nhds_iff.2 ⟨ρ / 2, half_pos hρ, fun t ht => hreal t ?_⟩)
      rwa [Real.dist_eq, sub_zero] at ht
    have hzero := ((Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).2 hφ
      ).eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected
        (Metric.mem_ball_self (half_pos hρ)) hfreq
    have hmem : (((a + b) / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball 0 (ρ / 2) := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
      linarith [abs_add_le a b]
    have h := hzero hmem
    have h1 : (((a + b) / 2 : ℝ) : ℂ) * Complex.I + c * Complex.I = a * Complex.I := by
      simp only [c]; push_cast; ring
    have h2 : (((a + b) / 2 : ℝ) : ℂ) * Complex.I + -(c * Complex.I) = b * Complex.I := by
      simp only [c]; push_cast; ring
    simp only [φ, h1, h2, Pi.zero_apply] at h
    exact sub_eq_zero.1 h
  set N := Fintype.card ι
  set p : ℝ := ρ / (2 * (N + 1))
  have hp : 0 < p := div_pos hρ (by positivity)
  have hjp : ∀ j : Fin (N + 1), |(j : ℝ) * p| < ρ / 2 := by
    intro j
    rw [abs_of_nonneg (by positivity)]
    have hj : (j : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.1 j.isLt
    calc (j : ℝ) * p ≤ N * p := by gcongr
      _ < (N + 1) * p := by linarith
      _ = ρ / 2 := by simp only [p]; field_simp
  let M₁ : Matrix (Fin (N + 1)) ι ℂ := fun j I => f I (((j : ℝ) * p : ℝ) * Complex.I)
  let G' : Matrix (Fin (N + 1)) ι ℂ := fun k I => g I (((k : ℝ) * p : ℝ) * Complex.I)
  set q : ℝ := Real.exp (-p ^ 2)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  let v : Fin (N + 1) → ℂ := fun j => ((q ^ (j : ℕ) : ℝ) : ℂ)
  have hM : Matrix.vandermonde v = M₁ * G'.transpose := by
    ext j k
    rw [Matrix.vandermonde_apply, Matrix.mul_apply]
    change v j ^ (k : ℕ) =
      ∑ I, f I (((j : ℝ) * p : ℝ) * Complex.I) * g I (((k : ℝ) * p : ℝ) * Complex.I)
    rw [← hext _ _ (hjp j) (hjp k)]
    simp only [v, q]
    push_cast
    rw [← pow_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hv : Function.Injective v :=
    Complex.ofReal_injective.comp ((pow_right_strictAnti₀ hq0 hq1).injective.comp
      Fin.val_injective)
  have hdet := Matrix.det_vandermonde_ne_zero_iff.2 hv
  have hrank := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 hdet))
  rw [hM, Fintype.card_fin] at hrank
  have := (Matrix.rank_mul_le_left M₁ G'.transpose).trans (Matrix.rank_le_card_width M₁)
  omega

/-- The indicator of `0` in `ℂ` is not continuous at `0`. -/
theorem not_continuousAt_ite_eq_zero :
    ¬ContinuousAt (fun t : ℂ => if t = 0 then (1 : ℂ) else 0) 0 := by
  intro h
  have h1 : Tendsto (fun t : ℂ => if t = 0 then (1 : ℂ) else 0) (𝓝[≠] 0) (𝓝 1) := by
    have h' : Tendsto (fun t : ℂ => if t = 0 then (1 : ℂ) else 0) (𝓝[≠] 0)
        (𝓝 (if (0 : ℂ) = 0 then 1 else 0)) := h.tendsto.mono_left nhdsWithin_le_nhds
    simp only [↓reduceIte] at h'
    exact h'
  have h0 : Tendsto (fun t : ℂ => if t = 0 then (1 : ℂ) else 0) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr'
      (eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => (if_neg ht).symm)
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

/-- One point moving on the Riemann sphere over `k` parameters: parameter `j` is its coordinate. -/
def movingPointIn (k : ℕ) (j : Fin k) : ConfigurationFamily 0 1 k :=
  let _ := SphereBundle.chartedSpace (Fin k → ℂ)
  { base := ⊤
    total := OnePoint ℂ × (Fin k → ℂ)
    isManifold := SphereBundle.isManifold _
    proj := SphereBundle.proj _
    isProperMap_proj := SphereBundle.isProperMap_proj _
    mdifferentiable_proj := SphereBundle.mdifferentiable_proj _
    surjective_mfderiv_proj := SphereBundle.surjective_mfderiv_proj _
    hasGenus_fibre := SphereBundle.hasGenus_fibre _
    point := fun _ b => ((b.1 j : ℂ), b.1)
    mdifferentiable_point := fun _ => SphereBundle.mdifferentiable_section _
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) j)
    proj_point := fun _ _ => rfl
    point_injective := fun _ => Function.injective_of_subsingleton _ }

/-- One point moving on the Riemann sphere: the parameter is its coordinate. -/
abbrev movingPoint : ConfigurationFamily 0 1 1 := movingPointIn 1 0

/-- The fibres of a family are compact. -/
theorem ConfigurationFamily.isCompact_fibre {g n k : ℕ} (f : ConfigurationFamily g n k)
    (b : f.base) : IsCompact {x : f.total | f.proj x = b} :=
  f.isProperMap_proj.isCompact_preimage isCompact_singleton

/-- Non-example: the sphere is no fibre of a family of tori. -/
theorem ConfigurationFamily.isEmpty_fibre_homeomorph_sphere {n k : ℕ}
    (f : ConfigurationFamily 1 n k) (b : f.base) :
    IsEmpty ({x : f.total // f.proj x = b} ≃ₜ OnePoint ℂ) := by
  refine ⟨fun e => SurfaceGenusTests.not_hasGenus_sphere_one ?_⟩
  obtain ⟨B, hB, ⟨h⟩⟩ := f.hasGenus_fibre b
  exact ⟨B, hB, ⟨e.symm.trans h⟩⟩

/-- Non-example: the two insertion points of a configuration never collide. -/
theorem ConfigurationFamily.point_ne {g k : ℕ} (f : ConfigurationFamily g 2 k) (b : f.base) :
    f.point 0 b ≠ f.point 1 b :=
  fun h => absurd (f.point_injective b h) (by decide)

/-- **Example.** Two points on the Riemann sphere, over all pairs of distinct complex numbers. -/
theorem ConfigurationFamily.exists_twoPoints_sphere :
    ∃ (f : ConfigurationFamily 0 2 2) (q : f.total → OnePoint ℂ),
      (f.base : Set (Fin 2 → ℂ)) = {z | z 0 ≠ z 1} ∧
        ∀ i b, q (f.point i b) = ((b : Fin 2 → ℂ) i : OnePoint ℂ) := by
  refine ⟨spherePoints 2, Prod.fst, Set.ext fun z => mem_base_spherePoints.trans ?_, fun _ _ => rfl⟩
  exact ⟨fun h e => absurd (h e) (by decide), fun h i j e => by
    fin_cases i <;> fin_cases j
    exacts [rfl, absurd e h, absurd e.symm h, rfl]⟩

open HeegaardFloer in
/-- **Example.** Two points on a torus, which take all pairs of distinct positions. -/
theorem ConfigurationFamily.exists_twoPoints_torus :
    ∃ (f : ConfigurationFamily 1 2 2) (q : f.total → AngleTorus), ∀ s t, s ≠ t →
      ∃ b, q (f.point 0 b) = s ∧ q (f.point 1 b) = t := by
  refine ⟨torusPoints 2, Prod.fst, fun s t hst => ?_⟩
  have hs : ∀ s : AngleTorus, ∃ z, AngleTorus.proj z = s := fun s => by
    have ha := Circle.exp_arg s.1
    have hb := Circle.exp_arg s.2
    exact ⟨⟨_, _⟩, Prod.ext ha hb⟩
  obtain ⟨z, rfl⟩ := hs s
  obtain ⟨w, rfl⟩ := hs t
  refine ⟨⟨![z, w], fun i j e => ?_⟩, rfl, rfl⟩
  fin_cases i <;> fin_cases j
  exacts [rfl, absurd e hst, absurd e.symm hst, rfl]

/-- **Non-example.** The two points cannot take all pairs of positions off infinity. -/
theorem ConfigurationFamily.not_exists_twoPoints_univ :
    ¬ ∃ (f : ConfigurationFamily 0 2 2) (q : f.total → OnePoint ℂ), f.base = ⊤ ∧
      (∀ b, Set.InjOn q {x | f.proj x = b}) ∧
        ∀ i b, q (f.point i b) = ((b : Fin 2 → ℂ) i : OnePoint ℂ) := by
  rintro ⟨f, q, hf, hq, h⟩
  let b : f.base := ⟨0, hf ▸ TopologicalSpace.Opens.mem_top _⟩
  exact absurd (f.point_injective b (hq b (f.proj_point 0 b) (f.proj_point 1 b)
    ((h 0 b).trans (h 1 b).symm))) (by decide)

/-- Non-example: a map that is constant near a point is no projection of a family with
parameters. -/
theorem ConfigurationFamily.not_eventually_eq_proj {g n k : ℕ}
    (f : ConfigurationFamily g n (k + 1)) (x : f.total) : ¬ ∀ᶠ y in 𝓝 x, f.proj y = f.proj x := by
  intro h
  obtain ⟨v, hv⟩ := f.surjective_mfderiv_proj x (fun _ => (1 : ℂ))
  have h1 : mfderiv 𝓘(ℂ, ℂ × (Fin (k + 1) → ℂ)) 𝓘(ℂ, Fin (k + 1) → ℂ) f.proj x = 0 := by
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := f.proj) (f := fun _ => f.proj x) h]
    exact mfderiv_const
  rw [h1] at hv
  exact zero_ne_one (congrFun hv 0)

/-- Non-instance: a model whose one-point function jumps at a value of the parameters is not
rational.
Catalogue: qt-def-rational-conformal-field-theory. -/
theorem not_isRational_ite_eq_zero :
    ¬IsRational (Φ := Unit)
      (fun _ _ k _ y => if (y : Fin k → ℂ) = 0 then (1 : ℂ) else 0) := by
  intro h
  obtain ⟨N, hN⟩ := h 0 [()]
  obtain ⟨U, hU, F, F', hF, hF', hG⟩ := hN 1 movingPoint ⟨0, trivial⟩
  have hℓ : Continuous fun t : ℂ => fun _ : Fin 1 => t := by fun_prop
  have hc := ContinuousAt.comp_of_eq
    (continuousAt_of_eq_sum (G := fun y : Fin 1 → ℂ => if y = 0 then (1 : ℂ) else 0) hF hF'
      (fun y hy => hG ⟨y, trivial⟩ hy) hU) hℓ.continuousAt rfl
  apply not_continuousAt_ite_eq_zero
  refine hc.congr (Eventually.of_forall fun t => ?_)
  simp only [Function.comp_apply, funext_iff, Pi.zero_apply, forall_const]

/-- A correlation function that is `g` of the position of one point on the sphere is not rational
if `g` is no finite sum of holomorphic times antiholomorphic functions near `0`. -/
theorem not_isRational_of_not_eq_sum
    {G : ∀ (g : ℕ) (α : List Unit) {k : ℕ} (f : ConfigurationFamily g α.length k), f.base → ℂ}
    (g : ℂ → ℂ) (hG : ∀ z : ℂ, G 0 [()] movingPoint ⟨fun _ => z, trivial⟩ = g z)
    (hg : ∀ U ∈ 𝓝 (0 : ℂ), ∀ (N : ℕ) (F F' : Fin N → ℂ → ℂ), (∀ I, AnalyticOnNhd ℂ (F I) U) →
      (∀ I, AnalyticOnNhd ℂ (F' I) U) → (∀ z ∈ U, g z = ∑ I, F I z * conj (F' I z)) → False) :
    ¬IsRational G := by
  intro h
  obtain ⟨N, hN⟩ := h 0 [()]
  obtain ⟨U, hU, F, F', hF, hF', hsum⟩ := hN 1 movingPoint ⟨0, trivial⟩
  let ℓ : ℂ →L[ℂ] (Fin 1 → ℂ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ
  have hℓ : ℓ ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    ℓ.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  exact hg _ hℓ N (fun I => F I ∘ ℓ) (fun I => F' I ∘ ℓ)
    (fun I => (hF I).comp (ℓ.analyticOnNhd _) (Set.mapsTo_preimage _ _))
    (fun I => (hF' I).comp (ℓ.analyticOnNhd _) (Set.mapsTo_preimage _ _))
    fun z hz => (hG z).symm.trans (hsum ⟨fun _ => z, trivial⟩ hz)

/-- Non-instance: a model whose one-point function is `|z|` (continuous, but not real-analytic
at `0`) is not rational.
Catalogue: qt-def-rational-conformal-field-theory. -/
theorem not_isRational_norm :
    ¬IsRational (Φ := Unit) (fun _ _ k _ y => ((‖(y : Fin k → ℂ)‖ : ℝ) : ℂ)) :=
  not_isRational_of_not_eq_sum (fun z : ℂ => ((‖z‖ : ℝ) : ℂ))
    (fun z => by simp [pi_norm_const]) fun _ hU _ => not_eq_sum_norm hU

/-- Test, stateable half (non-instance): a model whose one-point function is
`exp |z|² = ∑ₙ zⁿ z̄ⁿ / n!`, with infinitely many independent blocks, is not rational.
Catalogue: qt-def-rational-conformal-field-theory. -/
theorem not_isRational_exp_normSq :
    ¬IsRational (Φ := Unit) (fun _ _ k _ y =>
      Complex.exp (∑ i, (y : Fin k → ℂ) i * conj ((y : Fin k → ℂ) i))) :=
  not_isRational_of_not_eq_sum (fun z : ℂ => Complex.exp (z * conj z))
    (fun z => congrArg Complex.exp (Fin.sum_univ_one (f := fun _ : Fin 1 => z * conj z)))
    fun _ hU _ => not_eq_sum_exp_mul_conj hU

/-- A model all of whose correlators are `1` (only the identity field) is rational: one block.
Catalogue: qt-def-rational-conformal-field-theory. -/
theorem isRational_one {Φ : Type*} : IsRational (Φ := Φ) (fun _ _ _ _ _ => (1 : ℂ)) :=
  fun _ _ => ⟨1, fun _ _ _ => ⟨Set.univ, univ_mem, fun _ _ => 1, fun _ _ => 1,
    fun _ => analyticOnNhd_const, fun _ => analyticOnNhd_const,
    fun _ _ => by simp only [map_one, mul_one, Finset.univ_unique, Finset.sum_const,
      Finset.card_singleton, one_smul]⟩⟩

/-- The sum of the parameters, a holomorphic function of them. -/
theorem analyticOnNhd_sum_apply (k : ℕ) :
    AnalyticOnNhd ℂ (fun x : Fin k → ℂ => ∑ i, x i) Set.univ := fun y _ =>
  Finset.analyticAt_fun_sum _ fun i _ =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) i).analyticAt y

/-- A model whose correlators are the antiholomorphic functions `conj (∑ yᵢ)` is rational: one
product `1 · conj F'`.  Catches a dropped conjugation. -/
theorem isRational_conj_sum :
    IsRational (Φ := Unit) (fun _ _ k _ y => conj (∑ i, (y : Fin k → ℂ) i)) :=
  fun _ _ => ⟨1, fun k _ _ => ⟨Set.univ, univ_mem, fun _ _ => 1, fun _ x => ∑ i, x i,
    fun _ => analyticOnNhd_const, fun _ => analyticOnNhd_sum_apply k, fun _ _ => by simp⟩⟩

/-- With `s = ∑ yᵢ` the correlators `s + conj s²` are rational: two products, whose holomorphic
and antiholomorphic factors are not conjugate to each other. -/
theorem isRational_sum_add_conj_sq :
    IsRational (Φ := Unit) (fun _ _ k _ y =>
      (∑ i, (y : Fin k → ℂ) i) + conj ((∑ i, (y : Fin k → ℂ) i) ^ 2)) :=
  fun _ _ => ⟨2, fun k _ _ => ⟨Set.univ, univ_mem,
    ![fun x => ∑ i, x i, fun _ => 1], ![fun _ => 1, fun x => (∑ i, x i) ^ 2],
    fun I => by fin_cases I <;> [exact analyticOnNhd_sum_apply k; exact analyticOnNhd_const],
    fun I => by fin_cases I <;> [exact analyticOnNhd_const; exact (analyticOnNhd_sum_apply k).pow 2],
    fun _ _ => by simp [Fin.sum_univ_two]⟩⟩

end CFT

namespace UpperHalfPlane

/-- Characterisation: invariance under `SL(2, ℤ)` is invariance under its generators `S`, `T`.
Catalogue: qt-def-modular-invariance. -/
theorem isModularInvariant_iff {K : Type*} (Z : ℍ → K) :
    IsModularInvariant Z ↔
      (∀ τ, Z (ModularGroup.S • τ) = Z τ) ∧ ∀ τ, Z (ModularGroup.T • τ) = Z τ := by
  constructor
  · intro h
    exact ⟨fun τ => h _ τ, fun τ => h _ τ⟩
  · rintro ⟨hS, hT⟩ g
    have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      rw [_root_.SpecialLinearGroup.SL2Z_generators]
      exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      exacts [hS, hT]
    | one => intro τ; rw [one_smul]
    | mul x y _ _ hx hy => intro τ; rw [mul_smul, hx, hy]
    | inv x _ hx => intro τ; rw [← hx (x⁻¹ • τ), smul_inv_smul]

/-- `Z(τ)` is modular invariant iff `Z(τ + 1) = Z(τ)` and `Z(-1/τ) = Z(τ)` for all `τ ∈ ℍ`.
Catalogue: qt-def-modular-invariance. -/
theorem isModularInvariant_iff_add_one_and_neg_inv {K : Type*} (Z : ℂ → K) :
    IsModularInvariant (fun τ : ℍ => Z τ) ↔
      ∀ τ : ℍ, Z ((τ : ℂ) + 1) = Z τ ∧ Z (-(τ : ℂ)⁻¹) = Z τ := by
  rw [isModularInvariant_iff]
  simp only [modular_S_smul, modular_T_smul, coe_mk, coe_vadd, Complex.ofReal_one, inv_neg,
    add_comm]
  exact ⟨fun h τ => ⟨h.2 τ, h.1 τ⟩, fun h => ⟨fun τ => (h τ).2, fun τ => (h τ).1⟩⟩

/-- Non-instance: `Im τ` is `T`-invariant but not modular invariant (`Im(-1/τ) = Im τ / |τ|²`).
Catalogue: qt-def-modular-invariance. -/
theorem not_isModularInvariant_im : ¬IsModularInvariant fun τ : ℍ => τ.im := by
  intro h
  have hpos : 0 < (2 * Complex.I).im := by
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.I_im, mul_one, Complex.im_ofNat,
      Complex.I_re, mul_zero, add_zero, Nat.ofNat_pos]
  have h2 := h ModularGroup.S (mk _ hpos)
  simp only at h2
  rw [modular_S_smul] at h2
  simp only [mk_im, Complex.inv_im, Complex.normSq_apply, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
    mul_zero, mul_one, sub_zero, add_zero, neg_zero, neg_neg] at h2
  linarith

/-- The torus partition function `1 / (√(Im τ) |η(τ)|²)` of the free boson, without its volume
factor: the source's kind of example, a non-constant modular invariant.  Catches any condition
stronger than invariance under the modular group, such as asking for a constant.
Catalogue: qt-def-modular-invariance. -/
theorem isModularInvariant_freeBoson :
    IsModularInvariant (fun τ : ℍ => (Real.sqrt τ.im * ‖ModularForm.eta τ‖ ^ 2)⁻¹) ∧
      ¬∀ τ τ' : ℍ, (Real.sqrt τ.im * ‖ModularForm.eta τ‖ ^ 2)⁻¹ =
        (Real.sqrt τ'.im * ‖ModularForm.eta τ'‖ ^ 2)⁻¹ := by
  set F : ℍ → ℝ := fun τ => Real.sqrt τ.im * ‖ModularForm.eta τ‖ ^ 2 with hF
  have hpow : ∀ τ, F τ ^ 24 = ‖petersson 12 CuspForm.discriminant CuspForm.discriminant τ‖ := by
    intro τ
    have h : Real.sqrt τ.im ^ 24 = τ.im ^ 12 := by
      rw [show 24 = 2 * 12 from rfl, pow_mul, Real.sq_sqrt τ.im_pos.le]
    simp only [hF, petersson, CuspForm.coe_discriminant, ModularForm.discriminant, mul_pow, h,
      norm_mul, norm_pow, Complex.norm_conj, norm_zpow, Complex.norm_real,
      Real.norm_of_nonneg τ.im_pos.le]
    rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast]
    ring
  have hinv : ∀ (g : SL(2, ℤ)) (τ : ℍ), F (g • τ) = F τ := by
    intro g τ
    refine (pow_left_inj₀ (n := 24) (by positivity) (by positivity) (by norm_num)).1 ?_
    rw [hpow, hpow]
    exact SlashInvariantFormClass.norm_petersson_smul (Γ := 𝒮ℒ) ⟨g, rfl⟩
  refine ⟨fun g τ => congrArg (·⁻¹) (hinv g τ), fun hc => ?_⟩
  have hconst : ∀ τ, F τ = F I := fun τ => inv_injective (hc τ I)
  have hpos : 0 < F I := mul_pos (Real.sqrt_pos.2 I.im_pos)
    (pow_pos (norm_pos_iff.2 (ModularForm.eta_ne_zero I.im_pos)) 2)
  have h0 : Filter.Tendsto (fun τ : ℍ => F τ ^ 24) atImInfty (𝓝 0) := by
    simp only [hpow]
    exact tendsto_zero_iff_norm_tendsto_zero.1
      (IsZeroAtImInfty.petersson_isZeroAtImInfty_left 12 𝒮ℒ (f := CuspForm.discriminant)
        ModularForm.discriminant_isZeroAtImInfty CuspForm.discriminant)
  simp only [hconst] at h0
  exact (pow_pos hpos 24).ne' (tendsto_nhds_unique tendsto_const_nhds h0)

end UpperHalfPlane

namespace ChiralAlgebra

/-- The Borcherds identity of the field `Y(a, z) = a` of the trivial vertex algebra `ℂ` (modes
`a_(n) v = δ_{n,-1} a v`), stated for every field with these modes. Catches a left side weighted by
`C(r, j)` instead of `C(m, j)`: at `a = b = v = 1`, `m = n = 0`, `r = -2` it reads `-2 = 0`.
Catalogue: qt-def-chiral-algebra. -/
theorem borcherdsIdentity_of_ncoeff_eq (F : ℂ →ₗ[ℂ] VertexOperator ℂ ℂ)
    (hF : ∀ (a : ℂ) (n : ℤ) (v : ℂ), ncoeff (F a) n v = if n = -1 then a * v else 0) :
    BorcherdsIdentity F F := by
  intro a b v m n r
  have hL (j : ℕ) : Ring.choose (m : ℂ) j • ncoeff (F (ncoeff (F a) (r + j) b)) (m + n - j) v =
      if (j : ℤ) = -1 - r then
        (if m + n + r = -2 then Ring.choose (m : ℂ) j * (a * b * v) else 0) else 0 := by
    simp only [hF]
    split_ifs <;> first | omega | simp only [smul_eq_mul, mul_assoc, zero_mul, mul_zero]
  have hR (j : ℕ) : ((-1) ^ j * Ring.choose (r : ℂ) j) •
      (ncoeff (F a) (m + r - j) (ncoeff (F b) (n + j) v) -
        (-1 : ℂ) ^ r • ncoeff (F b) (n + r - j) (ncoeff (F a) (m + j) v)) =
      (if (j : ℤ) = -1 - n then (if m + n + r = -2 then
        (-1) ^ j * Ring.choose (r : ℂ) j * (a * b * v) else 0) else 0) +
      (if (j : ℤ) = -1 - m then (if m + n + r = -2 then
        -((-1 : ℂ) ^ r * ((-1) ^ j * Ring.choose (r : ℂ) j)) * (a * b * v) else 0) else 0) := by
    simp only [hF]
    split_ifs <;> first | omega | (simp only [smul_eq_mul, mul_zero, sub_zero, zero_sub,
      add_zero, zero_add] <;> ring)
  rw [finsum_congr hL, finsum_congr hR, finsum_add_distrib (finite_support_ite_natCast_eq _ _)
    (finite_support_ite_natCast_eq _ _), finsum_ite_natCast_eq, finsum_ite_natCast_eq,
    finsum_ite_natCast_eq]
  by_cases hs : m + n + r = -2
  · have hc := choose_borcherds_trivial m n r hs
    simp only [if_pos hs] at hc ⊢
    split_ifs at hc ⊢ <;> linear_combination (a * b * v) * hc
  · simp only [if_neg hs, ite_self, add_zero]

/-- On `ℂ`, the mode `W^0` of the identity field (weight `0`) is `1`. Catches a weight shift
`W^n = a_(n+h)`, which reads `W^0 = a_(0) = 0`.
Catalogue: qt-con-modes-of-a-chiral-field-and-the-commutator-algebra. -/
theorem mode_vacuum_complex (A : ChiralAlgebra ℂ) : A.mode A.vacuum 0 0 = 1 := by
  rw [A.mode_vacuum, if_pos rfl]

/-- On `ℂ`, the identity lies in the commutator algebra. Catches a commutator algebra generated
by the modes of `T(z)` only, which is `0` when `ω = 0`.
Catalogue: qt-con-modes-of-a-chiral-field-and-the-commutator-algebra. -/
theorem one_mem_modeAlgebra_complex (A : ChiralAlgebra ℂ) :
    (1 : Module.End ℂ ℂ) ∈ A.modeAlgebra :=
  A.one_mem_modeAlgebra

/-- Non-instance on `ℂ`: the zero action on `ℂ` is no representation. Catches a dropped vacuum
axiom `Y_M(|0⟩, z) = 1`, under which the zero action satisfies the Borcherds identity.
Catalogue: qt-def-action-of-the-chiral-algebra-on-non-chiral-primary-fields. -/
theorem not_isRepresentation_zero_complex (A : ChiralAlgebra ℂ) :
    ¬A.IsRepresentation (0 : ℂ →ₗ[ℂ] VertexOperator ℂ ℂ) :=
  A.not_isRepresentation_zero

/-- On `ℂ`, the vacuum is a highest weight vector of weight `0`. Catches annihilation asked for
`n ≥ 0`: the mode `W^0 = |0⟩_(-1)` of the identity field sends `|0⟩` to `|0⟩ ≠ 0`.
Catalogue: qt-def-action-of-the-chiral-algebra-on-non-chiral-primary-fields. -/
theorem isHighestWeightVector_vacuum_complex (A : ChiralAlgebra ℂ) :
    A.IsHighestWeightVector A.field A.vacuum 0 :=
  A.isHighestWeightVector_vacuum

/-- Degenerate case, written out: the zero action on the zero space `Unit` is not irreducible.
Catches a dropped `M ≠ 0`, under which every action on `Unit` is irreducible.
Catalogue: qt-def-action-of-the-chiral-algebra-on-non-chiral-primary-fields. -/
theorem not_isIrreducible_zero_unit : ¬IsIrreducible (0 : ℂ →ₗ[ℂ] VertexOperator ℂ Unit) :=
  not_isIrreducible_punit 0

end ChiralAlgebra

namespace CFT

/-- `∑_{m < n} |z|^{2m}` near `0` needs at least `n` products of holomorphic and
antiholomorphic functions.
Polarization gives `∑_{m < n} (z w)^m = ∑ F_I(z) g_I(w)` at `z = a i`, `w = b i`; at the points
`a = j p` (`j < n`) the left side is a product of two invertible Vandermonde matrices of size `n`,
the right side a product through the index set. -/
theorem le_card_of_eq_sum_range {ι : Type*} [Fintype ι] {n : ℕ} {U : Set ℂ} (hU : U ∈ 𝓝 0)
    (F F' : ι → ℂ → ℂ) (hF : ∀ I, AnalyticOnNhd ℂ (F I) U) (hF' : ∀ I, AnalyticOnNhd ℂ (F' I) U)
    (hG : ∀ z ∈ U, ∑ m ∈ Finset.range n, (z * conj z) ^ m = ∑ I, F I z * conj (F' I z)) :
    n ≤ Fintype.card ι := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hU
  let f := F
  let g : ι → ℂ → ℂ := fun I w => conj (F' I (conj w))
  have hf : ∀ I, DifferentiableOn ℂ (f I) (Metric.ball 0 ρ) := fun I =>
    ((hF I).mono hball).differentiableOn
  have hg : ∀ I, DifferentiableOn ℂ (g I) (Metric.ball 0 ρ) := fun I w hw => by
    have hw' : conj w ∈ U := hball (by
      rwa [Metric.mem_ball, dist_zero_right, Complex.norm_conj, ← dist_zero_right])
    have h := (hF' I (conj w) hw').differentiableAt.conj_conj
    rw [Complex.conj_conj] at h
    exact h.differentiableWithinAt
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) ρ,
      ∑ m ∈ Finset.range n, (z * conj z) ^ m = ∑ I, f I z * g I (conj z) := fun z hz => by
    rw [hG z (hball hz)]
    simp only [f, g, Complex.conj_conj]
  have hmaps : ∀ s : ℂ, ‖s‖ < ρ / 2 →
      Set.MapsTo (fun w => w + s) (Metric.ball 0 (ρ / 2)) (Metric.ball 0 ρ) :=
    fun s hs w hw => by
      rw [Metric.mem_ball, dist_zero_right] at hw ⊢
      linarith [norm_add_le w s]
  have hext : ∀ a b : ℝ, |a| < ρ / 2 → |b| < ρ / 2 →
      ∑ m ∈ Finset.range n, (a * Complex.I * (b * Complex.I)) ^ m =
        ∑ I, f I (a * Complex.I) * g I (b * Complex.I) := by
    intro a b ha hb
    set c : ℝ := (a - b) / 2
    have hc : ‖(c : ℂ) * Complex.I‖ < ρ / 2 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      simp only [c, abs_div, abs_two]
      linarith [abs_sub a b]
    have hc' : ‖-((c : ℂ) * Complex.I)‖ < ρ / 2 := by rwa [norm_neg]
    let φ : ℂ → ℂ := fun w =>
      ∑ m ∈ Finset.range n, ((w + c * Complex.I) * (w + -(c * Complex.I))) ^ m -
        ∑ I, f I (w + c * Complex.I) * g I (w + -(c * Complex.I))
    have hφ : DifferentiableOn ℂ φ (Metric.ball 0 (ρ / 2)) := by
      refine DifferentiableOn.sub (DifferentiableOn.fun_sum fun m _ => by fun_prop)
        (DifferentiableOn.fun_sum fun I _ => ?_)
      exact ((hf I).comp (differentiableOn_id.add_const _) (hmaps _ hc)).mul
        ((hg I).comp (differentiableOn_id.add_const _) (hmaps _ hc'))
    have hreal : ∀ t : ℝ, |t| < ρ / 2 → φ t = 0 := by
      intro t ht
      have ht' : (t : ℂ) ∈ Metric.ball 0 (ρ / 2) := by
        rwa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      have hconj : (t : ℂ) + -(c * Complex.I) = conj ((t : ℂ) + c * Complex.I) := by
        rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I,
          mul_neg]
      simp only [φ]
      rw [hconj, hsum _ (hmaps _ hc ht'), sub_self]
    have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), φ w = 0 := by
      have htend : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          ((Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
            nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun t ht => Complex.ofReal_ne_zero.2 ht)
      refine htend.frequently (Eventually.frequently ?_)
      refine eventually_nhdsWithin_of_eventually_nhds
        (Metric.eventually_nhds_iff.2 ⟨ρ / 2, half_pos hρ, fun t ht => hreal t ?_⟩)
      rwa [Real.dist_eq, sub_zero] at ht
    have hzero := ((Complex.analyticOnNhd_iff_differentiableOn Metric.isOpen_ball).2 hφ
      ).eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected
        (Metric.mem_ball_self (half_pos hρ)) hfreq
    have hmem : (((a + b) / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball 0 (ρ / 2) := by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
      linarith [abs_add_le a b]
    have h := hzero hmem
    have h1 : (((a + b) / 2 : ℝ) : ℂ) * Complex.I + c * Complex.I = a * Complex.I := by
      simp only [c]; push_cast; ring
    have h2 : (((a + b) / 2 : ℝ) : ℂ) * Complex.I + -(c * Complex.I) = b * Complex.I := by
      simp only [c]; push_cast; ring
    simp only [φ, h1, h2, Pi.zero_apply] at h
    exact sub_eq_zero.1 h
  set p : ℝ := ρ / (2 * (n + 1))
  have hp : 0 < p := div_pos hρ (by positivity)
  have hjp : ∀ j : Fin n, |(j : ℝ) * p| < ρ / 2 := by
    intro j
    rw [abs_of_nonneg (by positivity)]
    have hj : (j : ℝ) ≤ n := by exact_mod_cast j.isLt.le
    calc (j : ℝ) * p ≤ n * p := by gcongr
      _ < (n + 1) * p := by linarith
      _ = ρ / 2 := by simp only [p]; field_simp
  let M₁ : Matrix (Fin n) ι ℂ := fun j I => f I (((j : ℝ) * p : ℝ) * Complex.I)
  let G' : Matrix (Fin n) ι ℂ := fun k I => g I (((k : ℝ) * p : ℝ) * Complex.I)
  let w : Fin n → ℂ := fun j => (((j : ℝ) * p : ℝ) : ℂ)
  let v : Fin n → ℂ := fun j => -w j
  have hM : Matrix.vandermonde v * (Matrix.vandermonde w).transpose = M₁ * G'.transpose := by
    ext j k
    rw [Matrix.mul_apply, Matrix.mul_apply]
    change ∑ m : Fin n, v j ^ (m : ℕ) * w k ^ (m : ℕ) =
      ∑ I, f I (((j : ℝ) * p : ℝ) * Complex.I) * g I (((k : ℝ) * p : ℝ) * Complex.I)
    rw [← hext _ _ (hjp j) (hjp k),
      ← Fin.sum_univ_eq_sum_range (fun m =>
        ((((j : ℝ) * p : ℝ) : ℂ) * Complex.I * ((((k : ℝ) * p : ℝ) : ℂ) * Complex.I)) ^ m)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [v, w]
    rw [← mul_pow]
    congr 1
    linear_combination (-((((j : ℝ) * p : ℝ) : ℂ) * (((k : ℝ) * p : ℝ) : ℂ))) * Complex.I_sq
  have hw : Function.Injective w := fun j k h => Fin.ext (by
    have h' := mul_right_cancel₀ hp.ne' (Complex.ofReal_injective h)
    exact_mod_cast h')
  have hv : Function.Injective v := fun j k h => hw (neg_injective h)
  have hdet : (Matrix.vandermonde v * (Matrix.vandermonde w).transpose).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.2 hv)
      (Matrix.det_vandermonde_ne_zero_iff.2 hw)
  have hrank := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2
    (isUnit_iff_ne_zero.2 hdet))
  rw [hM, Fintype.card_fin] at hrank
  have := (Matrix.rank_mul_le_left M₁ G'.transpose).trans (Matrix.rank_le_card_width M₁)
  omega

/-- Non-instance, separating the bound on the number of products: if in a family with
`k` parameters the correlator is `∑_{m < k} |∑ yᵢ|^{2m}`, each family has finitely many blocks but
there is no bound for all families, so the model is not rational.
Catalogue: qt-def-rational-conformal-field-theory. -/
theorem not_isRational_unbounded :
    ¬IsRational (Φ := Unit) (fun _ _ k _ y => ∑ m ∈ Finset.range k,
      ((∑ i, (y : Fin k → ℂ) i) * conj (∑ i, (y : Fin k → ℂ) i)) ^ m) := by
  intro h
  obtain ⟨N, hN⟩ := h 0 [()]
  obtain ⟨U, hU, F, F', hF, hF', hG⟩ := hN (N + 1) (movingPointIn (N + 1) 0) ⟨0, trivial⟩
  let ℓ : ℂ →L[ℂ] (Fin (N + 1) → ℂ) :=
    ContinuousLinearMap.single ℂ (fun _ : Fin (N + 1) => ℂ) 0
  have hℓ : ℓ ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    ℓ.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  have hcard := le_card_of_eq_sum_range hℓ (fun I => F I ∘ ℓ) (fun I => F' I ∘ ℓ)
    (fun I => (hF I).comp (ℓ.analyticOnNhd _) (Set.mapsTo_preimage _ _))
    (fun I => (hF' I).comp (ℓ.analyticOnNhd _) (Set.mapsTo_preimage _ _))
    fun z hz => (by simpa [ℓ] using hG ⟨ℓ z, trivial⟩ hz)
  rw [Fintype.card_fin] at hcard
  omega

end CFT


namespace ChiralAlgebra

open Polynomial in
/-- The commutative chiral algebra of the field `RatFunc ℂ` is irreducible as a representation of
itself: an infinite-dimensional irreducible representation, its stable subspaces being ideals. -/
theorem isIrreducible_ratFunc :
    (CommutativeChiralModel.chiralAlgebra (RatFunc ℂ)).IsRepresentation
        (CommutativeChiralModel.chiralAlgebra (RatFunc ℂ)).field ∧
      IsIrreducible (CommutativeChiralModel.chiralAlgebra (RatFunc ℂ)).field ∧
      ¬FiniteDimensional ℂ (RatFunc ℂ) := by
  refine ⟨isRepresentation_field _, ⟨inferInstance, fun N hN => ?_⟩, fun _ => ?_⟩
  · by_cases h : N = ⊥
    · exact Or.inl h
    obtain ⟨x, hx, hx0⟩ := N.ne_bot_iff.mp h
    refine Or.inr (eq_top_iff.mpr fun y _ => ?_)
    have hy := hN (y * x⁻¹) (-1) x hx
    rwa [show (CommutativeChiralModel.chiralAlgebra (RatFunc ℂ)).field =
        CommutativeChiralModel.field (RatFunc ℂ) from rfl,
      CommutativeChiralModel.ncoeff_field_apply, if_pos rfl, mul_assoc, inv_mul_cancel₀ hx0,
      mul_one] at hy
  · have := FiniteDimensional.of_injective (V₂ := RatFunc ℂ)
      (IsScalarTower.toAlgHom ℂ ℂ[X] (RatFunc ℂ)).toLinearMap (RatFunc.algebraMap_injective ℂ)
    exact Polynomial.not_finite this

open Polynomial in
/-- Non-example with a nonzero action: `ℂ[X]` is a representation of itself generated by the
vacuum, yet it is reducible, the multiples of `X` being stable under every mode. -/
theorem not_isIrreducible_polynomial :
    (CommutativeChiralModel.chiralAlgebra ℂ[X]).IsRepresentation
        (CommutativeChiralModel.chiralAlgebra ℂ[X]).field ∧
      ¬IsIrreducible (CommutativeChiralModel.chiralAlgebra ℂ[X]).field := by
  refine ⟨isRepresentation_field _, fun h => ?_⟩
  rcases h.2 ((Ideal.span {X}).restrictScalars ℂ) (fun a n x hx => by
    rw [show (CommutativeChiralModel.chiralAlgebra ℂ[X]).field =
      CommutativeChiralModel.field ℂ[X] from rfl, CommutativeChiralModel.ncoeff_field_apply]
    split_ifs
    · exact (Ideal.span {X}).mul_mem_left a hx
    · exact zero_mem _) with h0 | h0
  · have hX : (X : ℂ[X]) ∈ (Ideal.span {(X : ℂ[X])}).restrictScalars ℂ :=
      Ideal.mem_span_singleton_self X
    rw [h0, Submodule.mem_bot] at hX
    exact X_ne_zero hX
  · have h1 : (1 : ℂ[X]) ∈ (Ideal.span {(X : ℂ[X])}).restrictScalars ℂ :=
      h0 ▸ Submodule.mem_top
    rw [Submodule.restrictScalars_mem, Ideal.mem_span_singleton] at h1
    exact not_isUnit_X (isUnit_of_dvd_one h1)

/-- The Fock space of a free boson is an irreducible representation of its chiral algebra, which is
not commutative and has central charge one.  For the energy-momentum tensor alone it is reducible:
the modes of the conformal vector keep the polynomials with an even number of oscillators. -/
theorem isIrreducible_boson :
    BosonFock.chiralAlgebra.IsRepresentation BosonFock.stateField ∧
      IsIrreducible BosonFock.stateField ∧
      ∃ N : Submodule ℂ BosonFock.Fock, N ≠ ⊥ ∧ N ≠ ⊤ ∧ ∀ (n : ℤ), ∀ x ∈ N,
        ncoeff (BosonFock.stateField BosonFock.chiralAlgebra.conformalVector) n x ∈ N := by
  refine ⟨isRepresentation_field _, BosonFock.isIrreducible_stateField, BosonFock.evenPart,
    fun h => ?_, fun h => ?_, fun n x hx => BosonFock.ncoeff_conformalVector_mem_evenPart n hx⟩
  · have h1 : (1 : BosonFock.Fock) ∈ BosonFock.evenPart :=
      BosonFock.mem_evenPart.2 (map_one BosonFock.parity)
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · have h1 : (MvPolynomial.X 0 : BosonFock.Fock) ∈ BosonFock.evenPart := h ▸ Submodule.mem_top
    rw [BosonFock.mem_evenPart, BosonFock.parity, MvPolynomial.aeval_X] at h1
    exact MvPolynomial.X_ne_zero 0 (self_eq_neg.1 h1.symm)

/-- The coefficients of the field with the single mode `f` at `n = 0`. -/
theorem bddBelow_zeroModeCoeff (f : Module.End ℂ (Fin 2 → ℂ)) (x : Fin 2 → ℂ) :
    BddBelow (Function.support fun y : ℤ => (if y = -1 then f else 0) x) :=
  ⟨-1, fun k hk => by
    by_contra h
    exact hk (show (if k = -1 then f else 0) x = 0 by rw [if_neg (by omega)]; rfl)⟩

/-- All operators of `ℂ²`, each as the zero mode of a field. -/
def zeroModeField : Module.End ℂ (Fin 2 → ℂ) →ₗ[ℂ] VertexOperator ℂ (Fin 2 → ℂ) where
  toFun f := VertexOperator.of_coeff _ (bddBelow_zeroModeCoeff f)
  map_add' f g := CommutativeChiralModel.ext_ncoeff _ fun n => by
    rw [map_add, Pi.add_apply, ncoeff_of_coeff, ncoeff_of_coeff, ncoeff_of_coeff]
    split_ifs <;> simp
  map_smul' c f := CommutativeChiralModel.ext_ncoeff _ fun n => by
    rw [map_smul, Pi.smul_apply, ncoeff_of_coeff, ncoeff_of_coeff, RingHom.id_apply]
    split_ifs <;> simp

/-- Irreducibility uses the modes of every index: if every operator of `ℂ²` is the mode of some
field at one index `n₀`, negative or not, then the action is irreducible. -/
theorem isIrreducible_of_mode_surjective (n₀ : ℤ)
    (YM : Module.End ℂ (Fin 2 → ℂ) →ₗ[ℂ] VertexOperator ℂ (Fin 2 → ℂ))
    (hYM : ∀ f, ncoeff (YM f) n₀ = f) : IsIrreducible YM := by
  refine ⟨inferInstance, fun N hN => ?_⟩
  by_cases h : N = ⊥
  · exact Or.inl h
  obtain ⟨x, hx, hx0⟩ := N.ne_bot_iff.mp h
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hx0
  refine Or.inr (eq_top_iff.mpr fun y _ => ?_)
  have hy := hN (φ.smulRight y) n₀ x hx
  rwa [hYM, LinearMap.smulRight_apply, hφ, one_smul] at hy

/-- All operators of `ℂ²` as zero modes, every other mode zero, act irreducibly. -/
theorem isIrreducible_zeroModeField : IsIrreducible zeroModeField :=
  isIrreducible_of_mode_surjective 0 zeroModeField fun f => by
    simp [zeroModeField]

/-- Schur's lemma: a linear map out of an irreducible module which commutes with every mode is
zero or injective. -/
theorem IsIrreducible.eq_zero_or_injective {V M M' : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
    {YM : V →ₗ[ℂ] VertexOperator ℂ M} {YM' : V →ₗ[ℂ] VertexOperator ℂ M'}
    (h : IsIrreducible YM) (f : M →ₗ[ℂ] M')
    (hf : ∀ (a : V) (n : ℤ) (x : M), f (ncoeff (YM a) n x) = ncoeff (YM' a) n (f x)) :
    f = 0 ∨ Function.Injective f := by
  rcases h.2 (LinearMap.ker f) (fun a n x hx => by
    rw [LinearMap.mem_ker] at hx ⊢
    rw [hf, hx, map_zero]) with h0 | h0
  · exact Or.inr (LinearMap.ker_eq_bot.mp h0)
  · exact Or.inl (LinearMap.ker_eq_top.mp h0)

end ChiralAlgebra

end
