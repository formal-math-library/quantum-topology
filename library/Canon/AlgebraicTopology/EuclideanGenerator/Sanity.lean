/-
Tests for the canonical generators of the cohomology of Euclidean spaces relative to the
complement of the origin.
-/
import Canon.AlgebraicTopology.EuclideanGenerator
import Canon.Lemmas.Checks.SignedCrossProduct
import Canon.Lemmas.FurtherTheory.EuclideanCube
import Canon.Lemmas.RelativeCohomology.EuclideanFree
import Canon.Lemmas.RelativeCohomology.EuclideanGenerator
import Canon.Lemmas.RelativeCohomology.OrientationInvariance

/-!
# Tests for `AlgebraicTopology.relativeCohomology.euclideanGenerator`

* The class `u` of `H^0(ℝ ∖ 0, (-∞, 0))` is the only class that excision sends to the unit.
* The class `e` of `H^1(ℝ, ℝ ∖ 0)`: it is the opposite of the class of the coboundary `c ∘ ∂` of
  the cochain `c` with value `1` at the positive numbers and `0` at the others, that is, the
  class of its signed coboundary `-(c ∘ ∂)`; it takes the value `-1` on the paths from negative
  to positive numbers and `1` on the paths from positive to negative numbers; every class of
  `H^1(ℝ, ℝ ∖ 0; R)` is a multiple of `e` with a unique multiplier, so this module is free on
  `e`; with coefficients `ℤ/2`, `e` is the only class other than zero.
* The generators: `e_0` is the unit class of the one-point space, the stated default; `e_(n+1)`
  is the cross product `e_n × e`, with the sign of Milnor and Stasheff, read on `ℝ^(n+1)` through
  a homeomorphism of pairs; `e_1` is `e` read on `ℝ^1`, it takes the value `-1` on the paths from
  negative to positive coordinate, the module `H^1(ℝ^1, ℝ^1 ∖ 0; R)` is free on it and with
  coefficients `ℤ/2` it is the only class other than zero, the source's example; `e_2` takes the
  value `-1` on the square with vertices `(±1, ±1)`, so it is not zero.
* The product that forms `e_(n+1)` is the one of Milnor and Stasheff's cochains: for cocycles
  representing `e_n` and `e`, it is the class of their cochain product with the sign `(-1)^(pq)` in
  degrees `p` and `q`, and no further sign enters.
* In every dimension `H^n(ℝ^n, ℝ^n ∖ 0; R)` is free on `e_n`; so `e_n` is not zero over a ring
  that is not zero.
* In every dimension `e_n` takes the value `(-1)^(n(n+1)/2)` on the cube `[-1, 1]^n` with its
  usual orientation, and it is the only class with this value.
* The other convention: for the cross product without sign, that of this library, the `n`-fold
  power of `e` is `(-1)^(n(n-1)/2) e_n`.
* The generator belongs to the orientation of `ℝ^n`: a linear isomorphism of `ℝ^n` pulls `e_n`
  back to `e_n` if it preserves an orientation and to `-e_n` if it reverses one (`n > 0`); the
  negation of `ℝ^n` pulls `e_n` back to `-e_n` for `n` odd.
-/

namespace AlgebraicTopology

universe w

open relativeCohomology

section Line

variable (R : Type w) [CommRing R]

/-- The class `u` is the class that excision of the negative half-line sends to the unit of
`H^0((0, ∞))`, and the only one. -/
theorem euclideanGenerator_puncturedLineUnit
    (v : relativeCohomology R ↥({0}ᶜ : Set ℝ) R negativeHalfLine 0) :
    map R R 0 positiveHalfLineInclusion
        (Set.mapsTo_preimage positiveHalfLineInclusion negativeHalfLine) v =
      unitClass R positiveHalfLineInclusion_preimage ↔ v = puncturedLineUnit R :=
  ((LinearEquiv.ofBijective _ (bijective_map_positiveHalfLineInclusion R 0)).eq_symm_apply).symm

/-- The class `e` is the opposite of the step class of the line, the class of the coboundary
`c ∘ ∂` of the `0`-cochain `c` with value `1` at the positive numbers and `0` at the others: it
is the class of the signed coboundary `-(c ∘ ∂)` of this cochain, the coboundary of Milnor and
Stasheff in degree `0`. -/
theorem euclideanGenerator_lineGenerator_eq_neg_stepClass :
    lineGenerator R = -stepClass R continuous_id id_ne_zero_of_mem_compl_zero :=
  lineGenerator_eq_neg_stepClass R

/-- **The sign of `e`.**  The class `e` takes the value `-1` on every path from a negative
number to a positive number. -/
theorem euclideanGenerator_lineGenerator_evalPath {x y : ℝ} (hx : x < 0) (hy : 0 < y)
    (γ : Path x y) :
    evalPath R R ({0}ᶜ : Set ℝ) (ne_of_lt hx) (ne_of_gt hy) γ (lineGenerator R) = -1 :=
  evalPath_lineGenerator R hx hy γ

/-- The class `e` takes the value `1` on every path from a positive number to a negative
number. -/
theorem euclideanGenerator_lineGenerator_evalPath_neg {x y : ℝ} (hx : 0 < x) (hy : y < 0)
    (γ : Path x y) :
    evalPath R R ({0}ᶜ : Set ℝ) (ne_of_gt hx) (ne_of_lt hy) γ (lineGenerator R) = 1 := by
  have h := evalPath_stepClass R continuous_id id_ne_zero_of_mem_compl_zero (ne_of_gt hx)
    (ne_of_lt hy) γ
  rw [lineGenerator_eq_neg_stepClass, map_neg, h]
  simp [hx, not_lt.2 hy.le]

/-- The class `e` is not zero, over a ring that is not zero. -/
theorem euclideanGenerator_lineGenerator_ne_zero [Nontrivial R] : lineGenerator R ≠ 0 := by
  intro h
  have h1 := evalPath_lineGenerator R (x := -1) (y := 1) (by norm_num) one_pos
    ⟨⟨fun t => 2 * (t : ℝ) - 1, by fun_prop⟩, by norm_num, by norm_num⟩
  rw [h, map_zero] at h1
  exact one_ne_zero (neg_eq_zero.1 h1.symm)

/-- **`H^1(ℝ, ℝ ∖ 0; R)` is free on `e`**: every class is a multiple of `e`, with a unique
multiplier. -/
theorem euclideanGenerator_lineGenerator_free
    (c : relativeCohomology R ℝ R ({0}ᶜ : Set ℝ) 1) : ∃! r : R, c = r • lineGenerator R :=
  existsUnique_eq_smul_lineGenerator R c

/-- With coefficients `ℤ/2`, the class `e` is the only class of `H^1(ℝ, ℝ ∖ 0; ℤ/2)` other than
zero. -/
theorem euclideanGenerator_lineGenerator_zmod_two
    (c : relativeCohomology (ZMod 2) ℝ (ZMod 2) ({0}ᶜ : Set ℝ) 1) :
    c ≠ 0 ↔ c = lineGenerator (ZMod 2) := by
  obtain ⟨r, rfl, -⟩ := existsUnique_eq_smul_lineGenerator (ZMod 2) c
  have he := euclideanGenerator_lineGenerator_ne_zero (ZMod 2)
  rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
  · rw [zero_smul]
    exact ⟨fun h => absurd rfl h, fun h => absurd h.symm he⟩
  · rw [one_smul]
    exact ⟨fun _ => rfl, fun _ => he⟩

end Line

section Generators

variable (R : Type w) [CommRing R]

/-- **The default.**  The generator `e_0` is the unit class of the one-point space `ℝ^0`, in
which the complement of the origin is empty. -/
theorem euclideanGenerator_zero_eq_unitClass :
    euclideanGenerator R 0 = unitClass R compl_zero_eq_empty_of_fin_zero :=
  rfl

/-- **The recursion.**  The generator `e_(n+1)` is the cross product `e_n × e`, read on `ℝ^(n+1)`
through the map that splits off the last coordinate.  For classes of degrees `n` and `1` the
product of Milnor and Stasheff is `(-1)^(n·1)` times the product without sign. -/
theorem euclideanGenerator_succ_eq_crossProduct (n : ℕ) :
    euclideanGenerator R (n + 1) =
      map R R (n + 1) (euclideanSplitLast n) (mapsTo_euclideanSplitLast n)
        ((-1 : ℤ) ^ (n * 1) • crossProduct R
          (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
          (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton)
          (euclideanGenerator R n) (lineGenerator R)) := by
  rw [euclideanGenerator_succ, map_zsmul, mul_one, ← Int.cast_smul_eq_zsmul R, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

/-- **The identification of pairs.**  Splitting off the last coordinate is a homeomorphism
`ℝ^(n+1) → ℝ^n × ℝ`, and the complement of the origin of `ℝ^(n+1)` corresponds to the points of
`ℝ^n × ℝ` with a first or a second component other than zero: the pair `(ℝ^(n+1), ℝ^(n+1) ∖ 0)`
is identified with the product of the pairs `(ℝ^n, ℝ^n ∖ 0)` and `(ℝ, ℝ ∖ 0)`. -/
theorem euclideanGenerator_euclideanSplitLast_homeomorph (n : ℕ) :
    ∃ e : (Fin (n + 1) → ℝ) ≃ₜ (Fin n → ℝ) × ℝ, (∀ x, e x = euclideanSplitLast n x) ∧
      ∀ x, euclideanSplitLast n x ∈
          (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) ↔
        x ∈ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) := by
  refine ⟨
    { toFun := euclideanSplitLast n
      invFun := fun p => Fin.snoc (α := fun _ => ℝ) p.1 p.2
      left_inv := fun x => funext fun i => ?_
      right_inv := fun p => Prod.ext (funext fun j => ?_) ?_
      continuous_toFun := (euclideanSplitLast n).continuous
      continuous_invFun := continuous_pi fun i => ?_ }, fun x => rfl, fun x => ⟨fun h hx => ?_,
        fun hx => mapsTo_euclideanSplitLast n hx⟩⟩
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [euclideanSplitLast]
    · simp [euclideanSplitLast]
  · simp [euclideanSplitLast]
  · simp [euclideanSplitLast]
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using continuous_snd
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp continuous_fst
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    rcases h with h | h
    · exact h rfl
    · exact h rfl

/-- The generator `e_1` is the class `e`, read on `ℝ^1` through its coordinate. -/
theorem euclideanGenerator_one_eq_map_lineGenerator :
    euclideanGenerator R 1 =
      map R R 1 (⟨fun x : Fin 1 → ℝ => x 0, continuous_apply 0⟩ : C(Fin 1 → ℝ, ℝ))
        mapsTo_apply_zero_compl (lineGenerator R) :=
  euclideanGenerator_one R

/-- **The sign of `e_1`.**  The generator `e_1` takes the value `-1` on every path of `ℝ^1` from
a point with a negative coordinate to a point with a positive coordinate. -/
theorem euclideanGenerator_one_evalPath {x y : Fin 1 → ℝ} (hx : x 0 < 0) (hy : 0 < y 0)
    (γ : Path x y) :
    evalPath R R ({0}ᶜ : Set (Fin 1 → ℝ)) (mem_compl_zero_of_apply_zero_ne_zero (ne_of_lt hx))
      (mem_compl_zero_of_apply_zero_ne_zero (ne_of_gt hy)) γ (euclideanGenerator R 1) = -1 := by
  have h := evalPath_stepClass R (continuous_apply 0) apply_zero_ne_zero_of_mem_compl
    (mem_compl_zero_of_apply_zero_ne_zero (ne_of_lt hx))
    (mem_compl_zero_of_apply_zero_ne_zero (ne_of_gt hy)) γ
  rw [euclideanGenerator_one_eq_neg_stepClass, map_neg, h]
  simp [hy, not_lt.2 hx.le]

/-- **`H^1(ℝ^1, ℝ^1 ∖ 0; R)` is free on `e_1`**: every class is a multiple of `e_1`, with a
unique multiplier. -/
theorem euclideanGenerator_one_free
    (c : relativeCohomology R (Fin 1 → ℝ) R ({0}ᶜ : Set (Fin 1 → ℝ)) 1) :
    ∃! r : R, c = r • euclideanGenerator R 1 :=
  existsUnique_eq_smul_euclideanGenerator_one R c

/-- The generator `e_1` is not zero, over a ring that is not zero. -/
theorem euclideanGenerator_one_ne_zero [Nontrivial R] : euclideanGenerator R 1 ≠ 0 := by
  rw [euclideanGenerator_one_eq_map_lineGenerator]
  intro h
  exact euclideanGenerator_lineGenerator_ne_zero R
    ((bijective_map_apply_zero R 1).1 (h.trans (map_zero _).symm))

/-- **The source's example.**  With coefficients `ℤ/2`, the generator `e_1` is the only class of
`H^1(ℝ^1, ℝ^1 ∖ 0; ℤ/2)` other than zero. -/
theorem euclideanGenerator_one_zmod_two
    (c : relativeCohomology (ZMod 2) (Fin 1 → ℝ) (ZMod 2) ({0}ᶜ : Set (Fin 1 → ℝ)) 1) :
    c ≠ 0 ↔ c = euclideanGenerator (ZMod 2) 1 := by
  obtain ⟨r, rfl, -⟩ := euclideanGenerator_one_free (ZMod 2) c
  have he := euclideanGenerator_one_ne_zero (ZMod 2)
  rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
  · rw [zero_smul]
    exact ⟨fun h => absurd rfl h, fun h => absurd h.symm he⟩
  · rw [one_smul]
    exact ⟨fun _ => rfl, fun _ => he⟩

/-- **The generator `e_2`** takes the value `-1` on the square with vertices `(±1, ±1)` of the
plane, read in `ℝ^2`: the chain of the affine triangle with the vertices `(-1, -1)`, `(1, -1)`,
`(1, 1)`, in this order, minus the affine triangle with the vertices `(-1, -1)`, `(-1, 1)`,
`(1, 1)`.  The boundary of this chain is the sum of the four sides of the square, run
counterclockwise, and lies in the complement of the origin.  The two signs of `e` cancel, and the
sign of the product of two classes of degree `1` remains. -/
theorem euclideanGenerator_two_square :
    evalChain R R
      (Finsupp.single (SingularSimplex.tri planeToEuclidean (-1, -1) (1, -1) (1, 1)) 1 -
        Finsupp.single (SingularSimplex.tri planeToEuclidean (-1, -1) (-1, 1) (1, 1)) 1)
      singularChainBoundary_squareChain_planeToEuclidean_mem (euclideanGenerator R (1 + 1)) =
        -1 :=
  evalChain_euclideanGenerator_two R

/-- The generator `e_2` is not zero, over a ring that is not zero. -/
theorem euclideanGenerator_two_ne_zero [Nontrivial R] : euclideanGenerator R (1 + 1) ≠ 0 := by
  intro h
  have h1 := euclideanGenerator_two_square R
  rw [h, map_zero] at h1
  exact neg_ne_zero.2 one_ne_zero h1.symm

end Generators

section SignedProduct

open Checks.CochainCup (front back)

variable (R : Type w) [CommRing R]

/-- **The product is that of Milnor and Stasheff.**  Let the relative cocycles `φ` and `ψ`
represent `e_n` and `e`, and let `π` be the product of their pull-backs to `ℝ^n × ℝ` as Milnor and
Stasheff form it: `(-1)^(pq)` times the value on the front face times the value on the back face,
in degrees `p = n` and `q = 1`.  If a relative cocycle `χ` of the product pair differs from `π` by
the coboundary of a cochain that vanishes on both parts of the subspace, then `e_(n+1)` is the
class of `χ`, read on `ℝ^(n+1)`: the plain product `e_n × e` of these cochains. -/
theorem euclideanGenerator_succ_eq_mk_of_signedProduct (n : ℕ)
    (φ : relativeCocycles R (Fin n → ℝ) R ({0}ᶜ : Set (Fin n → ℝ)) n)
    (hφ : Submodule.Quotient.mk φ = euclideanGenerator R n)
    (ψ : relativeCocycles R ℝ R ({0}ᶜ : Set ℝ) 1)
    (hψ : Submodule.Quotient.mk ψ = lineGenerator R)
    (π χ : singularCochain ((Fin n → ℝ) × ℝ) R (n + 1))
    (hπ : ∀ σ : C(stdSimplex ℝ (Fin (n + 1 + 1)), (Fin n → ℝ) × ℝ),
      π (SingularSimplex.ofMap σ) =
        (-1 : R) ^ (n * 1) * (φ.1 (SingularSimplex.ofMap (ContinuousMap.fst.comp (front σ))) *
          ψ.1 (SingularSimplex.ofMap (ContinuousMap.snd.comp (back σ)))))
    (hχ : χ ∈ relativeCocycles R ((Fin n → ℝ) × ℝ) R
      (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ)) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) (n + 1))
    (h : ∃ θ ∈ relativeCochains R ((Fin n → ℝ) × ℝ) R (Prod.fst ⁻¹' ({0}ᶜ : Set (Fin n → ℝ))) n ⊓
        relativeCochains R ((Fin n → ℝ) × ℝ) R (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) n,
      singularCoboundary R ((Fin n → ℝ) × ℝ) R n θ = χ - π) :
    euclideanGenerator R (n + 1) =
      map R R (n + 1) (euclideanSplitLast n) (mapsTo_euclideanSplitLast n)
        (Submodule.Quotient.mk ⟨χ, hχ⟩) := by
  rw [(Checks.SignedCrossProduct.exists_mk_eq_iff_crossProduct R
    (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
    (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton) φ ψ hπ _).1 ⟨χ, hχ, h, rfl⟩, hφ, hψ,
    mul_one]
  rfl

end SignedProduct

section EveryDimension

variable (R : Type w) [CommRing R]

/-- **`e_n` is a generator, in every dimension**: every class of `H^n(ℝ^n, ℝ^n ∖ 0; R)` is a
multiple of `e_n`, with a unique multiplier. -/
theorem euclideanGenerator_free (n : ℕ)
    (c : relativeCohomology R (Fin n → ℝ) R ({0}ᶜ : Set (Fin n → ℝ)) n) :
    ∃! r : R, c = r • euclideanGenerator R n :=
  existsUnique_eq_smul_euclideanGenerator R n c

/-- The generator `e_n` is not zero, over a ring that is not zero. -/
theorem euclideanGenerator_ne_zero_of_nontrivial [Nontrivial R] (n : ℕ) :
    euclideanGenerator R n ≠ 0 :=
  relativeCohomology.euclideanGenerator_ne_zero R n

/-- **The value on the cube.**  In every dimension `e_n` takes the value `(-1)^(n(n+1)/2)` on the
cube `[-1, 1]^n` with its usual orientation: the sum, with the signs of the permutations `π`, of
the `n!` affine simplices whose vertices are reached from `(-1, …, -1)` by raising the coordinates
`π 0, …, π (n - 1)` to `1` in this order.  The `n` factors `e` give the sign `(-1)^n`, and the
`n - 1` products the signs `(-1)^1, …, (-1)^(n-1)`. -/
theorem euclideanGenerator_cube (n : ℕ) :
    evalChain R R (FurtherTheory.cubeChain (ContinuousMap.id (Fin n → ℝ)))
      (FurtherTheory.singularChainBoundary_cubeChain_id_mem n) (euclideanGenerator R n) =
        (-1) ^ (n * (n + 1) / 2) :=
  FurtherTheory.evalChain_euclideanGenerator_cubeChain R n

/-- **The value on the cube determines the generator**: `e_n` is the only class of
`H^n(ℝ^n, ℝ^n ∖ 0; R)` with the value `(-1)^(n(n+1)/2)` on the cube. -/
theorem euclideanGenerator_iff_cube (n : ℕ)
    (c : relativeCohomology R (Fin n → ℝ) R ({0}ᶜ : Set (Fin n → ℝ)) n) :
    evalChain R R (FurtherTheory.cubeChain (ContinuousMap.id (Fin n → ℝ)))
        (FurtherTheory.singularChainBoundary_cubeChain_id_mem n) c = (-1) ^ (n * (n + 1) / 2) ↔
      c = euclideanGenerator R n := by
  refine ⟨fun h => ?_, fun h => h ▸ euclideanGenerator_cube R n⟩
  obtain ⟨r, rfl, -⟩ := euclideanGenerator_free R n c
  rw [map_smul, euclideanGenerator_cube, smul_eq_mul] at h
  rw [((isUnit_one.neg.pow _).mul_eq_right).1 h, one_smul]

/-- **The other convention.**  The cross product of this library is built on the cup product
without sign.  The `n`-fold power of `e` for it, the family `f` below, is
`(-1)^(n(n-1)/2) e_n`. -/
theorem euclideanGenerator_unsignedPower
    (f : (n : ℕ) → relativeCohomology R (Fin n → ℝ) R ({0}ᶜ : Set (Fin n → ℝ)) n)
    (hzero : f 0 = unitClass R compl_zero_eq_empty_of_fin_zero)
    (hsucc : ∀ n, f (n + 1) =
      map R R (n + 1) (euclideanSplitLast n) (mapsTo_euclideanSplitLast n)
        (crossProduct R (isOpen_preimage_fst_of_isOpen isOpen_compl_singleton _)
          (isOpen_preimage_snd_of_isOpen _ isOpen_compl_singleton) (f n) (lineGenerator R)))
    (n : ℕ) : f n = (-1 : R) ^ (n * (n - 1) / 2) • euclideanGenerator R n := by
  induction n with
  | zero => rw [zero_mul, Nat.zero_div, pow_zero, one_smul, hzero, euclideanGenerator_zero]
  | succ n ih =>
    have he : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
      rw [← Finset.sum_range_id_mul_two, Nat.mul_div_cancel _ two_pos,
        ← Finset.sum_range_id_mul_two, Nat.mul_div_cancel _ two_pos, Finset.sum_range_succ]
    have hs : (-1 : R) ^ n * (-1) ^ n = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hsucc, ih, euclideanGenerator_succ, he, pow_add, smul_smul, mul_assoc, hs, mul_one,
      map_smul, LinearMap.smul_apply, map_smul]

end EveryDimension

section Orientation

variable (R : Type) [CommRing R]

/-- **The generator belongs to the orientation of `ℝ^n`.**  A linear isomorphism of `ℝ^n` that
preserves an orientation, that is, of positive determinant, pulls `e_n` back to `e_n`, in every
dimension: the matrices of positive determinant form a path-connected set, so the isomorphism is
homotopic to the identity through maps of the pair `(ℝ^n, ℝ^n ∖ 0)`. -/
theorem euclideanGenerator_map_of_map_orientation_eq (n : ℕ)
    (φ : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ)) (o : Orientation ℝ (Fin n → ℝ) (Fin n))
    (h : Orientation.map (Fin n) φ.toLinearEquiv o = o) :
    map R R n (⟨φ, φ.continuous⟩ : C(Fin n → ℝ, Fin n → ℝ)) φ.mapsTo_compl_zero
        (euclideanGenerator R n) = euclideanGenerator R n :=
  map_eq_self_of_map_orientation_eq R R n n φ o h _

/-- **Reversing the orientation changes the sign.**  A linear isomorphism of `ℝ^(n+1)` that
reverses an orientation, that is, of negative determinant, pulls `e_(n+1)` back to `-e_(n+1)`:
the reflection in the last coordinate does, as the negation of the line pulls `e` back to `-e`,
and the isomorphism differs from the reflection by an isomorphism of positive determinant. -/
theorem euclideanGenerator_map_of_map_orientation_eq_neg (n : ℕ)
    (φ : (Fin (n + 1) → ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ))
    (o : Orientation ℝ (Fin (n + 1) → ℝ) (Fin (n + 1)))
    (h : Orientation.map (Fin (n + 1)) φ.toLinearEquiv o = -o) :
    map R R (n + 1) (⟨φ, φ.continuous⟩ : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ))
        φ.mapsTo_compl_zero (euclideanGenerator R (n + 1)) = -euclideanGenerator R (n + 1) :=
  map_euclideanGenerator_of_map_orientation_eq_neg R n φ o h

/-- **The antipodal map.**  The negation of `ℝ^n` pulls `e_n` back to `-e_n` for `n` odd. -/
theorem euclideanGenerator_map_neg_of_odd {n : ℕ} (hn : Odd n) :
    map R R n (⟨ContinuousLinearEquiv.neg ℝ, (ContinuousLinearEquiv.neg ℝ).continuous⟩ :
        C(Fin n → ℝ, Fin n → ℝ)) (ContinuousLinearEquiv.neg ℝ).mapsTo_compl_zero
        (euclideanGenerator R n) = -euclideanGenerator R n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hn.pos; omega⟩
  exact euclideanGenerator_map_of_map_orientation_eq_neg R m (ContinuousLinearEquiv.neg ℝ)
    (Pi.basisFun ℝ (Fin (m + 1))).orientation (map_neg_orientation_of_odd hn _)

end Orientation

end AlgebraicTopology
