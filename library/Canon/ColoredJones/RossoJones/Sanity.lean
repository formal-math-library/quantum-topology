/-
Tests for the twist scalar of a simple module of a quantum group.
-/
import Canon.ColoredJones.RossoJones
import Canon.Lemmas.QuantumInvariant.BraidingPartialTrace
import Canon.Lemmas.QuantumInvariant.TwistScalarRoot
import Canon.QuantumInvariant.Knot.Sanity
import Canon.QuantumInvariant.LinkValue.Sanity

/-!
# Tests for `QuantumGroup.CartanDatum.twistScalar`

* Values: `s ^ (k (k + 2))` for `V_k` of `sl₂`, so `q ^ (3 / 4)` for the standard module;
  `s ^ 8` for the vector module of `sl₃`; `s ^ 10` and `s ^ 16` for the spin and vector
  modules of `so(5)`, and `1` for the trivial module.
* At every simple root `α i` of every datum it is `s ^ (4 d_i D)`, as `(α_i, α_i + 2ρ) = 4 d_i`.
* The scalar at `s ^ m` is the `m`-th power of the scalar at `s`.
* It is the scalar of the kink as the R-matrix computes it: the twisted partial trace of the
  braiding on a simple module, and the ratio of the values of the unknot with the framings
  `1` and `0`.
* It is the factor of a positive kink: raising the framing of a component by one multiplies the
  invariant of a framed link by it, and the deframing divides by its `w`-th power.
-/

namespace QuantumGroup

namespace TwistScalarSanity

open CartanDatum

open scoped Manifold

/-- For `sl₂` the twist scalar of `V_k` is `s ^ (k (k + 2))`. -/
theorem twistScalar_typeA1 {K : Type*} [CommRing K] (s : Kˣ) (k : ℤ) :
    (typeA 1).twistScalar s (fun _ => k) = s ^ (k * (k + 2)) := by
  rw [twistScalar, WeightFormSanity.scaledWeightForm_typeA1]
  simp [rho]

/-- For the standard module of `sl₂` the twist scalar is `s ^ 3`, that is `q ^ (c / 2)` with
`c = 3 / 2` and `q = s ^ 4`. -/
theorem twistScalar_typeA1_standard {K : Type*} [CommRing K] (s : Kˣ) :
    (typeA 1).twistScalar s (fun _ => 1) = s ^ 3 := by
  rw [twistScalar_typeA1]
  norm_num

/-- At `s = 2` the twist scalar of the standard module of `sl₂` is the rational number `8`. -/
theorem twistScalar_typeA1_two :
    (typeA 1).twistScalar (Units.mk0 (2 : ℚ) two_ne_zero) (fun _ => 1) =
      Units.mk0 (8 : ℚ) (by norm_num) := by
  rw [twistScalar_typeA1_standard]
  ext
  norm_num

/-- For the vector module of `sl₃` the twist scalar is `s ^ 8`. -/
theorem twistScalar_typeA2_vector {K : Type*} [CommRing K] (s : Kˣ) :
    (typeA 2).twistScalar s ![1, 0] = s ^ 8 := by
  rw [twistScalar, WeightFormSanity.scaledWeightForm_typeA2]
  simp [rho]

/-- For `so(5)`, with the first simple root short and short roots of square length `2`: the spin
module has `(λ, λ + 2ρ) = 5` and the vector module `8`, with `D = 2`. -/
theorem twistScalar_typeB2 {K : Type*} [CommRing K] (s : Kˣ) :
    typeB2.twistScalar s ![1, 0] = s ^ 10 ∧ typeB2.twistScalar s ![0, 1] = s ^ 16 := by
  refine ⟨?_, ?_⟩ <;>
  · rw [twistScalar, WeightFormSanity.scaledWeightForm_typeB2]
    simp [rho]

/-- At a simple root `α i` the twist scalar is `s ^ (4 d_i D)`: the normalisation of the form
at every simple root of every datum. -/
theorem twistScalar_root {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    {K : Type*} [CommRing K] (s : Kˣ) (i : I) :
    C.twistScalar s (fun j => C.cartan j i) = s ^ (4 * (C.d i : ℤ) * C.index) :=
  C.twistScalar_simpleRoot s i

/-- The twist scalar of the trivial module is `1`. -/
theorem twistScalar_zero {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    {K : Type*} [CommRing K] (s : Kˣ) : C.twistScalar s 0 = 1 := by
  rw [twistScalar, show C.scaledWeightForm 0 (0 + 2 • C.rho) = 0 by simp [scaledWeightForm],
    zpow_zero]

/-- The twist scalar at `s ^ m` is the `m`-th power of the twist scalar at `s`. -/
theorem twistScalar_pow {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    {K : Type*} [CommRing K] (s : Kˣ) (m : ℕ) (μ : I → ℤ) :
    C.twistScalar (s ^ m) μ = C.twistScalar s μ ^ m := by
  simp only [twistScalar, ← zpow_natCast, ← zpow_mul, mul_comm]

/-- The deframing of a value computed with the writhe `w` divides it by the `w`-th power of the
twist scalar. -/
theorem deframe_eq {I : Type*} [Fintype I] [DecidableEq I] {K : Type*} [Field K]
    (C : CartanDatum I) (s : Kˣ) (wt : I → ℤ) (w : ℤ) (y : K) :
    QuantumInvariant.IsKnotValue.deframe C s wt w y =
      ((C.twistScalar s wt ^ (-w) : Kˣ) : K) * y := by
  rw [QuantumInvariant.IsKnotValue.deframe, QuantumInvariant.IsKnotValue.scaledCasimir,
    twistScalar, ← zpow_mul, mul_neg, mul_comm w]

/-- A positive kink: raising the framing of a component by one multiplies the invariant of a
framed link by the twist scalar of the colour of that component. -/
theorem isLinkValue_update_framing {I : Type*} [Fintype I] [DecidableEq I] {K : Type*}
    [Field K] {C : CartanDatum I} {s : Kˣ} {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {wt : Fin m → I → ℤ} {x : K} (h : QuantumInvariant.IsLinkValue C s L wt x) (c : Fin m) :
    QuantumInvariant.IsLinkValue C s
      ⟨L.toLink, Function.update L.framing c (L.framing c + 1)⟩ wt
      ((C.twistScalar s (wt c) : K) * x) :=
  (QuantumInvariant.IsLinkValue.Sanity.isLinkValue_update_framing_iff h c _).1.2 rfl

open QuantumInvariant in
/-- On the simple module of highest weight `wt` the partial trace of the R-matrix, twisted by
`K_{-2ρ}`, is the twist scalar of `wt`: a positive kink read on the braiding itself. -/
theorem partialTrace_braiding_eq_twistScalar {I : Type*} [Fintype I] [DecidableEq I]
    (C : CartanDatum I) {K : Type*} [Field K] (s : Kˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K)
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (wt : I → ℤ)
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt) (w₀ : List I)
    (hw₀ : C.IsLongestWord w₀) (a b : ι) :
    ∑ x, ∑ y, ρ (Uq.K K (s ^ C.index) (RootDatum.rootLattice C) (-C.twoRho)) y x *
        braiding C s ρ ρ w₀ (a, x) (b, y) =
      (C.twistScalar s wt : K) * (1 : Matrix ι ι K) a b := by
  simpa only [twistScalar, IsKnotValue.scaledCasimir] using
    QuantumGroup.partialTrace_braiding C s ρ hq wt hρ w₀ hw₀ a b

/-- The unknot with the framing `1`, evaluated from a braid with a kink, has the value of the
unknot with the framing `0` times the twist scalar, and no other, for the standard module of
`sl₂` and a unit that is not a root of unity. -/
theorem isLinkValue_unknot_kink_iff {K : Type*} [Field K] (s : Kˣ) (hs : ¬ IsOfFinOrder s) (z : K) :
    QuantumInvariant.IsLinkValue (typeA 1) s
        (⟨Knot.unknot.toSphere, fun _ => 0⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => 1) z ↔
      QuantumInvariant.IsLinkValue (typeA 1) s
        (⟨Knot.unknot.toSphere, fun _ => 1⟩ :
          Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
        (fun _ _ => 1) (((typeA 1).twistScalar s (fun _ => 1) : K) * z) := by
  rw [QuantumInvariant.IsLinkValue.Sanity.isLinkValue_unknot_typeA_one_iff s hs,
    (QuantumInvariant.IsLinkValue.Sanity.isLinkValue_unknot_typeA_one_framing_iff s hs _).1,
    twistScalar_typeA1_standard]
  constructor
  · rintro rfl
    norm_cast
  · intro h
    have h' : ((s ^ (3 : ℤ) : Kˣ) : K) * z =
        ((s ^ (3 : ℤ) : Kˣ) : K) * (((s ^ (2 : ℤ) : Kˣ) : K) + ((s ^ (-2 : ℤ) : Kˣ) : K)) := by
      simpa using h
    exact mul_left_cancel₀ (Units.ne_zero _) h'

end TwistScalarSanity

end QuantumGroup
