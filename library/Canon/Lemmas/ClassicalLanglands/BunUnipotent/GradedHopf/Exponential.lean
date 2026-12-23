import Canon.AlgebraicGeometry.Group.Reductive.Pinning
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Cocycle
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Indecomposable
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Truncation
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.Exponential

/-!
# One-parameter subgroups of a positively graded group

A tangent vector of positive degree of a group with positively graded functions is locally
nilpotent, so it has an exponential. The exponentials of the tangent vectors dual to the generators
are one-parameter subgroups, and products of their points have triangular coordinates.

## Main definitions

* `PositiveGradedBialgebra.Generators.dualVector`: the tangent vector dual to a generator.
* `PositiveGradedBialgebra.Generators.curve`: its one-parameter subgroup.

## Main results

* `PositiveGradedBialgebra.exists_iterate_invariantDerivation_eq_zero`: tangent vectors of positive
  degree are locally nilpotent.
* `PositiveGradedBialgebra.Generators.coord_prod_curve_sub`: products are triangular.
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct WithConv

universe u w

namespace PositiveGradedBialgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {X : Type w} [AddCommGroup X]
  {deg : X →+ ℤ} {𝒜 : X → Submodule k H} {x : X} {ξ : PointDerivation k H}

/-- The invariant derivation of a tangent vector of degree `x` lowers degrees by `x`. -/
theorem invariantDerivation_mem (hA : IsPositiveGrading deg 𝒜) (hξ : ξ ∈ degreeDerivations 𝒜 x)
    {y : X} {h : H} (hh : h ∈ 𝒜 y) : invariantDerivation k H ξ h ∈ 𝒜 (y - x) := by
  have h1 : ∀ z ∈ tensorSpan 𝒜 y, TensorProduct.rid k H
      ((PointDerivation.toForm k H ξ).lTensor H z) ∈ 𝒜 (y - x) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | zero => simp
    | add z z' _ _ hz hz' => simpa only [map_add] using add_mem hz hz'
    | smul c z _ hz => simpa only [map_smul] using Submodule.smul_mem _ c hz
    | mem z hz =>
      obtain ⟨p, q, rfl, a, ha, b, hb, rfl⟩ := hz
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      by_cases hq : q = x
      · rw [hq, add_sub_cancel_right]
        exact Submodule.smul_mem _ _ ha
      · rw [hξ q hq b hb, zero_smul]
        exact zero_mem _
  exact h1 _ (hA.comul_mem y h hh)

/-- The iterates of the invariant derivation of a tangent vector of degree `x` lower degrees by
multiples of `x`. -/
theorem iterate_invariantDerivation_mem (hA : IsPositiveGrading deg 𝒜)
    (hξ : ξ ∈ degreeDerivations 𝒜 x) (n : ℕ) {y : X} {h : H} (hh : h ∈ 𝒜 y) :
    (invariantDerivation k H ξ)^[n] h ∈ 𝒜 (y - n • x) := by
  induction n with
  | zero => simpa using hh
  | succ n ih =>
    rw [Function.iterate_succ_apply', succ_nsmul, ← sub_sub]
    exact invariantDerivation_mem hA hξ ih

variable [DecidableEq X] [GradedAlgebra 𝒜]

/-- **Tangent vectors of positive degree are locally nilpotent.** -/
theorem exists_iterate_invariantDerivation_eq_zero (hA : IsPositiveGrading deg 𝒜)
    (hξ : ξ ∈ degreeDerivations 𝒜 x) (hx : 0 < deg x) (h : H) :
    ∃ n, (invariantDerivation k H ξ)^[n] h = 0 := by
  induction h using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => exact ⟨0, rfl⟩
  | add a b ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    refine ⟨m + n, ?_⟩
    rw [iterate_map_add, Function.iterate_add_apply, hn, add_comm m, Function.iterate_add_apply, hm,
      iterate_map_zero, iterate_map_zero, add_zero]
  | @homogeneous y a =>
    refine ⟨(deg y).toNat + 1, ?_⟩
    have h1 := iterate_invariantDerivation_mem hA hξ ((deg y).toNat + 1) a.2
    have h2 : deg (y - ((deg y).toNat + 1) • x) < 0 := by
      rw [map_sub, map_nsmul, nsmul_eq_mul]
      have h3 := Int.self_le_toNat (deg y)
      have h4 := Int.natCast_nonneg (deg y).toNat
      push_cast
      nlinarith
    rwa [hA.eq_bot _ (fun h3 => by rw [h3, map_zero] at h2; exact h2.false) h2.le,
      Submodule.mem_bot] at h1

namespace Generators

variable {I : Type*} (G : Generators (k := k) 𝒜 I) (hA : IsPositiveGrading deg 𝒜) (i : I)

/-- The tangent vector dual to a generator. -/
def dualVector : PointDerivation k H :=
  (G.exists_derivation_form hA i).choose

/-- The dual tangent vector has the degree of the generator. -/
theorem dualVector_mem : G.dualVector hA i ∈ degreeDerivations 𝒜 (G.degree i) :=
  (G.exists_derivation_form hA i).choose_spec.1

/-- The dual tangent vector is one on its generator. -/
theorem toForm_dualVector_self : PointDerivation.toForm k H (G.dualVector hA i) (G.elem i) = 1 :=
  (G.exists_derivation_form hA i).choose_spec.2.1

/-- The dual tangent vector is zero on the other generators. -/
theorem toForm_dualVector_of_ne {j : I} (h : j ≠ i) :
    PointDerivation.toForm k H (G.dualVector hA i) (G.elem j) = 0 :=
  (G.exists_derivation_form hA i).choose_spec.2.2 j h

end Generators

variable [CharZero k]

/-- The exponential curve of a tangent vector of degree `x` on functions of degree at most that of
`x`. -/
theorem expCurve_eq_of_mem (hA : IsPositiveGrading deg 𝒜) (hξ : ξ ∈ degreeDerivations 𝒜 x)
    (hξ' : ∀ f, ∃ n, (invariantDerivation k H ξ)^[n] f = 0) (hx : 0 < deg x) {y : X} {h : H}
    (hh : h ∈ 𝒜 y) (hy : y ≠ 0) (hyx : deg y ≤ deg x) :
    expCurve ξ hξ' h = Polynomial.monomial 1 (PointDerivation.toForm k H ξ h) := by
  refine Polynomial.ext fun n => ?_
  rw [coeff_expCurve, Polynomial.coeff_monomial]
  obtain _ | _ | n := n
  · simpa [LinearMap.convOne_def] using hA.counit_eq_zero hy hh
  · simp
  · rw [if_neg (by omega), ← counit_formTranslate, ← iterate_invariantDerivation]
    have h1 := iterate_invariantDerivation_mem hA hξ (n + 2) hh
    have h2 : deg (y - (n + 2) • x) < 0 := by
      rw [map_sub, map_nsmul, nsmul_eq_mul]
      push_cast
      nlinarith
    rw [hA.eq_bot _ (fun h3 => by rw [h3, map_zero] at h2; exact h2.false) h2.le,
      Submodule.mem_bot] at h1
    rw [show n + 1 + 1 = n + 2 from rfl, h1, map_zero, mul_zero]

namespace Generators

variable {I : Type*} (G : Generators (k := k) 𝒜 I) (hA : IsPositiveGrading deg 𝒜) (i : I)
  {R : Type u} [CommRing R] [Algebra k R]

/-- The one-parameter subgroup of a generator. -/
def curve : H →ₐ[k] Polynomial k :=
  expCurve (G.dualVector hA i) (exists_iterate_invariantDerivation_eq_zero hA
    (G.dualVector_mem hA i) (G.deg_degree_pos hA i))

/-- One-parameter subgroups begin at the unit. -/
theorem rootPoint_curve_zero : rootPoint (G.curve hA i) (0 : R) = 1 := by
  refine Units.ext (WithConv.ext (AlgHom.ext fun f => ?_))
  refine (Polynomial.coeff_zero_eq_aeval_zero' (G.curve hA i f)).symm.trans ?_
  refine (congrArg (algebraMap k R) (coeff_expCurve _ _ f 0)).trans ?_
  simp [LinearMap.convOne_def]

/-- The coordinates of the points of a one-parameter subgroup, up to its degree. -/
theorem coord_curve [DecidableEq I] {i j : I} (h : deg (G.degree j) ≤ deg (G.degree i)) (c : R) :
    G.coord (rootPoint (G.curve hA i) c) j = if j = i then c else 0 := by
  refine (congrArg (Polynomial.aeval c) (expCurve_eq_of_mem hA (G.dualVector_mem hA i) _
    (G.deg_degree_pos hA i) (G.elem_mem j) (G.degree_ne_zero j) h)).trans ?_
  rw [Polynomial.aeval_monomial, pow_one]
  split_ifs with h1
  · rw [h1, G.toForm_dualVector_self, map_one, one_mul]
  · rw [G.toForm_dualVector_of_ne hA i h1, map_zero, zero_mul]

/-- The points of a one-parameter subgroup are in the level of its degree. -/
theorem curve_mem_level (c : R) :
    rootPoint (G.curve hA i) c ∈ G.level hA (deg (G.degree i)) := by
  classical
  exact (G.mem_level_iff hA).2 fun j hj => (G.coord_curve hA hj.le c).trans
    (if_neg fun h => (h ▸ hj).false)

include hA in
omit [CharZero k] in
/-- The coordinates of a product of points that agree in small degrees. -/
theorem coord_prod_sub {J : Type*} (L : List J) {γ γ' : J → Points k H R}
    (h : ∀ j ∈ L, G.Agree (deg := deg) (deg (G.degree i)) (γ j) (γ' j)) :
    G.Agree (deg := deg) (deg (G.degree i)) (L.map γ).prod (L.map γ').prod ∧
      G.coord (L.map γ).prod i - G.coord (L.map γ').prod i =
        (L.map fun j => G.coord (γ j) i - G.coord (γ' j) i).sum := by
  induction L with
  | nil => exact ⟨fun _ _ => rfl, sub_self _⟩
  | cons j L ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    have h3 := h j List.mem_cons_self
    refine ⟨by simpa using G.agree_mul hA h3 h1, ?_⟩
    have h4 := G.exists_coord_mul hA i h3 h1
    rw [List.map_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, List.sum_cons,
      ← h2]
    linear_combination h4

/-- **Products of points of one-parameter subgroups are triangular.** -/
theorem coord_prod_curve_sub [DecidableEq I] {r : ℕ} (g : Fin r → I) {c c' : Fin r → R} {i : I}
    (h : ∀ j, deg (G.degree (g j)) < deg (G.degree i) → c j = c' j) :
    G.coord (List.ofFn fun j => (rootPoint (G.curve hA (g j)) (c j))⁻¹).prod i -
      G.coord (List.ofFn fun j => (rootPoint (G.curve hA (g j)) (c' j))⁻¹).prod i =
        ∑ j with g j = i, (c' j - c j) := by
  have h1 (j) (hj : deg (G.degree i) ≤ deg (G.degree (g j))) (c : R) {i' : I}
      (hi' : deg (G.degree i') ≤ deg (G.degree i)) :
      G.coord (rootPoint (G.curve hA (g j)) c)⁻¹ i' = if i' = g j then -c else 0 := by
    rw [G.coord_inv_of_mem_level hA (G.curve_mem_level hA (g j) c) (hi'.trans hj),
      G.coord_curve hA (hi'.trans hj)]
    split_ifs <;> simp
  rw [List.ofFn_eq_map, List.ofFn_eq_map, (G.coord_prod_sub hA i _ fun j _ => ?_).2,
    ← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_filter]
  · refine Finset.sum_congr rfl fun j _ => ?_
    obtain h2 | h2 := lt_or_ge (deg (G.degree (g j))) (deg (G.degree i))
    · rw [h j h2, sub_self, sub_self, ite_self]
    · rw [h1 j h2 _ le_rfl, h1 j h2 _ le_rfl]
      simp only [eq_comm (a := i)]
      split_ifs <;> ring
  · obtain h2 | h2 := lt_or_ge (deg (G.degree (g j))) (deg (G.degree i))
    · rw [h j h2]
      exact fun _ _ => rfl
    · intro i' hi'
      rw [h1 j h2 _ hi'.le, h1 j h2 _ hi'.le, if_neg, if_neg] <;>
      · rintro rfl
        exact hi'.not_ge h2

end Generators

end PositiveGradedBialgebra
