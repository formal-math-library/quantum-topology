/-
The specialisation of the framed Homfly polynomial at the parameters of `sl_N`.
-/
import Canon.Homfly.Specialisation
import Canon.Lemmas.Homfly.PlaneValue.Functional
import Canon.Lemmas.Homfly.PlaneValue.Map
import Canon.Lemmas.Homfly.PlaneValue.Span
import Mathlib.RingTheory.Localization.Basic

/-!
# The framed Homfly polynomial at the parameters of `sl_N`

The specialisation `X_N` of the framed Homfly polynomial is its evaluation at `x = s^(-1/N)` and
`v = s^(-N)`. The library states it by fractions in the indeterminates `x`, `v`, `s`. On a framed
link its value is the framed Homfly polynomial of the link for these parameters: the Homfly
polynomial with `v = s^(-N)`, times `s^(N - 1/N)` to the power of the writhe.

## Main results

* `Checks.SpecialisedHomfly.isSpecialisedFramedHomfly_mk_iff`
-/

open Homfly MvPolynomial
open scoped Manifold

namespace Checks.SpecialisedHomfly

variable {F : Type*} [Field F] {x v s : Fˣ}

/-- The indeterminate `t = s^(1/N)`, a unit. -/
noncomputable def root : (RatFunc ℚ)ˣ :=
  Units.mk0 RatFunc.X RatFunc.X_ne_zero

/-- A power of `t` is not `1`. -/
theorem pow_sub_one_ne_zero {m : ℕ} (hm : m ≠ 0) : (RatFunc.X : RatFunc ℚ) ^ m - 1 ≠ 0 := by
  intro h
  rw [sub_eq_zero, ← RatFunc.algebraMap_X, ← map_pow,
    ← (algebraMap (Polynomial ℚ) (RatFunc ℚ)).map_one] at h
  have := congrArg Polynomial.natDegree (RatFunc.algebraMap_injective ℚ h)
  simp only [Polynomial.natDegree_X_pow, Polynomial.natDegree_one] at this
  exact hm this

/-- The polynomials in `x`, `v`, `s` that do not vanish at the parameters of `sl_N`. -/
noncomputable def regular (N : ℕ) : Submonoid (MvPolynomial (Fin 3) ℤ) :=
  (nonZeroDivisors (RatFunc ℚ)).comap (rankSubstitution N)

/-- A polynomial is regular if its value there is not zero. -/
theorem mem_regular {N : ℕ} {q : MvPolynomial (Fin 3) ℤ} :
    q ∈ regular N ↔ rankSubstitution N q ≠ 0 :=
  mem_nonZeroDivisors_iff_ne_zero

/-- For independent parameters `s - s⁻¹` is invertible. -/
theorem isUnit_sub_inv (h : AlgebraicIndependent ℤ ![(x : F), v, s]) :
    IsUnit ((s : F) - ((s⁻¹ : Fˣ) : F)) := by
  refine isUnit_iff_ne_zero.2 fun h0 => ?_
  have h1 := h.eq_zero_of_aeval_eq_zero (X 2 ^ 2 - 1) (by
    have h2 : (s : F) ^ 2 - 1 = 0 := by linear_combination (s : F) * h0 + s.mul_inv
    simpa using h2)
  simpa using congrArg (eval fun _ => (0 : ℤ)) h1

/-- The value on a link is the value of the link for the parameters of `sl_N`. -/
theorem isSpecialisedFramedHomfly_mk_planeInvariant
    (h : AlgebraicIndependent ℤ ![(x : F), v, s]) {N : ℕ} (hN : N ≠ 0)
    (hz' : IsUnit (((root ^ N : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((root ^ N)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)))
    (L : ClosedLink (Set.univ : Set ℂ)) :
    IsSpecialisedFramedHomfly x v s N (ClosedSkein.mk x v _ L)
      (planeInvariant root⁻¹ (root ^ (N * N))⁻¹ hz' L) := by
  let B := Localization (regular N)
  have hg (q : regular N) : IsUnit ((aeval ![(x : F), v, s]).toRingHom (q : MvPolynomial _ ℤ)) :=
    isUnit_iff_ne_zero.2 fun h0 =>
      mem_regular.1 q.2 (by rw [h.eq_zero_of_aeval_eq_zero _ h0, map_zero])
  have hr (q : regular N) : IsUnit ((rankSubstitution N).toRingHom (q : MvPolynomial _ ℤ)) :=
    isUnit_iff_ne_zero.2 (mem_regular.1 q.2)
  let f : B →+* F := IsLocalization.lift hg
  let ρ : B →+* RatFunc ℚ := IsLocalization.lift hr
  have hX (i : Fin 3) : X i ∈ regular N := by
    refine mem_regular.2 ?_
    fin_cases i <;> simp [rankSubstitution, RatFunc.X_ne_zero]
  let u (i : Fin 3) : Bˣ := (IsLocalization.map_units B (⟨X i, hX i⟩ : regular N)).unit
  have hf (i : Fin 3) : f (u i : B) = ![(x : F), v, s] i := by
    refine (IsLocalization.lift_eq hg (X i)).trans ?_
    simp
  have hρ (i : Fin 3) : ρ (u i : B) = rankSubstitution N (X i) := IsLocalization.lift_eq hr (X i)
  have hs : X 2 ^ 2 - 1 ∈ regular N := mem_regular.2 (by
    simpa [rankSubstitution, pow_mul] using pow_sub_one_ne_zero (mul_ne_zero hN two_ne_zero))
  have hz : IsUnit ((u 2 : B) - ((u 2)⁻¹ : Bˣ)) := by
    have h1 : IsUnit ((u 2 : B) ^ 2 - 1) := by
      simpa [u] using IsLocalization.map_units B (⟨_, hs⟩ : regular N)
    have h2 : (u 2 : B) - ((u 2)⁻¹ : Bˣ) = ((u 2)⁻¹ : Bˣ) * ((u 2 : B) ^ 2 - 1) := by
      linear_combination -(u 2 : B) * (u 2).inv_mul
    exact h2 ▸ (u 2)⁻¹.isUnit.mul h1
  have hfu (i : Fin 3) (w : Fˣ) (hw : ![(x : F), v, s] i = w) : Units.map (f : B →* F) (u i) = w :=
    Units.ext ((hf i).trans hw)
  have hρu (i : Fin 3) (w : (RatFunc ℚ)ˣ) (hw : rankSubstitution N (X i) = w) :
      Units.map (ρ : B →* RatFunc ℚ) (u i) = w :=
    Units.ext ((hρ i).trans hw)
  have hfz : f ((u 2 : B) - ((u 2)⁻¹ : Bˣ)) = (s : F) - ((s⁻¹ : Fˣ) : F) := by
    rw [← hfu 2 s rfl, ← map_inv, map_sub]
    rfl
  have hzF := isUnit_sub_inv h
  obtain ⟨c, hc⟩ := exists_mk_eq_smul_empty x v _ hzF.val_inv_mul L
  obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (regular N) (planeInvariant (u 0) (u 1) hz L)
  have hcL : f (planeInvariant (u 0) (u 1) hz L) = c := by
    rw [map_planeInvariant (u 0) (u 1) hz f hzF (hf 0) (hf 1) hfz, ← planeValue_mk, hc, map_smul,
      planeValue_empty, smul_eq_mul, mul_one]
  refine ⟨h, c, p, q, mem_regular.1 q.2, hc, ?_, ?_⟩
  · have h1 := congrArg f hpq
    rw [map_mul, hcL] at h1
    simpa [f] using h1
  · have hρz : ρ ((u 2 : B) - ((u 2)⁻¹ : Bˣ)) = ((root ^ N : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        (((root ^ N)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
      rw [← hρu 2 (root ^ N) (by simp [rankSubstitution, root]), ← map_inv, map_sub]
      rfl
    have h1 := congrArg ρ hpq
    rw [map_mul, map_planeInvariant (u 0) (u 1) hz ρ hz'
      ((hρ 0).trans (by simp [rankSubstitution, root] : _ = ((root⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)))
      ((hρ 1).trans (by simp [rankSubstitution, root] :
        _ = (((root ^ (N * N))⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ))) hρz,
      IsLocalization.lift_eq, IsLocalization.lift_eq] at h1
    exact (eq_div_of_mul_eq (mem_regular.1 q.2) h1).symm

/-- An element of the skein has at most one value. -/
theorem value_unique {N : ℕ} {a : ClosedSkein (Set.univ : Set ℂ) x v ((s : F) - ((s⁻¹ : Fˣ) : F))}
    {y y' : RatFunc ℚ} (hy : IsSpecialisedFramedHomfly x v s N a y)
    (hy' : IsSpecialisedFramedHomfly x v s N a y') : y = y' := by
  obtain ⟨h, c, p, q, hq, rfl, hc, rfl⟩ := hy
  obtain ⟨-, c', p', q', hq', he, hc', rfl⟩ := hy'
  have hcc : c = c' := by
    simpa [planeValue_empty] using congrArg (planeValue x v (isUnit_sub_inv h)) he
  have hpq : p * q' = p' * q := h (by
    simp only [map_mul]
    rw [← hc, ← hc', hcc]
    ring)
  rw [div_eq_div_iff hq hq', ← map_mul, ← map_mul, hpq]

/-- **`X_N` is the framed Homfly polynomial at `x = s^(-1/N)` and `v = s^(-N)`**: if `P` is the
Homfly polynomial with the parameter `v = t^(-N²)` that is `1` on the unknot, then the value of a
link `L` of `k + 1` components and writhe `w` is `(x v⁻¹) ^ w P(L) (v⁻¹ - v) / (s - s⁻¹)`, where
`x = t⁻¹` and `s = t^N`. -/
theorem isSpecialisedFramedHomfly_mk_iff (h : AlgebraicIndependent ℤ ![(x : F), v, s]) {N : ℕ}
    (hN : N ≠ 0)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ →
      RatFunc ℚ}
    (hP : IsHomflyPolynomial (root ^ (N * N)) (RatFunc.X ^ N - (RatFunc.X ^ N)⁻¹) P)
    (L : ClosedLink (Set.univ : Set ℂ)) {k : ℕ} (hk : L.1.2.1 = k.succ) (y : RatFunc ℚ) :
    IsSpecialisedFramedHomfly x v s N (ClosedSkein.mk x v _ L) y ↔
      y = (RatFunc.X⁻¹ * RatFunc.X ^ (N * N)) ^ L.1.writhe * P k (hk ▸ L.2.link).toSphere *
        (RatFunc.X ^ (N * N) - (RatFunc.X ^ (N * N))⁻¹) / (RatFunc.X ^ N - (RatFunc.X ^ N)⁻¹) := by
  have hz' : IsUnit (((root ^ N : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
      (((root ^ N)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) := by
    refine isUnit_iff_ne_zero.2 fun h0 => pow_sub_one_ne_zero (mul_ne_zero hN two_ne_zero) ?_
    have h1 : (RatFunc.X : RatFunc ℚ) ^ (N * 2) - 1 =
        (root ^ N : (RatFunc ℚ)ˣ) * (((root ^ N : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          (((root ^ N)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ)) := by
      rw [mul_sub, Units.mul_inv, pow_mul, sq]
      rfl
    rw [h1, h0, mul_zero]
  have hL := isSpecialisedFramedHomfly_mk_planeInvariant h hN hz' L
  have hv : planeInvariant root⁻¹ (root ^ (N * N))⁻¹ hz' L =
      (RatFunc.X⁻¹ * RatFunc.X ^ (N * N)) ^ L.1.writhe * P k (hk ▸ L.2.link).toSphere *
        (RatFunc.X ^ (N * N) - (RatFunc.X ^ (N * N))⁻¹) / (RatFunc.X ^ N - (RatFunc.X ^ N)⁻¹) := by
    rw [planeInvariant, linkValue_eq_of_equivalent _ hz' hk (.refl _),
      linkValue_eq_mul_homfly _ hz' (by simpa [root] using hP)]
    simp [root, div_eq_mul_inv, mul_assoc]
  rw [← hv]
  exact ⟨fun hy => value_unique hy hL, fun hy => hy ▸ hL⟩

end Checks.SpecialisedHomfly
