/-
The exponential map of a complex elliptic curve is given by the Weierstrass functions.
-/
import Canon.AlgebraicGeometry.AbelianVariety.Polarization
import Canon.Lemmas.ComplementaryLemmas.EllipticUniformization.Addition
import Canon.Lemmas.ComplementaryLemmas.ExponentialMap
import Canon.Lemmas.ComplementaryLemmas.NeronSeveri.EllipticPoints

/-!
# The exponential map of a complex elliptic curve

Let `L` be a lattice in `ℂ`. The points `(℘(z) : ℘'(z)/2 : 1)` of the elliptic curve of `L` are
`(2℘(z)/℘'(z) : 1 : 2/℘'(z))` for small `z`, and these functions of `z` have at `0` the derivatives
`-1` and `0`. So `z ↦ (℘(z) : ℘'(z)/2 : 1)` is the exponential map, where the number `v` stands for
the tangent vector `(-vε : 1 : 0)`. Its kernel is `L`.

* `ComplementaryLemmas.EllipticUniformization.exists_isExponentialMap`: the exponential map.
* `ComplementaryLemmas.EllipticUniformization.uniformization`: the exponential uniformization.
-/

universe v

open CategoryTheory MonoidalCategory MonObj AlgebraicGeometry PeriodPair
open FurtherNotions.WeierstrassScheme ComplementaryLemmas.ExponentialMap ComplementaryLemmas.NeronSeveri
open scoped Topology WeierstrassCurve.Projective

noncomputable section

namespace ComplementaryLemmas.EllipticUniformization

variable (L : PeriodPair)

/-- `℘(z) - 1/z²` is analytic at `0`. -/
theorem weierstrassP_eq (z : ℂ) : L.weierstrassP z = L.weierstrassPExcept 0 z + 1 / z ^ 2 := by
  have := L.weierstrassPExcept_def 0 z
  simp only [ZeroMemClass.coe_zero, sub_zero] at this
  rw [this]
  simp

/-- `℘'(z) + 2/z³` is analytic at `0`. -/
theorem derivWeierstrassP_eq (z : ℂ) :
    L.derivWeierstrassP z = L.derivWeierstrassPExcept 0 z - 2 / z ^ 3 := by
  have := L.derivWeierstrassPExcept_def 0 z
  simp only [ZeroMemClass.coe_zero, sub_zero] at this
  rw [this, add_sub_cancel_right]

/-- `2℘/℘'` has the derivative `-1` at `0`. -/
theorem hasDerivAt_coord_zero :
    HasDerivAt (fun z => 2 * L.weierstrassP z / L.derivWeierstrassP z) (-1) 0 := by
  have hf := (L.analyticAt_weierstrassPExcept 0).differentiableAt.hasDerivAt
  have hg := (L.analyticAt_derivWeierstrassPExcept 0).differentiableAt.hasDerivAt
  have h := ((((hasDerivAt_pow 3 (0 : ℂ)).mul hf).add (hasDerivAt_id (0 : ℂ))).const_mul 2).div
    (((hasDerivAt_pow 3 (0 : ℂ)).mul hg).sub_const 2) (by simp)
  refine (h.congr_deriv (by simp; norm_num)).congr_of_eventuallyEq (.of_forall fun z => ?_)
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · dsimp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply, id]
    rw [← mul_div_mul_left _ _ (pow_ne_zero 3 hz), weierstrassP_eq, derivWeierstrassP_eq]
    congr 1 <;> field_simp

/-- `2/℘'` has the derivative `0` at `0`. -/
theorem hasDerivAt_coord_two : HasDerivAt (fun z => 2 / L.derivWeierstrassP z) 0 0 := by
  have hg := (L.analyticAt_derivWeierstrassPExcept 0).differentiableAt.hasDerivAt
  have h := ((hasDerivAt_pow 3 (0 : ℂ)).const_mul 2).div
    (((hasDerivAt_pow 3 (0 : ℂ)).mul hg).sub_const 2) (by simp)
  refine (h.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun z => ?_)
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · dsimp only [Pi.div_apply, Pi.mul_apply]
    rw [← mul_div_mul_left _ _ (pow_ne_zero 3 hz), derivWeierstrassP_eq]
    congr 1 <;> field_simp

theorem eventually_derivWeierstrassP_ne_zero :
    ∀ᶠ z in 𝓝 (0 : ℂ), z ≠ 0 → L.derivWeierstrassP z ≠ 0 := by
  have hg := (L.analyticAt_derivWeierstrassPExcept 0).continuousAt
  have h : ContinuousAt (fun z => z ^ 3 * L.derivWeierstrassPExcept 0 z - 2) 0 := by fun_prop
  filter_upwards [h.eventually_ne (show _ ≠ (0 : ℂ) by simp)] with z h1 hz h2
  rw [derivWeierstrassP_eq, sub_eq_zero, eq_div_iff (pow_ne_zero 3 hz)] at h2
  exact h1 (by rw [← h2]; ring)

/-- The coordinates of the points near `0`, as functions. -/
def coord : Fin 3 → functions ℂ :=
  ![⟨_, (hasDerivAt_coord_zero L).differentiableAt⟩, 1,
    ⟨_, (hasDerivAt_coord_two L).differentiableAt⟩]

theorem equation_coord : ((curve L)⁄(functions ℂ)).Equation (coord L) := by
  rw [equation_algebra_iff]
  refine Subtype.ext (funext fun z => ?_)
  change 1 ^ 2 * (2 / L.derivWeierstrassP z) +
    0 * (2 * L.weierstrassP z / L.derivWeierstrassP z) * 1 * (2 / L.derivWeierstrassP z) +
    0 * 1 * (2 / L.derivWeierstrassP z) ^ 2 - ((2 * L.weierstrassP z / L.derivWeierstrassP z) ^ 3 +
    0 * (2 * L.weierstrassP z / L.derivWeierstrassP z) ^ 2 * (2 / L.derivWeierstrassP z) +
    (-L.g₂ / 4) * (2 * L.weierstrassP z / L.derivWeierstrassP z) * (2 / L.derivWeierstrassP z) ^ 2 +
    (-L.g₃ / 4) * (2 / L.derivWeierstrassP z) ^ 3) = 0
  by_cases h : L.derivWeierstrassP z = 0
  · simp [h]
  · have hz : z ∉ L.lattice := fun hz => h (L.derivWeierstrassP_coe ⟨z, hz⟩)
    field_simp
    linear_combination 8 * L.derivWeierstrassP_sq z hz

variable (R : Type v) [CommRing R]

variable {R} in
/-- A homomorphism `ℂ → E(ℂ)` given by the Weierstrass functions is the exponential map. -/
theorem isExponentialMap {d : ℂ → tangentSpace (ellipticCurve R (curve L)).toOver}
    (hd : ∀ v, HasCoord (curve L) (d v).1.left ![-v • DualNumber.eps, 1, 0])
    {e : ℂ →+ Additive (𝟙_ (Over (Spec (.of ℂ))) ⟶ (ellipticCurve R (curve L)).toOver)}
    (he₀ : HasCoord (curve L) (e 0).toMul.left ![0, 1, 0])
    (he : ∀ z, z ∉ L.lattice →
      HasCoord (curve L) (e z).toMul.left ![L.weierstrassP z, L.derivWeierstrassP z / 2, 1]) :
    IsExponentialMap d e := by
  obtain ⟨m, hm⟩ : ∃ m : Spec (.of (functions ℂ)) ⟶ (ellipticCurve R (curve L)).toOver.left,
      HasCoord (curve L) m (coord L) := exists_hasCoord (i := 0) (equation_coord L) isUnit_one
  have h0 : ExponentialMap.point (0 : ℂ) ≫ m = (e 0).toMul.left := by
    refine (hm.map (value (0 : ℂ))).unique ?_
    rwa [show value (0 : ℂ) ∘ coord L = ![0, 1, 0] from funext fun k => by
      fin_cases k
      · change 2 * L.weierstrassP 0 / L.derivWeierstrassP 0 = 0
        simp
      · rfl
      · change 2 / L.derivWeierstrassP 0 = 0
        simp]
  have hd' (v : ℂ) : vector v ≫ m = (d v).1.left := by
    refine (hm.map (jet v)).unique ?_
    have := hd v
    rwa [show jet v ∘ coord L = ![-v • DualNumber.eps, 1, 0] from funext fun k => by
      fin_cases k
      · refine TrivSqZeroExt.ext ?_ ?_
        · change 2 * L.weierstrassP 0 / L.derivWeierstrassP 0 = -v • 0
          simp
        · change fderiv ℂ (fun z => 2 * L.weierstrassP z / L.derivWeierstrassP z) 0 v = -v • 1
          rw [(hasDerivAt_coord_zero L).hasFDerivAt.fderiv]
          simp
      · exact map_one _
      · refine TrivSqZeroExt.ext ?_ ?_
        · change 2 / L.derivWeierstrassP 0 = 0
          simp
        · change fderiv ℂ (fun z => 2 / L.derivWeierstrassP z) 0 v = 0
          rw [(hasDerivAt_coord_two L).hasFDerivAt.fderiv]
          simp]
  have he' : ∀ᶠ v in 𝓝 (0 : ℂ), ExponentialMap.point v ≫ m = (e v).toMul.left := by
    filter_upwards [eventually_derivWeierstrassP_ne_zero L] with v hv
    rcases eq_or_ne v 0 with rfl | h
    · exact h0
    · have hv := hv h
      have hu : IsUnit (2 / L.derivWeierstrassP v) := (div_ne_zero two_ne_zero hv).isUnit
      have h1 := (he v fun h => hv (L.derivWeierstrassP_coe ⟨v, h⟩)).smul hu
      refine (hm.map (value v)).unique ?_
      rwa [show value v ∘ coord L =
          (2 / L.derivWeierstrassP v) • ![L.weierstrassP v, L.derivWeierstrassP v / 2, 1] from
        funext fun k => by
          fin_cases k
          · change 2 * L.weierstrassP v / L.derivWeierstrassP v = 2 / L.derivWeierstrassP v * L.weierstrassP v
            ring
          · change 1 = 2 / L.derivWeierstrassP v * (L.derivWeierstrassP v / 2)
            field_simp
          · exact (_root_.mul_one _).symm]
  intro U f hU
  rw [← toMul_map_zero e, ← h0] at hU
  obtain ⟨D, hD, h⟩ := exists_hasFDerivAt m f hU
  refine ⟨D, fun v => by rw [hD, hd'], h.congr_of_eventuallyEq ?_⟩
  filter_upwards [he'] with v hv
  rw [hv]

/-- **The exponential map of the elliptic curve of a lattice**, a surjective homomorphism with this
lattice as kernel. -/
theorem exists_isExponentialMap :
    ∃ (d : ℂ ≃ₗ[ℂ] Additive (tangentSpace (ellipticCurve R (curve L)).toOver))
      (e : ℂ →+ Additive (𝟙_ (Over (Spec (.of ℂ))) ⟶ (ellipticCurve R (curve L)).toOver)),
      IsExponentialMap (fun v => (d v).toMul) e ∧ Function.Surjective e ∧
        ∀ z, e z = 0 ↔ z ∈ L.lattice := by
  obtain ⟨d, hd⟩ := exists_tangentEquiv R (curve L)
  obtain ⟨f, hf₀, hf⟩ := exists_pointEquiv R (curve L)
  refine ⟨d, f.toAddMonoidHom.comp (expPoint L), isExponentialMap L hd ?_ fun z hz => ?_,
    f.surjective.comp (expPoint_surjective L), fun z => ?_⟩
  · change HasCoord _ (f (expPoint L 0)).toMul.left _
    rwa [map_zero]
  · change HasCoord _ (f (expPoint L z)).toMul.left _
    rw [expPoint_of_notMem L hz]
    exact hf _ _ _
  · change f (expPoint L z) = 0 ↔ _
    rw [EmbeddingLike.map_eq_zero_iff, expPoint_eq_zero_iff]

theorem isFullRealLattice : L.lattice.IsFullRealLattice := by
  refine ⟨⟨2, L.basis, L.basis.linearIndependent, L.lattice_eq_span_range_basis.symm⟩, ?_⟩
  rw [L.lattice_eq_span_range_basis, Submodule.span_span_of_tower, L.basis.span_eq]

/-- The exponential map of the elliptic curve of `L`. -/
def exp : ℂ →+ Additive (𝟙_ (Over (Spec (.of ℂ))) ⟶ (ellipticCurve R (curve L)).toOver) :=
  (exists_isExponentialMap L R).choose_spec.choose

theorem toIntSubmodule_ker_exp : AddSubgroup.toIntSubmodule (exp L R).ker = L.lattice :=
  SetLike.ext (exists_isExponentialMap L R).choose_spec.choose_spec.2.2

/-- The exponential uniformization of the elliptic curve of `L`. -/
def uniformization : ExponentialUniformization (ellipticCurve R (curve L)).toOver where
  Lie := ℂ
  tangent := (exists_isExponentialMap L R).choose.toAddEquiv
  tangent_smul c v := congrArg Additive.toMul ((exists_isExponentialMap L R).choose.map_smul c v)
  exp := exp L R
  isExponentialMap := (exists_isExponentialMap L R).choose_spec.choose_spec.1
  exp_surjective := (exists_isExponentialMap L R).choose_spec.choose_spec.2.1
  isFull := (toIntSubmodule_ker_exp L R).symm ▸ isFullRealLattice L

/-- The periods form a basis of the homology of the elliptic curve. -/
def homologyBasis : Module.Basis (Fin 2) ℤ (uniformization L R).torus.L :=
  L.latticeBasis.map (.ofEq _ _ (toIntSubmodule_ker_exp L R).symm)

end ComplementaryLemmas.EllipticUniformization

end
