/-
Tests of the holonomy along paths and of the holonomy representation.
-/
import Canon.Gauge.HolonomyRepresentation
import Canon.Gauge.Connection.Sanity
import Canon.Gauge.GaugeEquivalence
import Canon.Lemmas.Gauge.CheegerChernSimons.Gauge
import Canon.Lemmas.Gauge.Holonomy.CircleModel
import Canon.Lemmas.Gauge.KirkKlassen.Holonomy
import Canon.Manifold.ConnectionHolonomy
import Canon.Lemmas.Gauge.Holonomy.GaugeConjugation
import Canon.Lemmas.Gauge.Holonomy.NilpotentModel
import Canon.Lemmas.Gauge.Inclusion
import Canon.Lemmas.Gauge.Holonomy.Representation
import Canon.Lemmas.Gauge.Holonomy.PathOrderedExp
import Canon.Lemmas.Gauge.WilsonLoop
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Gauge.Irreducible.Witnesses.MaurerCartanStabilizer
import Canon.Lemmas.FurtherTheory.HolonomyPlaneArea
import Canon.Gauge.HolonomyRepresentation.Witnesses.SphereQuotientLifts

/-!
# Tests of the holonomy representation

* The holonomy along a path is unique; for the trivial connection it is `1` and the trivial
  homomorphism is the holonomy representation.  A path with a jump has no holonomy, nor has one
  whose velocity has a corner.
* A pure gauge connection `g⁻¹ dg` carries the holonomy `g(start)⁻¹ g(end)` along every path, so
  none along loops: this is what fixes the sign and the order of the factors.
* The holonomy is inverse to the transport of `d + A`, a holonomy `Manifold.IsHolonomy` of `-A`,
  and `C ↦ ρ C⁻¹` is the assignment `C ↦ P exp ∮_C A`, multiplicative in path order.
* Flat `SU(2)`-connections on compact manifolds without boundary have holonomy representations,
  and every representation is one in dimension at most three.
* On the circle the connection `(π/2) diag(i, -i) dt` has holonomy `diag(i, -i)` around the circle
  run forwards, and its inverse `diag(-i, i)` is not; so its holonomy representation is not
  trivial and the trivial connection does not have it.
* A homomorphism on the group of classes multiplied in path order takes every smooth loop to
  `P exp ∮ A` exactly when, read through inversion, it is the holonomy representation.  On the
  Poincaré sphere the holonomies of two loops do not commute: the representation multiplies them
  in path order, and no homomorphism on Mathlib's group takes each loop to its own holonomy.
* The connection `(x / π) dy` on the plane, which is not flat, has no holonomy representation.
* On the line a nilpotent connection tells the order of the factors.
* A connection has at most one holonomy representation, and gauge equivalent connections, for any
  group of matrices, have conjugate ones; conjugated by an upper triangular matrix the circle
  connection is an `SL(2, ℂ)`-connection whose holonomy around the circle is not unitary.
-/

noncomputable section

namespace Gauge.HolonomyRepresentationSanity

open HolonomyCircle

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Matrix.Norms.L2Operator
open Set

open Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The holonomy along a path is determined by the connection and the path. -/
theorem hasHolonomyAlong_unique {A : Connection I M G} {Γ : ℝ → M} {g g' : 𝔸}
    (h : A.HasHolonomyAlong Γ g) (h' : A.HasHolonomyAlong Γ g') : g = g' := by
  obtain ⟨-, k, hk0, hkd, -, rfl⟩ := h
  obtain ⟨-, k', -, -, hku', rfl⟩ := h'
  exact hku' k hk0 hkd (right_mem_Icc.2 zero_le_one)

/-- The holonomy of the trivial connection along every smooth path is `1`. -/
theorem hasHolonomyAlong_trivial {Γ : ℝ → M} (hΓ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ Γ (Icc 0 1)) :
    (Connection.trivial I M G).HasHolonomyAlong Γ 1 := by
  have h0 : ∀ t : ℝ, Connection.trivial I M G (Γ t)
      ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)] = 0 := fun t => rfl
  refine ⟨hΓ, fun _ => 1, rfl, fun t _ => ?_, fun g hg0 hg => ?_, rfl⟩
  · refine (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (1 : 𝔸)).congr_deriv ?_
    rw [h0, mul_zero]
  · refine eqOn_Icc_of_hasDerivWithinAt_mul_right (K := 0) (fun t _ => ?_) hg (fun t _ => ?_) hg0
    · rw [h0, norm_zero]
    · refine (hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (1 : 𝔸)).congr_deriv ?_
      rw [h0, mul_zero]

/-- A path with a jump has no holonomy, not even for the trivial connection. -/
theorem not_hasHolonomyAlong_jump (g : ℝ) :
    ¬ (Connection.trivial 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)).HasHolonomyAlong
      (fun t : ℝ => if t < 1 / 2 then 0 else 1) g := fun h => by
  obtain ⟨t, -, ht⟩ := isPreconnected_Icc.intermediate_value (left_mem_Icc.2 zero_le_one)
    (right_mem_Icc.2 zero_le_one) h.1.continuousOn (show (1 / 2 : ℝ) ∈ Icc _ _ by norm_num)
  dsimp only at ht
  split_ifs at ht <;> norm_num at ht

/-- A path whose velocity has a corner is not smooth and has no holonomy, not even for the trivial
connection. -/
theorem not_hasHolonomyAlong_corner (g : ℝ) :
    ¬ (Connection.trivial 𝓘(ℝ, ℝ) ℝ (⊤ : Submonoid ℝ)).HasHolonomyAlong
      (fun t : ℝ => |t - 1 / 2| * (t - 1 / 2)) g := fun h => by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => |t - 1 / 2| * (t - 1 / 2)) (2 * |t - 1 / 2|) t := by
    refine hasDerivAt_of_hasDerivAt_of_ne' (x := 1 / 2) (fun t ht => ?_) (by fun_prop) (by fun_prop)
    have hs : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 t := (hasDerivAt_id t).sub_const _
    refine (((hasDerivAt_abs (sub_ne_zero.2 ht)).comp t hs).mul hs).congr_deriv ?_
    rw [mul_one, mul_one, sign_mul_self, Function.comp_apply]
    ring
  have h2 : ContDiffAt ℝ 2 (fun t : ℝ => |t - 1 / 2| * (t - 1 / 2)) (1 / 2) :=
    (contDiffOn_infty.1 h.1.contDiffOn 2).contDiffAt (Icc_mem_nhds (by norm_num) (by norm_num))
  have h3 := ((h2.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (1 : ℝ))
  have e : (fun t => fderiv ℝ (fun t : ℝ => |t - 1 / 2| * (t - 1 / 2)) t 1) =
      fun t => 2 * |t - 1 / 2| := funext fun t => (hd t).deriv
  rw [e] at h3
  refine not_differentiableAt_abs_zero ?_
  have h4 : DifferentiableAt ℝ (fun t : ℝ => 2 * |t - 1 / 2|) ((0 : ℝ) + 1 / 2) := by
    rwa [zero_add]
  simpa [Function.comp_def] using
    (h4.comp (0 : ℝ) (differentiableAt_id.add_const (1 / 2))).const_mul (1 / 2)

/-- The trivial homomorphism is the holonomy representation of the trivial connection. -/
theorem hasHolonomy_trivial (x₀ : M) : (Connection.trivial I M G).HasHolonomy x₀ 1 :=
  fun _ hγ => hasHolonomyAlong_trivial hγ

/-- The holonomy representation takes on the class of a smooth loop run backwards the holonomy
along the loop. -/
theorem HasHolonomy.eq_along {A : Connection I M G} {x₀ : M} {ρ : FundamentalGroup M x₀ →* G}
    (h : A.HasHolonomy x₀ ρ) (γ : Path x₀ x₀)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1)) {g : 𝔸}
    (hg : A.HasHolonomyAlong γ.extend g) :
    (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm)) : 𝔸) = g :=
  hasHolonomyAlong_unique (h γ hγ) hg

/-- Where the gauge transformation `g` carries the trivial connection to `A`, so that `A = g⁻¹ dg`,
the holonomy of `A` along a smooth path is `g(start)⁻¹ g(end)`.  With the opposite sign, or the
factors in the opposite order, this fails. -/
theorem hasHolonomyAlong_pureGauge [CompleteSpace 𝔸] {A : Connection I M G}
    (g : GaugeTransformation I M G) (hA : g.Carries (Connection.trivial I M G) A)
    {Γ : ℝ → M} (hΓ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ Γ (Icc 0 1)) :
    A.HasHolonomyAlong Γ (Ring.inverse (g (Γ 0)) * g (Γ 1)) := by
  simpa only [mul_one] using (hasHolonomyAlong_trivial hΓ).of_carries hA

/-- The holonomy representation of a pure gauge connection is trivial. -/
theorem hasHolonomy_pureGauge [CompleteSpace 𝔸] {A : Connection I M G}
    (g : GaugeTransformation I M G) (hA : g.Carries (Connection.trivial I M G) A) (x₀ : M) :
    A.HasHolonomy x₀ 1 := fun γ hγ => by
  have h := hasHolonomyAlong_pureGauge g hA hγ
  rwa [γ.extend_one, γ.extend_zero, Ring.inverse_mul_cancel _ (g.isUnit' x₀)] at h

/-- The holonomy is inverse to the transport of `d + A`: the holonomy `Manifold.IsHolonomy` of
`-A` along the path. -/
theorem holonomy_mul_transport {A : Connection I M G} {Γ : ℝ → M} {g : 𝔸}
    (hg : A.HasHolonomyAlong Γ g) {h : ℝ → 𝔸}
    (hh : Manifold.IsHolonomy I (fun x => -((ContinuousAlternatingMap.ofSubsingleton ℝ
      (TangentSpace I x) 𝔸 (0 : Fin 1)).symm (A x))) 0 1 Γ h) : g * h 1 = 1 := by
  obtain ⟨-, k, hk0, hkd, -, rfl⟩ := hg
  obtain ⟨-, -, hh0, hd, -⟩ := hh
  have hΩ : ∀ t, (-((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I (Γ t)) 𝔸
      (0 : Fin 1)).symm (A (Γ t)))) (mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)) =
      -(A (Γ t) ![mfderivWithin 𝓘(ℝ, ℝ) I Γ (Icc 0 1) t (1 : ℝ)]) := fun t => by
    refine congrArg Neg.neg (congrArg (A (Γ t)) ?_)
    funext i
    fin_cases i
    rfl
  have hc : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun r => k r * h r) (0 * (k t * h t)) (Icc 0 1) t := fun t ht => by
    refine ((hkd t ht).mul (hd t ht)).congr_deriv ?_
    rw [hΩ, zero_mul, neg_mul, mul_neg, ← mul_assoc, add_neg_cancel]
  have h1 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun _ : ℝ => (1 : 𝔸)) (0 * 1) (Icc 0 1) t := fun t _ => by
    rw [zero_mul]
    exact hasDerivWithinAt_const t _ (1 : 𝔸)
  exact eqOn_Icc_of_hasDerivWithinAt_mul (K := 0) (c := fun _ => (0 : 𝔸))
    (fun _ _ => by simp) hc h1 (by simp [hk0, hh0]) (right_mem_Icc.2 zero_le_one)

/-- The value of the representation on the class of a loop is inverse to `P exp ∮ A` along it. -/
theorem HasHolonomy.mul_eq_one {A : Connection I M G} {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* G} (h : A.HasHolonomy x₀ ρ) (γ : Path x₀ x₀)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1)) {g : 𝔸}
    (hg : A.HasHolonomyAlong γ.extend g) :
    (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) : 𝔸) * g = 1 :=
  (h.coe_mul hγ hg).1

/-- In Mathlib's group the class of `γ` followed by `δ` is the product with `δ` on the left, so
`C ↦ ρ C⁻¹` carries products in path order to products in the same order. -/
theorem map_inv_trans {x₀ : M} {Γ : Type*} [Group Γ] (ρ : FundamentalGroup M x₀ →* Γ)
    (γ δ : Path x₀ x₀) :
    ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans δ)))⁻¹ =
      ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹ *
        ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ))⁻¹ := by
  rw [← map_mul, ← mul_inv_rev]
  rfl

/-- The holonomy representation is unique, and a change of trivialisation conjugates it: gauge
equivalent connections have representations conjugate by an invertible element of `G`. -/
theorem hasHolonomy_unique_up_to_conj [CompleteSpace 𝔸] {A A' : Connection I M G} {x₀ : M}
    {ρ ρ₁ ρ' : FundamentalGroup M x₀ →* G} (hA : GaugeEquivalent A A') (h : A.HasHolonomy x₀ ρ)
    (h₁ : A.HasHolonomy x₀ ρ₁) (h' : A'.HasHolonomy x₀ ρ') :
    ρ₁ = ρ ∧ ∃ c ∈ G, IsUnit c ∧ ∀ x, (ρ' x : 𝔸) = Ring.inverse c * ρ x * c := by
  obtain ⟨c, hc, hu, -, σ, hσ, hval⟩ := Connection.HasHolonomy.exists_conj hA h
  exact ⟨h₁.eq_of_hasHolonomy h, c, hc, hu, fun x => h'.eq_of_hasHolonomy hσ ▸ hval x⟩

end General

section SU2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]

/-- A flat `SU(2)`-connection has a holonomy representation. -/
theorem exists_hasHolonomy (A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : A.IsFlat) (x₀ : M) : ∃ ρ, A.HasHolonomy x₀ ρ := by
  obtain ⟨τ, hτ⟩ := exists_isTransport A hA
  exact ⟨_, hτ.hasHolonomy hA x₀⟩

/-- In dimension at most three every representation is the holonomy of a flat connection. -/
theorem exists_isFlat_hasHolonomy [T2Space M] [ConnectedSpace M]
    (hE : Module.finrank ℝ E < 4) (x₀ : M)
    (ρ : FundamentalGroup M x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ A : Connection I M (Matrix.specialUnitaryGroup (Fin 2) ℂ),
      A.IsFlat ∧ A.HasHolonomy x₀ ρ := by
  obtain ⟨A, τ, hA, hτ, rfl⟩ := exists_isFlat_holonomyHom_eq (I := I) hE x₀ ρ
  exact ⟨A, hA, hτ.hasHolonomy hA x₀⟩

end SU2

section Circle

/-- The circle run forwards has the holonomy `exp quarter`. -/
theorem hasHolonomyAlong_circle :
    circleConnection.HasHolonomyAlong circlePoint (NormedSpace.exp quarter) :=
  circleConnection.hasHolonomyAlong_of_forall_eq contMDiff_circlePoint.contMDiffOn
    fun _ => connection_velocity

/-- The circle run forwards has the holonomy `diag(i, -i)` and not its inverse. -/
theorem circle_holonomy :
    circleConnection.HasHolonomyAlong circlePoint (Matrix.diagonal ![Complex.I, -Complex.I]) ∧
      ¬ circleConnection.HasHolonomyAlong circlePoint
        (Matrix.diagonal ![-Complex.I, Complex.I]) := by
  have h := hasHolonomyAlong_circle
  rw [exp_quarter] at h
  refine ⟨h, fun h' => ?_⟩
  have e := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) (hasHolonomyAlong_unique h h')
  have := congrArg Complex.im e
  norm_num at this

/-- The holonomy representation of the circle connection sends the loop run once forwards to
`diag(-i, i)`; the trivial connection does not have this representation. -/
theorem circle_hasHolonomy :
    ∃ ρ : FundamentalGroup (FlatTorus 1) (circlePoint 0) →*
        Matrix.specialUnitaryGroup (Fin 2) ℂ,
      circleConnection.HasHolonomy (circlePoint 0) ρ ∧
        (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop)) :
          Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![-Complex.I, Complex.I] ∧
        ¬ (Connection.trivial (𝓡 1) (FlatTorus 1)
          (Matrix.specialUnitaryGroup (Fin 2) ℂ)).HasHolonomy (circlePoint 0) ρ := by
  obtain ⟨ρ, hρ⟩ := exists_hasHolonomy circleConnection
    (ConnectionSanity.isFlat_of_finrank_le_one (by simp) _) (circlePoint 0)
  have heq : EqOn circleLoop.extend circlePoint (Icc 0 1) := fun t ht => by
    rw [Path.extend_apply _ ht]
    rfl
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ circleLoop.extend (Icc 0 1) :=
    contMDiff_circlePoint.contMDiffOn.congr heq
  have hext : circleConnection.HasHolonomyAlong circleLoop.extend
      (NormedSpace.exp quarter) := by
    refine circleConnection.hasHolonomyAlong_of_forall_eq hs fun t ht => ?_
    rw [mfderivWithin_congr heq (heq ht), heq ht]
    exact connection_velocity ht
  have hval : (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop)) :
      Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![-Complex.I, Complex.I] := by
    rw [← inv_inv (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop)), map_inv,
      coe_inv_specialUnitaryGroup,
      show (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop))⁻¹ =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop.symm) from rfl,
      HasHolonomy.eq_along hρ circleLoop hs hext, exp_quarter]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨ρ, hρ, hval, fun h => ?_⟩
  have h1 := h.coe_mul hs (hasHolonomyAlong_trivial hs)
  rw [mul_one, hval] at h1
  have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => (X 0 0).im) h1.1
  norm_num at this

/-- The loop run backwards goes to the ordered exponential `exp (π/2 diag(i, -i)) = diag(i, -i)`
of the connection along the loop run forwards. -/
theorem circle_hasHolonomy_symm :
    ∃ ρ : FundamentalGroup (FlatTorus 1) (circlePoint 0) →*
        Matrix.specialUnitaryGroup (Fin 2) ℂ,
      circleConnection.HasHolonomy (circlePoint 0) ρ ∧
        (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop.symm)) :
          Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![Complex.I, -Complex.I] := by
  obtain ⟨ρ, hρ, hval, -⟩ := circle_hasHolonomy
  refine ⟨ρ, hρ, ?_⟩
  rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop.symm) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop))⁻¹ from rfl, map_inv,
    coe_inv_specialUnitaryGroup, hval]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The connection `a dθ` on the circle, with values in the line of `quarter`. -/
def windingConnection (a : ℝ) :
    Connection (𝓡 1) (FlatTorus 1) (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  Connection.ofPeriodic
    (fun _ => (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).smulRight
      (a • quarter))
    contDiff_const (fun _ _ _ => rfl) fun _ v =>
      smul_mem_lieAlgebra (smul_mem_lieAlgebra quarter_mem a) (v 0)

/-- For `A = a dθ` the loop run `n` times backwards goes to the exponential of `n a`, the
holonomy of `A` along the loop run `n` times forwards. -/
theorem winding_hasHolonomy (a : ℝ) :
    ∃ ρ : FundamentalGroup (FlatTorus 1) (circlePoint 0) →*
        Matrix.specialUnitaryGroup (Fin 2) ℂ,
      (windingConnection a).HasHolonomy (circlePoint 0) ρ ∧ ∀ n : ℕ,
        (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop.symm) ^ n) :
          Matrix (Fin 2) (Fin 2) ℂ) = NormedSpace.exp ((n * a) • quarter) := by
  obtain ⟨ρ, hρ⟩ := exists_hasHolonomy (windingConnection a)
    (ConnectionSanity.isFlat_of_finrank_le_one (by simp) _) (circlePoint 0)
  refine ⟨ρ, hρ, fun n => ?_⟩
  have heq : EqOn circleLoop.extend circlePoint (Icc 0 1) := fun t ht => by
    rw [Path.extend_apply _ ht]
    rfl
  have hs : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 1) ∞ circleLoop.extend (Icc 0 1) :=
    contMDiff_circlePoint.contMDiffOn.congr heq
  have hext : (windingConnection a).HasHolonomyAlong circleLoop.extend
      (NormedSpace.exp (a • quarter)) := by
    refine (windingConnection a).hasHolonomyAlong_of_forall_eq hs fun t ht => ?_
    rw [mfderivWithin_congr heq (heq ht), heq ht, mfderivWithin_circlePoint ht]
    refine (Connection.ofPeriodic_apply _ _ _ _ _ _).trans ?_
    simp
  rw [map_pow, SubmonoidClass.coe_pow, HasHolonomy.eq_along hρ circleLoop hs hext,
    ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- An `SL(2, ℂ)` example: in the frame changed by `P = !![1, 1; 0, 1]` the circle connection
has a holonomy representation which sends the loop run forwards to `P⁻¹ diag(-i, i) P`, a
matrix of determinant one that is not unitary. -/
theorem circle_specialLinear_hasHolonomy :
    ∃ (A : Connection (𝓡 1) (FlatTorus 1) (specialLinearMker 2))
      (ρ : FundamentalGroup (FlatTorus 1) (circlePoint 0) →* specialLinearMker 2),
      A.HasHolonomy (circlePoint 0) ρ ∧
        (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk circleLoop)) :
          Matrix (Fin 2) (Fin 2) ℂ) = !![-Complex.I, -2 * Complex.I; 0, Complex.I] ∧
        !![-Complex.I, -2 * Complex.I; 0, Complex.I] ∉ Matrix.unitaryGroup (Fin 2) ℂ := by
  obtain ⟨ρ, hρ, hval, -⟩ := circle_hasHolonomy
  have hle : Matrix.specialUnitaryGroup (Fin 2) ℂ ≤ specialLinearMker 2 :=
    specialUnitaryGroup_le_mker_det
  have h : (circleConnection.ofLE hle).HasHolonomy (circlePoint 0)
      ((Submonoid.inclusion hle).comp ρ) := hρ
  set g : GaugeTransformation (𝓡 1) (FlatTorus 1) (specialLinearMker 2) :=
    GaugeTransformation.ofDet (fun _ => !![1, 1; 0, 1]) contMDiff_const
      (fun _ => by simp [Matrix.det_fin_two]) with hg
  let σ : FundamentalGroup (FlatTorus 1) (circlePoint 0) →* specialLinearMker 2 :=
    { toFun := fun x => ⟨(g (circlePoint 0)).adjugate * ρ x * g (circlePoint 0),
        MonoidHom.mem_mker.2 (by
          have hd : ((ρ x : Matrix (Fin 2) (Fin 2) ℂ)).det = 1 :=
            (Matrix.mem_specialUnitaryGroup_iff.1 (ρ x).2).2
          change ((g (circlePoint 0)).adjugate * _ * g (circlePoint 0)).det = 1
          rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_adjugate, g.det_eq_one, hd]
          simp)⟩
      map_one' := Subtype.ext (by
        simp only [map_one, Submonoid.coe_one, mul_one]
        exact g.adjugate_mul_self _)
      map_mul' := fun x y => Subtype.ext (by
        simp only [map_mul, Submonoid.coe_mul, mul_assoc]
        rw [← mul_assoc (g (circlePoint 0)) (g (circlePoint 0)).adjugate,
          g.mul_adjugate_self, one_mul]) }
  refine ⟨g.act (circleConnection.ofLE hle), σ, h.of_carries (g.carries_act _) fun x => ?_,
    ?_, fun hu => ?_⟩
  · rw [g.inverse_eq_adjugate]
    rfl
  · change (g (circlePoint 0)).adjugate * _ * g (circlePoint 0) = _
    rw [hval, show Matrix.diagonal ![-Complex.I, Complex.I] = !![-Complex.I, 0; 0, Complex.I] by
      ext i j; fin_cases i <;> fin_cases j <;> simp,
      show g (circlePoint 0) = !![1, 1; 0, 1] from rfl, Matrix.adjugate_fin_two_of,
      Matrix.mul_fin_two, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp; ring
  · have := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.1 hu) 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] at this

end Circle

section PathOrder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- A homomorphism `h` on the group of loop classes multiplied in path order takes every smooth
loop `C` to `P exp ∮_C A` exactly when `h`, read on Mathlib's group through inversion, is the
holonomy representation. -/
theorem hasHolonomy_comp_inv_iff (A : Connection I M G) (x₀ : M)
    (h : FundamentalGroup.Concat M x₀ →* G) :
    A.HasHolonomy x₀ (h.comp (MulEquiv.inv' (FundamentalGroup M x₀)).toMonoidHom) ↔
      ∀ γ : Path x₀ x₀, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1) →
        A.HasHolonomyAlong γ.extend (h (FundamentalGroup.Concat.mk γ) : 𝔸) := by
  have e : ∀ γ : Path x₀ x₀, h.comp (MulEquiv.inv' (FundamentalGroup M x₀)).toMonoidHom
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ.symm)) =
        h (FundamentalGroup.Concat.mk γ) := fun γ => by
    change h (MulOpposite.op ((FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))⁻¹)⁻¹) = _
    rw [inv_inv]
    rfl
  exact ⟨fun hh γ hγ => e γ ▸ hh γ hγ, fun hh γ hγ => (e γ).symm ▸ hh γ hγ⟩

/-- Every holonomy representation comes so from one homomorphism on the group of classes
multiplied in path order, which takes `C` to `P exp ∮_C A`. -/
theorem HasHolonomy.exists_concat {A : Connection I M G} {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* G} (hρ : A.HasHolonomy x₀ ρ) :
    ∃ h : FundamentalGroup.Concat M x₀ →* G,
      (∀ γ : Path x₀ x₀, ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ.extend (Icc 0 1) →
        A.HasHolonomyAlong γ.extend (h (FundamentalGroup.Concat.mk γ) : 𝔸)) ∧
      ρ = h.comp (MulEquiv.inv' (FundamentalGroup M x₀)).toMonoidHom := by
  refine ⟨ρ.comp (MulEquiv.inv' (FundamentalGroup M x₀)).symm.toMonoidHom, ?_, ?_⟩
  · exact fun γ hγ => hρ γ hγ
  · exact MonoidHom.ext fun x => by simp

end PathOrder

section Nonabelian

open MaurerCartan Manifold3

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- On the Poincaré sphere the Maurer–Cartan connection has loops `a`, `b` with holonomies the
matrices of two elements that do not commute, and its representation gives `a` followed by `b`,
run backwards, the product of the two in this order and not in the other. -/
theorem poincare_hasHolonomy :
    ∃ (ρ : FundamentalGroup (SphereQuotient Quaternion.binaryIcosahedral)
        (SphereQuotient.mk Quaternion.binaryIcosahedral 1) →*
          Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (a b : Path (SphereQuotient.mk Quaternion.binaryIcosahedral 1)
        (SphereQuotient.mk Quaternion.binaryIcosahedral 1)),
      (quotientForm Quaternion.binaryIcosahedral).HasHolonomy _ ρ ∧
      (quotientForm Quaternion.binaryIcosahedral).HasHolonomyAlong a.extend
        (sphereGauge BinaryIcosahedral.s) ∧
      (quotientForm Quaternion.binaryIcosahedral).HasHolonomyAlong b.extend
        (sphereGauge BinaryIcosahedral.t) ∧
      (ρ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (a.trans b).symm)) :
          Matrix (Fin 2) (Fin 2) ℂ) =
        sphereGauge BinaryIcosahedral.s * sphereGauge BinaryIcosahedral.t ∧
      sphereGauge BinaryIcosahedral.s * sphereGauge BinaryIcosahedral.t ≠
        sphereGauge BinaryIcosahedral.t * sphereGauge BinaryIcosahedral.s := by
  obtain ⟨ρ, hρ⟩ := exists_hasHolonomy _ (isFlat_quotientForm Quaternion.binaryIcosahedral)
    (SphereQuotient.mk Quaternion.binaryIcosahedral 1)
  obtain ⟨a, ha, ha'⟩ := FurtherTheory.exists_loop_hasHolonomyAlong_sphereGauge _
    Quaternion.s_mem_binaryIcosahedral
  obtain ⟨b, hb, hb'⟩ := FurtherTheory.exists_loop_hasHolonomyAlong_sphereGauge _
    Quaternion.t_mem_binaryIcosahedral
  refine ⟨ρ, a, b, hρ, ha', hb', ?_, fun h => BinaryIcosahedral.s_mul_t_ne ?_⟩
  · rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (a.trans b).symm) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a.symm) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b.symm) by
      rw [Path.trans_symm]; rfl]
    rw [map_mul, Submonoid.coe_mul, HasHolonomy.eq_along hρ a ha ha',
      HasHolonomy.eq_along hρ b hb hb']
  · rw [← sphereGauge_mul, ← sphereGauge_mul, sphereGauge_apply, sphereGauge_apply] at h
    exact Subtype.ext (Quaternion.toMatrix_injective h)

/-- There, no homomorphism on Mathlib's fundamental group takes every smooth loop to its own
holonomy `P exp ∮ A`: that assignment reverses the products of this group. -/
theorem poincare_not_exists_hom_loop_eq_holonomy :
    ¬ ∃ σ : FundamentalGroup (SphereQuotient Quaternion.binaryIcosahedral)
        (SphereQuotient.mk Quaternion.binaryIcosahedral 1) →*
          Matrix.specialUnitaryGroup (Fin 2) ℂ,
      ∀ γ, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ.extend (Icc 0 1) →
        (quotientForm Quaternion.binaryIcosahedral).HasHolonomyAlong γ.extend
          (σ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) :
            Matrix (Fin 2) (Fin 2) ℂ) := by
  rintro ⟨σ, hσ⟩
  obtain ⟨ρ, a, b, hρ, ha, hb, -, hne⟩ := poincare_hasHolonomy
  have key : ∀ c, σ c = ρ c⁻¹ := fun c => by
    obtain ⟨δ, hδ, rfl⟩ := Manifold.exists_contMDiffOn_loop_homotopic (I := 𝓡 3) c
    exact Subtype.ext ((hσ δ hδ).unique (hρ δ hδ))
  set x := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)
  set y := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk b)
  have h := (map_mul σ x y).symm
  rw [key, key, key, mul_inv_rev, map_mul] at h
  have e := congrArg Subtype.val h
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← key, ← key,
    ← ha.unique (hσ a ha.1), ← hb.unique (hσ b hb.1)] at e
  exact hne e

end Nonabelian

section NotFlat

open FurtherTheory Real

/-- The holonomy around the circle is `diag(i, -i)`, although the loop is contractible. -/
theorem hasHolonomyAlong_planeLoop :
    planeArea.HasHolonomyAlong planeLoop.extend (Matrix.diagonal ![Complex.I, -Complex.I]) := by
  set c : ℝ → ℝ := fun t => 2 * Real.cos (2 * π * t) ^ 2 with hc
  set F : ℝ → ℝ := fun t => t + Real.sin (2 * π * t) * Real.cos (2 * π * t) / (2 * π) with hF
  have hv : ∀ t ∈ Icc (0 : ℝ) 1, planeArea (planeLoop.extend t)
      ![mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) planeLoop.extend (Icc 0 1) t (1 : ℝ)] =
        c t • quarter := fun t ht => by
    have heq : EqOn planeLoop.extend
        (fun t : ℝ => (Real.cos (2 * π * t), Real.sin (2 * π * t))) (Icc 0 1) :=
      fun s hs => planeLoop.extend_apply hs
    have h2 : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hd := (h2.cos.prodMk h2.sin).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
    rw [mfderivWithin_congr heq (heq ht), heq ht, mfderivWithin_eq_fderivWithin,
      hd.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)]
    refine (Connection.ofContDiff_apply _ _ _ _ _).trans ?_
    change ((1 : ℝ) • (Real.cos (2 * π * t) * (2 * π))) • ((Real.cos (2 * π * t) / π) • quarter) = _
    rw [smul_smul, hc, one_smul]
    congr 1
    field_simp
  have hd : ∀ t : ℝ, HasDerivAt (fun s => NormedSpace.exp (F s • quarter))
      (NormedSpace.exp (F t • quarter) * (c t • quarter)) t := fun t => by
    have h2 : HasDerivAt (fun s : ℝ => 2 * π * s) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hF' : HasDerivAt F (c t) t := by
      refine ((hasDerivAt_id t).add ((h2.sin.mul h2.cos).div_const (2 * π))).congr_deriv ?_
      have := Real.sin_sq_add_cos_sq (2 * π * t)
      rw [hc]
      field_simp
      nlinarith
    refine ((hasDerivAt_exp_smul_const quarter (F t)).scomp t hF').congr_deriv ?_
    rw [mul_smul_comm]
  refine ⟨contMDiffOn_planeLoop, fun s => NormedSpace.exp (F s • quarter), by simp [hF],
    fun t ht => by rw [hv t ht]; exact (hd t).hasDerivWithinAt, fun g hg0 hg => ?_, ?_⟩
  · refine Manifold.eqOn_Icc_of_hasDerivWithinAt_mul_right (K := 2 * ‖quarter‖) (fun t ht => ?_) hg
      (fun t ht => ?_) (by simpa [hF] using hg0)
    · rw [hv t ht, norm_smul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [hc, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      nlinarith [Real.cos_sq_le_one (2 * π * t)]
    · rw [hv t ht]
      exact (hd t).hasDerivWithinAt
  · beta_reduce
    rw [show F 1 = 1 by simp [hF], one_smul, exp_quarter]

/-- A non-example: the connection `(x / π) dy` on the plane has no holonomy representation, as
its holonomy around the unit circle, a contractible loop, is `diag(i, -i)`. -/
theorem plane_not_hasHolonomy
    (ρ : FundamentalGroup (ℝ × ℝ) (1, 0) →* Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ¬ FurtherTheory.planeArea.HasHolonomy (1, 0) ρ := by
  intro h
  have : SimplyConnectedSpace (ℝ × ℝ) := SimplyConnectedSpace.ofContractible _
  have e := h.coe_mul FurtherTheory.contMDiffOn_planeLoop hasHolonomyAlong_planeLoop
  rw [show FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk FurtherTheory.planeLoop) = 1 from
    Path.Homotopic.Quotient.eq.2 (SimplyConnectedSpace.paths_homotopic _ _), map_one,
    Submonoid.coe_one, one_mul] at e
  have := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => (X 0 0).im) e.1
  norm_num at this

end NotFlat

section Order

open HolonomyNilpotent

/-- The factors of later times stand to the right: the connection `(E₁₂ + t E₂₃) dt` has along
`[0, 1]` the holonomy with corner entry `1 / 3`, and not `1 / 6` as in the opposite order. -/
theorem nilpotent_holonomy :
    connection.HasHolonomyAlong id (HolonomyNilpotent.path (1 / 3) 1) ∧
      ¬ connection.HasHolonomyAlong id (HolonomyNilpotent.path (1 / 6) 1) := by
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (HolonomyNilpotent.path (1 / 3))
      (HolonomyNilpotent.path (1 / 3) t * connection (id t)
        ![mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) id (Icc 0 1) t (1 : ℝ)]) (Icc 0 1) t := fun t ht => by
    rw [HolonomyNilpotent.connection_velocity ht]
    exact (hasDerivAt_path_right t).hasDerivWithinAt
  have h : connection.HasHolonomyAlong id (HolonomyNilpotent.path (1 / 3) 1) :=
    ⟨contMDiffOn_id, HolonomyNilpotent.path (1 / 3), by simp [HolonomyNilpotent.path], hd,
      fun k hk0 hk => eqOn_Icc_of_hasDerivWithinAt_mul_right
        (fun t ht => by rw [HolonomyNilpotent.connection_velocity ht]; exact norm_coeff_le ht)
        hk hd (by simp [hk0, HolonomyNilpotent.path]), rfl⟩
  exact ⟨h, fun h' => path_one_ne (hasHolonomyAlong_unique h' h)⟩

end Order

end Gauge.HolonomyRepresentationSanity

end
