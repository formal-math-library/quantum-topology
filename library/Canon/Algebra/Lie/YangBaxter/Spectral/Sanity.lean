/-
Tests for meromorphic solutions of the classical Yang–Baxter equation.
-/
import Canon.Algebra.Lie.YangBaxter.Spectral
import Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric.Sanity
import Canon.Algebra.Lie.Bialgebra.Defs
import Canon.Lemmas.DrinfeldCategory.Standard
import Canon.Lemmas.Lie.CasimirSymm
import Canon.Lemmas.Lie.Sl2Chevalley
import Canon.Lemmas.Lie.SpectralYangBaxter.Equivalence
import Canon.Lemmas.Lie.SpectralYangBaxter.OfTensor
import Canon.Lemmas.Lie.SpectralYangBaxter.PoleOrder
import Canon.Lemmas.Lie.SpectralYangBaxter.Translates
import Canon.Lemmas.Lie.SpectralYangBaxter.Trigonometric
import Canon.Lemmas.Lie.TrigonometricRMatrix.Reduction
import Canon.Lemmas.Lie.TensorPower
import Canon.Lie.LegPair.Sanity
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Tests for `Canon.Algebra.Lie.YangBaxter.Spectral`

* Regularity, meromorphy and poles of `u⁻¹ • t`, of `u⁻² • t`, of `(exp u - 1)⁻¹ • t`, of analytic
  maps, of a map changed at one point and of a map that is not meromorphic.
* For maps to a finite-dimensional normed space meromorphy and poles are those of Mathlib.
* Yang's solution `u⁻¹ • t` for every symmetric invariant tensor `t`, constant solutions from the
  classical Yang–Baxter equation, and the constant `e ⊗ f` of `sl₂`, which is no solution.
* Nondegeneracy for a full rank tensor, and its failure for rank one and at junk values.
* The poles of `(exp u - 1)⁻¹ • t` form `2 π i ℤ`, those of `u⁻¹ • t` no infinite cyclic group,
  nor those of `((exp u - 1) (u - 1))⁻¹ • t`; `((exp u - 1)⁻¹, conj u)` is not meromorphic.
* A nondegenerate trigonometric solution is periodic up to an automorphism of the algebra, and up
  to a gauge it is a rational function of an exponential; Yang's and a trigonometric solution of
  `sl₂`.
* Only triples with all three differences in the set count.
-/

noncomputable section

open TensorProduct Module Set Filter
open scoped Topology

namespace LieAlgebra.SpectralSanity

attribute [local instance 100] LieRing.ofAssociativeRing

section Vector

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Coordinates of a scalar function times a fixed vector. -/
theorem coordinate_smul (f : ℂ → ℂ) (t : V) (φ : Dual ℂ V) :
    (fun z => φ (f z • t)) = fun z => f z * φ t := by
  funext z
  simp

/-- A scalar analytic function times a vector is regular. -/
theorem isRegularAt_smul {f : ℂ → ℂ} {u : ℂ} (hf : AnalyticAt ℂ f u) (t : V) :
    IsRegularAt (fun z => f z • t) u := fun φ => by
  rw [coordinate_smul]
  exact hf.mul analyticAt_const

/-- A scalar meromorphic function times a vector is meromorphic. -/
theorem isMeromorphicMapOn_smul {f : ℂ → ℂ} {U : Set ℂ} (hf : MeromorphicOn f U) (t : V) :
    IsMeromorphicMapOn (fun z => f z • t) U := fun φ x hx => by
  rw [coordinate_smul]
  exact (hf x hx).mul (MeromorphicAt.const _ _)

/-- A nonzero vector has a nonzero coordinate. -/
theorem exists_dual_ne_zero {t : V} (ht : t ≠ 0) : ∃ φ : Dual ℂ V, φ t ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact ht ((Module.forall_dual_apply_eq_zero_iff ℂ t).1 h)

/-- A scalar function of negative order times a nonzero vector has a pole. -/
theorem mem_poleSet_smul {f : ℂ → ℂ} {u : ℂ} (hf : MeromorphicAt f u)
    (ho : meromorphicOrderAt f u < 0) {t : V} (ht : t ≠ 0) :
    u ∈ poleSet fun z => f z • t := by
  obtain ⟨φ, hφ⟩ := exists_dual_ne_zero ht
  refine ⟨φ, ?_⟩
  have h : (fun z => φ (f z • t)) = fun z => f z * φ t := coordinate_smul f t φ
  rw [h, fun_meromorphicOrderAt_mul hf (MeromorphicAt.const _ _), meromorphicOrderAt_const,
    if_neg hφ, add_zero]
  exact ho

/-- A regular point is no pole. -/
theorem notMem_poleSet_of_isRegularAt {r : ℂ → V} {u : ℂ} (h : IsRegularAt r u) :
    u ∉ poleSet r := fun ⟨φ, hφ⟩ => not_lt.2 (h φ).meromorphicOrderAt_nonneg hφ

/-- A regular map on the plane is meromorphic and has no poles. -/
theorem poleSet_eq_empty {r : ℂ → V} (h : ∀ u, IsRegularAt r u) :
    IsMeromorphicMapOn r univ ∧ poleSet r = ∅ :=
  ⟨fun φ x _ => (h x φ).meromorphicAt,
    eq_empty_iff_forall_notMem.2 fun u => notMem_poleSet_of_isRegularAt (h u)⟩

/-- Constants are regular and have no poles. -/
theorem poleSet_const (t : V) :
    (∀ u, IsRegularAt (fun _ : ℂ => t) u) ∧ poleSet (fun _ : ℂ => t) = ∅ :=
  ⟨fun _ _ => analyticAt_const, (poleSet_eq_empty fun _ _ => analyticAt_const).2⟩

/-- The order of `z⁻¹` at `0` is `-1`. -/
theorem meromorphicOrderAt_inv_zero : meromorphicOrderAt (fun z : ℂ => z⁻¹) 0 < 0 := by
  have h : meromorphicOrderAt (fun z : ℂ => z⁻¹) 0 = ((-1 : ℤ) : WithTop ℤ) := by
    refine (meromorphicOrderAt_eq_int_iff (MeromorphicAt.id 0).inv).2
      ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun z => ?_⟩
    simp
  rw [h]
  exact_mod_cast (by norm_num : (-1 : ℤ) < 0)

/-- The only pole of `u⁻¹ • t` is `0`, where it is not regular. -/
theorem poleSet_inv_smul {t : V} (ht : t ≠ 0) :
    poleSet (fun z : ℂ => z⁻¹ • t) = {0} ∧ ¬IsRegularAt (fun z : ℂ => z⁻¹ • t) 0 ∧
      ∀ u ≠ 0, IsRegularAt (fun z : ℂ => z⁻¹ • t) u := by
  have h0 : (0 : ℂ) ∈ poleSet fun z : ℂ => z⁻¹ • t :=
    mem_poleSet_smul (MeromorphicAt.id 0).inv meromorphicOrderAt_inv_zero ht
  have hr : ∀ u : ℂ, u ≠ 0 → IsRegularAt (fun z : ℂ => z⁻¹ • t) u := fun u hu =>
    isRegularAt_smul (analyticAt_id.inv hu) t
  refine ⟨?_, fun h => notMem_poleSet_of_isRegularAt h h0, hr⟩
  ext u
  refine ⟨fun hu => ?_, fun hu => hu ▸ h0⟩
  by_contra hne
  exact notMem_poleSet_of_isRegularAt (hr u hne) hu

/-- A double pole is a pole. -/
theorem mem_poleSet_inv_sq_smul {t : V} (ht : t ≠ 0) :
    (0 : ℂ) ∈ poleSet fun z : ℂ => (z⁻¹ * z⁻¹) • t := by
  refine mem_poleSet_smul (f := fun z : ℂ => z⁻¹ * z⁻¹)
    ((MeromorphicAt.id 0).inv.mul (MeromorphicAt.id 0).inv) ?_ ht
  have h : meromorphicOrderAt (fun z : ℂ => z⁻¹ * z⁻¹) 0 = ((-2 : ℤ) : WithTop ℤ) := by
    refine (meromorphicOrderAt_eq_int_iff
      ((MeromorphicAt.id 0).inv.mul (MeromorphicAt.id 0).inv)).2
      ⟨fun _ => 1, analyticAt_const, one_ne_zero, Eventually.of_forall fun z => ?_⟩
    simp [sq, zpow_neg]
  rw [h]
  exact_mod_cast (by norm_num : (-2 : ℤ) < 0)

/-- A map changed at one point is meromorphic, has no pole, and is not regular at the point. -/
theorem changed_at_point {t : V} (ht : t ≠ 0) :
    let r : ℂ → V := fun z => if z = 0 then t else 0
    IsMeromorphicMapOn r univ ∧ poleSet r = ∅ ∧ ¬IsRegularAt r 0 := by
  intro r
  have hev : ∀ u : ℂ, ∀ φ : Dual ℂ V, (fun z => φ (r z)) =ᶠ[𝓝[≠] u] fun _ => (0 : ℂ) := by
    intro u φ
    by_cases hu : u = 0
    · filter_upwards [self_mem_nhdsWithin] with z hz
      have hz' : z ≠ 0 := by simpa [hu] using hz
      simp [r, hz']
    · filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hu)] with z hz
      have hz' : z ≠ 0 := hz
      simp [r, hz']
  refine ⟨fun φ u _ => (MeromorphicAt.const 0 u).congr (hev u φ).symm, ?_, fun h => ?_⟩
  · refine eq_empty_iff_forall_notMem.2 fun u ⟨φ, hφ⟩ => ?_
    classical
    rw [meromorphicOrderAt_congr (hev u φ), meromorphicOrderAt_const, if_pos rfl] at hφ
    simp at hφ
  · obtain ⟨φ, hφ⟩ := exists_dual_ne_zero ht
    have h1 : Tendsto (fun z => φ (r z)) (𝓝[≠] (0 : ℂ)) (𝓝 (φ t)) := by
      have h2 := ((h φ).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := {(0 : ℂ)}ᶜ))
      simpa [r] using h2
    have h3 : Tendsto (fun z => φ (r z)) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      tendsto_const_nhds.congr' (hev 0 φ).symm
    exact hφ (tendsto_nhds_unique h1 h3)

/-- An essential singularity is no pole: `exp u⁻¹ • t` is analytic away from `0` and not
meromorphic on the plane. -/
theorem not_isMeromorphicMapOn_exp_inv {t : V} (ht : t ≠ 0) :
    ¬IsMeromorphicMapOn (fun z => Complex.exp z⁻¹ • t) univ := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_dual_ne_zero ht
  obtain ⟨n, hn⟩ := h φ 0 (mem_univ _)
  rw [coordinate_smul] at hn
  have hr : Tendsto (fun s : ℝ => ((s : ℂ))⁻¹) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have h2 := (hn.continuousAt.tendsto.comp hr).norm
  have h3 : Tendsto (fun s : ℝ => Real.exp s / s ^ n * ‖φ t‖) atTop atTop :=
    (Real.tendsto_exp_div_pow_atTop n).atTop_mul_const (norm_pos_iff.2 hφ)
  refine not_tendsto_nhds_of_tendsto_atTop h3 _ (h2.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with s hs
  simp [Complex.norm_exp, abs_of_pos hs, div_eq_inv_mul, mul_assoc]

/-- For maps to a finite-dimensional normed space these are the notions of Mathlib: a map is
meromorphic when all its coordinates are, and its poles are the points of negative order. -/
theorem isMeromorphicMapOn_and_poleSet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {r : ℂ → V} :
    (∀ U, IsMeromorphicMapOn r U ↔ MeromorphicOn r U) ∧
      ∀ u, MeromorphicAt r u → (u ∈ poleSet r ↔ meromorphicOrderAt r u < 0) :=
  ⟨fun _ => isMeromorphicMapOn_iff, fun _ => mem_poleSet_iff⟩

/-- For maps to a finite-dimensional normed space regular means analytic, as in Mathlib. -/
theorem isRegularAt_iff_analyticAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {r : ℂ → V} {u : ℂ} : IsRegularAt r u ↔ AnalyticAt ℂ r u := by
  refine ⟨fun h => ?_, fun h φ =>
    ((LinearMap.toContinuousLinearMap φ).analyticAt (r u)).comp h⟩
  have e : r = fun z => ∑ i, (finBasis ℂ V).coord i (r z) • finBasis ℂ V i :=
    funext fun z => ((finBasis ℂ V).sum_repr (r z)).symm
  rw [e]
  exact Finset.analyticAt_fun_sum _ fun i _ => (h _).smul analyticAt_const

/-- Outside meromorphic maps a pole of one coordinate is enough: `0` lies in the pole set of
`(z⁻¹, exp z⁻¹)`, which is not meromorphic. -/
theorem mem_poleSet_of_not_meromorphic :
    (0 : ℂ) ∈ poleSet (fun z : ℂ => (z⁻¹, Complex.exp z⁻¹)) ∧
      ¬IsMeromorphicMapOn (fun z : ℂ => (z⁻¹, Complex.exp z⁻¹)) univ := by
  refine ⟨⟨LinearMap.fst ℂ ℂ ℂ, meromorphicOrderAt_inv_zero⟩, fun h =>
    not_isMeromorphicMapOn_exp_inv (one_ne_zero (α := ℂ)) fun φ => ?_⟩
  simpa using h (φ ∘ₗ LinearMap.snd ℂ ℂ ℂ)

/-- Complex conjugation times a nonzero vector is not meromorphic. -/
theorem not_isMeromorphicMapOn_conj {t : V} (ht : t ≠ 0) :
    ¬IsMeromorphicMapOn (fun z => (starRingEnd ℂ) z • t) univ := by
  intro h
  obtain ⟨φ, hφ⟩ := exists_dual_ne_zero ht
  have h1 := h φ 0 (mem_univ _)
  rw [coordinate_smul] at h1
  obtain ⟨w, hw⟩ := h1.eventually_analyticAt.exists
  have hd : DifferentiableAt ℂ (fun z : ℂ => (starRingEnd ℂ) z) w := by
    have := hw.differentiableAt.mul_const (φ t)⁻¹
    simpa [mul_assoc, mul_inv_cancel₀ hφ] using this
  obtain ⟨c, hc⟩ : ∃ c, HasDerivAt (fun z : ℂ => (starRingEnd ℂ) z) c w :=
    ⟨_, hd.hasDerivAt⟩
  have hx : HasDerivAt (fun s : ℝ => (starRingEnd ℂ) (w + s)) 1 0 := by
    have h2 : HasDerivAt (fun s : ℝ => (starRingEnd ℂ) w + (s : ℂ)) 1 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add ((starRingEnd ℂ) w)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp
  have hy : HasDerivAt (fun s : ℝ => (starRingEnd ℂ) (w + s * Complex.I)) (-Complex.I) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => (starRingEnd ℂ) w - (s : ℂ) * Complex.I) (-Complex.I) 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_sub
        ((starRingEnd ℂ) w)
    refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [sub_eq_add_neg]
  have hx' : HasDerivAt (fun s : ℝ => (starRingEnd ℂ) (w + s)) c 0 := by
    have h2 := HasDerivAt.comp (0 : ℂ) (h₂ := fun z : ℂ => (starRingEnd ℂ) z)
      (by simpa using hc) ((hasDerivAt_id (0 : ℂ)).const_add w)
    simpa [Function.comp_def] using h2.comp_ofReal
  have hy' : HasDerivAt (fun s : ℝ => (starRingEnd ℂ) (w + s * Complex.I)) (c * Complex.I) 0 := by
    have h2 := HasDerivAt.comp (0 : ℂ) (h₂ := fun z : ℂ => (starRingEnd ℂ) z)
      (by simpa using hc) (((hasDerivAt_id (0 : ℂ)).mul_const Complex.I).const_add w)
    simpa [Function.comp_def] using h2.comp_ofReal
  have e1 : c = 1 := hx'.unique hx
  have e2 : c * Complex.I = -Complex.I := hy'.unique hy
  rw [e1, one_mul, eq_neg_iff_add_eq_zero, ← two_mul] at e2
  simp at e2

end Vector

section Solutions

open UniversalEnvelopingAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- A symmetric invariant tensor `t` has `[t₁₂, t₁₃ + t₂₃] = 0` and `[t₂₃, t₁₂ + t₁₃] = 0`. -/
theorem braid_relations {t : g ⊗[ℂ] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (hs : TensorProduct.comm ℂ g g t = t) :
    Commute (legPair ℂ g 3 0 1 t) (legPair ℂ g 3 0 2 t + legPair ℂ g 3 1 2 t) ∧
      Commute (legPair ℂ g 3 1 2 t) (legPair ℂ g 3 0 1 t + legPair ℂ g 3 0 2 t) := by
  have h := legPair_commute_add_of_lie_eq_zero ℂ g ht
  refine ⟨h, ?_⟩
  let σ : Fin 3 ↪ Fin 3 := ⟨![1, 2, 0], by decide⟩
  have h' := h.map (legs ℂ g σ)
  rw [map_add, legs_legPair, legs_legPair, legs_legPair] at h'
  change Commute (legPair ℂ g 3 1 2 t) (legPair ℂ g 3 1 0 t + legPair ℂ g 3 2 0 t) at h'
  rwa [legPair_swap_of_comm_eq ℂ g 3 (show (0 : Fin 3) ≠ 1 by decide) hs,
    legPair_swap_of_comm_eq ℂ g 3 (show (0 : Fin 3) ≠ 2 by decide) hs] at h'

/-- Yang's solution: `u⁻¹ • t` for a symmetric invariant tensor `t`. -/
theorem isSolution_inv_smul {t : g ⊗[ℂ] g} (ht : ∀ x : g, ⁅x, t⁆ = 0)
    (hs : TensorProduct.comm ℂ g g t = t) :
    IsDifferenceYangBaxterSolution (fun z : ℂ => z⁻¹ • t) univ := by
  refine ⟨isMeromorphicMapOn_smul (fun x _ => (MeromorphicAt.id x).inv) t, ?_⟩
  intro u₁ u₂ u₃ _ _ _ h12 h13 h23
  obtain rfl | ht0 := eq_or_ne t 0
  · simp
  have ne : ∀ u, IsRegularAt (fun z : ℂ => z⁻¹ • t) u → u ≠ 0 := fun u hu h0 =>
    (poleSet_inv_smul ht0).2.1 (h0 ▸ hu)
  have n12 := ne _ h12
  have n13 := ne _ h13
  have n23 := ne _ h23
  obtain ⟨b1, b2⟩ := braid_relations ht hs
  have b1' := b1.eq
  have b2' := b2.eq
  simp only [mul_add, add_mul] at b1' b2'
  simp only [map_smul, smul_mul_smul_comm]
  generalize legPair ℂ g 3 0 1 t = x at *
  generalize legPair ℂ g 3 0 2 t = y at *
  generalize legPair ℂ g 3 1 2 t = z at *
  have hxz : x * z - z * x = -(x * y - y * x) := by
    linear_combination (norm := abel) b1'
  have hyz : y * z - z * y = x * y - y * x := by
    linear_combination (norm := abel) -b1' - b2'
  rw [mul_comm (u₁ - u₃)⁻¹ (u₁ - u₂)⁻¹, mul_comm (u₂ - u₃)⁻¹ (u₁ - u₂)⁻¹,
    mul_comm (u₂ - u₃)⁻¹ (u₁ - u₃)⁻¹, ← smul_sub, ← smul_sub, ← smul_sub, hxz, hyz, smul_neg,
    ← sub_eq_add_neg, ← sub_smul, ← add_smul]
  convert zero_smul ℂ (x * y - y * x)
  field_simp
  ring

/-- The image of `a ⊗ (b ⊗ c)` in the third tensor power of the enveloping algebra. -/
def threeLegs : g ⊗[ℂ] (g ⊗[ℂ] g) →ₗ[ℂ] ⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ g :=
  TensorProduct.lift (LinearMap.compl₂
    ((LinearMap.mul ℂ (⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ g)).comp (legι ℂ g 3 0))
    (legPair ℂ g 3 1 2))

/-- Three forms of the commutator of two products with one pair of non-commuting factors. -/
theorem commutator_products {R : Type*} [Ring R] {a b c d : R} :
    (Commute b c → Commute d a → Commute d b →
      a * b * (c * d) - c * d * (a * b) = (a * c - c * a) * (b * d)) ∧
    (Commute a c → Commute d a → Commute d b →
      a * b * (c * d) - c * d * (a * b) = a * ((b * c - c * b) * d)) ∧
    (Commute a c → Commute d a → Commute b c →
      a * b * (c * d) - c * d * (a * b) = a * (c * (b * d - d * b))) := by
  refine ⟨fun hbc hda hdb => ?_, fun hac hda hdb => ?_, fun hac hda hbc => ?_⟩
  · have e1 : a * b * (c * d) = a * c * (b * d) := hbc.mul_mul_mul_comm a d
    have e2 : c * d * (a * b) = c * a * (b * d) := by
      rw [hda.mul_mul_mul_comm c b, hdb.eq]
    rw [e1, e2, sub_mul]
  · have e2 : c * d * (a * b) = a * (c * b * d) := by
      rw [hda.mul_mul_mul_comm c b, hdb.eq, ← hac.eq]
      simp only [mul_assoc]
    rw [e2, sub_mul, mul_sub]
    simp only [mul_assoc]
  · have e1 : a * b * (c * d) = a * (c * (b * d)) := by
      rw [hbc.mul_mul_mul_comm a d]
      simp only [mul_assoc]
    have e2 : c * d * (a * b) = a * (c * (d * b)) := by
      rw [hda.mul_mul_mul_comm c b, ← hac.eq]
      simp only [mul_assoc]
    rw [e1, e2, mul_sub, mul_sub]

/-- The expression of the difference equation for constants is the image of the classical
Yang–Baxter expression. -/
theorem sum_commutators_eq (r : g ⊗[ℂ] g) :
    let a := legPair ℂ g 3 0 1 r
    let b := legPair ℂ g 3 0 2 r
    let c := legPair ℂ g 3 1 2 r
    (a * b - b * a) + (a * c - c * a) + (b * c - c * b) =
      threeLegs (classicalYangBaxter ℂ r) := by
  intro a b c
  let L (i : Fin 3) := legι ℂ g 3 i
  let P : Fin 3 → Fin 3 → (g ⊗[ℂ] g) →ₗ[ℂ] ⨂[ℂ] (_ : Fin 3), UniversalEnvelopingAlgebra ℂ g :=
    legPair ℂ g 3
  let μ : g ⊗[ℂ] g →ₗ[ℂ] g := (LieModule.toModuleHom ℂ g g : g ⊗[ℂ] g →ₗ[ℂ] g)
  suffices key : ∀ s s' : g ⊗[ℂ] g,
      (P 0 1 s * P 0 2 s' - P 0 2 s' * P 0 1 s) + (P 0 1 s * P 1 2 s' - P 1 2 s' * P 0 1 s) +
        (P 0 2 s * P 1 2 s' - P 1 2 s' * P 0 2 s) =
      threeLegs
        ((μ.rTensor (g ⊗[ℂ] g) ∘ₗ (TensorProduct.tensorTensorTensorComm ℂ g g g g).toLinearMap +
          (μ.rTensor g).lTensor g ∘ₗ (TensorProduct.assoc ℂ g g g).symm.toLinearMap.lTensor g ∘ₗ
            (TensorProduct.assoc ℂ g g (g ⊗[ℂ] g)).toLinearMap +
          (TensorProduct.assoc ℂ g g g).toLinearMap ∘ₗ μ.lTensor (g ⊗[ℂ] g) ∘ₗ
            (TensorProduct.tensorTensorTensorComm ℂ g g g g).toLinearMap) (s ⊗ₜ s')) from
    key r r
  intro s s'
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, add_mul, mul_add, TensorProduct.add_tmul] at *
    rw [← hx, ← hy]
    abel
  | tmul p q =>
    induction s' using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, add_mul, mul_add, TensorProduct.tmul_add] at *
      rw [← hx, ← hy]
      abel
    | tmul u v =>
      have e01 : ∀ x y, Commute (L 0 x) (L 1 y) := legι_commute ℂ g 3 (by decide)
      have e02 : ∀ x y, Commute (L 0 x) (L 2 y) := legι_commute ℂ g 3 (by decide)
      have e12 : ∀ x y, Commute (L 1 x) (L 2 y) := legι_commute ℂ g 3 (by decide)
      simp only [P, threeLegs, μ, LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.assoc_tmul,
        TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
        map_add, TensorProduct.lift.tmul, LinearMap.compl₂_apply,
        LinearMap.mul_apply', legPair_tmul_eq_legι_mul_legι]
      change (L 0 p * L 1 q * (L 0 u * L 2 v) - L 0 u * L 2 v * (L 0 p * L 1 q)) +
          (L 0 p * L 1 q * (L 1 u * L 2 v) - L 1 u * L 2 v * (L 0 p * L 1 q)) +
          (L 0 p * L 2 q * (L 1 u * L 2 v) - L 1 u * L 2 v * (L 0 p * L 2 q)) =
        legι ℂ g 3 0 ⁅p, u⁆ * (L 1 q * L 2 v) + L 0 p * (legι ℂ g 3 1 ⁅q, u⁆ * L 2 v) +
          L 0 p * (L 1 u * legι ℂ g 3 2 ⁅q, v⁆)
      rw [legι_lie, legι_lie, legι_lie]
      simp only [L] at e01 e02 e12 ⊢
      rw [commutator_products.1 (e01 u q).symm (e02 p v).symm (e12 q v).symm,
        commutator_products.2.1 (e01 p u) (e02 p v).symm (e12 q v).symm,
        commutator_products.2.2 (e01 p u) (e02 p v).symm (e12 u q).symm]

/-- A constant solution of the classical Yang–Baxter equation is a solution in difference form;
in particular `0` is one. -/
theorem isSolution_const {r : g ⊗[ℂ] g} (hr : IsClassicalYangBaxter ℂ r) (U : Set ℂ) :
    IsDifferenceYangBaxterSolution (fun _ => r) U := by
  refine ⟨fun φ x _ => MeromorphicAt.const _ _, fun u₁ u₂ u₃ _ _ _ _ _ _ => ?_⟩
  have h := sum_commutators_eq r
  rw [show classicalYangBaxter ℂ r = 0 from hr, map_zero] at h
  exact h

/-- The constant `e ⊗ h - h ⊗ e` of `sl₂` is a solution. -/
theorem jordanian_solution :
    IsDifferenceYangBaxterSolution (fun _ : ℂ => Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.h ℂ -
      Sl2Chevalley.h ℂ ⊗ₜ[ℂ] Sl2Chevalley.e ℂ) univ := by
  refine isSolution_const ?_ univ
  have e2 : ⁅Sl2Chevalley.h ℂ, Sl2Chevalley.e ℂ⁆ = Sl2Chevalley.e ℂ + Sl2Chevalley.e ℂ := by
    rw [Sl2Chevalley.lie_h_e, two_smul]
  have e1 : ⁅Sl2Chevalley.e ℂ, Sl2Chevalley.h ℂ⁆ = -(Sl2Chevalley.e ℂ + Sl2Chevalley.e ℂ) := by
    rw [← lie_skew, e2]
  simp [IsClassicalYangBaxter, classicalYangBaxter, LieModule.toModuleHom_apply,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
    e1, e2, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

/-- The three commutators of `e ⊗ f` of `sl₂` do not add up to zero. -/
theorem sum_commutators_e_tmul_f_ne_zero :
    let a := legPair ℂ _ 3 0 1 (Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ)
    let b := legPair ℂ _ 3 0 2 (Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ)
    let c := legPair ℂ _ 3 1 2 (Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ)
    (a * b - b * a) + (a * c - c * a) + (b * c - c * b) ≠ 0 := by
  intro a b c h0
  have h1 := sum_commutators_eq (Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ)
  simp only at h1
  rw [h0] at h1
  let ρ := UniversalEnvelopingAlgebra.lift ℂ
    (LieSubalgebra.incl (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ))
  have hc : classicalYangBaxter ℂ (Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ) =
      Sl2Chevalley.e ℂ ⊗ₜ ((-Sl2Chevalley.h ℂ) ⊗ₜ Sl2Chevalley.f ℂ) := by
    rw [← Sl2Chevalley.lie_e_f, lie_skew]
    simp [classicalYangBaxter, LieModule.toModuleHom_apply]
  rw [hc] at h1
  let e := Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (1 : Fin 2)
  let d := Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (0 : Fin 2)
  let f := Matrix.entryLinearMap ℂ ℂ (1 : Fin 2) (0 : Fin 2)
  let F := LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map e (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map d f)
  have h2 := congrArg (fun x => F (tensorRep₃ ρ x)) h1
  simp [F, e, d, f, ρ, threeLegs, legPair, Algebra.TensorProduct.tmul_mul_tmul, Sl2Chevalley.e,
    Sl2Chevalley.f, Sl2Chevalley.h, tensorRep₃_legι_zero, tensorRep₃_legι_one,
    tensorRep₃_legι_two, LieAlgebra.SpecialLinear.val_single,
    LieAlgebra.SpecialLinear.val_singleSubSingle] at h2

/-- The constant `e ⊗ f` of `sl₂` is not a solution. -/
theorem not_isSolution_e_tmul_f :
    ¬IsDifferenceYangBaxterSolution
      (fun _ => Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ) univ := fun h =>
  sum_commutators_e_tmul_f_ne_zero (h.2 0 0 0 (mem_univ _) (mem_univ _) (mem_univ _)
    (fun _ => analyticAt_const) (fun _ => analyticAt_const) fun _ => analyticAt_const)

/-- A solution is meromorphic: `conj u • h ⊗ h` of `sl₂`, the values of which all commute, is
none. -/
theorem not_isSolution_conj :
    ¬IsDifferenceYangBaxterSolution
      (fun u => (starRingEnd ℂ) u • Sl2Chevalley.h ℂ ⊗ₜ[ℂ] Sl2Chevalley.h ℂ) univ := fun h => by
  refine not_isMeromorphicMapOn_conj (fun h0 => ?_) h.1
  let d := Matrix.entryLinearMap ℂ ℂ (0 : Fin 2) (0 : Fin 2) ∘ₗ
    (SpecialLinear.sl (Fin 2) ℂ).incl.toLinearMap
  have h1 := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map d d) h0
  simp [d, Sl2Chevalley.h, SpecialLinear.val_singleSubSingle] at h1

/-- Only differences in the set count: a map that is `0` on the disc of radius `5` and `e ⊗ f` of
`sl₂` outside is a solution on the unit disc and none on the plane. -/
theorem isSolution_disc_not_plane :
    let r := fun z : ℂ => if ‖z‖ < 5 then 0 else Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ
    IsDifferenceYangBaxterSolution r (Metric.ball 0 1) ∧
      ¬IsDifferenceYangBaxterSolution r univ := by
  intro r
  have h1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, r z = 0 := fun z hz => by
    simp only [Metric.mem_ball, dist_zero_right] at hz
    simp only [r, if_pos (by linarith : ‖z‖ < 5)]
  have hm : IsMeromorphicMapOn r (Metric.ball 0 1) := fun φ u hu =>
    (MeromorphicAt.const (0 : ℂ) u).congr <| by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hu)] with z hz
      simp [h1 z hz]
  refine ⟨⟨hm, fun u₁ u₂ u₃ h12 h13 h23 _ _ _ => ?_⟩, fun h => ?_⟩
  · simp [h1 _ h12, h1 _ h13, h1 _ h23]
  · have hr : ∀ z : ℂ, 5 < ‖z‖ → r z = Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ := fun z hz =>
      if_neg (not_lt.2 hz.le)
    have hreg : ∀ z : ℂ, 5 < ‖z‖ → IsRegularAt r z := fun z hz φ =>
      analyticAt_const.congr (f := fun _ => φ (Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ)) <| by
        filter_upwards [continuous_norm.continuousAt.eventually (eventually_gt_nhds hz)] with w hw
        rw [hr w hw]
    have n1 : (5 : ℝ) < ‖(10 : ℂ)‖ := by norm_num
    have n2 : (5 : ℝ) < ‖(20 : ℂ)‖ := by norm_num
    have e1 : (20 : ℂ) - 10 = 10 := by norm_num
    have h2 := h.2 20 10 0 (mem_univ _) (mem_univ _) (mem_univ _) (by rw [e1]; exact hreg _ n1)
      (by rw [sub_zero]; exact hreg _ n2) (by rw [sub_zero]; exact hreg _ n1)
    simp only [e1, sub_zero, hr _ n1, hr _ n2] at h2
    exact sum_commutators_e_tmul_f_ne_zero h2

/-- Each of the three differences has to lie in the set: the map that is `h ⊗ h` of `sl₂` on the
unit disc and `e ⊗ h` outside is a solution on the disc. -/
theorem isSolution_disc :
    IsDifferenceYangBaxterSolution (fun z : ℂ => if ‖z‖ < 1 then
      Sl2Chevalley.h ℂ ⊗ₜ[ℂ] Sl2Chevalley.h ℂ else Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.h ℂ)
      (Metric.ball 0 1) := by
  have h1 : ∀ z ∈ Metric.ball (0 : ℂ) 1, (if ‖z‖ < 1 then
      Sl2Chevalley.h ℂ ⊗ₜ[ℂ] Sl2Chevalley.h ℂ else Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.h ℂ) =
        Sl2Chevalley.h ℂ ⊗ₜ[ℂ] Sl2Chevalley.h ℂ := fun z hz => if_pos (by simpa using hz)
  refine ⟨fun φ u hu => (MeromorphicAt.const (φ (Sl2Chevalley.h ℂ ⊗ₜ[ℂ] Sl2Chevalley.h ℂ)) u).congr
    ?_, fun u₁ u₂ u₃ h12 h13 h23 _ _ _ => ?_⟩
  · filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hu)] with z hz
    rw [h1 z hz]
  · simp only [h1 _ h12, h1 _ h13, h1 _ h23]
    exact (isSolution_const (r := Sl2Chevalley.h ℂ ⊗ₜ[ℂ] Sl2Chevalley.h ℂ)
      (by simp [IsClassicalYangBaxter, classicalYangBaxter, LieModule.toModuleHom_apply]) univ).2
      u₁ u₂ u₃ (mem_univ _) (mem_univ _) (mem_univ _) (fun _ => analyticAt_const)
      (fun _ => analyticAt_const) fun _ => analyticAt_const

end Solutions

section Nondegenerate

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The linear map of a tensor: `φ ↦ φ a • b` for `a ⊗ b`. -/
theorem tensorHom_tmul (a b : g) (φ : Dual ℂ g) :
    dualTensorHom ℂ (Dual ℂ g) g ((Dual.eval ℂ g).rTensor g (a ⊗ₜ[ℂ] b)) φ = φ a • b := by
  simp

/-- For a basis `b`, the constant `∑ b i ⊗ b i` is nondegenerate, and so is its multiple
`u⁻¹ • ∑ b i ⊗ b i`. -/
theorem isNondegenerateOn_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ g) :
    IsNondegenerateOn (fun _ => ∑ i, b i ⊗ₜ[ℂ] b i) univ ∧
      IsNondegenerateOn (fun z : ℂ => z⁻¹ • ∑ i, b i ⊗ₜ[ℂ] b i) univ := by
  classical
  let T := dualTensorHom ℂ (Dual ℂ g) g ((Dual.eval ℂ g).rTensor g (∑ i, b i ⊗ₜ[ℂ] b i))
  have hT : ∀ φ, T φ = ∑ i, φ (b i) • b i := fun φ => by simp [T, map_sum]
  have hbij : Function.Bijective T := by
    refine ⟨fun φ ψ h => b.ext fun i => ?_, fun x => ⟨∑ i, b.repr x i • b.coord i, ?_⟩⟩
    · simpa [hT, Finsupp.single_apply] using congrArg (fun v => b.repr v i) h
    · simp only [hT]
      conv_rhs => rw [← b.sum_repr x]
      simp [Finsupp.single_apply]
  refine ⟨⟨1, mem_univ _, fun _ => analyticAt_const, hbij⟩,
    ⟨1, mem_univ _, isRegularAt_smul (analyticAt_id.inv one_ne_zero) _, ?_⟩⟩
  simpa [T] using hbij

/-- A rank one constant of `sl₂` is degenerate. -/
theorem not_isNondegenerateOn_rank_one (U : Set ℂ) :
    ¬IsNondegenerateOn (fun _ => Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ) U := by
  rintro ⟨u, -, -, hbij⟩
  let φ : Dual ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
    Matrix.entryLinearMap ℂ ℂ (1 : Fin 2) (0 : Fin 2) ∘ₗ
      (SpecialLinear.sl (Fin 2) ℂ).incl.toLinearMap
  have h1 : φ (Sl2Chevalley.e ℂ) = 0 := by
    simp [φ, Sl2Chevalley.e, SpecialLinear.val_single]
  have h2 : φ = 0 := hbij.1 (by rw [tensorHom_tmul, h1, zero_smul, map_zero])
  have h3 : φ (Sl2Chevalley.f ℂ) = 1 := by
    simp [φ, Sl2Chevalley.f, SpecialLinear.val_single]
  simp [h2] at h3

/-- A full rank value at a point that is not regular does not count, and on a smaller set only
its points count. -/
theorem not_isNondegenerateOn_changed_at_point [Nontrivial g] (t : g ⊗[ℂ] g) :
    ¬IsNondegenerateOn (fun z : ℂ => if z = 0 then t else 0) univ ∧
      ¬IsNondegenerateOn (fun _ : ℂ => t) ∅ := by
  refine ⟨?_, fun ⟨u, hu, _⟩ => hu⟩
  rintro ⟨u, -, hreg, hbij⟩
  have h0 : ∀ w : g ⊗[ℂ] g, w = 0 → ¬Function.Bijective
      (dualTensorHom ℂ (Dual ℂ g) g ((Dual.eval ℂ g).rTensor g w)) := by
    intro w hw hb
    obtain ⟨x, hx⟩ := exists_ne (0 : g)
    obtain ⟨φ, hφ⟩ := hb.2 x
    simp [hw] at hφ
    exact hx hφ.symm
  by_cases hu : u = 0
  · subst hu
    by_cases ht : t = 0
    · exact h0 _ (by simp [ht]) hbij
    · exact (changed_at_point ht).2.2 hreg
  · exact h0 _ (by simp [hu]) hbij

end Nondegenerate

section Trigonometric

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The poles of `(exp u - 1)⁻¹ • t` are the multiples of `2 π i`. -/
theorem isTrigonometric_exp {t : V} (ht : t ≠ 0) :
    IsTrigonometric fun z : ℂ => (Complex.exp z - 1)⁻¹ • t := by
  have hm : ∀ u : ℂ, MeromorphicAt (fun z : ℂ => (Complex.exp z - 1)⁻¹) u := fun u =>
    (analyticAt_cexp.sub analyticAt_const).meromorphicAt.inv
  refine ⟨isMeromorphicMapOn_smul (fun u _ => hm u) t, 2 * Real.pi * Complex.I, by simp, ?_⟩
  ext u
  rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun hu => ?_, ?_⟩
  · have h1 : Complex.exp u = 1 := by
      by_contra h
      exact notMem_poleSet_of_isRegularAt
        (isRegularAt_smul ((analyticAt_cexp.sub analyticAt_const).inv (sub_ne_zero.2 h)) t) hu
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    exact ⟨n, by simp [hn]⟩
  · rintro ⟨n, rfl⟩
    have he : Complex.exp (n • (2 * Real.pi * Complex.I)) = 1 :=
      Complex.exp_eq_one_iff.2 ⟨n, by simp⟩
    have hd : HasDerivAt (fun z : ℂ => Complex.exp z - 1) 1 (n • (2 * Real.pi * Complex.I)) := by
      simpa [he] using (Complex.hasDerivAt_exp (n • (2 * Real.pi * Complex.I))).sub_const 1
    refine mem_poleSet_smul (hm _) ?_ ht
    rw [← tendsto_cobounded_iff_meromorphicOrderAt_neg (hm _)]
    refine Filter.tendsto_inv₀_nhdsNE_zero.comp ?_
    have h0 := hd.eventually_ne (c := 0) one_ne_zero
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h0⟩
    have h1 := hd.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {n • (2 * Real.pi * Complex.I)}ᶜ))
    simpa [he] using h1

/-- A simple zero of the denominator is a pole of the inverse times a nonzero vector. -/
theorem mem_poleSet_inv_of_hasDerivAt {h : ℂ → ℂ} {u c : ℂ} (hm : MeromorphicAt h u)
    (hd : HasDerivAt h c u) (hc : c ≠ 0) (h0 : h u = 0) {t : V} (ht : t ≠ 0) :
    u ∈ poleSet fun z => (h z)⁻¹ • t := by
  refine mem_poleSet_smul hm.fun_inv ?_ ht
  rw [← tendsto_cobounded_iff_meromorphicOrderAt_neg hm.fun_inv]
  refine Filter.tendsto_inv₀_nhdsNE_zero.comp
    (tendsto_nhdsWithin_iff.2 ⟨?_, hd.eventually_ne (c := 0) hc⟩)
  simpa [h0] using hd.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {u}ᶜ))

/-- Every nonzero number generates the poles of a trigonometric map: those of
`(exp (c u) - 1)⁻¹ • t` are the multiples of `2 π i / c`, so the cotangent has a real period. -/
theorem isTrigonometric_exp_mul {t : V} (ht : t ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    IsTrigonometric fun z : ℂ => (Complex.exp (c * z) - 1)⁻¹ • t := by
  have ha (u : ℂ) : AnalyticAt ℂ (fun z : ℂ => Complex.exp (c * z) - 1) u := by fun_prop
  refine ⟨isMeromorphicMapOn_smul (fun u _ => (ha u).meromorphicAt.inv) t,
    2 * Real.pi * Complex.I / c, div_ne_zero Complex.two_pi_I_ne_zero hc, ?_⟩
  ext u
  rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun hu => ?_, ?_⟩
  · have h1 : Complex.exp (c * u) = 1 := by
      by_contra h
      exact notMem_poleSet_of_isRegularAt (isRegularAt_smul ((ha u).inv (sub_ne_zero.2 h)) t) hu
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    exact ⟨n, by rw [zsmul_eq_mul, ← mul_div_assoc, ← hn, mul_div_cancel_left₀ u hc]⟩
  · rintro ⟨n, rfl⟩
    have he : Complex.exp (c * (n • (2 * Real.pi * Complex.I / c))) = 1 :=
      Complex.exp_eq_one_iff.2 ⟨n, by rw [zsmul_eq_mul, mul_left_comm, mul_div_cancel₀ _ hc]⟩
    refine mem_poleSet_inv_of_hasDerivAt (ha _).meromorphicAt
      (((hasDerivAt_id _).const_mul c).cexp.sub_const 1) ?_ (sub_eq_zero.2 he) ht
    simpa [he] using hc

/-- The poles of `((exp z - 1) (z - 1))⁻¹ • t` hold `2 π i ℤ` and also `1`, so they form no cyclic
group. -/
theorem not_isTrigonometric_extra_pole {t : V} (ht : t ≠ 0) :
    ¬IsTrigonometric fun z : ℂ => ((Complex.exp z - 1) * (z - 1))⁻¹ • t := by
  rintro ⟨-, p, -, hp⟩
  have hm : ∀ u : ℂ, MeromorphicAt (fun z : ℂ => (Complex.exp z - 1) * (z - 1)) u := fun u =>
    ((analyticAt_cexp.sub analyticAt_const).mul (analyticAt_id.sub analyticAt_const)).meromorphicAt
  have hd : ∀ u : ℂ, HasDerivAt (fun z : ℂ => (Complex.exp z - 1) * (z - 1))
      (Complex.exp u * (u - 1) + (Complex.exp u - 1) * 1) u := fun u =>
    ((Complex.hasDerivAt_exp u).sub_const 1).mul ((hasDerivAt_id u).sub_const 1)
  have he : Complex.exp (2 * Real.pi * Complex.I) = 1 := Complex.exp_two_pi_mul_I
  have hπ : (2 * Real.pi * Complex.I : ℂ) - 1 ≠ 0 := fun h => by
    simpa using congrArg Complex.re h
  have h1 : (1 : ℂ) ∈ AddSubgroup.zmultiples p := by
    rw [← SetLike.mem_coe, ← hp]
    refine mem_poleSet_inv_of_hasDerivAt (hm 1) (hd 1) ?_ (by simp) ht
    simp only [sub_self, mul_zero, zero_add, mul_one]
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (sub_eq_zero.1 h)
    simpa using congrArg Complex.re hn
  have h2 : (2 * Real.pi * Complex.I : ℂ) ∈ AddSubgroup.zmultiples p := by
    rw [← SetLike.mem_coe, ← hp]
    exact mem_poleSet_inv_of_hasDerivAt (hm _) (hd _) (by simpa [he] using hπ) (by simp [he]) ht
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 h1
  obtain ⟨m, hm'⟩ := AddSubgroup.mem_zmultiples_iff.1 h2
  rw [zsmul_eq_mul] at hn hm'
  have hr : (m : ℂ) = (2 * Real.pi * Complex.I) * n := by
    rw [← hm', mul_assoc, mul_comm p, hn, mul_one]
  have hn0 : (n : ℝ) ≠ 0 := fun h => by
    rw [show n = 0 by exact_mod_cast h] at hn
    simp at hn
  have := congrArg Complex.im hr
  simp [Real.pi_ne_zero, hn0] at this

/-- The poles of `((exp z - 1)⁻¹, conj z)` are the multiples of `2 π i` as well, but the map is not
meromorphic. -/
theorem not_isTrigonometric_conj :
    ¬IsTrigonometric fun z : ℂ => ((Complex.exp z - 1)⁻¹, (starRingEnd ℂ) z) := fun h =>
  not_isMeromorphicMapOn_conj (one_ne_zero (α := ℂ)) fun φ u hu => by
    simpa using h.1 (φ ∘ₗ LinearMap.snd ℂ ℂ ℂ) u hu

/-- Neither a regular map nor Yang's `u⁻¹ • t` is trigonometric. -/
theorem not_isTrigonometric {t : V} (ht : t ≠ 0) :
    ¬IsTrigonometric (fun _ : ℂ => t) ∧ ¬IsTrigonometric fun z : ℂ => z⁻¹ • t := by
  refine ⟨fun ⟨_, p, _, hp⟩ => ?_, fun ⟨_, p, hp0, hp⟩ => ?_⟩
  · have h0 : (0 : ℂ) ∈ poleSet fun _ : ℂ => t := hp ▸ zero_mem (AddSubgroup.zmultiples p)
    rw [(poleSet_const t).2] at h0
    exact h0
  · have h1 : p ∈ poleSet fun z : ℂ => z⁻¹ • t := hp ▸ AddSubgroup.mem_zmultiples p
    rw [(poleSet_inv_smul ht).1] at h1
    exact hp0 h1

end Trigonometric

/-- For nondegenerate solutions the criterion by poles gives periodicity: the generator of the
group of poles of a trigonometric solution is a period up to an automorphism, and so is every
pole. -/
theorem trigonometric_quasiPeriodic {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] {r : ℂ → g ⊗[ℂ] g}
    (hr : IsDifferenceYangBaxterSolution r Set.univ) (hnd : IsNondegenerateOn r Set.univ)
    (ht : IsTrigonometric r) :
    ∃ p : ℂ, p ≠ 0 ∧ ∀ n : ℤ, ∃ A : g ≃ₗ⁅ℂ⁆ g,
      (fun u => r (u + n • p)) =ᶠ[Filter.codiscrete ℂ]
        fun u => LinearMap.rTensor g (A : g →ₗ[ℂ] g) (r u) := by
  obtain ⟨p, -, hp, hpole, -⟩ := ht.exists_translate hr hnd
  refine ⟨p, hp, fun n => (mem_poleSet_iff_exists_translate hr hnd).1 ?_⟩
  rw [hpole]
  exact AddSubgroup.zsmul_mem_zmultiples p n

section RecoversSource

attribute [local instance] basisNormedAddCommGroup basisNormedSpace

/-- For nondegenerate solutions the criterion by poles gives back the description by rational
functions of an exponential: up to a gauge `c (σ exp (u ad a) ⊗ σ)` and a change of scale, a
trigonometric solution is a rational function of `exp (k u)`. -/
theorem trigonometric_rational_exp {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] {r : ℂ → g ⊗[ℂ] g}
    (hr : IsDifferenceYangBaxterSolution r Set.univ) (hnd : IsNondegenerateOn r Set.univ)
    (ht : IsTrigonometric r) :
    ∃ (k c lam : ℂ) (σ : g ≃ₗ⁅ℂ⁆ g) (a : g) (f : ℂ → g ⊗[ℂ] g),
      k ≠ 0 ∧ c ≠ 0 ∧ lam ≠ 0 ∧ IsRationalMap f ∧ (∀ u, IsRegularAt r u → ⁅a, r u⁆ = 0) ∧
      ∀ z, ∀ᶠ u in 𝓝[≠] z, f (Complex.exp (k * u)) = c • TensorProduct.map (σ : g →ₗ[ℂ] g)
        (σ : g →ₗ[ℂ] g) (LinearMap.rTensor g (expAdjoint a u) (r (lam * u))) := by
  obtain ⟨p, -, hp, hpole, -⟩ := ht.exists_translate hr hnd
  obtain ⟨G, hG, hN, hRG⟩ :=
    (isSolutionOn_contractCLM isOpen_univ isPreconnected_univ (Set.mem_univ 0) hr hnd).exists_extension
      isConnected_univ
  refine exists_gauge_of_trichotomy (R := fun u => (contractCLM g).symm (G u)) hp hpole
    (fun φ u _ => ?_) (hRG.mono fun u hu => by simp only [← hu, LinearEquiv.symm_apply_apply]) ?_
  · let L : (g →L[ℂ] g) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap (φ ∘ₗ (contractCLM g).symm.toLinearMap)
    exact ((hG.meromorphic u (Set.mem_univ u)).continuousLinearMap_apply L).congr
      (Eventually.of_forall fun z => by simp [L])
  · rcases hG.quasiPeriods_dichotomy hN with ⟨ω₁, ω₂, hω, hω₁, hω₂⟩ | ⟨ω, hω⟩
    · obtain ⟨A₁, hA₁⟩ := mem_quasiPeriods.1 hω₁
      obtain ⟨A₂, hA₂⟩ := mem_quasiPeriods.1 hω₂
      have key : ∀ {A : g ≃ₗ⁅ℂ⁆ g} {w : ℂ}, (∀ z η, G (z + w) η = A (G z η)) → ∀ u,
          (contractCLM g).symm (G (u + w)) =
            LinearMap.rTensor g (A : g →ₗ[ℂ] g) ((contractCLM g).symm (G u)) :=
        fun {A w} hA u => (contractCLM g).injective (ContinuousLinearMap.ext fun η => by
          rw [LinearEquiv.apply_symm_apply, hA, contractCLM_apply, killingContract_rTensor,
            LinearMap.comp_apply, ← contractCLM_apply, LinearEquiv.apply_symm_apply]
          rfl)
      exact Or.inl ⟨ω₁, ω₂, A₁, A₂, hω, Eventually.of_forall (key hA₁),
        Eventually.of_forall (key hA₂)⟩
    obtain ⟨k, H, a, hz, -, hHG, ha, hk₀, hk₁⟩ := hG.exists_normalForm_of_cyclic hN hω
    by_cases hk : k = 0
    · obtain ⟨P, hP⟩ := hk₀ hk
      exact Or.inr (Or.inr (hG.exists_isGaugeStep_rational hz hHG ha hk P hP))
    · obtain ⟨n, hn, P, hP⟩ := hk₁ hk
      exact Or.inr (Or.inl (hG.exists_isGaugeStep_exp hz hHG ha hk hn P hP))

end RecoversSource

/-- The identity of the plane has a zero and no pole at the origin. -/
theorem linear_no_pole : (0 : ℂ) ∉ poleSet fun z : ℂ => z :=
  notMem_poleSet_of_isRegularAt fun φ => φ.toContinuousLinearMap.analyticAt 0

/-- The constant `1` is regular at the origin. -/
theorem one_regular : IsRegularAt (fun _ : ℂ => (1 : ℂ)) 0 := fun _ => analyticAt_const

section Sl2

open SpecialLinear Sl2Chevalley BelavinDrinfeld.TrigonometricSanity

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Yang's solution `t / u` for the Casimir tensor `t` of `sl₂`. -/
theorem isSolution_yang_sl2 :
    IsDifferenceYangBaxterSolution
      (fun z : ℂ => z⁻¹ • casimirTensor (Sl2Chevalley.traceForm ℂ))
      univ :=
  isSolution_inv_smul
    (fun x => lie_casimirTensor_of_lieInvariant _ (Sl2Chevalley.lieInvariant_traceForm ℂ) x)
    (comm_casimirTensor_of_isSymm _ (Sl2Chevalley.isSymm_traceForm ℂ))

set_option maxHeartbeats 800000 in
/-- The trigonometric r-matrix of Belavin and Drinfeld on `sl₂`, written out, is a nondegenerate
trigonometric solution. -/
theorem isTrigonometric_rMatrix_sl2 :
    let r : ℂ → g₂ ⊗[ℂ] g₂ := fun u =>
      (4⁻¹ : ℂ) • (Sl2Chevalley.h ℂ ⊗ₜ[ℂ] Sl2Chevalley.h ℂ) +
        (Complex.exp u - 1)⁻¹ • ((2⁻¹ : ℂ) • (Sl2Chevalley.h ℂ ⊗ₜ[ℂ] Sl2Chevalley.h ℂ) +
          Complex.exp (u / 2) • (Sl2Chevalley.e ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ +
            Sl2Chevalley.f ℂ ⊗ₜ[ℂ] Sl2Chevalley.e ℂ)) +
        (Complex.exp (-(u / 2)) - Complex.exp (u / 2)) •
          (Sl2Chevalley.f ℂ ⊗ₜ[ℂ] Sl2Chevalley.f ℂ)
    IsDifferenceYangBaxterSolution r univ ∧ IsNondegenerateOn r univ ∧ IsTrigonometric r := by
  intro r
  have h : r = BelavinDrinfeld.trigonometricRMatrix triple rootVector isom cartanPart :=
    funext fun u => (trigonometricRMatrix_value u).symm
  rw [h]
  exact trigonometricRMatrix_isSolution_sl2

end Sl2

end LieAlgebra.SpectralSanity

end
