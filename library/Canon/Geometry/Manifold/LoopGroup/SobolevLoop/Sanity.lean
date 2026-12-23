/-
Tests of the Sobolev loops.
-/
import Canon.Geometry.Manifold.LoopGroup.SobolevLoop
import Canon.Geometry.Manifold.LoopGroup
import Canon.Geometry.Manifold.LoopGroup.BanachLie
import Canon.Lemmas.FurtherTheory.BanachLoopGroup.BasedLoops
import Canon.Lemmas.Geometry.Manifold.LoopGroup.IntrinsicAction
import Canon.Geometry.Manifold.LieGroup.WessZuminoForm
import Canon.Lemmas.Analysis.SobolevCircle.Mean
import Canon.Lemmas.Analysis.SobolevCircle.ValuedConst
import Canon.Lemmas.Geometry.Manifold.LoopGroup.OneParameter
import Canon.Lemmas.Geometry.Manifold.LoopGroup.HolonomyEquivariance
import Canon.Lemmas.Analysis.SobolevCircle.Sharpness
import Canon.Lemmas.Geometry.Manifold.LoopGroup.ModelLoops
import Canon.Lemmas.Geometry.Manifold.LoopGroup.VelocityCurve
import Canon.Lemmas.Geometry.Manifold.LieGroup.HomBracket
import Canon.Lemmas.Geometry.Manifold.LieGroup.UnitQuaternionWessZumino
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests of the Sobolev loops

Loops in the circle group: the winding loop belongs to every class, is based and is not constant;
composition takes values pointwise, and its composite with the real part is the cosine.  The loop
group is the semidirect product of the based loops, a Banach Lie group themselves, and `G`, whose
Lie algebra enters as the constant functions. The based loops act freely on the connections, with
the holonomy as quotient map, and evaluation sends the loops that fix a connection bijectively to
the centraliser of its holonomy. Loops in the line: for `1/2 < s < t` some loop of class `H^s` is
not of class `H^t`, and some continuous loop is not of class `H^s`. The constant connection `v dt`
has holonomy `exp (t v)`, connections are derivatives of the loop algebra plus constants, and pair
with it without null vectors; the loop algebra has the pointwise bracket, which the velocity carries
to the bracket of the loop group, so that for the model space of `G` it is the Lie algebra of the
loop group, and which is not zero for `SU(2)`. Connections carry the gauge action, on `ξ ds` the
holonomy is `exp (s ξ)`, and a point mass is a connection only below `s = 1/2`; the loop algebra is
the space of loops of class `H^s` in a vector space.
-/

namespace LieGroup.SobolevLoop.Tests

open SobolevCircle Function
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

/-- The model space of the circle group. -/
abbrev Model : Type := EuclideanSpace ℝ (Fin 1)

instance : Fact ((1 : ℝ) / 2 < 1) := ⟨by norm_num⟩

/-- The loops `x ↦ exp (2π i x)` of every class. -/
theorem exists_winding (s : ℝ) :
    ∃ γ : SobolevLoop Model Circle s, ∀ x, γ x = AddCircle.toCircle x :=
  ⟨⟨⟨AddCircle.toCircle, AddCircle.continuous_toCircle⟩, energy_comp_toCircle_ne_top s⟩,
    fun _ => rfl⟩

/-- The winding loop is based and is not the unit. -/
theorem winding_mem_basedSubgroup (γ : SobolevLoop Model Circle (1 : ℝ))
    (hγ : ∀ x, γ x = AddCircle.toCircle x) :
    γ ∈ basedSubgroup Model Circle (1 : ℝ) ∧ γ ≠ 1 := by
  refine ⟨?_, ?_⟩
  · show γ 0 = 1
    rw [hγ, AddCircle.toCircle_zero]
  · intro h
    have := congrArg (fun δ => ((δ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) : Circle) : ℂ)) h
    norm_num [hγ, coe_toCircle_half] at this

/-- The constant loop `-1` is not based. -/
theorem const_notMem_basedSubgroup (δ : SobolevLoop Model Circle (1 : ℝ))
    (hδ : ∀ x, (δ x : ℂ) = -1) : δ ∉ basedSubgroup Model Circle (1 : ℝ) := fun h => by
  have := hδ 0
  rw [show δ 0 = 1 from h] at this
  norm_num at this

/-- The constant loop `-1` exists. -/
theorem exists_const : ∃ δ : SobolevLoop Model Circle (1 : ℝ), ∀ x, (δ x : ℂ) = -1 :=
  ⟨⟨ContinuousMap.const _ (-1), energy_const_ne_top _⟩, fun _ => by
    show (((-1 : Circle)) : ℂ) = -1
    rw [show ((-1 : Circle) : ℂ) = -((1 : Circle) : ℂ) from rfl, Circle.coe_one]⟩

/-- Evaluation of the winding loop at `0` and at a half. -/
theorem evalHom_winding (γ : SobolevLoop Model Circle (1 : ℝ))
    (hγ : ∀ x, γ x = AddCircle.toCircle x) :
    evalHom (0 : AddCircle (1 : ℝ)) γ = 1 ∧
      ((evalHom ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) γ : Circle) : ℂ) = -1 :=
  ⟨(hγ 0).trans AddCircle.toCircle_zero, by rw [evalHom_apply, hγ, coe_toCircle_half]⟩

/-- Evaluation of the winding loop at a quarter is `i`, not `-i`. -/
theorem evalHom_winding_quarter (γ : SobolevLoop Model Circle (1 : ℝ))
    (hγ : ∀ x, γ x = AddCircle.toCircle x) :
    ((evalHom ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) γ : Circle) : ℂ) = Complex.I := by
  rw [evalHom_apply, hγ, coe_toCircle_quarter]

/-- The product of loops is pointwise. -/
theorem exists_mul_half : ∃ γ : SobolevLoop Model Circle (1 : ℝ),
    ((γ * γ) ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = 1 ∧
      (γ⁻¹ ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) : ℂ) = -Complex.I := by
  obtain ⟨γ, hγ⟩ := exists_winding 1
  refine ⟨γ, ?_, ?_⟩
  · rw [mul_apply, Circle.coe_mul, hγ, coe_toCircle_half]; norm_num
  · rw [inv_apply, hγ, AddCircle.toCircle_apply_mk, ← Circle.exp_neg, Circle.coe_exp]
    convert Complex.exp_neg_pi_div_two_mul_I using 2
    push_cast
    ring

/-- The composite of the winding loop with the inclusion in the plane is `i` at a quarter. -/
theorem comp_winding_quarter (γ : SobolevLoop Model Circle (1 : ℝ))
    (hγ : ∀ x, γ x = AddCircle.toCircle x) :
    ∃ hf : ContMDiff 𝓘(ℝ, Model) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ),
    Vec.vals (T := 1) (by norm_num : (1 : ℝ) / 2 < 1) (γ.comp (fun z : Circle => (z : ℂ)) hf)
      ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) = Complex.I := by
  refine ⟨contMDiff_coe_sphere, ?_⟩
  refine (vals_comp _ γ _ _ _).trans ?_
  rw [hγ, coe_toCircle_quarter]

/-- The composite of the winding loop with the real part is the cosine: its coefficient is one half
in degrees `1` and `-1` and zero in all others. -/
theorem coeff_comp_winding_re {s : ℝ} (γ : SobolevLoop Model Circle s)
    (hγ : ∀ x, γ x = AddCircle.toCircle x) :
    ∃ hf : ContMDiff 𝓘(ℝ, Model) 𝓘(ℝ, ℝ) ∞ fun z : Circle => (z : ℂ).re, ∀ i n,
      Space.coeff (γ.comp (fun z : Circle => (z : ℂ).re) hf i) n =
        if n = 1 ∨ n = -1 then (Vec.coordEquiv ℝ (1 / 2) i : ℂ) else 0 := by
  have hf : ContMDiff 𝓘(ℝ, Model) 𝓘(ℝ, ℝ) ∞ fun z : Circle => (z : ℂ).re :=
    Complex.reCLM.contMDiff.comp contMDiff_coe_sphere
  refine ⟨hf, fun i n => ?_⟩
  have hx : ∀ x : AddCircle (1 : ℝ), ((Vec.coordEquiv ℝ (γ x : ℂ).re i : ℝ) : ℂ) =
      (Vec.coordEquiv ℝ (1 / 2) i : ℂ) * (fourier 1 x + fourier (-1) x) := fun x => by
    have h1 : Vec.coordEquiv ℝ (γ x : ℂ).re i =
        2 * (γ x : ℂ).re * Vec.coordEquiv ℝ (1 / 2) i := by
      rw [← smul_eq_mul (2 * (γ x : ℂ).re), ← Pi.smul_apply, ← map_smul, smul_eq_mul,
        mul_one_div, mul_div_cancel_left₀ _ two_ne_zero]
    rw [h1, fourier_neg, fourier_one, ← hγ, Complex.add_conj]
    push_cast
    ring
  have hint (m : ℤ) : MeasureTheory.Integrable (fourier m : AddCircle (1 : ℝ) → ℂ)
      AddCircle.haarAddCircle :=
    (fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine (show Space.coeff _ n = fourierCoeff (fun x =>
    ((Vec.coordEquiv ℝ (γ x : ℂ).re i : ℝ) : ℂ)) n by simp [comp, Space.ofFun]).trans ?_
  rw [funext hx, fourierCoeff.const_mul]
  refine (congrArg _ (congrFun (fourierCoeff.add (hint 1) (hint (-1))) n)).trans ?_
  rw [Pi.add_apply, fourierCoeff_fourier, fourierCoeff_fourier]
  by_cases h1 : n = 1
  · simp [h1]
  · by_cases h2 : n = -1
    · simp [h2]
    · simp [h1, h2]

/-- Evaluations at different points are different homomorphisms. -/
theorem evalHom_eq_iff (x y : AddCircle (1 : ℝ)) :
    (evalHom x : SobolevLoop Model Circle (1 : ℝ) →* Circle) = evalHom y ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨γ, hγ⟩ := exists_winding 1
  have h' := DFunLike.congr_fun h γ
  rw [evalHom_apply, evalHom_apply, hγ, hγ] at h'
  exact AddCircle.injective_toCircle one_ne_zero h'

/-- Every function of class `H^s` is a loop in the line of that class. -/
theorem exists_loop_of_space {s : ℝ} (hs : 1 / 2 < s) (a : Space s) :
    ∃ γ : SobolevLoop ℝ ℝ s, ∀ x, γ x = Space.toFun hs a x :=
  ⟨⟨Space.toFun hs a, fun f hf => energy_comp_toFun_ne_top hs a f hf.contDiff⟩, fun _ => rfl⟩

/-- For `1/2 < s < t` some loop in the line of class `H^s` is not of class `H^t`. -/
theorem exists_loop_not_mem {s t : ℝ} (hs : 1 / 2 < s) (h : s < t) :
    ∃ γ : SobolevLoop ℝ ℝ s, ¬∃ δ : SobolevLoop ℝ ℝ t, ∀ x, δ x = γ x := by
  obtain ⟨a, ha⟩ := Space.exists_energy_toFun_eq_top (T := 1) hs h
  refine ⟨⟨Space.toFun hs a, fun f hf => energy_comp_toFun_ne_top hs a f hf.contDiff⟩, ?_⟩
  rintro ⟨δ, hδ⟩
  refine δ.2 id contMDiff_id (Eq.trans ?_ ha)
  exact congrArg _ (funext fun x => congrArg _ (hδ x))

/-- A smooth map takes loops of a class to loops of that class and of every lower one. -/
theorem exists_loop_map {E F G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [ChartedSpace F H] {φ : G → H} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ φ)
    {s t : ℝ} (h : s ≤ t) (γ : SobolevLoop E G t) : ∃ δ : SobolevLoop F H s, ∀ x, δ x = φ (γ x) :=
  ⟨⟨⟨fun x => φ (γ x), hφ.continuous.comp γ.1.continuous⟩, fun f hf =>
    ne_top_of_le_ne_top (γ.2 (f ∘ φ) (hf.comp hφ)) (energy_mono h _)⟩, fun _ => rfl⟩

/-- Every smooth loop is of every class. -/
theorem exists_loop_of_contMDiff {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [ChartedSpace E G] (s : ℝ) {c : ℝ → G}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c) (hp : Periodic c 1) :
    ∃ γ : SobolevLoop E G s, ∀ t : ℝ, γ (t : AddCircle (1 : ℝ)) = c t :=
  exists_apply_eq hc hp

/-- Some continuous loop in the line is not of class `H^s`. -/
theorem exists_continuous_not_mem {s : ℝ} (hs : 1 / 2 < s) :
    ∃ u : C(AddCircle (1 : ℝ), ℝ), ¬∃ δ : SobolevLoop ℝ ℝ s, ∀ x, δ x = u x := by
  obtain ⟨t, ht, hts⟩ := exists_between hs
  obtain ⟨γ, hγ⟩ := exists_loop_not_mem ht hts
  exact ⟨γ.1, hγ⟩

/-- Elements of the loop algebra have finite energy of order `s`, and of no higher order in
general. -/
theorem loopAlgebra_order (s : ℝ) :
    (∀ (ξ : LoopAlgebra ℝ s) (i : Fin (Module.finrank ℝ ℝ)),
      ∑' n, ENNReal.ofReal (weight s n) * ‖LoopAlgebra.coeff ξ i n‖ₑ ^ 2 ≠ ⊤) ∧
    ∀ t, s < t → ∃ (ξ : LoopAlgebra ℝ s) (i : Fin (Module.finrank ℝ ℝ)),
      ∑' n, ENNReal.ofReal (weight t n) * ‖LoopAlgebra.coeff ξ i n‖ₑ ^ 2 = ⊤ := by
  refine ⟨fun ξ i => ?_, fun t ht => ?_⟩
  · simp only [LoopAlgebra.coeff, Space.tsum_weight_mul_enorm_sq_coeff]
    exact ENNReal.pow_ne_top enorm_ne_top
  · obtain ⟨a, ha⟩ := Space.exists_tsum_weight_eq_top ht
    exact ⟨fun _ => a, ⟨0, by simp⟩, ha⟩

/-- Connections have finite energy of order `s - 1`, in general of no higher order: for `s < 1`
they need not be square integrable. -/
theorem loopConnection_order (s : ℝ) :
    (∀ (A : LoopConnection ℝ s) (i : Fin (Module.finrank ℝ ℝ)),
      ∑' n, ENNReal.ofReal (weight (s - 1) n) * ‖LoopConnection.coeff A i n‖ₑ ^ 2 ≠ ⊤) ∧
    ∀ t, s - 1 < t → ∃ (A : LoopConnection ℝ s) (i : Fin (Module.finrank ℝ ℝ)),
      ∑' n, ENNReal.ofReal (weight t n) * ‖LoopConnection.coeff A i n‖ₑ ^ 2 = ⊤ := by
  refine ⟨fun A i => ?_, fun t ht => ?_⟩
  · simp only [LoopConnection.coeff, Space.tsum_weight_mul_enorm_sq_coeff]
    exact ENNReal.pow_ne_top enorm_ne_top
  · obtain ⟨a, ha⟩ := Space.exists_tsum_weight_eq_top ht
    exact ⟨fun _ => a, ⟨0, by simp⟩, ha⟩

/-- Elements of the loop algebra are real: the coefficient of degree `-n` is the conjugate of
that of degree `n`. -/
theorem loopAlgebra_conj_coeff (s : ℝ) (ξ : LoopAlgebra ℝ s)
    (i : Fin (Module.finrank ℝ ℝ)) (n : ℤ) :
    starRingEnd ℂ (LoopAlgebra.coeff ξ i n) = LoopAlgebra.coeff ξ i (-n) :=
  Space.conj_coeff (ξ i) n

/-- Every family of finite energy of order `s` with the symmetry of a real function is the family
of coefficients of an element of the loop algebra of the line. -/
theorem loopAlgebra_exists_coeff (s : ℝ) (c : ℤ → ℂ) (hc : ∀ n, starRingEnd ℂ (c n) = c (-n))
    (hfin : ∑' n, ENNReal.ofReal (weight s n) * ‖c n‖ₑ ^ 2 ≠ ⊤) :
    ∃ ξ : LoopAlgebra ℝ s, ∀ i n, LoopAlgebra.coeff ξ i n = c n :=
  ⟨fun _ => Space.ofCoeff c hc hfin, fun _ n => Space.coeff_ofCoeff c hc hfin n⟩

/-- The coefficients of a composite are the plain Fourier coefficients of its coordinates. -/
theorem coeff_comp {E G V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
    [ChartedSpace E G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {s : ℝ}
    (γ : SobolevLoop E G s) (f : G → V) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f)
    (i : Fin (Module.finrank ℝ V)) (n : ℤ) :
    Space.coeff (γ.comp f hf i) n =
      fourierCoeff (fun x => ((Vec.coordEquiv V (f (γ x)) i : ℝ) : ℂ)) n := by
  simp [comp, Space.ofFun]

/-- Composition commutes with linear maps of the values, whatever the bases. -/
theorem map_comp_eq {E G V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace G]
    [ChartedSpace E G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {s : ℝ} (hs : 1 / 2 < s)
    (γ : SobolevLoop E G s) (f : G → V) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f) (A : V →L[ℝ] W) :
    Vec.map A (γ.comp f hf) = γ.comp (A ∘ f) (A.contMDiff.comp hf) :=
  Vec.ext_vals (T := (1 : ℝ)) hs fun x => by simp

/-- The values of the loop algebra fill the Lie algebra. -/
theorem loopAlgebra_vals_surjective {s : ℝ} (hs : 1 / 2 < s) (v : ℂ) :
    ∃ ξ : LoopAlgebra ℂ s, ∀ x : AddCircle (1 : ℝ), Vec.vals hs ξ x = v :=
  ⟨fun i => Space.constCLM (1 : ℝ) s (Vec.coordEquiv ℂ v i), fun x =>
    (Vec.coordEquiv ℂ).injective (funext fun i => by
      rw [Vec.coord_vals, Space.toFun_constCLM])⟩

/-- The loop algebra of a group of dimension zero is zero. -/
theorem loopAlgebra_subsingleton (s : ℝ) (ξ η : LoopAlgebra (Fin 0 → ℝ) s) : ξ = η :=
  funext fun i => absurd i.2 (by simp)

/-- A group of dimension zero has one connection. -/
theorem loopConnection_subsingleton (s : ℝ) (A B : LoopConnection (Fin 0 → ℝ) s) : A = B :=
  funext fun i => absurd i.2 (by simp)

section Connection

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For every `v` there is the constant connection `v dt`: its coefficient of degree zero is `v`
and the others vanish. -/
theorem exists_constant_connection (s : ℝ) (v : E) :
    ∃ A : LoopConnection E s, ∀ i n,
      LoopConnection.coeff A i n = if n = 0 then (Vec.coordEquiv E v i : ℂ) else 0 :=
  ⟨Vec.const (1 : ℝ) v, fun i n => by
    simp [LoopConnection.coeff, Vec.const, Space.coeff_constCLM]⟩

/-- The holonomy of the constant connection `v dt` is the one-parameter subgroup `exp (t v)`. -/
theorem holonomy_constant_connection {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] {s : ℝ} [Fact (1 / 2 < s)] {c : ℝ → G}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c) (h : ∀ t u, c (t + u) = c t * c u) {v : E}
    (hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = v) (t : ℝ) :
    (loopHolonomy (Vec.const (1 : ℝ) v : LoopConnection E s) t : G) = c t :=
  (existsUnique_isHolonomy (s := s)).choose_spec.1.apply_const hc h hv t

/-- Every connection is, in one way, the derivative of an element of the loop algebra with
prescribed value at `0` minus a constant connection. -/
theorem existsUnique_deriv_sub_const {s : ℝ} (hs : 1 / 2 < s) (A : LoopConnection E s) (w : E) :
    ∃! p : LoopAlgebra E s × E,
      Vec.deriv (1 : ℝ) p.1 - Vec.const (1 : ℝ) p.2 = A ∧
        Vec.vals hs p.1 (0 : AddCircle (1 : ℝ)) = w := by
  obtain ⟨J, hJ⟩ := Vec.exists_derivEquiv (T := (1 : ℝ)) (V := E) hs
  refine ⟨J.symm (A, w), ?_, fun p hp => ?_⟩
  · have := (hJ (J.symm (A, w))).symm.trans (J.apply_symm_apply (A, w))
    exact Prod.mk.inj this
  · rw [← J.symm_apply_apply p, hJ, hp.1, hp.2]

/-- A pairing of values without null vectors gives a pairing of connections with the loop
algebra that is the integral of the product on functions and kills no connection but zero. -/
theorem exists_pairing {s : ℝ} (hs : 1 / 2 < s) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ w, (∀ v, B v w = 0) → w = 0) :
    ∃ P : LoopAlgebra E s →L[ℝ] LoopConnection E s →L[ℝ] ℝ,
      (∀ a ξ : LoopAlgebra E s, P ξ (Vec.incl (sub_le_self s zero_le_one) a) =
        ∫ t in (0 : ℝ)..1, B (Vec.vals hs ξ (t : AddCircle (1 : ℝ)))
          (Vec.vals hs a (t : AddCircle (1 : ℝ)))) ∧
      ∀ A : LoopConnection E s, (∀ ξ, P ξ A = 0) → A = 0 := by
  refine ⟨(ContinuousLinearMap.compL ℝ _ _ _ Vec.mean).comp
    (Vec.bilin B hs (LoopGauge.abs_sub_one_le hs)), fun a ξ => ?_, fun A hA => ?_⟩
  · show Vec.mean (Vec.bilin B hs (LoopGauge.abs_sub_one_le hs) ξ _) = _
    rw [← Vec.incl_bilin B hs (LoopGauge.abs_sub_one_le hs) (LoopGauge.abs_self_le hs),
      Vec.mean_incl, Vec.mean_bilin_eq_integral (1 : ℝ) _ hs hs]
    simp
  · exact Vec.eq_zero_of_forall_mean_bilin B hs _ hB A hA

end Connection

section Bracket

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- A smooth Lie group is smooth enough to have a Lie algebra. -/
local instance : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

/-- **The Lie algebra of the loop group is the loop algebra with its pointwise bracket**: the
velocity carries the bracket of left invariant vector fields on the loop group to that bracket. -/
theorem velocity_lie (X Y : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s)) :
    velocity (E := E) (G := G) ⁅X, Y⁆ =
      ((LoopAlgebra E s).str G).1.bracket (velocity (E := E) (G := G) X)
        (velocity (E := E) (G := G) Y) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => ?_
  have hv := fun Z => (existsUnique_velocity (E := E) (G := G) (s := s)).choose_spec.1 Z x
  refine (hv _).trans ((GroupLieAlgebra.mfderiv_map_lie (evalHom (E := E) (G := G) x)
    (contMDiff_evalHom x) X Y).trans ?_)
  refine Eq.symm ((Vec.vals_bilin _ hs.out _ hs.out _ _ x).trans ?_)
  exact congrArg₂ (fun a b => LieGroup.lieBracketCLM 𝓘(ℝ, E) G a b) (hv X) (hv Y)

omit [CompactSpace G] [T2Space G] in
/-- On constant functions the bracket of the loop algebra is that of the Lie algebra. -/
theorem bracket_const (a b : GroupLieAlgebra 𝓘(ℝ, E) G) :
    ((LoopAlgebra E s).str G).1.bracket (Vec.const (1 : ℝ) (show E from a))
      (Vec.const (1 : ℝ) (show E from b)) =
        Vec.const (1 : ℝ) (show E from (⁅a, b⁆ : GroupLieAlgebra 𝓘(ℝ, E) G)) := by
  refine Vec.ext_vals (T := (1 : ℝ)) hs.out fun x => ?_
  refine (Vec.vals_bilin _ hs.out _ hs.out _ _ x).trans ?_
  rw [Vec.vals_const, Vec.vals_const, Vec.vals_const]
  rfl

omit [CompactSpace G] [T2Space G] in
/-- The bracket of the loop algebra is pointwise: its value at a point is the Lie bracket of the
values. -/
theorem vals_bracket (ξ η : LoopAlgebra E s) (x : AddCircle (1 : ℝ)) :
    Vec.vals hs.out (((LoopAlgebra E s).str G).1.bracket ξ η) x =
      (show E from (⁅(show GroupLieAlgebra 𝓘(ℝ, E) G from Vec.vals hs.out ξ x),
        (show GroupLieAlgebra 𝓘(ℝ, E) G from Vec.vals hs.out η x)⁆ :
          GroupLieAlgebra 𝓘(ℝ, E) G)) :=
  Vec.vals_bilin _ hs.out _ hs.out ξ η x

omit [CompactSpace G] [T2Space G] in
/-- The bracket of the loop algebra is alternating and has the Jacobi identity. -/
theorem bracket_self_and_jacobi (ξ η ζ : LoopAlgebra E s) :
    letI := ((LoopAlgebra E s).str G).1
    ⁅ξ, ξ⁆ = 0 ∧ ⁅ξ, ⁅η, ζ⁆⁆ = ⁅⁅ξ, η⁆, ζ⁆ + ⁅η, ⁅ξ, ζ⁆⁆ :=
  letI := ((LoopAlgebra E s).str G).1
  ⟨lie_self ξ, leibniz_lie ξ η ζ⟩

/-- **The loop algebra of a Lie group is the Lie algebra of its loop group**: with `E` the model
space of `G` and the structure that the loop algebra holds for `G`, an isomorphism of real Lie
algebras sends a tangent vector at the unit loop to the function of its velocities at the points of
the circle. -/
theorem exists_lieAlgebraEquiv :
    letI := ((LoopAlgebra E s).str G).1
    letI := ((LoopAlgebra E s).str G).2
    ∃ e : GroupLieAlgebra 𝓘(ℝ, LoopAlgebra E s) (SobolevLoop E G s) ≃ₗ⁅ℝ⁆ LoopAlgebra E s,
      ∀ X (x : AddCircle (1 : ℝ)), Vec.vals hs.out (e X) x =
        mfderiv 𝓘(ℝ, LoopAlgebra E s) 𝓘(ℝ, E) (evalHom (E := E) (G := G) x) 1 X := by
  let := ((LoopAlgebra E s).str G).1
  let := ((LoopAlgebra E s).str G).2
  exact ⟨{ LinearEquiv.ofBijective (velocity (E := E) (G := G) (s := s)).toLinearMap
      bijective_velocity with map_lie' := fun {X Y} => velocity_lie X Y },
    (existsUnique_velocity (E := E) (G := G) (s := s)).choose_spec.1⟩

/-- The constant functions are the Lie algebra of the constant loops: these are a smooth copy of `G`
in the loop group, and the velocity of the tangent vector `v` is the constant function `v`. -/
theorem constLoop_velocity :
    ∃ c : G →* SobolevLoop E G s, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, LoopAlgebra E s) ∞ c ∧ (∀ k x, c k x = k) ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) (1 : G), velocity (E := E) (G := G)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, LoopAlgebra E s) c 1 v) = Vec.const (1 : ℝ) (show E from v) :=
  SobolevLoop.exists_constLoop_velocity

/-- Evaluation is onto `G`, and every loop is, uniquely, a based loop times a constant: the loop
group is the semidirect product of the based loops and `G`. -/
theorem existsUnique_based_mul_const (γ : SobolevLoop E G s) :
    (∀ g : G, ∀ x, ∃ δ : SobolevLoop E G s, evalHom x δ = g) ∧
    ∃! g : G, ∃ δ ∈ basedSubgroup E G s, ∀ x, γ x = δ x * g := by
  refine ⟨fun g x => ⟨⟨ContinuousMap.const _ g, energy_const_ne_top g⟩, rfl⟩, γ 0, ?_, ?_⟩
  · let c : SobolevLoop E G s := ⟨ContinuousMap.const _ (γ 0), energy_const_ne_top _⟩
    have hc : ∀ x, c x = γ 0 := fun _ => rfl
    refine ⟨γ * c⁻¹, ?_, fun x => ?_⟩
    · show (γ * c⁻¹) 0 = 1
      rw [mul_apply, inv_apply, hc, mul_inv_cancel]
    · rw [mul_apply, inv_apply, hc, inv_mul_cancel_right]
  · rintro g ⟨δ, hδ, h⟩
    rw [h 0, show δ 0 = 1 from hδ, _root_.one_mul]

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one
  Quaternion.lieGroup_infty_unitSphere Quaternion.lieGroup_three_unitSphere

open scoped Quaternion in
/-- The bracket of the loop algebra of `SU(2)` is not zero. -/
theorem exists_bracket_ne_zero :
    ∃ ξ η : LoopAlgebra (EuclideanSpace ℝ (Fin 3)) (1 : ℝ),
      ((LoopAlgebra _ _).str (Metric.sphere (0 : ℍ[ℝ]) 1)).1.bracket ξ η ≠ 0 := by
  by_contra h
  push Not at h
  refine Quaternion.isSimple_groupLieAlgebra.non_abelian ⟨fun a b => ?_⟩
  have hc (v : EuclideanSpace ℝ (Fin 3)) : Vec.vals (T := (1 : ℝ))
      (by norm_num : (1 : ℝ) / 2 < 1) (Vec.const (1 : ℝ) v) 0 = v :=
    Vec.vals_const (T := (1 : ℝ)) _ v 0
  have h' := vals_bracket (G := Metric.sphere (0 : ℍ[ℝ]) 1) (s := (1 : ℝ))
    (Vec.const (1 : ℝ) (show EuclideanSpace ℝ (Fin 3) from a))
    (Vec.const (1 : ℝ) (show EuclideanSpace ℝ (Fin 3) from b)) 0
  rw [h, map_zero (Vec.vals _), ContinuousMap.zero_apply] at h'
  exact (h'.trans (congrArg₂ (fun u v : GroupLieAlgebra (𝓡 3) (Metric.sphere (0 : ℍ[ℝ]) 1) =>
    ⁅u, v⁆) (hc a) (hc b))).symm

end Bracket

section Connections

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- The gauge action is a left action on all connections of the class, also on distributions. -/
theorem loopConnection_gaugeAction (γ δ : SobolevLoop E G s) (A : LoopConnection E s) :
    gaugeAction (1 : SobolevLoop E G s) A = A ∧
      gaugeAction (γ * δ) A = gaugeAction γ (gaugeAction δ A) ∧
      gaugeAction γ⁻¹ (gaugeAction γ A) = A :=
  ⟨gaugeAction_one A, gaugeAction_mul γ δ
    A, by rw [← gaugeAction_mul, inv_mul_cancel, gaugeAction_one]⟩

/-- The holonomy of every connection at every time intertwines the gauge action with translation
by the values of the loop at `0` and at that time. -/
theorem loopConnection_holonomy_gaugeAction (γ : SobolevLoop E G s) (A : LoopConnection E s)
    (t : ℝ) : loopHolonomy (gaugeAction γ A) t =
      γ (0 : AddCircle (1 : ℝ)) * loopHolonomy A t * (γ (t : AddCircle (1 : ℝ)))⁻¹ :=
  loopHolonomy_gaugeAction_apply γ A t

/-- On `ξ ds` the holonomy is the exponential: the connection with the coefficients of the
constant velocity `v` of a one-parameter subgroup has that subgroup as holonomy. -/
theorem loopConnection_holonomy_exp {c : ℝ → G} (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ c)
    (h : ∀ t u, c (t + u) = c t * c u) {v : E}
    (hv : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = v) (A : LoopConnection E s)
    (hA : ∀ i n, LoopConnection.coeff A i n = if n = 0 then (Vec.coordEquiv E v i : ℂ) else 0)
    (t : ℝ) : (loopHolonomy A t : G) = c t := by
  have : A = Vec.const (1 : ℝ) v := funext fun i => Space.coeff_injective (funext fun n =>
    (hA i n).trans (by simp [Vec.const, Space.coeff_constCLM]))
  subst this
  exact holonomy_constant_connection hc h hv t

/-- Composition with some smooth map of `G` to a vector space determines every loop. -/
theorem exists_injective_comp : ∃ (n : ℕ) (f : G → Fin n → ℝ)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin n → ℝ) ∞ f),
      Injective fun γ : SobolevLoop E G s => γ.comp f hf := by
  obtain ⟨c⟩ := nonempty_ambientCoordinates 𝓘(ℝ, E) G
  refine ⟨c.n, c.e, c.contMDiff_e, fun γ δ h => SobolevLoop.ext fun x =>
    c.isClosedEmbedding_e.injective ?_⟩
  rw [← vals_comp hs.out γ c.e c.contMDiff_e, ← vals_comp hs.out δ c.e c.contMDiff_e]
  exact congrArg (fun a => Vec.vals hs.out a x) h

/-- The based loops act freely on connections, and the quotient map is the holonomy: two connections
have the same holonomy exactly if a based loop takes one to the other. -/
theorem basedSubgroup_orbits (A B : LoopConnection E s) :
    (∀ γ ∈ basedSubgroup E G s, gaugeAction γ A = A → γ = 1) ∧
      ((loopHolonomy A 1 : G) = loopHolonomy B 1 ↔
        ∃ γ ∈ basedSubgroup E G s, gaugeAction γ A = B) :=
  ⟨fun _ hγ => eq_one_of_gaugeAction_eq hγ, loopHolonomy_eq_iff A B⟩

/-- Evaluation at `0` is a bijection from the loops that fix a connection to the elements of `G`
that commute with its holonomy. -/
theorem evalHom_stabilizer (A : LoopConnection E s) :
    Set.BijOn (evalHom (E := E) (G := G) (0 : AddCircle (1 : ℝ)))
      {γ : SobolevLoop E G s | gaugeAction γ A = A}
      {g | g * loopHolonomy A 1 = loopHolonomy A 1 * g} := by
  have hol (γ : SobolevLoop E G s) : loopHolonomy (gaugeAction γ A) 1 =
      γ 0 * loopHolonomy A 1 * (γ 0)⁻¹ := by
    rw [loopHolonomy_gaugeAction_apply, AddCircle.coe_period]
  refine ⟨fun γ hγ => ?_, fun γ hγ δ hδ h => ?_, fun g hg => ?_⟩
  · have h := hol γ
    rw [show gaugeAction γ A = A from hγ] at h
    exact (eq_mul_inv_iff_mul_eq.1 h).symm
  · have hγ' : gaugeAction γ⁻¹ A = A := by
      conv_lhs => rw [← show gaugeAction γ A = A from hγ]
      rw [← gaugeAction_mul, inv_mul_cancel, gaugeAction_one]
    refine inv_mul_eq_one.1 (eq_one_of_gaugeAction_eq (a := A) ?_ ?_)
    · show γ⁻¹ 0 * δ 0 = 1
      rw [inv_apply, show γ 0 = δ 0 from h, inv_mul_cancel]
    · rw [gaugeAction_mul, show gaugeAction δ A = A from hδ, hγ']
  · let c : SobolevLoop E G s := ⟨ContinuousMap.const _ g, energy_const_ne_top g⟩
    have hc : c 0 = g := rfl
    obtain ⟨γ, hγ, h⟩ := (loopHolonomy_eq_iff (gaugeAction c A) A).1 (by
      rw [hol, hc, show g * loopHolonomy A 1 = loopHolonomy A 1 * g from hg, mul_inv_cancel_right])
    refine ⟨γ * c, ?_, ?_⟩
    · show gaugeAction (γ * c) A = A
      rw [gaugeAction_mul, h]
    · show γ 0 * c 0 = g
      rw [show γ 0 = 1 from hγ, hc, _root_.one_mul]

/-- The loop group is the semidirect product of the based loops, a normal subgroup, and of the
constant loops, which are a copy of `G`. -/
theorem exists_isComplement_basedSubgroup :
    ∃ c : G →* SobolevLoop E G s, (∀ g x, c g x = g) ∧ (basedSubgroup E G s).Normal ∧
      (basedSubgroup E G s).IsComplement' c.range := by
  let c : G →* SobolevLoop E G s :=
    { toFun := fun g => ⟨ContinuousMap.const _ g, energy_const_ne_top g⟩
      map_one' := SobolevLoop.ext fun _ => rfl
      map_mul' := fun _ _ => SobolevLoop.ext fun _ => rfl }
  have hc : ∀ g x, c g x = g := fun _ _ => rfl
  refine ⟨c, hc, MonoidHom.normal_ker _, Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_⟩
  · refine Subgroup.disjoint_def.2 ?_
    rintro _ h ⟨g, rfl⟩
    rw [← hc g 0, show c g 0 = 1 from h, map_one]
  · refine Set.eq_univ_of_forall fun γ => ⟨γ * (c (γ 0))⁻¹, ?_, c (γ 0), ⟨_, rfl⟩,
      inv_mul_cancel_right _ _⟩
    show (γ * (c (γ 0))⁻¹) 0 = 1
    rw [mul_apply, inv_apply, hc, mul_inv_cancel]

/-- The based loops, with the topology of the loop group, are a Banach Lie group: near the unit they
are the functions of class `H^s` that vanish at `0`, a space isomorphic to the loop algebra. -/
theorem exists_lieGroup_basedSubgroup :
    ∃ _ : ChartedSpace (LoopAlgebra E s) (basedSubgroup E G s),
      LieGroup 𝓘(ℝ, LoopAlgebra E s) ∞ (basedSubgroup E G s) :=
  FurtherTheory.LoopGroup.exists_lieGroup_basedSubgroup

end Connections

/-- A family of finite energy of order `s - 1` with the symmetry of a real function is the family
of coefficients of a connection on the line bundle, and of one only. -/
theorem loopConnection_existsUnique_coeff (s : ℝ) (c : ℤ → ℂ)
    (hc : ∀ n, starRingEnd ℂ (c n) = c (-n))
    (hfin : ∑' n, ENNReal.ofReal (weight (s - 1) n) * ‖c n‖ₑ ^ 2 ≠ ⊤) :
    ∃! A : LoopConnection ℝ s, ∀ i n, LoopConnection.coeff A i n = c n :=
  ⟨fun _ => Space.ofCoeff c hc hfin, fun _ n => Space.coeff_ofCoeff c hc hfin n, fun _ hA =>
    funext fun i => Space.coeff_injective (funext fun n =>
      (hA i n).trans (Space.coeff_ofCoeff c hc hfin n).symm)⟩

/-- Connections are real: the coefficient of degree `-n` is the conjugate of that of degree `n`. -/
theorem loopConnection_conj_coeff (s : ℝ) (A : LoopConnection ℝ s)
    (i : Fin (Module.finrank ℝ ℝ)) (n : ℤ) :
    starRingEnd ℂ (LoopConnection.coeff A i n) = LoopConnection.coeff A i (-n) :=
  Space.conj_coeff (A i) n

/-- The point mass is a connection exactly below `s = 1/2`: never for a loop group. -/
theorem loopConnection_pointMass_iff (s : ℝ) :
    (∃ A : LoopConnection ℝ s, ∀ i n, LoopConnection.coeff A i n = 1) ↔ s < 1 / 2 := by
  constructor
  · rintro ⟨A, hA⟩
    by_contra h
    push Not at h
    have hfin := (loopConnection_order s).1 A ⟨0, by simp⟩
    simp only [hA, enorm_one, one_pow, mul_one] at hfin
    refine hfin (top_le_iff.1 ?_)
    rw [← tsum_weight_neg_half_eq_top]
    exact ENNReal.tsum_le_tsum fun n =>
      ENNReal.ofReal_le_ofReal (weight_mono (by linarith) n)
  · intro h
    refine (loopConnection_existsUnique_coeff s (fun _ => 1) (fun _ => map_one _) ?_).exists
    simp only [enorm_one, one_pow, mul_one]
    have := tsum_weight_neg_ne_top (show 1 / 2 < 1 - s by linarith)
    rwa [neg_sub] at this

/-- Differentiation takes the loop algebra to connections, multiplying the coefficient of degree
`n` by `2 π i n`. -/
theorem loopConnection_deriv_coeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : ℝ} (ξ : LoopAlgebra E s) :
    ∃ A : LoopConnection E s, ∀ i n,
      LoopConnection.coeff A i n = 2 * Real.pi * Complex.I * n * LoopAlgebra.coeff ξ i n :=
  ⟨Vec.deriv (1 : ℝ) ξ, fun i n => by simp [LoopConnection.coeff, LoopAlgebra.coeff]⟩

/-- For `s > 1/2` the coefficients of an element of the loop algebra are the Fourier coefficients of
the coordinates of its values. -/
theorem loopAlgebra_coeff_eq_fourierCoeff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : ℝ} (hs : 1 / 2 < s) (ξ : LoopAlgebra E s)
    (i : Fin (Module.finrank ℝ E)) (n : ℤ) : LoopAlgebra.coeff ξ i n =
      fourierCoeff (fun x : AddCircle (1 : ℝ) =>
        ((Vec.coordEquiv E (Vec.vals hs ξ x) i : ℝ) : ℂ)) n := by
  simp only [Vec.coord_vals, Space.ofReal_toFun]
  exact (Space.fourierCoeff_toComplexFun (T := 1) hs (ξ i) n).symm

/-- The connection that is the derivative of an element of the loop algebra has `2 π i n` times its
coefficient in degree `n`. -/
theorem loopConnection_coeff_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : ℝ} (ξ : LoopAlgebra E s) (i : Fin (Module.finrank ℝ E)) (n : ℤ) :
    LoopConnection.coeff (s := s) (Vec.deriv (1 : ℝ) ξ) i n =
      2 * Real.pi * Complex.I * n * LoopAlgebra.coeff ξ i n := by
  simp [LoopConnection.coeff, LoopAlgebra.coeff]

section CircleConnections

variable {s : ℝ} [hs : Fact (1 / 2 < s)]

/-- For the circle group the constant connections have the holonomy `exp (i a t)`. -/
theorem loopConnection_circle_holonomy (a : ℝ) :
    ∃ A : LoopConnection Model s, (∀ i n, LoopConnection.coeff A i n = if n = 0 then
      (Vec.coordEquiv Model (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t => Circle.exp (a * t)) 0 (1 : ℝ)) i : ℂ)
        else 0) ∧ ∀ t : ℝ, (loopHolonomy A t : Circle) = Circle.exp (a * t) := by
  obtain ⟨A, hA⟩ := exists_constant_connection s
    (show Model from mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t => Circle.exp (a * t)) 0 (1 : ℝ))
  exact ⟨A, hA, loopConnection_holonomy_exp
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff)
    (fun t u => by simp [mul_add, Circle.exp_add]) rfl A hA⟩

/-- The winding loop moves the trivial connection to the constant one whose holonomy is the
inverse winding. -/
theorem loopConnection_winding_gauge :
    ∃ γ : SobolevLoop Model Circle s, (∀ x, γ x = AddCircle.toCircle x) ∧
      ∀ t : ℝ, (loopHolonomy (gaugeAction γ (0 : LoopConnection Model s)) t : Circle) =
        Circle.exp (-(2 * Real.pi) * t) := by
  obtain ⟨γ, hγ⟩ := exists_winding s
  refine ⟨γ, hγ, fun t => ?_⟩
  have h0 : (loopHolonomy (0 : LoopConnection Model s) t : Circle) = 1 := by
    obtain ⟨A, hA, hh⟩ := loopConnection_circle_holonomy (s := s) 0
    have hv : (show Model from
        mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t => Circle.exp (0 * t)) 0 (1 : ℝ)) = 0 := by
      rw [show (fun t : ℝ => Circle.exp (0 * t)) = fun _ => (1 : Circle) from
        funext fun t => by rw [zero_mul, Circle.exp_zero]]
      exact DFunLike.congr_fun (mfderiv_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 1) (c := (1 : Circle))
        (x := (0 : ℝ))) (1 : ℝ)
    have : A = 0 := funext fun i => Space.coeff_injective (funext fun n => by
      refine (hA i n).trans ?_
      have hi : Vec.coordEquiv Model (show Model from
          mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t => Circle.exp (0 * t)) 0 (1 : ℝ)) i = 0 := by
        rw [hv, map_zero]; rfl
      simp only [hi]
      simp)
    rw [← this, hh t, zero_mul, Circle.exp_zero]
  rw [loopHolonomy_gaugeAction_apply, h0, hγ, hγ, AddCircle.toCircle_zero, _root_.one_mul,
    _root_.one_mul, AddCircle.toCircle_apply_mk, ← Circle.exp_neg]
  congr 1
  ring

end CircleConnections

/-- The loop algebra is the space of the maps of class `H^s` into `E`, with the loops in the
vector space `E` as its elements: the values give a bijection that takes sums to pointwise sums. -/
theorem loopAlgebra_equiv_loops {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {s : ℝ} (hs : 1 / 2 < s) :
    ∃ e : LoopAlgebra E s ≃ SobolevLoop E E s,
      (∀ ξ x, e ξ x = Vec.vals (T := (1 : ℝ)) hs ξ x) ∧
      ∀ (a : ℝ) ξ η x, e (a • ξ + η) x = a • e ξ x + e η x := by
  have hmem : ∀ ξ : LoopAlgebra E s, ∀ f : E → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f →
      energy s (fun x : AddCircle (1 : ℝ) => ((f (Vec.vals hs ξ x) : ℝ) : ℂ)) ≠ ⊤ :=
    fun ξ f hf => by
    let a := Vec.compMap (T := (1 : ℝ)) hs hf.contDiff ξ
    let j : Fin (Module.finrank ℝ ℝ) := ⟨0, by simp⟩
    let L : ℝ → ℝ := fun y => (Vec.coordEquiv ℝ).symm (fun _ => y)
    have hL : ContDiff ℝ ∞ L :=
      (Vec.coordEquiv ℝ).symm.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)
    have h := energy_comp_toFun_ne_top hs (a j) L hL
    have he : ∀ x : AddCircle (1 : ℝ), L (Space.toFun hs (a j) x) = f (Vec.vals hs ξ x) :=
      fun x => by
      rw [← Vec.vals_compMap (T := (1 : ℝ)) hs hf.contDiff ξ x]
      refine (Vec.coordEquiv ℝ).injective (funext fun i => ?_)
      rw [show L (Space.toFun hs (a j) x) =
        (Vec.coordEquiv ℝ).symm (fun _ => Space.toFun hs (a j) x)
        from rfl, ContinuousLinearEquiv.apply_symm_apply, Vec.coord_vals]
      have : i = j := Fin.ext (by have := i.2; simp [j] at this ⊢; omega)
      rw [this]
    simpa only [he] using h
  refine ⟨{
    toFun := fun ξ => ⟨Vec.vals hs ξ, hmem ξ⟩
    invFun := fun γ => γ.comp id contMDiff_id
    left_inv := fun ξ => Vec.ext_vals (T := (1 : ℝ)) hs fun x => vals_comp hs _ id _ x
    right_inv := fun γ => SobolevLoop.ext fun x => vals_comp hs γ id _ x }, fun _ _ => rfl,
    fun a ξ η x => ?_⟩
  show Vec.vals hs (a • ξ + η) x = a • Vec.vals hs ξ x + Vec.vals hs η x
  simp

section Values

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : ℝ}
  [hs : Fact (1 / 2 < s)]

/-- For `s > 1/2` the loop algebra of `G` is the space of the continuous maps `u` from the circle to
the Lie algebra of `G` for which every coordinate `φ ∘ u` has Fourier coefficients that are square
summable for the weight `(1 + n²)^s`, with the bracket of the values at each point. -/
theorem exists_values_loopAlgebra (G : Type) [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] : ∃ v : LoopAlgebra E s →ₗ[ℝ] C(AddCircle (1 : ℝ), E), Injective v ∧
      (∀ u, (∃ ξ, v ξ = u) ↔ ∀ φ : E →L[ℝ] ℝ, ∑' n : ℤ, ENNReal.ofReal ((1 + (n : ℝ) ^ 2) ^ s) *
        ‖fourierCoeff (fun x => (φ (u x) : ℂ)) n‖ₑ ^ 2 ≠ ⊤) ∧
      ∀ ξ η x, v (((LoopAlgebra E s).str G).1.bracket ξ η) x =
        VectorField.mlieBracket 𝓘(ℝ, E) (mulInvariantVectorField (G := G) (v ξ x))
          (mulInvariantVectorField (v η x)) 1 := by
  obtain ⟨e, he, -⟩ := loopAlgebra_equiv_loops (E := E) hs.out
  refine ⟨(Vec.vals hs.out).toLinearMap, fun ξ η h => Vec.ext_vals hs.out fun x =>
    DFunLike.congr_fun h x, fun u => ⟨?_, fun h => ?_⟩, Vec.vals_bilin _ hs.out _ hs.out⟩
  · rintro ⟨ξ, rfl⟩ φ
    refine ne_of_eq_of_ne (congrArg (energy s) (funext fun x => ?_)) ((e ξ).2 φ φ.contMDiff)
    exact congrArg (fun a => (φ a : ℂ)) (he ξ x).symm
  · let φ (i : Fin (Module.finrank ℝ E)) : E →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (Vec.coordEquiv E).toContinuousLinearMap
    let f (i : Fin (Module.finrank ℝ E)) : C(AddCircle (1 : ℝ), ℝ) :=
      ⟨fun x => φ i (u x), (φ i).continuous.comp u.continuous⟩
    have hf (i : Fin (Module.finrank ℝ E)) : energy s (fun x => (f i x : ℂ)) ≠ ⊤ := h (φ i)
    refine ⟨fun i => Space.ofFun (f i) (hf i), ContinuousMap.ext fun x =>
      (Vec.coordEquiv E).injective (funext fun i => (Vec.coord_vals hs.out _ x i).trans ?_)⟩
    rw [Space.toFun_ofFun]
    rfl

omit [FiniteDimensional ℝ E] in
/-- For `s > 1/2` the composites of the loops in `G` with the smooth functions `f` to a vector space
`V` have the values `f (γ x)`, for an injective linear map from functions of class `H^s` to the
continuous ones, and the coefficients of their coordinates in a basis are Fourier coefficients. -/
theorem exists_values_comp (G V : Type) [TopologicalSpace G] [ChartedSpace E G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ v : LoopAlgebra V s →ₗ[ℝ] C(AddCircle (1 : ℝ), V), Injective v ∧
      ∀ (γ : SobolevLoop E G s) (f : G → V) (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f),
        (∀ x, v (γ.comp f hf) x = f (γ x)) ∧ ∀ i n, LoopAlgebra.coeff (γ.comp f hf) i n =
          fourierCoeff (fun x => ((Module.finBasis ℝ V).repr (f (γ x)) i : ℂ)) n :=
  ⟨(Vec.vals hs.out).toLinearMap, fun _ _ h => Vec.ext_vals hs.out fun x => DFunLike.congr_fun h x,
    fun γ f hf => ⟨vals_comp hs.out γ f hf, coeff_comp γ f hf⟩⟩

end Values

end LieGroup.SobolevLoop.Tests
