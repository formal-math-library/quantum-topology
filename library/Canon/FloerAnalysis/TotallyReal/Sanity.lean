/-
Tests and examples for paths of totally real subspaces, their arguments and their angles.
-/
import Canon.FloerAnalysis.TotallyReal
import Canon.Lemmas.FloerAnalysis.CR.Gauge
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Separation.Lemmas

/-!
# Tests for totally real paths
-/

namespace FloerAnalysis.TotallyRealSanity

open scoped ContDiff Topology
open Filter Set Module

noncomputable section

variable {d : ℕ}

/-- The real line through `e^{iφ}` in `ℂ`. -/
def line (φ : ℝ) : Submodule ℝ (Fin 1 → ℂ) :=
  Submodule.span ℝ (range fun (_ : Fin 1) (_ : Fin 1) => Complex.exp (φ * Complex.I))

/-- The real span of vectors independent over `ℂ` is totally real. -/
theorem isTotallyReal_span {v : Fin d → Fin d → ℂ} (hv : LinearIndependent ℂ v) :
    IsTotallyReal (Submodule.span ℝ (range v)) := by
  have hR : LinearIndependent ℝ v := hv.restrict_scalars (fun a b h => by simpa using h)
  refine ⟨by rw [finrank_span_eq_card hR, Fintype.card_fin], fun x hx hx' => ?_⟩
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx'
  have h0 : ∑ k, (Complex.I * (c k : ℂ) - (c' k : ℂ)) • v k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
    simp only [Complex.coe_smul, hc', sub_self]
  refine Finset.sum_eq_zero fun k _ => ?_
  have := congrArg Complex.im (Fintype.linearIndependent_iff.1 hv _ h0 k)
  simp at this
  simp [this]

/-- A totally real subspace is the real span of a basis of `ℂ^d` over `ℂ`. -/
theorem exists_basis_of_isTotallyReal {F : Submodule ℝ (Fin d → ℂ)} (h : IsTotallyReal F) :
    ∃ e : Basis (Fin d) ℂ (Fin d → ℂ), Submodule.span ℝ (range e) = F := by
  obtain ⟨hd, hI⟩ := h
  let f := Module.finBasisOfFinrankEq ℝ F hd
  let v : Fin d → Fin d → ℂ := fun k => (f k : Fin d → ℂ)
  have hspan : Submodule.span ℝ (range v) = F := by
    have : range v = Subtype.val '' range f := by rw [← range_comp]; rfl
    rw [this, ← Submodule.coe_subtype, Submodule.span_image, f.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hx : ∀ a : Fin d → ℝ, ∑ k, a k • v k ∈ F := fun a =>
      F.sum_mem fun k _ => F.smul_mem _ (f k).2
    have hs : (∑ k, (c k).re • v k) + Complex.I • ∑ k, (c k).im • v k = 0 := by
      rw [← hc, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      conv_rhs => rw [← Complex.re_add_im (c k)]
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, mul_comm Complex.I]
    have hy : ∑ k, (c k).im • v k = 0 := by
      refine hI _ (hx _) ?_
      rw [eq_neg_of_add_eq_zero_right hs]
      exact F.neg_mem (hx _)
    have hre : ∑ k, (c k).re • v k = 0 := by simpa [hy] using hs
    have hf : LinearIndependent ℝ v := by
      simpa [v, Function.comp_def] using
        f.linearIndependent.map' F.subtype (by simp)
    intro k
    exact Complex.ext (Fintype.linearIndependent_iff.1 hf _ hre k)
      (Fintype.linearIndependent_iff.1 hf _ hy k)
  classical
  refine ⟨basisOfPiSpaceOfLinearIndependent hv, ?_⟩
  rwa [coe_basisOfPiSpaceOfLinearIndependent hv]

theorem linearIndependent_line (φ : ℝ) :
    LinearIndependent ℂ (fun (_ : Fin 1) (_ : Fin 1) => Complex.exp (φ * Complex.I)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  have := congrFun hc 0
  fin_cases k
  simpa [Complex.exp_ne_zero] using this

theorem isTotallyReal_line (φ : ℝ) : IsTotallyReal (line φ) :=
  isTotallyReal_span (linearIndependent_line φ)

theorem not_isTotallyReal_top : ¬ IsTotallyReal (⊤ : Submodule ℝ (Fin 1 → ℂ)) := fun h => by
  have := h.2 (fun _ => 1) trivial trivial
  simpa using congrFun this 0

theorem not_isTotallyReal_bot : ¬ IsTotallyReal (⊥ : Submodule ℝ (Fin 1 → ℂ)) := fun h => by
  simpa using h.1

/-- A complex line in `ℂ²` has the dimension of a totally real plane and is not one. -/
theorem not_isTotallyReal_complex_line :
    ¬ IsTotallyReal (Submodule.span ℝ (range ![![1, 0], ![Complex.I, 0]]) :
      Submodule ℝ (Fin 2 → ℂ)) := fun h => by
  have := h.2 ![1, 0] (Submodule.subset_span ⟨0, rfl⟩)
    (Submodule.subset_span ⟨1, by simp [Matrix.smul_cons]⟩)
  simpa using congrFun this 0

/-- A smoothly rotating line is a path of totally real subspaces. -/
theorem isTotallyRealPath_line {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    IsTotallyRealPath fun t => line (ψ t) := by
  refine ⟨fun t => isTotallyReal_line _, fun t _ _ => Complex.exp (ψ t * Complex.I), ?_,
    fun t => rfl⟩
  refine contDiff_pi.2 fun _ => contDiff_pi.2 fun _ => ?_
  exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp hψ).mul contDiff_const)

theorem not_isTotallyRealPath_top :
    ¬ IsTotallyRealPath fun _ : ℝ => (⊤ : Submodule ℝ (Fin 1 → ℂ)) :=
  fun h => not_isTotallyReal_top (h.1 0)

theorem mem_line {φ : ℝ} {x : Fin 1 → ℂ} :
    x ∈ line φ ↔ ∃ a : ℝ, x 0 = a * Complex.exp (φ * Complex.I) := by
  simp only [line, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨c, hc⟩ => ⟨c 0, by simp [← hc]⟩, fun ⟨a, ha⟩ => ⟨fun _ => a, ?_⟩⟩
  funext k
  fin_cases k
  simp [ha]

/-- A path that jumps from `ℝ` to `iℝ` is no smooth path, though each subspace is totally real. -/
theorem not_isTotallyRealPath_jump :
    ¬ IsTotallyRealPath fun t : ℝ => line (if t < 0 then 0 else Real.pi / 2) := by
  rintro ⟨-, e, he, hspan⟩
  have hc : Continuous fun t => (e t 0 0).im :=
    Complex.continuous_im.comp
      ((continuous_apply 0).comp ((continuous_apply 0).comp he.continuous))
  have hm : ∀ t, e t 0 ∈ line (if t < 0 then 0 else Real.pi / 2) := fun t => by
    simp only at hspan
    rw [← hspan t]; exact Submodule.subset_span ⟨0, rfl⟩
  have h0 : (e 0 0 0).im = 0 := by
    have : Tendsto (fun t => (e t 0 0).im) (𝓝[<] 0) (𝓝 (e 0 0 0).im) :=
      hc.continuousAt.continuousWithinAt
    refine tendsto_nhds_unique this (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    obtain ⟨a, ha⟩ := mem_line.1 (hm t)
    simp [ha, ht]
  obtain ⟨a, ha⟩ := mem_line.1 (hm 0)
  have ha0 : a = 0 := by simpa [ha, Complex.exp_im] using h0
  have he0 : e 0 0 = 0 := by funext k; fin_cases k; simp [ha, ha0]
  have hne : (fun _ => Complex.exp ((Real.pi / 2 : ℝ) * Complex.I)) ∈
      Submodule.span ℝ (range (e 0)) := by
    simp only [hspan 0, if_neg (lt_irrefl (0 : ℝ))]
    exact Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hne
  have := congrFun hc 0
  simp [he0, eq_comm] at this

/-- The change of argument does not depend on the frame or on the branch chosen. -/
theorem isArgumentChange_unique {F : ℝ → Submodule ℝ (Fin d → ℂ)} {a a' : ℝ}
    (h : IsArgumentChange F a) (h' : IsArgumentChange F a') : a = a' := by
  obtain ⟨e, φ, -, hφ, hs, b, c, hb, hc, rfl⟩ := h
  obtain ⟨e', φ', -, hφ', hs', b', c', hb', hc', rfl⟩ := h'
  have hsin : ∀ t, Real.sin (φ' t - φ t) = 0 := by
    intro t
    obtain ⟨hspan, r, hr, hdet⟩ := hs t
    obtain ⟨hspan', r', hr', hdet'⟩ := hs' t
    have hmem : ∀ i, e' t i ∈ Submodule.span ℝ (range (e t)) := fun i => by
      rw [hspan, ← hspan']; exact Submodule.subset_span ⟨i, rfl⟩
    choose C hC using fun i => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hmem i)
    let Cm : Matrix (Fin d) (Fin d) ℝ := Matrix.of C
    have hmul : Matrix.of (e' t) = Cm.map (Complex.ofRealHom : ℝ → ℂ) * Matrix.of (e t) := by
      ext i j
      simp [Matrix.mul_apply, Cm, ← hC i]
    have hd : (r' : ℂ) * Complex.exp (φ' t * Complex.I) =
        (Cm.det : ℂ) * ((r : ℂ) * Complex.exp (φ t * Complex.I)) := by
      rw [← hdet', hmul, Matrix.det_mul, hdet]
      congr 1
      exact (Complex.ofRealHom.map_det Cm).symm
    have hq : (r' : ℂ) * Complex.exp (((φ' t - φ t : ℝ) : ℂ) * Complex.I) =
        ((Cm.det * r : ℝ) : ℂ) := by
      push_cast
      rw [sub_mul, Complex.exp_sub, ← mul_div_assoc, hd]
      field_simp [Complex.exp_ne_zero]
    have := congrArg Complex.im hq
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      zero_mul, add_zero, mul_eq_zero, hr'.ne', false_or] using this
  have hsub : range (fun t => φ' t - φ t) ⊆ range fun n : ℤ => (n : ℝ) * Real.pi := by
    rintro _ ⟨t, rfl⟩
    exact Real.sin_eq_zero_iff.1 (hsin t)
  have hconst : ∀ t, φ' t - φ t = φ' 0 - φ 0 := fun t =>
    (Set.Countable.mono hsub (countable_range _)).isTotallyDisconnected _ subset_rfl
      (isPreconnected_range (hφ'.sub hφ)) ⟨t, rfl⟩ ⟨0, rfl⟩
  have hb'' : b' - b = φ' 0 - φ 0 :=
    tendsto_nhds_unique (hb'.sub hb) (tendsto_const_nhds.congr fun t => (hconst t).symm)
  have hc'' : c' - c = φ' 0 - φ 0 :=
    tendsto_nhds_unique (hc'.sub hc) (tendsto_const_nhds.congr fun t => (hconst t).symm)
  linarith

/-- A turn by `k` half turns, which begins and ends at the real line. -/
def turn (k : ℤ) (t : ℝ) : ℝ := k * Real.pi * Real.smoothTransition t

theorem tendsto_turn_atTop (k : ℤ) : Tendsto (turn k) atTop (𝓝 (k * Real.pi)) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    simp [turn, Real.smoothTransition.one_of_one_le ht]

theorem tendsto_turn_atBot (k : ℤ) : Tendsto (turn k) atBot (𝓝 0) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    simp [turn, Real.smoothTransition.zero_of_nonpos ht]

/-- A line turning by `k` half turns changes its argument by `kπ`, with its sign, not modulo `π`. -/
theorem isArgumentChange_turn (k : ℤ) (a : ℝ) :
    IsArgumentChange (fun t => line (turn k t)) a ↔ a = k * Real.pi := by
  have hk : IsArgumentChange (fun t => line (turn k t)) (k * Real.pi) := by
    have hc : Continuous (turn k) :=
      continuous_const.mul Real.smoothTransition.continuous
    refine ⟨fun t _ _ => Complex.exp (turn k t * Complex.I), turn k, ?_, hc,
      fun t => ⟨rfl, 1, one_pos, ?_⟩,
      k * Real.pi, 0, tendsto_turn_atTop k, tendsto_turn_atBot k, (sub_zero _).symm⟩
    · exact continuous_pi fun _ => continuous_pi fun _ =>
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hc).mul continuous_const)
    · simp
  exact ⟨fun h => isArgumentChange_unique h hk, fun h => h ▸ hk⟩

/-- The argument is that of the determinant: two lines turning together give twice the change. -/
theorem isArgumentChange_two (k : ℤ) :
    IsArgumentChange
      (fun t => Submodule.span ℝ (range ![![Complex.exp (turn k t * Complex.I), 0],
        ![0, Complex.exp (turn k t * Complex.I)]])) (2 * k * Real.pi) := by
  have hc : Continuous (turn k) := continuous_const.mul Real.smoothTransition.continuous
  have he : Continuous fun t => Complex.exp (turn k t * Complex.I) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hc).mul continuous_const)
  refine ⟨fun t => ![![Complex.exp (turn k t * Complex.I), 0],
    ![0, Complex.exp (turn k t * Complex.I)]], fun t => turn k t + turn k t, ?_, hc.add hc,
    fun t => ⟨rfl, 1, one_pos, ?_⟩,
    k * Real.pi + k * Real.pi, 0 + 0, (tendsto_turn_atTop k).add (tendsto_turn_atTop k),
    (tendsto_turn_atBot k).add (tendsto_turn_atBot k), by ring⟩
  · exact continuous_pi fun i => continuous_pi fun j => by
      fin_cases i <;> fin_cases j <;> simp [he, continuous_const]
  · simp [Matrix.det_fin_two, add_mul, Complex.exp_add]

theorem line_eq_span_basisFun :
    line 0 = Submodule.span ℝ (range (Pi.basisFun ℂ (Fin 1))) := by
  unfold line
  congr 2
  funext i j
  fin_cases i; fin_cases j
  simp

/-- The lines `ℝ` and `e^{iθ}ℝ` meet at the angle `θ`. -/
theorem hasEndAngles_line {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    HasEndAngles (fun _ => line 0) (fun _ => line θ) atTop fun _ => θ := by
  refine hasEndAngles_iff.2 ⟨fun _ => hθ, Pi.basisFun ℂ (Fin 1), Eventually.of_forall fun _ =>
    ⟨line_eq_span_basisFun, ?_⟩⟩
  simp only [line]
  congr 2
  funext i j
  fin_cases i; fin_cases j
  simp

/-- The angle between `ℝ` and `e^{iθ}ℝ` is no other: not `θ + π`, not `π - θ`. -/
theorem hasEndAngles_line_unique {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) {l : Filter ℝ} [l.NeBot]
    {θ' : Fin 1 → ℝ} (h : HasEndAngles (fun _ => line 0) (fun _ => line θ) l θ') :
    θ' 0 = θ := by
  obtain ⟨hr, e, he⟩ := hasEndAngles_iff.1 h
  obtain ⟨t, h0, h1⟩ := he.exists
  have m0 : e 0 ∈ line 0 := h0 ▸ Submodule.subset_span ⟨0, rfl⟩
  have m1 : Complex.exp (θ' 0 * Complex.I) • e 0 ∈ line θ :=
    h1 ▸ Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨a, ha⟩ := mem_line.1 m0
  obtain ⟨b, hb⟩ := mem_line.1 m1
  have ha' : a ≠ 0 := fun h => e.ne_zero 0 (funext fun k => by fin_cases k; simp [ha, h])
  have hq : (a : ℂ) * Complex.exp (((θ' 0 - θ : ℝ) : ℂ) * Complex.I) = (b : ℂ) := by
    simp only [Pi.smul_apply, smul_eq_mul, ha, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      mul_one] at hb
    push_cast
    rw [sub_mul, Complex.exp_sub, ← mul_div_assoc, div_eq_iff (Complex.exp_ne_zero _),
      mul_comm (a : ℂ), hb]
  have := congrArg Complex.im hq
  have hs : Real.sin (θ' 0 - θ) = 0 := by
    simpa only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im,
      zero_mul, add_zero, mul_eq_zero, ha', false_or] using this
  have := (Real.sin_eq_zero_iff_of_lt_of_lt
    (by linarith [(hr 0).1, hθ.2]) (by linarith [(hr 0).2, hθ.1])).1 hs
  linarith

/-- Equal lines have no angle. -/
theorem not_hasEndAngles_self (θ : Fin 1 → ℝ) :
    ¬ HasEndAngles (fun _ => line 0) (fun _ => line 0) atTop θ := by
  intro h
  obtain ⟨hr, e, he⟩ := hasEndAngles_iff.1 h
  obtain ⟨t, h0, h1⟩ := he.exists
  have m0 : e 0 ∈ line 0 := h0 ▸ Submodule.subset_span ⟨0, rfl⟩
  have m1 : Complex.exp (θ 0 * Complex.I) • e 0 ∈ line 0 :=
    h1 ▸ Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨a, ha⟩ := mem_line.1 m0
  obtain ⟨b, hb⟩ := mem_line.1 m1
  have ha' : a ≠ 0 := fun h => e.ne_zero 0 (funext fun k => by fin_cases k; simp [ha, h])
  have := congrArg Complex.im hb
  simp [ha, Complex.mul_im, Complex.exp_ofReal_mul_I_im] at this
  rcases this with h | h
  · exact (Real.sin_pos_of_pos_of_lt_pi (hr 0).1 (hr 0).2).ne' h
  · exact ha' h

/-- A line that never stops turning has no angle with `ℝ`: the end asks for constancy. -/
theorem not_hasEndAngles_turning (θ : Fin 1 → ℝ) :
    ¬ HasEndAngles (fun _ => line 0) (fun t => line t) atTop θ := by
  intro h
  obtain ⟨-, e, he⟩ := hasEndAngles_iff.1 h
  obtain ⟨R, hR⟩ := eventually_atTop.1 he
  have h : line R = line (R + Real.pi / 2) := by
    rw [(hR R le_rfl).2, (hR (R + Real.pi / 2) (by linarith [Real.pi_pos])).2]
  have hm : (fun _ : Fin 1 => Complex.exp (R * Complex.I)) ∈ line (R + Real.pi / 2) :=
    h ▸ Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨a, ha⟩ := mem_line.1 hm
  push_cast at ha
  rw [add_mul, Complex.exp_add, Complex.exp_pi_div_two_mul_I] at ha
  have h1 : (1 : ℂ) = a * Complex.I := by
    refine mul_left_cancel₀ (Complex.exp_ne_zero (R * Complex.I)) ?_
    rw [mul_one]; linear_combination ha
  simpa using congrArg Complex.re h1

/-- The map `e_k ↦ e^{2iθ_k} e_k`, the product of the conjugations in the two subspaces. -/
def reflectionProduct (e : Basis (Fin d) ℂ (Fin d → ℂ)) (θ : Fin d → ℝ) :
    (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
  e.constr ℂ fun k => Complex.exp ((2 * θ k : ℝ) * Complex.I) • e k

theorem reflectionProduct_mem (e : Basis (Fin d) ℂ (Fin d → ℂ)) (θ : Fin d → ℝ) {v : Fin d → ℂ}
    (hv : v ∈ Submodule.span ℝ (range e)) :
    v + reflectionProduct e θ v ∈
        Submodule.span ℝ (range fun k => Complex.exp (θ k * Complex.I) • e k) ∧
      Complex.I • (v - reflectionProduct e θ v) ∈
        Submodule.span ℝ (range fun k => Complex.exp (θ k * Complex.I) • e k) := by
  obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  simp only [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨⟨fun k => x k * (2 * Real.cos (θ k)), ?_⟩, ⟨fun k => x k * (2 * Real.sin (θ k)), ?_⟩⟩ <;>
  · simp only [map_sum, ← Complex.coe_smul, map_smul, reflectionProduct, Basis.constr_basis,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.smul_sum, smul_smul,
      ← add_smul, ← sub_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    push_cast
    rw [show (2 : ℂ) * θ k * Complex.I = θ k * Complex.I + θ k * Complex.I by ring,
      Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h1 : (Real.cos (θ k) : ℂ) ^ 2 + (Real.sin (θ k) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ k)
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast at h1 ⊢
    grind

/-- The angles at an end, with their multiplicities, depend on the two paths alone. -/
theorem hasEndAngles_multiset_unique {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)} {l : Filter ℝ}
    [l.NeBot] {θ θ' : Fin d → ℝ} (h : HasEndAngles F₀ F₁ l θ) (h' : HasEndAngles F₀ F₁ l θ') :
    Finset.univ.val.map θ = Finset.univ.val.map θ' := by
  classical
  obtain ⟨hr, e, he⟩ := hasEndAngles_iff.1 h
  obtain ⟨hr', e', he'⟩ := hasEndAngles_iff.1 h'
  obtain ⟨t, ⟨h0, h1⟩, h0', h1'⟩ := (he.and he').exists
  have hF : IsTotallyReal (F₁ t) := h1 ▸ isTotallyReal_span
    (e.linearIndependent.units_smul
      fun k => Units.mk0 _ (Complex.exp_ne_zero (θ k * Complex.I)))
  have hMM : reflectionProduct e θ = reflectionProduct e' θ' := by
    refine e'.ext fun k => ?_
    have hk : e' k ∈ F₀ t := h0' ▸ Submodule.subset_span ⟨k, rfl⟩
    obtain ⟨p, q⟩ := reflectionProduct_mem e θ (h0 ▸ hk : e' k ∈ Submodule.span ℝ (range e))
    obtain ⟨p', q'⟩ := reflectionProduct_mem e' θ' (h0' ▸ hk : e' k ∈ Submodule.span ℝ (range e'))
    rw [← h1] at p q
    rw [← h1'] at p' q'
    have hp := (F₁ t).sub_mem p p'
    have hq := (F₁ t).sub_mem q' q
    rw [add_sub_add_left_eq_sub] at hp
    rw [← smul_sub, sub_sub_sub_cancel_left] at hq
    exact sub_eq_zero.1 (hF.2 _ hp hq)
  have hchar : ∀ (b : Basis (Fin d) ℂ (Fin d → ℂ)) (a : Fin d → ℝ),
      (reflectionProduct b a).charpoly.roots =
        Finset.univ.val.map fun k => Complex.exp ((2 * a k : ℝ) * Complex.I) := by
    intro b a
    have hdiag : LinearMap.toMatrix b b (reflectionProduct b a) =
        Matrix.diagonal fun k => Complex.exp ((2 * a k : ℝ) * Complex.I) := by
      ext i j
      rw [LinearMap.toMatrix_apply, reflectionProduct, Basis.constr_basis, map_smul,
        Finsupp.smul_apply, b.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    rw [← LinearMap.charpoly_toMatrix _ b, hdiag, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod,
      ← Function.comp_def (fun z => Polynomial.X - Polynomial.C z), ← Multiset.map_map,
      Polynomial.roots_multiset_prod_X_sub_C]
  have hg : ∀ a : ℝ, a ∈ Ioo 0 Real.pi →
      ((-Complex.exp ((2 * a : ℝ) * Complex.I)).arg + Real.pi) / 2 = a := by
    intro a ha
    have : -Complex.exp ((2 * a : ℝ) * Complex.I) =
        Complex.exp ((2 * a - Real.pi : ℝ) * Complex.I) := by
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]
      ring
    rw [this, Complex.arg_exp_mul_I, toIocMod_eq_self (by positivity) |>.2
      ⟨by linarith [ha.1], by linarith [ha.2]⟩]
    ring
  have := congrArg (fun m => m.map fun z : ℂ => ((-z).arg + Real.pi) / 2)
    ((hchar e θ).symm.trans (hMM ▸ hchar e' θ'))
  simp only [Multiset.map_map, Function.comp_def, fun k => hg _ (hr k), fun k => hg _ (hr' k)]
    at this
  exact this

/-- So the sum of the angles at an end is determined. -/
theorem hasEndAngles_sum_unique {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)} {l : Filter ℝ}
    [l.NeBot] {θ θ' : Fin d → ℝ} (h : HasEndAngles F₀ F₁ l θ) (h' : HasEndAngles F₀ F₁ l θ') :
    ∑ k, θ k = ∑ k, θ' k :=
  congrArg Multiset.sum (hasEndAngles_multiset_unique h h')

theorem linearIndependent_rotated (e : Basis (Fin d) ℂ (Fin d → ℂ)) (θ : Fin d → ℝ) :
    LinearIndependent ℂ fun k => Complex.exp (θ k * Complex.I) • e k :=
  e.linearIndependent.units_smul
    fun k => Units.mk0 _ (Complex.exp_ne_zero (θ k * Complex.I))

/-- At an end both subspaces are totally real and constant, and they meet in zero alone. -/
theorem hasEndAngles_transverse {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)} {l : Filter ℝ}
    {θ : Fin d → ℝ} (h : HasEndAngles F₀ F₁ l θ) :
    ∃ G₀ G₁ : Submodule ℝ (Fin d → ℂ), IsTotallyReal G₀ ∧ IsTotallyReal G₁ ∧ Disjoint G₀ G₁ ∧
      ∀ᶠ t in l, F₀ t = G₀ ∧ F₁ t = G₁ := by
  obtain ⟨hr, e, he⟩ := hasEndAngles_iff.1 h
  refine ⟨_, _, isTotallyReal_span e.linearIndependent,
    isTotallyReal_span (linearIndependent_rotated e θ), ?_, he⟩
  rw [Submodule.disjoint_def]
  intro x hx hx'
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx'
  have h0 : ∑ k, ((c' k : ℂ) * Complex.exp (θ k * Complex.I) - (c k : ℂ)) • e k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, Complex.coe_smul, hc', sub_self]
  have hk : ∀ k, c k = 0 := fun k => by
    have hq := Fintype.linearIndependent_iff.1 e.linearIndependent _ h0 k
    have him := congrArg Complex.im hq
    simp [Complex.exp_im, Complex.exp_re] at him
    rcases him with h | h
    · simpa [h] using hq
    · exact absurd h (Real.sin_pos_of_pos_of_lt_pi (hr k).1 (hr k).2).ne'
  exact Finset.sum_eq_zero fun k _ => by rw [hk k, zero_smul]

/-- A constant path does not change its argument. -/
theorem isArgumentChange_const {F : Submodule ℝ (Fin d → ℂ)} (h : IsTotallyReal F) (a : ℝ) :
    IsArgumentChange (fun _ => F) a ↔ a = 0 := by
  have h0 : IsArgumentChange (fun _ => F) 0 := by
    obtain ⟨e, he⟩ := exists_basis_of_isTotallyReal h
    have hdet : (Matrix.of fun k => e k).det ≠ 0 := by
      rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
        ← Matrix.linearIndependent_rows_iff_isUnit]
      exact e.linearIndependent
    exact ⟨fun _ => e, fun _ => (Matrix.of fun k => e k).det.arg, continuous_const,
      continuous_const, fun _ => ⟨he, ‖(Matrix.of fun k => e k).det‖, norm_pos_iff.2 hdet,
        (Complex.norm_mul_exp_arg_mul_I _).symm⟩,
      _, _, tendsto_const_nhds, tendsto_const_nhds, (sub_self _).symm⟩
  exact ⟨fun h => isArgumentChange_unique h h0, fun h => h ▸ h0⟩

/-- Smooth totally real paths with angles at both ends have changes of argument. -/
theorem exists_isArgumentChange (hd : 1 ≤ d) {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)}
    (h₀ : IsTotallyRealPath F₀) (h₁ : IsTotallyRealPath F₁) {θp θm : Fin d → ℝ}
    (hθp : HasEndAngles F₀ F₁ atTop θp) (hθm : HasEndAngles F₀ F₁ atBot θm) :
    ∃ a₀ a₁, IsArgumentChange F₀ a₀ ∧ IsArgumentChange F₁ a₁ := by
  obtain ⟨a₀, a₁, G, Em, Ep, φm, φp, T, ha₀, ha₁, -⟩ :=
    FloerAnalysis.CR.exists_gauge hd h₀ h₁ hθp hθm
  exact ⟨a₀, a₁, ha₀, ha₁⟩

/-- The line that turns by half turns is a smooth path of totally real lines, and it has the angle
with a fixed line at both ends. -/
theorem turn_data {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (k : ℤ) :
    IsTotallyRealPath (fun t => line (θ + turn k t)) ∧
      HasEndAngles (fun _ => line 0) (fun t => line (θ + turn k t)) atBot fun _ => θ := by
  refine ⟨isTotallyRealPath_line
    (contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)),
    hasEndAngles_iff.2 ⟨fun _ => hθ, Pi.basisFun ℂ (Fin 1), ?_⟩⟩
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  refine ⟨line_eq_span_basisFun, ?_⟩
  simp only [turn, Real.smoothTransition.zero_of_nonpos ht, mul_zero, add_zero, line]
  congr 2
  funext i j
  fin_cases i; fin_cases j
  simp

/-- Two angles at once, in the coordinates of `ℂ²`. -/
theorem hasEndAngles_two {α β : ℝ} (hα : α ∈ Ioo 0 Real.pi) (hβ : β ∈ Ioo 0 Real.pi) :
    HasEndAngles (fun _ => Submodule.span ℝ (range ![![1, 0], ![0, 1]]))
      (fun _ => Submodule.span ℝ (range ![![Complex.exp (α * Complex.I), 0],
        ![0, Complex.exp (β * Complex.I)]])) atTop ![α, β] := by
  refine hasEndAngles_iff.2 ⟨fun k => by fin_cases k <;> assumption, Pi.basisFun ℂ (Fin 2),
    Eventually.of_forall fun _ => ⟨?_, ?_⟩⟩ <;>
  · congr 2
    funext i j
    fin_cases i <;> fin_cases j <;> simp

/-- Two constant paths have the angles of their values at either end. -/
theorem hasEndAngles_const_iff {G₀ G₁ : Submodule ℝ (Fin d → ℂ)} {l : Filter ℝ} [l.NeBot]
    {θ : Fin d → ℝ} :
    HasEndAngles (fun _ => G₀) (fun _ => G₁) l θ ↔ HasAngles G₀ G₁ θ := by
  refine ⟨fun ⟨H₀, H₁, h, he⟩ => ?_, fun h => ⟨G₀, G₁, h, Eventually.of_forall fun _ => ⟨rfl, rfl⟩⟩⟩
  obtain ⟨_, rfl, rfl⟩ := he.exists
  exact h

/-- Two paths on `[0, 1]`, carried to the line by a smooth step, have at the two ends the angles of
their end points.  In this way the source reads on the line its pairs of paths from one pair of
totally real subspaces to another. -/
theorem hasEndAngles_reparametrised_iff (L₀ L₁ : ℝ → Submodule ℝ (Fin d → ℂ)) (θ : Fin d → ℝ) :
    (HasEndAngles (fun t => L₀ (Real.smoothTransition t)) (fun t => L₁ (Real.smoothTransition t))
        atTop θ ↔ HasAngles (L₀ 1) (L₁ 1) θ) ∧
      (HasEndAngles (fun t => L₀ (Real.smoothTransition t)) (fun t => L₁ (Real.smoothTransition t))
        atBot θ ↔ HasAngles (L₀ 0) (L₁ 0) θ) := by
  have key {l : Filter ℝ} [l.NeBot] {a : ℝ} (h : ∀ᶠ t in l, Real.smoothTransition t = a) :
      HasEndAngles (fun t => L₀ (Real.smoothTransition t))
        (fun t => L₁ (Real.smoothTransition t)) l θ ↔ HasAngles (L₀ a) (L₁ a) θ := by
    refine ⟨fun ⟨G₀, G₁, hG, he⟩ => ?_, fun hG => ⟨_, _, hG, h.mono fun t ht => by simp [ht]⟩⟩
    obtain ⟨t, ⟨rfl, rfl⟩, ht⟩ := (he.and h).exists
    simpa only [ht] using hG
  exact ⟨key ((eventually_ge_atTop 1).mono fun t => Real.smoothTransition.one_of_one_le),
    key ((eventually_le_atBot 0).mono fun t => Real.smoothTransition.zero_of_nonpos)⟩

/-- The lines `ℝ` and `e^{iθ}ℝ` make the angle `θ` and no other. -/
theorem hasAngles_line_iff {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (θ' : Fin 1 → ℝ) :
    HasAngles (line 0) (line θ) θ' ↔ θ' = fun _ => θ := by
  refine ⟨fun h => funext fun k => ?_, fun h => h ▸
    hasEndAngles_const_iff.1 (hasEndAngles_line hθ)⟩
  fin_cases k
  exact hasEndAngles_line_unique hθ ((hasEndAngles_const_iff (l := atTop)).2 h)

/-- A line makes no angle with itself. -/
theorem not_hasAngles_self (θ : Fin 1 → ℝ) : ¬ HasAngles (line 0) (line 0) θ := fun h =>
  not_hasEndAngles_self θ (hasEndAngles_const_iff.2 h)

/-- Subspaces with angles are totally real and meet in zero alone. -/
theorem hasAngles_transverse {G₀ G₁ : Submodule ℝ (Fin d → ℂ)} {θ : Fin d → ℝ}
    (h : HasAngles G₀ G₁ θ) : IsTotallyReal G₀ ∧ IsTotallyReal G₁ ∧ Disjoint G₀ G₁ := by
  obtain ⟨H₀, H₁, h0, h1, hd, he⟩ :=
    hasEndAngles_transverse ((hasEndAngles_const_iff (l := atTop)).2 h)
  obtain ⟨_, rfl, rfl⟩ := he.exists
  exact ⟨h0, h1, hd⟩

/-- In dimension one the angles exist exactly for two distinct real lines. -/
theorem exists_hasAngles_line_iff (φ : ℝ) :
    (∃ θ : Fin 1 → ℝ, HasAngles (line 0) (line φ) θ) ↔ line φ ≠ line 0 := by
  refine ⟨fun ⟨θ, h⟩ e => not_hasAngles_self θ (e ▸ h), fun hne => ?_⟩
  set n : ℤ := ⌊φ / Real.pi⌋
  set θ : ℝ := φ - n * Real.pi with hθd
  have hline : line φ = line θ := by
    have hu : Complex.exp ((φ : ℂ) * Complex.I) =
        ((-1 : ℝ) ^ n : ℝ) • Complex.exp ((θ : ℂ) * Complex.I) := by
      conv_lhs => rw [show φ = θ + n * Real.pi by rw [hθd]; ring]
      push_cast
      rw [add_mul, Complex.exp_add, mul_assoc (n : ℂ), Complex.exp_int_mul, Complex.exp_pi_mul_I,
        Complex.real_smul]
      push_cast
      ring
    simp only [line, range_const, hu]
    exact Submodule.span_singleton_smul_eq (zpow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)).isUnit
      (fun _ : Fin 1 => Complex.exp ((θ : ℂ) * Complex.I))
  have h0 : 0 ≤ θ := by
    have := (le_div_iff₀ Real.pi_pos).1 (Int.floor_le (φ / Real.pi))
    linarith
  have h1 : θ < Real.pi := by
    have := (div_lt_iff₀ Real.pi_pos).1 (Int.lt_floor_add_one (φ / Real.pi))
    linarith
  have hθ : θ ∈ Ioo 0 Real.pi :=
    ⟨h0.lt_of_ne fun h => hne (by rw [hline, ← h]), h1⟩
  exact ⟨fun _ => θ, hline ▸ (hasAngles_line_iff hθ _).2 rfl⟩

/-- The real plane spanned by `(1 + i, 0)` and `(1, 1 + i)` in `ℂ²`. -/
def shearedPlane : Submodule ℝ (Fin 2 → ℂ) :=
  Submodule.span ℝ (range ![![1 + Complex.I, 0], ![1, 1 + Complex.I]])

theorem isTotallyReal_shearedPlane : IsTotallyReal shearedPlane := by
  refine isTotallyReal_span (Fintype.linearIndependent_iff.2 fun c hc => ?_)
  have h1 := congrFun hc 1
  have h0 := congrFun hc 0
  have hne : (1 + Complex.I) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  simp [Fin.sum_univ_two, hne] at h0 h1
  simp [h1, hne] at h0
  intro k
  fin_cases k <;> simp [h0, h1]

/-- The plane meets `ℝ²` in zero alone and still has no angles with it, the two planes having no
common basis up to phases: transversality alone does not give angles. -/
theorem not_hasEndAngles_shearedPlane :
    Disjoint (Submodule.span ℝ (range ![![1, 0], ![0, 1]])) shearedPlane ∧
      ∀ θ, ¬ HasEndAngles (fun _ => Submodule.span ℝ (range ![![1, 0], ![0, 1]]))
        (fun _ => shearedPlane) atTop θ := by
  constructor
  · rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx'
    have h1 := congrFun hc 1
    have h0 := congrFun hc 0
    simp [Complex.ext_iff] at h0 h1
    funext k
    fin_cases k <;> simp [Complex.ext_iff] <;> linarith [h0.1, h0.2, h1.1, h1.2]
  rintro θ h
  obtain ⟨hr, e, he⟩ := hasEndAngles_iff.1 h
  obtain ⟨t, h0, h1⟩ := he.exists
  have hz : ∀ k, e k 1 = 0 := by
    intro k
    obtain ⟨r, hrk⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (h0 ▸ Submodule.subset_span ⟨k, rfl⟩ :
        e k ∈ Submodule.span ℝ (range ![![(1 : ℂ), 0], ![0, 1]]))
    obtain ⟨c, hck⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (show Complex.exp (θ k * Complex.I) • e k ∈ shearedPlane from
        h1.ge (Submodule.subset_span ⟨k, rfl⟩))
    rw [← hrk] at hck ⊢
    have q1 := congrFun hck 1
    have q0 := congrFun hck 0
    simp [Complex.ext_iff, Complex.exp_re, Complex.exp_im] at q0 q1 ⊢
    have hs := Real.sin_pos_of_pos_of_lt_pi (hr k).1 (hr k).2
    by_contra h
    have hcs : Real.cos (θ k) = Real.sin (θ k) :=
      mul_right_cancel₀ h (q1.1.symm.trans q1.2)
    rw [hcs] at q0
    have : c 1 = 0 := by linarith [q0.1, q0.2]
    rw [this] at q1
    exact mul_ne_zero hs.ne' h q1.2.symm
  have := congrFun (e.sum_repr ![0, 1]) 1
  simp [hz] at this

/-- Read the other way, from the second path to the first, the angles are the supplements. -/
theorem hasEndAngles_swap {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)} {l : Filter ℝ} {θ : Fin d → ℝ}
    (h : HasEndAngles F₀ F₁ l θ) : HasEndAngles F₁ F₀ l fun k => Real.pi - θ k := by
  obtain ⟨hr, e, he⟩ := hasEndAngles_iff.1 h
  refine hasEndAngles_iff.2 ⟨fun k => ⟨by linarith [(hr k).2], by linarith [(hr k).1]⟩,
    e.unitsSMul fun k => Units.mk0 _ (Complex.exp_ne_zero (θ k * Complex.I)), he.mono fun t ht => ?_⟩
  have hu : (e.unitsSMul fun k => Units.mk0 _ (Complex.exp_ne_zero (θ k * Complex.I)) :
      Fin d → Fin d → ℂ) = fun k => Complex.exp (θ k * Complex.I) • e k :=
    funext fun k => Basis.unitsSMul_apply k
  refine ⟨by rw [ht.2, hu], ?_⟩
  rw [ht.1, show (fun k => Complex.exp (((Real.pi - θ k : ℝ) : ℂ) * Complex.I) •
      (e.unitsSMul fun k => Units.mk0 _ (Complex.exp_ne_zero (θ k * Complex.I))) k) = -e from
    funext fun k => by
      rw [hu, smul_smul, ← Complex.exp_add, Complex.ofReal_sub, sub_mul, sub_add_cancel,
        Complex.exp_pi_mul_I, neg_one_smul, Pi.neg_apply],
    ← neg_range', Submodule.span_neg]

/-- Complex linear automorphisms keep the angles. -/
theorem hasEndAngles_map (L : (Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))
    {F₀ F₁ : ℝ → Submodule ℝ (Fin d → ℂ)} {l : Filter ℝ} {θ : Fin d → ℝ}
    (h : HasEndAngles F₀ F₁ l θ) :
    HasEndAngles (fun t => (F₀ t).map (L.toLinearMap.restrictScalars ℝ))
      (fun t => (F₁ t).map (L.toLinearMap.restrictScalars ℝ)) l θ := by
  obtain ⟨hr, e, he⟩ := hasEndAngles_iff.1 h
  refine hasEndAngles_iff.2 ⟨hr, e.map L, he.mono fun t ht => ?_⟩
  simp only [ht.1, ht.2, Submodule.map_span, ← range_comp]
  constructor <;> congr 2
  funext k
  simp

/-- A line whose direction has a kink is no smooth path, though it moves continuously. -/
theorem not_isTotallyRealPath_kink : ¬ IsTotallyRealPath fun t : ℝ => line |t| := by
  rintro ⟨-, e, he, hspan⟩
  have hm : ∀ t, ∃ a : ℝ, e t 0 0 = a * Complex.exp (|t| * Complex.I) := fun t =>
    mem_line.1 (show e t 0 ∈ line |t| from
      (hspan t).le (Submodule.subset_span ⟨0, rfl⟩))
  choose a ha using hm
  have ha0 : a 0 ≠ 0 := by
    intro h
    have h0 : e 0 = 0 := by funext i j; fin_cases i; fin_cases j; simp [ha, h]
    have hone : (fun _ : Fin 1 => Complex.exp (|(0 : ℝ)| * Complex.I)) ∈
        Submodule.span ℝ (range (e 0)) := hspan 0 ▸ Submodule.subset_span ⟨0, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hone
    simpa [h0] using congrFun hc 0
  have hd : Differentiable ℝ fun t => e t 0 0 :=
    ((contDiff_pi.1 (contDiff_pi.1 he 0)) 0).differentiable (by simp)
  have hre : DifferentiableAt ℝ (fun t => (e t 0 0).re) 0 :=
    Complex.reCLM.differentiableAt.comp 0 (hd 0)
  have him : DifferentiableAt ℝ (fun t => (e t 0 0).im) 0 :=
    Complex.imCLM.differentiableAt.comp 0 (hd 0)
  have hne : (e 0 0 0).re ≠ 0 := by simpa [ha, Complex.exp_re] using ha0
  have htan : DifferentiableAt ℝ (fun t => Real.tan |t|) 0 := by
    refine (him.div hre hne).congr_of_eventuallyEq ?_
    filter_upwards [hre.continuousAt.eventually_ne hne] with t ht
    simp only [Pi.div_apply]
    rw [ha t] at ht ⊢
    simp [Complex.exp_re, Complex.exp_im] at ht ⊢
    rw [Real.tan_eq_sin_div_cos, mul_div_mul_left _ _ ht.1, Real.cos_abs]
  have hat : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
    have h1 : DifferentiableAt ℝ Real.arctan (Real.tan |(0 : ℝ)|) :=
      Real.differentiableAt_arctan _
    refine (h1.comp 0 htan).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (by linarith [Real.pi_pos] : -(Real.pi / 2) < (0 : ℝ))
      (by linarith [Real.pi_pos] : (0 : ℝ) < Real.pi / 2)] with t ht
    exact (Real.arctan_tan (by linarith [abs_nonneg t, Real.pi_pos])
      (abs_lt.2 ⟨ht.1, ht.2⟩)).symm
  exact not_differentiableAt_abs_zero hat

end

end FloerAnalysis.TotallyRealSanity
