import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Defs
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Isotopy
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Circle
import Canon.AlgebraicTopology.TQFT.ModularFunctor.StandardSurface.Construction.Links
import Mathlib.Algebra.Order.Star.Real

noncomputable section
open Set Topology Complex ComplexConjugate ExtendedSurface ModularFunctor
open ModularFunctor.LabelSet
open scoped Real unitInterval Classical

namespace StandardSurfaceConstruction
open StandardSurfaceConstruction.Circle

namespace Seams

variable {n : ℕ}

lemma r_pos (hn : 0 < n) : 0 < modelRadius n := by
  unfold modelRadius; have : (0 : ℝ) < n := by exact_mod_cast hn
  positivity

lemma r_mul (hn : 0 < n) : modelRadius n * n = 1 / 2 := by
  unfold modelRadius; have : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp

lemma r_le (hn : 0 < n) : modelRadius n ≤ 1 / 2 := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have := r_mul hn; have := r_pos hn; nlinarith

lemma dlt_eq : dlt n = modelRadius n / 2 := rfl

/-- the real centre of hole j. A local helper; other construction modules keep their own copy.
`mc_eq` shows by `rfl` that `modelCentre n j` is the cast of this value. -/
def cR (n : ℕ) (j : Fin n) : ℝ := (2 * ((j : ℕ) : ℝ) - n) / n

lemma mc_eq (j : Fin n) : modelCentre n j = (cR n j : ℂ) := rfl

lemma cR_eq (j : Fin n) : cR n j = -1 + 4 * ((j : ℕ) : ℝ) * modelRadius n := by
  have hn : 0 < n := j.pos
  have : (0 : ℝ) < n := by exact_mod_cast hn
  unfold cR modelRadius; field_simp; ring

lemma cR_lo (j : Fin n) (hj : (j : ℕ) ≠ 0) : -1 + 4 * modelRadius n ≤ cR n j := by
  have h1 : (1 : ℝ) ≤ (j : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hj
  have := r_pos j.pos; rw [cR_eq]; nlinarith

lemma cR_hi (j : Fin n) : cR n j ≤ 1 - 4 * modelRadius n := by
  have h1 : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have := r_pos j.pos; have := r_mul j.pos; rw [cR_eq]; nlinarith

lemma cR_abs (j : Fin n) (hj : (j : ℕ) ≠ 0) : |cR n j| ≤ 1 - 4 * modelRadius n :=
  abs_le.mpr ⟨by linarith [cR_lo j hj], cR_hi j⟩

lemma cR_mono (j k : Fin n) (h : (j : ℕ) < k) : cR n j + 4 * modelRadius n ≤ cR n k := by
  have h1 : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast h
  have := r_pos j.pos; rw [cR_eq, cR_eq]; nlinarith

lemma cR_sep (j k : Fin n) (h : j ≠ k) : 4 * modelRadius n ≤ |cR n j - cR n k| := by
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne h) with h' | h'
  · have := cR_mono j k h'; rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
  · have := cR_mono k j h'; exact le_trans (by linarith) (le_abs_self _)

lemma norm_mc_sub (j k : Fin n) :
    ‖modelCentre n j - modelCentre n k‖ = |cR n j - cR n k| := by
  rw [mc_eq, mc_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

lemma norm_mc (j : Fin n) : ‖modelCentre n j‖ = |cR n j| := by
  rw [mc_eq, Complex.norm_real, Real.norm_eq_abs]

/-- the radius of the level s of collar j -/
def rad (n : ℕ) (j : Fin n) (s : ℝ) : ℝ :=
  if (j : ℕ) = 0 then 1 - s * dlt n else modelRadius n + s * dlt n

lemma rad_pos (j : Fin n) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < rad n j s := by
  have := r_pos j.pos; have := r_le j.pos
  unfold rad; rw [dlt_eq]; split_ifs <;> nlinarith [hs.1, hs.2]

lemma norm_pol (j : Fin n) (θ s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖Pol n j θ s - ctr n j‖ = rad n j s := by
  have hp := rad_pos j s hs
  unfold Pol ctr rad at *
  split_ifs at * with h
  · rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, Circle.norm_coe, mul_one,
      abs_of_pos hp]
  · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
      Circle.norm_coe, mul_one, abs_of_pos hp]

lemma polSolve (j : Fin n) (s : ℝ) (z : ℂ) (h : ‖z - ctr n j‖ = rad n j s) :
    ∃ θ, z = Pol n j θ s := by
  have key := Complex.norm_mul_exp_arg_mul_I (z - ctr n j)
  set φ := Complex.arg (z - ctr n j)
  rw [h] at key
  unfold Pol ctr rad at *
  split_ifs at * with hj
  · refine ⟨2 * φ / π - s, ?_⟩
    rw [show π / 2 * (2 * φ / π - s + s) = φ by field_simp; ring, Circle.coe_exp, key, sub_zero]
  · refine ⟨s - 2 * φ / π, ?_⟩
    rw [show π / 2 * (s - 2 * φ / π - s) = -φ by field_simp; ring, Circle.exp_neg,
      Circle.coe_inv_eq_conj, Complex.conj_conj, Circle.coe_exp, key]
    ring

lemma dlt_pos (hn : 0 < n) : 0 < dlt n := by rw [dlt_eq]; linarith [r_pos hn]

lemma ctr_zero (j : Fin n) (hj : (j : ℕ) = 0) : ctr n j = 0 := if_pos hj
lemma ctr_ne (j : Fin n) (hj : (j : ℕ) ≠ 0) : ctr n j = modelCentre n j := if_neg hj
lemma rad_zero (j : Fin n) (hj : (j : ℕ) = 0) (s : ℝ) : rad n j s = 1 - s * dlt n := if_pos hj
lemma rad_ne (j : Fin n) (hj : (j : ℕ) ≠ 0) (s : ℝ) :
    rad n j s = modelRadius n + s * dlt n := if_neg hj

/-- points near hole k are far from the other holes -/
lemma far (j k : Fin n) (_hj : (j : ℕ) ≠ 0) (_hk : (k : ℕ) ≠ 0) (hjk : j ≠ k) (z : ℂ) (b : ℝ)
    (h : ‖z - modelCentre n j‖ ≤ b) : 4 * modelRadius n - b ≤ ‖z - modelCentre n k‖ := by
  have h1 := norm_sub_le (z - modelCentre n k) (z - modelCentre n j)
  rw [show z - modelCentre n k - (z - modelCentre n j) = modelCentre n j - modelCentre n k by
    ring, norm_mc_sub] at h1
  have := cR_sep j k hjk; linarith

lemma near_norm (j : Fin n) (hj : (j : ℕ) ≠ 0) (z : ℂ) (b : ℝ)
    (h : ‖z - modelCentre n j‖ ≤ b) : ‖z‖ ≤ 1 - 4 * modelRadius n + b := by
  have h1 := norm_sub_norm_le z (modelCentre n j)
  rw [norm_mc] at h1; have := cR_abs j hj; linarith

lemma outer_far (k : Fin n) (hk : (k : ℕ) ≠ 0) (z : ℂ) :
    ‖z‖ - (1 - 4 * modelRadius n) ≤ ‖z - modelCentre n k‖ := by
  have h1 := norm_sub_norm_le z (modelCentre n k)
  rw [norm_mc] at h1; have := cR_abs k hk; linarith

lemma im_pol1 (j : Fin n) (θ : ℝ) :
    (Pol n j θ 1).im = rad n j 1 * Real.sin (π / 2 * (θ + 1)) := by
  unfold Pol rad; split_ifs
  · rw [Complex.im_ofReal_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  · rw [Complex.add_im, mc_eq, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul,
      Complex.conj_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      show π / 2 * (θ + 1) = π / 2 * (θ - 1) + π by ring, Real.sin_add_pi]

lemma pol1_norms (hn : 0 < n) (j : Fin n) (θ : ℝ) : ‖Pol n j θ 1‖ ≤ 1 - dlt n ∧
    ∀ k : Fin n, (k : ℕ) ≠ 0 → modelRadius n + dlt n ≤ ‖Pol n j θ 1 - modelCentre n k‖ := by
  have hr := r_pos hn; have hdr := @dlt_eq n
  have hN := norm_pol j θ 1 ⟨zero_le_one, le_rfl⟩
  by_cases hj : (j : ℕ) = 0
  · rw [ctr_zero _ hj, rad_zero _ hj, sub_zero] at hN
    refine ⟨by linarith, fun k hk => ?_⟩
    have := outer_far k hk (Pol n j θ 1); linarith
  · rw [ctr_ne _ hj, rad_ne _ hj] at hN
    refine ⟨by linarith [near_norm j hj _ _ hN.le], fun k hk => ?_⟩
    by_cases hjk : j = k
    · subst hjk; linarith
    · linarith [far j k hj hk hjk _ _ hN.le]

lemma port1 (hn : 0 < n) (j : Fin n) (θ sg : ℝ) :
    Pol n j θ 1 ∈ halfCore n sg ↔ 0 ≤ sg * Real.sin (π / 2 * (θ + 1)) := by
  have hp := rad_pos j 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨h1, h2⟩ := pol1_norms hn j θ
  show (0 ≤ sg * (Pol n j θ 1).im ∧ _ ∧ _) ↔ _
  rw [im_pol1, show sg * (rad n j 1 * Real.sin (π / 2 * (θ + 1))) =
    rad n j 1 * (sg * Real.sin (π / 2 * (θ + 1))) by ring, mul_nonneg_iff_of_pos_left hp]
  exact ⟨fun h => h.1, fun h => ⟨h, h1, h2⟩⟩

/-- the port at θ = 1 (out) of circle j, on the real axis -/
def pout (n : ℕ) (j : Fin n) : ℝ :=
  if (j : ℕ) = 0 then -(1 - dlt n) else cR n j + (modelRadius n + dlt n)
/-- the port at θ = 3 (in) of circle j, on the real axis -/
def pin (n : ℕ) (j : Fin n) : ℝ :=
  if (j : ℕ) = 0 then 1 - dlt n else cR n j - (modelRadius n + dlt n)

lemma pol11 (j : Fin n) : Pol n j 1 1 = (pout n j : ℂ) := by
  unfold Pol pout; split_ifs
  · rw [show π / 2 * ((1 : ℝ) + 1) = π by ring, Circle.coe_exp, Complex.exp_pi_mul_I]
    push_cast; ring
  · rw [show π / 2 * ((1 : ℝ) - 1) = 0 by ring, Circle.exp_zero, mc_eq]
    push_cast; simp

lemma pol31 (j : Fin n) : Pol n j 3 1 = (pin n j : ℂ) := by
  unfold Pol pin; split_ifs
  · rw [show π / 2 * ((3 : ℝ) + 1) = 2 * π by ring, Circle.exp_two_pi]
    push_cast; ring
  · rw [show π / 2 * ((3 : ℝ) - 1) = π by ring, Circle.coe_exp, Complex.exp_pi_mul_I, mc_eq]
    push_cast; simp; ring

lemma fr_val (j : Fin n) :
    ((finRotate n j : Fin n) : ℕ) = if (j : ℕ) + 1 = n then 0 else (j : ℕ) + 1 := by
  cases n with
  | zero => exact j.elim0
  | succ m =>
    rw [coe_finRotate]
    congr 1
    simp [Fin.ext_iff]

/-- the gap from circle j to circle j + 1 on the real axis -/
lemma gap (j : Fin n) : pout n j ≤ pin n (finRotate n j) ∧ -(1 - dlt n) ≤ pout n j ∧
    pin n (finRotate n j) ≤ 1 - dlt n ∧ ∀ k : Fin n, (k : ℕ) ≠ 0 →
      ((k : ℕ) ≤ j → cR n k + (modelRadius n + dlt n) ≤ pout n j) ∧
      ((j : ℕ) < k → pin n (finRotate n j) ≤ cR n k - (modelRadius n + dlt n)) := by
  have hn := j.pos
  have hr := r_pos hn; have hdr := @dlt_eq n; have hr2 := r_le hn
  have hv := fr_val j
  have hk0 : ∀ k : Fin n, (k : ℕ) ≠ 0 → cR n k + (modelRadius n + dlt n) ≤ 1 - dlt n := by
    intro k hk; linarith [cR_hi k]
  have hk1 : ∀ k : Fin n, (k : ℕ) ≠ 0 → -(1 - dlt n) ≤ cR n k - (modelRadius n + dlt n) := by
    intro k hk; linarith [cR_lo k hk]
  set j' := finRotate n j
  by_cases hj : (j : ℕ) + 1 = n
  · rw [if_pos hj] at hv
    have pj' : pin n j' = 1 - dlt n := if_pos hv
    by_cases hj0 : (j : ℕ) = 0
    · have pj : pout n j = -(1 - dlt n) := if_pos hj0
      refine ⟨by linarith, by linarith, by linarith, fun k hk => ⟨fun h => by omega,
        fun h => by omega⟩⟩
    · have pj : pout n j = cR n j + (modelRadius n + dlt n) := if_neg hj0
      refine ⟨by linarith [hk0 j hj0], by linarith [hk1 j hj0], by linarith,
        fun k hk => ⟨fun h => ?_, fun h => by omega⟩⟩
      rcases h.lt_or_eq with h | h
      · linarith [cR_mono k j h]
      · rw [pj, Fin.ext h]
  · rw [if_neg hj] at hv
    have hj'0 : (j' : ℕ) ≠ 0 := by omega
    have pj' : pin n j' = cR n j' - (modelRadius n + dlt n) := if_neg hj'0
    have hjj' := cR_mono j j' (by omega)
    refine ⟨?_, ?_, by linarith [cR_hi j'], fun k hk => ⟨fun h => ?_, fun h => ?_⟩⟩
    · unfold pout; split_ifs with hj0
      · linarith [hk1 j' hj'0]
      · linarith
    · unfold pout; split_ifs with hj0
      · exact le_rfl
      · linarith [hk1 j hj0]
    · have hj0 : (j : ℕ) ≠ 0 := by omega
      have pj : pout n j = cR n j + (modelRadius n + dlt n) := if_neg hj0
      rcases h.lt_or_eq with h | h
      · linarith [cR_mono k j h]
      · rw [pj, Fin.ext h]
    · rcases (show (j' : ℕ) ≤ k by omega).lt_or_eq with h' | h'
      · linarith [cR_mono j' k h']
      · rw [pj', Fin.ext h']

lemma mem_seg (a b x t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) (hx : x = (1 - t) * a + t * b) :
    a ≤ x ∧ x ≤ b := by
  constructor <;> nlinarith [ht.1, ht.2]

lemma port3 (j : Fin n) (t sg : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t : ℝ) : ℂ) * Pol n j 1 1 + (t : ℂ) * Pol n (finRotate n j) 3 1 ∈ halfCore n sg := by
  obtain ⟨g1, g2, g3, g4⟩ := gap j
  have hr := r_pos j.pos; have hdr := @dlt_eq n
  set x := (1 - t) * pout n j + t * pin n (finRotate n j)
  obtain ⟨hx1, hx2⟩ := mem_seg _ _ x t ht g1 rfl
  rw [pol11, pol31, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  refine ⟨by simp, ?_, fun k hk => ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  · rw [mc_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases h : (k : ℕ) ≤ j
    · have := (g4 k hk).1 h; rw [abs_of_nonneg (by linarith)]; linarith
    · have := (g4 k hk).2 (by omega); rw [abs_of_nonpos (by linarith)]; linarith

/-- the unsheared polar map of collar j -/
def Pz (n : ℕ) (j : Fin n) (φ s : ℝ) : ℂ :=
  if (j : ℕ) = 0 then ((1 - s * dlt n : ℝ) : ℂ) * (Circle.exp φ : ℂ)
  else modelCentre n j + ((modelRadius n + s * dlt n : ℝ) : ℂ) * conj (Circle.exp φ : ℂ)

lemma Pz_cont (j : Fin n) {X : Type} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => Pz n j (f x) (g x) := by
  unfold Pz; split_ifs <;> fun_prop

lemma Pz_pol (j : Fin n) (φ s : ℝ) : ∃ θ, Pz n j φ s = Pol n j θ s := by
  have hπ := Real.pi_pos
  unfold Pz Pol; split_ifs
  · exact ⟨2 * φ / π - s, by rw [show π / 2 * (2 * φ / π - s + s) = φ by field_simp; ring]⟩
  · exact ⟨2 * φ / π + s, by rw [show π / 2 * (2 * φ / π + s - s) = φ by field_simp; ring]⟩

lemma Pz_zero (j : Fin n) (φ : ℝ) : Pz n j φ 0 = modelParam n j (Circle.exp φ) := by
  unfold Pz modelParam; split_ifs <;> simp

/-- the circle parameters at which modelSeam leaves circle j and reaches circle j + 1 -/
def aF (j : Fin n) : ℝ := if (j : ℕ) = 0 then π else 0
def bF (j : Fin n) : ℝ := if (j : ℕ) = 0 then 0 else -π

lemma Pz_first (j : Fin n) (u : ℝ) : Pz n j (π / 2 + u * (aF j - π / 2)) u = Pol n j 1 u := by
  unfold Pz Pol aF; split_ifs
  · rw [show π / 2 * (1 + u) = π / 2 + u * (π - π / 2) by ring]
  · rw [show π / 2 * (1 - u) = π / 2 + u * (0 - π / 2) by ring]

lemma Pz_last (j : Fin n) (u : ℝ) :
    Pz n j (bF j + (1 - u) * (-(π / 2) - bF j)) u = Pol n j 3 u := by
  unfold Pz Pol bF; split_ifs
  · rw [show π / 2 * (3 + u) = (0 + (1 - u) * (-(π / 2) - 0)) + 2 * π by ring,
      Circle.exp_add_two_pi]
  · rw [show π / 2 * (3 - u) = (-π + (1 - u) * (-(π / 2) - -π)) + 2 * π by ring,
      Circle.exp_add_two_pi]

lemma pa (j : Fin n) (s : ℝ) : Pz n j (aF j) s = ((pout n j - dlt n + s * dlt n : ℝ) : ℂ) := by
  unfold Pz aF pout; split_ifs
  · rw [Circle.coe_exp, Complex.exp_pi_mul_I]; push_cast; ring
  · rw [Circle.exp_zero, mc_eq]; push_cast; simp; ring

lemma pb (j : Fin n) (s : ℝ) : Pz n j (bF j) s = ((pin n j + dlt n - s * dlt n : ℝ) : ℂ) := by
  unfold Pz bF pin; split_ifs
  · rw [Circle.exp_zero]; push_cast; ring
  · rw [show -π = π - 2 * π by ring, Circle.exp_sub_two_pi, Circle.coe_exp,
      Complex.exp_pi_mul_I, mc_eq]; push_cast; simp; ring

/-- the homotopy from the seam (τ = 0) to modelSeam (τ = 1) -/
def F (n : ℕ) (j : Fin n) (τ t : ℝ) : ℂ :=
  if t ≤ 1 / 3 then Pz n j (π / 2 + 3 * t * (aF j - π / 2)) ((1 - τ) * (3 * t))
  else if t ≤ 2 / 3 then ((pout n j - dlt n + (3 * t - 1) * (pin n (finRotate n j) - pout n j +
    2 * dlt n) + (1 - τ) * dlt n * (1 - 2 * (3 * t - 1)) : ℝ) : ℂ)
  else Pz n (finRotate n j) (bF (finRotate n j) + (3 * t - 2) * (-(π / 2) - bF (finRotate n j)))
    ((1 - τ) * (3 - 3 * t))

lemma F_one (j : Fin n) (t : ℝ) : F n j 1 t = modelSeam n (π / 2) j t := by
  have ha : modelParam n j (Circle.exp (aF j)) = ((pout n j - dlt n : ℝ) : ℂ) := by
    rw [← Pz_zero, pa]; simp
  have hb : modelParam n (finRotate n j) (Circle.exp (bF (finRotate n j))) =
      ((pin n (finRotate n j) + dlt n : ℝ) : ℂ) := by
    rw [← Pz_zero, pb]; simp
  have hm : modelSeam n (π / 2) j t = if t ≤ 1 / 3 then
      modelParam n j (Circle.exp (π / 2 + 3 * t * (aF j - π / 2)))
    else if t ≤ 2 / 3 then modelParam n j (Circle.exp (aF j)) + ((3 * t - 1 : ℝ) : ℂ) *
      (modelParam n (finRotate n j) (Circle.exp (bF (finRotate n j))) -
        modelParam n j (Circle.exp (aF j)))
    else modelParam n (finRotate n j) (Circle.exp (bF (finRotate n j) + (3 * t - 2) *
      (-(π / 2) - bF (finRotate n j)))) := rfl
  rw [hm, ha, hb]; unfold F
  simp only [sub_self, zero_mul, Pz_zero]
  split_ifs
  · rfl
  · push_cast; ring
  · rfl

lemma F_first (j : Fin n) (τ t : ℝ) (h : t ≤ 1 / 3) :
    F n j τ t = Pz n j (π / 2 + (3 * t) * (aF j - π / 2)) ((1 - τ) * (3 * t)) := by
  unfold F; rw [if_pos h]

lemma F_mid (j : Fin n) (τ t : ℝ) (h : 1 / 3 < t) (h' : t ≤ 2 / 3) :
    F n j τ t = ((pout n j - dlt n + (3 * t - 1) * (pin n (finRotate n j) - pout n j +
      2 * dlt n) + (1 - τ) * dlt n * (1 - 2 * (3 * t - 1)) : ℝ) : ℂ) := by
  unfold F; rw [if_neg (not_le.mpr h), if_pos h']

lemma F_last (j : Fin n) (τ t : ℝ) (h : 2 / 3 < t) :
    F n j τ t = Pz n (finRotate n j) (bF (finRotate n j) + (1 - (3 - 3 * t)) *
      (-(π / 2) - bF (finRotate n j))) ((1 - τ) * (3 - 3 * t)) := by
  unfold F; rw [if_neg (by linarith), if_neg (not_le.mpr h)]; congr 3; ring

lemma F0_first (j : Fin n) (t : ℝ) (h : t ≤ 1 / 3) : F n j 0 t = Pol n j 1 (3 * t) := by
  rw [F_first j 0 t h, sub_zero, one_mul, Pz_first]

lemma F0_mid (j : Fin n) (t : ℝ) (h : 1 / 3 < t) (h' : t ≤ 2 / 3) :
    F n j 0 t = ((pout n j + (3 * t - 1) * (pin n (finRotate n j) - pout n j) : ℝ) : ℂ) := by
  rw [F_mid j 0 t h h']; congr 1; ring

lemma F0_last (j : Fin n) (t : ℝ) (h : 2 / 3 < t) :
    F n j 0 t = Pol n (finRotate n j) 3 (3 - 3 * t) := by
  rw [F_last j 0 t h, sub_zero, one_mul, Pz_last]

lemma F_zero (j : Fin n) (τ : ℝ) : F n j τ 0 = modelParam n j (Circle.exp (π / 2)) := by
  rw [F_first j τ 0 (by norm_num)]; simp [Pz_zero]

lemma F_end (j : Fin n) (τ : ℝ) :
    F n j τ 1 = modelParam n (finRotate n j) (Circle.exp (-(π / 2))) := by
  rw [F_last j τ 1 (by norm_num), ← Pz_zero]; congr 1 <;> ring

lemma F_cont (j : Fin n) : Continuous fun p : ℝ × ℝ => F n j p.1 p.2 := by
  unfold F
  refine Continuous.if_le (Pz_cont j (by fun_prop) (by fun_prop))
    (Continuous.if_le (by fun_prop) (Pz_cont _ (by fun_prop) (by fun_prop)) continuous_snd
      continuous_const ?_) continuous_snd continuous_const ?_
  · intro p hp
    rw [hp, show bF (finRotate n j) + (3 * (2 / 3) - 2) * (-(π / 2) - bF (finRotate n j)) =
      bF (finRotate n j) by ring, pb]
    congr 1; ring
  · intro p hp
    rw [hp, if_pos (by norm_num), show π / 2 + 3 * (1 / 3 : ℝ) * (aF j - π / 2) = aF j by ring,
      pa]
    congr 1; ring

lemma pout_lt (j : Fin n) : pout n j + dlt n < pin n (finRotate n j) := by
  have hn := j.pos
  have hr := r_pos hn; have hdr := @dlt_eq n; have hr2 := r_le hn
  have hv := fr_val j
  unfold pout pin
  split_ifs with h1 h2 h2
  · linarith
  · linarith [cR_lo _ h2]
  · linarith [cR_hi j]
  · have hjj : (j : ℕ) < finRotate n j := by
      rw [hv] at h2 ⊢; split_ifs at h2 ⊢ with h
      · exact absurd rfl h2
      · omega
    linarith [cR_mono _ _ hjj]

lemma pin_lt (j k : Fin n) (h : (j : ℕ) < k) : pin n (finRotate n j) < pout n k := by
  have hn := j.pos; have hr := r_pos hn; have hdr := @dlt_eq n
  have hv := fr_val j; have := k.isLt
  have hj' : ((finRotate n j : Fin n) : ℕ) = j + 1 := by rw [hv, if_neg (by omega)]
  have hk : (k : ℕ) ≠ 0 := by omega
  unfold pin pout; rw [if_neg (by omega), if_neg hk]
  rcases (show ((finRotate n j : Fin n) : ℕ) ≤ k by omega).lt_or_eq with h' | h'
  · linarith [cR_mono _ _ h']
  · rw [Fin.ext h']; linarith

lemma sep (j k : Fin n) (x : ℝ) (h1 : pout n j ≤ x) (h2 : x ≤ pin n (finRotate n j))
    (h3 : pout n k ≤ x) (h4 : x ≤ pin n (finRotate n k)) : j = k := by
  rcases lt_trichotomy (j : ℕ) k with h | h | h
  · linarith [pin_lt j k h]
  · exact Fin.ext h
  · linarith [pin_lt k j h]

lemma axis_mem (j : Fin n) (x : ℝ) (h1 : pout n j - dlt n ≤ x)
    (h2 : x ≤ pin n (finRotate n j) + dlt n) : (x : ℂ) ∈ modelSurface n := by
  obtain ⟨g1, g2, g3, g4⟩ := gap j
  have hr := r_pos j.pos; have hdr := @dlt_eq n
  refine ⟨?_, fun k hk => ?_⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
  · rw [mc_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases h : (k : ℕ) ≤ j
    · have := (g4 k hk).1 h; rw [abs_of_nonneg (by linarith)]; linarith
    · have := (g4 k hk).2 (by omega); rw [abs_of_nonpos (by linarith)]; linarith

lemma mid_bounds (P P' δ τ u : ℝ) (hPP : P + δ ≤ P') (hd : 0 ≤ δ) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    P - δ ≤ P - δ + u * (P' - P + 2 * δ) + (1 - τ) * δ * (1 - 2 * u) ∧
      P - δ + u * (P' - P + 2 * δ) + (1 - τ) * δ * (1 - 2 * u) ≤ P' + δ := by
  have hw0 : 0 ≤ (1 - τ) * δ := mul_nonneg (by linarith [hτ.2]) hd
  have hw1 : 0 ≤ δ - (1 - τ) * δ := by nlinarith [hτ.1]
  have hL : 0 ≤ P' - P - δ := by linarith
  constructor
  · nlinarith [mul_nonneg hu.1 hL, mul_nonneg hu.1 hw1, mul_nonneg hu.1 hd]
  · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) hL, mul_nonneg (sub_nonneg.2 hu.2) hw1,
      mul_nonneg (sub_nonneg.2 hu.2) hd]

lemma F_mem (hMC : ModelCover) (j : Fin n) (τ t : ℝ) (hτ : τ ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : F n j τ t ∈ modelSurface n := by
  have hn := j.pos
  have hc := (hMC n hn).1
  have hP := pout_lt j; have hd := dlt_pos hn
  have h1τ : 0 ≤ 1 - τ := by linarith [hτ.2]
  rcases le_or_gt t (1 / 3) with h1 | h1
  · rw [F_first j τ t h1]
    obtain ⟨θ, hθ⟩ := Pz_pol j (π / 2 + (3 * t) * (aF j - π / 2)) ((1 - τ) * (3 * t))
    rw [hθ]; refine (hc _).2 (Or.inr (Or.inr ?_))
    exact ⟨j, θ, _, ⟨by nlinarith [ht.1], by nlinarith [ht.1, hτ.1]⟩, rfl⟩
  rcases le_or_gt t (2 / 3) with h2 | h2
  · rw [F_mid j τ t h1 h2]
    obtain ⟨b1, b2⟩ := mid_bounds (pout n j) (pin n (finRotate n j)) (dlt n) τ (3 * t - 1)
      hP.le hd.le hτ ⟨by linarith, by linarith⟩
    exact axis_mem j _ b1 b2
  · rw [F_last j τ t h2]
    obtain ⟨θ, hθ⟩ := Pz_pol (finRotate n j) (bF (finRotate n j) + (1 - (3 - 3 * t)) *
      (-(π / 2) - bF (finRotate n j))) ((1 - τ) * (3 - 3 * t))
    rw [hθ]; refine (hc _).2 (Or.inr (Or.inr ?_))
    exact ⟨_, θ, _, ⟨by nlinarith [ht.2], by nlinarith [ht.2, hτ.1]⟩, rfl⟩

lemma mid_core (j : Fin n) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    ((pout n j + v * (pin n (finRotate n j) - pout n j) : ℝ) : ℂ) ∈ halfCore n 1 := by
  have := port3 j v 1 hv
  rw [pol11, pol31] at this
  convert this using 1; push_cast; ring

lemma F0_cases (j : Fin n) (t : ℝ) :
    (t ≤ 1 / 3 ∧ F n j 0 t = Pol n j 1 (3 * t)) ∨
    (1 / 3 < t ∧ t ≤ 2 / 3 ∧ F n j 0 t =
      ((pout n j + (3 * t - 1) * (pin n (finRotate n j) - pout n j) : ℝ) : ℂ)) ∨
    (2 / 3 < t ∧ F n j 0 t = Pol n (finRotate n j) 3 (3 - 3 * t)) := by
  rcases le_or_gt t (1 / 3) with h1 | h1
  · exact Or.inl ⟨h1, F0_first j t h1⟩
  rcases le_or_gt t (2 / 3) with h2 | h2
  · exact Or.inr (Or.inl ⟨h1, h2, F0_mid j t h1 h2⟩)
  · exact Or.inr (Or.inr ⟨h2, F0_last j t h2⟩)

lemma no_half (z : ℤ) (h : (3 : ℝ) = 1 + 4 * z) : False := by
  have : (2 : ℤ) = 4 * z := by exact_mod_cast (by linarith : (2 : ℝ) = 4 * z)
  omega

lemma no_half' (z : ℤ) (h : (1 : ℝ) = 3 + 4 * z) : False := by
  have : (-2 : ℤ) = 4 * z := by exact_mod_cast (by linarith : (-2 : ℝ) = 4 * z)
  omega

/-- the points of different seams, and of one seam at different times, differ -/
lemma key (hMC : ModelCover) (j k : Fin n) (t t' : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (ht' : t' ∈ Icc (0 : ℝ) 1) (h : F n j 0 t = F n k 0 t') : j = k ∧ t = t' := by
  have hn := j.pos
  obtain ⟨-, h2, h3, -⟩ := hMC n hn
  have hPj := pout_lt j; have hPk := pout_lt k; have hd := dlt_pos hn
  have := ht.1; have := ht.2; have := ht'.1; have := ht'.2
  rcases F0_cases j t with ⟨a1, a2⟩ | ⟨a1, a3, a4⟩ | ⟨a1, a2⟩ <;>
  rcases F0_cases k t' with ⟨b1, b2⟩ | ⟨b1, b3, b4⟩ | ⟨b1, b2⟩
  · rw [a2, b2] at h
    obtain ⟨e1, e2, -⟩ := h2 _ _ _ _ _ _ ⟨by linarith [ht.1], by linarith⟩
      ⟨by linarith [ht'.1], by linarith⟩ h
    exact ⟨e1, by linarith⟩
  · have hc := mid_core k (3 * t' - 1) ⟨by linarith, by linarith⟩
    rw [← b4, ← h, a2] at hc
    have e := h3 _ _ _ _ ⟨by linarith [ht.1], by linarith⟩ (Or.inl rfl) hc
    rw [a2, b4, show 3 * t = 1 by linarith, pol11, Complex.ofReal_inj] at h
    have e' := sep j k (pout n j) le_rfl (by linarith) (by nlinarith) (by nlinarith)
    subst e'
    nlinarith
  · rw [a2, b2] at h
    obtain ⟨-, -, q, hq⟩ := h2 _ _ _ _ _ _ ⟨by linarith [ht.1], by linarith⟩
      ⟨by linarith, by linarith [ht'.2]⟩ h
    exact (no_half q hq).elim
  · have hc := mid_core j (3 * t - 1) ⟨by linarith, by linarith⟩
    rw [← a4, h, b2] at hc
    have e := h3 _ _ _ _ ⟨by linarith [ht'.1], by linarith⟩ (Or.inl rfl) hc
    rw [b2, a4, show 3 * t' = 1 by linarith, pol11, Complex.ofReal_inj] at h
    have e' := sep j k (pout n k) (by nlinarith) (by nlinarith) le_rfl (by linarith)
    subst e'
    nlinarith
  · rw [a4, b4, Complex.ofReal_inj] at h
    have e' := sep j k (pout n j + (3 * t - 1) * (pin n (finRotate n j) - pout n j))
      (by nlinarith) (by nlinarith) (by rw [h]; nlinarith) (by rw [h]; nlinarith)
    subst e'
    refine ⟨rfl, ?_⟩
    have : (3 * t - 1) * (pin n (finRotate n j) - pout n j) =
      (3 * t' - 1) * (pin n (finRotate n j) - pout n j) := by linarith
    have := mul_right_cancel₀ (by linarith : pin n (finRotate n j) - pout n j ≠ 0) this
    linarith
  · have hc := mid_core j (3 * t - 1) ⟨by linarith, by linarith⟩
    rw [← a4, h, b2] at hc
    have e := h3 _ _ _ _ ⟨by linarith, by linarith [ht'.2]⟩ (Or.inl rfl) hc
    linarith
  · rw [a2, b2] at h
    obtain ⟨-, -, q, hq⟩ := h2 _ _ _ _ _ _ ⟨by linarith, by linarith [ht.2]⟩
      ⟨by linarith [ht'.1], by linarith⟩ h
    exact (no_half' q hq).elim
  · have hc := mid_core k (3 * t' - 1) ⟨by linarith, by linarith⟩
    rw [← b4, ← h, a2] at hc
    have e := h3 _ _ _ _ ⟨by linarith, by linarith [ht.2]⟩ (Or.inl rfl) hc
    linarith
  · rw [a2, b2] at h
    obtain ⟨e1, e2, -⟩ := h2 _ _ _ _ _ _ ⟨by linarith, by linarith [ht.2]⟩
      ⟨by linarith, by linarith [ht'.2]⟩ h
    exact ⟨(finRotate n).injective e1, by linarith⟩

lemma F0_firstseg (j : Fin n) (w : ℝ) (hw : w ≤ 1) : F n j 0 (w / 3) = Pol n j 1 w := by
  rw [F0_first j _ (by linarith)]; congr 1; ring

lemma F0_seg (j : Fin n) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) :
    F n j 0 (1 / 3 + v / 3) = ((pout n j + v * (pin n (finRotate n j) - pout n j) : ℝ) : ℂ) := by
  rcases hv.1.lt_or_eq with h | h
  · rw [F0_mid j _ (by linarith) (by linarith [hv.2])]; congr 1; ring
  · subst h; rw [F0_first j _ (by norm_num)]; norm_num [pol11]

lemma F0_lastseg (j : Fin n) (w : ℝ) (hw : w ∈ Icc (0 : ℝ) 1) :
    F n j 0 (1 - w / 3) = Pol n (finRotate n j) 3 w := by
  rcases hw.2.lt_or_eq with h | h
  · rw [F0_last j _ (by linarith)]; congr 1; ring
  · subst h; rw [F0_mid j _ (by norm_num) (by norm_num), pol31]; congr 1; ring

/-- a point on an edge of a positive triangle -/
lemma edgePt (hRF : RealFacts) (hK : KnGood) (S : StdS n) (hn : 0 < n) (p q : Vx n)
    (f : Fin 3 → Vx n) (hf : (Kn n).pos f) (hp : p ∈ range f) (hq : q ∈ range f) (u : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) : ∃ y : S.Q.carrier,
      (S.Q.pl.homeo.symm y : EuclideanSpace ℝ (Fin S.Q.pl.N)) =
        (1 - u) • S.real.vtx p + u • S.real.vtx q := by
  obtain ⟨-, h2, -⟩ := hRF _ _ (Kn n) S.Q.toExtendedSurface S.real (hK n hn).1
  obtain ⟨y, -, -, hy⟩ := h2 (Pi.single p (1 - u) + Pi.single q u) f (fun v => by
      simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> linarith [hu.1, hu.2])
    (by simp [Finset.sum_add_distrib]) hf (fun v hv => by
      have e1 : v ≠ p := fun e => hv (e ▸ hp)
      have e2 : v ≠ q := fun e => hv (e ▸ hq)
      simp [e1, e2])
  refine ⟨y, ?_⟩
  rw [hy]; simp [add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]

lemma chart_edge (S : StdS n) (j : Fin n) (x : S.Q.carrier) (hx : x ∈ seamSet S j) :
    ∃ t ∈ Icc (0 : ℝ) 1, (S.Q.chart x : ℂ) = F n j 0 t := by
  obtain ⟨u, p, q, hu, hpq, hx⟩ := hx
  have := hu.1; have := hu.2
  rcases hpq with e | e | e | e <;> simp only [Prod.mk.injEq] at e <;> obtain ⟨rfl, rfl⟩ := e
  · have := S.polar j 1 (1 - u) 0 u 0 x (by linarith) le_rfl (by linarith) le_rfl (by ring)
      (by rw [hx]; simp)
    refine ⟨u / 3, ⟨by linarith, by linarith⟩, ?_⟩
    rw [this, F0_firstseg j u (by linarith)]; norm_num
  · have := S.axis j (1 - u) u 0 x (by linarith) (by linarith) le_rfl (by ring) (by rw [hx]; simp)
    refine ⟨1 / 3 + (u / 2) / 3, ⟨by linarith, by linarith⟩, ?_⟩
    rw [this, F0_seg j _ ⟨by linarith, by linarith⟩, pol11, pol31]; push_cast; ring
  · have := S.axis j 0 (1 - u) u x le_rfl (by linarith) (by linarith) (by ring) (by rw [hx]; simp)
    refine ⟨1 / 3 + ((1 + u) / 2) / 3, ⟨by linarith, by linarith⟩, ?_⟩
    rw [this, F0_seg j _ ⟨by linarith, by linarith⟩, pol11, pol31]; push_cast; ring
  · have := S.polar (finRotate n j) 3 u 0 (1 - u) 0 x (by linarith) le_rfl (by linarith) le_rfl
      (by ring) (by rw [hx]; simp; abel)
    refine ⟨1 - (1 - u) / 3, ⟨by linarith, by linarith⟩, ?_⟩
    rw [this, F0_lastseg j _ ⟨by linarith, by linarith⟩]; norm_num

lemma edge_of_t (hRF : RealFacts) (hK : KnGood) (S : StdS n) (j : Fin n) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ y ∈ seamSet S j, (S.Q.chart y : ℂ) = F n j 0 t := by
  have hn := j.pos
  have := ht.1; have := ht.2
  rcases F0_cases j t with ⟨a1, a2⟩ | ⟨a1, a3, a4⟩ | ⟨a1, a2⟩
  · obtain ⟨y, hy⟩ := edgePt hRF hK S hn (vB j 1) (vI j 1) ![vB j 1, vI j (1 + 1), vI j 1]
      (Or.inl (Gen.c2 j 1 (by decide))) ⟨0, rfl⟩ ⟨2, rfl⟩ (3 * t) ⟨by linarith, by linarith⟩
    refine ⟨y, ⟨3 * t, _, _, ⟨by linarith, by linarith⟩, Or.inl rfl, hy⟩, ?_⟩
    rw [a2, S.polar j 1 (1 - 3 * t) 0 (3 * t) 0 y (by linarith) le_rfl (by linarith) le_rfl
      (by ring) (by rw [hy]; simp)]
    norm_num
  · rcases le_or_gt (3 * t - 1) (1 / 2) with hv | hv
    · obtain ⟨y, hy⟩ := edgePt hRF hK S hn (vI j 1) (vS j) ![vI j 1, vK, vS j]
        (Or.inl (Gen.s1 j)) ⟨0, rfl⟩ ⟨2, rfl⟩ (2 * (3 * t - 1)) ⟨by linarith, by linarith⟩
      refine ⟨y, ⟨_, _, _, ⟨by linarith, by linarith⟩, Or.inr (Or.inl rfl), hy⟩, ?_⟩
      rw [a4, S.axis j (1 - 2 * (3 * t - 1)) (2 * (3 * t - 1)) 0 y (by linarith) (by linarith)
        le_rfl (by ring) (by rw [hy]; simp), pol11, pol31]
      push_cast; ring
    · obtain ⟨y, hy⟩ := edgePt hRF hK S hn (vS j) (vI (finRotate n j) 3)
        ![vI (finRotate n j) 3, vF, vS j] (Or.inl (Gen.s3 j)) ⟨2, rfl⟩ ⟨0, rfl⟩
        (2 * (3 * t - 1) - 1) ⟨by linarith, by linarith⟩
      refine ⟨y, ⟨_, _, _, ⟨by linarith, by linarith⟩, Or.inr (Or.inr (Or.inl rfl)), hy⟩, ?_⟩
      rw [a4, S.axis j 0 (1 - (2 * (3 * t - 1) - 1)) (2 * (3 * t - 1) - 1) y le_rfl
        (by linarith) (by linarith) (by ring) (by rw [hy]; simp), pol11, pol31]
      push_cast; ring
  · obtain ⟨y, hy⟩ := edgePt hRF hK S hn (vI (finRotate n j) 3) (vB (finRotate n j) 3)
      ![vB (finRotate n j) 3, vB (finRotate n j) (3 + 1), vI (finRotate n j) 3]
      (Or.inl (Gen.c3 _ 3 (by decide))) ⟨2, rfl⟩ ⟨0, rfl⟩ (1 - (3 - 3 * t))
      ⟨by linarith, by linarith⟩
    refine ⟨y, ⟨_, _, _, ⟨by linarith, by linarith⟩, Or.inr (Or.inr (Or.inr rfl)), hy⟩, ?_⟩
    rw [a2, S.polar (finRotate n j) 3 (1 - (3 - 3 * t)) 0 (3 - 3 * t) 0 y (by linarith) le_rfl
      (by linarith) le_rfl (by ring) (by rw [hy]; simp; abel)]
    norm_num

lemma homotopic_of {X : Type} [TopologicalSpace X] {x y : X} (p q : Path x y)
    (H : C(I × I, X)) (h0 : ∀ t, H (0, t) = p t) (h1 : ∀ t, H (1, t) = q t)
    (hs : ∀ τ, H (τ, 0) = x) (he : ∀ τ, H (τ, 1) = y) : p.Homotopic q := by
  refine ⟨⟨⟨H, h0, h1⟩, ?_⟩⟩
  intro τ t ht
  rcases ht with rfl | rfl
  · simp [hs]
  · simp [he]

/-- the seam in the chart -/
def sig (hMC : ModelCover) (j : Fin n) : C(I, modelSurface n) :=
  ⟨fun t => ⟨F n j 0 t, F_mem hMC j 0 t ⟨le_rfl, zero_le_one⟩ t.2⟩,
    ((F_cont j).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩

/-- the seam -/
def seamC (S : StdS n) (hMC : ModelCover) (j : Fin n) : C(I, S.Q.carrier) :=
  ⟨S.Q.chart.symm ∘ sig hMC j, S.Q.chart.symm.continuous.comp (sig hMC j).continuous⟩

lemma chart_seam (S : StdS n) (hMC : ModelCover) (j : Fin n) (t : I) :
    (S.Q.chart (seamC S hMC j t) : ℂ) = F n j 0 t := by
  simp [seamC, sig]

end Seams

open StandardSurfaceConstruction.Seams in
theorem seamsEx : RealFacts → KnGood → CircLaws → ModelCover → SeamsEx := by
  intro hRF hK _ hMC n S hn
  have cs := chart_seam S hMC
  have hχ : ∀ x y : S.Q.carrier, (S.Q.chart x : ℂ) = S.Q.chart y → x = y :=
    fun x y h => S.Q.chart.injective (Subtype.ext h)
  refine ⟨{ angle := π / 2
            angle_mem := ⟨by positivity, by linarith [Real.pi_pos]⟩
            seam := seamC S hMC
            isEmbedding := fun j => ?_
            seam_zero := fun j => ?_
            seam_one := fun j => ?_
            seam_interior := fun j t i s h => ?_
            pairwise_disjoint := fun j k hjk => ?_
            homotopic_modelSeam := fun j => ?_ }, rfl, fun j => ?_⟩
  · refine S.Q.chart.symm.isEmbedding.comp
      ((sig hMC j).continuous.isClosedEmbedding ?_).isEmbedding
    intro a b h
    exact Subtype.ext (key hMC j j a b a.2 b.2 (congrArg Subtype.val h)).2
  · apply hχ; rw [cs, S.Q.chart_param, Equiv.apply_symm_apply]; exact F_zero j 0
  · apply hχ; rw [cs, S.Q.chart_param, Equiv.apply_symm_apply]; exact F_end j 0
  · obtain ⟨i', rfl⟩ := S.Q.numbering.surjective i
    have h' : (S.Q.chart (seamC S hMC j t) : ℂ) = S.Q.chart (S.Q.param (S.Q.numbering i') s) :=
      by rw [h]
    rw [cs, S.Q.chart_param, ← Circle.exp_arg (S.Q.circle s), ← Pz_zero] at h'
    obtain ⟨θ, hθ⟩ := Pz_pol i' (Complex.arg (S.Q.circle s : ℂ)) 0
    rw [hθ] at h'
    obtain ⟨-, h2, h3, -⟩ := hMC n hn
    have := t.2.1; have := t.2.2
    rcases F0_cases j t with ⟨a1, a2⟩ | ⟨a1, a3, a4⟩ | ⟨a1, a2⟩
    · rw [a2] at h'
      obtain ⟨-, e, -⟩ := h2 _ _ _ _ _ _ ⟨by linarith, by linarith⟩ ⟨le_rfl, zero_le_one⟩ h'
      left; exact Subtype.ext (show (t : ℝ) = 0 by linarith)
    · have hc := mid_core j (3 * t - 1) ⟨by linarith, by linarith⟩
      rw [← a4, h'] at hc
      have := h3 _ _ _ _ ⟨le_rfl, zero_le_one⟩ (Or.inl rfl) hc
      norm_num at this
    · rw [a2] at h'
      obtain ⟨-, e, -⟩ := h2 _ _ _ _ _ _ ⟨by linarith, by linarith⟩ ⟨le_rfl, zero_le_one⟩ h'
      right; exact Subtype.ext (show (t : ℝ) = 1 by linarith)
  · refine Set.disjoint_left.mpr ?_
    rintro x ⟨t, rfl⟩ ⟨t', ht'⟩
    have h' : (S.Q.chart (seamC S hMC k t') : ℂ) = S.Q.chart (seamC S hMC j t) := by rw [ht']
    rw [cs, cs] at h'
    exact hjk (key hMC k j t' t t'.2 t.2 h').1.symm
  · refine ⟨{ toFun := fun t => ⟨F n j 1 t, F_mem hMC j 1 t ⟨zero_le_one, le_rfl⟩ t.2⟩
              continuous_toFun :=
                ((F_cont j).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _
              source' := Subtype.ext ((F_zero j 1).trans ((cs j 0).trans (F_zero j 0)).symm)
              target' := Subtype.ext ((F_end j 1).trans ((cs j 1).trans (F_end j 0)).symm) },
      fun t => F_one j t, ?_⟩
    refine homotopic_of _ _ ⟨fun p => ⟨F n j p.1 p.2, F_mem hMC j p.1 p.2 p.1.2 p.2.2⟩,
      ((F_cont j).comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩ ?_ ?_ ?_ ?_
    · intro t; apply Subtype.ext; simp only [ContinuousMap.coe_mk]
      exact (cs j t).symm
    · intro t; rfl
    · intro τ; apply Subtype.ext
      exact (F_zero j τ).trans ((cs j 0).trans (F_zero j 0)).symm
    · intro τ; apply Subtype.ext
      exact (F_end j τ).trans ((cs j 1).trans (F_end j 0)).symm
  · ext x; constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨y, hy, e⟩ := edge_of_t hRF hK S j t t.2
      rwa [← hχ _ _ (e.trans (cs j t).symm)]
    · intro hx
      obtain ⟨t, ht, e⟩ := chart_edge S j x hx
      exact ⟨⟨t, ht⟩, hχ _ _ ((cs j _).trans e.symm)⟩

end StandardSurfaceConstruction

end
