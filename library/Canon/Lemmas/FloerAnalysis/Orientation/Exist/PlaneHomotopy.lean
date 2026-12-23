/-
Plane families of invertible complex matrices with compact support are null homotopic.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ColumnPath
import Canon.Lemmas.FloerAnalysis.CR.ArgLift
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Separation.Lemmas

/-!
# The second homotopy group of the complex linear group vanishes, smoothly

A smooth family of invertible complex matrices over the plane, equal to one outside a rectangle,
is joined to the identity through such families.  The first column avoids the real line of some
vector, so it is moved to the first basis vector; then the size drops by one, and in size one
the family has a logarithm.

## Main results

* `FloerAnalysis.Orientation.exists_log_of_box`
* `FloerAnalysis.Orientation.exists_planeHomotopy`
-/

open Matrix Module Set
open scoped ContDiff ComplexOrder Topology

noncomputable section

namespace FloerAnalysis.Orientation

/-- Outside the open rectangle with the given corners. -/
def offBox (p q : ℝ × ℝ) : Set (ℝ × ℝ) := (Ioo p.1 q.1 ×ˢ Ioo p.2 q.2)ᶜ

/-- A point outside the closed rectangle is outside the open one. -/
theorem mem_offBox_of_notMem {p q x : ℝ × ℝ} (h : x ∉ Icc p q) : x ∈ offBox p q :=
  fun hx => h ⟨⟨hx.1.1.le, hx.2.1.le⟩, ⟨hx.1.2.le, hx.2.2.le⟩⟩

/-- The outside of a rectangle is connected. -/
theorem isPreconnected_offBox (p q : ℝ × ℝ) : IsPreconnected (offBox p q) := by
  have e : offBox p q = (Iic p.1 ×ˢ univ ∪ univ ×ˢ Iic p.2) ∪
      (Ici q.1 ×ˢ univ ∪ univ ×ˢ Ici q.2) := by
    ext x
    simp only [offBox, mem_compl_iff, mem_prod, mem_Ioo, mem_union, mem_Iic, mem_Ici, mem_univ,
      and_true, true_and, not_and_or, not_lt]
    tauto
  have hA : IsPreconnected (Iic p.1 ×ˢ univ ∪ univ ×ˢ Iic p.2 : Set (ℝ × ℝ)) :=
    IsPreconnected.union (p.1, p.2) ⟨le_refl p.1, trivial⟩ ⟨trivial, le_refl p.2⟩
      (isPreconnected_Iic.prod isPreconnected_univ) (isPreconnected_univ.prod isPreconnected_Iic)
  have hB : IsPreconnected (Ici q.1 ×ˢ univ ∪ univ ×ˢ Ici q.2 : Set (ℝ × ℝ)) :=
    IsPreconnected.union (q.1, q.2) ⟨le_refl q.1, trivial⟩ ⟨trivial, le_refl q.2⟩
      (isPreconnected_Ici.prod isPreconnected_univ) (isPreconnected_univ.prod isPreconnected_Ici)
  rw [e]
  exact hA.union' ⟨(p.1, q.2), .inl ⟨le_refl p.1, trivial⟩, .inr ⟨trivial, le_refl q.2⟩⟩ hB

/-- A smooth function without zeros on the plane, one outside a rectangle, has a smooth logarithm
that vanishes there. -/
theorem exists_log_of_box {p q : ℝ × ℝ} {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ x, f x ≠ 0) (h1 : ∀ x ∈ offBox p q, f x = 1) :
    ∃ g : ℝ × ℝ → ℂ, ContDiff ℝ ∞ g ∧ (∀ x, Complex.exp (g x) = f x) ∧
      ∀ x ∈ offBox p q, g x = 0 := by
  have hp : p ∈ offBox p q := fun h => (lt_irrefl _ h.1.1)
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨f, hf.continuous⟩ (a₀ := p) (e₀ := 0) (by simp [h1 p hp]) fun x => h0 x
  have hexp : ∀ x, Complex.exp (L x) = f x := fun x => congrFun hL x
  refine ⟨L, contDiff_iff_contDiffAt.2 fun x₀ => ?_, hexp, fun x hx => ?_⟩
  · have hev : ∀ᶠ x in 𝓝 x₀, L x = Complex.log (f x / f x₀) + L x₀ := by
      have hc : Continuous fun x => (L x - L x₀).im :=
        Complex.continuous_im.comp (L.continuous.sub continuous_const)
      filter_upwards [hc.continuousAt.eventually_mem (Ioo_mem_nhds
        (by simp [Real.pi_pos] : -Real.pi < (L x₀ - L x₀).im)
        (by simp [Real.pi_pos] : (L x₀ - L x₀).im < Real.pi))] with x hx
      rw [← hexp x, ← hexp x₀, ← Complex.exp_sub, Complex.log_exp hx.1 hx.2.le, sub_add_cancel]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h : f x₀ / f x₀ ∈ Complex.slitPlane := by
      rw [div_self (h0 x₀)]
      exact Complex.one_mem_slitPlane
    exact (ContDiffAt.comp x₀ ((Complex.contDiffAt_log (n := ∞) h).restrict_scalars ℝ)
      (hf.contDiffAt.div_const (f x₀))).add contDiffAt_const
  · have hsub : (L '' offBox p q).Subsingleton := by
      have hc : (Set.range fun n : ℤ => (n : ℂ) * (2 * Real.pi * Complex.I)).Countable :=
        Set.countable_range _
      refine hc.isTotallyDisconnected _ ?_
        ((isPreconnected_offBox p q).image _ L.continuous.continuousOn)
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (by rw [hexp, h1 u hu] : Complex.exp (L u) = 1)
      exact ⟨n, hn.symm⟩
    exact (hsub (mem_image_of_mem L hx) (mem_image_of_mem L hp)).trans hL0

/-- Over the plane a nonvanishing family of vectors of `ℂ^n`, `n ≥ 2`, misses the real line of
some vector with first coordinate of positive real part. -/
theorem exists_notMem_realLines {k : ℕ} {v : ℝ × ℝ → Fin (k + 2) → ℂ}
    (hv : ∀ i, ContDiff ℝ ∞ fun x => v x i) :
    ∃ u : Fin (k + 2) → ℂ, (∀ x, ∀ c : ℝ, c • v x ≠ u) ∧ 1 / 2 < (u 0).re := by
  set f : (ℝ × ℝ) × ℝ → Fin (k + 2) → ℂ := fun a => a.2 • v a.1 with hf
  have hfs : ContDiff ℝ 1 f :=
    contDiff_snd.smul ((contDiff_pi.2 fun i => (hv i).of_le (by simp)).comp contDiff_fst)
  have hd : Dense (range f)ᶜ := hfs.dense_compl_range_of_finrank_lt_finrank (by
    rw [finrank_prod, finrank_prod, finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, finrank_self, Complex.finrank_real_complex, smul_eq_mul]
    omega)
  have ho : IsOpen {u : Fin (k + 2) → ℂ | 1 / 2 < (u 0).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_apply 0))
  obtain ⟨u, hu2, hu1⟩ := hd.exists_mem_open ho ⟨Pi.single 0 1, by norm_num⟩
  exact ⟨u, fun x c h => hu2 ⟨(x, c), h⟩, hu1⟩

/-- Adding a block one in front of a matrix. -/
def oneBlock {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j)
    (fun i' => Fin.cases 0 (fun j' => M i' j') j) i

/-- The determinant does not change. -/
theorem det_oneBlock {k : ℕ} (M : Matrix (Fin k) (Fin k) ℂ) : (oneBlock M).det = M.det := by
  rw [det_succ_column_zero, Fin.sum_univ_succ]
  have h : (oneBlock M).submatrix (Fin.succAbove 0) Fin.succ = M := by ext i j; simp [oneBlock]
  rw [h]
  simp [oneBlock]

/-- The block of the identity is the identity. -/
theorem oneBlock_one {k : ℕ} : oneBlock (1 : Matrix (Fin k) (Fin k) ℂ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
    simp [oneBlock, one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- **Null homotopy over the plane.**  A smooth family of invertible matrices equal to one
outside a rectangle is joined to the identity by smooth invertible families equal to one there. -/
theorem exists_planeHomotopy (p q : ℝ × ℝ) :
    ∀ (d : ℕ) (L : ℝ × ℝ → Matrix (Fin d) (Fin d) ℂ),
    (∀ i j, ContDiff ℝ ∞ fun x => L x i j) → (∀ x, (L x).det ≠ 0) →
    (∀ x ∈ offBox p q, L x = 1) →
    ∃ P : ℝ × ℝ × ℝ → Matrix (Fin d) (Fin d) ℂ,
      (∀ i j, ContDiff ℝ ∞ fun a => P a i j) ∧ (∀ a, (P a).det ≠ 0) ∧
      (∀ x, P (0, x) = 1) ∧ (∀ x, P (1, x) = L x) ∧ ∀ s, ∀ x ∈ offBox p q, P (s, x) = 1
  | 0, L, _, _, _ =>
    ⟨fun _ => 1, fun i => i.elim0, fun _ => by simp, fun _ => rfl,
      fun _ => Subsingleton.elim _ _, fun _ _ _ => rfl⟩
  | 1, L, hL, hdet, hoff => by
    obtain ⟨g, hg, hgf, hg0⟩ := exists_log_of_box (p := p) (q := q) (hL 0 0)
      (fun x h => hdet x (by rw [det_fin_one]; exact h)) (fun x hx => by simp [hoff x hx])
    refine ⟨fun a => diagonal fun _ => Complex.exp ((a.1 : ℂ) * g a.2), fun i j => ?_,
      fun a => by simp [Complex.exp_ne_zero], fun x => by simp, fun x => ?_,
      fun s x hx => by simp [hg0 x hx]⟩
    · simpa [diagonal_apply, Subsingleton.elim i j] using
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul (hg.comp contDiff_snd)).cexp
    · ext i j
      simp [Subsingleton.elim i 0, Subsingleton.elim j 0, hgf]
  | k + 2, L, hL, hdet, hoff => by
    set e : Fin (k + 2) → ℂ := Pi.single 0 1 with he
    set v : ℝ × ℝ → Fin (k + 2) → ℂ := fun x i => L x i 0 with hv
    have hv0 : ∀ x, v x ≠ 0 := fun x h =>
      hdet x (det_eq_zero_of_column_eq_zero 0 fun i => congrFun h i)
    have hvS : ∀ x ∈ offBox p q, v x = e := fun x hx => by
      ext i; simp [hv, he, hoff x hx, one_apply, Pi.single_apply]
    obtain ⟨u, hu, hu0⟩ := exists_notMem_realLines (fun i => hL i 0)
    set D : ℝ × ℝ → ℝ := fun x => (star (v x - e) ⬝ᵥ (v x - e)).re with hD
    set w : ℝ × ℝ → Fin (k + 2) → ℂ := fun x =>
      e + Real.smoothTransition (4 * D x) • (u - e) with hw
    have hws : ∀ i, ContDiff ℝ ∞ fun x => w x i := fun i => by
      simp only [hw, hD, Pi.add_apply, Pi.smul_apply]
      exact contDiff_const.add (((Real.smoothTransition.contDiff.comp
        (contDiff_const.mul (Complex.reCLM.contDiff.comp
          (contDiff_star_dotProduct (fun j => (hL j 0).sub contDiff_const)
            fun j => (hL j 0).sub contDiff_const))))).smul contDiff_const)
    have hwS : ∀ x ∈ offBox p q, w x = e := fun x hx => by
      simp [hw, hD, hvS x hx, Real.smoothTransition.zero_of_nonpos le_rfl]
    have hwre : ∀ x, 1 / 2 < (w x 0).re := fun x => by
      have h0 := Real.smoothTransition.nonneg (4 * D x)
      have h1 := Real.smoothTransition.le_one (4 * D x)
      simp only [hw, he, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same,
        Complex.add_re, Complex.one_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.sub_re, zero_mul, sub_zero]
      rcases h0.lt_or_eq with h | h
      · nlinarith [mul_lt_mul_of_pos_left hu0 h]
      · rw [← h]; norm_num
    have hvre : ∀ x, 4 * D x < 1 → 1 / 2 < (v x 0).re := fun x hx => by
      have h : Complex.normSq (v x 0 - 1) ≤ D x := by
        simp only [hD, dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def,
          ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
        refine le_trans ?_ (Finset.single_le_sum (fun i _ => Complex.normSq_nonneg _)
          (Finset.mem_univ (0 : Fin (k + 2))))
        simp [he]
      rw [Complex.normSq_apply] at h
      simp only [Complex.sub_re, Complex.one_re] at h
      nlinarith [mul_self_nonneg (v x 0 - 1).im, mul_self_nonneg ((v x 0).re - 1)]
    have hseg1 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (1 - s) • v x + s • w x ≠ 0 := fun s hs x h => by
      by_cases hx : 4 * D x < 1
      · have h0 := congrArg (fun z : Fin (k + 2) → ℂ => (z 0).re) h
        simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Complex.add_re, Complex.real_smul,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, zero_mul,
          sub_zero] at h0
        nlinarith [hvre x hx, hwre x, hs.1, hs.2]
      · have hwu : w x = u := by
          simp [hw, Real.smoothTransition.one_of_one_le (not_lt.1 hx)]
        rw [hwu] at h
        rcases eq_or_ne s 0 with rfl | hs0
        · exact hv0 x (by simpa using h)
        · refine hu x (-((1 - s) / s)) ?_
          have h' : (1 - s) • v x = -(s • u) := eq_neg_of_add_eq_zero_left h
          rw [neg_smul, div_eq_inv_mul, mul_smul, h', smul_neg, neg_neg, inv_smul_smul₀ hs0]
    have hseg2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (1 - s) • w x + s • e ≠ 0 := fun s hs x h => by
      have h0 := congrArg (fun z : Fin (k + 2) → ℂ => (z 0).re) h
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, Complex.add_re, Complex.real_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, zero_mul,
        sub_zero, he, Pi.single_eq_same, mul_one] at h0
      nlinarith [hwre x, hs.1, hs.2]
    obtain ⟨T₁, hT₁, hT₁d, hT₁0, hT₁v, hT₁o⟩ := exists_carry_of_segment (K := Icc p q) isCompact_Icc
      (fun i => hL i 0) hws (fun x hx => (hvS x (mem_offBox_of_notMem hx)).trans
        (hwS x (mem_offBox_of_notMem hx)).symm) hseg1
    obtain ⟨T₂, hT₂, hT₂d, hT₂0, hT₂v, hT₂o⟩ := exists_carry_of_segment (K := Icc p q) isCompact_Icc
      hws (w := fun _ => e) (fun _ => contDiff_const)
      (fun x hx => hwS x (mem_offBox_of_notMem hx)) hseg2
    set T : ℝ × ℝ × ℝ → Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ := fun a => T₂ a * T₁ a with hT
    have hTs : ∀ i j, ContDiff ℝ ∞ fun a => T a i j := fun i j => by
      simp only [hT, Matrix.mul_apply]
      exact ContDiff.sum fun l _ => (hT₂ i l).mul (hT₁ l j)
    have hTd : ∀ a, (T a).det ≠ 0 := fun a => by
      rw [hT, det_mul]; exact mul_ne_zero (hT₂d a) (hT₁d a)
    have hTo : ∀ s, ∀ x ∈ offBox p q, T (s, x) = 1 := fun s x hx => by
      simp [hT, hT₁o s x ((hvS x hx).trans (hwS x hx).symm), hT₂o s x (hwS x hx)]
    set L' : ℝ × ℝ → Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ := fun x => T (1, x) * L x with hL'
    have hcol : ∀ x i, L' x i 0 = e i := fun x i => by
      have h : T (1, x) *ᵥ v x = e := by rw [hT, ← mulVec_mulVec, hT₁v, hT₂v]
      exact congrFun h i
    have hL's : ∀ i j, ContDiff ℝ ∞ fun x => L' x i j := fun i j => by
      simp only [hL', Matrix.mul_apply]
      exact ContDiff.sum fun l _ =>
        ((hTs i l).comp (contDiff_const.prodMk contDiff_id)).mul (hL l j)
    have hL'S : ∀ x ∈ offBox p q, L' x = 1 := fun x hx => by simp [hL', hTo 1 x hx, hoff x hx]
    set M : ℝ × ℝ → Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun x =>
      (L' x).submatrix Fin.succ Fin.succ with hM
    have hMdet : ∀ x, (M x).det = (L' x).det := fun x => by
      rw [det_succ_column_zero (L' x), Fin.sum_univ_succ]
      simp [hM, hcol, he, Fin.succ_ne_zero]
    obtain ⟨P, hPs, hPd, hP0, hP1, hPS⟩ := exists_planeHomotopy p q (k + 1) M
      (fun i j => hL's i.succ j.succ)
      (fun x => by rw [hMdet, hL', det_mul]; exact mul_ne_zero (hTd _) (hdet x))
      (fun x hx => by
        rw [hM]; simp only [hL'S x hx]; exact submatrix_one _ (Fin.succ_injective _))
    set r : ℝ × ℝ → Fin (k + 2) → ℂ := fun x => Fin.cases 0 (fun j => L' x 0 j.succ) with hr
    set S : ℝ × ℝ × ℝ → Matrix (Fin (k + 2)) (Fin (k + 2)) ℂ := fun a =>
      1 + vecMulVec ((a.1 : ℂ) • e) (r a.2) with hS
    have hSd : ∀ a, (S a).det = 1 := fun a => by
      simp only [hS]
      rw [vecMulVec_eq Unit, det_one_add_replicateCol_mul_replicateRow]
      simp [he, hr]
    have hrow : ∀ x, oneBlock (M x) * S (1, x) = L' x := fun x => by
      have hXe : oneBlock (M x) *ᵥ e = e := by
        ext i
        refine Fin.cases ?_ (fun i' => ?_) i <;> simp [he, oneBlock, Fin.succ_ne_zero]
      simp only [hS, Complex.ofReal_one, one_smul, mul_add, mul_one, mul_vecMulVec, hXe]
      ext i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;>
        simp [oneBlock, hr, he, hM, hcol, Fin.succ_ne_zero, vecMulVec_apply]
    have hrS : ∀ x ∈ offBox p q, r x = 0 := fun x hx => by
      ext i
      refine Fin.cases ?_ (fun i' => ?_) i <;>
        simp [hr, hL'S x hx, one_apply, (Fin.succ_ne_zero _).symm]
    have hrs : ∀ j, ContDiff ℝ ∞ fun x => r x j := fun j => by
      refine Fin.cases ?_ (fun j' => ?_) j <;> simp only [hr, Fin.cases_zero, Fin.cases_succ]
      · exact contDiff_const
      · exact hL's 0 j'.succ
    refine ⟨fun a => (T a)⁻¹ * (oneBlock (P a) * S a), ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [Matrix.mul_apply]
      refine ContDiff.sum fun l _ => (CR.contDiff_matrix_inv hTs hTd i l).mul
        (ContDiff.sum fun m _ => ?_)
      refine ContDiff.mul ?_ ?_
      · refine Fin.cases ?_ (fun i' => ?_) l <;> refine Fin.cases ?_ (fun j' => ?_) m <;>
          simp only [oneBlock, of_apply, Fin.cases_zero, Fin.cases_succ]
        all_goals first | exact contDiff_const | exact hPs _ _
      · simp only [hS, Matrix.add_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
        exact contDiff_const.add (((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
          contDiff_const).mul ((hrs j).comp contDiff_snd))
    · intro a
      simp only [det_mul, det_oneBlock, hSd, mul_one, det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_ne_zero (inv_ne_zero (hTd a)) (hPd a)
    · intro x
      simp [hT, hT₁0, hT₂0, hP0, oneBlock_one, hS]
    · intro x
      simp only [hP1, hrow]
      simp only [hL']
      rw [← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hTd (1, x))), Matrix.one_mul]
    · intro s x hx
      simp [hTo s x hx, hPS s x hx, oneBlock_one, hS, hrS x hx]

end FloerAnalysis.Orientation
