/-
Bootstrap of a quadratic equation of Dirac type in dimension four.
-/
import Canon.Lemmas.Analysis.DiracBootstrap.Embedding
import Canon.Lemmas.Analysis.DiracBootstrap.Interior
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Bootstrap of a quadratic equation

In dimension four let a family of smooth functions `u` solve
`∑ i, a i (∂ᵢ u) = c₀ + c₁ u + c₂ (u, u)` on an open set, with a system of Dirac type on the left.
If the family is bounded in the local norm of `L⁸` it is bounded in every local Sobolev norm.
The borderline term, the product of `u` and a derivative of top order, is absorbed by the
inequality of Gårding, since `L⁸` times `L⁴` controls it by an arbitrarily small multiple of one
more derivative.

## Main results

* `DiracSystem.IsDiracSystemOn.isBddSobolev_of_equation`: one more derivative for a linear
  equation with a coefficient that is bounded in `L⁸`.
* `DiracSystem.IsDiracSystemOn.isBddSobolev_of_quadratic`: every order for the quadratic equation.
-/

open MeasureTheory Set Module
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace DiracSystem

/-- A square times a square is a small multiple of the fourth power times the square plus a large
multiple of the latter. -/
theorem sq_mul_sq_le {δ : ℝ} (hδ : 0 < δ) (p q : ℝ) :
    p ^ 2 * q ^ 2 ≤ δ * (p ^ 4 * q ^ 2) + q ^ 2 / (4 * δ) := by
  have key : 0 ≤ q ^ 2 * (2 * δ * p ^ 2 - 1) ^ 2 / (4 * δ) := by positivity
  have e : q ^ 2 * (2 * δ * p ^ 2 - 1) ^ 2 / (4 * δ) =
      δ * (p ^ 4 * q ^ 2) + q ^ 2 / (4 * δ) - p ^ 2 * q ^ 2 := by
    field_simp
    ring
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F F₁ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
  {α : Type*} {ι : Type*} [Fintype ι] {b : Module.Basis ι ℝ E}
  {a : ι → E → F →L[ℝ] F} {g : ι → ι → E → ℝ} {U : Set E}

namespace IsDiracSystemOn

variable (h : IsDiracSystemOn b a g U) (hE : finrank ℝ E = 4)
include h hE

/-- A family `w` bounded in square mean whose image is bounded in square mean up to a product
with a family bounded in `L⁸` has derivatives bounded in square mean. -/
theorem isBddSobolev_one_of_equation {u : α → E → F₁} {w R : α → E → F}
    (hu : IsLocBdd μ 8 U u) (hw : IsBddSobolev μ b U 0 w) (hR : IsLocBdd μ 2 U R)
    {B : E → F₁ →L[ℝ] F →L[ℝ] F} (hB : ContinuousOn B U)
    (heq : ∀ n, ∀ x ∈ U, applySystem b a (w n) x = R n x + B x (u n x) (w n x)) :
    IsBddSobolev μ b U 1 w := by
  refine ⟨hw, fun i => ⟨fun n => contDiffOn_fderiv_apply h.isOpen (hw.1 n) _,
    fun n => (contDiffOn_fderiv_apply h.isOpen (hw.1 n) _).continuousOn, fun K hK hKU => ?_⟩⟩
  obtain ⟨χ, hχ, hχs, hχU, -, W, hW, hKW, hW1⟩ := exists_cutoff hK h.isOpen hKU
  set K' := tsupport χ with hK'def
  have hK' : IsCompact K' := hχs
  obtain ⟨C, hC0, hgard⟩ := exists_sum_integral_sq_le_on (μ := μ) h.isOpen hK' hχU b h.contDiffOn
    h.contDiffOn_form h.symm h.pos
  obtain ⟨S, hS0, hsob⟩ := exists_integral_pow_four_le (F := F) μ b hE
  obtain ⟨M, hM⟩ := hK'.exists_bound_of_continuousOn (E := F₁ →L[ℝ] F →L[ℝ] F) (hB.mono hχU)
  have hrest : IsLocBdd μ 2 U fun n x =>
      χ x • R n x + (∑ j, fderiv ℝ χ x (b j) • a j x) (w n x) := by
    refine ((hR.clm_apply (a := fun x => χ x • ContinuousLinearMap.id ℝ F)
      (hχ.continuous.continuousOn.smul continuousOn_const)).congr fun n x _ => by simp).add ?_
    exact hw.2.clm_apply (continuousOn_finsetSum _ fun j _ =>
      (contDiff_fderiv_apply hχ _).continuous.continuousOn.smul (h.contDiffOn j).continuousOn)
  obtain ⟨P, hP⟩ := hrest.2 K' hK' hχU
  obtain ⟨Q, hQ⟩ := hu.2 K' hK' hχU
  obtain ⟨Z, hZ⟩ := ((hw.2.clm_apply (a := fun x => χ x • ContinuousLinearMap.id ℝ F)
    (hχ.continuous.continuousOn.smul continuousOn_const)).congr (w := fun n x => χ x • w n x)
      fun n x _ => by simp).2 K' hK' hχU
  set q := max Q 0
  set δ : ℝ := 1 / (2 * (C * M ^ 2 * (q + S) + 1)) with hδdef
  have hden : 0 < 2 * (C * M ^ 2 * (q + S) + 1) := by positivity
  have hδ : 0 < δ := by positivity
  refine ⟨2 * C * (2 * P + M ^ 2 * Z / (2 * δ) + Z) + 1, fun n => ?_⟩
  set z : E → F := fun x => χ x • w n x with hz
  have hsm : ContDiff ℝ ∞ z := contDiff_smul_of_contDiffOn h.isOpen hχ hχU (hw.1 n)
  have hts : tsupport z ⊆ K' := tsupport_smul_subset_left χ (w n)
  have hzc : HasCompactSupport z := hχs.smul_right
  have hoff : ∀ x ∉ K', fderiv ℝ z x = 0 := fun x hx =>
    fderiv_of_notMem_tsupport ℝ fun hm => hx (hts hm)
  set D := ∑ j, ∫ x, ‖fderiv ℝ z x (b j)‖ ^ 2 ∂μ with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ => integral_nonneg fun x => by positivity
  have hint : ∀ {f : E → ℝ}, ContinuousOn f U → IntegrableOn f K' μ := fun hf =>
    (hf.mono hχU).integrableOn_compact hK'
  have cu : ContinuousOn (fun x => ‖u n x‖) U := (hu.1 n).norm
  have cz : ContinuousOn (fun x => ‖z x‖) U := hsm.continuous.norm.continuousOn
  have h8 : ∫ x in K', ‖u n x‖ ^ 4 * ‖z x‖ ^ 2 ∂μ ≤ (q + S) * (D + 1) / 2 := by
    have e : ∀ x, ‖u n x‖ ^ 4 * ‖z x‖ ^ 2 ≤
        (D + 1) / 2 * ‖u n x‖ ^ 8 + 1 / (2 * (D + 1)) * ‖z x‖ ^ 4 := fun x => by
      have key : 0 ≤ ((D + 1) * ‖u n x‖ ^ 4 - ‖z x‖ ^ 2) ^ 2 / (2 * (D + 1)) := by positivity
      have e : ((D + 1) * ‖u n x‖ ^ 4 - ‖z x‖ ^ 2) ^ 2 / (2 * (D + 1)) =
          (D + 1) / 2 * ‖u n x‖ ^ 8 + 1 / (2 * (D + 1)) * ‖z x‖ ^ 4 -
            ‖u n x‖ ^ 4 * ‖z x‖ ^ 2 := by
        field_simp
        ring
      linarith
    have i8 : IntegrableOn (fun x => (D + 1) / 2 * ‖u n x‖ ^ 8) K' μ :=
      (hint (cu.pow 8)).const_mul _
    have i4 : IntegrableOn (fun x => 1 / (2 * (D + 1)) * ‖z x‖ ^ 4) K' μ :=
      (hint (cz.pow 4)).const_mul _
    refine (setIntegral_mono (hint ((cu.pow 4).mul (cz.pow 2))) (i8.fun_add i4) e).trans ?_
    rw [integral_add i8 i4, integral_const_mul, integral_const_mul]
    have z4 : ∫ x in K', ‖z x‖ ^ 4 ∂μ ≤ S * (D + 1) ^ 2 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport fun hm => hx (hts hm)]]
      exact (hsob z (hsm.of_le (by simp)) hzc).trans (by gcongr; linarith)
    calc (D + 1) / 2 * ∫ x in K', ‖u n x‖ ^ 8 ∂μ + 1 / (2 * (D + 1)) * ∫ x in K', ‖z x‖ ^ 4 ∂μ
        ≤ (D + 1) / 2 * q + 1 / (2 * (D + 1)) * (S * (D + 1) ^ 2) := by
          gcongr
          exact (hQ n).trans (le_max_left _ _)
      _ = _ := by field_simp
  have hpt : ∀ x ∈ K', ‖applySystem b a z x‖ ^ 2 ≤
      2 * ‖χ x • R n x + (∑ j, fderiv ℝ χ x (b j) • a j x) (w n x)‖ ^ 2 +
        (2 * M ^ 2 * δ) * (‖u n x‖ ^ 4 * ‖z x‖ ^ 2) +
        (2 * M ^ 2 / (4 * δ)) * ‖z x‖ ^ 2 := fun x hx => by
    rw [hz, applySystem_smul h.isOpen hχ hχU (hw.1 n) x, heq n x (hχU hx), smul_add,
      ← map_smul (B x (u n x))]
    set s := χ x • R n x + (∑ j, fderiv ℝ χ x (b j) • a j x) (w n x)
    have h1 : ‖B x (u n x) (z x)‖ ≤ M * ‖u n x‖ * ‖z x‖ :=
      ((B x).le_opNorm₂ _ _).trans (by gcongr; exact hM x hx)
    rw [add_right_comm]
    have h2 := norm_add_le s (B x (u n x) (z x))
    have h3 := mul_le_mul_of_nonneg_left (sq_mul_sq_le hδ ‖u n x‖ ‖z x‖) (sq_nonneg M)
    have h4 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h6 := sq_nonneg (‖s‖ - ‖B x (u n x) (z x)‖)
    rw [mul_add, mul_div_assoc'] at h3
    have e : 2 * M ^ 2 / (4 * δ) * ‖z x‖ ^ 2 = 2 * (M ^ 2 * ‖z x‖ ^ 2 / (4 * δ)) := by ring
    rw [e]
    nlinarith
  have iL : IntegrableOn (fun x => ‖applySystem b a z x‖ ^ 2) K' μ := by
    refine hint (ContinuousOn.pow ?_ 2)
    exact (continuousOn_finsetSum _ fun j _ => (h.contDiffOn j).continuousOn.clm_apply
      (contDiff_fderiv_apply hsm _).continuous.continuousOn).norm
  have iS : IntegrableOn (fun x =>
      2 * ‖χ x • R n x + (∑ j, fderiv ℝ χ x (b j) • a j x) (w n x)‖ ^ 2) K' μ :=
    (hint ((hrest.1 n).norm.pow 2)).const_mul _
  have iU : IntegrableOn (fun x => (2 * M ^ 2 * δ) * (‖u n x‖ ^ 4 * ‖z x‖ ^ 2)) K' μ :=
    (hint ((cu.pow 4).mul (cz.pow 2))).const_mul _
  have iZ : IntegrableOn (fun x => (2 * M ^ 2 / (4 * δ)) * ‖z x‖ ^ 2) K' μ :=
    (hint (cz.pow 2)).const_mul _
  have hL : ∫ x, ‖∑ j, a j x (fderiv ℝ z x (b j))‖ ^ 2 ∂μ ≤
      2 * P + 2 * M ^ 2 * δ * ((q + S) * (D + 1) / 2) + 2 * M ^ 2 / (4 * δ) * Z := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K') fun x hx => by
      simp [hoff x hx]]
    refine (setIntegral_mono_on iL ((iS.fun_add iU).fun_add iZ) hK'.measurableSet hpt).trans ?_
    rw [integral_add (iS.fun_add iU) iZ, integral_add iS iU, integral_const_mul,
      integral_const_mul, integral_const_mul]
    gcongr
    · exact hP n
    · exact hZ n
  have hG : D ≤ C * (2 * P + 2 * M ^ 2 * δ * ((q + S) * (D + 1) / 2) +
      2 * M ^ 2 / (4 * δ) * Z + Z) := by
    refine (hgard z (hsm.of_le (WithTop.coe_le_coe.2 le_top)) hts).trans
      (mul_le_mul_of_nonneg_left (add_le_add hL ?_) hC0)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K') fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport fun hm => hx (hts hm)]]
    exact hZ n
  have hsmall : C * M ^ 2 * (q + S) * δ ≤ 1 / 2 := by
    rw [hδdef, mul_one_div, div_le_iff₀ hden]
    linarith
  have hDle : D ≤ 2 * C * (2 * P + M ^ 2 * Z / (2 * δ) + Z) + 1 := by
    have e : 2 * M ^ 2 / (4 * δ) * Z = M ^ 2 * Z / (2 * δ) := by ring
    rw [e] at hG
    nlinarith [mul_le_mul_of_nonneg_right hsmall (by linarith : (0 : ℝ) ≤ D + 1)]
  refine le_trans ?_ ((Finset.single_le_sum (f := fun j => ∫ x, ‖fderiv ℝ z x (b j)‖ ^ 2 ∂μ)
    (fun j _ => integral_nonneg fun x => by positivity) (Finset.mem_univ i)).trans hDle)
  refine le_of_eq_of_le (setIntegral_congr_fun hK.measurableSet fun x hx => ?_)
    (setIntegral_le_integral ?_ (ae_of_all _ fun x => by positivity))
  · have he : z =ᶠ[𝓝 x] w n :=
      Filter.eventually_of_mem (hW.mem_nhds (hKW hx)) fun y hy => by simp [hz, hW1 y hy]
    simp only [he.fderiv_eq]
  · exact ((contDiff_fderiv_apply hsm _).continuous.norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro hK' fun x hx => by simp [hoff x hx])

/-- A family `w` bounded to order `k` whose image is bounded to order `k` up to a product with a
family bounded in `L⁸` and to order `k + 1` is bounded to order `k + 1`. -/
theorem isBddSobolev_of_equation {k : ℕ} {u : α → E → F₁} {w R : α → E → F}
    (hu8 : IsLocBdd μ 8 U u) (hu : IsBddSobolev μ b U (k + 1) u) (hw : IsBddSobolev μ b U k w)
    (hR : IsBddSobolev μ b U k R) {B : E → F₁ →L[ℝ] F →L[ℝ] F} (hB : ContDiffOn ℝ ∞ B U)
    (heq : ∀ n, ∀ x ∈ U, applySystem b a (w n) x = R n x + B x (u n x) (w n x)) :
    IsBddSobolev μ b U (k + 1) w := by
  induction k generalizing w R with
  | zero => exact h.isBddSobolev_one_of_equation hE hu8 hw hR.2 hB.continuousOn heq
  | succ k ih =>
    have h1 := ih hu.of_succ hw.of_succ hR.of_succ heq
    refine ⟨hw.1, fun l => ?_⟩
    refine ih hu.of_succ (h1.deriv l) (R := fun n x => fderiv ℝ (R n) x (b l) +
        (∑ i, (-fderiv ℝ (a i) x (b l)) (fderiv ℝ (w n) x (b i))) +
        fderiv ℝ B x (b l) (u n x) (w n x) + B x (fderiv ℝ (u n) x (b l)) (w n x)) ?_
      fun n x hx => ?_
    · exact (((hR.deriv l).add h.isOpen (IsBddSobolev.sum h.isOpen Finset.univ fun i _ =>
        (h1.deriv i).clm_apply h.isOpen
          (contDiffOn_fderiv_apply h.isOpen (h.contDiffOn i) (b l)).neg)).add h.isOpen
        (hu.of_succ.bilinear h.isOpen hE h1 (contDiffOn_fderiv_apply h.isOpen hB (b l)))).add
          h.isOpen ((hu.deriv l).bilinear h.isOpen hE h1 hB)
    · rw [applySystem_fderiv h.isOpen h.contDiffOn (hw.contDiffOn n) hx]
      have hev : applySystem b a (w n) =ᶠ[𝓝 x] fun y => R n y + B y (u n y) (w n y) :=
        Filter.eventually_of_mem (h.isOpen.mem_nhds hx) (heq n)
      have hd : ∀ {f : E → F}, ContDiffOn ℝ ∞ f U → DifferentiableAt ℝ f x := fun hf =>
        (hf.differentiableOn (by simp)).differentiableAt (h.isOpen.mem_nhds hx)
      rw [hev.fderiv_eq, fderiv_fun_add (hd (hR.contDiffOn n))
          (hd ((hB.clm_apply (hu.contDiffOn n)).clm_apply (hw.contDiffOn n))), add_apply,
        fderiv_clm_apply_on h.isOpen (hB.clm_apply (hu.contDiffOn n)) (hw.contDiffOn n) hx,
        fderiv_clm_apply_on h.isOpen hB (hu.contDiffOn n) hx, add_apply]
      abel

/-- Solutions of the quadratic equation, with inhomogeneous terms bounded in every local Sobolev
norm, that are bounded in the local norm of `L⁸` are bounded in every local Sobolev norm. -/
theorem isBddSobolev_of_quadratic {u : α → E → F} (hu : ∀ n, ContDiffOn ℝ ∞ (u n) U)
    (hu8 : IsLocBdd μ 8 U u) {R : α → E → F} {c₁ : E → F →L[ℝ] F} {c₂ : E → F →L[ℝ] F →L[ℝ] F}
    (hR : ∀ k, IsBddSobolev μ b U k R) (h₁ : ContDiffOn ℝ ∞ c₁ U) (h₂ : ContDiffOn ℝ ∞ c₂ U)
    (heq : ∀ n, ∀ x ∈ U,
      applySystem b a (u n) x = R n x + c₁ x (u n x) + c₂ x (u n x) (u n x)) (k : ℕ) :
    IsBddSobolev μ b U k u := by
  have hzero : IsBddSobolev μ b U 0 u := ⟨hu, hu8.mono_exponent (by norm_num)⟩
  have hone : IsBddSobolev μ b U 1 u := by
    refine h.isBddSobolev_one_of_equation hE hu8 hzero (R := fun n x => R n x + c₁ x (u n x))
      ?_ h₂.continuousOn heq
    exact (hR 0).2.add (hzero.2.clm_apply h₁.continuousOn)
  suffices hk : ∀ m, IsBddSobolev μ b U (m + 1) u from (hk k).of_succ
  intro m
  induction m with
  | zero => exact hone
  | succ m ih =>
    refine ⟨ih.1, fun l => ?_⟩
    refine h.isBddSobolev_of_equation hE hu8 ih (ih.deriv l)
      (B := fun x => c₂ x + (c₂ x).flip) (R := fun n x => fderiv ℝ (R n) x (b l) +
        fderiv ℝ c₁ x (b l) (u n x) + c₁ x (fderiv ℝ (u n) x (b l)) +
        fderiv ℝ c₂ x (b l) (u n x) (u n x) +
        ∑ i, (-fderiv ℝ (a i) x (b l)) (fderiv ℝ (u n) x (b i))) ?_
      (h₂.add (contDiffOn_clm_apply.2 fun p => contDiffOn_clm_apply.2 fun q =>
        (h₂.clm_apply contDiffOn_const).clm_apply contDiffOn_const)) fun n x hx => ?_
    · exact (((((hR (m + 1)).deriv l).add
        h.isOpen (ih.of_succ.clm_apply h.isOpen (contDiffOn_fderiv_apply h.isOpen h₁ (b l)))).add
        h.isOpen ((ih.deriv l).clm_apply h.isOpen h₁)).add h.isOpen
        (ih.bilinear h.isOpen hE ih (contDiffOn_fderiv_apply h.isOpen h₂ (b l)))).add h.isOpen
        (IsBddSobolev.sum h.isOpen Finset.univ fun i _ => (ih.deriv i).clm_apply h.isOpen
          (contDiffOn_fderiv_apply h.isOpen (h.contDiffOn i) (b l)).neg)
    · rw [applySystem_fderiv h.isOpen h.contDiffOn (hu n) hx]
      have hev : applySystem b a (u n) =ᶠ[𝓝 x] fun y => R n y + c₁ y (u n y) + c₂ y (u n y) (u n y) :=
        Filter.eventually_of_mem (h.isOpen.mem_nhds hx) (heq n)
      have hd : ∀ {f : E → F}, ContDiffOn ℝ ∞ f U → DifferentiableAt ℝ f x := fun hf =>
        (hf.differentiableOn (by simp)).differentiableAt (h.isOpen.mem_nhds hx)
      rw [hev.fderiv_eq, fderiv_fun_add (hd (((hR 0).contDiffOn n).add (h₁.clm_apply (hu n))))
          (hd ((h₂.clm_apply (hu n)).clm_apply (hu n))), add_apply,
        fderiv_fun_add (hd ((hR 0).contDiffOn n)) (hd (h₁.clm_apply (hu n))), add_apply,
        fderiv_clm_apply_on h.isOpen (h₂.clm_apply (hu n)) (hu n) hx,
        fderiv_clm_apply_on h.isOpen h₂ (hu n) hx, fderiv_clm_apply_on h.isOpen h₁ (hu n) hx]
      simp only [neg_apply, add_apply, ContinuousLinearMap.flip_apply]
      abel

end IsDiracSystemOn

end DiracSystem
