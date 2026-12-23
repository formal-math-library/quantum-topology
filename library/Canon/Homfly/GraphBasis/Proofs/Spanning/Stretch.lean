/-
Stretching a part of a column along its height.
-/
import Canon.Homfly.GraphBasis.Proofs.Spanning.Drawable
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.RibbonGraph.DiagramMap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Stretching along the height

Increasing values at finitely many numbers are taken by a smooth function with positive
derivative that is a translation before and after them.  So a part of a column in space is
stretched along its height by a diffeomorphism of space supported in a thinner column.

## Main results

* `SkeinStructure.GraphBasis.exists_strictMono_through`: the function of a variable.
* `SkeinStructure.GraphBasis.exists_stretch_column`: the diffeomorphism of space.
-/

open Set Function Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

namespace SkeinStructure.GraphBasis

/-- The ramp `s ↦ s · S (s / ε)` of the smooth transition `S` is increasing. -/
theorem monotone_mul_smoothTransition_div {ε : ℝ} (hε : 0 < ε) :
    Monotone fun s : ℝ => s * Real.smoothTransition (s / ε) := by
  intro s t hst
  show s * _ ≤ t * _
  rcases le_or_gt s 0 with hs | hs
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs hε.le), mul_zero]
    rcases le_or_gt t 0 with ht | ht
    · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hε.le), mul_zero]
    · exact mul_nonneg ht.le (Real.smoothTransition.nonneg _)
  · exact mul_le_mul hst (Real.smoothTransition.monotone (div_le_div_of_nonneg_right hst hε.le))
      (Real.smoothTransition.nonneg _) (hs.le.trans hst)

/-- **Increasing values at increasing numbers** are taken by a smooth function with positive
derivative that is a translation before and after these numbers. -/
theorem exists_strictMono_through {n : ℕ} (x y : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hy : StrictMono y) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ (∀ t, 0 < deriv f t) ∧ (∀ i, f (x i) = y i) ∧
      (∀ t ≤ x 0 - ε, f t = t + (y 0 - x 0)) ∧
      ∀ t, x (Fin.last n) + ε ≤ t → f t = t + (y (Fin.last n) - x (Fin.last n)) := by
  have hdx : ∀ i : Fin n, 0 < x i.succ - x i.castSucc := fun i => sub_pos.2 (hx i.castSucc_lt_succ)
  have hdy : ∀ i : Fin n, 0 < y i.succ - y i.castSucc := fun i => sub_pos.2 (hy i.castSucc_lt_succ)
  set c : Fin n → ℝ := fun i =>
    min 1 ((y i.succ - y i.castSucc) / (x i.succ - x i.castSucc)) with hc
  set l : ℝ := ∏ i, c i with hl_def
  have hcpos : ∀ i, 0 < c i := fun i => lt_min one_pos (div_pos (hdy i) (hdx i))
  have hl : 0 < l := Finset.prod_pos fun i _ => hcpos i
  have hlc : ∀ i, l ≤ c i := fun i => by
    rw [hl_def, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact mul_le_of_le_one_right (hcpos i).le
      (Finset.prod_le_one (fun j _ => (hcpos j).le) fun j _ => min_le_left _ _)
  have hl1 : l ≤ 1 := Finset.prod_le_one (fun j _ => (hcpos j).le) fun j _ => min_le_left _ _
  set w : Fin n → ℝ := fun i =>
    (y i.succ - y i.castSucc) - l * (x i.succ - x i.castSucc) with hw
  have hw0 : ∀ i, 0 ≤ w i := fun i => sub_nonneg.2
    ((le_div_iff₀ (hdx i)).1 ((hlc i).trans (min_le_right _ _)))
  set P : ℝ → Fin n → ℝ := fun t i =>
    w i * Real.smoothTransition ((t - x i.castSucc) / (x i.succ - x i.castSucc)) with hP
  set m : ℝ → ℝ := fun t => ∑ i, P t i +
    (1 - l) * ((t - x (Fin.last n)) * Real.smoothTransition ((t - x (Fin.last n)) / ε) -
      (x 0 - t) * Real.smoothTransition ((x 0 - t) / ε)) with hm
  have hmsmooth : ContDiff ℝ ∞ m := by
    have hS : ∀ a b : ℝ, ContDiff ℝ ∞ fun t => Real.smoothTransition ((t - a) / b) := fun a b =>
      Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const b)
    refine (ContDiff.sum fun i _ => contDiff_const.mul (hS _ _)).add
      (contDiff_const.mul (((contDiff_id.sub contDiff_const).mul (hS _ _)).sub
        ((contDiff_const.sub contDiff_id).mul ?_)))
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const ε)
  have hmono : Monotone m := fun s t hst => by
    refine add_le_add (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (sub_le_sub_right hst _) (hdx i).le)) (hw0 i))
      (mul_le_mul_of_nonneg_left (sub_le_sub
        (monotone_mul_smoothTransition_div hε (sub_le_sub_right hst _))
        (monotone_mul_smoothTransition_div hε (sub_le_sub_left hst _))) (sub_nonneg.2 hl1))
  have hsum : ∀ j : Fin (n + 1), ∑ i, P (x j) i =
      y j - y 0 - l * (x j - x 0) := by
    intro j
    have h1 : ∀ i : Fin n, P (x j) i = if i.castSucc < j then w i else 0 := fun i => by
      split_ifs with h
      · show w i * _ = _
        rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (hdx i)).2 (by
          linarith [hx.monotone (Fin.castSucc_lt_iff_succ_le.1 h)])), mul_one]
      · show w i * _ = _
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 (hx.monotone (not_lt.1 h))) (hdx i).le), mul_zero]
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    clear h1
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      have h2 : ∀ i : Fin n, (if i.castSucc < j.succ then w i else 0) =
          (if i.castSucc < j.castSucc then w i else 0) + if i = j then w i else 0 := fun i => by
        rcases lt_trichotomy i j with h | h | h
        · simp [h.ne, Fin.castSucc_lt_succ_iff.2 h.le, h]
        · simp [h]
        · simp [h.ne', not_lt.2 h.le, Fin.castSucc_lt_succ_iff, not_le.2 h]
      rw [Finset.sum_congr rfl fun i _ => h2 i, Finset.sum_add_distrib, ih,
        Finset.sum_ite_eq' Finset.univ j w, if_pos (Finset.mem_univ j), hw]
      ring
  have hin : ∀ j, m (x j) = y j - y 0 - l * (x j - x 0) := fun j => by
    show _ + _ = _
    rw [hsum, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (hx.monotone (Fin.le_last j))) hε.le),
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (hx.monotone (Fin.zero_le j))) hε.le)]
    ring
  have hd : ∀ t, HasDerivAt (fun t => y 0 + l * (t - x 0) + m t) (l + deriv m t) t := fun t => by
    have h := ((((hasDerivAt_id t).sub_const (x 0)).const_mul l).const_add (y 0)).add
      (hmsmooth.differentiable (by simp) t).hasDerivAt
    rwa [mul_one] at h
  refine ⟨fun t => y 0 + l * (t - x 0) + m t, ?_, fun t => ?_, fun i => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · exact (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))).add hmsmooth
  · rw [(hd t).deriv]
    exact add_pos_of_pos_of_nonneg hl hmono.deriv_nonneg
  · show _ + m (x i) = _
    rw [hin]
    ring
  · have h0 : x 0 ≤ x (Fin.last n) := hx.monotone (Fin.zero_le _)
    have hs : ∑ i, P t i = 0 := Finset.sum_eq_zero fun i _ => by
      show w i * _ = _
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith [hx.monotone (Fin.zero_le i.castSucc)]) (hdx i).le), mul_zero]
    show _ + (∑ i, P t i + _) = _
    rw [hs, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith) hε.le),
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by linarith))]
    ring
  · have h0 : x 0 ≤ x (Fin.last n) := hx.monotone (Fin.zero_le _)
    have hs : ∑ i, P t i = ∑ i, P (x (Fin.last n)) i := Finset.sum_congr rfl fun i _ => by
      have h := hx.monotone (Fin.le_last i.succ)
      show w i * _ = w i * _
      rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (hdx i)).2 (by linarith)),
        Real.smoothTransition.one_of_one_le ((le_div_iff₀ (hdx i)).2 (by linarith))]
    show _ + (∑ i, P t i + _) = _
    rw [hs, hsum, Real.smoothTransition.zero_of_nonpos (x := (x 0 - t) / ε)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hε.le),
      Real.smoothTransition.one_of_one_le ((le_div_iff₀ hε).2 (by linarith))]
    ring

/-- A map of space with positive determinant on an open set is a local diffeomorphism there. -/
theorem isLocalDiffeomorphAt_of_det3_pos {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (hdet : ∀ p ∈ U, 0 < det3 (fderiv ℝ f p (1, 0, 0)) (fderiv ℝ f p (0, 1, 0))
      (fderiv ℝ f p (0, 0, 1))) {p : ℝ × ℝ × ℝ} (hp : p ∈ U) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f p := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hU.mem_nhds hp) fun y hy =>
      (hf.contDiffAt (hU.mem_nhds hy)).contMDiffAt) ?_
  rw [mfderiv_eq_fderiv]
  have hinj := injective_of_det3_pos _ (hdet p hp)
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ f p).toLinearMap)).1 hinj⟩

/-- **A part of a column stretched along its height.** -/
theorem exists_stretch_column {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hΨ : ContDiffOn ℝ ∞ Ψ U) (hinj : InjOn Ψ U)
    (hdet : ∀ p ∈ U, 0 < det3 (fderiv ℝ Ψ p (1, 0, 0)) (fderiv ℝ Ψ p (0, 1, 0))
      (fderiv ℝ Ψ p (0, 0, 1)))
    {lo hi a b a' b' r₀ r : ℝ} (ha : lo < a) (hab : a < b) (hb : b < hi) (ha' : lo < a')
    (hab' : a' < b') (hb' : b' < hi) (hr₀ : 0 ≤ r₀) (hr : r₀ < r)
    (hbox : {p : ℝ × ℝ × ℝ | |p.1 - 1 / 2| ≤ r ∧ |p.2.1 - 1 / 2| ≤ r ∧
      p.2.2 ∈ Icc lo hi} ⊆ U) :
    ∃ (g : ℝ → ℝ) (φ : SpaceDiffeo), ContDiff ℝ ∞ g ∧ (∀ t, 0 < deriv g t) ∧ g a = a' ∧
      g b = b' ∧ (∃ lo' hi', lo < lo' ∧ hi' < hi ∧ ∀ t ∉ Icc lo' hi', g t = t) ∧
      IsSupportedIn φ (Ψ '' {p | |p.1 - 1 / 2| < r ∧ |p.2.1 - 1 / 2| < r ∧ p.2.2 ∈ Ioo lo hi}) ∧
      ∃ V, IsOpen V ∧ V ⊆ U ∧ {p ∈ U | |p.1 - 1 / 2| ≤ r₀ ∧ |p.2.1 - 1 / 2| ≤ r₀} ⊆ V ∧
        ∀ p ∈ V, φ (Ψ p) = Ψ (p.1, p.2.1, g p.2.2) := by
  -- the function of the height
  set l₀ := (lo + min a a') / 2 with hl₀
  set h₀ := (max b b' + hi) / 2 with hh₀
  have hl₀a : lo < l₀ ∧ l₀ < a ∧ l₀ < a' := by
    have := min_le_left a a'; have := min_le_right a a'; have := lt_min ha ha'
    exact ⟨by linarith, by linarith, by linarith⟩
  have hh₀b : h₀ < hi ∧ b < h₀ ∧ b' < h₀ := by
    have := le_max_left b b'; have := le_max_right b b'; have := max_lt hb hb'
    exact ⟨by linarith, by linarith, by linarith⟩
  set ε := min (l₀ - lo) (hi - h₀) / 2 with hε_def
  have hε : 0 < ε := half_pos (lt_min (sub_pos.2 hl₀a.1) (sub_pos.2 hh₀b.1))
  have hεl := min_le_left (l₀ - lo) (hi - h₀)
  have hεh := min_le_right (l₀ - lo) (hi - h₀)
  have hsm : ∀ p q s t : ℝ, p < q → q < s → s < t → StrictMono ![p, q, s, t] := fun p q s t h₁ h₂
      h₃ => Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simpa
  obtain ⟨g, hgc, hg', hgv, hglo, hghi⟩ := exists_strictMono_through ![l₀, a, b, h₀]
    ![l₀, a', b', h₀] (hsm _ _ _ _ hl₀a.2.1 hab hh₀b.2.1) (hsm _ _ _ _ hl₀a.2.2 hab' hh₀b.2.2) hε
  have hglo' : ∀ t ≤ l₀ - ε, g t = t := fun t ht => (hglo t ht).trans (by simp)
  have hghi' : ∀ t, h₀ + ε ≤ t → g t = t := fun t ht => (hghi t ht).trans (by simp)
  have hgfix : ∀ t ∉ Icc (l₀ - ε) (h₀ + ε), g t = t := fun t ht => by
    rcases not_and_or.1 ht with h | h
    · exact hglo' t (not_le.1 h).le
    · exact hghi' t (not_le.1 h).le
  have hgm : StrictMono g := strictMono_of_deriv_pos hg'
  -- the cut-off of the plane
  set r₁ := (r₀ + r) / 2 with hr₁
  set r₂ := (r₁ + r) / 2 with hr₂
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨r₁, r₂, by linarith, by linarith⟩
  set β : ℝ × ℝ × ℝ → ℝ := fun p => χ p.1 * χ p.2.1 with hβ
  have hβ0 : ∀ p, 0 ≤ β p := fun p => mul_nonneg χ.nonneg χ.nonneg
  have hβ1 : ∀ p, β p ≤ 1 := fun p => mul_le_one₀ χ.le_one χ.nonneg χ.le_one
  set h : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    (p.1, p.2.1, p.2.2 + β p * (g p.2.2 - p.2.2)) with hh
  have hcχ : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have hhc : ContDiff ℝ ∞ h := by rw [hh, hβ]; fun_prop
  set C : Set (ℝ × ℝ × ℝ) :=
    Icc (1 / 2 - r₂) (1 / 2 + r₂) ×ˢ Icc (1 / 2 - r₂) (1 / 2 + r₂) ×ˢ Icc (l₀ - ε) (h₀ + ε)
    with hC_def
  set W : Set (ℝ × ℝ × ℝ) :=
    {p | |p.1 - 1 / 2| < r ∧ |p.2.1 - 1 / 2| < r ∧ p.2.2 ∈ Ioo lo hi} with hW_def
  have hC : IsCompact C := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hW : IsOpen W :=
    (isOpen_lt (f := fun p : ℝ × ℝ × ℝ => |p.1 - 1 / 2|) (g := fun _ => r) (by fun_prop)
      continuous_const).inter
    ((isOpen_lt (f := fun p : ℝ × ℝ × ℝ => |p.2.1 - 1 / 2|) (g := fun _ => r) (by fun_prop)
      continuous_const).inter (isOpen_Ioo.preimage continuous_snd.snd))
  have hWU : W ⊆ U := fun p hp => hbox ⟨hp.1.le, hp.2.1.le, hp.2.2.1.le, hp.2.2.2.le⟩
  have hCW : C ⊆ W := fun p hp => ⟨abs_lt.2 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    abs_lt.2 ⟨by linarith [hp.2.1.1], by linarith [hp.2.1.2]⟩,
    by linarith [hp.2.2.1], by linarith [hp.2.2.2]⟩
  have hid : ∀ p ∉ C, h p = p := fun p hp => by
    have h0 : β p * (g p.2.2 - p.2.2) = 0 := by
      by_cases h1 : p.1 ∈ Icc (1 / 2 - r₂) (1 / 2 + r₂)
      · by_cases h2 : p.2.1 ∈ Icc (1 / 2 - r₂) (1 / 2 + r₂)
        · rw [hgfix _ fun h3 => hp ⟨h1, h2, h3⟩, sub_self, mul_zero]
        · rw [hβ]
          simp only
          rw [χ.zero_of_le_dist (x := p.2.1) (by
            rw [Real.dist_eq]; exact (not_le.1 fun h' => h2 ⟨by linarith [(abs_le.1 h').1],
              by linarith [(abs_le.1 h').2]⟩).le), mul_zero, zero_mul]
      · rw [hβ]
        simp only
        rw [χ.zero_of_le_dist (x := p.1) (by
          rw [Real.dist_eq]; exact (not_le.1 fun h' => h1 ⟨by linarith [(abs_le.1 h').1],
            by linarith [(abs_le.1 h').2]⟩).le), zero_mul, zero_mul]
    show (p.1, p.2.1, p.2.2 + β p * (g p.2.2 - p.2.2)) = p
    rw [h0, add_zero]
  have hline : ∀ x y t, HasDerivAt (fun t => t + β (x, y, t) * (g t - t))
      (1 + χ x * χ y * (deriv g t - 1)) t := fun x y t =>
    (hasDerivAt_id' t).add ((((hgc.differentiable (by simp)) t).hasDerivAt.sub
      (hasDerivAt_id' t)).const_mul (χ x * χ y))
  have hpos : ∀ x y t, 0 < 1 + χ x * χ y * (deriv g t - 1) := fun x y t => by
    rcases (hβ0 (x, y, t)).eq_or_lt with he | he
    · have : χ x * χ y = 0 := he.symm
      rw [this]; norm_num
    · nlinarith [hβ1 (x, y, t), mul_pos he (hg' t)]
  have hmono : ∀ x y, StrictMono fun t => t + β (x, y, t) * (g t - t) := fun x y =>
    strictMono_of_deriv_pos fun t => by rw [(hline x y t).deriv]; exact hpos x y t
  have hinjh : Injective h := fun p q e => by
    simp only [hh, Prod.mk.injEq] at e
    obtain ⟨e1, e2, e3⟩ := e
    refine Prod.ext e1 (Prod.ext e2 ((hmono p.1 p.2.1).injective ?_))
    convert e3 using 2
    simp [hβ, e1, e2]
  have hdeth : ∀ p, 0 < det3 (fderiv ℝ h p (1, 0, 0)) (fderiv ℝ h p (0, 1, 0))
      (fderiv ℝ h p (0, 0, 1)) := fun p => by
    set L := fderiv ℝ (fun p : ℝ × ℝ × ℝ => p.2.2 + β p * (g p.2.2 - p.2.2)) p
    have hd3 : HasFDerivAt (fun p : ℝ × ℝ × ℝ => p.2.2 + β p * (g p.2.2 - p.2.2)) L p :=
      ((hhc.snd.snd).differentiable (by simp) p).hasFDerivAt
    have hd := hasFDerivAt_fst.prodMk ((hasFDerivAt_fst.comp p hasFDerivAt_snd).prodMk hd3)
    have hl : HasDerivAt (fun t : ℝ => ((p.1, p.2.1, t) : ℝ × ℝ × ℝ)) (0, 0, 1) p.2.2 :=
      (hasDerivAt_const p.2.2 p.1).prodMk
        ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
    have hD : L (0, 0, 1) = 1 + χ p.1 * χ p.2.1 * (deriv g p.2.2 - 1) :=
      (hd3.comp_hasDerivAt_of_eq p.2.2 hl rfl).unique (hline p.1 p.2.1 p.2.2)
    rw [show fderiv ℝ h p = _ from hd.fderiv]
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd', det3]
    rw [hD]
    nlinarith [hpos p.1 p.2.1 p.2.2]
  have hmaps : MapsTo h W W := fun p hp => by
    refine ⟨hp.1, hp.2.1, ?_⟩
    have h1 := hgm hp.2.2.1
    have h2 := hgm hp.2.2.2
    rw [hglo' lo (by linarith)] at h1
    rw [hghi' hi (by linarith)] at h2
    exact (convex_Ioo lo hi).add_smul_sub_mem hp.2.2 (show g p.2.2 ∈ Ioo lo hi from ⟨h1, h2⟩)
      ⟨hβ0 p, hβ1 p⟩
  have hsurjh : W ⊆ h '' W := fun p hp => by
    have hlo : lo + β (p.1, p.2.1, lo) * (g lo - lo) = lo := by
      simp [hglo' lo (by linarith)]
    have hhi : hi + β (p.1, p.2.1, hi) * (g hi - hi) = hi := by
      simp [hghi' hi (by linarith)]
    obtain ⟨t, ht, he⟩ := intermediate_value_Ioo (hp.2.2.1.trans hp.2.2.2).le
      (fun t _ => (hline p.1 p.2.1 t).continuousAt.continuousWithinAt)
      (show p.2.2 ∈ Ioo _ _ by rw [hlo, hhi]; exact hp.2.2)
    exact ⟨(p.1, p.2.1, t), ⟨hp.1, hp.2.1, ht⟩, Prod.ext rfl (Prod.ext rfl he)⟩
  have hq : ∀ z ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Ψ z :=
    fun z hz => isLocalDiffeomorphAt_of_det3_pos hU hΨ hdet (hWU hz)
  have hqi : InjOn Ψ W := hinj.mono hWU
  set F := Manifold.implantOn Ψ W h with hF
  have hloc : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ F :=
    Manifold.isLocalDiffeomorphAt_implantOn hW hq hqi hC hCW (fun z =>
      isLocalDiffeomorphAt_of_det3_pos isOpen_univ hhc.contDiffOn (fun p _ => hdeth p)
        (mem_univ z)) hid hmaps
  have hbij : Bijective F := ⟨Manifold.injective_implantOn hqi hinjh hmaps, fun x => by
    by_cases hx : x ∈ Ψ '' W
    · obtain ⟨z, hz, rfl⟩ := hx
      obtain ⟨z', hz', rfl⟩ := hsurjh hz
      exact ⟨Ψ z', Manifold.implantOn_apply hqi h hz'⟩
    · exact ⟨x, Manifold.implantOn_of_notMem h hx⟩⟩
  have hΨC : IsClosed (Ψ '' C) := Manifold.isClosed_image_of_isLocalDiffeomorphAt hq hC hCW
  refine ⟨g, hloc.diffeomorphOfBijective hbij, hgc, hg', by simpa using hgv 1,
    by simpa using hgv 2, ⟨l₀ - ε, h₀ + ε, by linarith, by linarith, hgfix⟩, ?_, ?_⟩
  · refine ⟨fun x => ?_, Ψ '' C, hC.image_of_continuousOn (hΨ.continuousOn.mono
      (hCW.trans hWU)), image_mono hCW, fun x hx => Manifold.implantOn_of_notMem_image hqi hid hx⟩
    show 0 < det3 (fderiv ℝ F x (1, 0, 0)) (fderiv ℝ F x (0, 1, 0)) (fderiv ℝ F x (0, 0, 1))
    by_cases hx : x ∈ Ψ '' W
    · obtain ⟨z, hz, rfl⟩ := hx
      have hΨd : ∀ w ∈ W, DifferentiableAt ℝ Ψ w := fun w hw =>
        ((hΨ.contDiffAt (hU.mem_nhds (hWU hw))).differentiableAt (by simp))
      have hFd : DifferentiableAt ℝ F (Ψ z) :=
        (hloc (Ψ z)).contMDiffAt.contDiffAt.differentiableAt (by simp)
      have he : F ∘ Ψ =ᶠ[𝓝 z] Ψ ∘ h := eventually_of_mem (hW.mem_nhds hz) fun w hw =>
        Manifold.implantOn_apply hqi h hw
      have hc := he.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp z hFd (hΨd z hz),
        fderiv_comp z (hΨd _ (hmaps hz)) (hhc.differentiable (by simp) z)] at hc
      have e : ∀ v, fderiv ℝ F (Ψ z) (fderiv ℝ Ψ z v) = fderiv ℝ Ψ (h z) (fderiv ℝ h z v) :=
        fun v => congrArg (fun L => L v) hc
      have hdd := det3_map (fderiv ℝ F (Ψ z)) (fderiv ℝ Ψ z (1, 0, 0)) (fderiv ℝ Ψ z (0, 1, 0))
        (fderiv ℝ Ψ z (0, 0, 1))
      rw [e, e, e, det3_map] at hdd
      exact pos_of_mul_pos_left (hdd ▸ mul_pos (hdet _ (hWU (hmaps hz))) (hdeth z))
        (hdet z (hWU hz)).le
    · have he : F =ᶠ[𝓝 x] id := eventually_of_mem
        (hΨC.isOpen_compl.mem_nhds fun h' => hx (image_mono hCW h')) fun y hy =>
          Manifold.implantOn_of_notMem_image hqi hid hy
      rw [he.fderiv_eq, fderiv_id]
      norm_num [det3]
  refine ⟨U ∩ {p | |p.1 - 1 / 2| < r₁ ∧ |p.2.1 - 1 / 2| < r₁}, hU.inter
    ((isOpen_lt (f := fun p : ℝ × ℝ × ℝ => |p.1 - 1 / 2|) (g := fun _ => r₁) (by fun_prop)
      continuous_const).inter (isOpen_lt (f := fun p : ℝ × ℝ × ℝ => |p.2.1 - 1 / 2|)
        (g := fun _ => r₁) (by fun_prop) continuous_const)),
    inter_subset_left, fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩,
    fun p hp => ?_⟩
  show F (Ψ p) = _
  by_cases hz : p.2.2 ∈ Ioo lo hi
  · rw [hF, Manifold.implantOn_apply hqi h (z := p)
      ⟨by linarith [hp.2.1], by linarith [hp.2.2], hz⟩]
    have e : β p = 1 := by
      rw [hβ]
      simp only
      rw [χ.one_of_mem_closedBall (x := p.1) (by
          rw [Metric.mem_closedBall, Real.dist_eq]; exact hp.2.1.le),
        χ.one_of_mem_closedBall (x := p.2.1) (by
          rw [Metric.mem_closedBall, Real.dist_eq]; exact hp.2.2.le), mul_one]
    simp only [hh, e, one_mul, add_sub_cancel]
  · rw [hgfix _ fun h' => hz ⟨by linarith [h'.1], by linarith [h'.2]⟩, Prod.mk.eta,
      hF, Manifold.implantOn_of_notMem]
    rintro ⟨w, hw, e⟩
    exact hz (hinj (hWU hw) hp.1 e ▸ hw.2.2)

end SkeinStructure.GraphBasis

end
