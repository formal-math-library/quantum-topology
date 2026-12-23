/-
A band along two parallels joined by corners.
-/
import Canon.Bridge.Proofs.Waldhausen.BandOfCurve
import Canon.Bridge.Proofs.Waldhausen.BandSum.Fitting
import Canon.Bridge.Proofs.Waldhausen.BandSum.Sides

/-!
# The band along two parallels and their corners

Parallels of two cores which meet at two points bound, with the corners rounded, a closed curve;
it is the core of a band, whose loop is homotopic to the unrounded one.

## Main definitions

* `WaldhausenSphere.Band.turnPath`: the unrounded path.

## Main results

* `WaldhausenSphere.Band.exists_band_of_turns`: the band.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {h : N → ℝ}

/-- Changing the time multiplies the velocity. -/
theorem curveVelocity_comp {g : ℝ → N} {f : ℝ → ℝ} {t v : ℝ}
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) g (f t)) (hf : HasDerivAt f v t) :
    curveVelocity (fun u => g (f u)) t = v • curveVelocity g (f t) := by
  have h := (hg.hasMFDerivAt.comp t hf.hasFDerivAt.hasMFDerivAt).mfderiv
  rw [curveVelocity, show (fun u => g (f u)) = g ∘ f from rfl, h]
  refine (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g (f t))
    (show (ContinuousLinearMap.toSpanSingleton ℝ v) (1 : ℝ) = v • (1 : ℝ) by simp)).trans ?_
  exact map_smul _ _ _

namespace Band

/-- A parallel of a core in affine time: smooth, with velocity a multiple of the parallel's. -/
theorem contMDiffAt_strip_affine (a : Band h) {ε : ℝ} (hε : |ε| < Real.log 2) {f : ℝ → ℝ} {t v : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfd : HasDerivAt f v t) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fun u => a.strip (ε, f u)) t ∧
      curveVelocity (fun u => a.strip (ε, f u)) t =
        v • curveVelocity (fun u => a.strip (ε, u)) (f t) :=
  ⟨a.contMDiffAt_strip_line hε hf.contDiffAt,
    curveVelocity_comp ((a.contMDiffAt_strip_line (t := f t) hε contDiffAt_id).mdifferentiableAt
      (by simp)) hfd⟩

/-- The path along the parallel at `ε` of the core of `a` from `ya` to `yb` up to time `c`, then
along that of `g` from `wa` to `wb`. -/
def turnPath (a g : Band h) (ε c ya yb wa wb x : ℝ) : N :=
  if x ≤ c then a.strip (ε, ya + x / c * (yb - ya))
  else g.strip (ε, wa + (x - c) / (1 - c) * (wb - wa))

/-- **The band along two parallels and their corners.** -/
theorem exists_band_of_turns [T2Space N] [IsManifold (𝓡 3) ∞ N] (o : Manifold.Orientation (𝓡 3) N)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    {a g : Band h} (Ta : a.Tube) (Tg : g.Tube) {ε c η ya yb wa wb : ℝ} {Wa Wb W O : Set N}
    {M : Set ℝ} (hεa : |ε| < Ta.width) (hεg : |ε| < Tg.width) (hε : 0 < ε)
    (hc : 0 < c) (hη : 0 < η) (hcη : c + η < 1 - η)
    (hy : ya < yb) (hy' : yb < ya + 1) (hw : wa < wb) (hw' : wb < wa + 1)
    (hWab : Disjoint Wa Wb) (hWaW : Wa ⊆ W) (hWbW : Wb ⊆ W) (hWO : W ⊆ O)
    (hAO : ∀ y ∈ Icc ya yb, a.strip (ε, y) ∈ O)
    (hG : ∀ w ∈ Icc wa wb, g.strip (ε, w) ∈ W)
    (hGA : ∀ w ∈ Ioo wa wb, g.strip (ε, w) ∉ a.core ∧ ∀ y, g.strip (ε, w) ≠ a.strip (ε, y))
    (hM : M ⊆ Ioo ya yb) (hend : ∀ y ∈ Icc ya yb, y ∉ M → a.strip (ε, y) ∈ W ∩ g.posSide)
    {Γ : Set N} (hΓ : Γ ⊆ g.core) (hMΓ : ∀ y ∈ M, a.strip (ε, y) ∉ Γ)
    {Cb Ca : ℝ → N} {Kb Ka : ℝ × ℝ → N}
    (hCb : ∀ t ∈ Icc 0 η, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ Cb t ∧ curveVelocity Cb t ≠ 0)
    (hCb' : InjOn Cb (Icc 0 η))
    (hCb₁ : ∀ t ∈ Ioo 0 η, ε < Ta.radial (Cb t) ∧ Tg.radial (Cb t) < ε)
    (hCb₂ : ∀ t ∈ Icc 0 η, Cb t ∈ Ta.dom ∧ Cb t ∈ Tg.dom ∧ ε ≤ Ta.radial (Cb t) ∧
      0 < Tg.radial (Cb t) ∧ Cb t ∈ Wb ∩ {x | h x = 0})
    (hCb₃ : ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 → Cb t = a.strip (ε, yb + t * ((yb - ya) / c)))
    (hCb₄ : ∀ᶠ t in 𝓝 η, η ≤ t → Cb t = g.strip (ε, wa + t * ((wb - wa) / (1 - c))))
    (hKb : ContinuousOn Kb (Icc 0 1 ×ˢ Icc 0 η) ∧
      MapsTo Kb (Icc 0 1 ×ˢ Icc 0 η) (Wb ∩ {x | h x = 0}) ∧
      (∀ t ∈ Icc 0 η, Kb (0, t) = Cb t ∧
        Kb (1, t) = g.strip (ε, wa + t * ((wb - wa) / (1 - c)))) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Kb (s, 0) = a.strip (ε, yb) ∧
        Kb (s, η) = g.strip (ε, wa + η * ((wb - wa) / (1 - c))))
    (hCa : ∀ t ∈ Icc 0 η, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ Ca t ∧ curveVelocity Ca t ≠ 0)
    (hCa' : InjOn Ca (Icc 0 η))
    (hCa₁ : ∀ t ∈ Ioo 0 η, ε < Ta.radial (Ca t) ∧ Tg.radial (Ca t) < ε)
    (hCa₂ : ∀ t ∈ Icc 0 η, Ca t ∈ Ta.dom ∧ Ca t ∈ Tg.dom ∧ ε ≤ Ta.radial (Ca t) ∧
      0 < Tg.radial (Ca t) ∧ Ca t ∈ Wa ∩ {x | h x = 0})
    (hCa₃ : ∀ᶠ t in 𝓝 (0 : ℝ), t ≤ 0 → Ca t = a.strip (ε, ya + t * -((yb - ya) / c)))
    (hCa₄ : ∀ᶠ t in 𝓝 η, η ≤ t → Ca t = g.strip (ε, wb + t * -((wb - wa) / (1 - c))))
    (hKa : ContinuousOn Ka (Icc 0 1 ×ˢ Icc 0 η) ∧
      MapsTo Ka (Icc 0 1 ×ˢ Icc 0 η) (Wa ∩ {x | h x = 0}) ∧
      (∀ t ∈ Icc 0 η, Ka (0, t) = Ca t ∧
        Ka (1, t) = g.strip (ε, wb + t * -((wb - wa) / (1 - c)))) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Ka (s, 0) = a.strip (ε, ya) ∧
        Ka (s, η) = g.strip (ε, wb + η * -((wb - wa) / (1 - c)))) :
    ∃ l : Band h, (fun y => a.strip (ε, y)) '' M ⊆ l.core ∧
      l.core ⊆ (fun y => a.strip (ε, y)) '' M ∪ W ∩ g.posSide ∧
      Disjoint l.core a.core ∧ Disjoint l.core Γ ∧
      (∀ y ∈ M, ∀ t, l.strip (0, t) = a.strip (ε, y) → ∃ κ : ℝ, κ ≠ 0 ∧
        curveVelocity (fun u => l.strip (0, u)) t =
          κ • curveVelocity (fun u => a.strip (ε, u)) y) ∧
      PeriodicHomotopic ({x | h x = 0} ∩ O) (fun t => l.strip (0, t))
        (fun t => turnPath a g ε c ya yb wa wb (Int.fract t)) := by
  have hc1 : 0 < 1 - c := by linarith
  have hεl : |ε| < Real.log 2 := Ta.abs_lt_log hεa
  set sA : ℝ := (yb - ya) / c with hsA_def
  set sB : ℝ := (wb - wa) / (1 - c) with hsB_def
  have hsA : 0 < sA := div_pos (by linarith) hc
  have hsB : 0 < sB := div_pos (by linarith) hc1
  have hsAc : c * sA = yb - ya := by rw [hsA_def]; field_simp
  have hsBc : (1 - c) * sB = wb - wa := by rw [hsB_def]; field_simp
  set P : ℝ → N := fun x => a.strip (ε, ya + x * sA) with hP_def
  set R : ℝ → N := fun x => g.strip (ε, wa + (x - c) * sB) with hR_def
  set Q : ℝ → N := fun x => Cb (x - c) with hQ_def
  set S : ℝ → N := fun x => Ca (1 - x) with hS_def
  have hturn : ∀ x, turnPath a g ε c ya yb wa wb x = if x ≤ c then P x else R x := fun x => by
    simp only [turnPath, P, R, sA, sB, div_mul_eq_mul_div, mul_div_assoc]
  have hPd : ∀ x, HasDerivAt (fun u => ya + u * sA) sA x := fun x => by
    simpa using ((hasDerivAt_id x).mul_const sA).const_add ya
  have hRd : ∀ x, HasDerivAt (fun u => wa + (u - c) * sB) sB x := fun x => by
    simpa using (((hasDerivAt_id x).sub_const c).mul_const sB).const_add wa
  have hPv : ∀ x, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ P x ∧
      curveVelocity P x = sA • curveVelocity (fun u => a.strip (ε, u)) (ya + x * sA) := fun x =>
    a.contMDiffAt_strip_affine hεl (by fun_prop) (hPd x)
  have hRv : ∀ x, ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 3) ∞ R x ∧
      curveVelocity R x = sB • curveVelocity (fun u => g.strip (ε, u)) (wa + (x - c) * sB) :=
    fun x => g.contMDiffAt_strip_affine hεl (by fun_prop) (hRd x)
  -- the curve
  set F : ℝ → N := fourPieces c η P Q R S with hF_def
  have hreg' := regular_fourPieces hc hη hcη (P := P) (Q := Q) (R := R) (S := S)
    (fun x _ => ⟨(hPv x).1, by
      rw [(hPv x).2]
      exact smul_ne_zero hsA.ne' (a.curveVelocity_strip_ne_zero (p := (ε, _)) hεl)⟩)
    (fun x hx => by
      have h := hCb (x - c) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ⟨h.1.comp x (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt, ?_⟩
      rw [curveVelocity_comp_sub (h.1.mdifferentiableAt (by simp))]
      exact h.2)
    (fun x _ => ⟨(hRv x).1, by
      rw [(hRv x).2]
      exact smul_ne_zero hsB.ne' (g.curveVelocity_strip_ne_zero (p := (ε, _)) hεl)⟩)
    (fun x hx => by
      have h := hCa (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      refine ⟨h.1.comp x (contDiff_const.sub contDiff_id).contMDiff.contMDiffAt, ?_⟩
      rw [curveVelocity_comp (h.1.mdifferentiableAt (by simp))
        (by simpa using (hasDerivAt_id x).const_sub 1 : HasDerivAt (fun u => 1 - u) (-1) x)]
      exact smul_ne_zero (by norm_num) h.2)
    (by
      have ht : Tendsto (fun x : ℝ => x - c) (𝓝 c) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (sub_self c)
      filter_upwards [ht.eventually hCb₃] with x hx hxc
      simp only [Q, P, hx (by linarith)]
      congr 2
      linear_combination -hsAc)
    (by
      have ht : Tendsto (fun x : ℝ => x - c) (𝓝 (c + η)) (𝓝 η) :=
        Continuous.tendsto' (by fun_prop) _ _ (by ring)
      filter_upwards [ht.eventually hCb₄] with x hx hxc
      simp only [Q, R, hx (by linarith)])
    (by
      have ht : Tendsto (fun x : ℝ => 1 - x) (𝓝 (1 - η)) (𝓝 η) :=
        Continuous.tendsto' (by fun_prop) _ _ (by ring)
      filter_upwards [ht.eventually hCa₄] with x hx hxc
      simp only [S, R, hx (by linarith)]
      congr 2
      linear_combination -hsBc)
    (by
      have ht : Tendsto (fun x : ℝ => 1 - x) (𝓝 1) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (sub_self 1)
      filter_upwards [ht.eventually hCa₃] with x hx hxc
      simp only [S, P, hx (by linarith)]
      congr 2
      ring)
  set L : ℝ → N := fun t => F (Int.fract t) with hL_def
  -- the places of the four pieces
  have hyP : ∀ x ∈ Icc 0 c, ya + x * sA ∈ Icc ya yb := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hwR : ∀ x ∈ Icc (c + η) (1 - η), wa + (x - c) * sB ∈ Ioo wa wb := fun x hx =>
    ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩
  have hcase : ∀ x ∈ Ico (0 : ℝ) 1, (x ∈ Icc 0 c ∧ F x = P x) ∨ (x ∈ Ioo c (c + η) ∧ F x = Q x) ∨
      (x ∈ Icc (c + η) (1 - η) ∧ F x = R x) ∨ (x ∈ Ioo (1 - η) 1 ∧ F x = S x) := fun x hx => by
    simp only [F, fourPieces]
    rcases le_or_gt x c with h1 | h1
    · exact Or.inl ⟨⟨hx.1, h1⟩, if_pos h1⟩
    rw [if_neg h1.not_ge]
    rcases lt_trichotomy x (c + η) with h2 | rfl | h2
    · exact Or.inr (Or.inl ⟨⟨h1, h2⟩, if_pos h2.le⟩)
    · refine Or.inr (Or.inr (Or.inl ⟨⟨le_rfl, hcη.le⟩, ?_⟩))
      rw [if_pos le_rfl]
      simp only [Q, R, add_sub_cancel_left]
      exact hCb₄.self_of_nhds le_rfl
    rw [if_neg h2.not_ge]
    rcases le_or_gt x (1 - η) with h3 | h3
    · exact Or.inr (Or.inr (Or.inl ⟨⟨h2.le, h3⟩, if_pos h3⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨⟨h3, hx.2⟩, if_neg h3.not_ge⟩))
  -- the corners, off both parallels
  have hQI : ∀ x ∈ Ioo c (c + η), ε < Ta.radial (Q x) ∧ Tg.radial (Q x) < ε ∧ Q x ∈ Wb :=
    fun x hx => by
    have ht : x - c ∈ Ioo 0 η := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    exact ⟨(hCb₁ _ ht).1, (hCb₁ _ ht).2, (hCb₂ _ (Ioo_subset_Icc_self ht)).2.2.2.2.1⟩
  have hSI : ∀ x ∈ Ioo (1 - η) 1, ε < Ta.radial (S x) ∧ Tg.radial (S x) < ε ∧ S x ∈ Wa :=
    fun x hx => by
    have ht : 1 - x ∈ Ioo 0 η := ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact ⟨(hCa₁ _ ht).1, (hCa₁ _ ht).2, (hCa₂ _ (Ioo_subset_Icc_self ht)).2.2.2.2.1⟩
  have hPa : ∀ x, Ta.radial (P x) = ε := fun x => (Ta.strip_mem (p := (ε, _)) hεa).2
  have hRg : ∀ x, Tg.radial (R x) = ε := fun x => (Tg.strip_mem (p := (ε, _)) hεg).2
  have hsame : ∀ x ∈ Ico (0 : ℝ) 1, ∀ z ∈ Ico (0 : ℝ) 1, F x = F z → x = z := by
    intro x hx z hz he
    rcases hcase x hx with ⟨i1, e1⟩ | ⟨i1, e1⟩ | ⟨i1, e1⟩ | ⟨i1, e1⟩ <;>
      rcases hcase z hz with ⟨i2, e2⟩ | ⟨i2, e2⟩ | ⟨i2, e2⟩ | ⟨i2, e2⟩ <;> rw [e1, e2] at he
    · obtain ⟨-, n, hn⟩ := (a.strip_eq_strip_iff (p := (ε, _)) (q := (ε, _)) hεl hεl).1 he
      dsimp only at hn
      obtain ⟨h1, h2⟩ := hyP x i1
      obtain ⟨h3, h4⟩ := hyP z i2
      have hn0 : n = 0 := by
        have b1 : (n : ℝ) < 1 := by linarith
        have b2 : (-1 : ℝ) < n := by linarith
        have b1' : n < 1 := by exact_mod_cast b1
        have b2' : -1 < n := by exact_mod_cast b2
        omega
      rw [hn0, Int.cast_zero, add_zero] at hn
      exact mul_right_cancel₀ hsA.ne' (add_left_cancel hn)
    · exact absurd (he ▸ hPa x) (hQI z i2).1.ne'
    · exact absurd he.symm ((hGA _ (hwR z i2)).2 _)
    · exact absurd (he ▸ hPa x) (hSI z i2).1.ne'
    · exact absurd (he.symm ▸ hPa z) (hQI x i1).1.ne'
    · have := hCb' (x₁ := x - c) (x₂ := z - c) ⟨by linarith [i1.1], by linarith [i1.2]⟩
        ⟨by linarith [i2.1], by linarith [i2.2]⟩ he
      linarith
    · exact absurd (he.symm ▸ hRg z) (hQI x i1).2.1.ne
    · exact absurd (hQI x i1).2.2 (Set.disjoint_left.1 hWab (he ▸ (hSI z i2).2.2))
    · exact absurd he ((hGA _ (hwR x i1)).2 _)
    · exact absurd (he ▸ hRg x) (hQI z i2).2.1.ne
    · obtain ⟨-, n, hn⟩ := (g.strip_eq_strip_iff (p := (ε, _)) (q := (ε, _)) hεl hεl).1 he
      dsimp only at hn
      obtain ⟨h1, h2⟩ := hwR x i1
      obtain ⟨h3, h4⟩ := hwR z i2
      have hn0 : n = 0 := by
        have b1 : (n : ℝ) < 1 := by linarith
        have b2 : (-1 : ℝ) < n := by linarith
        have b1' : n < 1 := by exact_mod_cast b1
        have b2' : -1 < n := by exact_mod_cast b2
        omega
      rw [hn0, Int.cast_zero, add_zero] at hn
      have := mul_right_cancel₀ hsB.ne' (add_left_cancel hn)
      linarith
    · exact absurd (he ▸ hRg x) (hSI z i2).2.1.ne
    · exact absurd (he.symm ▸ hPa z) (hSI x i1).1.ne'
    · exact absurd (he ▸ (hSI x i1).2.2) fun h' => Set.disjoint_left.1 hWab h' (hQI z i2).2.2
    · exact absurd (he.symm ▸ hRg z) (hSI x i1).2.1.ne
    · have := hCa' (x₁ := 1 - x) (x₂ := 1 - z) ⟨by linarith [i1.2], by linarith [i1.1]⟩
        ⟨by linarith [i2.2], by linarith [i2.1]⟩ he
      linarith
  have hfr : ∀ t : ℝ, Int.fract t ∈ Ico (0 : ℝ) 1 := fun t =>
    ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have hpts : ∀ t, h (L t) = 0 ∧ L t ∉ a.core ∧
      L t ∈ (fun y => a.strip (ε, y)) '' M ∪ W ∩ g.posSide := fun t => by
    rcases hcase _ (hfr t) with ⟨i, e⟩ | ⟨i, e⟩ | ⟨i, e⟩ | ⟨i, e⟩ <;>
      simp only [L, e]
    · refine ⟨a.map_strip (p := (ε, _)) hεl, fun hm => ?_, ?_⟩
      · exact hε.ne' ((hPa _).symm.trans ((Ta.mem_core_iff (a.map_strip (p := (ε, _)) hεl)).1 hm).2)
      · by_cases hm : ya + Int.fract t * sA ∈ M
        · exact Or.inl ⟨_, hm, rfl⟩
        · exact Or.inr (hend _ (hyP _ i) hm)
    · obtain ⟨d1, d2, r1, r2, w1, z1⟩ := hCb₂ (Int.fract t - c)
        ⟨by linarith [i.1], by linarith [i.2]⟩
      exact ⟨z1, fun hm => (lt_of_lt_of_le hε r1).ne' ((Ta.mem_core_iff z1).1 hm).2,
        Or.inr ⟨hWbW w1, (Tg.mem_posSide_iff d2 z1).2 r2⟩⟩
    · exact ⟨g.map_strip (p := (ε, _)) hεl, (hGA _ (hwR _ i)).1,
        Or.inr ⟨hG _ (Ioo_subset_Icc_self (hwR _ i)),
          g.strip_mem_posSide (p := (ε, _)) hε ((le_abs_self ε).trans_lt hεl)⟩⟩
    · obtain ⟨d1, d2, r1, r2, w1, z1⟩ := hCa₂ (1 - Int.fract t)
        ⟨by linarith [i.2], by linarith [i.1]⟩
      exact ⟨z1, fun hm => (lt_of_lt_of_le hε r1).ne' ((Ta.mem_core_iff z1).1 hm).2,
        Or.inr ⟨hWaW w1, (Tg.mem_posSide_iff d2 z1).2 r2⟩⟩
  have hinj : ∀ s t, L s = L t → ∃ n : ℤ, s = t + n := fun s t he => by
    refine ⟨⌊s⌋ - ⌊t⌋, ?_⟩
    have := hsame _ (hfr s) _ (hfr t) he
    rw [Int.fract, Int.fract] at this
    push_cast
    linarith
  obtain ⟨l, hl, hlcore, -⟩ := exists_band_of_curve o hh hreg
    (γ := L) (fun t => (hreg' t).1) (fun t => by simp only [L, Int.fract_add_one])
    (fun t => (hreg' t).2) (fun t => (hpts t).1) hinj isOpen_univ (subset_univ _)
  have hls : (fun t => l.strip (0, t)) = L := funext fun t => by rw [l.strip_zero, hl]
  refine ⟨l, ?_, ?_, ?_, ?_, fun y hyM t ht => ?_, ?_⟩
  · rintro _ ⟨y, hy1, rfl⟩
    rw [hlcore]
    obtain ⟨h1, h2⟩ := hM hy1
    have hx1 : 0 ≤ (y - ya) / sA := div_nonneg (by linarith) hsA.le
    have hx2 : (y - ya) / sA ≤ c := by rw [div_le_iff₀ hsA]; linarith
    refine ⟨(y - ya) / sA, ?_⟩
    simp only [L, F, fourPieces, Int.fract_eq_self.2 ⟨hx1, show (y - ya) / sA < 1 by linarith⟩,
      if_pos hx2, P, div_mul_cancel₀ _ hsA.ne', add_sub_cancel]
  · rw [hlcore]
    rintro _ ⟨t, rfl⟩
    exact (hpts t).2.2
  · rw [hlcore, Set.disjoint_left]
    rintro _ ⟨t, rfl⟩
    exact (hpts t).2.1
  · rw [hlcore, Set.disjoint_left]
    rintro _ ⟨t, rfl⟩
    rcases (hpts t).2.2 with ⟨y, hy1, he⟩ | h'
    · rw [← he]
      exact hMΓ y hy1
    · exact fun hm => Set.disjoint_left.1 g.disjoint_posSide_core h'.2 (hΓ hm)
  · refine ⟨sA, hsA.ne', ?_⟩
    obtain ⟨h1, h2⟩ := hM hyM
    set x : ℝ := (y - ya) / sA
    have hx1 : 0 < x := div_pos (by linarith) hsA
    have hx2 : x < c := by rw [div_lt_iff₀ hsA]; linarith
    have hxy : ya + x * sA = y := by simp [x, hsA.ne']
    have hev : ∀ᶠ u in 𝓝 x, L u = P u :=
      eventually_of_mem (Ioo_mem_nhds hx1 hx2) fun u hu => by
        simp only [L, F, fourPieces,
          Int.fract_eq_self.2 ⟨hu.1.le, show u < 1 by linarith [hu.2]⟩, if_pos hu.2.le]
    rw [show l.strip (0, t) = L t from congrFun hls t] at ht
    obtain ⟨n, rfl⟩ := hinj t x (by rw [ht, hev.self_of_nhds, hP_def]; simp only [hxy])
    rw [hls]
    have hper : Periodic L 1 := fun u => by simp only [L, Int.fract_add_one]
    have hsh : Tendsto (fun u : ℝ => u - n) (𝓝 (x + n)) (𝓝 x) :=
      Continuous.tendsto' (by fun_prop) _ _ (by ring)
    have hev' : L =ᶠ[𝓝 (x + n)] fun u => P (u - n) :=
      (hsh.eventually hev).mono fun u hu => by
        have := hper.sub_int_mul_eq n (x := u)
        rw [mul_one] at this
        exact this.symm.trans hu
    rw [curveVelocity, hev'.mfderiv_eq]
    refine (curveVelocity_comp_sub ((hPv _).1.mdifferentiableAt (by simp))).trans ?_
    rw [add_sub_cancel_right, (hPv x).2, hxy]
  · rw [hls]
    have hI : ∀ x ∈ Icc (0 : ℝ) 1, fourPieces c η P (fun u => Kb (0, u - c)) R
        (fun u => Ka (0, 1 - u)) x = F x ∧ fourPieces c η P (fun u => Kb (1, u - c)) R
        (fun u => Ka (1, 1 - u)) x = turnPath a g ε c ya yb wa wb x := fun x hx => by
      rw [hturn]
      simp only [F, fourPieces]
      split_ifs with h1 h2 h3
      · exact ⟨rfl, rfl⟩
      · obtain ⟨k0, k1⟩ := hKb.2.2.1 (x - c) ⟨by linarith, by linarith⟩
        exact ⟨k0, k1⟩
      · exact ⟨rfl, rfl⟩
      · obtain ⟨k0, k1⟩ := hKa.2.2.1 (1 - x) ⟨by linarith [hx.2], by linarith⟩
        refine ⟨k0, k1.trans ?_⟩
        simp only [R]
        congr 2
        linear_combination -hsBc
    have hH := periodicHomotopic_fourPieces (S := {x | h x = 0} ∩ O) hc.le hη hcη
      (P := P) (R := R) (Q := fun s u => Kb (s, u - c)) (T := fun s u => Ka (s, 1 - u))
      (fun x _ => (hPv x).1.continuousAt.continuousWithinAt)
      (fun x _ => (hRv x).1.continuousAt.continuousWithinAt)
      (hKb.1.comp (continuousOn_fst.prodMk (continuousOn_snd.sub continuousOn_const))
        fun q hq => ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩)
      (hKa.1.comp (continuousOn_fst.prodMk (continuousOn_const.sub continuousOn_snd))
        fun q hq => ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩)
      (fun s hs => by
        obtain ⟨b0, b1⟩ := hKb.2.2.2 s hs
        obtain ⟨a0, a1⟩ := hKa.2.2.2 s hs
        simp only [sub_self, add_sub_cancel_left, sub_sub_cancel, b0, b1, a0, a1, P, R, zero_mul,
          add_zero, true_and, hsAc, add_sub_cancel]
        refine ⟨?_, trivial⟩
        congr 2
        linear_combination hsBc)
      (fun x hx => ⟨a.map_strip (p := (ε, _)) hεl, hAO _ (hyP x hx)⟩)
      (fun x hx => ⟨g.map_strip (p := (ε, _)) hεl,
        hWO (hG _ (Ioo_subset_Icc_self (hwR x hx)))⟩)
      (fun q hq => by
        obtain ⟨h1, h2⟩ := hKb.2.1 (x := (q.1, q.2 - c))
          ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩
        exact ⟨h2, hWO (hWbW h1)⟩)
      (fun q hq => by
        obtain ⟨h1, h2⟩ := hKa.2.1 (x := (q.1, 1 - q.2))
          ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩
        exact ⟨h2, hWO (hWaW h1)⟩)
    have hI' := fun t => hI _ (Ico_subset_Icc_self (hfr t))
    simp only [L, hI'] at hH ⊢
    exact hH

end Band

end WaldhausenSphere
