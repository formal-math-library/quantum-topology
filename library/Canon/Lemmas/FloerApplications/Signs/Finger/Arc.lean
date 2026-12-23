/-
The window of the fixed curve at a tangency and the regions at its ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.CoreCrossing
import Canon.Lemmas.FloerApplications.Signs.Finger.Sides
import Canon.Lemmas.FloerApplications.Signs.Slide.Windows

/-!
# The arc of a finger

Beside a tangency the cores and the curves leave three regions on the side of the wave: the two
thin ones between them, left and right, and the one beyond the curve, which is connected.  A short
arc of the curve about the tangency has at each end a short path across it, from one of the thin
regions to the outer one.  So a function that is constant off what misses these paths changes from
one thin region to the other by the difference of its jumps at the ends of the arc.

## Main results

* `FarFloer.Signs.IsTangencyAt.exists_window`: a window of the tangency in a neighbourhood.
* `FarFloer.Signs.IsTangencyAt.exists_arc`: the arc with its ends and the change between them.
-/

noncomputable section

open Set Function Filter Topology Metric Complex FloerAnalysis FloerAnalysis.Isotopy
open FloerAnalysis.CornerChart HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Real

namespace FarFloer.Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {m n : Type*}

/-- **The window.**  In every neighbourhood of the tangency a window of the band in which the
wave keeps its sign and the curve is low, on the side of the wave. -/
theorem IsTangencyAt.exists_window {G : n → ℝ × ℝ → S} {h : n → ℝ → ℝ} {α : m → ℝ → S} {i₀ : n}
    {u₀ ρ : ℝ} {q : ℝ → ℝ} (W : IsTangencyAt G h α i₀ u₀ q ρ) (hG : IsBand (G i₀)) {N : Set S}
    (hN : N ∈ 𝓝 (G i₀ (u₀, 0))) :
    ∃ r ∈ Ioo 0 ρ, (∀ u, |u - u₀| ≤ r → |q u| < ρ / 2 ∧ 0 < h i₀ u * h i₀ u₀ ∧
        (u ≠ u₀ → 0 < q u * h i₀ u₀)) ∧
      ∀ u y, |u - u₀| ≤ r → |y| ≤ r → G i₀ (u, y) ∈ N := by
  obtain ⟨za, zb, hz⟩ := W.twoCrossing i₀
  have hρ := W.radius_pos
  set I := Ioo (u₀ - ρ) (u₀ + ρ)
  have hI : IsOpen I := isOpen_Ioo
  have hu₀ : u₀ ∈ I := ⟨by linarith, by linarith⟩
  have h00 : h i₀ u₀ ≠ 0 := fun e => by
    have := W.birth
    simp [e] at this
  set f : ℝ → ℝ := fun u => h i₀ u₀ * q u
  have hqI : ContDiffOn ℝ 2 q I := W.contDiffOn.mono Ioo_subset_Icc_self
  have hfI : ContDiffOn ℝ 2 f I := contDiffOn_const.mul hqI
  have hqd : DifferentiableOn ℝ (deriv q) I :=
    (hqI.deriv_of_isOpen hI (m := 1) le_rfl).differentiableOn one_ne_zero
  have hf₁ : ∀ u ∈ I, deriv f u = h i₀ u₀ * deriv q u := fun u hu => deriv_const_mul _
    ((hqI.contDiffAt (hI.mem_nhds hu)).differentiableAt (by simp))
  have hf₂c : ContinuousOn (deriv (deriv f)) I :=
    (hfI.deriv_of_isOpen hI (m := 1) le_rfl).continuousOn_deriv_of_isOpen hI le_rfl
  have hf₂ : 0 < deriv (deriv f) u₀ := by
    rw [(show deriv f =ᶠ[𝓝 u₀] fun u => h i₀ u₀ * deriv q u from
      (hI.eventually_mem hu₀).mono hf₁).deriv_eq,
      deriv_const_mul _ (hqd.differentiableAt (hI.mem_nhds hu₀)), mul_comm]
    exact W.birth
  have hconv : ∀ᶠ u in 𝓝 u₀, (0 < deriv (deriv f) u ∧ u ∈ I) ∧
      (|q u| < ρ / 2 ∧ 0 < h i₀ u * h i₀ u₀) :=
    ((continuousAt_const.eventually_lt (hf₂c.continuousAt (hI.mem_nhds hu₀)) hf₂).and
      (hI.eventually_mem hu₀)).and
    (((hqI.continuousOn.continuousAt (hI.mem_nhds hu₀)).abs.eventually_lt continuousAt_const
        (by simp [W.apply_eq_zero, hρ])).and
      (continuousAt_const.eventually_lt ((hz.contDiff.continuous.continuousAt).mul
        continuousAt_const) (mul_self_pos.2 h00)))
  have hbox : ∀ᶠ x : ℝ × ℝ in 𝓝 (u₀, 0), G i₀ x ∈ N :=
    hG.contMDiff.continuous.continuousAt.preimage_mem_nhds hN
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 hconv
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hbox
  obtain ⟨r, hr, hrε, hrδ, hrρ⟩ : ∃ r > 0, r < ε ∧ r < δ ∧ r < ρ :=
    ⟨min (min ε δ) ρ / 2, by positivity,
      by linarith [min_le_left (min ε δ) ρ, min_le_left ε δ],
      by linarith [min_le_left (min ε δ) ρ, min_le_right ε δ],
      by linarith [min_le_right (min ε δ) ρ]⟩
  have hin : ∀ u, |u - u₀| ≤ r → (0 < deriv (deriv f) u ∧ u ∈ I) ∧
      (|q u| < ρ / 2 ∧ 0 < h i₀ u * h i₀ u₀) := fun u hu => hε' (hu.trans_lt hrε)
  have habs : ∀ u ∈ Icc (u₀ - r) (u₀ + r), |u - u₀| ≤ r := fun u hu =>
    abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨r, ⟨hr, hrρ⟩, fun u hu => ⟨(hin u hu).2.1, (hin u hu).2.2, fun hne => ?_⟩,
    fun u y hu hy => hδ' ?_⟩
  · rw [mul_comm]
    refine pos_of_double_zero (l := u₀ - r) (r := u₀ + r) (f := f) ⟨by linarith, by linarith⟩
      (fun x hx => hfI.contDiffAt (hI.mem_nhds (hin x (habs x hx)).1.2))
      (fun x hx => (hin x (habs x hx)).1.1) (by simp [f, W.apply_eq_zero])
      (by rw [hf₁ u₀ hu₀, W.deriv_eq_zero, mul_zero]) ?_ hne
    obtain ⟨a₁, a₂⟩ := abs_le.1 hu
    exact ⟨by linarith, by linarith⟩
  · rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (hu.trans_lt hrδ) (hy.trans_lt hrδ)

variable {d : ℕ} {a b : Fin d → Circle → S} {K : Set S}
  {G : Fin d → ℝ × ℝ → S} {h : Fin d → ℝ → ℝ} {i₀ : Fin d} {u₀ ρ r : ℝ} {q : ℝ → ℝ}

/-- In the square of a tangency the curve is the graph. -/
private theorem mem_circleSet_iff
    (W : IsTangencyAt G h (fun j => a j ∘ Circle.exp) i₀ u₀ q ρ) {u y : ℝ} (hu : |u - u₀| ≤ ρ)
    (hy : |y| ≤ ρ) : G i₀ (u, y) ∈ circleSet a ↔ y = q u := by
  rw [← W.square u y hu hy]
  constructor
  · intro hm
    obtain ⟨j, w, hw⟩ := mem_iUnion.1 hm
    obtain ⟨t, rfl⟩ := Circle.exp_surjective w
    exact ⟨j, t, hw⟩
  · rintro ⟨j, t, ht⟩
    exact mem_iUnion.2 ⟨j, Circle.exp t, ht⟩

/-- The cores meet a band at height zero alone. -/
private theorem eq_zero_of_mem_circleSet (hG : IsBandFamily K G)
    (hGb : ∀ i u, b i (Circle.exp u) = G i (u, 0)) {u y : ℝ} (hy : |y| < 1)
    (hm : G i₀ (u, y) ∈ circleSet b) : y = 0 := by
  obtain ⟨i, w, hw⟩ := mem_iUnion.1 hm
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  rw [hGb] at hw
  obtain rfl := hG.eq_of_apply_eq i i₀ (t, 0) (u, y) (by simp) hy hw
  exact ((hG.isBand i).injective (t, 0) (u, y) (by simp) hy hw).1.symm

/-- Off the graph and the core a point of the square is off the curves. -/
private theorem apply_mem_compl (W : IsTangencyAt G h (fun j => a j ∘ Circle.exp) i₀ u₀ q ρ)
    (hG : IsBandFamily K G) (hGb : ∀ i u, b i (Circle.exp u) = G i (u, 0)) {u y : ℝ}
    (hu : |u - u₀| ≤ ρ) (hy : |y| ≤ ρ) (hy0 : y ≠ 0) (hyq : y ≠ q u) :
    G i₀ (u, y) ∈ univ \ (circleSet a ∪ circleSet b) :=
  ⟨mem_univ _, fun hm => hm.elim (fun h' => hyq ((mem_circleSet_iff W hu hy).1 h'))
    fun h' => hy0 (eq_zero_of_mem_circleSet hG hGb (hy.trans_lt W.radius_lt) h')⟩

/-- A window lies in the square of its tangency, where the band is injective. -/
private theorem eq_of_apply_eq_square (W : IsTangencyAt G h (fun j => a j ∘ Circle.exp) i₀ u₀ q ρ)
    (hG : IsBandFamily K G) (hr : r ∈ Ioo 0 ρ) {x y : ℝ × ℝ}
    (hx : x ∈ Ioo (u₀ - r) (u₀ + r) ×ˢ Ioo (-ρ) ρ) (hy : y ∈ Ioo (u₀ - r) (u₀ + r) ×ˢ Ioo (-ρ) ρ)
    (e : G i₀ x = G i₀ y) : x = y :=
  (hG.isBand i₀).eq_of_abs_lt ((abs_lt.2 hx.2).trans W.radius_lt)
    ((abs_lt.2 hy.2).trans W.radius_lt) e (by
      have := W.radius_lt
      rw [abs_lt]
      constructor <;>
        linarith [Real.two_le_pi, hx.1.1, hx.1.2, hy.1.1, hy.1.2, hr.2])

/-- The sign of the wave in a window. -/
private theorem sign_facts {c : ℝ} (hc : c ≠ 0) :
    (Real.sign c = 1 ∨ Real.sign c = -1) ∧ ∀ x, 0 < x * c → 0 < Real.sign c * x := by
  rcases lt_or_gt_of_ne hc with h' | h'
  · rw [Real.sign_of_neg h']
    exact ⟨Or.inr rfl, fun x hx => by nlinarith⟩
  · rw [Real.sign_of_pos h']
    exact ⟨Or.inl rfl, fun x hx => by nlinarith⟩

/-- Above the curve on the side of the wave the square is one region, and under it a thin one on
each side of the tangency. -/
private theorem regions (W : IsTangencyAt G h (fun j => a j ∘ Circle.exp) i₀ u₀ q ρ)
    (hG : IsBandFamily K G) (hGb : ∀ i u, b i (Circle.exp u) = G i (u, 0)) (hr : r ∈ Ioo 0 ρ)
    (hwin : ∀ u, |u - u₀| ≤ r → |q u| < ρ / 2 ∧ 0 < h i₀ u * h i₀ u₀ ∧
      (u ≠ u₀ → 0 < q u * h i₀ u₀)) {s : ℝ} (hs : s = Real.sign (h i₀ u₀)) :
    (∀ y ∈ Ioo (u₀ - r) (u₀ + r) ×ˢ Ioo (-ρ) ρ, 0 < s * (y.2 - q y.1) →
      G i₀ y ∈ univ \ (circleSet a ∪ circleSet b) ∧
      ∀ y' ∈ Ioo (u₀ - r) (u₀ + r) ×ˢ Ioo (-ρ) ρ, 0 < s * (y'.2 - q y'.1) →
        G i₀ y' ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) (G i₀ y)) ∧
    ∀ y ∈ Ioo (u₀ - r) (u₀ + r) ×ˢ Ioo (-ρ) ρ, 0 < s * y.2 → s * (y.2 - q y.1) < 0 →
      y.1 ≠ u₀ ∧ G i₀ y ∈ univ \ (circleSet a ∪ circleSet b) ∧
      ∀ w ∈ Icc (u₀ - r) (u₀ + r), 0 < (y.1 - u₀) * (w - u₀) → ∀ τ ∈ Ioo 0 |q w|,
        connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) (G i₀ y) =
          connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) (G i₀ (w, τ * s)) := by
  have h00 : h i₀ u₀ ≠ 0 := fun e => by
    have := W.birth
    simp [e] at this
  obtain ⟨hs1, hsx⟩ := sign_facts h00
  rw [← hs] at hs1 hsx
  have hρ := W.radius_pos
  have hGc := (hG.isBand i₀).contMDiff.continuous
  have habs : ∀ {u}, u ∈ Icc (u₀ - r) (u₀ + r) → |u - u₀| ≤ r ∧ |u - u₀| ≤ ρ := fun hu =>
    have := abs_le.2 (show _ ∧ _ from ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    ⟨this, this.trans hr.2.le⟩
  have hqc : ContinuousOn q (Icc (u₀ - r) (u₀ + r)) :=
    W.contDiffOn.continuousOn.mono (Icc_subset_Icc (by linarith [hr.2]) (by linarith [hr.2]))
  have hsq : ∀ u ∈ Icc (u₀ - r) (u₀ + r), u ≠ u₀ → 0 < s * q u :=
    fun u hu hne => hsx _ ((hwin u (habs hu).1).2.2 hne)
  constructor
  · set Out : Set S := (fun x : ℝ × ℝ => G i₀ (x.1, q x.1 + x.2 * (s * ρ - q x.1))) ''
      (Icc (u₀ - r) (u₀ + r) ×ˢ Ioo 0 1)
    have hOut : IsPreconnected Out := (isPreconnected_Icc.prod isPreconnected_Ioo).image _
      (hGc.comp_continuousOn (continuousOn_fst.prodMk
        ((hqc.comp continuousOn_fst fun x hx => hx.1).add (continuousOn_snd.mul
          (continuousOn_const.sub (hqc.comp continuousOn_fst fun x hx => hx.1))))))
    have hgap : ∀ u ∈ Icc (u₀ - r) (u₀ + r), 0 < s * (s * ρ - q u) := fun u hu => by
      obtain ⟨q₁, q₂⟩ := abs_lt.1 (hwin u (habs hu).1).1
      rcases hs1 with e | e <;> rw [e] <;> linarith
    have hsub : Out ⊆ univ \ (circleSet a ∪ circleSet b) := by
      rintro _ ⟨⟨u, l⟩, ⟨hu, hl⟩, rfl⟩
      obtain ⟨q₁, q₂⟩ := abs_lt.1 (hwin u (habs hu).1).1
      have hg := hgap u hu
      have hq0 : 0 ≤ s * q u := by
        rcases eq_or_ne u u₀ with rfl | hne
        · simp [W.apply_eq_zero]
        · exact (hsq u hu hne).le
      have hY : 0 < s * (q u + l * (s * ρ - q u)) := by nlinarith [mul_pos hl.1 hg]
      refine apply_mem_compl W hG hGb (habs hu).2 ?_ (fun h0 => by simp [h0] at hY) fun h0 => ?_
      · rcases hs1 with e | e <;> rw [e] at hq0 hg hY ⊢ <;> rw [abs_le] <;> constructor <;>
          nlinarith [mul_pos hl.1 hg, mul_lt_mul_of_pos_right hl.2 hg]
      · have : l * (s * (s * ρ - q u)) = 0 := by linear_combination s * h0
        exact (mul_ne_zero hl.1.ne' hg.ne') this
    have hmem : ∀ y ∈ Ioo (u₀ - r) (u₀ + r) ×ˢ Ioo (-ρ) ρ, 0 < s * (y.2 - q y.1) →
        G i₀ y ∈ Out := fun y hy hlt => by
      have hg := hgap y.1 (Ioo_subset_Icc_self hy.1)
      obtain ⟨y₁, y₂⟩ := hy.2
      have hgne : s * ρ - q y.1 ≠ 0 := fun h0 => by simp [h0] at hg
      refine ⟨(y.1, (y.2 - q y.1) / (s * ρ - q y.1)), ⟨Ioo_subset_Icc_self hy.1, ?_, ?_⟩, ?_⟩
      · rcases hs1 with e | e <;> rw [e] at hlt hg ⊢
        · exact div_pos (by linarith) (by linarith)
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · rcases hs1 with e | e <;> rw [e] at hlt hg ⊢
        · rw [div_lt_one (by linarith)]; linarith
        · rw [div_lt_one_of_neg (by linarith)]; linarith
      · exact congrArg (G i₀) (Prod.ext rfl (by simp only; field_simp; ring))
    exact fun y hy hlt => ⟨hsub (hmem y hy hlt), fun y' hy' hlt' =>
      hOut.subset_connectedComponentIn (hmem y hy hlt) hsub (hmem y' hy' hlt')⟩
  · intro y hy hy1 hy2
    have hyI : y.1 ∈ Icc (u₀ - r) (u₀ + r) := Ioo_subset_Icc_self hy.1
    have hne : q y.1 ≠ 0 := fun h0 => by
      rw [h0, sub_zero] at hy2
      linarith
    have hyu : y.1 ≠ u₀ := fun e => hne (by rw [e, W.apply_eq_zero])
    refine ⟨hyu, apply_mem_compl W hG hGb (habs hyI).2 (abs_lt.2 hy.2).le
      (fun h0 => by simp [h0] at hy1) (fun h0 => by simp [h0] at hy2), fun w hw hyw τ hτ => ?_⟩
    set I' := Icc (u₀ - r) (u₀ + r) ∩ {x | 0 < (x - u₀) * (w - u₀)}
    have hI' : Convex ℝ I' := (convex_Icc _ _).inter (by
      have hwu : w - u₀ ≠ 0 := fun e => by simp [e] at hyw
      rcases lt_or_gt_of_ne hwu with h' | h'
      · convert convex_Iio (𝕜 := ℝ) u₀ using 1
        ext x
        simp only [mem_ofPred_eq, mem_Iio]
        constructor <;> intro hx <;> nlinarith
      · convert convex_Ioi (𝕜 := ℝ) u₀ using 1
        ext x
        simp only [mem_ofPred_eq, mem_Ioi]
        constructor <;> intro hx <;> nlinarith)
    have hne' : ∀ x ∈ I', x ≠ u₀ := fun x hx e => by simp [I', e] at hx
    set Th := (fun x : ℝ × ℝ => G i₀ (x.1, x.2 * q x.1)) '' (I' ×ˢ Ioo 0 1)
    have hTh : IsPreconnected Th := (hI'.isPreconnected.prod isPreconnected_Ioo).image _
      (hGc.comp_continuousOn (continuousOn_fst.prodMk
        (continuousOn_snd.mul (hqc.comp continuousOn_fst fun x hx => hx.1.1))))
    have hsub : Th ⊆ univ \ (circleSet a ∪ circleSet b) := by
      rintro _ ⟨⟨u, l⟩, ⟨hu, hl⟩, rfl⟩
      have hq0 : q u ≠ 0 := fun h0 => by
        have := hsq u hu.1 (hne' u hu)
        simp [h0] at this
      refine apply_mem_compl W hG hGb (habs hu.1).2 ?_ (mul_ne_zero hl.1.ne' hq0) fun h0 => ?_
      · rw [abs_mul, abs_of_pos hl.1]
        nlinarith [hl.2, (hwin u (habs hu.1).1).1, abs_nonneg (q u)]
      · have h1 : (l - 1) * q u = 0 := by linear_combination h0
        exact (mul_ne_zero (by linarith [hl.2]) hq0) h1
    have hww : w ∈ I' := ⟨hw, by
      rcases eq_or_ne (w - u₀) 0 with h0 | h0
      · simp [h0] at hyw
      · exact mul_self_pos.2 h0⟩
    have hqw : q w ≠ 0 := fun h0 => by simp [h0] at hτ
    have habsq : |q w| = s * q w := by
      have := hsq w hw (hne' w hww)
      rcases hs1 with e | e <;> rw [e] at this ⊢
      · rw [abs_of_pos (by linarith)]; ring
      · rw [abs_of_neg (by linarith)]; ring
    refine connectedComponentIn_eq (hTh.subset_connectedComponentIn ?_ hsub ?_)
    · refine ⟨(y.1, y.2 / q y.1), ⟨⟨hyI, hyw⟩, ?_, ?_⟩, by simp only; rw [div_mul_cancel₀ _ hne]⟩
      · rcases hs1 with e | e <;> rw [e] at hy1 hy2
        · exact div_pos (by linarith) (by linarith)
        · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
      · rcases hs1 with e | e <;> rw [e] at hy1 hy2
        · rw [div_lt_one (by linarith)]; linarith
        · rw [div_lt_one_of_neg (by linarith)]; linarith
    · refine ⟨(w, τ * s / q w), ⟨hww, ?_, ?_⟩, by simp only; rw [div_mul_cancel₀ _ hqw]⟩
      · rcases hs1 with e | e <;> rw [e] at habsq ⊢
        · exact div_pos (by linarith [hτ.1]) (by linarith [hτ.1, hτ.2])
        · exact div_pos_of_neg_of_neg (by linarith [hτ.1]) (by linarith [hτ.1, hτ.2])
      · rcases hs1 with e | e <;> rw [e] at habsq ⊢
        · rw [div_lt_one (by linarith [hτ.1, hτ.2])]; linarith [hτ.2]
        · rw [div_lt_one_of_neg (by linarith [hτ.1, hτ.2])]; linarith [hτ.2]

omit [ChartedSpace ℂ S] in
/-- Two preconnected halves in a disjoint union of two open sets that both are met. -/
private theorem exists_sign {U V : Set S} (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V)
    {F : ℝ → Set S} (hF : ∀ e, IsPreconnected (F e)) (hsub : ∀ e, F e ⊆ U ∪ V) {p p' : S}
    (hp : p ∈ U) (hp' : p' ∈ V) (he : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ p ∈ F e)
    (he' : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ p' ∈ F e) :
    ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ F e ⊆ U ∧ F (-e) ⊆ V := by
  obtain ⟨e₁, he₁, hm₁⟩ := he
  obtain ⟨e₂, he₂, hm₂⟩ := he'
  have hu := (hF e₁).subset_left_of_subset_union hU hV hUV (hsub e₁) ⟨_, hm₁, hp⟩
  have hd := (hF e₂).subset_right_of_subset_union hU hV hUV (hsub e₂) ⟨_, hm₂, hp'⟩
  have hne : e₂ ≠ e₁ := fun e' => disjoint_left.1 hUV (hu hm₁) (hd (e' ▸ hm₁))
  refine ⟨e₁, he₁, hu, ?_⟩
  rwa [show -e₁ = e₂ by rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
    first | exact absurd rfl hne | norm_num]

/-- A straightening of the curve at the tangency in the square sorts its halves. -/
private theorem exists_coordinates
    (W : IsTangencyAt G h (fun j => a j ∘ Circle.exp) i₀ u₀ q ρ)
    (hG : IsBandFamily K G) (hr : r ∈ Ioo 0 ρ) {Ψ : OpenPartialHomeomorph S ℂ}
    (hΨ : IsStraightening 2 (G i₀ (u₀, 0)) Ψ)
    (hΨN : Ψ.source ⊆ G i₀ '' (Ioo (u₀ - r) (u₀ + r) ×ˢ Ioo (-ρ) ρ))
    (hΨax : ∀ z ∈ Ψ.source, z ∈ circleSet a ↔ (Ψ z).im = 0) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∃ e g : ℝ, (e = 1 ∨ e = -1) ∧ (g = 1 ∨ g = -1) ∧ ∀ z ∈ ball (0 : ℂ) 1,
      ∃ x ∈ Ioo (u₀ - r) (u₀ + r) ×ˢ Ioo (-ρ) ρ, G i₀ x = Ψ.symm z ∧
        (z.im = 0 → x.2 = q x.1) ∧ (0 < e * z.im → 0 < s * (x.2 - q x.1)) ∧
        (e * z.im < 0 → s * (x.2 - q x.1) < 0) ∧
        (z.im = 0 → z.re ≠ 0 → (x.1 - u₀) * (g * z.re) < 0) := by
  set Sq : Set (ℝ × ℝ) := Ioo (u₀ - r) (u₀ + r) ×ˢ Ioo (-ρ) ρ with hSq
  have hρ := W.radius_pos
  have hGi := hG.isBand i₀
  have hSqo : IsOpen Sq := isOpen_Ioo.prod isOpen_Ioo
  have himgo : ∀ O : Set (ℝ × ℝ), IsOpen O → O ⊆ Sq → IsOpen (G i₀ '' O) := fun O hO hsub =>
    hG.isBandSystem.isOpen_image i₀ O hO fun x hx =>
      ⟨mem_univ _, by linarith [(hsub hx).2.1, W.radius_lt],
        by linarith [(hsub hx).2.2, W.radius_lt]⟩
  have hcoord : ∀ z ∈ ball (0 : ℂ) 1, ∃ x ∈ Sq, G i₀ x = Ψ.symm z := fun z hz =>
    hΨN (Ψ.map_target (hΨ.target_eq ▸ hz))
  have hax : ∀ z ∈ ball (0 : ℂ) 1, ∀ x ∈ Sq, G i₀ x = Ψ.symm z → (x.2 = q x.1 ↔ z.im = 0) := by
    intro z hz x hx e
    have hzt : z ∈ Ψ.target := hΨ.target_eq ▸ hz
    rw [← mem_circleSet_iff W (abs_le.2 ⟨by linarith [hx.1.1, hr.2], by linarith [hx.1.2, hr.2]⟩)
      (abs_lt.2 hx.2).le]
    have := hΨax _ (Ψ.map_target hzt)
    rw [Ψ.right_inv hzt] at this
    rw [show G i₀ (x.1, x.2) = Ψ.symm z from e]
    exact this
  have hqc : ContinuousOn (fun x : ℝ × ℝ => s * (x.2 - q x.1)) Sq := continuousOn_const.mul
    (continuousOn_snd.sub ((W.contDiffOn.continuousOn.mono fun u hu =>
      ⟨by linarith [hu.1, hr.2], by linarith [hu.2, hr.2]⟩).comp continuousOn_fst
        fun x hx => hx.1))
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hzero : Ψ.symm 0 = G i₀ (u₀, 0) := by rw [← hΨ.map_self, Ψ.left_inv hΨ.mem_source]
  have hu₀Sq : (u₀, (0 : ℝ)) ∈ Sq :=
    ⟨⟨by linarith [hr.1], by linarith [hr.1]⟩, by linarith, hρ⟩
  -- points near the tangency
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1
    ((show ∀ᶠ x : ℝ × ℝ in 𝓝 (u₀, 0), G i₀ x ∈ Ψ.source from
      (hGi.contMDiff.continuous.continuousAt).preimage_mem_nhds
        (Ψ.open_source.mem_nhds hΨ.mem_source)).and (hSqo.eventually_mem hu₀Sq))
  have hδ2 : ∀ {x : ℝ × ℝ}, |x.1 - u₀| < δ → |x.2| < δ → G i₀ x ∈ Ψ.source ∧ x ∈ Sq :=
    fun {x} h1 h2 => hδ' (by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt h1 h2)
  -- the sides of the curve
  have hUD : Disjoint (G i₀ '' (Sq ∩ (fun x => s * (x.2 - q x.1)) ⁻¹' Ioi 0))
      (G i₀ '' (Sq ∩ (fun x => s * (x.2 - q x.1)) ⁻¹' Iio 0)) := disjoint_left.2 (by
    rintro z ⟨x, hx, e⟩ ⟨y, hy, e'⟩
    obtain rfl := eq_of_apply_eq_square W hG hr hx.1 hy.1 (e.trans e'.symm)
    exact lt_asymm (α := ℝ) hx.2 hy.2)
  obtain ⟨e, he, heU, heD⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      Ψ.symm '' (ball 0 1 ∩ {z | 0 < e * z.im}) ⊆
        G i₀ '' (Sq ∩ (fun x => s * (x.2 - q x.1)) ⁻¹' Ioi 0) ∧
      Ψ.symm '' (ball 0 1 ∩ {z | 0 < -e * z.im}) ⊆
        G i₀ '' (Sq ∩ (fun x => s * (x.2 - q x.1)) ⁻¹' Iio 0) := by
    have hδs : |s * (δ / 2)| < δ := by
      rcases hs with rfl | rfl <;> rw [abs_lt] <;> constructor <;> linarith
    have hnear : ∀ {x : ℝ × ℝ}, x ∈ Sq → G i₀ x ∈ Ψ.source → x.2 ≠ q x.1 → ∃ e : ℝ,
        (e = 1 ∨ e = -1) ∧ G i₀ x ∈ Ψ.symm '' (ball 0 1 ∩ {z | 0 < e * z.im}) := by
      intro x hx hsrc hne
      have hz : Ψ (G i₀ x) ∈ ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hsrc
      have him : (Ψ (G i₀ x)).im ≠ 0 := fun e => hne ((hax _ hz x hx (Ψ.left_inv hsrc).symm).2 e)
      rcases lt_or_gt_of_ne him with h' | h'
      · exact ⟨-1, Or.inr rfl, _, ⟨hz, by simpa using h'⟩, Ψ.left_inv hsrc⟩
      · exact ⟨1, Or.inl rfl, _, ⟨hz, by simpa using h'⟩, Ψ.left_inv hsrc⟩
    obtain ⟨hx₁, hx₁'⟩ := hδ2 (x := (u₀, s * (δ / 2))) (by simpa using hδ) hδs
    obtain ⟨hx₂, hx₂'⟩ := hδ2 (x := (u₀, -(s * (δ / 2)))) (by simpa using hδ)
      ((abs_neg _).trans_lt hδs)
    have hss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
    refine exists_sign (p := G i₀ (u₀, s * (δ / 2))) (p' := G i₀ (u₀, -(s * (δ / 2))))
      (himgo _ (hqc.isOpen_inter_preimage hSqo isOpen_Ioi) inter_subset_left)
      (himgo _ (hqc.isOpen_inter_preimage hSqo isOpen_Iio) inter_subset_left) hUD
      (fun e => (((convex_ball 0 1).inter (convex_halfSpace_gt
        (e • Complex.imCLM).toLinearMap.isLinear 0)).isPreconnected).image _
        (Ψ.continuousOn_symm.mono fun z hz => hΨ.target_eq ▸ hz.1)) ?_
      ⟨_, ⟨hx₁', show 0 < s * (s * (δ / 2) - q u₀) by
        rw [W.apply_eq_zero, sub_zero, ← mul_assoc, hss]; linarith⟩, rfl⟩
      ⟨_, ⟨hx₂', show s * (-(s * (δ / 2)) - q u₀) < 0 by
        rw [W.apply_eq_zero, sub_zero, mul_neg, ← mul_assoc, hss]; linarith⟩, rfl⟩
      (hnear hx₁' hx₁ (by simp [W.apply_eq_zero, hs0, hδ.ne']))
      (hnear hx₂' hx₂ (by simp [W.apply_eq_zero, hs0, hδ.ne']))
    rintro e _ ⟨z, ⟨hz, him⟩, rfl⟩
    obtain ⟨x, hx, hxe⟩ := hcoord z hz
    have hne : x.2 ≠ q x.1 := fun e' => by
      rw [mem_ofPred_eq, (hax z hz x hx hxe).1 e'] at him
      simp at him
    rcases lt_or_gt_of_ne (mul_ne_zero hs0 (sub_ne_zero.2 hne)) with h' | h'
    · exact Or.inr ⟨x, ⟨hx, h'⟩, hxe⟩
    · exact Or.inl ⟨x, ⟨hx, h'⟩, hxe⟩
  -- the sides of the tangency
  have hLR : Disjoint (G i₀ '' (Sq ∩ {x | x.1 < u₀})) (G i₀ '' (Sq ∩ {x | u₀ < x.1})) :=
    disjoint_left.2 (by
      rintro z ⟨x, hx, e⟩ ⟨y, hy, e'⟩
      obtain rfl := eq_of_apply_eq_square W hG hr hx.1 hy.1 (e.trans e'.symm)
      exact lt_asymm (α := ℝ) hx.2 hy.2)
  obtain ⟨g, hg, hgL, hgR⟩ : ∃ g : ℝ, (g = 1 ∨ g = -1) ∧
      Ψ.symm '' ((fun x : ℝ => (x : ℂ)) '' (Ioo (-1) 1 ∩ {x | 0 < g * x})) ⊆
        G i₀ '' (Sq ∩ {x | x.1 < u₀}) ∧
      Ψ.symm '' ((fun x : ℝ => (x : ℂ)) '' (Ioo (-1) 1 ∩ {x | 0 < -g * x})) ⊆
        G i₀ '' (Sq ∩ {x | u₀ < x.1}) := by
    have hball : ∀ {x : ℝ}, x ∈ Ioo (-1 : ℝ) 1 → (x : ℂ) ∈ ball (0 : ℂ) 1 := fun hx => by
      simpa [abs_lt] using hx
    have hqt : ∀ t : ℝ, ∀ᶠ x in 𝓝[>] (0 : ℝ), |q (u₀ + t * x)| < δ ∧ |t * x| < δ := fun t => by
      have hc : ContinuousAt q u₀ := (W.contDiffOn.contDiffAt
        (Icc_mem_nhds (by linarith) (by linarith))).continuousAt
      have h1 : Tendsto (fun x : ℝ => u₀ + t * x) (𝓝 0) (𝓝 u₀) := by
        simpa using (show Continuous fun x : ℝ => u₀ + t * x by fun_prop).tendsto 0
      exact nhdsWithin_le_nhds ((((hc.abs).tendsto.comp h1).eventually
        (eventually_lt_nhds (by simpa [W.apply_eq_zero] using hδ))).and
        ((show Continuous fun x : ℝ => |t * x| by fun_prop).continuousAt.eventually_lt
          continuousAt_const (by simpa using hδ)))
    obtain ⟨x, ⟨⟨hx₁, hx₂⟩, hx₃, hx₄⟩, hx0⟩ :=
      (((hqt 1).and (hqt (-1))).and self_mem_nhdsWithin).exists
    obtain ⟨hs₁, hq₁⟩ := hδ2 (x := (u₀ + 1 * x, q (u₀ + 1 * x))) (by simpa using hx₂) hx₁
    obtain ⟨hs₂, hq₂⟩ := hδ2 (x := (u₀ + -1 * x, q (u₀ + -1 * x))) (by simpa using hx₄) hx₃
    have hxpos : (0 : ℝ) < x := hx0
    have hin : ∀ y : ℝ × ℝ, y ∈ Sq → G i₀ y ∈ Ψ.source → y.2 = q y.1 → y.1 ≠ u₀ →
        ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
          G i₀ y ∈ Ψ.symm '' ((fun x : ℝ => (x : ℂ)) '' (Ioo (-1) 1 ∩ {x | 0 < e * x})) := by
      intro y hy hsrc hyq hyu
      have hz : Ψ (G i₀ y) ∈ ball (0 : ℂ) 1 := hΨ.target_eq ▸ Ψ.map_source hsrc
      have hzy := Ψ.left_inv hsrc
      have him := (hax _ hz y hy hzy.symm).1 hyq
      have hre : (Ψ (G i₀ y)).re ≠ 0 := fun h0 => hyu (by
        have : G i₀ y = G i₀ (u₀, 0) := by
          rw [← hzy, show Ψ (G i₀ y) = 0 from Complex.ext h0 him, hzero]
        exact congrArg Prod.fst (eq_of_apply_eq_square W hG hr hy hu₀Sq this))
      have hlt : (Ψ (G i₀ y)).re ∈ Ioo (-1 : ℝ) 1 :=
        abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hz))
      have heq : ((Ψ (G i₀ y)).re : ℂ) = Ψ (G i₀ y) := Complex.ext rfl (by simp [him])
      rcases lt_or_gt_of_ne hre with h' | h'
      · exact ⟨-1, Or.inr rfl, _, ⟨_, ⟨hlt, show (0 : ℝ) < -1 * _ by linarith⟩, heq⟩, hzy⟩
      · exact ⟨1, Or.inl rfl, _, ⟨_, ⟨hlt, show (0 : ℝ) < 1 * _ by linarith⟩, heq⟩, hzy⟩
    refine exists_sign
      (himgo _ (hSqo.inter (isOpen_lt continuous_fst continuous_const)) inter_subset_left)
      (himgo _ (hSqo.inter (isOpen_lt continuous_const continuous_fst)) inter_subset_left) hLR
      (fun e => ((((convex_Ioo _ _).inter (convex_halfSpace_gt
        (e • LinearMap.id (R := ℝ) (M := ℝ)).isLinear 0)).isPreconnected).image _
          Complex.continuous_ofReal.continuousOn).image _
        (Ψ.continuousOn_symm.mono (by
          rintro _ ⟨t, ht, rfl⟩
          exact hΨ.target_eq ▸ hball ht.1))) ?_
      (p := G i₀ (u₀ + -1 * x, q (u₀ + -1 * x))) (p' := G i₀ (u₀ + 1 * x, q (u₀ + 1 * x)))
      ⟨_, ⟨hq₂, show u₀ + -1 * x < u₀ by linarith⟩, rfl⟩
      ⟨_, ⟨hq₁, show u₀ < u₀ + 1 * x by linarith⟩, rfl⟩
      (hin _ hq₂ hs₂ rfl (by simp; linarith)) (hin _ hq₁ hs₁ rfl (by simp; linarith))
    rintro e _ ⟨_, ⟨t, ⟨ht, het⟩, rfl⟩, rfl⟩
    obtain ⟨y, hy, hye⟩ := hcoord _ (hball ht)
    have hyq : y.2 = q y.1 := (hax _ (hball ht) y hy hye).2 (by simp)
    rcases lt_trichotomy y.1 u₀ with h' | h' | h'
    · exact Or.inl ⟨y, ⟨hy, h'⟩, hye⟩
    · exfalso
      have e0 : Ψ.symm (t : ℂ) = Ψ.symm 0 := by
        rw [← hye, hzero, show y = (u₀, 0) from Prod.ext h' (by rw [hyq, h', W.apply_eq_zero])]
      have := Ψ.symm.injOn (by simpa [hΨ.target_eq, abs_lt] using ht)
        (by simp [hΨ.target_eq] : (0 : ℂ) ∈ Ψ.target) e0
      rw [mem_ofPred_eq, ofReal_eq_zero.1 this, mul_zero] at het
      exact lt_irrefl _ het
    · exact Or.inr ⟨y, ⟨hy, h'⟩, hye⟩
  refine ⟨e, g, he, hg, fun z hz => ?_⟩
  obtain ⟨x, hx, hxe⟩ := hcoord z hz
  have huniq : ∀ {P : Set (ℝ × ℝ)}, Ψ.symm z ∈ G i₀ '' (Sq ∩ P) → x ∈ P := by
    rintro P ⟨y, hy, hye⟩
    exact eq_of_apply_eq_square W hG hr hx hy.1 (hxe.trans hye.symm) ▸ hy.2
  refine ⟨x, hx, hxe, (hax z hz x hx hxe).2, fun h0 => huniq (heU ⟨z, ⟨hz, h0⟩, rfl⟩),
    fun h0 => huniq (heD ⟨z, ⟨hz, show 0 < -e * z.im by linarith⟩, rfl⟩), fun him hre => ?_⟩
  have hzre : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
  have hlt : z.re ∈ Ioo (-1 : ℝ) 1 :=
    abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (mem_ball_zero_iff.1 hz))
  have hg0 : g * z.re ≠ 0 := mul_ne_zero (by rcases hg with rfl | rfl <;> norm_num) hre
  rcases lt_or_gt_of_ne hg0 with h' | h'
  · have : u₀ < x.1 := huniq (P := {x | u₀ < x.1})
      (hgR ⟨z, ⟨z.re, ⟨hlt, show 0 < -g * z.re by linarith⟩, hzre⟩, rfl⟩)
    exact mul_neg_of_pos_of_neg (by linarith) h'
  · have : x.1 < u₀ := huniq (P := {x | x.1 < u₀}) (hgL ⟨z, ⟨z.re, ⟨hlt, h'⟩, hzre⟩, rfl⟩)
    exact mul_neg_of_neg_of_pos (by linarith) h'

variable [RiemannSurface S] in
/-- **The arc of a finger.**  An arc of `a` through the tangency, in a given neighbourhood, with
short paths `L` across it at its ends, four points there in the regions of `a` and the cores, and
the change between the thin regions of what is constant off a set that misses the paths. -/
theorem IsTangencyAt.exists_arc (W : IsTangencyAt G h (fun j => a j ∘ Circle.exp) i₀ u₀ q ρ)
    (hG : IsBandFamily K G) (ha : IsCurveFamily a)
    (hsm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hb : IsCurveFamily b) (hGb : ∀ i u, b i (Circle.exp u) = G i (u, 0))
    (hr : r ∈ Ioo 0 ρ)
    (hwin : ∀ u, |u - u₀| ≤ r → |q u| < ρ / 2 ∧ 0 < h i₀ u * h i₀ u₀ ∧
      (u ≠ u₀ → 0 < q u * h i₀ u₀))
    {N : Set S} (hN : N ∈ 𝓝 (G i₀ (u₀, 0))) :
    ∃ (k₀ : Fin d) (θ R : ℝ) (Ψ : OpenPartialHomeomorph S ℂ) (L : Set S) (P P' O O' : S),
      0 < R ∧ R < 1 ∧ IsStraightening 2 (G i₀ (u₀, 0)) Ψ ∧ Ψ.source ⊆ N ∧
      (∀ x : ℝ, |x| < 1 → Ψ.symm x = a k₀ (Circle.exp (θ + R * x))) ∧
      (∀ x ∈ Ψ.source, x ∈ circleSet a ↔ (Ψ x).im = 0) ∧
      IsCompact L ∧ L ⊆ Ψ.source ∧ Disjoint L (circleSet b) ∧
      (∀ x ∈ ({P, P', O, O'} : Set S), x ∈ L ∧ x ∈ univ \ (circleSet a ∪ circleSet b)) ∧
      (a k₀ (Circle.exp (θ - R / 2)) ∈ L ∧ a k₀ (Circle.exp (θ + R / 2)) ∈ L) ∧
      O' ∈ connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) O ∧
      (∀ τ ∈ Ioo 0 (min |q (u₀ - r)| |q (u₀ + r)|),
        connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) P ∪
          connectedComponentIn (univ \ (circleSet a ∪ circleSet b)) P' =
        connectedComponentIn (univ \ (circleSet a ∪ circleSet b))
            (G i₀ (u₀ - r, τ * Real.sign (h i₀ u₀))) ∪
          connectedComponentIn (univ \ (circleSet a ∪ circleSet b))
            (G i₀ (u₀ + r, τ * Real.sign (h i₀ u₀)))) ∧
      ∀ D, IsClosed D → Disjoint D L → ∀ f : S → ℤ,
        (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ D, ∀ v ∈ connectedComponentIn
          ((univ \ (circleSet a ∪ circleSet b)) \ D) u, f v = f u) →
        ∀ k l : ℤ, HasJump f (a k₀) (θ + R / 2) k → HasJump f (a k₀) (θ - R / 2) l →
          f P - f P' = (k - l) + (f O - f O') := by
  classical
  have hAc : IsClosed (circleSet a) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (ha.continuous k)).isClosed
  have hBc : IsClosed (circleSet b) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (hb.continuous k)).isClosed
  set Sq : Set (ℝ × ℝ) := Ioo (u₀ - r) (u₀ + r) ×ˢ Ioo (-ρ) ρ with hSq
  have hρ := W.radius_pos
  have h00 : h i₀ u₀ ≠ 0 := fun e => by
    have := W.birth
    simp [e] at this
  obtain ⟨hs1, hsx⟩ := sign_facts h00
  obtain ⟨hout, hthin⟩ := regions W hG hGb hr hwin rfl
  set s := Real.sign (h i₀ u₀)
  have hSqo : IsOpen Sq := isOpen_Ioo.prod isOpen_Ioo
  have hSqlt : ∀ {x}, x ∈ Sq → |x.1 - u₀| ≤ r ∧ |x.2| < 1 := fun hx =>
    ⟨abs_le.2 ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩,
      (abs_lt.2 hx.2).trans W.radius_lt⟩
  have himgo : ∀ O : Set (ℝ × ℝ), IsOpen O → O ⊆ Sq → IsOpen (G i₀ '' O) := fun O hO hsub =>
    hG.isBandSystem.isOpen_image i₀ O hO fun x hx =>
      ⟨mem_univ _, (abs_lt.1 (hSqlt (hsub hx)).2).1, (abs_lt.1 (hSqlt (hsub hx)).2).2⟩
  have hp₀ : G i₀ (u₀, 0) ∈ circleSet a :=
    (mem_circleSet_iff W (by simp [hρ.le]) (by simp [hρ.le])).2 W.apply_eq_zero.symm
  obtain ⟨k₀, w, hw⟩ := mem_iUnion.1 hp₀
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective w
  obtain ⟨R, Ψ, hR, hR1, hΨ, hΨN, hΨa, hΨax⟩ := exists_straightening_arc (n := 2) (by simp) ha
    (fun k => (hsm k).of_le (WithTop.coe_le_coe.2 le_top)) k₀ θ (U := N ∩ G i₀ '' Sq)
    (by
      rw [hw]
      exact inter_mem hN ((himgo Sq hSqo le_rfl).mem_nhds
        ⟨(u₀, 0), ⟨⟨by linarith [hr.1], by linarith [hr.1]⟩, by linarith, hρ⟩, rfl⟩))
  rw [hw] at hΨ
  obtain ⟨e, g, he, hg, hco⟩ := exists_coordinates W hG hr hΨ (fun z hz => (hΨN hz).2) hΨax hs1
  -- short paths off the cores at the ends
  set Pt : ℝ → ℝ → S := fun x t => Ψ.symm ((x : ℂ) + t * I) with hPt
  have hball : ∀ x t : ℝ, |x| ≤ 1 / 2 → |t| ≤ 1 / 4 → (x : ℂ) + t * I ∈ ball (0 : ℂ) 1 :=
    fun x t hx ht => mem_ball_zero_iff.2 (by
      refine (norm_add_le _ _).trans_lt ?_
      simp only [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Real.norm_eq_abs]
      linarith)
  have hxle : ∀ x : ℝ, x = 1 / 2 ∨ x = -(1 / 2) → |x| ≤ 1 / 2 := by
    rintro x (rfl | rfl) <;> norm_num [abs_of_pos]
  have hend : ∀ x : ℝ, x = 1 / 2 ∨ x = -(1 / 2) → ∀ᶠ t in 𝓝 (0 : ℝ), |t| ≤ 1 / 4 ∧
      Pt x t ∈ G i₀ '' (Sq ∩ ({y | 0 < s * y.2} ∩ {y | (y.1 - u₀) * (g * x) < 0})) := by
    intro x hx
    have hxb : (x : ℂ) + (0 : ℝ) * I ∈ ball (0 : ℂ) 1 := hball x 0 (hxle x hx) (by norm_num)
    obtain ⟨y, hy, hye, hyq, -, -, hyu⟩ := hco _ hxb
    have hside : (y.1 - u₀) * (g * x) < 0 := by
      have := hyu (by simp) (by rcases hx with rfl | rfl <;> simp)
      simpa using this
    have hne : y.1 ≠ u₀ := fun e' => by simp [e'] at hside
    have hopen : IsOpen ({y : ℝ × ℝ | 0 < s * y.2} ∩ {y | (y.1 - u₀) * (g * x) < 0}) :=
      (isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const)
    have h0 : Pt x 0 ∈ G i₀ '' (Sq ∩ ({y | 0 < s * y.2} ∩ {y | (y.1 - u₀) * (g * x) < 0})) :=
      ⟨y, ⟨hy, show 0 < s * y.2 by
        rw [hyq (by simp)]
        exact hsx _ ((hwin _ (hSqlt hy).1).2.2 hne), hside⟩, hye⟩
    have hc : ContinuousAt (Pt x) 0 :=
      (Ψ.continuousOn_symm.continuousAt (Ψ.open_target.mem_nhds (hΨ.target_eq ▸ hxb))).comp
        (f := fun t : ℝ => (x : ℂ) + t * I) (by fun_prop)
    exact ((eventually_abs_sub_lt (0 : ℝ) (show (0 : ℝ) < 1 / 4 by norm_num)).mono
      fun t ht => by simpa using ht.le).and
      (hc.preimage_mem_nhds ((himgo _ (hSqo.inter hopen) inter_subset_left).mem_nhds h0))
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1
    ((hend _ (Or.inl rfl)).and (hend _ (Or.inr rfl)))
  set t₁ := ε / 2 with ht₁
  have ht₁0 : 0 < t₁ := by positivity
  have hend' : ∀ x : ℝ, x = 1 / 2 ∨ x = -(1 / 2) → ∀ t ∈ Icc (-t₁) t₁, |t| ≤ 1 / 4 ∧
      ∃ y ∈ Sq, G i₀ y = Pt x t ∧ 0 < s * y.2 ∧ (y.1 - u₀) * (g * x) < 0 := by
    intro x hx t ht
    have h := hε' (y := t) (by
      rw [Real.dist_eq, sub_zero]
      exact (abs_le.2 ht).trans_lt (by linarith))
    rcases hx with rfl | rfl
    · obtain ⟨h1, y, ⟨hy, hy1, hy2⟩, hye⟩ := h.1
      exact ⟨h1, y, hy, hye, hy1, hy2⟩
    · obtain ⟨h1, y, ⟨hy, hy1, hy2⟩, hye⟩ := h.2
      exact ⟨h1, y, hy, hye, hy1, hy2⟩
  set Lset : Set S := Pt (1 / 2) '' Icc (-t₁) t₁ ∪ Pt (-(1 / 2)) '' Icc (-t₁) t₁ with hL
  have hxsets : ∀ x : ℝ, x = 1 / 2 ∨ x = -(1 / 2) → ∀ t ∈ Icc (-t₁) t₁, Pt x t ∈ Lset :=
    fun x hx t ht => by
      rcases hx with rfl | rfl
      exacts [Or.inl ⟨t, ht, rfl⟩, Or.inr ⟨t, ht, rfl⟩]
  have hLmem : ∀ z ∈ Lset, z ∈ Ψ.source ∧ z ∉ circleSet b := by
    intro z hz
    obtain ⟨x, hx, t, ht, rfl⟩ : ∃ x, (x = 1 / 2 ∨ x = -(1 / 2)) ∧
        ∃ t ∈ Icc (-t₁) t₁, Pt x t = z := by
      rcases hz with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
      exacts [⟨_, Or.inl rfl, t, ht, rfl⟩, ⟨_, Or.inr rfl, t, ht, rfl⟩]
    obtain ⟨htq, y, hy, hye, hy1, -⟩ := hend' x hx t ht
    refine ⟨Ψ.map_target (hΨ.target_eq ▸ hball x t (hxle x hx) htq), fun hm => ?_⟩
    rw [← hye] at hm
    rw [eq_zero_of_mem_circleSet hG hGb (hSqlt hy).2 hm, mul_zero] at hy1
    exact lt_irrefl _ hy1
  -- the four points and their regions
  have hctI : ∀ c : ℝ, (c = e ∨ c = -e) → c * t₁ ∈ Icc (-t₁) t₁ := fun c hc => by
    rcases hc with rfl | rfl <;> rcases he with rfl | rfl <;> constructor <;> linarith
  have hxe : ∀ x : ℝ, x = e / 2 ∨ x = -e / 2 → x = 1 / 2 ∨ x = -(1 / 2) := fun x hx => by
    rcases hx with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
  have hfour : ∀ x : ℝ, x = 1 / 2 ∨ x = -(1 / 2) → ∀ c : ℝ, (c = e ∨ c = -e) →
      ∃ y ∈ Sq, G i₀ y = Pt x (c * t₁) ∧ (y.1 - u₀) * (g * x) < 0 ∧ 0 < s * y.2 ∧
        (c = e → 0 < s * (y.2 - q y.1)) ∧ (c = -e → s * (y.2 - q y.1) < 0) := by
    intro x hx c hc
    obtain ⟨htq, y, hy, hye, hy1, hy2⟩ := hend' x hx _ (hctI c hc)
    obtain ⟨y', hy', hye', -, hup, hdn, -⟩ := hco _ (hball x (c * t₁) (hxle x hx) htq)
    obtain rfl := eq_of_apply_eq_square W hG hr hy' hy (hye'.trans hye.symm)
    refine ⟨y', hy, hye, hy2, hy1, fun hce => hup ?_, fun hce => hdn ?_⟩
    · rcases he with rfl | rfl <;> simp [hce, ht₁0]
    · rcases he with rfl | rfl <;> simp [hce, ht₁0]
  -- the change between the thin regions
  have hjump : ∀ D, IsClosed D → Disjoint D Lset → ∀ f : S → ℤ,
      (∀ u ∈ (univ \ (circleSet a ∪ circleSet b)) \ D, ∀ v ∈ connectedComponentIn
        ((univ \ (circleSet a ∪ circleSet b)) \ D) u, f v = f u) →
      ∀ x : ℝ, x = 1 / 2 ∨ x = -(1 / 2) → ∀ l : ℤ, HasJump f (a k₀) (θ + R * x) l →
        f (Pt x t₁) - f (Pt x (-t₁)) = l := by
    intro D hD hDL f hf x hx l hl
    set C := (circleSet a ∪ circleSet b) ∪ D with hC
    have hf' : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u := by
      have e' : Cᶜ = (univ \ (circleSet a ∪ circleSet b)) \ D := by ext; simp [hC]
      rw [e']
      exact hf
    have hxt : x ^ 2 + t₁ ^ 2 < 1 := by
      obtain ⟨c₁, c₂⟩ := abs_le.1 (hxle x hx)
      obtain ⟨c₃, c₄⟩ := abs_le.1 (hend' x hx t₁ ⟨by linarith, le_rfl⟩).1
      nlinarith
    have hnot : ∀ t ∈ Icc (-t₁) t₁, Pt x t ∉ circleSet b ∧ Pt x t ∉ D := fun t ht =>
      ⟨(hLmem _ (hxsets x hx t ht)).2, fun hm => disjoint_left.1 hDL hm (hxsets x hx t ht)⟩
    refine HS.sub_eq_of_vertical ((hAc.union hBc).union hD) hf' (ha.injective _)
      (ha.contMDiff _) (ha.velocity_ne_zero _) (m := 2) (by simp) hΨ hR hΨa ht₁0 hxt hl ?_
      fun t ht ht0 => ?_
    · have h0 := hnot 0 ⟨by linarith, ht₁0.le⟩
      have hy : Ψ.symm (x : ℂ) = Pt x 0 := by simp [hPt]
      have hxlt : |x| < 1 := (hxle x hx).trans_lt (by norm_num)
      obtain ⟨V, hV, hyV, hVc⟩ := exists_isOpen_arc ha k₀ (θ + R * x) (A := univ) univ_mem
      rw [← hΨa x hxlt] at hyV
      rw [← hy] at h0
      filter_upwards [hV.mem_nhds hyV, hBc.isOpen_compl.mem_nhds h0.1,
        hD.isOpen_compl.mem_nhds h0.2] with z hzV hzB hzD hz
      rcases hz with (hz | hz) | hz
      · obtain ⟨k, u, rfl⟩ := mem_iUnion.1 hz
        exact ⟨u, by rw [(hVc k u hzV).1]⟩
      · exact absurd hz hzB
      · exact absurd hz hzD
    · obtain ⟨htq, -⟩ := hend' x hx t ht
      obtain ⟨hnB, hnD⟩ := hnot t ht
      rintro ((h' | h') | h')
      · have hz := hball x t (hxle x hx) htq
        have := hΨax _ (Ψ.map_target (hΨ.target_eq ▸ hz))
        rw [Ψ.right_inv (hΨ.target_eq ▸ hz)] at this
        exact ht0 (by simpa using this.1 h')
      · exact hnB h'
      · exact hnD h'
  obtain ⟨y₁, hy₁, hy₁e, hy₁g, hy₁s, -, hy₁d⟩ :=
    hfour _ (hxe _ (Or.inr rfl)) (-e) (Or.inr rfl)
  obtain ⟨y₂, hy₂, hy₂e, hy₂g, hy₂s, -, hy₂d⟩ :=
    hfour _ (hxe _ (Or.inl rfl)) (-e) (Or.inr rfl)
  obtain ⟨y₃, hy₃, hy₃e, -, -, hy₃u, -⟩ := hfour _ (hxe _ (Or.inr rfl)) e (Or.inl rfl)
  obtain ⟨y₄, hy₄, hy₄e, -, -, hy₄u, -⟩ := hfour _ (hxe _ (Or.inl rfl)) e (Or.inl rfl)
  refine ⟨k₀, θ, R, Ψ, Lset, Pt (-e / 2) (-e * t₁), Pt (e / 2) (-e * t₁), Pt (-e / 2) (e * t₁),
    Pt (e / 2) (e * t₁), hR, hR1, hΨ, fun x hx => (hΨN hx).1, hΨa, hΨax, ?_, fun z hz =>
      (hLmem z hz).1,
    disjoint_left.2 fun z hz => (hLmem z hz).2, ?_, ?_, ?_, fun τ hτ => ?_,
    fun D hD hDL f hf k l hk hl => ?_⟩
  · refine IsCompact.union ?_ ?_ <;> refine isCompact_Icc.image_of_continuousOn ?_ <;>
      refine Ψ.continuousOn_symm.comp (by fun_prop) fun t ht => hΨ.target_eq ▸ ?_
    exacts [hball _ t (hxle _ (Or.inl rfl)) (hend' _ (Or.inl rfl) t ht).1,
      hball _ t (hxle _ (Or.inr rfl)) (hend' _ (Or.inr rfl) t ht).1]
  · intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact ⟨hxsets _ (hxe _ (Or.inr rfl)) _ (hctI _ (Or.inr rfl)),
        hy₁e ▸ (hthin y₁ hy₁ hy₁s (hy₁d rfl)).2.1⟩
    · exact ⟨hxsets _ (hxe _ (Or.inl rfl)) _ (hctI _ (Or.inr rfl)),
        hy₂e ▸ (hthin y₂ hy₂ hy₂s (hy₂d rfl)).2.1⟩
    · exact ⟨hxsets _ (hxe _ (Or.inr rfl)) _ (hctI _ (Or.inl rfl)),
        hy₃e ▸ (hout y₃ hy₃ (hy₃u rfl)).1⟩
    · exact ⟨hxsets _ (hxe _ (Or.inl rfl)) _ (hctI _ (Or.inl rfl)),
        hy₄e ▸ (hout y₄ hy₄ (hy₄u rfl)).1⟩
  · have h0 : ∀ x : ℝ, x = 1 / 2 ∨ x = -(1 / 2) → a k₀ (Circle.exp (θ + R * x)) ∈ Lset := by
      intro x hx
      rw [← hΨa x ((hxle x hx).trans_lt (by norm_num))]
      have := hxsets x hx 0 ⟨by linarith, ht₁0.le⟩
      simpa [hPt] using this
    constructor
    · rw [show θ - R / 2 = θ + R * (-(1 / 2)) by ring]
      exact h0 _ (Or.inr rfl)
    · rw [show θ + R / 2 = θ + R * (1 / 2) by ring]
      exact h0 _ (Or.inl rfl)
  · rw [← hy₃e, ← hy₄e]
    exact (hout y₃ hy₃ (hy₃u rfl)).2 y₄ hy₄ (hy₄u rfl)
  · rw [← hy₁e, ← hy₂e]
    obtain ⟨-, -, h₁⟩ := hthin y₁ hy₁ hy₁s (hy₁d rfl)
    obtain ⟨-, -, h₂⟩ := hthin y₂ hy₂ hy₂s (hy₂d rfl)
    have hl : u₀ - r ∈ Icc (u₀ - r) (u₀ + r) := ⟨le_rfl, by linarith [hr.1]⟩
    have hrm : u₀ + r ∈ Icc (u₀ - r) (u₀ + r) := ⟨by linarith [hr.1], le_rfl⟩
    have τl : τ ∈ Ioo 0 |q (u₀ - r)| := ⟨hτ.1, hτ.2.trans_le (min_le_left _ _)⟩
    have τr : τ ∈ Ioo 0 |q (u₀ + r)| := ⟨hτ.1, hτ.2.trans_le (min_le_right _ _)⟩
    have hge : g * e = 1 ∨ g * e = -1 := by
      rcases hg with rfl | rfl <;> rcases he with rfl | rfl <;> norm_num
    have hr0 := hr.1
    rcases hge with hge | hge
    · rw [h₂ (u₀ - r) hl (by nlinarith) τ τl, h₁ (u₀ + r) hrm (by nlinarith) τ τr, union_comm]
    · rw [h₁ (u₀ - r) hl (by nlinarith) τ τl, h₂ (u₀ + r) hrm (by nlinarith) τ τr]
  · have hk' := hjump D hD hDL f hf (1 / 2) (Or.inl rfl) k
      (by rwa [show θ + R * (1 / 2) = θ + R / 2 by ring])
    have hl' := hjump D hD hDL f hf (-(1 / 2)) (Or.inr rfl) l
      (by rwa [show θ + R * (-(1 / 2)) = θ - R / 2 by ring])
    rcases he with rfl | rfl <;> norm_num at hk' hl' ⊢ <;> linarith

end FarFloer.Signs

end
