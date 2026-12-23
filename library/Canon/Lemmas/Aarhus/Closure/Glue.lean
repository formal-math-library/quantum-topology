/-
A normal closure picture with prescribed arcs in the box.
-/
import Canon.Lemmas.Aarhus.Closure.Interval

/-!
# Another part in the box

The part in the box of a normal closure picture may be replaced by any disjoint embedded arcs that
leave the faces along the same vertical lines with unit speed: together with the old returning
arcs they are again a normal picture.

* `Aarhus.Closure.IsNormal.exists_glue_arcs`
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

variable {m : ℕ} {p : Fin m → ℝ} {h δ : ℝ} {γ μ : Fin m → ℝ → ℝ × ℝ × ℝ}

/-- **Another part in the box.** A normal picture may be given any disjoint embedded arcs in the
box that run down the same lines with unit speed near the marks. -/
theorem IsNormal.exists_glue_arcs (hN : IsNormal p h δ γ) (hc : ∀ i, ContDiff ℝ ∞ (μ i))
    (hd : ∀ i, ∀ t ∈ Icc 0 π, deriv (μ i) t ≠ 0)
    (hi : ∀ i j, ∀ s ∈ Icc 0 π, ∀ t ∈ Icc 0 π, μ i s = μ j t → i = j ∧ s = t)
    (h0 : ∀ i, ∀ᶠ t in 𝓝 (0 : ℝ), μ i t = (p i, 0, h - t))
    (hπ : ∀ i, ∀ᶠ t in 𝓝 π, μ i t = (p i, 0, π - t))
    (hin : ∀ i, ∀ t ∈ Ioo 0 π, μ i t ∈ TangleB.openBox 1 h) :
    ∃ (γ' : Fin m → ℝ → ℝ × ℝ × ℝ) (δ' : ℝ), IsNormal p h δ' γ' ∧
      ∀ i, EqOn (μ i) (γ' i) (Icc 0 π) := by
  have hP := hN.picture
  have hπp := Real.pi_pos
  obtain ⟨e, ⟨heδ, heπ, hline⟩, he⟩ : ∃ e : ℝ, (e ≤ δ ∧ 2 * e ≤ π ∧ ∀ i,
      (∀ t, |t| < e → μ i t = (p i, 0, h - t)) ∧
      ∀ t, |t - π| < e → μ i t = (p i, 0, π - t)) ∧ 0 < e := by
    have hle : ∀ {c : ℝ}, 0 < c → ∀ᶠ e in 𝓝[>] (0 : ℝ), e ≤ c := fun hc =>
      (eventually_le_nhds hc).filter_mono nhdsWithin_le_nhds
    have hev : ∀ᶠ e in 𝓝[>] (0 : ℝ), e ≤ δ ∧ 2 * e ≤ π ∧ ∀ i,
        (∀ t, |t| < e → μ i t = (p i, 0, h - t)) ∧
        ∀ t, |t - π| < e → μ i t = (p i, 0, π - t) := by
      refine (hle hN.delta_pos).and (((hle (half_pos hπp)).mono fun e h' => by linarith).and
        (eventually_all.2 fun i => ?_))
      obtain ⟨e₁, he₁, hb₁⟩ := Metric.eventually_nhds_iff.1 (h0 i)
      obtain ⟨e₂, he₂, hb₂⟩ := Metric.eventually_nhds_iff.1 (hπ i)
      filter_upwards [hle he₁, hle he₂] with e s1 s2
      exact ⟨fun t ht => hb₁ (by rw [Real.dist_eq, sub_zero]; linarith),
        fun t ht => hb₂ (by rw [Real.dist_eq]; linarith)⟩
    exact (hev.and self_mem_nhdsWithin).exists
  set f : Fin m → ℝ → ℝ × ℝ × ℝ := fun i t => if t < π then μ i t else γ i t with hf
  have hfγ : ∀ i t, π - e < t → f i t = γ i t := fun i t ht => by
    simp only [hf]
    split_ifs with hlt
    · rw [(hline i).2 t (abs_lt.2 ⟨by linarith, by linarith⟩),
        hN.bottom_line i t (abs_le.2 ⟨by linarith, by linarith⟩)]
    · rfl
  have hfc : ∀ i, ContDiff ℝ ∞ (f i) := fun i => by
    rw [contDiff_iff_contDiffAt]
    intro t
    rcases lt_or_ge t π with ht | ht
    · exact (hc i).contDiffAt.congr_of_eventuallyEq
        ((eventually_lt_nhds ht).mono fun x hx => if_pos hx)
    · exact (hP.isLink.contDiff i).contDiffAt.congr_of_eventuallyEq
        ((eventually_gt_nhds (show π - e < t by linarith)).mono fun x hx => hfγ i x hx)
  choose F hF hFp hFe using fun i => exists_contDiff_periodic (P := ℝ) Real.two_pi_pos
    (f := fun q : ℝ × ℝ => f i q.2) ((hfc i).comp contDiff_snd) he fun _ t ht => by
      have ht' := abs_lt.1 ht
      show f i (t + 2 * π) = f i t
      rw [hfγ i _ (by linarith), hP.isLink.periodic i t, show f i t = μ i t from
        if_pos (by linarith), (hline i).1 t ht, hN.top_line i t (ht.le.trans heδ)]
  set γ' : Fin m → ℝ → ℝ × ℝ × ℝ := fun i t => F i (0, t) with hγ'
  have hc' : ∀ i, ContDiff ℝ ∞ (γ' i) := fun i =>
    (hF i).comp (contDiff_const.prodMk contDiff_id)
  have hleft : ∀ i, EqOn (μ i) (γ' i) (Icc 0 π) := fun i t ht => by
    refine Eq.trans ?_ (hFe i 0 t ⟨ht.1, by linarith [ht.2]⟩).symm
    rcases ht.2.eq_or_lt with rfl | hlt
    · rw [show f i π = γ i π from hfγ i π (by linarith), (hline i).2 π (by simpa using he),
        hN.bottom_line i π (by simpa using hN.delta_pos.le)]
    · exact (if_pos hlt).symm
  have hright : ∀ i, EqOn (γ' i) (γ i) (Icc π (2 * π)) := fun i t ht =>
    (hFe i 0 t ⟨by linarith [ht.1], ht.2⟩).trans (hfγ i t (by linarith [ht.1]))
  have htop : ∀ i t, |t| < e → γ' i t = (p i, 0, h - t) := fun i t ht => by
    have ht' := abs_lt.1 ht
    rcases le_or_gt 0 t with h' | h'
    · rw [← hleft i ⟨h', by linarith⟩, (hline i).1 t ht]
    · show F i (0, t) = _
      rw [← hFp i 0 t, ← hN.top_line i t (ht.le.trans heδ), ← hP.isLink.periodic i t]
      exact hright i ⟨by linarith, by linarith⟩
  have hbot : ∀ i t, |t - π| < e → γ' i t = (p i, 0, π - t) := fun i t ht => by
    have ht' := abs_lt.1 ht
    rcases le_or_gt t π with h' | h'
    · rw [← hleft i ⟨by linarith, h'⟩, (hline i).2 t ht]
    · rw [hright i ⟨h'.le, by linarith⟩, hN.bottom_line i t (ht.le.trans heδ)]
  have hin' : ∀ i, ∀ t ∈ Ioo 0 π, γ' i t ∈ TangleB.openBox 1 h := fun i t ht => by
    rw [← hleft i (Ioo_subset_Icc_self ht)]
    exact hin i t ht
  have hlink : IsLinkCurves γ' := by
    refine isLinkCurves_of_halves (h := h) hc' (fun i t => hFp i 0 t) (fun i t ht => ?_)
      (fun i t ht => ?_) (fun i j s hs t ht he' => ?_) (fun i j s hs t ht he' => ?_)
      (fun i t ht => ?_) (fun i t ht => ?_)
    · rw [deriv_eq_of_eqOn_Icc hπp ht ((hc' i).differentiable (by simp) t)
        ((hc i).differentiable (by simp) t) (hleft i).symm]
      exact hd i t ht
    · rw [deriv_eq_of_eqOn_Icc (by linarith) (Ioo_subset_Icc_self ht)
        ((hc' i).differentiable (by simp) t)
        ((hP.isLink.contDiff i).differentiable (by simp) t) (hright i)]
      exact hP.isLink.deriv_ne i t
    · rw [← hleft i hs, ← hleft j ht] at he'
      exact hi i j s hs t ht he'
    · rw [hright i (Ioo_subset_Icc_self hs), hright j (Ioo_subset_Icc_self ht)] at he'
      exact hP.eq_of_eq ⟨by linarith [hs.1], by linarith [hs.2]⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩ he'
    · rcases ht.1.eq_or_lt with rfl | h'
      · rw [htop i 0 (by simpa using he)]
        exact ⟨Ioo_subset_Icc_self (hP.mem i), ⟨by simpa using hP.height_pos.le, by simp⟩, one_pos⟩
      rcases ht.2.eq_or_lt with rfl | h''
      · rw [hbot i π (by simpa using he)]
        exact ⟨Ioo_subset_Icc_self (hP.mem i), ⟨by simp, by simpa using hP.height_pos.le⟩, one_pos⟩
      obtain ⟨g1, g2, -, g4, g5, g6⟩ := hin' i t ⟨h', h''⟩
      exact ⟨⟨g1.le, g2.le⟩, ⟨g5.le, g6.le⟩, g4⟩
    · rw [hright i (Ioo_subset_Icc_self ht)]
      exact Or.inl (hP.outside i t ⟨ht.1, by linarith [ht.2]⟩).2
  exact ⟨γ', e / 2, ⟨⟨hlink, hP.height_pos, hP.inj, hP.mem, fun _ => hπp,
    fun _ => by linarith, fun i => by rw [htop i 0 (by simpa using he)]; simp,
    fun i => by rw [hbot i π (by simpa using he)]; simp, hin',
    fun i t ht => by
      rw [hright i ⟨ht.1.le, by linarith [ht.2]⟩]
      exact hP.outside i t ht⟩, half_pos he,
    fun i t ht => htop i t (ht.trans_lt (half_lt_self he)),
    fun i t ht => hbot i t (ht.trans_lt (half_lt_self he))⟩, hleft⟩

end Aarhus.Closure

end
