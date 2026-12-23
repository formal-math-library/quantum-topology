/-
Normal pictures with other returning arcs.
-/
import Canon.Lemmas.Aarhus.Closure.Interval

/-!
# Returning arcs of a normal picture

The returning arcs of a normal picture, the times in `(π, 2π)`, may be replaced by arcs in space
which keep clear of the part in the box.

* `Aarhus.Closure.IsReturn γ C η`: the curves `η` are `γ` with the returning arcs `C`.
* `Aarhus.Closure.ReturnIsotopic γ C C'`: the two choices of returning arcs give isotopic links;
  `returnIsotopic_of_family` proves it from a family of such arcs.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff Real

noncomputable section

namespace Aarhus.Closure

variable {n : ℕ} {p : Fin n → ℝ} {h δ : ℝ} {γ γ' : Fin n → ℝ → ℝ × ℝ × ℝ}

/-- The curves `η` are `γ` on the marked times and `C` between them. -/
def IsReturn (γ C η : Fin n → ℝ → ℝ × ℝ × ℝ) : Prop :=
  IsLinkCurves η ∧ ∀ i, EqOn (η i) (γ i) (Icc 0 π) ∧ EqOn (η i) (C i) (Ioo π (2 * π))

/-- The curves with given returning arcs are determined by the data on one period. -/
theorem IsReturn.unique {C C' η η' : Fin n → ℝ → ℝ × ℝ × ℝ} (hη : IsReturn γ C η)
    (hη' : IsReturn γ' C' η') (h₁ : ∀ i, EqOn (γ i) (γ' i) (Icc 0 π))
    (h₂ : ∀ i, EqOn (C i) (C' i) (Ioo π (2 * π))) : η = η' := by
  funext i t
  obtain ⟨r, hr, hrt⟩ := ((hη.1.periodic i).sub (hη'.1.periodic i)).exists_mem_Ico
    Real.two_pi_pos t 0
  have he : η i r = η' i r := by
    rcases le_or_gt r π with h' | h'
    · rw [(hη.2 i).1 ⟨hr.1, h'⟩, (hη'.2 i).1 ⟨hr.1, h'⟩, h₁ i ⟨hr.1, h'⟩]
    · have hm : r ∈ Ioo π (2 * π) := ⟨h', by linarith [hr.2]⟩
      rw [(hη.2 i).2 hm, (hη'.2 i).2 hm, h₂ i hm]
  simp only [Pi.sub_apply, he, sub_self] at hrt
  exact sub_eq_zero.1 hrt

/-- A normal picture returns along its own arcs. -/
theorem IsNormal.isReturn (hN : IsNormal p h δ γ) : IsReturn γ γ γ :=
  ⟨hN.picture.isLink, fun _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- The two choices of returning arcs give isotopic links. -/
def ReturnIsotopic (γ C C' : Fin n → ℝ → ℝ × ℝ × ℝ) : Prop :=
  ∃ η η', IsReturn γ C η ∧ IsReturn γ C' η' ∧ CurveIsotopic η η'

theorem ReturnIsotopic.trans {C C' C'' D : Fin n → ℝ → ℝ × ℝ × ℝ}
    (hC : ReturnIsotopic γ C C') (hD : ReturnIsotopic γ D C'')
    (he : ∀ i, EqOn (C' i) (D i) (Ioo π (2 * π))) : ReturnIsotopic γ C C'' := by
  obtain ⟨η, η₁, hη, hη₁, hi⟩ := hC
  obtain ⟨η₂, η', hη₂, hη', hi'⟩ := hD
  obtain rfl := hη₁.unique hη₂ (fun _ _ _ => rfl) he
  exact ⟨η, η', hη, hη', hi.trans hi'⟩

/-- **Families of returning arcs.** A smooth family of embedded arcs between the lower and the
upper ends, equal to the returning arcs of a normal picture near the ends and clear of the box,
gives an isotopy of the links. -/
theorem returnIsotopic_of_family (hN : IsNormal p h δ γ) (C : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ)
    (hC : ∀ i, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => C q.1 i q.2) (univ ×ˢ Ioo π (2 * π)))
    {σ : ℝ} (hσ : 0 < σ) (hnear : ∀ a i, ∀ t ∈ Ioo π (π + σ) ∪ Ioo (2 * π - σ) (2 * π),
      C a i t = γ i t)
    (hd : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Ioo π (2 * π), deriv (C a i) t ≠ 0)
    (hinj : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i j, ∀ s ∈ Ioo π (2 * π), ∀ t ∈ Ioo π (2 * π),
      C a i s = C a j t → i = j ∧ s = t)
    (hclear : ∀ a ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Ioo π (2 * π),
      ¬((C a i t).1 ∈ Icc 0 1 ∧ (C a i t).2.2 ∈ Icc 0 h) ∨ 1 ≤ (C a i t).2.1) :
    ReturnIsotopic γ (C 0) (C 1) := by
  classical
  have hP := hN.picture
  set f : Fin n → ℝ × ℝ → ℝ × ℝ × ℝ := fun i q =>
    if q.2 ∈ Ioo π (2 * π) then C q.1 i q.2 else γ i q.2 with hf
  have hfe : ∀ i, ∀ q : ℝ × ℝ, (q.2 < π + σ ∨ 2 * π - σ < q.2) → f i q = γ i q.2 := by
    intro i q hq
    simp only [hf]
    split_ifs with hm
    · exact hnear _ i _ (hq.imp (fun h' => ⟨hm.1, h'⟩) fun h' => ⟨h', hm.2⟩)
    · rfl
  have hfc : ∀ i, ContDiff ℝ ∞ (f i) := fun i => by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hm : q.2 ∈ Ioo π (2 * π)
    · have ho : IsOpen ((univ : Set ℝ) ×ˢ Ioo π (2 * π)) := isOpen_univ.prod isOpen_Ioo
      refine ((hC i).contDiffAt (ho.mem_nhds ⟨mem_univ _, hm⟩)).congr_of_eventuallyEq ?_
      filter_upwards [ho.mem_nhds ⟨mem_univ q.1, hm⟩] with x hx
      simp only [hf, if_pos hx.2]
    · refine ((hP.isLink.contDiff i).comp contDiff_snd).contDiffAt.congr_of_eventuallyEq ?_
      rcases le_or_gt q.2 π with h' | h'
      · filter_upwards [continuous_snd.continuousAt.eventually_lt_const
          (show q.2 < π + σ by linarith)] with x hx using hfe i x (Or.inl hx)
      · have : 2 * π ≤ q.2 := not_lt.1 fun hlt => hm ⟨h', hlt⟩
        filter_upwards [continuous_snd.continuousAt.eventually_const_lt
          (show 2 * π - σ < q.2 by linarith)] with x hx using hfe i x (Or.inr hx)
  choose F hF hFp hFe using fun i => exists_contDiff_periodic Real.two_pi_pos (hfc i)
    (lt_min hσ Real.pi_pos) fun u t ht => by
      rw [abs_lt] at ht
      rw [hfe i _ (Or.inr (by linarith [min_le_left σ π, ht.1])),
        hfe i (u, t) (Or.inl (by linarith [min_le_right σ π, ht.2]))]
      exact hP.isLink.periodic i t
  set Γ : ℝ → Fin n → ℝ → ℝ × ℝ × ℝ := fun a i t => F i (a, t) with hΓ
  have hΓc : ∀ a i, ContDiff ℝ ∞ (Γ a i) := fun a i =>
    (hF i).comp (contDiff_const.prodMk contDiff_id)
  have hleft : ∀ a i, EqOn (Γ a i) (γ i) (Icc 0 π) := fun a i t ht =>
    (hFe i a t ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩).trans
      (hfe i (a, t) (Or.inl (by linarith [ht.2])))
  have hright : ∀ a i, EqOn (Γ a i) (C a i) (Ioo π (2 * π)) := fun a i t ht =>
    (hFe i a t ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩).trans (if_pos ht)
  have hlink : ∀ a ∈ Icc (0 : ℝ) 1, IsLinkCurves (Γ a) := by
    intro a ha
    refine isLinkCurves_of_halves (h := h) (hΓc a) (fun i => hFp i a) (fun i t ht => ?_)
      (fun i t ht => ?_) (fun i j s hs t ht he => ?_) (fun i j s hs t ht he => ?_)
      (fun i t ht => ?_) (fun i t ht => ?_)
    · rw [deriv_eq_of_eqOn_Icc Real.pi_pos ht ((hΓc a i).differentiable (by simp) t)
        ((hP.isLink.contDiff i).differentiable (by simp) t) (hleft a i)]
      exact hP.isLink.deriv_ne i t
    · rw [Filter.EventuallyEq.deriv_eq
        (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) (hright a i))]
      exact hd a ha i t ht
    · rw [hleft a i hs, hleft a j ht] at he
      exact hP.eq_of_eq ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩
        ⟨ht.1, by linarith [ht.2, Real.pi_pos]⟩ he
    · rw [hright a i hs, hright a j ht] at he
      exact hinj a ha i j s hs t ht he
    · rw [hleft a i ht]
      exact hN.mem_box i ht
    · rw [hright a i ht]
      exact hclear a ha i t ht
  exact ⟨Γ 0, Γ 1, ⟨hlink 0 ⟨le_rfl, zero_le_one⟩, fun i => ⟨hleft 0 i, hright 0 i⟩⟩,
    ⟨hlink 1 ⟨zero_le_one, le_rfl⟩, fun i => ⟨hleft 1 i, hright 1 i⟩⟩,
    curveIsotopic_of_family Γ hF hlink⟩

end Aarhus.Closure

end
