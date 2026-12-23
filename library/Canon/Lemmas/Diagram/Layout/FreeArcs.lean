/-
Two layouts of one frame lift to isotopic links.
-/
import Canon.Lemmas.Diagram.Layout.ArcStep
import Canon.Lemmas.Diagram.Layout.TreeMatch

/-!
# Two layouts of one frame

Two layouts of one frame with one ranking of the arcs and a spanning forest lift to isotopic
links.  Isotopies of the plane make them agree at the nodes and on the forest, and then the free
arcs of both are moved from the highest down to the same chords at the same heights.

## Main results

* `Diagram.Layout.IsLayout.spatiallyJoined_of_agree`: layouts that agree at the prohibited
  parameters, with normal heights.
* `Diagram.Layout.IsLayout.spatiallyJoined`: any two layouts.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Diagram.Layout

variable {k : ℕ} {F : Frame k} {η η₁ η₂ : ℝ} {rank : F.Arc → ℕ}
  {p q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)} {z w : Fin k → ℝ → ℝ}

/-- The heights of finitely many closed curves have an upper bound. -/
theorem exists_le_of_periodic {Z : Fin k → ℝ → ℝ} (hc : ∀ i, Continuous (Z i))
    (hp : ∀ i, Function.Periodic (Z i) (2 * Real.pi)) :
    ∃ H, 0 ≤ H ∧ ∀ x : CirclePoint k, Z x.1 x.2 ≤ H := by
  have hb : BddAbove (⋃ i, Set.range (Z i)) :=
    (isCompact_iUnion fun i =>
      (hp i).compact_of_continuous Real.two_pi_pos.ne' (hc i)).bddAbove
  obtain ⟨H, hH⟩ := hb
  exact ⟨max H 0, le_max_right _ _,
    fun x => (hH (mem_iUnion.2 ⟨x.1, mem_range_self x.2⟩)).trans (le_max_left _ _)⟩

/-- **Layouts that agree at the prohibited parameters.**  If their heights agree there too and
vanish near the two ends of every free arc, their lifts are isotopic. -/
theorem IsLayout.spatiallyJoined_of_agree (hp : IsLayout F η rank p z)
    (hq : IsLayout F η rank q w) (hS : F.IsSpanning)
    (hpq : ∀ x, F.Prohibited η x → p x.1 x.2 = q x.1 x.2)
    (hzw : ∀ x, F.Prohibited η x → z x.1 x.2 = w x.1 x.2)
    (hann : ∀ g, g ∉ F.tree → ∀ τ ∈ Icc (F.start g + η / 16) (F.start g + η) ∪
      Icc (F.stop g - η) (F.stop g - η / 16), z (F.comp g) τ = 0 ∧ w (F.comp g) τ = 0) :
    SpatiallyJoined p z q w := by
  classical
  choose! A wd Q hQ using fun g (hg : g ∉ F.tree) =>
    exists_isChord hp.toIsProjection hq.toIsProjection hpq hg (hS g)
  have hη := hp.margin.1
  choose! f m r hf hbr hr using fun g (hg : g ∉ F.tree) =>
    exists_profile (l := F.start g + η / 8) (a := F.start g + η / 4)
      (m₁ := chordStop F η g - 6 * wd g) (d := chordStop F η g - wd g)
      (b := chordStop F η g + wd g) (r₀ := F.stop g - η / 8) (by linarith)
      (by unfold chordStop; linarith [hp.margin.2 g, (hQ g hg).width_le, (hQ g hg).width_pos])
      (by linarith [(hQ g hg).width_pos]) (by linarith [(hQ g hg).width_pos])
      (by unfold chordStop; linarith [(hQ g hg).width_le, (hQ g hg).width_pos])
  have key : ∀ T : Finset F.Arc, (∀ g ∈ T, g ∉ F.tree) →
      (∀ g ∈ T, ∀ e, e ∉ F.tree → rank g < rank e → e ∈ T) →
      ∃ P Z P' Z', IsStage F p z A T P Z ∧ IsStage F q w A T P' Z' ∧
        ∀ g ∈ T, ∀ x, F.InArc g x → P x.1 x.2 = P' x.1 x.2 ∧ Z x.1 x.2 = Z' x.1 x.2 := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro hTfree hup
      rcases T.eq_empty_or_nonempty with rfl | hne
      · refine ⟨p, z, q, w, ⟨SpatiallyJoined.refl hp.isSpatial, fun _ _ => rfl, fun _ _ => rfl,
          by simp⟩, ⟨SpatiallyJoined.refl hq.isSpatial, fun _ _ => rfl, fun _ _ => rfl, by simp⟩,
          by simp⟩
      obtain ⟨g, hgT, hmin⟩ := T.exists_min_image rank hne
      obtain ⟨P, Z, P', Z', hst, hst', hsame⟩ := ih (T.erase g) (Finset.erase_ssubset hgT)
        (fun e he => hTfree e (Finset.mem_of_mem_erase he)) fun e he e' he' hlt =>
          Finset.mem_erase.2 ⟨fun h => (hmin e (Finset.mem_of_mem_erase he)).not_gt (h ▸ hlt),
            hup e (Finset.mem_of_mem_erase he) e' he' hlt⟩
      have hg := hTfree g hgT
      have hge : g ∉ T.erase g := Finset.notMem_erase g T
      have hlow : ∀ e, e ∉ F.tree → e ∉ T.erase g → rank e ≤ rank g := fun e he hnot => by
        by_contra hlt
        exact hnot (Finset.mem_erase.2 ⟨fun h => hlt (h ▸ le_rfl),
          hup g hgT e he (not_le.1 hlt)⟩)
      obtain ⟨H, hH0, hH⟩ := exists_le_of_periodic
        (fun i => (hst.joined.2.1.contDiff_height i).continuous) hst.joined.2.1.periodic_height
      obtain ⟨H', hH0', hH'⟩ := exists_le_of_periodic
        (fun i => (hst'.joined.2.1.contDiff_height i).continuous)
        hst'.joined.2.1.periodic_height
      have hfb : 0 < f g (chordStop F η g + wd g) :=
        (hf g hg).pos_stop (by linarith [(hQ g hg).width_pos]) (hbr g hg)
      obtain ⟨amp, hamp⟩ : ∃ amp : ℝ, H + H' < amp * f g (chordStop F η g + wd g) :=
        ⟨(H + H' + 1) / f g (chordStop F η g + wd g), by rw [div_mul_cancel₀ _ hfb.ne']; linarith⟩
      have h₁ := hst.next hp hg hge hlow
        (fun e he e' he' hne x hx => ((hQ e (hTfree e (Finset.mem_of_mem_erase he))).avoid
          e' he' hne x hx).1)
        (hQ g hg) (fun τ hτ => (hann g hg τ hτ).1) (hf g hg) (hbr g hg) (hr g hg) hH0 hH
        (by linarith)
      have h₂ := hst'.next hq hg hge hlow
        (fun e he e' he' hne x hx => ((hQ e (hTfree e (Finset.mem_of_mem_erase he))).avoid
          e' he' hne x hx).2)
        ((hQ g hg).swap hp.toIsProjection hpq) (fun τ hτ => (hann g hg τ hτ).2) (hf g hg)
        (hbr g hg) (hr g hg) hH0' hH' (by linarith)
      rw [Finset.insert_erase hgT] at h₁ h₂
      refine ⟨_, _, _, _, h₁, h₂, fun e he x hx => ?_⟩
      by_cases heg : e = g
      · subst heg
        obtain ⟨τ, hτ, hs⟩ := hx.exists_lift
        have hoff : ∀ f ∈ T.erase e, ¬ F.InArc f (F.comp e, τ) := fun f hf hf' =>
          (Finset.mem_erase.1 hf).1 (hf'.unique (Frame.inArc_of_mem hτ))
        rw [hs.apply_eq h₁.joined.2.1.periodic_proj, hs.apply_eq h₂.joined.2.1.periodic_proj,
          hs.apply_eq h₁.joined.2.1.periodic_height, hs.apply_eq h₂.joined.2.1.periodic_height,
          Frame.updateArc_of_mem e _ _ hτ, Frame.updateArc_of_mem e _ _ hτ,
          Frame.updateArc_of_mem e _ _ hτ, Frame.updateArc_of_mem e _ _ hτ,
          hst.proj_eq _ hoff, hst'.proj_eq _ hoff, hst.height_eq _ hoff, hst'.height_eq _ hoff,
          chordShift, chordShift, truncate, truncate, if_pos hτ, if_pos hτ, liftShift, liftShift,
          truncate, truncate]
        refine ⟨by abel, ?_⟩
        split_ifs with h
        · ring
        · rw [add_zero, add_zero]
          refine hzw (F.comp e, τ) ((Frame.prohibited_iff_of_mem hp.margin hg hτ).2 ?_)
          rcases not_and_or.1 h with h | h
          · exact Or.inl (by linarith [not_lt.1 h])
          · exact Or.inr (by linarith [not_lt.1 h])
      · have hne : ¬ F.InArc g x := fun h => heg (hx.unique h)
        have hu : ∀ t, t ∉ Icc (F.start g + η / 8) (F.stop g - η / 8) →
            liftShift F η z g amp (f g) t = 0 ∧ liftShift F η w g amp (f g) t = 0 := by
          intro t ht
          constructor <;> refine truncate_eq_zero (fun t ht h => ?_) ht <;>
            rw [(hf g hg).eq_zero t (fun h' => by
              rcases h with h | h <;> linarith [h'.1, h'.2, hr g hg]), mul_zero]
          · rw [(hann g hg t (h.imp (fun h => ⟨ht.1.le, by linarith⟩)
              fun h => ⟨by linarith, ht.2.le⟩)).1, sub_zero]
          · rw [(hann g hg t (h.imp (fun h => ⟨ht.1.le, by linarith⟩)
              fun h => ⟨by linarith, ht.2.le⟩)).2, sub_zero]
        have hd : ∀ (u : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (v : Fin k → ℝ → EuclideanSpace ℝ
            (Fin 2)), IsChord F η u v g (A g) (wd g) (Q g) →
            ∀ t, t ∉ Icc (F.start g + η / 2) (chordStop F η g + 2 * wd g) →
              chordShift F u g (Q g) t = 0 := fun u v hc t ht => by
          refine truncate_eq_zero (fun t ht h => ?_) ht
          rw [sub_eq_zero]
          have := hc.width_pos
          rcases h with h | h
          · exact hc.eq_start t ⟨ht.1.le, h.le⟩
          · rw [hc.eq_stop t ⟨by linarith, ht.2.le⟩, collapseMap_of_le_abs this (by
              rw [abs_of_pos (by linarith)]; linarith)]
        have hw1 := (hQ g hg).width_pos
        have hw2 := (hQ g hg).width_le
        have hηg := hp.margin.2 g
        have hbR : chordStop F η g = F.stop g - η / 4 := rfl
        rw [Frame.updateArc_of_not_inArc (by linarith) (by linarith) (hd p q (hQ g hg)) hne,
          Frame.updateArc_of_not_inArc (by linarith) (by linarith)
            (hd q p ((hQ g hg).swap hp.toIsProjection hpq)) hne,
          Frame.updateArc_of_not_inArc (by linarith) (by linarith) (fun t ht => (hu t ht).1) hne,
          Frame.updateArc_of_not_inArc (by linarith) (by linarith) (fun t ht => (hu t ht).2) hne]
        exact hsame e (Finset.mem_erase.2 ⟨heg, he⟩) x hx
  obtain ⟨P, Z, P', Z', hst, hst', hsame⟩ := key (Finset.univ.filter fun e => e ∉ F.tree)
    (fun g hg => (Finset.mem_filter.1 hg).2)
    fun g _ e he _ => Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩
  have hall : ∀ x : CirclePoint k, P x.1 x.2 = P' x.1 x.2 ∧ Z x.1 x.2 = Z' x.1 x.2 := by
    intro x
    rcases F.core_or_inArc x with hc | ⟨e, he, hex⟩
    · have hnot : ∀ e ∈ Finset.univ.filter (fun e => e ∉ F.tree), ¬ F.InArc e x :=
        fun e he h => h.not_core (Finset.mem_filter.1 he).2 hc
      rw [hst.proj_eq x hnot, hst'.proj_eq x hnot, hst.height_eq x hnot, hst'.height_eq x hnot]
      exact ⟨hpq x (Frame.prohibited_of_core hη.le hc), hzw x (Frame.prohibited_of_core hη.le hc)⟩
    · exact hsame e (Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩) x hex
  have eP : P = P' := funext fun i => funext fun t => (hall (i, t)).1
  have eZ : Z = Z' := funext fun i => funext fun t => (hall (i, t)).2
  subst eP eZ
  exact hst.joined.trans hst'.joined.symm

/-- **Two layouts of one frame with one ranking lift to isotopic links.** -/
theorem IsLayout.spatiallyJoined (hp : IsLayout F η₁ rank p z) (hq : IsLayout F η₂ rank q w)
    (hF : F.IsForest) (hS : F.IsSpanning) : SpatiallyJoined p z q w := by
  obtain ⟨η, p', -, -, -, hp', hq', hj, hagree⟩ := exists_treeMatch hp hq hF
  obtain ⟨z₀, w₀, hp₀, hq₀, hz, hw, hzw, hann⟩ := exists_normalHeight hp' hq'
  refine hj.trans (hz.trans ((hp₀.spatiallyJoined_of_agree hq₀ hS
    (fun x hx => hagree x (hx.mono (by linarith [hp'.margin.1]))) hzw fun g hg τ hτ => ?_).trans
      hw.symm))
  have := hp'.margin.1
  refine hann g hg τ (hτ.imp (fun h => ?_) fun h => ?_) <;>
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

end Diagram.Layout
