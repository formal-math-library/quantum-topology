/-
Two layouts of one frame with the same held arcs are joined.
-/
import Canon.Lemmas.Diagram.Layout.FreeArcs
import Canon.Lemmas.Diagram.Layout.Held.ArcStep
import Canon.Lemmas.Diagram.Layout.Held.Heights

/-!
# Two layouts with the same held arcs

Two layouts of one frame that agree near their held arcs are joined by smooth families that rest
near these arcs, if the forest spans and starts from them, and if both the region of the held arcs
and its complement are connected.  Without held arcs this is the comparison of two layouts.

## Main results

* `Diagram.Layout.IsLayoutOff.joinedOff_of_agree`: layouts that agree at the prohibited parameters,
  with normal heights.
* `Diagram.Layout.IsLayoutOff.joinedOff`: any two layouts.
-/

open scoped ContDiff Topology
open Set

noncomputable section

namespace Diagram.Layout.IsLayoutOff

variable {k : ℕ} {F : Frame k} {H : Finset F.Arc} {O : Set (EuclideanSpace ℝ (Fin 2))}
  {η η₁ η₂ : ℝ} {rank : F.Arc → ℕ} {p q : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)}
  {z w : Fin k → ℝ → ℝ}

/-- **Layouts that agree at the prohibited parameters and on the held arcs.**  If their heights
agree there too and vanish near the two ends of every free arc, the two are joined off the held
arcs. -/
theorem joinedOff_of_agree (hO : ∀ u ∈ O, ∀ u' ∈ O, SmoothlyJoinedIn O u u')
    (hp : IsLayoutOff F H O η rank p z) (hq : IsLayoutOff F H O η rank q w) (hS : F.IsSpanningOff H)
    (hpq : ∀ x, F.Prohibited η x → p x.1 x.2 = q x.1 x.2)
    (hzw : ∀ x, F.Prohibited η x → z x.1 x.2 = w x.1 x.2)
    (hheld : ∀ x ∈ F.held H, p x.1 x.2 = q x.1 x.2 ∧ z x.1 x.2 = w x.1 x.2)
    (hann : ∀ g, g ∉ F.tree → ∀ τ ∈ Icc (F.start g + η / 16) (F.start g + η) ∪
      Icc (F.stop g - η) (F.stop g - η / 16), z (F.comp g) τ = 0 ∧ w (F.comp g) τ = 0) :
    JoinedOff (F.held H) O p z q w := by
  classical
  choose! A wd Q hQ using fun g (hg : g ∉ F.tree ∧ g ∉ H) =>
    hp.exists_isChordOff hq hO hpq hg.1 hg.2 (hS g hg.2)
  have hη := hp.margin.1
  choose! f m r hf hbr hr using fun g (hg : g ∉ F.tree ∧ g ∉ H) =>
    exists_profile (l := F.start g + η / 8) (a := F.start g + η / 4)
      (m₁ := chordStop F η g - 6 * wd g) (d := chordStop F η g - wd g)
      (b := chordStop F η g + wd g) (r₀ := F.stop g - η / 8) (by linarith)
      (by unfold chordStop; linarith [hp.margin.2 g, (hQ g hg).width_le, (hQ g hg).width_pos])
      (by linarith [(hQ g hg).width_pos]) (by linarith [(hQ g hg).width_pos])
      (by unfold chordStop; linarith [(hQ g hg).width_le, (hQ g hg).width_pos])
  have key : ∀ T : Finset F.Arc, (∀ g ∈ T, g ∉ F.tree ∧ g ∉ H) →
      (∀ g ∈ T, ∀ e, e ∉ F.tree ∧ e ∉ H → rank g < rank e → e ∈ T) →
      ∃ P Z P' Z', IsStageOff F H O p z A T P Z ∧ IsStageOff F H O q w A T P' Z' ∧
        ∀ g ∈ T, ∀ x, F.InArc g x → P x.1 x.2 = P' x.1 x.2 ∧ Z x.1 x.2 = Z' x.1 x.2 := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro hTfree hup
      rcases T.eq_empty_or_nonempty with rfl | hne
      · refine ⟨p, z, q, w, ⟨.refl hp.isSpatialOff, fun _ _ => rfl, fun _ _ => rfl, by simp⟩,
          ⟨.refl hq.isSpatialOff, fun _ _ => rfl, fun _ _ => rfl, by simp⟩, by simp⟩
      obtain ⟨g, hgT, hmin⟩ := T.exists_min_image rank hne
      obtain ⟨P, Z, P', Z', hst, hst', hsame⟩ := ih (T.erase g) (Finset.erase_ssubset hgT)
        (fun e he => hTfree e (Finset.mem_of_mem_erase he)) fun e he e' he' hlt =>
          Finset.mem_erase.2 ⟨fun h => (hmin e (Finset.mem_of_mem_erase he)).not_gt (h ▸ hlt),
            hup e (Finset.mem_of_mem_erase he) e' he' hlt⟩
      have hg := hTfree g hgT
      have hge : g ∉ T.erase g := Finset.notMem_erase g T
      have hlow : ∀ e ∉ H, e ∉ F.tree → e ∉ T.erase g → rank e ≤ rank g := fun e heH he hnot => by
        by_contra hlt
        exact hnot (Finset.mem_erase.2 ⟨fun h => hlt (h ▸ le_rfl),
          hup g hgT e ⟨he, heH⟩ (not_le.1 hlt)⟩)
      have hPZ := hst.joined.isSpatialOff.2
      have hPZ' := hst'.joined.isSpatialOff.2
      obtain ⟨M, hM0, hM⟩ := exists_le_of_periodic
        (fun i => (hPZ.contDiff_height i).continuous) hPZ.periodic_height
      obtain ⟨M', hM0', hM'⟩ := exists_le_of_periodic
        (fun i => (hPZ'.contDiff_height i).continuous) hPZ'.periodic_height
      have hfb : 0 < f g (chordStop F η g + wd g) :=
        (hf g hg).pos_stop (by linarith [(hQ g hg).width_pos]) (hbr g hg)
      obtain ⟨amp, hamp⟩ : ∃ amp : ℝ, M + M' < amp * f g (chordStop F η g + wd g) :=
        ⟨(M + M' + 1) / f g (chordStop F η g + wd g), by rw [div_mul_cancel₀ _ hfb.ne']; linarith⟩
      have h₁ := hst.next hp hg.1 hg.2 hge hlow
        (fun e he e' heH' he' hne x hx => ((hQ e (hTfree e (Finset.mem_of_mem_erase he))).avoid
          e' heH' he' hne x hx).1)
        (hQ g hg) (fun τ hτ => (hann g hg.1 τ hτ).1) (hf g hg) (hbr g hg) (hr g hg) hM0 hM
        (by linarith)
      have h₂ := hst'.next hq hg.1 hg.2 hge hlow
        (fun e he e' heH' he' hne x hx => ((hQ e (hTfree e (Finset.mem_of_mem_erase he))).avoid
          e' heH' he' hne x hx).2)
        ((hQ g hg).swap hp.toIsProjection hpq) (fun τ hτ => (hann g hg.1 τ hτ).2) (hf g hg)
        (hbr g hg) (hr g hg) hM0' hM' (by linarith)
      rw [Finset.insert_erase hgT] at h₁ h₂
      refine ⟨_, _, _, _, h₁, h₂, fun e he x hx => ?_⟩
      by_cases heg : e = g
      · subst heg
        obtain ⟨τ, hτ, hs⟩ := hx.exists_lift
        have hoff : ∀ f ∈ T.erase e, ¬ F.InArc f (F.comp e, τ) := fun f hf hf' =>
          (Finset.mem_erase.1 hf).1 (hf'.unique (Frame.inArc_of_mem hτ))
        rw [hs.apply_eq h₁.joined.isSpatialOff.2.periodic_proj,
          hs.apply_eq h₂.joined.isSpatialOff.2.periodic_proj,
          hs.apply_eq h₁.joined.isSpatialOff.2.periodic_height,
          hs.apply_eq h₂.joined.isSpatialOff.2.periodic_height,
          Frame.updateArc_of_mem e _ _ hτ, Frame.updateArc_of_mem e _ _ hτ,
          Frame.updateArc_of_mem e _ _ hτ, Frame.updateArc_of_mem e _ _ hτ,
          hst.proj_eq _ hoff, hst'.proj_eq _ hoff, hst.height_eq _ hoff, hst'.height_eq _ hoff,
          chordShift, chordShift, truncate, truncate, if_pos hτ, if_pos hτ, liftShift, liftShift,
          truncate, truncate]
        refine ⟨by abel, ?_⟩
        split_ifs with h
        · ring
        · rw [add_zero, add_zero]
          refine hzw (F.comp e, τ) ((Frame.prohibited_iff_of_mem hp.margin hg.1 hτ).2 ?_)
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
          · rw [(hann g hg.1 t (h.imp (fun h => ⟨ht.1.le, by linarith⟩)
              fun h => ⟨by linarith, ht.2.le⟩)).1, sub_zero]
          · rw [(hann g hg.1 t (h.imp (fun h => ⟨ht.1.le, by linarith⟩)
              fun h => ⟨by linarith, ht.2.le⟩)).2, sub_zero]
        have hd : ∀ (u : Fin k → ℝ → EuclideanSpace ℝ (Fin 2)) (v : Fin k → ℝ → EuclideanSpace ℝ
            (Fin 2)), IsChordOff F H η u v g (A g) (wd g) (Q g) →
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
  obtain ⟨P, Z, P', Z', hst, hst', hsame⟩ := key (Finset.univ.filter fun e => e ∉ F.tree ∧ e ∉ H)
    (fun g hg => (Finset.mem_filter.1 hg).2)
    fun g _ e he _ => Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩
  have hall : ∀ x : CirclePoint k, P x.1 x.2 = P' x.1 x.2 ∧ Z x.1 x.2 = Z' x.1 x.2 := by
    intro x
    rcases F.core_or_inArc x with hc | ⟨e, he, hex⟩
    · have hnot : ∀ e ∈ Finset.univ.filter (fun e => e ∉ F.tree ∧ e ∉ H), ¬ F.InArc e x :=
        fun e he h => h.not_core (Finset.mem_filter.1 he).2.1 hc
      rw [hst.proj_eq x hnot, hst'.proj_eq x hnot, hst.height_eq x hnot, hst'.height_eq x hnot]
      exact ⟨hpq x (Frame.prohibited_of_core hη.le hc), hzw x (Frame.prohibited_of_core hη.le hc)⟩
    · by_cases heH : e ∈ H
      · have hnot : ∀ e' ∈ Finset.univ.filter (fun e => e ∉ F.tree ∧ e ∉ H), ¬ F.InArc e' x :=
          fun e' he' h => (Finset.mem_filter.1 he').2.2 (h.unique hex ▸ heH)
        rw [hst.proj_eq x hnot, hst'.proj_eq x hnot, hst.height_eq x hnot, hst'.height_eq x hnot]
        exact hheld x (hex.mem_held heH)
      · exact hsame e (Finset.mem_filter.2 ⟨Finset.mem_univ e, he, heH⟩) x hex
  have eP : P = P' := funext fun i => funext fun t => (hall (i, t)).1
  have eZ : Z = Z' := funext fun i => funext fun t => (hall (i, t)).2
  subst eP eZ
  exact hst.joined.trans hst'.joined.symm

/-- **Two layouts of one frame with the same held arcs are joined off these arcs.** -/
theorem joinedOff (hOc : IsClosed O) (hOc' : IsPreconnected Oᶜ)
    (hO : ∀ u ∈ O, ∀ u' ∈ O, SmoothlyJoinedIn O u u') (hp : IsLayoutOff F H O η₁ rank p z)
    (hq : IsLayoutOff F H O η₂ rank q w) (hF : F.IsForestOff H) (hS : F.IsSpanningOff H)
    (hpq : ∀ x ∈ F.held H, p x.1 =ᶠ[𝓝 x.2] q x.1) : JoinedOff (F.held H) O p z q w := by
  obtain ⟨η, p', -, hp', hq', hj, hheld, hagree⟩ := exists_treeMatch hOc hOc' hp hq hF hpq
  obtain ⟨z₀, w₀, hp₀, hq₀, hz, hw, hzw, hann⟩ := exists_normalHeight hp' hq'
  refine hj.trans (hz.trans ((joinedOff_of_agree hO hp₀ hq₀ hS
    (fun x hx => hagree x (hx.mono (by linarith [hp'.margin.1]))) hzw (fun x hx =>
      ⟨(hheld x hx).self_of_nhds, (hp₀.flat x hx).self_of_nhds.trans
        (hq₀.flat x hx).self_of_nhds.symm⟩) fun g hg τ hτ => ?_).trans hw.symm))
  have := hp'.margin.1
  refine hann g hg τ (hτ.imp (fun h => ?_) fun h => ?_) <;>
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

end Diagram.Layout.IsLayoutOff
