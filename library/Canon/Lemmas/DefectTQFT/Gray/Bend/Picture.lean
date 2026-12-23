/-
Diagrams read along levels are bent pictures.
-/
import Canon.Lemmas.DefectTQFT.Gray.Bend.Levels
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Regular

/-!
# Bent cubes are bent pictures

A regular diagram read along continuous levels is a bent picture on the cube, provided the levels
pass through every value strictly inside the unit interval, meet each horizontal line finitely
often, and where upright changes to reversed each level turns back in the last coordinate.

## Main results

* `DefectTQFT.isBentPicture_levelMark_of_subset`, `DefectTQFT.isBentPicture_levelMark`.
-/

noncomputable section

open Set Filter Topology

namespace DefectTQFT

universe u

variable {L : Fin 4 → Type u} {draw : ℝ → ℝ → Mark L} {r : ℝ × ℝ → ℝ} {up : Set (ℝ × ℝ)}

/-- A regular diagram read along levels is a bent picture on every set with the open cube in
it. -/
theorem isBentPicture_levelMark_of_subset {S : Set (Fin 3 → ℝ)}
    (hS : (univ.pi fun _ : Fin 3 => Ioo (0 : ℝ) 1) ⊆ S)
    (hreg : IsRegularPicture (fun q : Fin 3 → ℝ => draw (q 0) (q 1)) univ)
    (hflat : ∀ x v, x ∉ Ioo (0 : ℝ) 1 ∨ v ∉ Ioo (0 : ℝ) 1 →
      (draw x v).stratum.1 ≠ 1 ∧ ∀ c, draw x v ≠ .crease c)
    (hr : Continuous r)
    (hopen : ∀ p, r p ∈ Ioo (0 : ℝ) 1 → ∃ g : ℝ → ℝ × ℝ, g (r p) = p ∧ ContinuousAt g (r p) ∧
      ∀ᶠ v in 𝓝 (r p), r (g v) = v)
    (hapex : ∀ p, r p ∈ Ioo (0 : ℝ) 1 → p ∈ frontier up →
      p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧
        ∃ σ : ℝ, σ ≠ 0 ∧ ∀ᶠ p' in 𝓝 p, r p' = r p → 0 ≤ σ * (p'.2 - p.2))
    (hfin : ∀ z, ∀ ρ ∈ Ioo (0 : ℝ) 1, {y | r (y, z) = ρ}.Finite) :
    IsBentPicture (levelMark draw r up) S := by
  set proj : (Fin 3 → ℝ) → ℝ × ℝ := fun q => (q 1, q 2) with hproj
  have hpc : Continuous proj := by fun_prop
  set pull : (Fin 3 → ℝ) → Fin 3 → ℝ := fun q => ![q 0, r (q 1, q 2), 0] with hpull
  have hpullc : Continuous pull := continuous_pi fun i => by
    fin_cases i <;> simp [hpull] <;> fun_prop
  have hmark : ∀ q, (fun q : Fin 3 → ℝ => draw (q 0) (q 1)) (pull q) = draw (q 0) (r (q 1, q 2)) :=
    fun _ => rfl
  refine ⟨fun q _ hc => ?_, fun q _ c hc => ?_, fun y z => ?_, fun z => ?_,
    fun q _ => by rw [stratum_levelMark]; exact hreg.ne_point (pull q) trivial⟩
  · have hc' : ∀ x, draw (q 0) (r (q 1, q 2)) ≠ .crease x := fun x e => hc x (by
      simp [levelMark, e])
    have heq : ∀ᶠ p in 𝓝 q, (draw (p 0) (r (p 1, p 2))).stratum =
        (draw (q 0) (r (q 1, q 2))).stratum →
          draw (p 0) (r (p 1, p 2)) = draw (q 0) (r (q 1, q 2)) := by
      have h := hreg.steady (pull q) trivial hc'
      rw [nhdsWithin_univ] at h
      exact (hpullc.tendsto q).eventually h
    by_cases hline : (draw (q 0) (r (q 1, q 2))).stratum.1 = 1
    swap
    · have rev : ∀ m : Mark L, m.stratum.1 ≠ 1 → m.reverseLine = m := fun m hm => by
        cases m <;> first | rfl | exact absurd rfl hm
      refine .inr (Eventually.filter_mono nhdsWithin_le_nhds ?_)
      filter_upwards [heq] with p hp hs
      rw [stratum_levelMark, stratum_levelMark] at hs
      simp only [levelMark, hp hs, rev _ hline, ite_self]
    have hin : q 0 ∈ Ioo (0 : ℝ) 1 ∧ r (q 1, q 2) ∈ Ioo (0 : ℝ) 1 :=
      not_not.1 fun hn => (hflat _ _ (not_and_or.1 hn)).1 hline
    by_cases hfr : proj q ∈ frontier up
    swap
    · refine .inr (Eventually.filter_mono nhdsWithin_le_nhds ?_)
      have hup : ∀ᶠ p in 𝓝 q, (proj p ∈ up ↔ proj q ∈ up) := by
        rw [frontier_eq_inter_compl_interior, mem_inter_iff, not_and_or, mem_compl_iff,
          mem_compl_iff, not_not, not_not] at hfr
        refine (hpc.tendsto q).eventually (p := fun p => (p ∈ up ↔ proj q ∈ up)) ?_
        rcases hfr with h | h
        · filter_upwards [mem_interior_iff_mem_nhds.1 h] with p hp
          exact iff_of_true hp (interior_subset (s := up) h)
        · filter_upwards [mem_interior_iff_mem_nhds.1 h] with p hp
          exact iff_of_false hp (interior_subset (s := upᶜ) h)
      filter_upwards [heq, hup] with p hp hu hs
      rw [stratum_levelMark, stratum_levelMark] at hs
      simp only [levelMark, hp hs]
      simp only [hproj] at hu
      by_cases h : (q 1, q 2) ∈ up
      · rw [if_pos h, if_pos (hu.2 h)]
      · rw [if_neg h, if_neg (mt hu.1 h)]
    -- at a change of the legs a line turns
    obtain ⟨h₁, h₂, σ, hσ, hside⟩ := hapex _ hin.2 hfr
    refine .inl ⟨by rw [stratum_levelMark]; exact hline, ?_, ?_⟩
    · have hq : ∀ i, q i ∈ Ioo (0 : ℝ) 1 := fun i => by
        fin_cases i
        exacts [hin.1, h₁, h₂]
      exact mem_of_superset ((isOpen_set_pi finite_univ fun i _ => isOpen_Ioo).mem_nhds
        fun i _ => hq i) hS
    -- nearby the line keeps to its level
    set F := {w : ℝ × ℝ | (draw w.1 w.2).stratum.1 = 1}
    have hF : F.Finite := ((hreg.finite_line 0).image fun p => (p 0, p 1)).subset
      fun w hw => ⟨![w.1, w.2, 0], ⟨trivial, rfl, hw⟩, rfl⟩
    have hlevel : ∀ᶠ p in 𝓝 q, (p 0, r (p 1, p 2)) ∈ F → r (p 1, p 2) = r (q 1, q 2) := by
      have hcont : Continuous fun p : Fin 3 → ℝ => r (p 1, p 2) := hr.comp hpc
      have hS : ((Prod.snd '' F) \ {r (q 1, q 2)})ᶜ ∈ 𝓝 (r (q 1, q 2)) :=
        (((hF.image _).subset sdiff_subset).isClosed).isOpen_compl.mem_nhds fun h => h.2 rfl
      filter_upwards [(hcont.tendsto q).eventually hS] with p hp hm
      by_contra hne
      exact hp ⟨⟨_, hm, rfl⟩, hne⟩
    refine ⟨_, (((hpc.tendsto q).eventually hside).and hlevel), .inr
      ⟨by rw [stratum_levelMark]; exact hline, fun hn => ?_⟩⟩
    have ht : Tendsto (fun a : ℝ => q 2 - a * σ) (𝓝[>] 0) (𝓝 (q 2)) :=
      ((by fun_prop : Continuous fun a : ℝ => q 2 - a * σ).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨a, ha, ha0⟩ := ((ht.eventually_mem hn).and self_mem_nhdsWithin).exists
    obtain ⟨p, ⟨⟨⟨hpside, hplev⟩, -⟩, hps⟩, e⟩ := ha
    rw [stratum_levelMark, stratum_levelMark] at hps
    have := hpside (hplev (show _ = _ by rw [hps]; exact hline))
    simp only [hproj] at this
    simp only at e
    rw [e] at this
    nlinarith [mul_pos (show (0 : ℝ) < a from ha0) (mul_self_pos.2 hσ)]
  · -- creases turn
    have hc' : draw (q 0) (r (q 1, q 2)) = .crease c := by
      revert hc
      simp only [levelMark]
      split_ifs
      · exact id
      · cases draw (q 0) (r (q 1, q 2)) <;> simp [Mark.reverseLine]
    have hin : r (q 1, q 2) ∈ Ioo (0 : ℝ) 1 :=
      by_contra fun hn => (hflat _ _ (.inr hn)).2 c hc'
    obtain ⟨g, hg0, hgc, hg⟩ := hopen _ hin
    obtain ⟨U, hU, ⟨-, hU'⟩ | ⟨h1, -⟩⟩ := hreg.folded (pull q) trivial c hc'
    swap
    · change (draw (q 0) (r (q 1, q 2))).stratum.1 = 1 at h1
      rw [hc'] at h1
      simp [Mark.stratum] at h1
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨pull ⁻¹' Metric.ball (pull q) ε, hpullc.continuousAt (Metric.ball_mem_nhds _ hε),
      .inl ⟨by rw [stratum_levelMark, hc']; rfl, fun hn => hU' ?_⟩⟩
    have h1 : ∀ᶠ w : ℝ × ℝ in 𝓝 (r (q 1, q 2), 0), |w.2| < ε :=
      (continuous_snd.abs.tendsto _).eventually_lt_const (by simpa using hε)
    have hn' : _ ∈ 𝓝 (g (r (q 1, q 2))) := hg0.symm ▸ hn
    have h2 := ((continuous_fst.tendsto (r (q 1, q 2), (0 : ℝ))).eventually
      ((hgc.eventually_mem hn').and hg))
    refine mem_of_superset (h1.and h2) ?_
    rintro w ⟨hw, ⟨p, ⟨⟨hpU, -⟩, hp⟩, e⟩, hgw⟩
    have hrp : r (p 1, p 2) = w.1 := by rw [← hgw, ← e]
    refine ⟨![p 0, w.1, w.2], ⟨⟨hball ?_, trivial⟩, ?_⟩, rfl⟩
    · rw [mem_preimage, Metric.mem_ball, dist_pi_lt_iff hε] at hpU
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      fin_cases i
      · exact hpU 0
      · simpa [hpull, hrp] using hpU 1
      · simpa [hpull, Real.dist_eq] using hw
    · rw [stratum_levelMark, stratum_levelMark] at hp
      show (draw (p 0) w.1).stratum = (draw (q 0) (r (q 1, q 2))).stratum
      rw [← hrp, hp]
  · refine ((hreg.finite_surface (r (y, z)) 0).image fun p => ![p 0, y, z]).subset ?_
    rintro p ⟨-, rfl, rfl, h⟩
    rw [stratum_levelMark] at h
    exact ⟨pull p, ⟨trivial, rfl, rfl, h⟩, funext fun i => by fin_cases i <;> rfl⟩
  · refine Finite.subset ((hreg.finite_line 0).biUnion (t := fun w =>
      {p : Fin 3 → ℝ | p 0 = w 0 ∧ r (p 1, p 2) = w 1 ∧ p 2 = z ∧ w 1 ∈ Ioo (0 : ℝ) 1})
        fun w _ => ?_) ?_
    · by_cases hw : w 1 ∈ Ioo (0 : ℝ) 1
      · refine ((hfin z (w 1) hw).image fun y => ![w 0, y, z]).subset ?_
        rintro p ⟨h0, h1, h2, -⟩
        exact ⟨p 1, by rw [mem_ofPred_eq, ← h2, h1], funext fun i => by
          fin_cases i <;> simp [h0, h2]⟩
      · exact finite_empty.subset fun p hp => hw hp.2.2.2
    · rintro p ⟨-, hz, h⟩
      rw [stratum_levelMark] at h
      refine mem_iUnion₂.2 ⟨pull p, ⟨trivial, rfl, h⟩, rfl, rfl, hz, ?_⟩
      exact by_contra fun hn => (hflat _ _ (.inr hn)).1 h

/-- A regular diagram read along levels is a bent picture on the cube. -/
theorem isBentPicture_levelMark
    (hreg : IsRegularPicture (fun q : Fin 3 → ℝ => draw (q 0) (q 1)) univ)
    (hflat : ∀ x v, x ∉ Ioo (0 : ℝ) 1 ∨ v ∉ Ioo (0 : ℝ) 1 →
      (draw x v).stratum.1 ≠ 1 ∧ ∀ c, draw x v ≠ .crease c)
    (hr : Continuous r)
    (hopen : ∀ p, r p ∈ Ioo (0 : ℝ) 1 → ∃ g : ℝ → ℝ × ℝ, g (r p) = p ∧ ContinuousAt g (r p) ∧
      ∀ᶠ v in 𝓝 (r p), r (g v) = v)
    (hapex : ∀ p, r p ∈ Ioo (0 : ℝ) 1 → p ∈ frontier up →
      p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo (0 : ℝ) 1 ∧
        ∃ σ : ℝ, σ ≠ 0 ∧ ∀ᶠ p' in 𝓝 p, r p' = r p → 0 ≤ σ * (p'.2 - p.2))
    (hfin : ∀ z, ∀ ρ ∈ Ioo (0 : ℝ) 1, {y | r (y, z) = ρ}.Finite) :
    IsBentPicture (levelMark draw r up) {q | ∀ i, q i ∈ Icc (0 : ℝ) 1} :=
  isBentPicture_levelMark_of_subset (fun _ hq i => Ioo_subset_Icc_self (hq i trivial))
    hreg hflat hr hopen hapex hfin

end DefectTQFT

end
