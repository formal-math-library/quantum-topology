/-
The components of the birth of a circle followed by its merging with a strand.
-/
import Canon.Lemmas.BarNatan.DiskCob3.Birth
import Canon.Lemmas.BarNatan.DiskCob3.CapGluing
import Canon.Lemmas.BarNatan.DiskCob3.Rigid
import Canon.Lemmas.Jordan.CutHomeomorph
import Canon.Lemmas.MarkedSurface.DiskTangle.Slide.Rectangle
import Canon.Lemmas.Topology.FiniteUnionComponents

/-!
# The components of a birth and a merging

A circle is born beside a smoothing without circles, and a saddle merges it with a strand of this
smoothing.  The surface consists of the disc over this strand and the circle, and of the strips over
the other strands.

## Main results

* `BarNatan.DiskCob3.nonempty_component`: all components are discs.
-/

open Set Metric Topology
open Jordan (IsArc)

noncomputable section

namespace BarNatan.DiskCob3

open CylinderCobordism (solidCylinder)
open EmbeddedCob3 (stack)

variable {B : Set ℂ} {S T : DiskCob3 B} {D N e₁ e₂ : Set ℂ} {a b c d : ℂ} {φ : ℂ ≃ₜ ℂ}
  {C : Set (ℂ × ℝ)}

/-- **All components of a birth followed by a merging are discs.**  The smoothing `T` consists of
`N` and of the arcs `φ e₁` of the circle and `φ e₂` of a strand, which the saddle `φ C` joins. -/
theorem nonempty_component (h : AddsDisc S T D) (hS : S.IsCircleFree) (he₁ : IsArc e₁ b c)
    (he₂ : IsArc e₂ a d) (he : e₁ ∪ e₂ ⊆ closedBall 0 1) (hT : T.curve = N ∪ φ '' (e₁ ∪ e₂))
    (hN : ∀ w, ‖w‖ ≤ 1 → (φ w ∈ N ↔ w ∈ ({a, b, c, d} : Set ℂ))) (h₁ : φ '' e₁ ⊆ frontier D)
    (h₂ : φ '' e₂ ⊆ S.curve) (hφ : φ '' closedBall 0 1 ⊆ ball 0 1)
    (hC : IsDiscAlong C ({a, b, c, d} ×ˢ Icc 0 1 ∪ (e₁ ∪ e₂) ×ˢ {1})) (hCs : C ⊆ solidCylinder)
    (hC1 : ∀ w, (w, 1) ∈ C → w ∈ e₁ ∪ e₂) {p : ℂ × ℝ}
    (hp : p ∈ stack (birthSurface S.curve D) (N ×ˢ Icc 0 1 ∪ Prod.map φ id '' C)) :
    Nonempty (connectedComponentIn
      (stack (birthSurface S.curve D) (N ×ˢ Icc 0 1 ∪ Prod.map φ id '' C)) p ≃ₜ
        closedBall (0 : ℂ) 1) := by
  obtain ⟨𝒜, hfin, hdisj, hcurve, hA⟩ := hS
  have := hfin.to_subtype
  have hDS : ∀ z ∈ D, z ∉ S.curve := fun z hz hz' => disjoint_left.1 h.disjoint hz' hz
  -- the strand through the hole
  have harc₁ : IsArc (φ '' e₁) (φ b) (φ c) := he₁.image φ.continuous.continuousOn φ.injective.injOn
  have harc₂ : IsArc (φ '' e₂) (φ a) (φ d) := he₂.image φ.continuous.continuousOn φ.injective.injOn
  obtain ⟨A₂, hA₂, heA⟩ : ∃ A₂ ∈ 𝒜, φ '' e₂ ⊆ A₂ := by
    have h3 := h₂ harc₂.left_mem
    rw [hcurve] at h3
    obtain ⟨A, hA', haA⟩ := h3
    refine ⟨A, hA', harc₂.isPreconnected.subset_of_subset_iUnion_of_pairwise_disjoint
      (K := fun A : 𝒜 => A.1) (i := ⟨A, hA'⟩) (fun A => ?_) (fun A A' hAA' => ?_) ?_
      ⟨_, harc₂.left_mem, haA⟩⟩
    · obtain ⟨_, _, h4, -⟩ := hA A.1 A.2
      exact h4.isClosed
    · exact hdisj A.2 A'.2 fun h => hAA' (Subtype.ext h)
    · rw [← sUnion_eq_iUnion, ← hcurve]
      exact h₂
  have hAS : ∀ A ∈ 𝒜, A ⊆ S.curve := fun A hA => hcurve ▸ subset_sUnion_of_mem hA
  have hDA : ∀ z ∈ D, ∀ A ∈ 𝒜, z ∉ A := fun z hz A hA hz' => hDS z hz (hAS A hA hz')
  have hfD : frontier D ⊆ D := h.frontier_subset
  have hTH : ∀ w, ‖w‖ ≤ 1 → φ w ∈ T.curve → w ∈ e₁ ∪ e₂ := fun w hw hw' => by
    rw [hT] at hw'
    rcases hw' with h3 | h3
    · rcases (hN w hw).1 h3 with rfl | rfl | rfl | rfl
      exacts [.inr he₂.left_mem, .inl he₁.left_mem, .inl he₁.right_mem, .inr he₂.right_mem]
    · rwa [φ.injective.mem_set_image] at h3
  have hAH : ∀ A ∈ 𝒜, ∀ w, ‖w‖ ≤ 1 → φ w ∈ A → w ∈ e₂ := fun A hA w hw hw' => by
    refine (hTH w hw (h.curve_eq ▸ .inl (hAS A hA hw'))).resolve_left fun h3 => ?_
    exact hDA _ (hfD (h₁ (mem_image_of_mem φ h3))) A hA hw'
  obtain ⟨u, v, hA₂arc, hu, hv, -⟩ := hA A₂ hA₂
  have hsph : ∀ z, ‖z‖ = 1 → z ∉ φ '' e₂ := fun z hz hz' => by
    have := mem_ball_zero_iff.1 (hφ (image_mono (subset_union_right.trans he) hz'))
    linarith
  obtain ⟨δ₁, δ₂, q, q', hq, hδ₁, hδ₂, hun, hi₁, hi₂, hδ⟩ :=
    hA₂arc.exists_split_of_subset harc₂ heA (hsph u hu) (hsph v hv)
  have harc₂' : IsArc (φ '' e₂) q q' := by
    rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [harc₂, harc₂.symm]
  -- the other arc of the circle
  obtain ⟨g, hg⟩ := h.isDisc
  have hgf : frontier D = g '' sphere 0 1 := by
    rw [← hg, ← g.image_frontier, frontier_closedBall _ one_ne_zero]
  obtain ⟨γ, hγ, hγun, hγi⟩ := (hgf ▸ (Jordan.isJordanCurve_sphere one_pos).image g :
    Jordan.IsJordanCurve (frontier D)).exists_arc_compl harc₁ h₁
  -- the pieces
  let F : Set (ℂ × ℝ) := (fun p => (φ p.1, p.2 / 2)) '' C
  let Λ : Set (ℂ × ℝ) := frontier D ×ˢ Icc (1 / 2) (3 / 4) ∪ D ×ˢ {3 / 4}
  let K : Set (ℂ × ℝ) := F ∪ (Λ ∪ γ ×ˢ Icc 0 (1 / 2)) ∪ δ₁ ×ˢ Icc 0 (1 / 2) ∪
    δ₂ ×ˢ Icc 0 (1 / 2) ∪ (δ₁ ∪ φ '' e₂ ∪ δ₂) ×ˢ Icc (1 / 2) 1
  have hK : IsDiscAlong K ((δ₁ ∪ φ '' e₂ ∪ δ₂) ×ˢ {1}) := by
    refine isDiscAlong_cancel (H := φ '' closedBall 0 1) (D := D) hγ harc₁ harc₂' hδ₁ hδ₂
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hδ
    · refine (hC.image (f := fun p => (φ p.1, p.2 / 2)) (by fun_prop) ?_).mono ?_
      · exact fun p _ p' _ h => Prod.ext (φ.injective (congrArg Prod.fst h))
          (by simpa using congrArg Prod.snd h)
      · rintro ⟨z, t⟩ (⟨hz, ht⟩ | ⟨hz, ht⟩)
        · obtain ⟨w, hw, rfl⟩ : ∃ w ∈ ({a, b, c, d} : Set ℂ), φ w = z := by
            rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hz with rfl | rfl | rfl | rfl <;>
              exact ⟨_, by simp, rfl⟩
          refine ⟨(w, 2 * t), .inl ⟨hw, by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
          simp
        · rw [← image_union] at hz
          obtain ⟨w, hw, rfl⟩ := hz
          exact ⟨(w, 1), .inr ⟨hw, rfl⟩, Prod.ext rfl ht.symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨mem_image_of_mem φ (hCs hp).1, div_le_div_of_nonneg_right (hCs hp).2.2 two_pos.le⟩
    · rintro _ ⟨⟨w, t⟩, hp, rfl⟩ ht
      rw [← image_union]
      obtain rfl : t = 1 := by
        have : t / 2 = 1 / 2 := ht
        linarith
      exact mem_image_of_mem φ (hC1 w hp)
    · have h3 := isDiscAlong_lid g (s := 1 / 2) (t := 3 / 4) (by norm_num)
      rw [← hgf, hg] at h3
      rwa [union_comm, hγun]
    · rintro p (hp | hp)
      · exact ⟨hfD hp.1, hp.2.1⟩
      · exact ⟨hp.1, by rw [show p.2 = 3 / 4 from hp.2]; norm_num⟩
    · rw [union_comm, hγun]
      exact hfD
    · rw [hun]
      exact disjoint_left.2 fun z hz => hDA z hz A₂ hA₂
    · rw [← image_union]
      exact image_mono he
    · rintro _ ⟨hz, w, hw, rfl⟩
      have h3 : φ w ∈ frontier D := hγun ▸ .inr hz
      refine hγi.subset ⟨mem_image_of_mem φ ((hTH w (mem_closedBall_zero_iff.1 hw)
        (h.curve_eq ▸ .inr h3)).resolve_right fun h4 => ?_), hz⟩
      exact hDS _ (hfD h3) (h₂ (mem_image_of_mem φ h4))
    · rintro _ ⟨hz, w, hw, rfl⟩
      exact hi₁.subset ⟨hz, mem_image_of_mem φ (hAH A₂ hA₂ w (mem_closedBall_zero_iff.1 hw)
        (hun ▸ .inl (.inl hz)))⟩
    · rintro _ ⟨hz, w, hw, rfl⟩
      exact hi₂.subset ⟨mem_image_of_mem φ (hAH A₂ hA₂ w (mem_closedBall_zero_iff.1 hw)
        (hun ▸ .inr hz)), hz⟩
  -- the arcs off the hole
  have hends : ∀ w ∈ ({a, b, c, d} : Set ℂ), w ∈ closedBall (0 : ℂ) 1 := by
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [he (.inr he₂.left_mem), he (.inl he₁.left_mem), he (.inl he₁.right_mem),
      he (.inr he₂.right_mem)]
  have hNe : ∀ w ∈ ({a, b, c, d} : Set ℂ), φ w ∈ N := fun w hw =>
    (hN w (mem_closedBall_zero_iff.1 (hends w hw))).2 hw
  have hγN : γ ⊆ N := fun z hz => by
    have h3 : z ∈ frontier D := hγun ▸ .inr hz
    have h4 : z ∈ N ∪ φ '' (e₁ ∪ e₂) := hT ▸ h.curve_eq ▸ .inr h3
    rw [image_union] at h4
    rcases h4 with h4 | h4 | h4
    · exact h4
    · rcases hγi.subset ⟨h4, hz⟩ with rfl | rfl
      exacts [hNe b (by simp), hNe c (by simp)]
    · exact (hDS z (hfD h3) (h₂ h4)).elim
  have hSN : ∀ z ∈ S.curve, z ∉ φ '' e₂ → z ∈ N := fun z hz hz' => by
    have h4 : z ∈ N ∪ φ '' (e₁ ∪ e₂) := hT ▸ h.curve_eq ▸ .inl hz
    rw [image_union] at h4
    exact h4.elim id fun h4 => (h4.elim (fun h4 => hDS z (hfD (h₁ h4)) hz) hz').elim
  have hδN : δ₁ ∪ δ₂ ⊆ N := fun z hz => by
    have hz' : z ∈ A₂ := hun ▸ hz.imp .inl id
    by_cases h4 : z ∈ φ '' e₂
    · have h5 : z = q ∨ z = q' := hz.imp (fun hz => hi₁.subset ⟨hz, h4⟩) fun hz =>
        hi₂.subset ⟨h4, hz⟩
      rcases hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h5 with rfl | rfl <;> exact hNe _ (by simp)
    · exact hSN z (hAS A₂ hA₂ hz') h4
  have hdisj' : ∀ A ∈ 𝒜, A ≠ A₂ → ∀ z ∈ A, z ∉ A₂ := fun A hA hne z hz hz' =>
    disjoint_left.1 (hdisj hA hA₂ hne) hz hz'
  have hKA : ∀ p ∈ K, ∀ A ∈ 𝒜, A ≠ A₂ → p.1 ∉ A := by
    rintro p ((((hp | hp) | hp) | hp) | hp) A hA hne hpA
    · obtain ⟨⟨w, t⟩, hw, rfl⟩ := hp
      exact hdisj' A hA hne _ hpA (heA (mem_image_of_mem φ
        (hAH A hA w (mem_closedBall_zero_iff.1 (hCs hw).1) hpA)))
    · refine hDA p.1 ?_ A hA hpA
      rcases hp with (hp | hp) | hp
      exacts [hfD hp.1, hp.1, hfD (hγun ▸ .inr hp.1)]
    · exact hdisj' A hA hne _ hpA (hun ▸ .inl (.inl hp.1))
    · exact hdisj' A hA hne _ hpA (hun ▸ .inr hp.1)
    · exact hdisj' A hA hne _ hpA (hun ▸ hp.1)
  classical
  let κ : 𝒜 → Set (ℂ × ℝ) := fun A => if A.1 = A₂ then K else A.1 ×ˢ Icc 0 1
  have hκ : ∀ A, ∃ J, IsDiscAlong (κ A) J := fun A => by
    by_cases hAA : A.1 = A₂
    · exact ⟨_, by simpa only [κ, hAA, if_true] using hK⟩
    · obtain ⟨x, y, hxy, -⟩ := hA A.1 A.2
      exact ⟨_, by simpa only [κ, hAA, if_false] using isDiscAlong_strip hxy one_pos⟩
  have hK' : ∀ p ∈ K, p ∈ ⋃ A, κ A := fun p hp =>
    mem_iUnion.2 ⟨⟨A₂, hA₂⟩, by simpa only [κ, if_true] using hp⟩
  have hκS : ∀ z ∈ S.curve, ∀ t ∈ Icc (0 : ℝ) 1, (z ∈ A₂ → (z, t) ∈ K) → (z, t) ∈ ⋃ A, κ A := by
    intro z hz t ht hzK
    rw [hcurve] at hz
    obtain ⟨A, hA', hzA⟩ := hz
    by_cases hAA : A = A₂
    · exact hK' _ (hzK (hAA ▸ hzA))
    · exact mem_iUnion.2 ⟨⟨A, hA'⟩, by simpa only [κ, hAA, if_false] using ⟨hzA, ht⟩⟩
  have key : stack (birthSurface S.curve D) (N ×ˢ Icc 0 1 ∪ Prod.map φ id '' C) = ⋃ A, κ A := by
    refine Subset.antisymm ?_ (iUnion_subset fun A => ?_)
    · rintro ⟨z, t⟩ ((⟨hz, ht⟩ | ⟨⟨w, s⟩, hw, e⟩) | hp | hp | hp)
      · have ht' : t ∈ Icc (0 : ℝ) (1 / 2) := by
          have h3 : 0 ≤ 2 * t ∧ 2 * t ≤ 1 := ht
          constructor <;> linarith
        have hF : z ∈ φ '' (e₁ ∪ e₂) → (z, t) ∈ K := by
          rintro ⟨w, hw, rfl⟩
          have h3 := (hN w (mem_closedBall_zero_iff.1 (he hw))).1 hz
          exact .inl (.inl (.inl (.inl ⟨(w, 2 * t), hC.subset (.inl ⟨h3, ht⟩),
            Prod.ext rfl (mul_div_cancel_left₀ t two_ne_zero)⟩)))
        have h3 : z ∈ S.curve ∪ frontier D := h.curve_eq ▸ hT ▸ .inl hz
        rcases h3 with h3 | h3
        · refine hκS z h3 t ⟨ht'.1, by linarith [ht'.2]⟩ fun h4 => ?_
          rw [← hun] at h4
          rcases h4 with (h4 | h4) | h4
          exacts [.inl (.inl (.inr ⟨h4, ht'⟩)), hF (image_mono subset_union_right h4),
            .inl (.inr ⟨h4, ht'⟩)]
        · rw [← hγun] at h3
          exact hK' _ (h3.elim (fun h4 => hF (image_mono subset_union_left h4))
            fun h4 => .inl (.inl (.inl (.inr (.inr ⟨h4, ht'⟩)))))
      · refine hK' _ (.inl (.inl (.inl (.inl ⟨(w, s), hw, Prod.ext (congrArg Prod.fst e :) ?_⟩))))
        have h3 : s = 2 * t := congrArg Prod.snd e
        exact h3 ▸ mul_div_cancel_left₀ t two_ne_zero
      · have h3 : 0 ≤ 2 * t - 1 ∧ 2 * t - 1 ≤ 1 := hp.2
        exact hκS z hp.1 t ⟨by linarith, by linarith⟩ fun h4 =>
          .inr ⟨hun ▸ h4, by linarith, by linarith⟩
      · have h3 : 0 ≤ 2 * t - 1 ∧ 2 * t - 1 ≤ 1 / 2 := hp.2
        exact hK' _ (.inl (.inl (.inl (.inr (.inl (.inl ⟨hp.1, by linarith, by linarith⟩))))))
      · have h3 : 2 * t - 1 = 1 / 2 := hp.2
        exact hK' _ (.inl (.inl (.inl (.inr (.inl (.inr ⟨hp.1, by
          rw [mem_singleton_iff]
          linarith⟩))))))
    · have hlow : ∀ z ∈ N, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
          (z, t) ∈ stack (birthSurface S.curve D) (N ×ˢ Icc 0 1 ∪ Prod.map φ id '' C) :=
        fun z hz t ht => .inl (.inl ⟨hz, by linarith [ht.1], by linarith [ht.2]⟩)
      have hup : ∀ z ∈ S.curve, ∀ t ∈ Icc (1 / 2 : ℝ) 1,
          (z, t) ∈ stack (birthSurface S.curve D) (N ×ˢ Icc 0 1 ∪ Prod.map φ id '' C) :=
        fun z hz t ht => .inr (.inl ⟨hz, by linarith [ht.1], by linarith [ht.2]⟩)
      by_cases hAA : A.1 = A₂ <;> simp only [κ, hAA, if_true, if_false]
      · rintro ⟨z, t⟩ ((((hp | (hp | hp) | hp) | hp) | hp) | hp)
        · obtain ⟨⟨w, s⟩, hw, e⟩ := hp
          refine .inl (.inr ⟨(w, s), hw, Prod.ext (congrArg Prod.fst e :) ?_⟩)
          have h3 : s / 2 = t := congrArg Prod.snd e
          exact h3 ▸ (mul_div_cancel₀ s two_ne_zero).symm
        · exact .inr (.inr (.inl ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩))
        · have h3 : t = 3 / 4 := hp.2
          exact .inr (.inr (.inr ⟨hp.1, by
            rw [mem_singleton_iff, h3]
            norm_num⟩))
        · exact hlow z (hγN hp.1) t hp.2
        · exact hlow z (hδN (.inl hp.1)) t hp.2
        · exact hlow z (hδN (.inr hp.1)) t hp.2
        · exact hup z (hAS A₂ hA₂ (hun ▸ hp.1)) t hp.2
      · rintro ⟨z, t⟩ ⟨hz, ht⟩
        rcases le_total t (1 / 2) with h3 | h3
        · exact hlow z (hSN z (hAS A A.2 hz) fun h4 => hdisj' A A.2 hAA z hz (heA h4)) t ⟨ht.1, h3⟩
        · exact hup z (hAS A A.2 hz) t ⟨h3, ht.2⟩
  rw [key] at hp ⊢
  obtain ⟨A, hpA⟩ := mem_iUnion.1 hp
  rw [connectedComponentIn_iUnion_eq_of_pairwise_disjoint (i := A) (fun A => ?_) (fun A => ?_)
    (fun A A' hAA' => ?_) hpA]
  · exact (hκ A).choose_spec.nonempty_homeomorph
  · exact (hκ A).choose_spec.isConnected
  · exact (hκ A).choose_spec.isCompact.isClosed
  · have hne : A.1 ≠ A'.1 := fun h => hAA' (Subtype.ext h)
    refine disjoint_left.2 fun p hp hp' => ?_
    by_cases h3 : A.1 = A₂ <;> by_cases h4 : A'.1 = A₂ <;> simp only [κ, h3, h4, if_true, if_false]
      at hp hp'
    · exact hne (h3.trans h4.symm)
    · exact hKA p hp A' A'.2 h4 hp'.1
    · exact hKA p hp' A A.2 h3 hp.1
    · exact disjoint_left.1 (hdisj A.2 A'.2 hne) hp.1 hp'.1

end BarNatan.DiskCob3
