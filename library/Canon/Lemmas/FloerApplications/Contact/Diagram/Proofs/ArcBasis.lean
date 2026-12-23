/-
An open book has a basis of arcs of a page with straight strips about them.
-/
import Canon.Lemmas.FloerApplications.Contact.BandedDisc.Type
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.PageSurface
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.StraightStrip
import Canon.Lemmas.FloerApplications.Contact.Diagram.Strips
import Canon.Lemmas.FloerApplications.Contact.StripMove
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Surface.BorderedClassification

/-!
# A basis of arcs

The closed page is diffeomorphic to the disc with bands of its type.  The middles of the bands
cut it into a disc, and the bands, reparametrised near their ends, are strips that are straight
in the tubes of the binding.

## Main results

* `FarFloer.Contact.exists_arcBasis`: the arcs, their strips and the cut.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Contact

open BandedDisc (stripBox side IsBandedModel stdPairing)

/-- A finite family of positive numbers has a positive lower bound below any given one. -/
theorem exists_pos_le_forall {ι : Type*} [Finite ι] {f : ι → ℝ} (hf : ∀ i, 0 < f i) {a : ℝ}
    (ha : 0 < a) : ∃ b, 0 < b ∧ b ≤ a ∧ ∀ i, b ≤ f i := by
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨a, ha, le_rfl, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨min a (f i₀), lt_min ha (hf i₀), min_le_left _ _,
      fun i => (min_le_right _ _).trans (hi₀ i)⟩

/-- The heights over the new middle line, read over the old first coordinate. -/
theorem exists_middleHeight {A : ℝ × ℝ → ℝ × ℝ} (hA : ContinuousOn A (Icc 0 1 ×ˢ Icc (-1) 1))
    (hm : MapsTo A (Icc 0 1 ×ˢ Icc (-1) 1) (Icc 0 1 ×ˢ Ioo (-1) 1))
    (hmono : StrictMonoOn (fun s => (A (s, 0)).1) (Icc 0 1)) (h0 : A (0, 0) = (0, 0))
    (h1 : A (1, 0) = (1, 0)) :
    (∀ x ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, (A (s, 0)).1 = x) ∧
    ∃ γ : ℝ → ℝ, Continuous γ ∧ (∀ x, |γ x| < 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, γ (A (s, 0)).1 = (A (s, 0)).2 := by
  have hz : MapsTo (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (Icc 0 1) (Icc 0 1 ×ˢ Icc (-1) 1) :=
    fun s hs => ⟨hs, by norm_num⟩
  have hc : ContinuousOn (fun s => A (s, 0)) (Icc (0 : ℝ) 1) :=
    hA.comp (continuous_id.prodMk continuous_const).continuousOn hz
  have hsurj : ∀ x ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, (A (s, 0)).1 = x := fun x hx =>
    intermediate_value_Icc zero_le_one (continuous_fst.comp_continuousOn hc)
      (by simpa [h0, h1] using hx)
  refine ⟨hsurj, ?_⟩
  let r : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun s => ⟨(A (s, 0)).1, (hm (hz s.2)).1⟩
  have hr : Bijective r := ⟨fun a b h => Subtype.ext (hmono.injOn a.2 b.2 (congrArg Subtype.val h)),
    fun x => let ⟨s, hs, e⟩ := hsurj x x.2; ⟨⟨s, hs⟩, Subtype.ext e⟩⟩
  have hrc : Continuous r :=
    ((continuous_fst.comp_continuousOn hc).comp_continuous continuous_subtype_val
      fun s => s.2).subtype_mk _
  let h : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective r hr) hrc
  let γ : ℝ → ℝ := fun x => (A ((h.symm (projIcc 0 1 zero_le_one x) : Icc (0 : ℝ) 1), 0)).2
  refine ⟨γ, continuous_snd.comp (hc.comp_continuous
    (continuous_subtype_val.comp (h.symm.continuous.comp continuous_projIcc))
    fun x => (h.symm _).2), fun x => abs_lt.2 (hm (hz (h.symm _).2)).2, fun s hs => ?_⟩
  have : projIcc 0 1 zero_le_one (A (s, 0)).1 = h ⟨s, hs⟩ :=
    projIcc_of_mem zero_le_one (hm (hz hs)).1
  simp only [γ, this, Homeomorph.symm_apply_apply]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L}

/-- **A basis of arcs with straight strips.**  The closed page of angle `π` of an open book with
positively oriented tubes is cut into a disc along finitely many arcs, the middle lines of a
system of strips straight in the tubes.  For a page of genus `g` with `n` boundary circles there
are `2 g + n - 1` of them. -/
theorem exists_arcBasis {o : Manifold.Orientation (𝓡 3) M} (hn : 0 < n)
    (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) :
    ∃ (d : ℕ) (F : Fin d → ℝ × ℝ → M) (δ : ℝ) (Q : ℂ → M) (a : Fin d × Bool → ℝ → ℂ),
      IsStripSystem π T δ F ∧
        IsPageCut (⋃ i, range (L i)) π Q a (fun i σ => F i ((σ + 1) / 2, 0)) ∧
        ∃ g, d + 1 = 2 * g + n ∧
          Surface.IsOfType ↥((⋃ i, range (L i)) ∪ {q | π q = -1}) g n 0 := by
  obtain ⟨P, _, _, _, _, _, _, oP, j, hj, hjs, hjd, hrange, hbd, hcard, hlift⟩ :=
    exists_pageSurface o hn hsm hπ
  obtain ⟨g, hg⟩ := exists_isOfType_of_orientation oP
  rw [hcard] at hg
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨X, _, _, _, _, _, _, oX, Qm, Sm, Gm, hmod⟩ :=
    BandedDisc.exists_bandedDisc (stdPairing g m) (BandedDisc.injective_stdPairing g m)
  obtain ⟨Φ, -⟩ := Surface.exists_diffeomorph_of_isOfType_bordered oX oP
    (BandedDisc.isOfType_stdPairing oX hmod) hg
  have hΦb : ∀ x, Φ x ∈ (𝓡∂ 2).boundary P ↔ x ∈ (𝓡∂ 2).boundary X := fun x => by
    rw [← mem_preimage, IsLocalDiffeomorph.preimage_boundary (by simp) Φ.isLocalDiffeomorph]
  let S : Fin (2 * g + m) → ℝ × ℝ → P := fun i => Φ ∘ Sm i
  let H : Fin (2 * g + m) → P → ℝ × ℝ := fun i => Gm i ∘ Φ.symm
  have himage : ∀ i, S i '' stripBox = Φ '' (Sm i '' stripBox) := fun i => image_comp _ _ _
  have hS : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ (S i) stripBox := fun i =>
    Φ.contMDiff.comp_contMDiffOn (hmod.contMDiffOn_strip i)
  have ho : ∀ i, IsOpen (S i '' stripBox) := fun i => by
    rw [himage]
    exact Φ.toHomeomorph.isOpenMap _ (hmod.isOpen_image i)
  have hH : ∀ i, ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ (H i) (S i '' stripBox) := fun i =>
    (hmod.contMDiffOn_inv i).comp Φ.symm.contMDiff.contMDiffOn (by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨p, hp, (Φ.symm_apply_apply _).symm⟩)
  have hHS : ∀ i, ∀ p ∈ stripBox, H i (S i p) = p := fun i p hp => by
    show Gm i (Φ.symm (Φ (Sm i p))) = p
    rw [Φ.symm_apply_apply, hmod.inv_apply i p hp]
  have hSd : Pairwise fun i k => Disjoint (S i '' stripBox) (S k '' stripBox) := fun i k hik => by
    show Disjoint (S i '' stripBox) (S k '' stripBox)
    rw [himage, himage]
    exact (disjoint_image_iff Φ.injective).2 (hmod.disjoint_image hik)
  have hSb : ∀ i, ∀ p ∈ stripBox, (S i p ∈ (𝓡∂ 2).boundary P ↔ p.1 = 0 ∨ p.1 = 1) :=
    fun i p hp => (hΦb _).trans (hmod.strip_mem_boundary_iff i p hp)
  choose A δ hδ hδ4 hAc hAi hAm hAmono hA0 hA1 hpage hsmooth himm hend₁ hend₀ using fun i =>
    exists_straightStrip hT hsm hπ hj hjs hjd hrange hbd (fun hg => hlift hg) (hS i) (ho i) (hH i)
      (hHS i) (hSb i)
  choose hsurj γ hγc hγ hγA using fun i =>
    exists_middleHeight (hAc i) (hAm i) (hAmono i) (hA0 i) (hA1 i)
  obtain ⟨K, hKc, hKb, hKS, hKoff⟩ := exists_stripMove (fun i => (hS i).continuousOn) ho
    (fun i => (hH i).continuousOn) hHS hSd hγc hγ
  have hKbd : ∀ y, K y ∈ (𝓡∂ 2).boundary P ↔ y ∈ (𝓡∂ 2).boundary P := fun y => by
    by_cases hy : ∃ i, y ∈ S i '' stripBox
    · obtain ⟨i, p, hp, rfl⟩ := hy
      rw [hKS i p hp, hSb i p hp, hSb i _ ((image_crossMove (hγc i) (hγ i)).le ⟨p, hp, rfl⟩)]
      rfl
    · rw [hKoff y fun i hi => hy ⟨i, hi⟩]
  have hbox : Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ stripBox := fun p hp =>
    ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  let F : Fin (2 * g + m) → ℝ × ℝ → M := fun i p => j (S i (A i p))
  obtain ⟨δ', hδ', hδ'4, hδle⟩ := exists_pos_le_forall hδ (by norm_num : (0 : ℝ) < 1 / 4)
  let r : Fin (2 * g + m) → ℝ → ℝ := fun i s => (A i (s, 0)).1
  let a : Fin (2 * g + m) × Bool → ℝ → ℂ := fun q σ =>
    side (stdPairing g m) q (2 * r q.1 ((σ + 1) / 2) - 1)
  have hhalf : ∀ {σ : ℝ}, σ ∈ Icc (-1 : ℝ) 1 → (σ + 1) / 2 ∈ Icc (0 : ℝ) 1 := fun h =>
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have hz : ∀ {s : ℝ}, s ∈ Icc (0 : ℝ) 1 → ((s, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun h => ⟨h, by norm_num⟩
  have hr : ∀ i, ∀ {σ : ℝ}, σ ∈ Icc (-1 : ℝ) 1 →
      2 * r i ((σ + 1) / 2) - 1 ∈ Icc (-1 : ℝ) 1 := fun i σ h =>
    ⟨by linarith [(hAm i (hz (hhalf h))).1.1], by linarith [(hAm i (hz (hhalf h))).1.2]⟩
  refine ⟨2 * g + m, F, δ', fun x => j (K (Φ (Qm x))), a, ⟨hδ', hδ'4, fun i => ?_, fun i => ?_,
    fun i k hik => ?_, hpage, hsmooth, himm, fun i => ?_, fun i => ?_⟩, ⟨?_, ?_, fun q => ?_,
    fun q => ?_, fun q σ _ => BandedDisc.norm_side q _, fun p q hpq => ?_, fun i b σ hσ => ?_,
    fun {x y} hx hy hxy => ?_, fun {x} hx => ?_⟩, g, by omega,
    hg.of_homeomorph (hj.toHomeomorph.trans (Homeomorph.setCongr hrange))⟩
  · exact hj.continuous.comp_continuousOn
      ((hS i).continuousOn.comp (hAc i) fun p hp => hbox (hAm i hp))
  · exact fun p hp q hq h => hAi i hp hq (by
      rw [← hHS i _ (hbox (hAm i hp)), ← hHS i _ (hbox (hAm i hq)), hj.injective h])
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    exact disjoint_left.1 (hSd hik) ⟨_, hbox (hAm i hp), rfl⟩
      ⟨_, hbox (hAm k hq), hj.injective h⟩
  · obtain ⟨i', t, c, k, hc, hk, hk1, h⟩ := hend₁ i
    exact ⟨i', t, c, k, hc, hk, hk1, fun s hs u hu => h s ⟨by linarith [hs.1, hδle i], hs.2⟩ u hu⟩
  · obtain ⟨i', t, c, k, hc, hk, hk1, h⟩ := hend₀ i
    exact ⟨i', t, c, k, hc, hk, hk1, fun s hs u hu => h s ⟨hs.1, hs.2.trans (hδle i)⟩ u hu⟩
  · exact hj.continuous.comp_continuousOn (hKc.comp_continuousOn
      (Φ.continuous.comp_continuousOn hmod.continuousOn))
  · rw [← hrange]
    refine Subset.antisymm (image_subset_iff.2 fun x _ => mem_range_self _) ?_
    rintro _ ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := hKb.2 y
    obtain ⟨x, hx, hxz⟩ := hmod.image_eq.ge (mem_univ (Φ.symm z))
    refine ⟨x, hx, ?_⟩
    show j (K (Φ (Qm x))) = _
    rw [hxz, Φ.apply_symm_apply]
  · refine (BandedDisc.continuous_side _ q).comp_continuousOn ?_
    refine ((continuousOn_const.mul (continuous_fst.comp_continuousOn
      ((hAc q.1).comp ?_ fun σ hσ => hz (hhalf hσ)))).sub continuousOn_const)
    fun_prop
  · intro σ hσ τ hτ h
    have h1 := (BandedDisc.side_eq_side (BandedDisc.injective_stdPairing g m) (hr q.1 hσ)
      (hr q.1 hτ) h).2
    have h2 := (hAmono q.1).injOn (hhalf hσ) (hhalf hτ) (by simp only [r] at h1; linarith)
    linarith
  · refine disjoint_left.2 ?_
    rintro _ ⟨σ, hσ, rfl⟩ ⟨τ, hτ, h⟩
    exact hpq (BandedDisc.side_eq_side (BandedDisc.injective_stdPairing g m) (hr p.1 hσ)
      (hr q.1 hτ) h.symm).1
  · set s := (σ + 1) / 2 with hs
    have hsI := hhalf hσ
    have hA' := hAm i (hz hsI)
    show j (K (Φ (Qm (side (stdPairing g m) (i, b) (2 * r i s - 1))))) = j (S i (A i (s, 0)))
    rw [hmod.apply_side i b _ (hr i hσ), show (2 * r i s - 1 + 1) / 2 = r i s by ring]
    show j (K (S i (r i s, 0))) = _
    rw [hKS i (r i s, 0) ⟨hA'.1, by norm_num⟩]
    refine congrArg _ (congrArg _ (Prod.ext rfl ?_))
    show 0 + γ i (r i s) * max (1 - |0|) 0 = _
    rw [show γ i (r i s) = (A i (s, 0)).2 from hγA i s hsI]
    simp
  · rcases hmod.eq_or_of_apply_eq hx hy (Φ.injective (hKb.1 (hj.injective hxy))) with
      h | ⟨i, b, s, hs, hxs, hys⟩
    · exact Or.inl h
    · obtain ⟨u, hu, hus⟩ := hsurj i ((s + 1) / 2) (hhalf hs)
      refine Or.inr ⟨i, b, 2 * u - 1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_, ?_⟩ <;>
        simp only [a, r, show (2 * u - 1 + 1) / 2 = u by ring, hus,
          show 2 * ((s + 1) / 2) - 1 = s by ring] <;> assumption
  · rw [← mem_preimage, ← hbd, hKbd, hΦb, hmod.mem_boundary_iff hx]
    refine and_congr_right fun _ => forall_congr' fun q => not_congr ?_
    constructor
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨u, hu, hus⟩ := hsurj q.1 ((s + 1) / 2) (hhalf (Ioo_subset_Icc_self hs))
      have hu0 : u ≠ 0 := fun h => by rw [h, hA0] at hus; simp at hus; linarith [hs.1]
      have hu1 : u ≠ 1 := fun h => by rw [h, hA1] at hus; simp at hus; linarith [hs.2]
      refine ⟨2 * u - 1, ⟨by linarith [lt_of_le_of_ne hu.1 hu0.symm],
        by linarith [lt_of_le_of_ne hu.2 hu1]⟩, ?_⟩
      simp only [a, r, show (2 * u - 1 + 1) / 2 = u by ring, hus,
        show 2 * ((s + 1) / 2) - 1 = s by ring]
    · rintro ⟨σ, hσ, rfl⟩
      have h01 := hhalf (Ioo_subset_Icc_self hσ)
      have l0 := hAmono q.1 ⟨le_rfl, zero_le_one⟩ h01
        (show (0 : ℝ) < (σ + 1) / 2 by linarith [hσ.1])
      have l1 := hAmono q.1 h01 ⟨zero_le_one, le_rfl⟩ (show (σ + 1) / 2 < 1 by linarith [hσ.2])
      simp only [hA0, hA1] at l0 l1
      exact ⟨_, ⟨by linarith, by linarith⟩, rfl⟩

end FarFloer.Contact
