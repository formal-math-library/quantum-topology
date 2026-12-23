/-
The segment of a layout along the arc across a band.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Layout
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.BandArc

/-!
# The segment across a band

In a layout which keeps the band `|a| ≤ 13/16` free and has one site inside the arc, at the height
`7/8`, one segment runs along the arc below that site, read by the height a strictly growing smooth
function.  It and the two rays at its ends cover that part of the arc, and no other segment meets
it.

## Main results

* `DefectTQFT.FRS.Layout.point_ne_rayCurve`: a site is on no covered part of a ray.
* `DefectTQFT.FRS.IsCircleCollar.exists_bandSegment`: the segment.
-/

open CategoryTheory RibbonGraphB Set Filter
open scoped ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {ε r : ℝ} {c : BoundaryCollar X.carrier} (L : Layout c)

namespace Layout

/-- A site is on no covered part of a ray. -/
theorem point_ne_rayCurve (i i' : L.Site) (j : Fin (L.size i)) {ρ : ℝ}
    (hρ : ρ ∈ Ioc 0 ((L.piece i).a j)) :
    L.point i' ≠ (L.disc i).rayCurve (L.angle i) j ρ := by
  intro e
  by_cases h : i' = i
  · subst h
    exact (L.star i').rayCurve_ne_centrePt ⟨hρ.1, hρ.2.trans ((L.piece i').a_mem j).2.le⟩
      (e.symm.trans (L.centre i').symm)
  · suffices c.push (L.point i') ∈ (L.piece i').part.image ∧
        c.push (L.point i') ∈ (L.piece i).part.image from
      disjoint_left.1 (L.apart h) this.1 this.2
    constructor
    · obtain ⟨j'⟩ : Nonempty (Fin (L.size i')) := ⟨⟨0, (L.star i').pos⟩⟩
      have h0 : (L.disc i').rayCurve (L.angle i') j' 0 = L.point i' := by
        rw [← L.centre i']
        simp [Net.Disc.rayCurve, Net.polar, Net.Disc.centrePt]
      rcases (L.piece i').covered j' 0 (left_mem_Icc.2 ((L.piece i').a_mem j').1.le) with
        ⟨d, q, hq, e'⟩ | ⟨ρ', -, s, hs, e'⟩ <;> rw [h0] at e' <;> rw [← e']
      exacts [(L.piece i').part.plaque_mem_image d hq, (L.piece i').part.core_mem_image ρ' hs]
    · rw [e]
      rcases (L.piece i).covered j ρ ⟨hρ.1.le, hρ.2⟩ with ⟨d, q, hq, e'⟩ | ⟨r', -, s, hs, e'⟩ <;>
        rw [← e']
      exacts [(L.piece i).part.plaque_mem_image d hq, (L.piece i).part.core_mem_image r' hs]

end Layout

namespace IsCircleCollar

/-- **One segment along the arc below the site at the height `7/8`.** -/
theorem exists_bandSegment (hf : IsCircleCollar X f ε) (hr : 0 < r) (hr3 : r * 3 < 2 * ε)
    (hband : ∀ q : ℝ × ℝ, |q.2| ≤ 1 →
      (bandMap f r q ∈ L.carrier ↔ |q.2| = 1 ∨ bandMap f r q ∈ bandArc f r))
    (hfree : ∀ i, Disjoint (L.disc i).carrier (bandSet f r (13 / 16)))
    {i₀ i₁ : L.Site} (hi₀ : L.point i₀ = arcPoint f r (7 / 8))
    (hi₁ : L.point i₁ = arcPoint f r (-1)) (hout : ∀ j, (L.piece i₀).out j = false)
    (honly : ∀ i, ∀ a : ℝ, |a| < 1 → L.point i = arcPoint f r a → i = i₀) :
    ∃ (σ : L.Seg) (α : ℝ → ℝ), (L.ray (σ, false)).1 = i₁ ∧ (L.ray (σ, true)).1 = i₀ ∧
      StrictMonoOn α (Icc 0 1) ∧ ContDiffOn ℝ ∞ α (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, 0 < derivWithin α (Icc 0 1) s) ∧
      α 0 ∈ Ioo (-1) (-(13 / 16)) ∧ α 1 ∈ Ioo (13 / 16) (7 / 8) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, L.curve σ s = arcPoint f r (α s)) ∧
      (∀ τ ≠ σ, ∀ s ∈ Icc (0 : ℝ) 1, L.curve τ s ∉ arcPoint f r '' Ioo (-1) (7 / 8)) ∧
      (∀ a ∈ Ioo (-1) (α 0), ∃ ρ ∈ Ioo 0 ((L.piece (L.ray (σ, false)).1).a (L.ray (σ, false)).2),
        (L.disc (L.ray (σ, false)).1).rayCurve (L.angle _) (L.ray (σ, false)).2 ρ =
          arcPoint f r a) ∧
      ∀ a ∈ Ioo (α 1) (7 / 8), ∃ ρ ∈ Ioo 0 ((L.piece (L.ray (σ, true)).1).a (L.ray (σ, true)).2),
        (L.disc (L.ray (σ, true)).1).rayCurve (L.angle _) (L.ray (σ, true)).2 ρ =
          arcPoint f r a := by
  classical
  have hi : Icc (-1 : ℝ) 1 ⊆ Icc (-3) 3 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hcont : ContinuousOn (arcPoint f r) (Icc (-3) 3) := fun a ha =>
    (hf.contMDiffAt_arcPoint hr hr3 (abs_le.2 ha)).continuousAt.continuousWithinAt
  have hinj := hf.arcPoint_injOn hr hr3
  set I := arcPoint f r '' Ioo (-1) (7 / 8) with hI
  set P := range L.point with hP
  have hI1 : ∀ {a : ℝ}, a ∈ Ioo (-1) (7 / 8) → |a| < 1 := fun {a} ha =>
    abs_lt.2 ⟨ha.1, by linarith [ha.2]⟩
  have hIG : I ⊆ L.carrier \ P := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨(hband (crossingAngle a, a) (hI1 ha).le).2 (Or.inr (mem_image_of_mem _
      (abs_le.1 (hI1 ha).le))), fun ⟨i, hi'⟩ => ?_⟩
    obtain rfl := honly i a (hI1 ha) hi'
    exact ha.2.ne (hinj (hi (abs_le.1 (hI1 ha).le)) ⟨by norm_num, by norm_num⟩
      (hi'.symm.trans hi₀))
  -- the open part of the band below the site
  set U := bandMap f r '' {q | q.2 ∈ Ioo (-1 : ℝ) (7 / 8)} with hU
  have hUopen : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact Manifold.image_mem_nhds_of_isLocalDiffeomorphAt (hf.isLocalDiffeomorphAt_bandMap hr
      (mul_abs_lt hr hr3 ((hI1 hq).le.trans (by norm_num))))
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
  have hUG : U ∩ L.carrier ⊆ I := by
    rintro _ ⟨⟨q, hq, rfl⟩, hG⟩
    obtain ⟨a, ha, e⟩ := ((hband q (hI1 hq).le).1 hG).resolve_left (hI1 hq).ne
    obtain ⟨e', -⟩ := (hf.bandMap_eq_iff hr (q := (crossingAngle a, a))
      (mul_abs_lt hr hr3 ((abs_le.2 ha).trans (by norm_num)))
      (mul_abs_lt hr hr3 ((hI1 hq).le.trans (by norm_num)))).1 e
    exact ⟨a, (show a = q.2 from e') ▸ hq, e⟩
  set K := arcPoint f r '' Icc (-1) (7 / 8) with hK
  have hKc : IsClosed K :=
    (isCompact_Icc.image_of_continuousOn (hcont.mono fun a ha =>
      hi ⟨ha.1, ha.2.trans (by norm_num)⟩)).isClosed
  have hcomp : ∀ x ∈ I, connectedComponentIn (L.carrier \ P) x = I := by
    intro x hx
    have hpre : IsPreconnected I := isPreconnected_Ioo.image _
      (hcont.mono fun a ha => hi (abs_le.1 (hI1 ha).le))
    refine Subset.antisymm (fun y hy => ?_) (hpre.subset_connectedComponentIn hx hIG)
    set Cx := connectedComponentIn (L.carrier \ P) x
    have hsub : Cx ⊆ L.carrier \ P := connectedComponentIn_subset _ _
    have hxU : x ∈ U := by
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨(crossingAngle a, a), ha, rfl⟩
    by_contra hy'
    have hcover : Cx ⊆ U ∪ Kᶜ := fun z hz => by
      by_cases hzK : z ∈ K
      · obtain ⟨a, ha, rfl⟩ := hzK
        refine Or.inl ⟨(crossingAngle a, a), ⟨ha.1.lt_of_ne fun h => (hsub hz).2 ⟨i₁, ?_⟩,
          ha.2.lt_of_ne fun h => (hsub hz).2 ⟨i₀, ?_⟩⟩, rfl⟩
        · rw [hi₁, ← h]
        · rw [hi₀, h]
      · exact Or.inr hzK
    have hyK : y ∈ Kᶜ := by
      rintro ⟨a, ha, rfl⟩
      rcases hcover hy with h | h
      · exact hy' (hUG ⟨h, (hsub hy).1⟩)
      · exact h (mem_image_of_mem _ ha)
    obtain ⟨z, hz, hzU, hzK⟩ := isPreconnected_connectedComponentIn U Kᶜ hUopen hKc.isOpen_compl
      hcover ⟨x, mem_connectedComponentIn (hIG hx), hxU⟩ ⟨y, hy, hyK⟩
    obtain ⟨a, ha, rfl⟩ := hUG ⟨hzU, (hsub hz).1⟩
    exact hzK (mem_image_of_mem _ (Ioo_subset_Icc_self ha))
  -- segments and rays which meet this part
  have hseg : ∀ τ, ∀ s ∈ Icc (0 : ℝ) 1, L.curve τ s ∈ I →
      ∀ s' ∈ Icc (0 : ℝ) 1, L.curve τ s' ∈ I := by
    intro τ s hs h s' hs'
    rw [← hcomp _ h, ← connectedComponentIn_eq (L.cuts.subset τ s hs)]
    exact L.cuts.subset τ s' hs'
  have hray : ∀ i j ρ₀, ρ₀ ∈ Ioc 0 ((L.piece i).a j) →
      (L.disc i).rayCurve (L.angle i) j ρ₀ ∈ I → ∀ ρ ∈ Ioc 0 ((L.piece i).a j),
      ∃ a ∈ Ioo (-1 : ℝ) (7 / 8), 13 / 16 < |a| ∧
        (L.disc i).rayCurve (L.angle i) j ρ = arcPoint f r a := by
    intro i j ρ₀ hρ₀ h ρ hρ
    have hsub : (L.disc i).rayCurve (L.angle i) j '' Ioc 0 ((L.piece i).a j) ⊆ L.carrier \ P := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨((L.star i).rayCurve_mem ⟨ht.1.le, ht.2.trans ((L.piece i).a_mem j).2.le⟩).1,
        fun ⟨i', e⟩ => L.point_ne_rayCurve i i' j ht e⟩
    obtain ⟨a, ha, e⟩ : (L.disc i).rayCurve (L.angle i) j ρ ∈ I := by
      rw [← hcomp _ h]
      exact (isPreconnected_Ioc.image _ (((L.star i).continuousOn_rayCurve j).mono fun t ht =>
        ⟨ht.1.le, ht.2.trans ((L.piece i).a_mem j).2.le⟩)).subset_connectedComponentIn
          (mem_image_of_mem _ hρ₀) hsub (mem_image_of_mem _ hρ)
    refine ⟨a, ha, not_le.1 fun hle => ?_, e.symm⟩
    have hb : arcPoint f r a ∈ bandSet f r (13 / 16) :=
      bandMap_mem_bandSet f r (q := (crossingAngle a, a)) hle
    rw [e] at hb
    refine disjoint_left.1 (hfree i) ?_ hb
    exact ((L.star i).rayCurve_mem ⟨hρ.1.le, hρ.2.trans ((L.piece i).a_mem j).2.le⟩).2
  -- a ray into this part starts at one of the two sites and stays on its side of the free band
  have hside : ∀ i j a₀, a₀ ∈ Ioo (-1 : ℝ) (7 / 8) →
      (L.disc i).rayCurve (L.angle i) j ((L.piece i).a j) = arcPoint f r a₀ →
      (a₀ < -(13 / 16) ∧ i = i₁ ∧ ∀ a ∈ Ioo (-1) a₀, ∃ ρ ∈ Ioo 0 ((L.piece i).a j),
          (L.disc i).rayCurve (L.angle i) j ρ = arcPoint f r a) ∨
        (13 / 16 < a₀ ∧ i = i₀ ∧ ∀ a ∈ Ioo a₀ (7 / 8), ∃ ρ ∈ Ioo 0 ((L.piece i).a j),
          (L.disc i).rayCurve (L.angle i) j ρ = arcPoint f r a) := by
    intro i j a₀ ha₀ e₀
    set A := (L.piece i).a j with hA
    have hA0 : A ∈ Ioc 0 A := right_mem_Ioc.2 ((L.piece i).a_mem j).1
    have hAR : A ≤ (L.disc i).radius := ((L.piece i).a_mem j).2.le
    choose! h hh hh' he using hray i j A hA0 (e₀ ▸ mem_image_of_mem _ ha₀)
    have hRc := (L.star i).continuousOn_rayCurve j
    have hzero : (L.disc i).rayCurve (L.angle i) j 0 = L.point i := by
      rw [← L.centre i]
      simp [Net.Disc.rayCurve, Net.polar, Net.Disc.centrePt]
    set g := Function.invFunOn (arcPoint f r) (Icc (-3) 3) with hg
    have hgc : ContinuousOn g (arcPoint f r '' Icc (-3) 3) := by
      refine continuousOn_iff_isClosed.2 fun S hS => ⟨arcPoint f r '' (Icc (-3) 3 ∩ S),
        ((isCompact_Icc.inter_right hS).image_of_continuousOn
          (hcont.mono inter_subset_left)).isClosed, ?_⟩
      ext y
      constructor
      · rintro ⟨hy, x, hx, rfl⟩
        exact ⟨⟨x, ⟨hx, by simpa [hg, hinj.leftInvOn_invFunOn hx] using hy⟩, rfl⟩,
          mem_image_of_mem _ hx⟩
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩
        exact ⟨by simpa [hg, hinj.leftInvOn_invFunOn hx.1] using hx.2, hy⟩
    have hgh : ∀ t ∈ Ioc 0 A, g ((L.disc i).rayCurve (L.angle i) j t) = h t := fun t ht => by
      rw [he t ht]
      exact hinj.leftInvOn_invFunOn (hi (abs_le.1 (hI1 (hh t ht)).le))
    have hclos : (L.disc i).rayCurve (L.angle i) j '' Icc 0 A ⊆ arcPoint f r '' Icc (-3) 3 := by
      rw [← closure_Ioc hA0.1.ne]
      refine ((hRc.mono ((closure_Ioc hA0.1.ne).le.trans
        (Icc_subset_Icc_right hAR))).image_closure).trans
          ((closure_minimal ?_ hKc).trans (image_mono fun a ha =>
            hi ⟨ha.1, ha.2.trans (by norm_num)⟩))
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨h t, Ioo_subset_Icc_self (hh t ht), (he t ht).symm⟩
    set G := g ∘ (L.disc i).rayCurve (L.angle i) j with hG
    have hGc : ContinuousOn G (Icc 0 A) := hgc.comp (hRc.mono (Icc_subset_Icc_right hAR))
      fun t ht => hclos (mem_image_of_mem _ ht)
    have hGA : G A = a₀ := by
      show g _ = a₀
      rw [e₀]
      exact hinj.leftInvOn_invFunOn (hi (abs_le.1 (hI1 ha₀).le))
    obtain ⟨a₁, ha₁, e₁⟩ := hclos (mem_image_of_mem _ (left_mem_Icc.2 hA0.1.le))
    rw [hzero] at e₁
    have hG0 : G 0 = a₁ := by
      show g _ = a₁
      rw [hzero, ← e₁]
      exact hinj.leftInvOn_invFunOn ha₁
    have ha₁' : a₁ ∉ Ioo (-1 : ℝ) (7 / 8) := fun h' =>
      (hIG (mem_image_of_mem _ h')).2 ⟨i, e₁.symm⟩
    have hno : ∀ t ∈ Icc 0 A, |G t| < 13 / 16 → False := fun t ht hlt => by
      rcases ht.1.eq_or_lt with rfl | ht0
      · exact ha₁' (hG0 ▸ ⟨by linarith [neg_abs_le (G 0)], by linarith [le_abs_self (G 0)]⟩)
      · rw [show G t = h t from hgh t ⟨ht0, ht.2⟩] at hlt
        exact (hh' t ⟨ht0, ht.2⟩).not_gt hlt
    have hcov : ∀ a ∈ Ioo (-1 : ℝ) (7 / 8), a ∈ uIcc a₁ a₀ → a ≠ a₀ →
        ∃ ρ ∈ Ioo 0 A, (L.disc i).rayCurve (L.angle i) j ρ = arcPoint f r a := by
      intro a ha hu hne
      obtain ⟨t, ht, hta⟩ := intermediate_value_uIcc (hGc.mono (by
        rw [uIcc_of_le hA0.1.le])) (show a ∈ uIcc (G 0) (G A) by rwa [hG0, hGA])
      rw [uIcc_of_le hA0.1.le] at ht
      have ht0 : 0 < t := ht.1.lt_of_ne fun h0 => ha₁' (by
        rw [← h0, hG0] at hta
        exact hta ▸ ha)
      refine ⟨t, ⟨ht0, ht.2.lt_of_ne fun h1 => hne (hta.symm.trans (h1 ▸ hGA))⟩, ?_⟩
      rw [he t ⟨ht0, ht.2⟩, ← hgh t ⟨ht0, ht.2⟩]
      exact congrArg (arcPoint f r) hta
    have hbd : a₁ ∈ Icc (-1 : ℝ) (7 / 8) := by
      have h1 : G 0 ∈ Icc (-1 : ℝ) (7 / 8) := by
        have hsub : G '' closure (Ioc 0 A) ⊆ Icc (-1 : ℝ) (7 / 8) := by
          refine (hGc.mono (closure_Ioc hA0.1.ne).le).image_closure.trans
            (closure_minimal ?_ isClosed_Icc)
          rintro _ ⟨t, ht, rfl⟩
          show g _ ∈ _
          rw [hgh t ht]
          exact Ioo_subset_Icc_self (hh t ht)
        exact hsub (mem_image_of_mem _
          (by rw [closure_Ioc hA0.1.ne]; exact left_mem_Icc.2 hA0.1.le))
      exact hG0 ▸ h1
    have hsplit : (a₀ < -(13 / 16) ∧ a₁ < 0) ∨ (13 / 16 < a₀ ∧ 0 < a₁) := by
      have hne0 : (0 : ℝ) ∉ uIcc (G 0) (G A) := fun h0 => by
        obtain ⟨t, ht, hta⟩ := intermediate_value_uIcc (hGc.mono (by
          rw [uIcc_of_le hA0.1.le])) h0
        rw [uIcc_of_le hA0.1.le] at ht
        exact hno t ht (by rw [hta]; norm_num)
      have hne1 : ¬ |G A| < 13 / 16 := hno A (right_mem_Icc.2 hA0.1.le)
      rw [hG0, hGA, mem_uIcc] at hne0
      rw [hGA] at hne1
      have hne2 : |a₀| ≠ 13 / 16 := by
        have h' := hh' A hA0
        rw [← hgh A hA0, show g _ = G A from rfl, hGA] at h'
        exact h'.ne'
      rcases lt_or_ge a₀ 0 with h0 | h0
      · rw [abs_of_neg h0] at hne1 hne2
        exact Or.inl ⟨lt_of_le_of_ne (by linarith [not_lt.1 hne1]) fun h' => hne2 (by linarith),
          not_le.1 fun h' => hne0 (Or.inr ⟨h0.le, h'⟩)⟩
      · rw [abs_of_nonneg h0] at hne1 hne2
        exact Or.inr ⟨lt_of_le_of_ne (not_lt.1 hne1) (Ne.symm hne2),
          not_le.1 fun h' => hne0 (Or.inl ⟨h', h0⟩)⟩
    rcases hsplit with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · obtain rfl : a₁ = -1 := by
        by_contra hne
        exact ha₁' ⟨hbd.1.lt_of_ne (Ne.symm hne), by linarith⟩
      refine Or.inl ⟨h0, L.injective_point (e₁.symm.trans hi₁.symm), fun a ha => hcov a
        ⟨ha.1, ha.2.trans ha₀.2⟩ (mem_uIcc.2 (Or.inl ⟨ha.1.le, ha.2.le⟩)) ha.2.ne⟩
    · obtain rfl : a₁ = 7 / 8 := by
        by_contra hne
        exact ha₁' ⟨by linarith, hbd.2.lt_of_ne hne⟩
      refine Or.inr ⟨h0, L.injective_point (e₁.symm.trans hi₀.symm), fun a ha => hcov a
        ⟨ha₀.1.trans ha.1, ha.2⟩ (mem_uIcc.2 (Or.inr ⟨ha.1.le, ha.2.le⟩)) ha.1.ne'⟩
  -- the segment
  have h0I : arcPoint f r 0 ∈ I := mem_image_of_mem _ ⟨by norm_num, by norm_num⟩
  obtain ⟨σ, s₀, hs₀, hσ₀⟩ : ∃ σ, ∃ s ∈ Icc (0 : ℝ) 1, L.curve σ s = arcPoint f r 0 := by
    rcases L.cuts.cover _ (hIG h0I).1 with ⟨i, e⟩ | ⟨i, j, ρ, hρ, e⟩ | h
    · exact absurd ⟨i, (L.centre i).symm.trans e.symm⟩ (hIG h0I).2
    · exact absurd (show (L.disc i).rayCurve (L.angle i) j ρ ∈ bandSet f r (13 / 16) by
          rw [← e]; exact bandMap_mem_bandSet f r (q := (crossingAngle 0, 0)) (by norm_num))
        (disjoint_left.1 (hfree i) ((L.star i).rayCurve_mem
          ⟨hρ.1.le, hρ.2.le.trans ((L.piece i).a_mem j).2.le⟩).2)
    · exact h
  have hσI : ∀ s ∈ Icc (0 : ℝ) 1, L.curve σ s ∈ I := hseg σ s₀ hs₀ (hσ₀ ▸ h0I)
  set α : ℝ → ℝ := fun s => Function.invFunOn (arcPoint f r) (Icc (-3) 3) (L.curve σ s) with hα
  have hαe : ∀ s ∈ Icc (0 : ℝ) 1,
      α s ∈ Ioo (-1 : ℝ) (7 / 8) ∧ L.curve σ s = arcPoint f r (α s) := by
    intro s hs
    obtain ⟨a, ha, e⟩ := hσI s hs
    have : α s = a := by
      simp only [hα]
      rw [← e]
      exact hinj.leftInvOn_invFunOn (hi (abs_le.1 (hI1 ha).le))
    exact ⟨this ▸ ha, this.symm ▸ e.symm⟩
  have hαs : ContDiffOn ℝ ∞ α (Icc 0 1) := by
    refine fun t ht => contMDiffWithinAt_iff_contDiffWithinAt.1 ?_
    obtain ⟨hat, het⟩ := hαe t ht
    set q₀ : ℝ × ℝ := (crossingAngle (α t), α t) with hq₀
    obtain ⟨Φ, hΦq, hΦeq⟩ := hf.isLocalDiffeomorphAt_bandMap (q := q₀) hr
      (mul_abs_lt hr hr3 ((hI1 hat).le.trans (by norm_num)))
    have hc := L.cuts.smooth σ t ht
    have hsrc : ∀ᶠ s in 𝓝[Icc 0 1] t,
        L.curve σ s ∈ Φ '' (Φ.source ∩ {q : ℝ × ℝ | |q.2| < 2}) := by
      have hO : IsOpen (Φ '' (Φ.source ∩ {q : ℝ × ℝ | |q.2| < 2})) := by
        refine Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
          (Φ.open_source.inter (isOpen_lt (by fun_prop) continuous_const)) inter_subset_left
      refine hc.continuousWithinAt.preimage_mem_nhdsWithin (hO.mem_nhds
        ⟨q₀, ⟨hΦq, show |α t| < 2 by linarith [hI1 hat]⟩, ?_⟩)
      rw [het]
      exact (hΦeq hΦq).symm
    refine (((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞)).contMDiff.comp_contMDiffOn
      Φ.contMDiffOn_invFun).contMDiffAt (Φ.open_target.mem_nhds ?_)
        |>.comp_contMDiffWithinAt t hc).congr_of_eventuallyEq ?_ ?_
    · rw [het, show arcPoint f r (α t) = bandMap f r q₀ from rfl, hΦeq hΦq]
      exact Φ.map_source hΦq
    all_goals
      first
        | (filter_upwards [hsrc, self_mem_nhdsWithin] with s hs hs'
           obtain ⟨q, ⟨hq, hq2⟩, e⟩ := hs
           obtain ⟨has, hes⟩ := hαe s hs'
           rw [← hΦeq hq, hes] at e
           show α s = (Φ.invFun (L.curve σ s)).2
           rw [hes, ← e, hΦeq hq]
           refine Eq.trans ?_ (congrArg Prod.snd (Φ.left_inv hq)).symm
           exact ((hf.bandMap_eq_iff (q' := (crossingAngle (α s), α s)) hr
             (mul_abs_lt hr hr3 ((le_of_lt hq2).trans (by norm_num)))
             (mul_abs_lt hr hr3 ((hI1 has).le.trans (by norm_num)))).1 e).1.symm)
        | (show α t = (Φ.invFun (L.curve σ t)).2
           rw [het, show arcPoint f r (α t) = bandMap f r q₀ from rfl, hΦeq hΦq]
           exact (congrArg Prod.snd (Φ.left_inv hΦq)).symm)
  have hαd : ∀ s ∈ Icc (0 : ℝ) 1, derivWithin α (Icc 0 1) s ≠ 0 := by
    intro s hs hz
    refine L.cuts.regular σ s hs ?_
    rw [mfderivWithin_congr (fun u hu => (hαe u hu).2) (hαe s hs).2]
    refine (Net.mfderivWithin_comp_apply_one (J := univ)
      (((hf.contMDiffAt_arcPoint hr hr3 ((hI1 (hαe s hs).1).le.trans (by norm_num))
        ).mdifferentiableAt (by simp)).mdifferentiableWithinAt)
      ((hαs s hs).differentiableWithinAt (by simp)).hasDerivWithinAt univ_mem
      (uniqueDiffOn_Icc zero_lt_one s hs)).trans ?_
    rw [hz]
    exact zero_smul ℝ _
  have hαinj : InjOn α (Icc 0 1) := fun s hs s' hs' e =>
    (L.cuts.injective σ σ s hs s' hs' (by rw [(hαe s hs).2, (hαe s' hs').2, e])).2
  have hends : ∀ e, (α (level e) < -(13 / 16) ∧ (L.ray (σ, e)).1 = i₁) ∨
      (13 / 16 < α (level e) ∧ (L.ray (σ, e)).1 = i₀) := fun e => by
    have hl := Layout.level_mem e
    rcases hside _ _ _ (hαe _ hl).1 ((L.cuts.point σ e).symm.trans (hαe _ hl).2) with h | h
    exacts [Or.inl ⟨h.1, h.2.1⟩, Or.inr ⟨h.1, h.2.1⟩]
  have hhigh : ∀ e, (L.ray (σ, e)).1 = i₀ → e = true := fun e he => by
    have key : ∀ z : Σ i, Fin (L.size i), z.1 = i₀ → (L.piece z.1).out z.2 = false := by
      rintro ⟨i, j⟩ rfl
      exact hout j
    have h' := key _ he
    rw [L.directed σ e] at h'
    simpa using h'
  have hs0 : α s₀ = 0 := hinj (hi (abs_le.1 (hI1 (hαe s₀ hs₀).1).le)) ⟨by norm_num, by norm_num⟩
    ((hαe s₀ hs₀).2.symm.trans hσ₀)
  have hlow : α 0 < -(13 / 16) ∧ (L.ray (σ, false)).1 = i₁ := by
    rcases hends false with h | h
    · exact h
    · exact absurd (hhigh false h.2) (by simp)
  have hmono : StrictMonoOn α (Icc 0 1) := by
    rcases hαs.continuousOn.strictMonoOn_of_injOn_Icc' zero_le_one hαinj with h | h
    · exact h
    · have := h.antitoneOn (left_mem_Icc.2 zero_le_one) hs₀ hs₀.1
      linarith [hlow.1]
  have hup : 13 / 16 < α 1 ∧ (L.ray (σ, true)).1 = i₀ := by
    rcases hends true with h | h
    · have := hmono.monotoneOn hs₀ (right_mem_Icc.2 zero_le_one) hs₀.2
      linarith [show α (level true) < -(13 / 16) from h.1, show level true = 1 from rfl,
        show α (level true) = α 1 from rfl]
    · exact h
  have h0m := (hαe 0 (left_mem_Icc.2 zero_le_one)).1
  have h1m := (hαe 1 (right_mem_Icc.2 zero_le_one)).1
  have hcovlow : ∀ a ∈ Ioo (-1 : ℝ) (α 0),
      ∃ ρ ∈ Ioo 0 ((L.piece (L.ray (σ, false)).1).a (L.ray (σ, false)).2),
        (L.disc (L.ray (σ, false)).1).rayCurve (L.angle _) (L.ray (σ, false)).2 ρ =
          arcPoint f r a := by
    rcases hside _ _ _ h0m ((L.cuts.point σ false).symm.trans
      (hαe 0 (left_mem_Icc.2 zero_le_one)).2) with h | h
    · exact h.2.2
    · linarith [h.1, hlow.1]
  have hcovhigh : ∀ a ∈ Ioo (α 1) (7 / 8),
      ∃ ρ ∈ Ioo 0 ((L.piece (L.ray (σ, true)).1).a (L.ray (σ, true)).2),
        (L.disc (L.ray (σ, true)).1).rayCurve (L.angle _) (L.ray (σ, true)).2 ρ =
          arcPoint f r a := by
    rcases hside _ _ _ h1m ((L.cuts.point σ true).symm.trans
      (hαe 1 (right_mem_Icc.2 zero_le_one)).2) with h | h
    · linarith [h.1, hup.1]
    · exact h.2.2
  refine ⟨σ, α, hlow.2, hup.2, hmono, hαs, fun s hs => ?_, ⟨h0m.1, hlow.1⟩, ⟨hup.1, h1m.2⟩,
    fun s hs => (hαe s hs).2, fun τ hτ s hs hmem => hτ ?_, hcovlow, hcovhigh⟩
  · exact lt_of_le_of_ne hmono.monotoneOn.derivWithin_nonneg (Ne.symm (hαd s hs))
  · obtain ⟨a, ha, e⟩ := hmem
    have key : ∀ (b : Bool) ρ, ρ ∈ Ioo 0 ((L.piece (L.ray (σ, b)).1).a (L.ray (σ, b)).2) →
        (L.disc (L.ray (σ, b)).1).rayCurve (L.angle _) (L.ray (σ, b)).2 ρ ≠ L.curve τ s := by
      intro b ρ hρ he
      have hρR : ρ ∈ Ioc 0 (L.disc (L.ray (σ, b)).1).radius :=
        ⟨hρ.1, hρ.2.le.trans ((L.piece _).a_mem _).2.le⟩
      obtain ⟨e', j', hslot, ρ', hρ', heq, -⟩ := L.cuts.tail _ τ s hs
        (he ▸ ((L.star _).rayCurve_mem (Ioc_subset_Icc_self hρR)).2)
      obtain ⟨rfl, rfl⟩ := (L.star _).rayCurve_injective hρR
        ⟨((L.piece _).a_mem j').1.le.trans hρ'.1, hρ'.2⟩ (he.trans heq)
      exact hρ.2.not_ge hρ'.1
    rcases lt_or_ge a (α 0) with h0 | h0
    · obtain ⟨ρ, hρ, he⟩ := hcovlow a ⟨ha.1, h0⟩
      exact absurd (he.trans e) (key false ρ hρ)
    rcases lt_or_ge (α 1) a with h1 | h1
    · obtain ⟨ρ, hρ, he⟩ := hcovhigh a ⟨h1, ha.2⟩
      exact absurd (he.trans e) (key true ρ hρ)
    obtain ⟨u, hu, hua⟩ := intermediate_value_Icc zero_le_one hαs.continuousOn ⟨h0, h1⟩
    exact ((L.cuts.injective σ τ u hu s hs (by rw [(hαe u hu).2, hua, e])).1).symm

end IsCircleCollar

end DefectTQFT.FRS

end
