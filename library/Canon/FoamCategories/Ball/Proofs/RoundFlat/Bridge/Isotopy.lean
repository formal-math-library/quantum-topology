/-
A cobordism as the tracks of a motion about its moved image.
-/
import Canon.FoamCategories.Ball.Proofs.Rounding
import Canon.FoamCategories.Ball.Proofs.RoundFlat.Enlarged
import Canon.Lemmas.Lasagna.Pole.Image
import Canon.Lemmas.Knot.Cobordism.PathTrack

/-!
# Cobordisms moved by motions

A track and the track back are inserted at either end of a cobordism.  What then lies between the
first track and the last one is carried level by level, by an isotopy of space-time that rests at
the ends, onto the image of the cobordism under the end of the motion, with changed times.

## Main results

* `FloerLinks.EventValues.exists_isotopicB_moved`: the moved cobordism.
-/

noncomputable section

open Set FoamCat
open scoped Manifold ContDiff

namespace FloerLinks.EventValues

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

open Knot Knot.LinkCobordism

/-- A link moved along a motion that rests near the ends makes an isotopy. -/
theorem isIsotopyPath_moved {n : ℕ} (L : Knot.Link 𝓘(ℝ, E3) E3 n)
    {G : ℝ → E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3} (hG : ContDiff ℝ ∞ fun p : ℝ × E3 => G p.1 p.2)
    (hG0 : ∀ x, G 0 x = x) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hb0 : ∀ t ≤ 1 / 3, b t = 0)
    (hb1 : ∀ t, 2 / 3 ≤ t → b t = 1) :
    IsIsotopyPath L (L.mapDiffeo (G 1)) fun t => L.mapDiffeo (G (b t)) := by
  refine ⟨fun i => hG.comp ((hb.comp contDiff_fst).prodMk ((L.contDiff i).comp contDiff_snd)),
    1 / 3, by norm_num, fun t ht => ?_, fun t ht => ?_⟩
  · exact Knot.Link.ext fun i s => by
      show L.mapDiffeo (G (b t)) i s = L i s
      rw [Knot.Link.mapDiffeo_apply, hb0 t ht.le, hG0]
  · show L.mapDiffeo (G (b t)) = _
    rw [hb1 t (by linarith)]

/-- A cobordism with the points of the track of a path is isotopic to it. -/
theorem isotopicB_track_of_carrier {n : ℕ} {K K' : Knot.Link 𝓘(ℝ, E3) E3 n}
    {Φ : ℝ → Knot.Link 𝓘(ℝ, E3) E3 n} (h : IsIsotopyPath K K' Φ)
    (S : Knot.LinkCobordism K K') (hS : ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (Φ t).carrier) :
    (track Φ h).IsotopicB S :=
  isotopicB_of_moved_levels (track Φ h) S h.1 (fun _ _ => Iff.rfl)
    (G := fun _ => Diffeomorph.refl 𝓘(ℝ, E3) E3 ∞) contDiff_snd contDiff_snd (fun _ => rfl)
    (a := fun _ => 0) contDiff_const (fun _ _ => rfl) hS

/-- **A cobordism is isotopic to the tracks of a motion around its retimed image.** -/
theorem exists_isotopicB_moved {n₀ n₁ : ℕ} {K₀ : Knot.Link 𝓘(ℝ, E3) E3 n₀}
    {K₁ : Knot.Link 𝓘(ℝ, E3) E3 n₁} (E : Knot.LinkCobordism K₀ K₁)
    {G : ℝ → E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3} (hG : ContDiff ℝ ∞ fun p : ℝ × E3 => G p.1 p.2)
    (hG' : ContDiff ℝ ∞ fun p : ℝ × E3 => (G p.1).symm p.2) (hG0 : ∀ x, G 0 x = x)
    {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hb0 : ∀ t ≤ 1 / 3, b t = 0)
    (hb1 : ∀ t, 2 / 3 ≤ t → b t = 1)
    {E₁ : Knot.LinkCobordism K₀ (K₀.mapDiffeo (G 1))}
    {E₃ : Knot.LinkCobordism (K₁.mapDiffeo (G 1)) K₁}
    (hE₁ : ∀ t x, (x, t) ∈ E₁.carrier ↔ (G (b t)).symm x ∈ K₀.carrier)
    (hE₃ : ∀ t x, (x, t) ∈ E₃.carrier ↔ (G (b (1 - t))).symm x ∈ K₁.carrier) :
    ∃ (E₂ : Knot.LinkCobordism (K₀.mapDiffeo (G 1)) (K₁.mapDiffeo (G 1))) (σ : ℝ → ℝ),
      ContinuousOn σ (Icc 0 1) ∧ StrictMonoOn σ (Icc 0 1) ∧ σ 0 = 0 ∧ σ 1 = 1 ∧
      E.IsotopicB ((E₁.stack E₂).stack E₃) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, (x, t) ∈ E₂.carrier ↔ ((G 1).symm x, σ t) ∈ E.carrier := by
  have hp₀ := isIsotopyPath_moved K₀ hG hG0 hb hb0 hb1
  have hp₁ := isIsotopyPath_moved K₁ hG hG0 hb hb0 hb1
  set R₁ := track _ hp₀
  set R₁' := track _ hp₀.back
  set R₃' := track _ hp₁
  set R₃ := track _ hp₁.back
  -- the parameter of the motion over the cobordism between the outer tracks
  set a : ℝ → ℝ := fun t => b (1 - 2 * t) + b (4 * t - 3) with hadef
  have ha : ContDiff ℝ ∞ a := (hb.comp (by fun_prop)).add (hb.comp (by fun_prop))
  have ha₁ : ∀ t, t ≤ 1 / 2 → a t = b (1 - 2 * t) := fun t ht => by
    simp only [hadef]
    rw [hb0 (4 * t - 3) (by linarith), add_zero]
  have ha₂ : ∀ t, 1 / 2 ≤ t → t ≤ 3 / 4 → a t = 0 := fun t ht ht' => by
    simp only [hadef]
    rw [hb0 (1 - 2 * t) (by linarith), hb0 (4 * t - 3) (by linarith), add_zero]
  have ha₃ : ∀ t, 3 / 4 ≤ t → a t = b (4 * t - 3) := fun t ht => by
    simp only [hadef]
    rw [hb0 (1 - 2 * t) (by linarith), zero_add]
  have haend : ∀ t, t < 1 / 12 ∨ 1 - 1 / 12 < t → a t = 1 := by
    rintro t (ht | ht)
    · rw [ha₁ t (by linarith), hb1 _ (by linarith)]
    · rw [ha₃ t (by linarith), hb1 _ (by linarith)]
  -- moving its levels onto the image under the end of the motion
  have hw : ContDiff ℝ ∞ fun p : ℝ × (E3 × ℝ) =>
      (a p.2.2, (1 - p.1) * a p.2.2 + p.1) :=
    (ha.comp contDiff_snd.snd).prodMk
      (((contDiff_const.sub contDiff_fst).mul (ha.comp contDiff_snd.snd)).add contDiff_fst)
  have hs1 : ContDiff ℝ ∞ fun p : ℝ × (E3 × ℝ) =>
      (G ((1 - p.1) * a p.2.2 + p.1) ((G (a p.2.2)).symm p.2.1), p.2.2) :=
    (hG.comp (hw.snd.prodMk (hG'.comp (hw.fst.prodMk contDiff_snd.fst)))).prodMk contDiff_snd.snd
  have hs2 : ContDiff ℝ ∞ fun p : ℝ × (E3 × ℝ) =>
      (G (a p.2.2) ((G ((1 - p.1) * a p.2.2 + p.1)).symm p.2.1), p.2.2) :=
    (hG.comp (hw.fst.prodMk (hG'.comp (hw.snd.prodMk contDiff_snd.fst)))).prodMk contDiff_snd.snd
  let ψ : ℝ → (E3 × ℝ) ≃ₘ⟮𝓘(ℝ, E3 × ℝ), 𝓘(ℝ, E3 × ℝ)⟯ (E3 × ℝ) := fun u =>
    ⟨⟨fun p => (G ((1 - u) * a p.2 + u) ((G (a p.2)).symm p.1), p.2),
        fun p => (G (a p.2) ((G ((1 - u) * a p.2 + u)).symm p.1), p.2),
        fun p => by simp, fun p => by simp⟩,
      contMDiff_iff_contDiff.2 (hs1.comp (contDiff_const.prodMk contDiff_id)),
      contMDiff_iff_contDiff.2 (hs2.comp (contDiff_const.prodMk contDiff_id))⟩
  set W := R₁'.stack (E.stack R₃')
  obtain ⟨E₂, hcar, -, hWE⟩ := exists_isotopic_image W ψ hs1 (fun p => by
      show (G ((1 - 0) * a p.2 + 0) ((G (a p.2)).symm p.1), p.2) = p
      simp) (δ := 1 / 12) (by norm_num) fun u p hp => by
      show (G ((1 - u) * a p.2 + u) ((G (a p.2)).symm p.1), p.2) = p
      rw [haend _ hp, show (1 - u) * 1 + u = 1 by ring, Diffeomorph.apply_symm_apply]
  obtain ⟨ε₀, hε₀, hbot⟩ := E.bottom'
  obtain ⟨ε₁, hε₁, htop⟩ := E.top'
  set δ := min (min ε₀ ε₁) (1 / 8) / 2 with hδdef
  have hm : 0 < min (min ε₀ ε₁) (1 / 8) := lt_min (lt_min hε₀ hε₁) (by norm_num)
  have hδ : δ ∈ Ioo (0 : ℝ) (1 / 8) :=
    ⟨half_pos hm, (half_lt_self hm).trans_le (min_le_right _ _)⟩
  have hδ0 : δ < ε₀ := (half_lt_self hm).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hδ1 : δ < ε₁ := (half_lt_self hm).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hiso : E.IsotopicB ((R₁.stack W).stack R₃) :=
    ((((((isotopic_cylinder_stack E).comp (isotopic_stack_cylinder _)).comp
      (((isotopic_cylinder_track_stack_back hp₀).stack_left E).stack_left _)).comp
      ((isotopic_cylinder_track_stack_back hp₁).stack_right _)).comp
      ((isotopic_stack_assoc R₁ R₁' E).stack_left _)).comp
      (isotopic_stack_assoc _ R₃' R₃).symm).comp
      (((isotopic_stack_assoc R₁ (R₁'.stack E) R₃').comp
        ((isotopic_stack_assoc R₁' E R₃').stack_right R₁)).stack_left R₃)
  refine ⟨E₂, sandwichLevel δ, (continuous_sandwichLevel δ).continuousOn,
    (strictMono_sandwichLevel hδ.1).strictMonoOn _, (sandwichLevel_ends hδ).1,
    (sandwichLevel_ends hδ).2, hiso.comp (((hWE.stack_right R₁).stack_left R₃).comp
      ((((isotopicB_track_of_carrier hp₀ E₁ fun t x => (hE₁ t x).trans
          (mem_carrier_moved K₀ (G (b t)) x).symm).stack_left E₂).stack_left R₃).comp
        ((isotopicB_track_of_carrier hp₁.back E₃ fun t x => (hE₃ t x).trans
          (mem_carrier_moved K₁ (G (b (1 - t))) x).symm).stack_right _))),
    fun t ht x => ?_⟩
  have himg : (x, t) ∈ E₂.carrier ↔ (G (a t) ((G 1).symm x), t) ∈ W.carrier := by
    rw [hcar]
    constructor
    · rintro ⟨⟨y, s⟩, hy, e⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj
        (show (G ((1 - 1) * a s + 1) ((G (a s)).symm y), s) = (x, t) from e)
      simpa using hy
    · intro hy
      refine ⟨_, hy, ?_⟩
      show (G ((1 - 1) * a t + 1) ((G (a t)).symm (G (a t) ((G 1).symm x))), t) = (x, t)
      simp
  have hW : ∀ y : E3, (y, t) ∈ W.carrier ↔
      (t ≤ 1 / 2 ∧ (G (b (1 - 2 * t))).symm y ∈ K₀.carrier ∨
        1 / 2 ≤ t ∧ (2 * t - 1 ≤ 1 / 2 ∧ (y, 2 * (2 * t - 1)) ∈ E.carrier ∨
          1 / 2 ≤ 2 * t - 1 ∧ (G (b (2 * (2 * t - 1) - 1))).symm y ∈ K₁.carrier)) := fun y =>
    or_congr (and_congr_right fun _ => mem_carrier_moved _ _ _)
      (and_congr_right fun _ => or_congr Iff.rfl (and_congr_right fun _ => mem_carrier_moved _ _ _))
  rw [himg, hW, show 2 * (2 * t - 1) - 1 = 4 * t - 3 by ring,
    show 2 * (2 * t - 1) = 4 * t - 2 by ring]
  set z := (G 1).symm x
  have hlow : ∀ s ≤ δ, ((z, s) ∈ E.carrier ↔ z ∈ K₀.carrier) :=
    fun s hs => (hbot s (by linarith)).1 z
  have hhigh : ∀ s, 1 - δ ≤ s → ((z, s) ∈ E.carrier ↔ z ∈ K₁.carrier) :=
    fun s hs => (htop s (by linarith)).1 z
  have h₁ : t ≤ 1 / 2 → (G (b (1 - 2 * t))).symm (G (a t) z) = z := fun h => by
    rw [ha₁ t h, Diffeomorph.symm_apply_apply]
  have h₂ : 1 / 2 ≤ t → t ≤ 3 / 4 → G (a t) z = z := fun h h' => by rw [ha₂ t h h', hG0]
  have h₃ : 3 / 4 ≤ t → (G (b (4 * t - 3))).symm (G (a t) z) = z := fun h => by
    rw [ha₃ t h, Diffeomorph.symm_apply_apply]
  rcases sandwichLevel_cases hδ ht with ⟨h, hl⟩ | ⟨h, h', he⟩ | ⟨h, hl⟩
  · rw [hlow _ hl.2]
    constructor
    · rintro (⟨h₀, hx⟩ | ⟨h₀, ⟨h₀', hx⟩ | ⟨h₀', -⟩⟩)
      · rwa [h₁ h₀] at hx
      · rw [h₂ h₀ (by linarith)] at hx
        exact (hlow _ (by linarith)).1 hx
      · linarith [hδ.2]
    · intro hx
      rcases le_or_gt t (1 / 2) with h₀ | h₀
      · exact .inl ⟨h₀, by rwa [h₁ h₀]⟩
      · refine .inr ⟨h₀.le, .inl ⟨by linarith [hδ.2], ?_⟩⟩
        rw [h₂ h₀.le (by linarith [hδ.2])]
        exact (hlow _ (by linarith)).2 hx
  · rw [he]
    have e := h₂ (by linarith [hδ.1]) (by linarith [hδ.1])
    constructor
    · rintro (⟨h₀, -⟩ | ⟨-, ⟨-, hx⟩ | ⟨h₀, -⟩⟩)
      · linarith [hδ.1]
      · rwa [e] at hx
      · linarith [hδ.1]
    · intro hx
      exact .inr ⟨by linarith [hδ.1], .inl ⟨by linarith [hδ.1], by rwa [e]⟩⟩
  · rw [hhigh _ hl.1]
    constructor
    · rintro (⟨h₀, -⟩ | ⟨-, ⟨h₀, hx⟩ | ⟨h₀, hx⟩⟩)
      · linarith [hδ.2]
      · rw [h₂ (by linarith [hδ.2]) (by linarith)] at hx
        exact (hhigh _ (by linarith)).1 hx
      · rwa [h₃ (by linarith)] at hx
    · intro hx
      refine .inr ⟨by linarith [hδ.2], ?_⟩
      rcases le_or_gt t (3 / 4) with h₀ | h₀
      · refine .inl ⟨by linarith, ?_⟩
        rw [h₂ (by linarith [hδ.2]) h₀]
        exact (hhigh _ (by linarith)).2 hx
      · exact .inr ⟨by linarith, by rwa [h₃ h₀.le]⟩

end FloerLinks.EventValues

end
