/-
Half-twisted bands and the plane of the diagram.
-/
import Canon.Lemmas.Diagram.PlaneIsotopyLink
import Canon.Lemmas.Links3.SeifertAlgorithm.Window
import Canon.Published3.SeifertAlgorithm.HalfTwistedBand
import Mathlib.Topology.Order.IntermediateValue

/-!
# Where a half-twisted band meets the plane

## Main statements

* `ComplementaryLemmas.SeifertBand.of_plane`: a band that meets the plane on a set has its ends on it.
* `ComplementaryLemmas.SeifertBand.mul_height_pos`: if a half-twisted band meets the plane on the arcs of the
  smoothing only, then all of it lies on one side of the plane.
-/

namespace ComplementaryLemmas.SeifertBand

open Set Diagram Published3
open Diagram.PlaneDiagram (lift square)
open Published3.Window

variable {φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ → ℝ}
  {S : Set (EuclideanSpace ℝ (Fin 2))} {B : Set (EuclideanSpace ℝ (Fin 3))}

/-- If a half-twisted band meets the plane only over a set `T`, then its ends lie on `T`. -/
theorem of_plane {T : Set (EuclideanSpace ℝ (Fin 2))} (h : IsHalfTwistedBand φ a b S B)
    (hB : ∀ p ∈ B, p 2 = 0 → vertProj p ∈ T) : IsHalfTwistedBand φ a b T B := by
  obtain ⟨cφ, iφ, β, cβ, iβ, hβ, hw, ha, hb, hr, hl⟩ := h
  have key : ∀ {u : ℝ × ℝ} {p : ℝ × ℝ}, u ∈ square → β u = lift (φ p) 0 → φ p ∈ T := by
    intro u p hu e
    have h := hB (β u) (hβ ▸ mem_image_of_mem β hu) (by rw [e]; rfl)
    rwa [e, vertProj_lift] at h
  refine ⟨cφ, iφ, β, cβ, iβ, hβ, hw, ha, hb, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨p, hp, h0, -, e⟩ := hr y hy
    exact ⟨p, hp, h0, key ⟨by norm_num, hy⟩ e, e⟩
  · obtain ⟨p, hp, h0, -, e⟩ := hl y hy
    exact ⟨p, hp, h0, key ⟨by norm_num, hy⟩ e, e⟩

/-- A path in a window has continuous coordinates in it. -/
theorem exists_coord (cφ : ContinuousOn φ square) (iφ : InjOn φ square)
    {f : ℝ → EuclideanSpace ℝ (Fin 2)} (cf : ContinuousOn f (Icc (-1) 1))
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, f t ∈ φ '' square) :
    ∃ c : ℝ → ℝ × ℝ, ContinuousOn c (Icc (-1) 1) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, c t ∈ square ∧ φ (c t) = f t := by
  choose! c hc hc' using hf
  refine ⟨c, ?_, fun t ht => ⟨hc t ht, hc' t ht⟩⟩
  have hK : CompactSpace square := isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  have he : Topology.IsEmbedding (square.domRestrict φ) :=
    (cφ.domRestrict.isClosedEmbedding (injOn_iff_injective.1 iφ)).isEmbedding
  have h : Continuous fun t : Icc (-1 : ℝ) 1 => (⟨c t, hc t t.2⟩ : square) :=
    he.continuous_iff.2 (cf.domRestrict.congr fun t => (hc' t t.2).symm)
  exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h)

/-- A continuous bijection of the interval takes end points to end points. -/
theorem end_of_bijective {σ : ℝ → ℝ} (cσ : ContinuousOn σ (Icc (-1) 1))
    (iσ : InjOn σ (Icc (-1) 1)) (mσ : MapsTo σ (Icc (-1) 1) (Icc (-1) 1))
    (sσ : SurjOn σ (Icc (-1) 1) (Icc (-1) 1)) {κ : ℝ} (hκ : κ = 1 ∨ κ = -1) :
    σ κ = 1 ∨ σ κ = -1 := by
  have m1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have m2 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨s, hs, hs1⟩ := sσ m1
  obtain ⟨t, ht, ht1⟩ := sσ m2
  rcases cσ.strictMonoOn_of_injOn_Icc' (by norm_num) iσ with h | h <;> rcases hκ with rfl | rfl
  · exact Or.inl ((mσ m1).2.antisymm (hs1.symm.trans_le (h.monotoneOn hs m1 hs.2)))
  · exact Or.inr (le_antisymm ((h.monotoneOn m2 ht ht.1).trans_eq ht1) (mσ m2).1)
  · exact Or.inr (le_antisymm ((h.antitoneOn ht m1 ht.2).trans_eq ht1) (mσ m1).1)
  · exact Or.inl ((mσ m2).2.antisymm (hs1.symm.trans_le (h.antitoneOn m2 hs hs.1)))

/-- The corners of a half-twisted band lie over the corners of the window: here a free edge of the
band is a strand over the diagonal `(ε y, y)`. -/
theorem exists_corner (cφ : ContinuousOn φ square) (iφ : InjOn φ square) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (cγ : ContinuousOn γ (Icc (-1) 1))
    (iγ : InjOn γ (Icc (-1) 1))
    (hγ : γ '' Icc (-1) 1 = (fun y => lift (φ (ε * y, y)) (a y)) '' Icc (-1) 1) {κ : ℝ}
    (hκ : κ = 1 ∨ κ = -1) : ∃ y, (y = 1 ∨ y = -1) ∧ vertProj (γ κ) = φ (ε * y, y) := by
  have hd : ∀ y ∈ Icc (-1 : ℝ) 1, (ε * y, y) ∈ square := fun y hy => by
    rcases hε with rfl | rfl
    · exact ⟨by simpa using hy, hy⟩
    · exact ⟨⟨by simp only; linarith [hy.2], by simp only; linarith [hy.1]⟩, hy⟩
  have hy : ∀ s ∈ Icc (-1 : ℝ) 1, ∃ y ∈ Icc (-1 : ℝ) 1, lift (φ (ε * y, y)) (a y) = γ s :=
    fun s hs => hγ.subset (mem_image_of_mem γ hs)
  obtain ⟨c, cc, hc⟩ := exists_coord cφ iφ (f := fun s => vertProj (γ s))
    (contDiff_vertProj.continuous.comp_continuousOn cγ) fun s hs => by
      obtain ⟨y, hy, e⟩ := hy s hs
      exact ⟨_, hd y hy, by rw [← e, vertProj_lift]⟩
  have hc2 : ∀ s ∈ Icc (-1 : ℝ) 1, (c s).2 ∈ Icc (-1 : ℝ) 1 ∧ c s = (ε * (c s).2, (c s).2) ∧
      γ s = lift (φ (ε * (c s).2, (c s).2)) (a (c s).2) := fun s hs => by
    obtain ⟨y, hy, e⟩ := hy s hs
    have h1 : c s = (ε * y, y) := iφ (hc s hs).1 (hd y hy) (by rw [(hc s hs).2, ← e, vertProj_lift])
    rw [h1]
    exact ⟨hy, rfl, e.symm⟩
  have hκ1 : κ ∈ Icc (-1 : ℝ) 1 := by rcases hκ with rfl | rfl <;> norm_num
  refine ⟨(c κ).2, end_of_bijective (σ := fun s => (c s).2) (continuous_snd.comp_continuousOn cc)
    (fun s hs t ht e => iγ hs ht ?_) (fun s hs => (hc2 s hs).1) (fun y hy => ?_) hκ, ?_⟩
  · simp only at e
    rw [(hc2 s hs).2.2, (hc2 t ht).2.2, e]
  · obtain ⟨s, hs, e⟩ := hγ.superset ⟨y, hy, rfl⟩
    refine ⟨s, hs, ?_⟩
    have h1 : c s = (ε * y, y) := iφ (hc s hs).1 (hd y hy) (by
      rw [(hc s hs).2, e, vertProj_lift])
    simp only [h1]
  · rw [(hc2 κ hκ1).2.2, vertProj_lift]

/-- If a half-twisted band meets the plane on the arcs `|x| = w y` of the smoothing only, then all its
points off the plane lie on the same side of it. -/
theorem mul_height_pos (h : IsHalfTwistedBand φ a b S B) {w : ℝ → ℝ} (hw0 : ∀ y, 0 < w y)
    (hw : S ∩ φ '' square = φ '' {p ∈ square | |p.1| = w p.2})
    (hB : ∀ p ∈ B, p 2 = 0 → vertProj p ∈ S) {p q : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ B)
    (hq : q ∈ B) (hp0 : p 2 ≠ 0) (hq0 : q 2 ≠ 0) : 0 < p 2 * q 2 := by
  obtain ⟨cφ, iφ, β, cβ, iβ, rfl, hwin, ha, hb, hr, hl⟩ := h
  have m1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have m2 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  -- the ends run over the whole arcs of the smoothing
  have hend : ∀ κ : ℝ, (κ = 1 ∨ κ = -1) →
      (∀ y ∈ Icc (-1 : ℝ) 1, ∃ p ∈ square, 0 < κ * p.1 ∧ φ p ∈ S ∧ β (κ, y) = lift (φ p) 0) →
      ∀ p ∈ square, 0 < κ * p.1 → |p.1| = w p.2 → ∃ y ∈ Icc (-1 : ℝ) 1,
        β (κ, y) = lift (φ p) 0 := by
    intro κ hκ hside p hp hp1 hpw
    have hκ1 : κ ∈ Icc (-1 : ℝ) 1 := by rcases hκ with rfl | rfl <;> norm_num
    have hκκ : κ * κ = 1 := by rcases hκ with rfl | rfl <;> norm_num
    obtain ⟨c, cc, hc⟩ := exists_coord cφ iφ (f := fun y => vertProj (β (κ, y)))
      (contDiff_vertProj.continuous.comp_continuousOn (cβ.comp (by fun_prop) fun y hy => ⟨hκ1, hy⟩))
      fun y hy => hwin _ (mem_image_of_mem β ⟨hκ1, hy⟩)
    have hc2 : ∀ y ∈ Icc (-1 : ℝ) 1, β (κ, y) = lift (φ (c y)) 0 ∧ 0 < κ * (c y).1 ∧
        |(c y).1| = w (c y).2 := fun y hy => by
      obtain ⟨r, hr, h0, hS, e⟩ := hside y hy
      have h1 : c y = r := iφ (hc y hy).1 hr (by rw [(hc y hy).2, e, vertProj_lift])
      obtain ⟨r', ⟨hr', h2⟩, e'⟩ := hw.subset ⟨hS, mem_image_of_mem φ hr⟩
      obtain rfl := iφ hr' hr e'
      rw [h1]
      exact ⟨e, h0, h2⟩
    have hin : ∀ {κ' : ℝ}, κ' = 1 ∨ κ' = -1 → Icc (-1 : ℝ) 1 ×ˢ {κ'} ⊆ square := by
      rintro κ' hκ' ⟨s, _⟩ ⟨hs, rfl⟩
      exact ⟨hs, by rcases hκ' with h | h <;> simp only at h ⊢ <;> rw [h] <;> norm_num⟩
    have himg : ∀ κ' : ℝ, β '' (Icc (-1) 1 ×ˢ {κ'}) = (fun s => β (s, κ')) '' Icc (-1) 1 := by
      intro κ'
      rw [prod_singleton, image_image]
    have hcor : ∀ {κ' ε : ℝ} {a : ℝ → ℝ}, (κ' = 1 ∨ κ' = -1) → (ε = 1 ∨ ε = -1) →
        β '' (Icc (-1) 1 ×ˢ {κ'}) = (fun y => lift (φ (ε * y, y)) (a y)) '' Icc (-1) 1 →
        (c κ').2 = ε * κ := by
      intro κ' ε a hκ' hε h
      have hκ'1 : κ' ∈ Icc (-1 : ℝ) 1 := by rcases hκ' with rfl | rfl <;> norm_num
      obtain ⟨y, hy, e⟩ := exists_corner (γ := fun s => β (s, κ')) cφ iφ hε
        (cβ.comp (by fun_prop) fun s hs => hin hκ' ⟨hs, rfl⟩)
        (fun s hs t ht e => congrArg Prod.fst (iβ (x₁ := (s, κ')) (x₂ := (t, κ'))
          (hin hκ' ⟨hs, rfl⟩) (hin hκ' ⟨ht, rfl⟩) e))
        ((himg κ').symm.trans h) hκ
      have h1 : c κ' = (ε * y, y) := iφ (hc κ' hκ'1).1 (by
        rcases hε with rfl | rfl <;> rcases hy with rfl | rfl <;> constructor <;> norm_num)
        ((hc κ' hκ'1).2.trans e)
      have h2 := (hc2 κ' hκ'1).2.1
      rw [h1] at h2 ⊢
      rcases hε with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hκ with rfl | rfl <;>
        first | (norm_num; done) | norm_num at h2
    have h1 : (c 1).2 = 1 * κ := hcor (Or.inl rfl) (Or.inl rfl) (by simpa using ha)
    have h2 : (c (-1)).2 = -1 * κ := hcor (Or.inr rfl) (Or.inr rfl) (by simpa using hb)
    obtain ⟨y, hy, e⟩ := intermediate_value_uIcc (a := -1) (b := 1) (f := fun y => (c y).2)
      (by rw [uIcc_of_le (by norm_num)]; exact continuous_snd.comp_continuousOn cc)
      (show p.2 ∈ _ by
        simp only [h1, h2]
        rw [mem_uIcc]
        rcases hκ with rfl | rfl
        · exact Or.inl ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
        · exact Or.inr ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)
    rw [uIcc_of_le (by norm_num)] at hy
    refine ⟨y, hy, ?_⟩
    obtain ⟨h3, h4, h5⟩ := hc2 y hy
    have h6 : (c y).1 = p.1 := by
      simp only at e
      rw [e, ← hpw] at h5
      rcases hκ with rfl | rfl
      · rwa [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h5
      · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h5
        linarith
    rw [h3, show c y = p from Prod.ext h6 e]
  -- so off the ends the band does not meet the plane
  have hside : ∀ u ∈ square, β u 2 = 0 → u.1 = 1 ∨ u.1 = -1 := by
    intro u hu h0
    have hu' := mem_image_of_mem β hu
    obtain ⟨p, ⟨hp, hpw⟩, e⟩ := hw.subset ⟨hB _ hu' h0, hwin _ hu'⟩
    have e' : β u = lift (φ p) 0 := by rw [e, ← h0, lift_vertProj]
    rcases lt_trichotomy p.1 0 with h | h | h
    · obtain ⟨y, hy, e2⟩ := hend (-1) (Or.inr rfl) (fun y hy => by simpa using hl y hy) p hp
        (by linarith) hpw
      exact Or.inr (congrArg Prod.fst (iβ hu ⟨m2, hy⟩ (e'.trans e2.symm)))
    · rw [h, abs_zero] at hpw
      exact absurd hpw (hw0 _).ne
    · obtain ⟨y, hy, e2⟩ := hend 1 (Or.inl rfl) (fun y hy => by simpa using hr y hy) p hp
        (by linarith) hpw
      exact Or.inl (congrArg Prod.fst (iβ hu ⟨m1, hy⟩ (e'.trans e2.symm)))
  have hends : ∀ u ∈ square, β u 2 ≠ 0 → u ∈ Ioo (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    intro u hu h0
    refine ⟨⟨lt_of_le_of_ne hu.1.1 fun h => h0 ?_, lt_of_le_of_ne hu.1.2 fun h => h0 ?_⟩, hu.2⟩
    · obtain ⟨p, -, -, -, e⟩ := hl u.2 hu.2
      rw [h] at e
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    · obtain ⟨p, -, -, -, e⟩ := hr u.2 hu.2
      rw [← h] at e
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
  obtain ⟨u, hu, rfl⟩ := hp
  obtain ⟨v, hv, rfl⟩ := hq
  have hc : ContinuousOn (fun u => β u 2) (Ioo (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :=
    ((continuous_apply (2 : Fin 3)).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn
      (cβ.mono (prod_mono_left Ioo_subset_Icc_self))
  have hpre : IsPreconnected ((fun u => β u 2) '' (Ioo (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)) :=
    (isPreconnected_Ioo.prod isPreconnected_Icc).image _ hc
  by_contra hneg
  have h0 : (0 : ℝ) ∈ (fun u => β u 2) '' (Ioo (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
    have h1 := mem_image_of_mem (fun u => β u 2) (hends u hu hp0)
    have h2 := mem_image_of_mem (fun u => β u 2) (hends v hv hq0)
    rcases lt_or_gt_of_ne hp0 with h | h
    · refine hpre.ordConnected.out h1 h2 ⟨h.le, ?_⟩
      by_contra hq
      exact hneg (mul_pos_of_neg_of_neg h (not_le.1 hq))
    · refine hpre.ordConnected.out h2 h1 ⟨?_, h.le⟩
      by_contra hq
      exact hneg (mul_pos h (not_le.1 hq))
  obtain ⟨z, ⟨hz1, hz2⟩, hz0⟩ := h0
  rcases hside z ⟨Ioo_subset_Icc_self hz1, hz2⟩ hz0 with h | h
  · exact hz1.2.ne h
  · exact hz1.1.ne' h

end ComplementaryLemmas.SeifertBand
