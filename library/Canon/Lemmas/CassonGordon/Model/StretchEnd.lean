/-
An end stretched onto the piece before the seam.
-/
import Canon.Lemmas.CassonGordon.Model.EndGluing

/-!
# Stretching an end

A space with a cylindrical end is openly embedded into itself onto the part before the middle
level: the line is pushed into the negative half-line and left alone below `-1`.  This commutes
with every map respecting the end and its levels.

## Main results

* `CassonGordon.IsCylinderEnd.exists_stretch`.
-/

open Set Function Topology

noncomputable section

namespace CassonGordon

variable {L B : Type} [TopologicalSpace L] [TopologicalSpace B] {b : L × ℝ → B}

/-- The line pushed into the negative half-line, the identity below `-1`. -/
def negativePush (t : ℝ) : ℝ := if t ≤ -1 then t else -(t + 2)⁻¹

/-- Below `-1` the push is the identity. -/
theorem negativePush_of_le {t : ℝ} (h : t ≤ -1) : negativePush t = t := if_pos h

/-- The push is continuous. -/
theorem continuous_negativePush : Continuous negativePush := by
  refine continuous_if_le continuous_id continuous_const continuousOn_id ?_ fun t (ht : t = -1) => ?_
  · refine ((continuousOn_id.add continuousOn_const).inv₀ fun t (ht : -1 ≤ t) => ?_).neg
    show t + 2 ≠ 0
    linarith
  · rw [ht]
    norm_num

/-- The push is strictly increasing. -/
theorem strictMono_negativePush : StrictMono negativePush := fun s t hst => by
  simp only [negativePush]
  split_ifs with hs ht ht
  · exact hst
  · have h : (t + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  · exact absurd (hst.le.trans ht) hs
  · exact neg_lt_neg (inv_strictAnti₀ (by linarith) (by linarith))

/-- The image of the push is the negative half-line. -/
theorem range_negativePush : range negativePush = Iio 0 := by
  refine subset_antisymm ?_ fun y hy => ?_
  · rintro _ ⟨t, rfl⟩
    simp only [negativePush, mem_Iio]
    split_ifs with h
    · linarith
    · exact neg_neg_iff_pos.2 (inv_pos.2 (by linarith))
  · rcases le_or_gt y (-1) with h | h
    · exact ⟨y, negativePush_of_le h⟩
    · refine ⟨-y⁻¹ - 2, ?_⟩
      have h1 : y⁻¹ < -1 := by
        rw [← neg_lt_neg_iff, neg_neg, ← inv_neg]
        exact (one_lt_inv₀ (neg_pos.2 hy)).2 (by linarith)
      rw [negativePush, if_neg (by linarith)]
      simp

/-- The push is an open embedding. -/
theorem isOpenEmbedding_negativePush : IsOpenEmbedding negativePush :=
  ⟨strictMono_negativePush.isEmbedding_of_ordConnected (range_negativePush ▸ ordConnected_Iio),
    range_negativePush ▸ isOpen_Iio⟩

/-- **Stretching the end.**  An open embedding onto the part before the middle level which
commutes with the maps respecting the end and is the identity off the tail from `-1`. -/
theorem IsCylinderEnd.exists_stretch (hb : IsCylinderEnd b) :
    ∃ f : C(B, B), IsOpenEmbedding f ∧ range f = (b '' (univ ×ˢ Ici 0))ᶜ ∧
      (∀ (s : B → B) (s' : L → L), (∀ p, s (b p) = b (s' p.1, p.2)) →
        (∀ x, x ∉ range b → s x ∉ range b) → ∀ x, f (s x) = s (f x)) ∧
      ∀ x ∉ b '' (univ ×ˢ Ici (-1)), f x = x := by
  have he := hb.isOpenEmbedding
  let φ : B → B := extend b (fun p => b (p.1, negativePush p.2)) id
  have hφb : ∀ p, φ (b p) = b (p.1, negativePush p.2) := fun p => he.injective.extend_apply _ _ p
  have hφ : ∀ x, x ∉ range b → φ x = x := fun x hx =>
    extend_apply' (f := b) (fun p => b (p.1, negativePush p.2)) id x fun ⟨p, hp⟩ => hx ⟨p, hp⟩
  -- away from the tail from `-1` the map is the identity
  set T := b '' (univ ×ˢ Ici (-1))
  have hid : ∀ x ∉ T, φ x = x := fun x hx => by
    by_cases hr : x ∈ range b
    · obtain ⟨p, rfl⟩ := hr
      rw [hφb, negativePush_of_le (le_of_lt (not_le.1 fun h => hx ⟨p, ⟨mem_univ _, h⟩, rfl⟩))]
    · exact hφ x hr
  have hcont : Continuous φ := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ range b
    · obtain ⟨p, rfl⟩ := hx
      refine he.continuousAt_iff.1 ?_
      simp only [comp_def, hφb]
      exact (he.continuous.comp
        (continuous_fst.prodMk (continuous_negativePush.comp continuous_snd))).continuousAt
    · exact continuousAt_id.congr (Filter.eventually_of_mem
        ((hb.isClosed_tail (-1)).isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h))
        fun y hy => (hid y hy).symm)
  have hinj : Injective φ := fun x y h => by
    by_cases hx : x ∈ range b <;> by_cases hy : y ∈ range b
    · obtain ⟨p, rfl⟩ := hx
      obtain ⟨q, rfl⟩ := hy
      rw [hφb, hφb] at h
      have h' := Prod.ext_iff.1 (he.injective h)
      exact congrArg b (Prod.ext h'.1 (strictMono_negativePush.injective h'.2))
    · obtain ⟨p, rfl⟩ := hx
      rw [hφb, hφ y hy] at h
      exact absurd ⟨_, h⟩ hy
    · obtain ⟨q, rfl⟩ := hy
      rw [hφb, hφ x hx] at h
      exact absurd ⟨_, h.symm⟩ hx
    · rwa [hφ x hx, hφ y hy] at h
  have hopen : IsOpenMap φ := fun V hV => by
    have h : φ '' V = (fun p : L × ℝ => b (p.1, negativePush p.2)) '' (b ⁻¹' V) ∪ V ∩ Tᶜ := by
      refine subset_antisymm ?_ (union_subset ?_ fun x hx => ⟨x, hx.1, hid x hx.2⟩)
      · rintro _ ⟨x, hx, rfl⟩
        by_cases hr : x ∈ range b
        · obtain ⟨p, rfl⟩ := hr
          exact Or.inl ⟨p, hx, (hφb p).symm⟩
        · exact Or.inr ⟨(hφ x hr).symm ▸ hx, fun hT => hr (by
            rw [hφ x hr] at hT
            exact image_subset_range _ _ hT)⟩
      · rintro _ ⟨p, hp, rfl⟩
        exact ⟨b p, hp, hφb p⟩
    rw [h]
    exact ((he.comp (IsOpenEmbedding.id.prodMap isOpenEmbedding_negativePush)).isOpenMap _
      (hV.preimage he.continuous)).union (hV.inter (hb.isClosed_tail _).isOpen_compl)
  refine ⟨⟨φ, hcont⟩, .of_continuous_injective_isOpenMap hcont hinj hopen, ?_,
    fun s s' hs hs' x => ?_, hid⟩
  · refine subset_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      show φ x ∉ _
      by_cases hr : x ∈ range b
      · obtain ⟨p, rfl⟩ := hr
        rw [hφb, mem_tail_iff he]
        exact not_le.2 (show negativePush p.2 ∈ Iio 0 from range_negativePush ▸ mem_range_self _)
      · rw [hφ x hr]
        exact fun h => hr (image_subset_range _ _ h)
    · by_cases hr : x ∈ range b
      · obtain ⟨p, rfl⟩ := hr
        obtain ⟨t, ht⟩ := range_negativePush.ge (show p.2 ∈ Iio 0 from
          lt_of_not_ge fun h : (0 : ℝ) ≤ p.2 => hx ⟨p, ⟨mem_univ _, h⟩, rfl⟩)
        refine ⟨b (p.1, t), ?_⟩
        show φ _ = _
        rw [hφb, ht]
      · exact ⟨x, hφ x hr⟩
  · show φ (s x) = s (φ x)
    by_cases hr : x ∈ range b
    · obtain ⟨p, rfl⟩ := hr
      rw [hs, hφb, hφb, hs]
    · rw [hφ _ (hs' x hr), hφ x hr]

end CassonGordon
