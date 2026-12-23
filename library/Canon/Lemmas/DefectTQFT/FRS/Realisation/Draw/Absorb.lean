/-
A slot of a local part closed by a ribbon.
-/
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.Glue

/-!
# Ribbons into the last slot

A ribbon which ends in the last slot of a part, on a bottom base, and meets the part only there
becomes an inner ribbon of the part with one slot less.

## Main definitions

* `DefectTQFT.FRS.LocalPart.absorb`: this part.

## Main results

* `DefectTQFT.FRS.LocalPart.image_absorb`: its points.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff Manifold

noncomputable section

universe w v u

namespace DefectTQFT.FRS.LocalPart

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {n : ℕ} {pt : Fin (n + 1) → X.carrier} {vec : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)}
  {out : Fin (n + 1) → Bool} {col : Fin (n + 1) → C}

/-- The legs, with the last slot read as the new ribbon. -/
def absorbLeg {α : Type} : α ⊕ Fin (n + 1) → (α ⊕ Unit) ⊕ Fin n :=
  Sum.elim (fun r => .inl (.inl r)) (Fin.lastCases (.inl (.inr ())) fun i => .inr i)

theorem absorbLeg_injective {α : Type} : Function.Injective (absorbLeg (n := n) (α := α)) := by
  rintro (r | j) (r' | j') h
  · simpa [absorbLeg] using h
  · revert h; refine Fin.lastCases ?_ ?_ j' <;> simp [absorbLeg]
  · revert h; refine Fin.lastCases ?_ ?_ j <;> simp [absorbLeg]
  · revert h
    refine Fin.lastCases ?_ ?_ j <;> refine Fin.lastCases ?_ ?_ j' <;> simp [absorbLeg]

/-- The part with the ribbon `f` into its last slot. -/
def absorb (L : LocalPart X (n + 1) pt vec out col) (f : ℝ → X.carrier)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s 1 ≠ 0)
    (hinj : InjOn f (Icc 0 1)) (hlast : out (Fin.last n) = false)
    (hend : f 1 = pt (Fin.last n))
    (hvel : ∃ c > (0 : ℝ), -outward true •
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) 1 1 : EuclideanSpace ℝ (Fin 2)) =
        c • vec (Fin.last n))
    (hmeet : ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ L.image → s = 1)
    (hpt : ∀ j : Fin n, pt j.castSucc ≠ pt (Fin.last n)) :
    LocalPart X n (fun j => pt j.castSucc) (fun j => vec j.castSucc) (fun j => out j.castSucc)
      (fun j => col j.castSucc) where
  Coupon := L.Coupon
  Inner := L.Inner ⊕ Unit
  colour := Sum.elim L.colour fun _ => col (Fin.last n)
  kind := L.kind
  plaque := L.plaque
  core := Sum.elim L.core fun _ => f
  legs c top := (L.legs c top).map absorbLeg
  morph := L.morph
  morph_left c := by
    rw [L.morph_left, List.map_map]
    refine congrArg tensorList (List.map_congr_left fun l _ => ?_)
    rcases l with r | j
    · rfl
    · refine Fin.lastCases ?_ ?_ j <;> simp [absorbLeg]
  morph_right c := by
    rw [L.morph_right, List.map_map]
    refine congrArg tensorList (List.map_congr_left fun l _ => ?_)
    rcases l with r | j
    · rfl
    · refine Fin.lastCases ?_ ?_ j <;> simp [absorbLeg]
  plaque_smooth := L.plaque_smooth
  plaque_interior := L.plaque_interior
  plaque_positive := L.plaque_positive
  plaque_injective := L.plaque_injective
  core_smooth := by rintro (r | _) <;> [exact L.core_smooth r; exact hf]
  core_regular := by rintro (r | _) <;> [exact L.core_regular r; exact hreg]
  core_injective := by
    rintro (r | _) (r' | _) s hs s' hs' e
    · obtain ⟨h1, h2⟩ := L.core_injective r r' s hs s' hs' e
      exact ⟨by rw [h1], h2⟩
    · have h1 := hmeet s' hs' (by rw [← show L.core r s = f s' from e]; exact L.core_mem_image r hs)
      subst h1
      exact absurd ((show L.core r s = f 1 from e).trans hend) (L.core_slot r _ s hs)
    · have h1 := hmeet s hs (by rw [show f s = L.core r' s' from e]; exact L.core_mem_image r' hs')
      subst h1
      exact absurd ((show L.core r' s' = f 1 from e.symm).trans hend) (L.core_slot r' _ s' hs')
    · exact ⟨rfl, hinj hs hs' e⟩
  core_plaque := by
    rintro (r | _) c s hs q hq e
    · obtain ⟨top, h1, h2, h3⟩ := L.core_plaque r c s hs q hq e
      exact ⟨top, List.mem_map.2 ⟨_, h1, rfl⟩, h2, h3⟩
    · have h1 := hmeet s hs (by
        rw [show f s = L.plaque c q from e]
        exact L.plaque_mem_image c hq)
      subst h1
      obtain ⟨c₀, hc₀, x, hx, h0⟩ := L.exists_pt_eq (Fin.last n)
      rw [hlast] at hc₀ h0
      obtain ⟨rfl, hq'⟩ := L.plaque_injective c c₀ q hq (x, level false)
        ⟨Ioo_subset_Icc_self hx, by simp [level]⟩
        ((show f 1 = L.plaque c q from e).symm.trans (hend.trans h0))
      exact ⟨false, List.mem_map.2 ⟨_, hc₀, by simp [absorbLeg]⟩, by simp [level],
        congrArg Prod.snd hq'⟩
  core_slot := by
    rintro (r | _) j s hs e
    · exact L.core_slot r j.castSucc s hs e
    · have h1 := hmeet s hs (by
        rw [show f s = pt j.castSucc from e]
        exact L.pt_mem_image j.castSucc)
      subst h1
      exact hpt j ((show f 1 = pt j.castSucc from e).symm.trans hend)
  legs_nodup c top := (L.legs_nodup c top).map absorbLeg_injective
  legs_unique c c' top x h h' := by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
    obtain ⟨y', hy', e⟩ := List.mem_map.1 h'
    exact L.legs_unique c c' top y hy (absorbLeg_injective e ▸ hy')
  legs_out c top j h := by
    obtain ⟨y, hy, e⟩ := List.mem_map.1 h
    obtain rfl : y = .inr j.castSucc := absorbLeg_injective (e.trans (by simp [absorbLeg]))
    exact L.legs_out c top _ hy
  slot_leg j := by
    obtain ⟨c, hc⟩ := L.slot_leg j.castSucc
    exact ⟨c, List.mem_map.2 ⟨_, hc, by simp [absorbLeg]⟩⟩
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := L.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_map_left_iff]
    rw [List.forall₂_iff_get] at h3 ⊢
    refine ⟨h3.1, fun i hi hi' => ?_⟩
    have h4 := h3.2 i hi hi'
    have hmem : (L.legs c top).get ⟨i, hi⟩ ∈ L.legs c top := List.get_mem ..
    revert h4 hmem
    rcases (L.legs c top).get ⟨i, hi⟩ with r | j
    · exact fun h4 _ => h4
    · refine Fin.lastCases ?_ ?_ j
      · intro h4 hmem
        obtain rfl : top = false := (L.legs_out c top _ hmem).trans hlast
        obtain ⟨hp, hlv⟩ := h4
        obtain ⟨c', hc', hv⟩ := hvel
        simp only [absorbLeg, Sum.elim_inr, Fin.lastCases_last, Sum.elim_inl, Bool.not_false]
        refine hlv.isAttachedAt (c := c')
          ((hf _ (by simp [level])).mdifferentiableWithinAt (by simp)) ?_ hc' ?_
        · exact (show f (level true) = f 1 by simp [level]).trans (hend.trans hp)
        · exact hv
      · intro i h4 _
        simpa [absorbLeg] using h4

theorem image_absorb (L : LocalPart X (n + 1) pt vec out col) (f : ℝ → X.carrier)
    (hf : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ f (Icc 0 1))
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) s 1 ≠ 0)
    (hinj : InjOn f (Icc 0 1)) (hlast : out (Fin.last n) = false)
    (hend : f 1 = pt (Fin.last n))
    (hvel : ∃ c > (0 : ℝ), -outward true •
      (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) f (Icc 0 1) 1 1 : EuclideanSpace ℝ (Fin 2)) =
        c • vec (Fin.last n))
    (hmeet : ∀ s ∈ Icc (0 : ℝ) 1, f s ∈ L.image → s = 1)
    (hpt : ∀ j : Fin n, pt j.castSucc ≠ pt (Fin.last n)) :
    (L.absorb f hf hreg hinj hlast hend hvel hmeet hpt).image = L.image ∪ f '' Icc 0 1 := by
  simp only [image, absorb, union_assoc]
  congr 1
  ext x
  simp [or_comm]

end DefectTQFT.FRS.LocalPart

end
