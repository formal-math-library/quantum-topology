/-
Two halves of space with a cell in each.
-/
import Canon.Lemmas.DefectTQFT.Gray.Frame.Columns

/-!
# Filling two halves

Space is cut at `3/2` along an axis, with one cell at the origin and one at a corner two further
along this axis. Normal forms put into the two cells make the two halves of their pictures.

## Main results

* `DefectTQFT.IsFrameNormal.fill_halves`.
-/

noncomputable section

open Set CategoryTheory MonoidalCategory

namespace DefectTQFT

universe u

variable {D : DefectData.{u} 3} {M M' T T' N : DefectObj D} {f₁ : M ⟶ T} {f₂ : M' ⟶ T'}
  {w : T ⊗ T' ⟶ N} {ν ν₁ ν₂ : (Fin 3 → ℝ) → Mark D.Label} {F F₁ F₂ : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)}
  {lo₁ hi₁ lo₂ hi₂ : Fin 3 → ℝ} {P₁ P₂ G₁ G₂ : (Fin 3 → ℝ) → Mark D.Label}
  {R₁ R₂ : Set (Fin 3 → ℝ)} {π₁ : M.complex.Space → Fin 3 → ℝ}
  {π₂ : M'.complex.Space → Fin 3 → ℝ} {ψ : N.complex.Space → Fin 3 → ℝ}

/-- Normal forms put into the two cells at the origin and at a corner two further along an axis
make the two halves of their pictures, when their frames show what the halves show outside the
open cube. -/
theorem IsFrameNormal.fill_halves {k : Fin 3} {o hi : Fin 3 → ℝ}
    {ψ₁ : T.complex.PictureIso cubeBoundary ν₁ fun q => [cubeOutward q]}
    {ψ₂ : T'.complex.PictureIso cubeBoundary ν₂ fun q => [cubeOutward q]}
    (hν₁ : IsTame cubeBoundary ν₁ (fun q => [cubeOutward q]) 1)
    (hs₁ : IsSteady cubeBoundary ν₁)
    (hν₂ : IsTame cubeBoundary ν₂ (fun q => [cubeOutward q]) 1)
    (hs₂ : IsSteady cubeBoundary ν₂)
    (hk : o k = 2) (ho : ∀ i, 0 ≤ o i) (hi' : ∀ i, o i + 1 ≤ hi i)
    (hw : IsFrameNormal w ψ ν F 0 hi (fun r => if 3 / 2 ≤ r k then P₁ (r - o) else P₂ r)
      {r | (3 / 2 ≤ r k ∧ r - o ∈ offCube) ∨ (r k < 3 / 2 ∧ r ∈ offCube)}
      (tensorPlace (fun x => (ψ₁.toHomeomorph x).1 + o) fun x => (ψ₂.toHomeomorph x).1))
    (h₁ : IsFrameNormal f₁ (fun x => (ψ₁.toHomeomorph x).1) ν₁ F₁ lo₁ hi₁ G₁ R₁ π₁)
    (e₁ : ∀ p ∈ offCube, G₁ (F₁ p) = P₁ p) (hR₁ : ∀ r ∉ R₁, r ∈ Icc lo₁ hi₁)
    (h₂ : IsFrameNormal f₂ (fun x => (ψ₂.toHomeomorph x).1) ν₂ F₂ lo₂ hi₂ G₂ R₂ π₂)
    (e₂ : ∀ p ∈ offCube, G₂ (F₂ p) = P₂ p) (hR₂ : ∀ r ∉ R₂, r ∈ Icc lo₂ hi₂) :
    IsFrameNormal ((f₁ ⊗ₘ f₂) ≫ w) ψ ν F 0 hi
      (fun r => if 3 / 2 ≤ r k then G₁ (F₁ (r - o)) else G₂ (F₂ r))
      {r | (3 / 2 ≤ r k ∧ r - o ∈ F₁ ⁻¹' R₁) ∨ (r k < 3 / 2 ∧ r ∈ F₂ ⁻¹' R₂)}
      (tensorPlace (fun x => F₁.symm (π₁ x) + o) fun x => F₂.symm (π₂ x)) := by
  obtain ⟨ι, ι₁, ι₂, hι⟩ := exists_axisMap (g := fun i x => x + o i)
    (fun i => IsPiecewiseAffine.id.add (IsPiecewiseAffine.const _))
    (fun i x y h => add_lt_add_left h _) fun i y => ⟨y - o i, sub_add_cancel y _⟩
  have hιp : ∀ p, ι p = p + o := fun p => funext (hι p)
  have hιt : IsTriangular ι :=
    .of_axisBox ⟨ι₁, ι₂, fun i x => x + o i, fun i x y h => add_lt_add_left h _, hι⟩
  have front : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → 3 / 2 ≤ (p + o) k :=
    fun p hp => by have := (hp k).1; simp [hk]; linarith
  have back : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → ¬3 / 2 ≤ p k :=
    fun p hp => not_le.2 (lt_of_le_of_lt (hp k).2 (by norm_num))
  have bdry : ∀ p : Fin 3 → ℝ, (∀ i, p i ∈ Icc (0 : ℝ) 1) → p ∈ offCube → p ∈ cubeBoundary :=
    fun p hp ⟨i, hi⟩ =>
      ⟨hp, i, hi.imp (fun h => le_antisymm h (hp i).1) fun h => le_antisymm (hp i).2 h⟩
  have off : ∀ {H : (Fin 3 → ℝ) ≃ₜ (Fin 3 → ℝ)} {lo hi : Fin 3 → ℝ} {R : Set (Fin 3 → ℝ)},
      IsCellFrame H lo hi → (∀ r ∉ R, r ∈ Icc lo hi) → ∀ p ∈ offCube, H p ∈ R :=
    fun hH hR p hp => by_contra fun hn => notMem_offCube.2 (hH.mem_Ioo (hR _ hn)) hp
  have hfill := IsFrameNormal.fill (F := F) (G := fun r => if 3 / 2 ≤ r k then P₁ (r - o) else P₂ r)
    (G' := fun r => if 3 / 2 ≤ r k then G₁ (F₁ (r - o)) else G₂ (F₂ r)) (ι₁ := ι)
    (ι₂ := Homeomorph.refl _) hν₁ hs₁ hν₂ hs₂
    (by simpa only [hιp, Homeomorph.refl_apply, id_eq] using hw) h₁ h₂ hιt
    (.of_axisBox ⟨IsPiecewiseAffine.id, IsPiecewiseAffine.id, fun _ => id, fun _ => strictMono_id,
      fun _ _ => rfl⟩)
    (fun p hp => by
      rw [hιp]
      refine ⟨⟨fun i => ?_, fun i => ?_⟩, ?_⟩
      · simp only [Pi.zero_apply, Pi.add_apply]
        linarith [ho i, (hp i).1]
      · simp only [Pi.add_apply]
        linarith [hi' i, (hp i).2]
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · exact bdry p hp (by rwa [add_sub_cancel_right] at h)
        · exact absurd h (not_lt.2 (front p hp)))
    (fun p hp => by
      refine ⟨⟨fun i => (hp i).1, fun i => ?_⟩, ?_⟩
      · simp only [Homeomorph.refl_apply, id_eq]
        linarith [ho i, hi' i, (hp i).2]
      · rintro (⟨h, -⟩ | ⟨-, h⟩)
        · exact absurd h (back p hp)
        · exact bdry p hp h)
    (fun p q hp hq hpq => by
      have h := front p hp
      rw [← hιp, hpq] at h
      exact back q hq h)
    (fun r hr => by
      rcases hr with ⟨h, hr⟩ | ⟨h, hr⟩
      · simp only [if_pos h, e₁ _ hr]
      · simp only [if_neg (not_le.2 h), e₂ _ hr])
    (fun p hp _ => by simp only [hιp, if_pos (front p hp), add_sub_cancel_right])
    fun p hp _ => by simp only [Homeomorph.refl_apply, id_eq, if_neg (back p hp)]
  convert hfill using 1
  · ext r
    constructor
    · rintro (⟨h, hr⟩ | ⟨h, hr⟩)
      · by_cases hc : r - o ∈ offCube
        · exact .inl (.inl (.inl ⟨h, hc⟩))
        · exact .inl (.inr ⟨r - o,
            ⟨fun i => Ioo_subset_Icc_self (notMem_offCube.1 hc i), hr⟩,
            by rw [hιp, sub_add_cancel]⟩)
      · by_cases hc : r ∈ offCube
        · exact .inl (.inl (.inr ⟨h, hc⟩))
        · exact .inr ⟨r, ⟨fun i => Ioo_subset_Icc_self (notMem_offCube.1 hc i), hr⟩, rfl⟩
    · rintro (((⟨h, hr⟩ | ⟨h, hr⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩)
      · exact .inl ⟨h, off h₁.frame hR₁ _ hr⟩
      · exact .inr ⟨h, off h₂.frame hR₂ _ hr⟩
      · exact .inl (by rw [hιp, add_sub_cancel_right]; exact ⟨front p hp.1, hp.2⟩)
      · exact .inr ⟨not_le.1 (back p hp.1), hp.2⟩
  · funext z
    rcases exists_tensor_point M M' z with ⟨x, hx⟩ | ⟨x, hx⟩
    · rw [tensorPlace_left x z hx, tensorPlace_left x z hx, hιp]
    · rw [tensorPlace_right x z hx, tensorPlace_right x z hx]; rfl

end DefectTQFT

end
