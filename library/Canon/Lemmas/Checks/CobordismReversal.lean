/-
Knot cobordisms of the 3-sphere turned upside down.
-/
import Canon.Lemmas.Knot.Cobordism.TimeFlip
import Canon.Lemmas.Knot.SphereCobordismOffPoint
import Canon.Lemmas.Surface.DiscType

/-!
# Knot cobordisms turned upside down

The two knots of a knot cobordism may exchange their roles: a knot cobordism from `K₀` to `K₁`,
turned upside down and given the opposite orientation, is a knot cobordism from `K₁` to `K₀`, and
both knots keep their directions.  The genus stays, and the local maxima of the new height are the
local minima of the old one.

## Main definitions

* `Checks.CobordismReversal.reverse S`: the knot cobordism `S` turned upside down.

## Main results

* `Checks.CobordismReversal.reverse_reverse`: turning it twice gives the cobordism back.
* `Checks.CobordismReversal.hasGenus_reverse_iff`, `Checks.CobordismReversal.isMorse_reverse_iff`:
  the genus, and whether the height is a Morse function, do not change.
* `Checks.CobordismReversal.maxima_reverse`: minima become maxima.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Knot

noncomputable section

namespace Checks.CobordismReversal

section Flip

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A pair of forms carried over by the reflection of the time, with the opposite sign. -/
def flipCoframe (ab : ((F × ℝ) →L[ℝ] ℝ) × ((F × ℝ) →L[ℝ] ℝ)) :
    ((F × ℝ) →L[ℝ] ℝ) × ((F × ℝ) →L[ℝ] ℝ) :=
  (-ab.1.comp (timeScale (-1)), ab.2.comp (timeScale (-1)))

/-- The exterior product of the reflected pair of forms on two vectors is minus that of the old pair
on the reflected vectors. -/
theorem wedge_flipCoframe (ab : ((F × ℝ) →L[ℝ] ℝ) × ((F × ℝ) →L[ℝ] ℝ)) (u w : F × ℝ) :
    wedge (flipCoframe ab) u w = -wedge ab (timeScale (-1) u) (timeScale (-1) w) := by
  rw [wedge_apply, wedge_apply]
  simp only [flipCoframe, neg_apply, ContinuousLinearMap.comp_apply]
  ring

/-- On an upward vector and a horizontal one the exterior product keeps its sign: the reflection
turns the upward vector round, and the orientation changes as well. -/
theorem wedge_flipCoframe_up (ab : ((F × ℝ) →L[ℝ] ℝ) × ((F × ℝ) →L[ℝ] ℝ)) (v : F) :
    wedge (flipCoframe ab) (0, 1) (v, 0) = wedge ab (0, 1) (v, 0) := by
  have h : timeScale (-1) ((0 : F), (1 : ℝ)) = -(0, 1) := by simp
  have h' : timeScale (-1) (v, (0 : ℝ)) = (v, 0) := by simp
  rw [wedge_flipCoframe, h, h', wedge_apply, wedge_apply]
  simp only [map_neg]
  ring

/-- Reflecting a pair of forms twice gives the pair back. -/
theorem flipCoframe_flipCoframe (ab : ((F × ℝ) →L[ℝ] ℝ) × ((F × ℝ) →L[ℝ] ℝ)) :
    flipCoframe (flipCoframe ab) = ab := by
  refine Prod.ext ?_ ?_ <;>
  · refine ContinuousLinearMap.ext fun u => ?_
    simp [flipCoframe]

/-- A positive parametrization, followed by the reflection of the time and with its two parameters
exchanged, is a positive parametrization of the reflected surface with the opposite orientation. -/
theorem isPositiveChart_flip {C : Set (F × ℝ)}
    {c : F × ℝ → ((F × ℝ) →L[ℝ] ℝ) × ((F × ℝ) →L[ℝ] ℝ)} {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → F × ℝ}
    (h : IsPositiveChart C c V φ) :
    IsPositiveChart (timeFlip '' C) (fun p => flipCoframe (c (timeFlip p))) (Prod.swap ⁻¹' V)
      (timeFlip ∘ φ ∘ Prod.swap) := by
  have h1 : IsPositiveChart C (fun p => (-(c p).1, (c p).2)) (Prod.swap ⁻¹' V)
      (φ ∘ Prod.swap) := by
    refine h.comp_swap fun q hq => ?_
    have h2 := h.wedge_pos hq
    rw [wedge_apply] at h2 ⊢
    simp only [neg_apply]
    linarith
  refine h1.comp_homeomorph timeFlip contDiff_timeFlip fun q hq => ?_
  have h2 := h1.wedge_pos hq
  rw [fderiv_timeFlip, timeFlip_timeFlip, wedge_flipCoframe, timeScale_timeScale,
    timeScale_timeScale]
  norm_num only [timeScale_one]
  rw [wedge_apply] at h2 ⊢
  simp only [neg_apply] at h2
  linarith

end Flip

variable {K₀ K₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- The part of the reflected surface between the heights `0` and `1`. -/
theorem image_timeFlip_inter (S : SphereCobordism K₀ K₁) :
    timeFlip '' S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} = timeFlip '' S.surface := by
  ext p
  rw [image_timeFlip, image_timeFlip]
  constructor
  · rintro ⟨hp, h0, h1⟩
    exact ⟨hp, by show (0 : ℝ) ≤ 1 - p.2; linarith, by show 1 - p.2 ≤ 1; linarith⟩
  · rintro ⟨hp, h0, h1⟩
    have h0' : (0 : ℝ) ≤ 1 - p.2 := h0
    have h1' : 1 - p.2 ≤ 1 := h1
    exact ⟨hp, by linarith, by linarith⟩

/-- The knot cobordism `S` from `K₀` to `K₁` turned upside down: the reflected surface with the
opposite orientation, a knot cobordism from `K₁` to `K₀`. -/
def reverse (S : SphereCobordism K₀ K₁) : SphereCobordism K₁ K₀ where
  carrier := timeFlip '' S.carrier
  coframe p := flipCoframe (S.coframe (timeFlip p))
  norm_eq_one' := by
    rintro _ ⟨p, hp, rfl⟩
    rw [timeFlip_apply]
    exact S.norm_eq_one' p hp
  exists_chart' := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p hp
    exact ⟨_, _, isPositiveChart_flip hφ, q.swap, by simpa using hq, by simp⟩
  isCompact' := by
    rw [image_timeFlip_inter]
    exact S.isCompact'.image timeFlip.continuous
  bottom' := by
    obtain ⟨ε, hε, h⟩ := S.top'
    refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, fun s => ?_⟩⟩
    · rw [image_timeFlip]
      exact (h (1 - t) (by linarith)).1 x
    · rw [wedge_flipCoframe_up, timeFlip_apply]
      exact (h (1 - t) (by linarith)).2 s
  top' := by
    obtain ⟨ε, hε, h⟩ := S.bottom'
    refine ⟨ε, hε, fun t ht => ⟨fun x => ?_, fun s => ?_⟩⟩
    · rw [image_timeFlip]
      exact (h (1 - t) (by linarith)).1 x
    · rw [wedge_flipCoframe_up, timeFlip_apply]
      exact (h (1 - t) (by linarith)).2 s

/-- Turning a knot cobordism upside down twice gives it back. -/
theorem reverse_reverse (S : SphereCobordism K₀ K₁) : reverse (reverse S) = S := by
  have h1 : (reverse (reverse S)).carrier = S.carrier := by
    show timeFlip '' (timeFlip '' S.carrier) = S.carrier
    rw [image_image]
    simp only [timeFlip_timeFlip, image_id']
  have h2 : (reverse (reverse S)).coframe = S.coframe := by
    funext p
    show flipCoframe (flipCoframe (S.coframe (timeFlip (timeFlip p)))) = S.coframe p
    rw [flipCoframe_flipCoframe, timeFlip_timeFlip]
  generalize reverse (reverse S) = T at h1 h2
  cases S
  cases T
  simp only at h1 h2
  subst h1 h2
  rfl

/-- A knot cobordism turned upside down has the same genus. -/
theorem hasGenus_reverse_iff (S : SphereCobordism K₀ K₁) (g : ℕ) :
    (reverse S).HasGenus g ↔ S.HasGenus g := by
  have key : ∀ {K₀ K₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
      (S : SphereCobordism K₀ K₁), S.HasGenus g → (reverse S).HasGenus g := fun S h =>
    Surface.IsOfType.of_homeomorph h ((timeFlip.image S.surface).trans
      (Homeomorph.setCongr (image_timeFlip_inter S).symm))
  exact ⟨fun h => reverse_reverse S ▸ key _ h, key S⟩

/-- The height of a knot cobordism turned upside down is a Morse function exactly when the height
of the cobordism is one. -/
theorem isMorse_reverse_iff (S : SphereCobordism K₀ K₁) : (reverse S).IsMorse ↔ S.IsMorse := by
  have key : ∀ {K₀ K₁ : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
      (S : SphereCobordism K₀ K₁), (reverse S).IsMorse → S.IsMorse := by
    intro K₀ K₁ S h
    rw [SphereCobordism.isMorse_iff] at h ⊢
    intro V φ hφ q hq hcrit
    obtain ⟨L, hL⟩ : ∃ L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ, ∀ x, L x = x.swap :=
      ⟨ContinuousLinearEquiv.prodComm ℝ ℝ ℝ, fun _ => rfl⟩
    set g : ℝ × ℝ → ℝ := fun r => 1 - (φ r).2 with hg
    have h1 : fderiv ℝ g = fun r => -fderiv ℝ (fun r => (φ r).2) r := funext fun r =>
      fderiv_const_sub 1
    have h2 : fderiv ℝ (fderiv ℝ g) q = -fderiv ℝ (fderiv ℝ fun r => (φ r).2) q := by
      rw [h1]
      exact fderiv_fun_neg
    have hd : DifferentiableAt ℝ (fderiv ℝ g) q := by
      have hc : ContDiffAt ℝ ∞ g q :=
        contDiffAt_const.sub (contDiffAt_snd.comp q
          (hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)))
      exact (hc.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt one_ne_zero
    have h3 : (fun r => ((timeFlip ∘ φ ∘ Prod.swap) r).2) = fun r => g r.swap := funext fun r => by
      simp [hg, timeFlip_apply]
    have h4 := h _ _ (isPositiveChart_flip hφ) q.swap (by simpa using hq)
    rw [h3] at h4
    have h5 := injective_fderiv_fderiv_of_comp_swap hd (h4 ?_)
    · rw [h2] at h5
      exact fun v w hvw => h5 (congrArg Neg.neg hvw)
    · rw [show (fun r : ℝ × ℝ => g r.swap) = g ∘ L from funext fun r => by simp [hL],
        L.comp_right_fderiv, hL, Prod.swap_swap, h1]
      simp [hcrit]
  exact ⟨key S, fun h => key (reverse S) (by rwa [reverse_reverse])⟩

/-- A local maximum of the height on a reflected set is a reflected local minimum. -/
theorem isLocalMaxOn_image_timeFlip_iff {F : Type*} [NormedAddCommGroup F] {C : Set (F × ℝ)}
    (p : F × ℝ) :
    IsLocalMaxOn Prod.snd (timeFlip '' C) (timeFlip p) ↔ IsLocalMinOn Prod.snd C p := by
  unfold IsLocalMaxOn IsMaxFilter
  rw [← timeFlip.isEmbedding.map_nhdsWithin_eq, eventually_map]
  simp only [timeFlip_apply, sub_le_sub_iff_left]
  rfl

/-- **Minima become maxima.**  The local maxima of the height of a knot cobordism turned upside
down are the reflected local minima of the height of the cobordism. -/
theorem maxima_reverse (S : SphereCobordism K₀ K₁) :
    (reverse S).maxima = timeFlip ''
      {p ∈ S.carrier | 0 < p.2 ∧ p.2 < 1 ∧ IsLocalMinOn Prod.snd S.carrier p} := by
  ext p
  constructor
  · rintro ⟨⟨q, hq, rfl⟩, h0, h1, hmax⟩
    rw [timeFlip_apply] at h0 h1
    exact ⟨q, ⟨hq, by linarith, by linarith, (isLocalMaxOn_image_timeFlip_iff q).1 hmax⟩, rfl⟩
  · rintro ⟨q, ⟨hq, h0, h1, hmin⟩, rfl⟩
    refine ⟨⟨q, hq, rfl⟩, ?_, ?_, (isLocalMaxOn_image_timeFlip_iff q).2 hmin⟩ <;>
      rw [timeFlip_apply] <;> linarith

end Checks.CobordismReversal
