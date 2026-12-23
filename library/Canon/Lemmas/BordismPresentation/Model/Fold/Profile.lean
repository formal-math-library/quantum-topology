/-
Homeomorphisms of the product of the segment and a surface which reparametrise the edges of the
collars.
-/
import Canon.Lemmas.BordismPresentation.Model.Fold.Collar

/-!
# Reparametrisation of the edges of the collars

Over a collar of height one the product of the segment and a surface is a square.  Profiles, the
increasing homeomorphisms of the segment, prescribed on the edge over the end and on the two
vertical edges extend to the square by interpolation, with the identity on the edge of height
one; so they give homeomorphisms of the product of the segment and the surface.

## Main definitions

* `BordismPresentation.Fold.IsProfile`: increasing homeomorphisms of the segment.
* `BordismPresentation.Fold.endMap`: the map of the square.

## Main results

* `BordismPresentation.Fold.exists_endsHomeomorph`: the homeomorphism of `[0, 1] × S`.
-/

open scoped Manifold ContDiff
open Set Function BordismB
open Manifold (halfLineMk halfLineCoord)

noncomputable section

namespace BordismPresentation.Fold

/-- A profile: a continuous function increasing on the segment which fixes its two ends. -/
structure IsProfile (f : ℝ → ℝ) : Prop where
  continuous : Continuous f
  strictMonoOn : StrictMonoOn f (Icc 0 1)
  map_zero : f 0 = 0
  map_one : f 1 = 1

namespace IsProfile

/-- The identity is a profile. -/
protected theorem id : IsProfile id :=
  ⟨continuous_id, strictMono_id.strictMonoOn _, rfl, rfl⟩

variable {f g : ℝ → ℝ}

/-- A profile maps the segment into itself. -/
theorem mem (hf : IsProfile f) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : f x ∈ Icc (0 : ℝ) 1 :=
  ⟨hf.map_zero ▸ hf.strictMonoOn.monotoneOn (left_mem_Icc.2 zero_le_one) hx hx.1,
    hf.map_one ▸ hf.strictMonoOn.monotoneOn hx (right_mem_Icc.2 zero_le_one) hx.2⟩

/-- A convex combination of two profiles is a profile. -/
theorem convex (hf : IsProfile f) (hg : IsProfile g) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    IsProfile fun x => (1 - a) * f x + a * g x := by
  refine ⟨(continuous_const.mul hf.continuous).add (continuous_const.mul hg.continuous),
    fun x hx y hy hxy => ?_, by simp [hf.map_zero, hg.map_zero],
    by simp [hf.map_one, hg.map_one]⟩
  have h₁ := hf.strictMonoOn hx hy hxy
  have h₂ := hg.strictMonoOn hx hy hxy
  rcases ha.2.eq_or_lt with h | h
  · simpa [h] using h₂
  · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ (by linarith))
      (mul_le_mul_of_nonneg_left h₂.le ha.1)

/-- A profile takes every value in the segment. -/
theorem exists_eq (hf : IsProfile f) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ x ∈ Icc (0 : ℝ) 1, f x = y :=
  intermediate_value_Icc zero_le_one hf.continuous.continuousOn
    (by rwa [hf.map_zero, hf.map_one])

/-- A profile takes the value one only at one. -/
theorem eq_one (hf : IsProfile f) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (h : f x = 1) : x = 1 :=
  hf.strictMonoOn.injOn hx (right_mem_Icc.2 zero_le_one) (h.trans hf.map_one.symm)

end IsProfile

variable {φ ψ₀ ψ₁ : ℝ → ℝ}

/-- The map of the square which is `φ` on the edge of height zero, `ψ₀` and `ψ₁` on the two
vertical edges and the identity on the edge of height one. -/
def endMap (hφ : IsProfile φ) (h₀ : IsProfile ψ₀) (h₁ : IsProfile ψ₁) : BandMap where
  toFun p :=
    ((1 - p.2) * φ p.1 + p.2 * p.1,
      (1 - ((1 - p.2) * φ p.1 + p.2 * p.1)) * ψ₀ p.2 +
        ((1 - p.2) * φ p.1 + p.2 * p.1) * ψ₁ p.2)
  continuous_toFun := by
    have := hφ.continuous
    have := h₀.continuous
    have := h₁.continuous
    fun_prop
  mapsTo p hp := by
    have hs := (hφ.convex IsProfile.id hp.2).mem hp.1
    exact ⟨hs, (h₀.convex h₁ hs).mem hp.2⟩
  band σ := σ
  map_top σ _ := by simp [h₀.map_one, h₁.map_one]
  snd_eq_one p hp h :=
    (h₀.convex h₁ ((hφ.convex IsProfile.id hp.2).mem hp.1)).eq_one hp.2 h

variable (hφ : IsProfile φ) (h₀ : IsProfile ψ₀) (h₁ : IsProfile ψ₁)

/-- The map of the square is injective. -/
theorem injOn_endMap : InjOn (endMap hφ h₀ h₁).toFun unitSquare := by
  rintro ⟨σ, t⟩ ⟨hσ, ht⟩ ⟨σ', t'⟩ ⟨hσ', ht'⟩ h
  obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 h
  simp only [endMap] at e₁ e₂
  rw [← e₁] at e₂
  have hs := (hφ.convex IsProfile.id ht).mem hσ
  obtain rfl : t = t' := (h₀.convex h₁ hs).strictMonoOn.injOn ht ht' e₂
  exact Prod.ext ((hφ.convex IsProfile.id ht).strictMonoOn.injOn hσ hσ' e₁) rfl

/-- The map of the square is surjective. -/
theorem surjective_endMap_square : Surjective (endMap hφ h₀ h₁).square := by
  rintro ⟨s, r⟩
  obtain ⟨t, ht, het⟩ := (h₀.convex h₁ s.2).exists_eq r.2
  obtain ⟨σ, hσ, heσ⟩ := (hφ.convex IsProfile.id ht).exists_eq s.2
  refine ⟨(⟨σ, hσ⟩, ⟨t, ht⟩), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · exact heσ
  · show (1 - ((1 - t) * φ σ + t * σ)) * ψ₀ t + ((1 - t) * φ σ + t * σ) * ψ₁ t = r
    rw [show (1 - t) * φ σ + t * σ = s from heσ]
    exact het

variable {m : ℕ} {M N : ClosedOrientedManifold m} (S : BordismB M N)
  {φ' ψ₀' ψ₁' : ℝ → ℝ} (hφ' : IsProfile φ') (h₀' : IsProfile ψ₀') (h₁' : IsProfile ψ₁')

/-- Profiles on the edges of the squares over the two collars extend to a homeomorphism of
`[0, 1] × S` which is the identity over the core. -/
theorem exists_endsHomeomorph :
    ∃ G : Icc (0 : ℝ) 1 × S.carrier ≃ₜ Icc (0 : ℝ) 1 × S.carrier,
      (∀ σ t x, G (σ, colIn S (t, x)) = (((endMap hφ h₀ h₁).square (σ, t)).1,
        colIn S (((endMap hφ h₀ h₁).square (σ, t)).2, x))) ∧
      (∀ σ t y, G (σ, colOut S (t, y)) = (((endMap hφ' h₀' h₁').square (σ, t)).1,
        colOut S (((endMap hφ' h₀' h₁').square (σ, t)).2, y))) ∧
      ∀ σ, ∀ p ∈ core S, G (σ, p) = (σ, p) := by
  have hband : ∀ σ, (endMap hφ h₀ h₁).bandIcc σ = (endMap hφ' h₀' h₁').bandIcc σ := fun _ => rfl
  have hinj : Injective (collarLift S _ _ hband) := fun a b h => by
    rcases (collarLift_eq_iff a b).1 h with ⟨-, hp, hσ⟩ | ⟨t, t', x, ha, hb, he⟩ |
      ⟨t, t', y, ha, hb, he⟩
    · exact Prod.ext (Subtype.ext (congrArg Subtype.val hσ :)) hp.symm
    · have := injOn_endMap hφ h₀ h₁ ⟨a.1.2, t.2⟩ ⟨b.1.2, t'.2⟩
        (congrArg (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => ((p.1 : ℝ), (p.2 : ℝ))) he)
      simp only [Prod.mk.injEq, ← Subtype.ext_iff] at this
      exact Prod.ext this.1 (ha.trans (this.2 ▸ hb.symm))
    · have := injOn_endMap hφ' h₀' h₁' ⟨a.1.2, t.2⟩ ⟨b.1.2, t'.2⟩
        (congrArg (fun p : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 => ((p.1 : ℝ), (p.2 : ℝ))) he)
      simp only [Prod.mk.injEq, ← Subtype.ext_iff] at this
      exact Prod.ext this.1 (ha.trans (this.2 ▸ hb.symm))
  have hsurj : Surjective (collarLift S _ _ hband) := by
    rintro ⟨s, p⟩
    rcases exists_colIn_or S p with ⟨r, x, -, rfl⟩ | ⟨r, y, -, rfl⟩ | hp
    · obtain ⟨⟨σ, t⟩, he⟩ := surjective_endMap_square hφ h₀ h₁ (s, r)
      exact ⟨(σ, colIn S (t, x)), by rw [collarLift_colIn, he]⟩
    · obtain ⟨⟨σ, t⟩, he⟩ := surjective_endMap_square hφ' h₀' h₁' (s, r)
      exact ⟨(σ, colOut S (t, y)), by rw [collarLift_colOut, he]⟩
    · exact ⟨(s, p), collarLift_core s hp⟩
  let G : Icc (0 : ℝ) 1 × S.carrier ≃ₜ Icc (0 : ℝ) 1 × S.carrier :=
    Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (collarLift S _ _ hband) ⟨hinj, hsurj⟩)
      (continuous_collarLift (h := hband))
  refine ⟨G, fun σ t x => ?_, fun σ t y => ?_, fun σ p hp => ?_⟩
  · exact collarLift_colIn (h := hband) σ t x
  · exact collarLift_colOut (h := hband) σ t y
  · exact collarLift_core (h := hband) σ hp

end BordismPresentation.Fold
