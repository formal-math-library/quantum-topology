/-
Cutting a surface of a local theory along the discs bounded by the circles of a slice.
-/
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.LocalTheory

/-!
# Cutting along a slice

Let a surface of a local theory be, in a window, the product of a plane curve with an interval near
the slice at height `0`.  If a circle of the curve bounds a disc off the rest of the curve, then the
surface is a neck in a smaller window around this disc.  Cutting it leaves near the slice the
product over the rest of the curve.

## Main definitions

* `LocalTheory.IsProductNear e X δ W`: in the window `e` the surface `W` is near the slice the
  product with `X`, without dots.

## Main results

* `LocalTheory.exists_discWindow`: the window around the disc.
-/

open Set Function Manifold Jordan
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

open FurtherNotions.AnnularCobordism hiding IsProductNear AgreeBelow

namespace LocalTheory

variable {Ω : Set (ℂ × ℝ)} {S V : Type*} [AddCommGroup V] (L : LocalTheory Ω S V)

/-- In the window `e` the surface `W` is, at the heights below `δ`, the product of the plane set `X`
with an interval, without dots. -/
def IsProductNear (e : ℂ × ℝ → ℂ × ℝ) (X : Set ℂ) (δ : ℝ) (W : S) : Prop :=
  ∀ x s, |s| < δ → (e (x, s) ∈ L.carrier W ↔ x ∈ X) ∧ e (x, s) ∉ L.dots W

variable {L} {e : ℂ × ℝ → ℂ × ℝ} {φ : ℂ → ℂ} {Y K : Set ℂ} {δ : ℝ} {W : S}

/-- Near a slice a surface is a neck around the disc bounded by one of the circles. -/
theorem IsProductNear.looksLike_neck (hW : L.IsProductNear e (Y ∪ K) δ W) (hδ : 0 < δ)
    (hφK : ∀ z, φ z ∈ K ↔ ‖z‖ = 1) (hφY : ∀ z, φ z ∉ Y) :
    L.LooksLike (neckWindow e φ δ) neck ∅ W := by
  constructor <;> ext q
  · refine (hW _ _ (abs_mul_arctan_lt hδ q.2)).1.trans ?_
    rw [mem_union, hφK]
    exact or_iff_right (hφY _)
  · exact iff_of_false (hW _ _ (abs_mul_arctan_lt hδ q.2)).2 (notMem_empty _)

/-- The height, near the slice, up to which the caps in the window around a disc have no points. -/
theorem arctan_eighth_pos (hδ : 0 < δ) : 0 < δ / 2 * Real.arctan (1 / 8) :=
  mul_pos (half_pos hδ) (Real.arctan_pos.2 (by norm_num))

/-- If the neck around a disc is cut, then the surface is near the slice the product with the rest
of the curve. -/
theorem IsProductNear.of_caps (hW : L.IsProductNear e (Y ∪ K) δ W) (he : IsWindow Ω e) (hδ : 0 < δ)
    (hKφ : K ⊆ range φ) (hφY : ∀ z, φ z ∉ Y) {W' : S} {p : ℂ × ℝ} (hp : 1 / 8 < |p.2|)
    (hW' : L.LooksLike (neckWindow e φ δ) caps {p} W') (hWW : L.AgreeOff (neckWindow e φ δ) W W') :
    L.IsProductNear e Y (δ / 2 * Real.arctan (1 / 8)) W' := by
  have hmono : ∀ {s t : ℝ}, δ / 2 * Real.arctan s < δ / 2 * Real.arctan t ↔ s < t := fun {s t} => by
    rw [mul_lt_mul_iff_right₀ (half_pos hδ), Real.arctan_strictMono.lt_iff_lt]
  intro x s hs
  have hsδ : |s| < δ := hs.trans ((le_abs_self _).trans_lt (abs_mul_arctan_lt hδ _))
  by_cases hx : e (x, s) ∈ range (neckWindow e φ δ)
  · obtain ⟨⟨z, t⟩, hq⟩ := hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he.injective hq)
    have ht : |t| < 1 / 8 := by
      have h1 := abs_lt.1 hs
      refine abs_lt.2 ⟨?_, hmono.1 h1.2⟩
      rw [← hmono, Real.arctan_neg, mul_neg]
      exact h1.1
    have h2 : (z, t) ∉ caps := fun h => by
      have h3 : ‖z‖ ^ 2 = capProfile t := h
      have h4 := abs_lt.1 ht
      have h5 : t ^ 2 < 1 / 64 := by nlinarith
      rw [capProfile_of_le (by linarith)] at h3
      nlinarith [sq_nonneg ‖z‖]
    constructor
    · exact iff_of_false (fun h => h2 (hW'.1 ▸ h)) (hφY z)
    · intro h
      have h3 : (z, t) ∈ ({p} : Set (ℂ × ℝ)) := hW'.2 ▸ h
      rw [mem_singleton_iff] at h3
      rw [← h3] at hp
      exact lt_asymm ht hp
  · rw [← (hWW.mem_iff hx).1, ← (hWW.mem_iff hx).2, (hW x s hsδ).1]
    refine ⟨or_iff_left fun hxK => ?_, (hW x s hsδ).2⟩
    obtain ⟨z, rfl⟩ := hKφ hxK
    have h3 : |s / (δ / 2)| < Real.arctan (1 / 8) := by
      rw [abs_div, abs_of_pos (half_pos hδ), div_lt_iff₀ (half_pos hδ), mul_comm]
      exact hs
    have h4 := Real.arctan_lt_pi_div_two (1 / 8)
    have h5 := abs_lt.1 h3
    refine hx ⟨(z, Real.tan (s / (δ / 2))), ?_⟩
    show e (φ z, δ / 2 * Real.arctan (Real.tan (s / (δ / 2)))) = e (φ z, s)
    rw [Real.arctan_tan (by linarith) (by linarith), mul_div_cancel₀ s (half_pos hδ).ne']

variable (L)

/-- **The window around a disc of a slice.**  In it every surface that is near the slice the
product with the curve `Y ∪ K` is a neck, where the circle `K` bounds a disc off `Y`.  If a surface
looks in it like the two caps, and outside it like such a surface, then it is near the slice the
product with `Y`. -/
theorem exists_discWindow (he : IsWindow Ω e) (hY : IsClosed Y) (hK : IsSmoothCircle K)
    (hd : Disjoint (cell K) Y) (hδ : 0 < δ) :
    ∃ φ : ℂ → ℂ, IsWindow Ω (neckWindow e φ δ) ∧ (∀ z, φ z ∉ Y) ∧ (∀ z, φ z ∈ K ↔ ‖z‖ = 1) ∧
      0 < δ / 2 * Real.arctan (1 / 8) ∧ δ / 2 * Real.arctan (1 / 8) < δ ∧
      ∀ W : S, L.IsProductNear e (Y ∪ K) δ W → L.LooksLike (neckWindow e φ δ) neck ∅ W ∧
        ∀ (W' : S) (p : ℂ × ℝ), 1 / 8 < |p.2| → L.LooksLike (neckWindow e φ δ) caps {p} W' →
          L.AgreeOff (neckWindow e φ δ) W W' →
            L.IsProductNear e Y (δ / 2 * Real.arctan (1 / 8)) W' := by
  obtain ⟨φ, hφ, hφi, hφd, hKφ, hφK, hφY⟩ := exists_discChart hY hK hd
  exact ⟨φ, isWindow_neckWindow he hφ hφi hφd hδ, hφY, hφK, arctan_eighth_pos hδ,
    (le_abs_self _).trans_lt (abs_mul_arctan_lt hδ _), fun W hW => ⟨hW.looksLike_neck hδ hφK hφY,
      fun W' p hp hW' hWW => hW.of_caps he hδ hKφ hφY hp hW' hWW⟩⟩

end LocalTheory

end ComparisonTheorems.WehrliEmbedded
