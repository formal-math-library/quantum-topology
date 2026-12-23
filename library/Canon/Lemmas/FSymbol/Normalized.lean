/-
Multiplicity-free F-symbols with the unit label in the first or the last place are `1`, as a
consequence of the pentagon equation and of the triangle normalisation.
-/
import Canon.Lemmas.FSymbol.Basic

/-!
# F-symbols with a unit label

For F-symbols satisfying the pentagon equation, with a blockwise inverse and with the triangle
normalisation `F^{s e t}_v(s, t) = 1` for a label `e` that is a unit of the fusion rules:

* `FSymbol.IsInverse.isUnit`: an entry that is alone in its row is invertible;
* `FSymbol.Normalized.left_unit`: `F^{e t u}_y(t, y) = 1`;
* `FSymbol.Normalized.right_unit`: `F^{s t e}_x(x, t) = 1`.
-/

namespace FSymbol

variable {S : Type*} {k : Type*} [Fintype S] [DecidableEq S] [CommRing k]
  {N : S → S → S → Prop} [∀ s t u, Decidable (N s t u)] {F G : S → S → S → S → S → S → k}
  {e : S}

/-- An entry of an invertible block of F-symbols is invertible when its row label is admissible and
its column label is the only admissible one. -/
theorem IsInverse.isUnit (hG : IsInverse N F G) (hs : Supported N F) {s t u v x y₀ : S}
    (h1 : N s t x) (h2 : N x u v) (huniq : ∀ y, N t u y → N s y v → y = y₀) :
    IsUnit (F s t u v x y₀) := by
  have h := hG.1 s t u v x x
  rw [if_pos ⟨rfl, h1, h2⟩, Finset.sum_eq_single y₀ (fun y _ hy => by
    rw [hs.eq_zero fun h => hy (huniq y h.2.2.1 h.2.2.2), zero_mul])
    fun h' => absurd (Finset.mem_univ y₀) h'] at h
  exact .of_mul_eq_one _ h

/-- The F-symbols with the unit label in the first place are `1`. -/
theorem Normalized.left_unit (hn : Normalized N e F) (hp : Pentagon F) (hs : Supported N F)
    (hG : IsInverse N F G) (hl : ∀ s t, N e s t ↔ s = t) {t u y : S} (h : N t u y) :
    F e t u y t y = 1 := by
  have hett : N e t t := (hl t t).2 rfl
  have heyy : N e y y := (hl y y).2 rfl
  have hu : IsUnit (F e t u y t y) :=
    hG.isUnit hs hett h fun y' _ hy' => (hl y' y).1 hy'
  have h1 := hp e e t u y e t y y
  rw [hn e y y heyy, mul_one, Finset.sum_eq_single t] at h1
  · rw [hn e t t hett, one_mul] at h1
    exact (hu.mul_right_cancel (by rw [one_mul]; exact h1)).symm
  · intro r _ hr
    rw [hs.eq_zero (fun h' => hr ((hl t r).1 h'.2.2.1).symm), zero_mul, zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ t) h'

/-- The F-symbols with the unit label in the last place are `1`. -/
theorem Normalized.right_unit (hn : Normalized N e F) (hp : Pentagon F) (hs : Supported N F)
    (hG : IsInverse N F G) (hr : ∀ s t, N s e t ↔ s = t) {s t x : S} (h : N s t x) :
    F s t e x x t = 1 := by
  have hxex : N x e x := (hr x x).2 rfl
  have htet : N t e t := (hr t t).2 rfl
  have hu : IsUnit (F s t e x x t) :=
    hG.isUnit hs h hxex fun y' hy' _ => ((hr t y').1 hy').symm
  have h1 := hp s t e e x x x e t
  rw [hn x e x hxex, one_mul, Finset.sum_eq_single t] at h1
  · rw [hn t e t htet, mul_one] at h1
    exact (hu.mul_right_cancel (by rw [one_mul]; exact h1)).symm
  · intro r _ hr'
    rw [hs.eq_zero (fun h' => hr' ((hr t r).1 h'.2.2.1).symm), zero_mul, zero_mul]
  · intro h'
    exact absurd (Finset.mem_univ t) h'

end FSymbol
