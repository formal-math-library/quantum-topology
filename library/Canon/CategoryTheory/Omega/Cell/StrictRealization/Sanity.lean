import Canon.CategoryTheory.Omega.Cell.StrictRealization
import Canon.Lemmas.ComplementaryLemmas.OmegaCat.RealizationDisk
import Canon.Lemmas.ComplementaryLemmas.OmegaCat.RealizationInterval
import Canon.Lemmas.ComplementaryLemmas.OmegaCat.RealizationTriangle

/-!
# Tests of strict realizations

The `n`-disk gives the unit ball, two composable arrows give an interval and nothing else, and the
oriented triangle gives a triangle. Strict ω-categories extend the strict `n`-categories, and the
`n`-disk is the walking `n`-cell among them.
-/

namespace ComplementaryLemmas.StrictRealization

universe u t

open Set CategoryTheory OmegaCat

/-- The strict `n`-categories are the strict ω-categories without cells above dimension `n`. -/
theorem exists_equiv_strictNCategory (n : ℕ) (C : Type u) :
    ∃ e : StrictNCategory n C ≃ {S : OmegaStructure C // ∀ a, S.src n a = a},
      ∀ T, (e T).1.src = T.src ∧ (e T).1.tgt = T.tgt ∧ (e T).1.comp = T.comp :=
  ⟨⟨fun T => ⟨.ofStrictNCategory T, fun a => T.src_of_le n a le_rfl⟩,
    fun S => S.1.toStrictNCategory S.2, fun _ => rfl, fun _ => rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- Strict ω-functors from the `n`-disk are `n`-cells. -/
theorem exists_equiv_disk (n : ℕ) (X : OmegaCat.{u}) :
    ∃ e : (OmegaCat.disk n ⟶ X) ≃ {x : X.carrier // X.str.src n x = x},
      ∀ f, (e f).1 = f.toFun (diskCell n) := by
  have h (f : OmegaCat.disk n ⟶ X) : X.str.src n (f.toFun (diskCell n)) = f.toFun (diskCell n) :=
    (f.map_src n _).symm.trans (congrArg f.toFun (src_diskCell n))
  exact ⟨.ofBijective (fun f => ⟨f.toFun (diskCell n), h f⟩)
    ⟨fun f g e => disk_hom_ext (congrArg Subtype.val e), fun x =>
      have ⟨f, hf⟩ := exists_disk_hom x.2
      ⟨f, Subtype.ext hf⟩⟩, fun _ => rfl⟩

/-- The map from the square to the disk that shrinks every vertical line to a chord is a globe. -/
theorem isGlobe_disk_two :
    IsGlobe fun t : Fin 2 → ℝ => (t 0, √(1 - t 0 ^ 2) * t 1) := by
  intro i s _ t _ hi h
  have h₀ : s 0 = t 0 := h 0 (Fin.zero_le i)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have hs : 1 - t 0 ^ 2 = 0 := by rw [← h₀, ← sq_abs, hi, one_pow, sub_self]
    simp [h₀, hs]
  · have h₁ : s 1 = t 1 := h 1 le_rfl
    simp [h₀, h₁]

/-- The square itself is not a globe: its vertical sides are not points. -/
theorem not_isGlobe_square : ¬ IsGlobe fun t : Fin 2 → ℝ => t := fun h => by
  have h' := congrFun (h 0 ![1, 0] (by simp [pi_norm_le_iff_of_nonneg]) ![1, 1]
    (by simp [pi_norm_le_iff_of_nonneg]) (by simp) fun j hj => by
      obtain rfl : j = 0 := Fin.le_zero_iff.1 hj
      rfl) 1
  simp at h'

/-- The unit ball is a strict realization of the `n`-disk. -/
theorem exists_disk_homeomorph (n : ℕ) :
    ∃ R : Polygraph.StrictRealization.{0, 0, 0} (isFreeOn_disk.{0} n).cellComplex,
      Nonempty (R.space ≃ₜ {x : Fin n → ℝ | ∑ i, x i ^ 2 ≤ 1}) :=
  ⟨diskRealization n, ⟨Homeomorph.refl _⟩⟩

/-- The oriented triangle has a strict realization. -/
theorem nonempty_triangle :
    Nonempty (Polygraph.StrictRealization.{0, 0, 0} isFreeOn_triangle.{0}.cellComplex) :=
  ⟨triangleRealization⟩

/-- The triangle in the plane is a strict realization of the oriented triangle. -/
theorem exists_triangle_homeomorph :
    ∃ R : Polygraph.StrictRealization.{0, 0, 0} isFreeOn_triangle.{0}.cellComplex,
      Nonempty (R.space ≃ₜ {p : ℝ × ℝ | 0 ≤ p.2 ∧ |p.1| + p.2 ≤ 1}) :=
  ⟨triangleRealization, ⟨Homeomorph.refl _⟩⟩

/-- Two composable arrows have a strict realization. -/
theorem nonempty_twoArrows :
    Nonempty (Polygraph.StrictRealization.{0, 0, 0} isFreeOn_twoArrows.{0}.cellComplex) :=
  ⟨intervalRealization⟩

/-- Every strict realization of two composable arrows is an interval. -/
theorem nonempty_homeomorph_twoArrows (R :
    Polygraph.StrictRealization.{0, 0, t} isFreeOn_twoArrows.{0}.cellComplex) :
    Nonempty (Icc (-1 : ℝ) 1 ≃ₜ R.space) :=
  nonempty_homeomorph_interval R

/-- The circle is no strict realization of two composable arrows. -/
theorem isEmpty_homeomorph_circle_twoArrows (R :
    Polygraph.StrictRealization.{0, 0, t} isFreeOn_twoArrows.{0}.cellComplex) :
    IsEmpty (R.space ≃ₜ Circle) :=
  isEmpty_homeomorph_circle R

end ComplementaryLemmas.StrictRealization
