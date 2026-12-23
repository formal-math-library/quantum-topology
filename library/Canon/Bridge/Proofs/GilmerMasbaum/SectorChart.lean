/-
The coordinates of the strip round a hole and of the boxes over it, inside coordinates of space.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorPicture
import Canon.Bridge.Proofs.GilmerMasbaum.PlanarRow

/-!
# Coordinates round one hole

In coordinates of space in which a hole stands at `3`, the strip round the hole and the boxes over
it are coordinates, the second inside the first.  One chart carries the boxes for all numbers of
legs, with one scale of levels, so the pieces of a petal outside its box and the legs in it depend
only on the numbers of legs on their own side.

## Main results

* `Canon.BHMVPlanar.exists_sectorBoxes`: the boxes over one hole.
* `Canon.BHMVPlanar.isSubChart_sectorBox`: the box inside the strip.
-/

noncomputable section

open Set Function Module Sum
open Canon.Skein (IsPositiveEmbedding)
open Canon.Skein.LineKink (Space)
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

/-- One chart over the hole has boxes for all numbers of legs below and above, with one scale of
levels. -/
theorem exists_sectorBoxes :
    ∃ (G : ℝ × ℝ → ℝ × ℝ) (ε : ℝ) (B : ∀ (a b : Fin 1 → ℕ) (j : Fin 1),
      PetalBox (netHeight 1) (petalCentre j) (a j) (b j)),
      ∀ a b j, (B a b j).chart = G ∧ (B a b j).scale = ε := by
  obtain ⟨G, ε, h₁, h₂, h₃, h₄, h₅, h₁₂, h₁₅, h₁₆, h⟩ :=
    exists_petalBox (petalCentre (0 : Fin 1) - 5 / 4) (four_le_netHeight 1)
  choose x h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₃ h₁₄ using h
  refine ⟨G, ε, fun a b j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact ⟨G, x (a 0) (b 0), ε, h₁, h₂, h₃, h₄, h₅, h₆ _ _, h₇ _ _, h₈ _ _, h₉ _ _, h₁₀ _ _,
      h₁₁ _ _, h₁₂, h₁₃ _ _, h₁₄ _ _, h₁₅, fun p h h' => by simpa using h₁₆ p h h'⟩,
    fun a b j => by obtain rfl : j = 0 := Subsingleton.elim _ _; exact ⟨rfl, rfl⟩⟩

variable {Y c : ℝ} {a b a' b' : ℕ}

/-- Boxes with one chart have the same legs below. -/
theorem PetalBox.pos_inl_eq (B : PetalBox Y c a b) (B' : PetalBox Y c a b')
    (h : B.chart = B'.chart) (i : Fin a) : B.pos (inl i) = B'.pos (inl i) := by
  refine congrArg Prod.fst (B.injective (a₁ := (B.pos (inl i), 0)) (a₂ := (B'.pos (inl i), 0)) ?_)
  rw [B.chart_inl i 0]
  conv_rhs => rw [h, B'.chart_inl i 0]
  simp

/-- Boxes with one chart have the same legs above. -/
theorem PetalBox.pos_inr_eq (B : PetalBox Y c a b) (B' : PetalBox Y c a' b)
    (h : B.chart = B'.chart) (j : Fin b) : B.pos (inr j) = B'.pos (inr j) := by
  refine congrArg Prod.fst (B.injective (a₁ := (B.pos (inr j), 0)) (a₂ := (B'.pos (inr j), 0)) ?_)
  rw [B.chart_inr j 0]
  conv_rhs => rw [h, B'.chart_inr j 0]
  simp

variable {M : Type*} {Φ : Space → M} {a b : Fin 1 → ℕ}
  (B : ∀ j, PetalBox (netHeight 1) (petalCentre j) (a j) (b j))

/-- The box is inside the strip. -/
theorem isSubChart_sectorBox :
    Skein.BoxAlgebra.IsSubChart (Φ ∘ slabMap sectorMap) (Φ ∘ slabMap (B 0).chart)
      (sectorBox B) := by
  refine ⟨injective_sectorBox B, contDiff_sectorBox B, funext fun q => congrArg Φ ?_⟩
  ext k
  fin_cases k <;>
    simp [slabMap, verticalShear, Canon.planeProj, sectorMap_sectorBox]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}

/-- The strip round the hole of positive coordinates is one, and so is the box. -/
theorem isPositiveEmbedding_sector (hΦ : IsPositiveEmbedding o Φ) :
    IsPositiveEmbedding o (Φ ∘ slabMap sectorMap) ∧
      IsPositiveEmbedding o (Φ ∘ slabMap (B 0).chart) :=
  ⟨isPositiveEmbedding_slabMap_sectorMap.comp hΦ.2.1 hΦ.1.injective hΦ.isOrientationPreserving,
    (isPositiveEmbedding_slabMap (B 0).contDiff (B 0).injective (B 0).det_pos).comp hΦ.2.1
      hΦ.1.injective hΦ.isOrientationPreserving⟩

end Canon.BHMVPlanar

end
