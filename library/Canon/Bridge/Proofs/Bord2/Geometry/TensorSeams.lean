/-
Seams of disjoint unions of Moore bordisms.
-/
import Canon.Bridge.Proofs.Bord2.Geometry.Glue
import Canon.Bridge.Proofs.Bord2.Geometry.Union
import Canon.Other.Proofs.TQFT.Extended.Sum

/-!
# Standard seams shared by a disjoint union and its summands

If the first bordisms of two composable pairs of Moore bordisms have equal lengths then one pair
of maps of the line is a standard seam for both pairs and for the pair of the disjoint unions, and
along it the identification of the slab of a disjoint union with the disjoint union of the slabs
commutes with the two gluings.

## Main results

* `Bridge.Bord2.exists_standardSeam_disjUnion`: the common seam.
* `Bridge.Bord2.slabVal_slabUnion_map_left`, `Bridge.Bord2.slabVal_slabUnion_map_right`: the pieces.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Bridge.Bord2

open Canon

variable {ε : Type} [InvolutiveNeg ε] {X Y Z X' Y' Z' : BordismPoints ε}
  {M : MooreBordism X Y} {N : MooreBordism Y Z} {M' : MooreBordism X' Y'}
  {N' : MooreBordism Y' Z'}

/-- Two pairs whose first bordisms have equal lengths share a standard seam with their disjoint
union. -/
theorem exists_standardSeam_disjUnion (h : M.length = M'.length) :
    ∃ a b : ℝ → ℝ, IsStandardSeam M N a b ∧ IsStandardSeam M' N' a b ∧
      IsStandardSeam (M.disjUnion M') (N.disjUnion N') a b := by
  obtain ⟨η₁, hη₁, hη₁', hM₁, hN₁, hK₁⟩ := exists_seamWidth M N
  obtain ⟨η₂, hη₂, -, hM₂, hN₂, hK₂⟩ := exists_seamWidth M' N'
  obtain ⟨η₃, hη₃, -, hM₃, hN₃, hK₃⟩ := exists_seamWidth (M.disjUnion M') (N.disjUnion N')
  set η := min η₁ (min η₂ η₃)
  have hη : 0 < η := lt_min hη₁ (lt_min hη₂ hη₃)
  have hle : η ≤ η₁ ∧ η ≤ η₂ ∧ η ≤ η₃ := by simp [η]
  have hη' : η ≤ 1 / 2 := hle.1.trans hη₁'
  set L := M.length
  have hL : 0 ≤ L := M.length_nonneg
  have hlen : (M.disjUnion M').length = L := by simp [MooreBordism.disjUnion, L, h]
  set R := max N.length N'.length + 1
  have hN : N.length + 1 ≤ R := by simp [R]
  have hN' : N'.length + 1 ≤ R := by simp [R]
  have hU : (N.disjUnion N').length + 1 = R := rfl
  have hR : 0 ≤ R := by linarith [N.length_nonneg]
  obtain ⟨r, E, α, β, C, hE, hr, -, -, w, -, hspec⟩ :=
    exists_isSeamPair 0 L (R := R) (half_pos hη) (by linarith [N.length_nonneg])
  obtain ⟨hp, -, hfix, hshift⟩ := hspec L (abs_of_nonneg hL).le
  rw [abs_of_nonneg hL, abs_zero, abs_of_nonneg hR] at hr
  have key : ∀ {U V W : BordismPoints ε} (A : MooreBordism U V) (B : MooreBordism V W) (ρ : ℝ),
      η ≤ ρ → A.length = L → B.length + 1 ≤ R →
      SignedSubmanifold.AgreeOn (Ioi (A.length - ρ) ×ˢ univ) A.toSubmanifold
        V.toSubmanifold.cylinder →
      SignedSubmanifold.AgreeOn (Iio ρ ×ˢ univ) B.toSubmanifold V.toSubmanifold.cylinder →
      SignedSubmanifold.AgreeOn (Ioo (A.length - ρ) (A.length + ρ) ×ˢ univ)
        (A.comp B).toSubmanifold V.toSubmanifold.cylinder →
      IsStandardSeam A B (fun x => α (L, x)) fun x => β (L, x) := by
    intro U V W A B ρ hρ hA hB h₁ h₂ h₃
    refine isStandardSeam_of_seamPair (r := r) (w := w) (η := η) (E := E) (hE := hE) ?_
      (by linarith) hη hη'
      (h₁.mono (prod_mono (Ioi_subset_Ioi (by linarith)) subset_rfl))
      (h₂.mono (prod_mono (Iio_subset_Iio hρ) subset_rfl))
      (h₃.mono (prod_mono (Ioo_subset_Ioo (by linarith) (by linarith)) subset_rfl))
      (by rw [hA]; exact hfix)
      (fun s hs => by
        rw [hA]
        simpa using hshift s ⟨by linarith [hs.1], hs.2.trans hB⟩)
    rw [hA]
    exact hp
  exact ⟨_, _, key M N η₁ hle.1 rfl hN hM₁ hN₁ hK₁, key M' N' η₂ hle.2.1 h.symm hN' hM₂ hN₂ hK₂,
    key _ _ η₃ hle.2.2 hlen hU.le hM₃ hN₃ hK₃⟩

variable {a b : ℝ → ℝ}

/-- The identification of slabs of disjoint unions commutes with the first pieces of a shared
seam. -/
theorem slabVal_slabUnion_map_left (hA : IsStandardSeam M N a b) (hB : IsStandardSeam M' N' a b)
    (hC : IsStandardSeam (M.disjUnion M') (N.disjUnion N') a b) (z : Slab M ⊕ Slab M') :
    slabVal (slabUnion (M.comp N) (M'.comp N') (Sum.map hA.left.map hB.left.map z)) =
      slabVal (hC.left.map (slabUnion M M' z)) := by
  rw [hC.left.slabVal_map]
  rcases z with z | z
  · rw [Sum.map_inl, slabVal_slabUnion_inl, slabVal_slabUnion_inl, hA.left.slabVal_map]
    rfl
  · rw [Sum.map_inr, slabVal_slabUnion_inr, slabVal_slabUnion_inr, hB.left.slabVal_map]
    rfl

/-- The identification of slabs of disjoint unions commutes with the second pieces of a shared
seam. -/
theorem slabVal_slabUnion_map_right (hA : IsStandardSeam M N a b) (hB : IsStandardSeam M' N' a b)
    (hC : IsStandardSeam (M.disjUnion M') (N.disjUnion N') a b) (z : Slab N ⊕ Slab N') :
    slabVal (slabUnion (M.comp N) (M'.comp N') (Sum.map hA.right.map hB.right.map z)) =
      slabVal (hC.right.map (slabUnion N N' z)) := by
  rw [hC.right.slabVal_map]
  rcases z with z | z
  · rw [Sum.map_inl, slabVal_slabUnion_inl, slabVal_slabUnion_inl, hA.right.slabVal_map]
    rfl
  · rw [Sum.map_inr, slabVal_slabUnion_inr, slabVal_slabUnion_inr, hB.right.slabVal_map]
    rfl

end Bridge.Bord2
