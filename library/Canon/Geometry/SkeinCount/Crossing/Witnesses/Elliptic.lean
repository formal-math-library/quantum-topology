/-
An elliptic crossing of the flat brane.
-/
import Canon.Geometry.SkeinCount.Crossing.Witnesses.Degeneration
import Canon.Lemmas.SkeinCount.Elliptic.Family

/-!
# An elliptic crossing

In the family of the discs, and of the annuli which begin or end at the time zero, the disc at the
time zero is an elliptic crossing.

## Main results

* `AdditionalLemmas.Elliptic.isEllipticCrossing_of_radius`: the annuli may leave the node at any speed.
* `AdditionalLemmas.Elliptic.isEllipticCrossing`: the same for the radius `e^{-1/x}`.
-/

open Set SkeinsOnBranes SkeinsOnBranes.Elliptic

namespace AdditionalLemmas.Elliptic

/-- Where a path passes zero with a speed, the disc at the time zero is an elliptic crossing, with
annuli of any radius `r` that grows from zero.  They are there after the time zero or before it,
with the weight `1` or `-1`. -/
theorem isEllipticCrossing_of_radius {r : ℝ → ℝ} (hr : IsRadiusChange r)
    {u : Ici (0 : ℝ) → NodalMap (Fin 3 → ℂ) (Fin 3 → ℂ)} (h0 : u ⟨0, self_mem_Ici⟩ = smoothed 0)
    (hu : ∀ g : Ici (0 : ℝ), (0 : ℝ) < g → u g = annulus (r g)) (e : ℤˣ) (s : ℝ) {γ : ℝ → ℝ}
    {T : Set ℝ} {t₀ : ℝ} (hγ : IsTimeChange γ T t₀) :
    IsEllipticCrossing Flat.brane.toBraneFamily (fun _ : ℝ => s) (Sum.elim (curve ∘ Sum.inl) u)
      (Wall.moduli ((e : ℤ) : ℝ)) (Wall.weight e) γ t₀ (Sum.inl 0) := by
  refine ⟨isEmbedded_disc 0, Disc.middle, Disc.middle_mem_interior,
    Flat.brane.mem_offReturnAt ⟨0, (map_zero Flat.real).trans discMap_zero_middle.symm⟩,
    isTransverseOff_disc 0 s,
    fun w _ => surjective_disc 0 w,
    Wall.isStandardDegeneration_of_radius e hr hγ
      (Wall.isMovingChart hγ.1 (isSquare_square.isAdaptedChart s)) ?_
      (fun _ hp => square_node hp) (fun _ => isModelPiece_disc _ _) fun g hg => ?_⟩
  · have h : Sum.elim (curve ∘ Sum.inl) u (Wall.half 0) = curve (Wall.half 0) := by
      simp only [Wall.half, max_self, Sum.elim_inr, h0]
      rfl
    exact h ▸ isomorphicWithNodes_half
  · have h : Sum.elim (curve ∘ Sum.inl) u (Wall.half g) = annulus (r g) := by
      simp only [Wall.half, max_eq_left hg.le, Sum.elim_inr]
      exact hu ⟨g, hg.le⟩ hg
    exact h ▸ isModelPiece_annulus (hr.2.2.symm.trans_lt (hr.2.1 self_mem_Ici hg.le hg))

/-- Where a path passes zero with a speed, the disc at the time zero is an elliptic crossing.  The
annuli are there after the time zero or before it, with the weight `1` or `-1`. -/
theorem isEllipticCrossing (e : ℤˣ) (s : ℝ) {γ : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ}
    (hγ : IsTimeChange γ T t₀) :
    IsEllipticCrossing Flat.brane.toBraneFamily (fun _ : ℝ => s) curve (Wall.moduli ((e : ℤ) : ℝ))
    (Wall.weight e)
      γ t₀ (Sum.inl 0) :=
  isEllipticCrossing_of_radius Wall.isRadiusChange_expNegInvGlue (u := fun g => smoothed g) rfl
    (fun _ hg => by rw [smoothed_of_pos hg, Wall.expNegInvGlue_eq hg]) e s hγ

/-- It is one too if the radii of the annuli grow from zero in another way. -/
theorem isEllipticCrossing_of_isRadiusChange (e : ℤˣ) (s : ℝ) {r : ℝ → ℝ} (hr : IsRadiusChange r)
    {γ : ℝ → ℝ} {T : Set ℝ} {t₀ : ℝ} (hγ : IsTimeChange γ T t₀) :
    IsEllipticCrossing Flat.brane.toBraneFamily (fun _ : ℝ => s) (curveOf r)
    (Wall.moduli ((e : ℤ) : ℝ))
      (Wall.weight e) γ t₀ (Sum.inl 0) :=
  ⟨isEmbedded_disc 0, Disc.middle, Disc.middle_mem_interior,
    Flat.brane.mem_offReturnAt ⟨0, (map_zero Flat.real).trans discMap_zero_middle.symm⟩,
    isTransverseOff_disc 0 s,
    fun w _ => surjective_disc 0 w,
    Wall.isStandardDegeneration_of_radius e hr hγ
      (Wall.isMovingChart hγ.1 (isSquare_square.isAdaptedChart s)) (isomorphicWithNodes_curveOf r)
      (fun _ hp => square_node hp) (fun _ => isModelPiece_disc _ _)
      fun _ hg => isModelPiece_curveOf hg
        (hr.2.2.symm.trans_lt (hr.2.1 self_mem_Ici hg.le hg))⟩

end AdditionalLemmas.Elliptic
