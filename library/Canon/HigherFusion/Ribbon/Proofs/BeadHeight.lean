import Canon.HigherFusion.Ribbon.Proofs.BeadModel
import Canon.HigherFusion.Ribbon.Proofs.SliceEquation
import Canon.Lemmas.HigherFusion.Ribbon.SpreadExtension
import Canon.Lemmas.HigherFusion.Ribbon.SpreadRestriction
import Canon.Lemmas.HigherFusion.Ribbon.ThirdRow

/-!
# Colours and heights with beads on curves in space

On curves in space over a simplex, with maps onto the plane that orient them, a colour and a
height have beads where the height is the middle of a gap.  The colour is locally constant, the
height is that of a smooth function near the curves which increases along them at the beads, and
the beads avoid given closed parts of space.  These data pull back along smooth maps of space over
maps of the parameters which preserve the orientation, and restrict to parts of the curves.

## Main definitions

* `HigherFusion.IsBeadHeight`: the conditions.
* `HigherFusion.colourOn`: a colour restricted to a part of the curves.

## Main results

* `HigherFusion.apply_rowCross_comp`: the positive direction of composed rows.
* `HigherFusion.IsBeadHeight.comap`: pullbacks.
* `HigherFusion.IsBeadHeight.mono`: parts of the curves.
-/

open HigherBord Set Filter
open scoped ContDiff Matrix Topology

noncomputable section

namespace HigherFusion

/-- A functional at the image of the positive direction of composed rows is its value at the
positive direction of the rows, times the determinant. -/
theorem apply_rowCross_comp (L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ)
    (A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) (r : (Fin 3 → ℝ) →L[ℝ] ℝ) :
    r (A (rowCross (L.comp A))) = (LinearMap.toMatrix' A.toLinearMap).det * r (rowCross L) := by
  have key : ∀ (f : (Fin 3 → ℝ) →L[ℝ] ℝ) (v : Fin 3 → ℝ),
      f v = (fun j => f (Pi.single j 1)) ⬝ᵥ v := fun f v => by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (Pi.single j (v j) : Fin 3 → ℝ) = v j • Pi.single j 1 := by
      rw [← Pi.single_smul, smul_eq_mul, mul_one]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  rw [← ContinuousLinearMap.comp_apply, key (r.comp A), key r, ← det_frameMatrix,
    ← det_frameMatrix, mul_comm, ← Matrix.det_mul]
  congr 1
  ext i j
  have hA : ∀ f : (Fin 3 → ℝ) →L[ℝ] ℝ, f (A (Pi.single j 1)) =
      ∑ m, f (Pi.single m 1) * LinearMap.toMatrix' A.toLinearMap m j := fun f => by
    rw [key f]
    simp [dotProduct, LinearMap.toMatrix'_apply]
  rw [Matrix.mul_apply, frameMatrix_eq, frameMatrix_eq]
  fin_cases i
  · exact hA ((ContinuousLinearMap.proj (0 : Fin 2)).comp L)
  · exact hA ((ContinuousLinearMap.proj (1 : Fin 2)).comp L)
  · exact hA r

open Ribbon (spaceCoord continuous_spaceCoord)

variable {S : Type} {c l l' : ℕ}

/-- **Colours and heights with beads** on the curves `M`, oriented by the maps `ν` onto the plane,
with no bead in `cut`. -/
structure IsBeadHeight (c : ℕ) (M : Set (SpacePoint l))
    (ν : SpacePoint l → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) (cut : SpacePoint l → Prop)
    (colour : SpacePoint l → Option S) (height : SpacePoint l → ℝ) : Prop where
  isSome_iff : ∀ x, (colour x).isSome ↔ x ∈ M
  colour_eventually : ∀ x ∈ M, ∀ᶠ y in 𝓝[M] x, colour y = colour x
  height_eq_zero : ∀ x ∉ M, height x = 0
  exists_smooth : ∃ (O : Set (SpacePoint l)) (H : SpacePoint l → ℝ), IsOpen O ∧ M ⊆ O ∧
    ContDiffOn ℝ ∞ (fun v => H (spaceRetract v)) (spaceRetract ⁻¹' O) ∧ EqOn H height M ∧
    ∀ x ∈ M, Bead.IsMiddle c (height x) → 0 < sliceDeriv H x (rowCross (ν x))
  not_cut : ∀ x ∈ M, Bead.IsMiddle c (height x) → ¬ cut x

open Classical in
/-- A colour on a part of the curves. -/
def colourOn (M : Set (SpacePoint l)) (colour : SpacePoint l → Option S) (x : SpacePoint l) :
    Option S :=
  if x ∈ M then colour x else none

/-- On the part the colour is kept. -/
theorem colourOn_of_mem {M : Set (SpacePoint l)} (colour : SpacePoint l → Option S)
    {x : SpacePoint l} (hx : x ∈ M) : colourOn M colour x = colour x :=
  if_pos hx

/-- Off the part there is no colour. -/
theorem colourOn_of_notMem {M : Set (SpacePoint l)} (colour : SpacePoint l → Option S)
    {x : SpacePoint l} (hx : x ∉ M) : colourOn M colour x = none :=
  if_neg hx

/-- A colour restricted twice. -/
theorem colourOn_colourOn {M M' : Set (SpacePoint l)} (h : M' ⊆ M)
    (colour : SpacePoint l → Option S) : colourOn M' (colourOn M colour) = colourOn M' colour := by
  funext x
  by_cases hx : x ∈ M'
  · rw [colourOn_of_mem _ hx, colourOn_of_mem _ hx, colourOn_of_mem _ (h hx)]
  · rw [colourOn_of_notMem _ hx, colourOn_of_notMem _ hx]

/-- A colour restricted to the preimage of a part. -/
theorem colourOn_comp (g : SpacePoint l' → SpacePoint l) (M : Set (SpacePoint l))
    (colour : SpacePoint l → Option S) :
    colourOn (g ⁻¹' M) (colour ∘ g) = colourOn M colour ∘ g := by
  funext x
  by_cases hx : g x ∈ M
  · rw [Function.comp_apply, colourOn_of_mem _ hx]
    exact colourOn_of_mem _ hx
  · rw [Function.comp_apply, colourOn_of_notMem _ hx]
    exact colourOn_of_notMem _ hx

namespace IsBeadHeight

variable {M M' : Set (SpacePoint l)} {ν ν' : SpacePoint l → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ}
  {cut cut' : SpacePoint l → Prop} {colour : SpacePoint l → Option S}
  {height : SpacePoint l → ℝ}

/-- A colour is only on the curves. -/
theorem colour_eq_none (h : IsBeadHeight c M ν cut colour height) {x : SpacePoint l}
    (hx : x ∉ M) : colour x = none :=
  Option.not_isSome_iff_eq_none.1 fun h' => hx ((h.isSome_iff x).1 h')

/-- The colour is that of the curves. -/
theorem colourOn_self (h : IsBeadHeight c M ν cut colour height) : colourOn M colour = colour := by
  funext x
  by_cases hx : x ∈ M
  · exact colourOn_of_mem _ hx
  · rw [colourOn_of_notMem _ hx, h.colour_eq_none hx]

/-- The height is that of the curves. -/
theorem indicator_height (h : IsBeadHeight c M ν cut colour height) :
    M.indicator height = height := by
  funext x
  by_cases hx : x ∈ M
  · exact indicator_of_mem hx _
  · rw [indicator_of_notMem hx, h.height_eq_zero x hx]

/-- A part of the curves, with the same orientation and less to avoid. -/
theorem mono (h : IsBeadHeight c M ν cut colour height) (hM : M' ⊆ M)
    (hν : ∀ x ∈ M', ν' x = ν x) (hcut : ∀ x ∈ M', cut' x → cut x) :
    IsBeadHeight c M' ν' cut' (colourOn M' colour) (M'.indicator height) := by
  obtain ⟨O, H, hO, hMO, hH, he, hpos⟩ := h.exists_smooth
  refine ⟨fun x => ?_, fun x hx => ?_, fun x hx => indicator_of_notMem hx _,
    ⟨O, H, hO, hM.trans hMO, hH, fun x hx => (he (hM hx)).trans (indicator_of_mem hx _).symm,
      fun x hx hm => ?_⟩, fun x hx hm hc => ?_⟩
  · by_cases hx : x ∈ M'
    · rw [colourOn_of_mem _ hx, h.isSome_iff]
      exact iff_of_true (hM hx) hx
    · rw [colourOn_of_notMem _ hx]
      simpa using hx
  · filter_upwards [(h.colour_eventually x (hM hx)).filter_mono (nhdsWithin_mono x hM),
      self_mem_nhdsWithin] with y hy hy'
    rw [colourOn_of_mem _ hy', colourOn_of_mem _ hx, hy]
  · rw [indicator_of_mem hx] at hm
    rw [hν x hx]
    exact hpos x (hM hx) hm
  · rw [indicator_of_mem hx] at hm
    exact h.not_cut x (hM hx) hm (hcut x hx hc)

/-- Colours and heights pull back along a smooth map of space over a map of the parameters whose
derivatives in the slices preserve the orientation. -/
theorem comap (h : IsBeadHeight c M ν cut colour height) {g : SpacePoint l' → SpacePoint l}
    {τ : ExtSimplex l' → ExtSimplex l} (hg : ∀ x, (g x).2 = τ x.2)
    (hsm : ContDiff ℝ ∞ fun v => spaceCoord (g (spaceRetract v)))
    {A : SpacePoint l' → (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ}
    (hA : ∀ x, HasFDerivAt (fun y => (g (y, x.2)).1) (A x) x.1)
    (hdet : ∀ x, 0 < (LinearMap.toMatrix' (A x).toLinearMap).det)
    {ν'' : SpacePoint l' → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ}
    (hν : ∀ x, g x ∈ M → ν'' x = (ν (g x)).comp (A x))
    {cut'' : SpacePoint l' → Prop} (hcut : ∀ x, g x ∈ M → cut'' x → cut (g x)) :
    IsBeadHeight c (g ⁻¹' M) ν'' cut'' (colour ∘ g) (height ∘ g) := by
  obtain ⟨O, H, hO, hMO, hH, he, hpos⟩ := h.exists_smooth
  have hret : ∀ y : SpacePoint l', spaceRetract (spaceCoord y) = y := fun y => by
    simp [spaceRetract, retractToSimplex_val]
  have hret' : ∀ y : SpacePoint l, spaceRetract (spaceCoord y) = y := fun y => by
    simp [spaceRetract, retractToSimplex_val]
  have hc : Continuous g := by
    have := (continuous_spaceRetract l).comp
      (hsm.continuous.comp (continuous_spaceCoord l'))
    refine this.congr fun y => ?_
    simp [Function.comp_apply, hret, hret']
  refine ⟨fun x => h.isSome_iff (g x), fun x hx => ?_, fun x hx => h.height_eq_zero (g x) hx,
    ⟨g ⁻¹' O, H ∘ g, hO.preimage hc, preimage_mono hMO, ?_, fun x hx => he hx,
      fun x hx hm => ?_⟩, fun x hx hm hc => h.not_cut (g x) hx hm (hcut x hx hc)⟩
  · exact (hc.continuousWithinAt.tendsto_nhdsWithin fun y hy => hy).eventually
      (h.colour_eventually (g x) hx)
  · refine (hH.comp hsm.contDiffOn fun v hv => ?_).congr fun v _ => ?_
    · show spaceRetract (spaceCoord (g (spaceRetract v))) ∈ O
      rwa [hret']
    · simp [Function.comp_apply, hret']
  · have hd := (hasFDerivAt_slice_of_contDiffOn hO hH (hMO hx)).differentiableAt.hasFDerivAt
    have hcomp : HasFDerivAt (fun y => H (g (y, x.2))) ((sliceDeriv H (g x)).comp (A x)) x.1 := by
      have := hd.comp (f := fun y => (g (y, x.2)).1) x.1 (hA x)
      refine this.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      show H (g (y, x.2)) = H ((g (y, x.2)).1, (g x).2)
      rw [hg x, ← hg (y, x.2)]
    show 0 < fderiv ℝ (fun y => H (g (y, x.2))) x.1 (rowCross (ν'' x))
    rw [hcomp.fderiv, hν x hx, ContinuousLinearMap.comp_apply, apply_rowCross_comp]
    exact mul_pos (hdet x) (hpos (g x) hx hm)

end IsBeadHeight

end HigherFusion

end
