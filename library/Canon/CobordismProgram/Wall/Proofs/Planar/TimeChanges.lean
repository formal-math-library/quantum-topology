import Canon.CobordismProgram.Wall.Proofs.Planar.SheetReading
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Transport
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Heights of sheets after changes of the two times

Each time is changed on its own by a function with positive derivative, smooth along the line and
continuous in the parameter.  A height of a sheet with a rising wall then stays one for each grid
whose intervals go into the old ones; slopes which are positive stay positive and bounded heights
stay bounded.  Over a compact parameter space intervals of a small radius about given centres go
inside given intervals.

## Main definitions

* `CobordismProgram.Walls.Planar.timeChange T`: both times changed.

## Main results

* `CobordismProgram.Walls.Planar.timeSlope_comp_timeChange`: the slopes after a change of times.
* `CobordismProgram.Walls.Planar.IsSheetHeight.comp_timeChange`: heights stay heights.
* `CobordismProgram.Walls.Planar.eventually_timeChange_mem_Ioo`: small intervals go inside.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism Topology
open scoped ContDiff

noncomputable section

namespace CobordismProgram.Walls.Planar

variable {l : ℕ}

/-- Both times changed, the parameter kept. -/
def timeChange (T : Fin 2 → ℝ × TopologicalSimplex l → ℝ)
    (z : (Fin 2 → ℝ) × TopologicalSimplex l) : (Fin 2 → ℝ) × TopologicalSimplex l :=
  (fun i ↦ T i (z.1 i, z.2), z.2)

variable {T : Fin 2 → ℝ × TopologicalSimplex l → ℝ}

/-- The change of times is smooth along the times. -/
theorem isSmoothAlongFibres_timeChange (hT : ∀ i, IsSmoothAlongFibres (T i) univ) :
    IsSmoothAlongFibres (fun z ↦ (timeChange T z).1) univ :=
  IsSmoothAlongFibres.pi
    (f := fun i (z : (Fin 2 → ℝ) × TopologicalSimplex l) ↦ T i (z.1 i, z.2)) fun i ↦
    ((hT i).comp_right isOpen_univ
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i)).mono fun _ _ ↦ mem_univ _

/-- **The slopes after a change of times** are multiplied by the speeds. -/
theorem timeSlope_comp_timeChange (hT : ∀ i, IsSmoothAlongFibres (T i) univ)
    {F : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ}
    {U : Set ((Fin 2 → ℝ) × TopologicalSimplex l)} (hF : IsSmoothAlongFibres F U) (i : Fin 2)
    {z : (Fin 2 → ℝ) × TopologicalSimplex l} (hz : timeChange T z ∈ U) :
    timeSlope i (fun w ↦ F (timeChange T w)) z =
      deriv (fun t ↦ T i (t, z.2)) (z.1 i) * timeSlope i F (timeChange T z) := by
  have hd : ∀ j, HasDerivAt (fun t ↦ T j (t, z.2)) (deriv (fun t ↦ T j (t, z.2)) (z.1 j))
      (z.1 j) := fun j ↦
    (((hT j).hasFDerivAt (q := (z.1 j, z.2)) (mem_univ _)).differentiableAt).hasDerivAt
  have hc : HasFDerivAt (fun t : Fin 2 → ℝ ↦ (timeChange T (t, z.2)).1)
      (ContinuousLinearMap.pi fun j ↦ deriv (fun t ↦ T j (t, z.2)) (z.1 j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j) z.1 :=
    hasFDerivAt_pi.2 fun j ↦ (hd j).comp_hasFDerivAt (f := fun t : Fin 2 → ℝ ↦ t j) z.1
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt
  have hF' : HasFDerivAt (fun t ↦ F (timeChange T (t, z.2))) _ z.1 :=
    HasFDerivAt.comp (g := fun e ↦ F (e, z.2)) z.1 (hF.hasFDerivAt hz) hc
  have e : (ContinuousLinearMap.pi fun j ↦ deriv (fun t ↦ T j (t, z.2)) (z.1 j) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j) (Pi.single i 1) =
      deriv (fun t ↦ T i (t, z.2)) (z.1 i) • Pi.single i 1 := by
    funext j
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  rw [timeSlope, fibreDeriv, hF'.fderiv, ContinuousLinearMap.comp_apply, e, map_smul, smul_eq_mul,
    timeSlope]

variable {q : (Fin 2 → SimplexCategory)ᵒᵖ} {I J : IntervalGrid (fun i ↦ (q.unop i).len) l}
  {F : (Fin 2 → ℝ) × TopologicalSimplex l → ℝ}

/-- A time in an interval goes into the interval which contains the images of its ends. -/
theorem timeChange_mem_Icc (hpos : ∀ i t s, 0 < deriv (fun t ↦ T i (t, s)) t)
    (hlo : ∀ i j s, (I i).lo j s ≤ T i ((J i).lo j s, s))
    (hhi : ∀ i j s, T i ((J i).hi j s, s) ≤ (I i).hi j s) {i : Fin 2}
    {j : Fin ((q.unop i).len + 1)} {z : (Fin 2 → ℝ) × TopologicalSimplex l}
    (h : z.1 i ∈ Icc ((J i).lo j z.2) ((J i).hi j z.2)) :
    (timeChange T z).1 i ∈ Icc ((I i).lo j z.2) ((I i).hi j z.2) :=
  have hm := (strictMono_of_deriv_pos (hpos i · z.2)).monotone
  ⟨(hlo i j z.2).trans (hm h.1), (hm h.2).trans (hhi i j z.2)⟩

/-- A change of times carries the box into that of the old grid. -/
theorem mapsTo_timeChange (hpos : ∀ i t s, 0 < deriv (fun t ↦ T i (t, s)) t)
    (hlo : ∀ i j s, (I i).lo j s ≤ T i ((J i).lo j s, s))
    (hhi : ∀ i j s, T i ((J i).hi j s, s) ≤ (I i).hi j s) :
    MapsTo (timeChange T) J.box I.box := fun z hz i ↦
  have hm := strictMono_of_deriv_pos (hpos i · z.2)
  ⟨(hlo i 0 z.2).trans_lt (hm (hz i).1), (hm (hz i).2).trans_le (hhi i _ z.2)⟩

/-- **Heights stay heights after a change of times.** -/
theorem IsSheetHeight.comp_timeChange (h : IsSheetHeight I F)
    (hT : ∀ i, IsSmoothAlongFibres (T i) univ) (hpos : ∀ i t s, 0 < deriv (fun t ↦ T i (t, s)) t)
    (hlo : ∀ i j s, (I i).lo j s ≤ T i ((J i).lo j s, s))
    (hhi : ∀ i j s, T i ((J i).hi j s, s) ≤ (I i).hi j s) :
    IsSheetHeight J fun z ↦ F (timeChange T z) :=
  have hmap := mapsTo_timeChange hpos hlo hhi
  { smooth := h.smooth.comp ((isSmoothAlongFibres_timeChange hT).mono (subset_univ _))
      J.isOpen_box I.isOpen_box fun _ hz ↦ hmap hz
    rises := fun z hz h0 ↦ by
      rw [timeSlope_comp_timeChange hT h.smooth 1 (hmap hz)]
      exact mul_pos (hpos _ _ _) (h.rises _ (hmap hz) h0)
    cut₀ := fun z hz j hj ↦ h.cut₀ _ (hmap hz) j (timeChange_mem_Icc hpos hlo hhi hj)
    cut₁ := fun z hz j hj h0 ↦ by
      rw [timeSlope_comp_timeChange hT h.smooth 0 (hmap hz)]
      exact mul_ne_zero (hpos _ _ _).ne'
        (h.cut₁ _ (hmap hz) j (timeChange_mem_Icc hpos hlo hhi hj) h0) }

/-- A slope positive on the box stays positive. -/
theorem timeSlope_comp_timeChange_pos (h : IsSheetHeight I F) {i : Fin 2}
    (hF : ∀ z ∈ I.box, 0 < timeSlope i F z)
    (hT : ∀ i, IsSmoothAlongFibres (T i) univ) (hpos : ∀ i t s, 0 < deriv (fun t ↦ T i (t, s)) t)
    (hlo : ∀ i j s, (I i).lo j s ≤ T i ((J i).lo j s, s))
    (hhi : ∀ i j s, T i ((J i).hi j s, s) ≤ (I i).hi j s) :
    ∀ z ∈ J.box, 0 < timeSlope i (fun w ↦ F (timeChange T w)) z := fun z hz ↦ by
  have hmap := mapsTo_timeChange hpos hlo hhi hz
  rw [timeSlope_comp_timeChange hT h.smooth i hmap]
  exact mul_pos (hpos _ _ _) (hF _ hmap)

/-- A bounded height stays bounded. -/
theorem isBounded_comp_timeChange (hF : Bornology.IsBounded (F '' I.box))
    (hpos : ∀ i t s, 0 < deriv (fun t ↦ T i (t, s)) t)
    (hlo : ∀ i j s, (I i).lo j s ≤ T i ((J i).lo j s, s))
    (hhi : ∀ i j s, T i ((J i).hi j s, s) ≤ (I i).hi j s) :
    Bornology.IsBounded ((fun z ↦ F (timeChange T z)) '' J.box) :=
  hF.subset (by
    rw [← image_image F (timeChange T)]
    exact image_mono (mapsTo_timeChange hpos hlo hhi).image_subset)

/-- **Intervals of a small radius go inside**: over a compact space of parameters, if the image of
a centre is inside an interval, so are the images of the ends of a short interval about it. -/
theorem eventually_timeChange_mem_Ioo {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {T : ℝ × P → ℝ} (hT : Continuous T) {lo hi c : P → ℝ} (hlo : Continuous lo)
    (hhi : Continuous hi) (hc : Continuous c) (h : ∀ s, T (c s, s) ∈ Ioo (lo s) (hi s)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s,
      T (c s - r, s) ∈ Ioo (lo s) (hi s) ∧ T (c s + r, s) ∈ Ioo (lo s) (hi s) := by
  refine ((?_ : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ s ∈ (univ : Set P),
    T (c s - r, s) ∈ Ioo (lo s) (hi s) ∧ T (c s + r, s) ∈ Ioo (lo s) (hi s)).filter_mono
      nhdsWithin_le_nhds).mono fun r hr s ↦ hr s (mem_univ s)
  refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ ↦ ?_
  have hopen : IsOpen ({x | T (c x.2 - x.1, x.2) ∈ Ioo (lo x.2) (hi x.2) ∧
      T (c x.2 + x.1, x.2) ∈ Ioo (lo x.2) (hi x.2)} : Set (ℝ × P)) :=
    IsOpen.and (IsOpen.and (isOpen_lt (f := fun x : ℝ × P ↦ lo x.2) (by fun_prop) (by fun_prop))
        (isOpen_lt (g := fun x : ℝ × P ↦ hi x.2) (by fun_prop) (by fun_prop)))
      (IsOpen.and (isOpen_lt (f := fun x : ℝ × P ↦ lo x.2) (by fun_prop) (by fun_prop))
        (isOpen_lt (g := fun x : ℝ × P ↦ hi x.2) (by fun_prop) (by fun_prop)))
  exact hopen.mem_nhds ⟨by simpa using h s, by simpa using h s⟩

end CobordismProgram.Walls.Planar
