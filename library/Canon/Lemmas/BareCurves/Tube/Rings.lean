/-
Lemmas only: the two rings of the standard tube.
-/
import Canon.Lemmas.BareCurves.Tube.Basic
import Canon.Lemmas.Homfly.AnnulusStack
import Canon.Lemmas.Manifold3.FlatCrossing

/-!
# The two rings of the standard tube

The standard tube contains two thickened rings; a scaling of the plane takes each of them to the
thickened annulus.

## Main definitions

* `BareCurves.scale c`: the scaling of the plane, with the heights kept.
* `BareCurves.openRing r`: the ring between the radii `r` and `2 r`.

## Main results

* `BareCurves.isEmbeddingFamily_openRing`, `BareCurves.isEmbeddingFamily_scale_inv`: each thickened
  ring is the thickened annulus.
* `BareCurves.isEmbeddingFamily_rings`: disjoint thickened rings.
* `BareCurves.isEmbeddingFamily_tubePart`: the two thickened rings in the standard tube.
-/

open Homfly hiding thickening
open Set SkeinCount

noncomputable section

namespace BareCurves

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The scaling of the plane, with the heights kept. -/
def scale (c : ℝ) : R3 →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => !₂[c * p 0, c * p 1, p 2]
      map_add' := fun p q => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r p => by ext i; fin_cases i <;> simp [mul_left_comm] }

theorem scale_apply (c : ℝ) (p : R3) : scale c p = !₂[c * p 0, c * p 1, p 2] :=
  rfl

/-- The shadow is scaled too. -/
theorem shadow_scale (c : ℝ) (p : R3) : shadow (scale c p) = c * shadow p := by
  apply Complex.ext <;> simp [shadow, scale_apply]

/-- Inverse scalings. -/
theorem scale_scale {c d : ℝ} (h : c * d = 1) (p : R3) : scale c (scale d p) = p := by
  ext i
  fin_cases i <;> simp [scale_apply, ← mul_assoc, h]

/-- Scalings are linear, so they act on points with frames coordinate by coordinate. -/
theorem pushPoints_scale (c : ℝ) : pushPoints (scale c) = fun q =>
    (scale c q.1, scale c q.2.1, scale c q.2.2) := by
  funext q
  simp [pushPoints]

/-- Inverse scalings of sets of points with frames. -/
theorem image_pushPoints_scale {c d : ℝ} (h : c * d = 1) (A : Set (R3 × R3 × R3)) :
    pushPoints (scale c) '' (pushPoints (scale d) '' A) = A := by
  rw [← image_comp]
  refine (image_congr fun q _ => ?_).trans (image_id _)
  simp [pushPoints_scale, scale_scale h]

/-- Scalings with disjoint images embed copies of a thickened surface. -/
private theorem isEmbeddingFamily_scale {k : ℕ} {F : Fin k → Set ℂ} {F' : Set ℂ} {c : Fin k → ℝ}
    (hc : ∀ i, c i ≠ 0) (h : ∀ i, ∀ w ∈ interior (F i), c i * w ∈ interior F')
    (hd : ∀ i j, ∀ w ∈ interior (F i), ∀ w' ∈ interior (F j), c i * w = c j * w' → i = j) :
    IsEmbeddingFamily F F' fun i => scale (c i) where
  contDiffOn i := (scale (c i)).contDiff.contDiffOn
  preservesAt i p _ := by
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
    simp only [ContinuousLinearMap.fderiv]
    rw [Module.Basis.det_apply, Matrix.det_fin_three]
    simp [Module.Basis.toMatrix_apply, scale_apply, mul_self_pos, hc]
  eq_imp i j p hp q hq hpq := by
    have h1 := congrArg shadow hpq
    rw [shadow_scale, shadow_scale] at h1
    obtain rfl := hd i j _ hp _ hq h1
    refine ⟨rfl, ?_⟩
    rw [← scale_scale (inv_mul_cancel₀ (hc i)) p, hpq, scale_scale (inv_mul_cancel₀ (hc i))]
  mapsTo i p hp := by
    change shadow (scale (c i) p) ∈ interior F'
    rw [shadow_scale]
    exact h i _ hp

/-- The ring between the radii `r` and `2 r`. -/
def openRing (r : ℝ) : Set ℂ :=
  {w | ‖w‖ ∈ Ioo r (2 * r)}

theorem isOpen_openRing (r : ℝ) : IsOpen (openRing r) :=
  isOpen_Ioo.preimage continuous_norm

theorem tubeRegion_eq : tubeRegion = openRing (1 / 4) ∪ openRing 1 := by
  ext w
  norm_num [tubeRegion, openRing]

theorem disjoint_openRing {r s : ℝ} (h : 2 * r ≤ s) : Disjoint (openRing r) (openRing s) :=
  disjoint_left.2 fun _ hw hw' => (hw.2.trans_le h).not_gt hw'.1

private theorem mul_mem_openRing {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ∈ interior Annulus.region) :
    r * w ∈ openRing r := by
  rw [Annulus.mem_interior_region] at hw
  change ‖r * w‖ ∈ Ioo r (2 * r)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, mul_comm 2]
  exact ⟨lt_mul_of_one_lt_right hr hw.1, mul_lt_mul_of_pos_left hw.2 hr⟩

/-- The thickened annulus in a thickened ring. -/
theorem isEmbeddingFamily_openRing {r : ℝ} (hr : 0 < r) :
    IsEmbeddingFamily (fun _ : Fin 1 => Annulus.region) (openRing r) fun _ => scale r :=
  isEmbeddingFamily_scale (fun _ => hr.ne')
    (fun _ _ hw => (isOpen_openRing r).interior_eq.ge (mul_mem_openRing hr hw))
    fun _ _ _ _ _ _ _ => Subsingleton.elim _ _

/-- A thickened ring in the thickened annulus. -/
theorem isEmbeddingFamily_scale_inv {r : ℝ} (hr : 0 < r) :
    IsEmbeddingFamily (fun _ : Fin 1 => openRing r) Annulus.region fun _ => scale r⁻¹ :=
  isEmbeddingFamily_scale (fun _ => inv_ne_zero hr.ne') (fun _ w hw => by
    rw [(isOpen_openRing r).interior_eq] at hw
    rw [Annulus.mem_interior_region, norm_mul, Complex.norm_real, norm_inv,
      Real.norm_of_nonneg hr.le, lt_inv_mul_iff₀ hr, mul_one, inv_mul_lt_iff₀ hr, mul_comm r]
    exact hw) fun _ _ _ _ _ _ _ => Subsingleton.elim _ _

/-- **Disjoint thickened rings.** -/
theorem isEmbeddingFamily_rings {k : ℕ} {r : Fin k → ℝ} (hr : ∀ i, 0 < r i)
    (hd : ∀ i j, i < j → 2 * r i ≤ r j) {F : Set ℂ} (hF : IsOpen F) (h : ∀ i, openRing (r i) ⊆ F) :
    IsEmbeddingFamily (fun _ => Annulus.region) F fun i => scale (r i) := by
  refine isEmbeddingFamily_scale (fun i => (hr i).ne') (fun i w hw => ?_)
    fun i j w hw w' hw' h => ?_
  · rw [hF.interior_eq]
    exact h i (mul_mem_openRing (hr i) hw)
  · have h1 := mul_mem_openRing (hr i) hw
    have h2 := mul_mem_openRing (hr j) hw'
    rw [h] at h1
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (disjoint_left.1 (disjoint_openRing (hd i j hij)) h1 h2).elim
    · exact hij
    · exact (disjoint_left.1 (disjoint_openRing (hd j i hij)) h2 h1).elim

theorem tubePart_eq : tubePart = fun j => ⇑(scale (![1 / 4, 1] j)) := by
  funext j p
  fin_cases j <;> ext i <;> fin_cases i <;> simp [tubePart, scale_apply, div_eq_inv_mul]

/-- The two thickened rings in the standard tube. -/
theorem isEmbeddingFamily_tubePart :
    IsEmbeddingFamily (fun _ => Annulus.region) tubeRegion tubePart := by
  rw [tubePart_eq, tubeRegion_eq]
  exact isEmbeddingFamily_rings (by simp [Fin.forall_fin_two]) (by norm_num [Fin.forall_fin_two])
    ((isOpen_openRing _).union (isOpen_openRing _))
    (Fin.forall_fin_two.2 ⟨subset_union_left, subset_union_right⟩)

end BareCurves
