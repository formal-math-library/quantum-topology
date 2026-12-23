/-
The solid tori of the framed link associated with a graph clasper form a tubular neighbourhood
of a link.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.Clasper.FramedTubes
import Canon.Lemmas.Clasper.TubeRegluing
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Knot.TubePreserves

/-!
# The tubular neighbourhood of the framed link of a graph clasper

The framed link associated with a graph clasper is given by solid tori, the images of the
standard solid torus `Clasper.stdTube` under the star charts.  `Clasper.GraphClasper.IsSurgeryTube`
prescribes them on the closed unit disc of the disc coordinate only.  Here they are extended to
tubes in the sense of `Knot.Tube`, parametrized by all of `ℝ × ℂ`: the disc coordinate is first
compressed into the disc of radius `2` by a map `ρ` which is the identity on the unit disc.

## Main results

* `Clasper.isOpen_chartDomain`: the domains of the star charts are open.
* `Clasper.placeTube`: the solid torus at a place for an end of an edge.
* `Clasper.IsAtlas.eq_of_placeTube_eq`: the solid tori are disjoint and embedded.
* `Clasper.IsAtlas.preserves_placeTube`: they preserve orientation.
* `Clasper.GraphClasper.exists_isSurgeryTube_tube`: every graph clasper has a system of solid
  tori as in `IsSurgeryTube` which is an orientation-preserving tube around a link.
-/

open Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

/-! ### The standard model -/

/-- The box around the standard band is open. -/
theorem isOpen_stdStrip : IsOpen stdStrip := by
  have h1 : Continuous fun p : ℝ × ℂ => |p.1| := continuous_abs.comp continuous_fst
  have h2 : Continuous fun p : ℝ × ℂ => p.2.re := Complex.continuous_re.comp continuous_snd
  have h3 : Continuous fun p : ℝ × ℂ => |p.2.im| :=
    continuous_abs.comp (Complex.continuous_im.comp continuous_snd)
  exact (isOpen_lt h1 continuous_const).and ((isOpen_lt continuous_const h2).and
    ((isOpen_lt h2 continuous_const).and (isOpen_lt h3 continuous_const)))

/-- The thickened open disc of radius `3` is open. -/
theorem isOpen_thickDisc : IsOpen {p : ℝ × ℂ | |p.1| < 1 ∧ ‖p.2‖ < 3} := by
  have h1 : Continuous fun p : ℝ × ℂ => |p.1| := continuous_abs.comp continuous_fst
  have h2 : Continuous fun p : ℝ × ℂ => ‖p.2‖ := continuous_norm.comp continuous_snd
  exact (isOpen_lt h1 continuous_const).and (isOpen_lt h2 continuous_const)

/-- The domain of the star chart of a disk-leaf is open. -/
theorem isOpen_diskLeafDomain : IsOpen diskLeafDomain :=
  isOpen_thickDisc.union isOpen_stdStrip

/-- The domain of the star chart of a leaf is open. -/
theorem isOpen_leafDomain : IsOpen leafDomain := by
  have h2 : Continuous fun p : ℝ × ℂ => ‖p.2‖ := continuous_norm.comp continuous_snd
  exact isOpen_diskLeafDomain.and (isOpen_lt continuous_const h2)

/-- The directions of the slots are not zero. -/
theorem slotDir_ne_zero (k : Fin 3) : slotDir k ≠ 0 := Complex.exp_ne_zero _

/-- The rotation to a slot carries open sets to open sets. -/
theorem isOpen_slotRot_image (k : Fin 3) {S : Set (ℝ × ℂ)} (hS : IsOpen S) :
    IsOpen (slotRot k '' S) := by
  have h : slotRot k '' S = (fun p : ℝ × ℂ => (p.1, (slotDir k)⁻¹ * p.2)) ⁻¹' S := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have h1 : ((slotRot k q).1, (slotDir k)⁻¹ * (slotRot k q).2) = q := by
        refine Prod.ext rfl ?_
        simp [slotRot, slotDir_ne_zero k]
      rw [mem_preimage, h1]
      exact hq
    · intro hp
      refine ⟨(p.1, (slotDir k)⁻¹ * p.2), hp, Prod.ext rfl ?_⟩
      simp [slotRot, slotDir_ne_zero k]
  rw [h]
  exact hS.preimage (continuous_fst.prodMk (continuous_const.mul continuous_snd))

/-- The domain of the star chart of a node is open. -/
theorem isOpen_nodeDomain : IsOpen nodeDomain :=
  isOpen_thickDisc.union (isOpen_iUnion fun k => isOpen_slotRot_image k isOpen_stdStrip)

/-- The domain of the star chart of every constituent is open. -/
theorem isOpen_chartDomain {nl nd nn : ℕ} (c : Fin nl ⊕ Fin nd ⊕ Fin nn) :
    IsOpen (chartDomain c) := by
  rcases c with l | d | v
  · exact isOpen_leafDomain
  · exact isOpen_diskLeafDomain
  · exact isOpen_nodeDomain

/-- The parametrization of the standard solid torus has period `2π` in its first variable. -/
theorem stdTube_add_two_pi (t : ℝ) (w : ℂ) : stdTube (t + 2 * Real.pi, w) = stdTube (t, w) := by
  unfold stdTube
  have h1 : Real.sin (3 * (t + 2 * Real.pi)) = Real.sin (3 * t) := by
    have : 3 * (t + 2 * Real.pi) = 3 * t + (3 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.sin_add_nat_mul_two_pi]
  have h2 : Complex.exp (((t + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((t : ℂ) * Complex.I) := by
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  simp only [h1, h2]

/-- The standard solid torus depends on its first variable only through its exponential. -/
theorem stdTube_eq_of_exp_eq {s t : ℝ}
    (h : Complex.exp ((s : ℂ) * Complex.I) = Complex.exp ((t : ℂ) * Complex.I)) (w : ℂ) :
    stdTube (s, w) = stdTube (t, w) := by
  obtain ⟨k, hk⟩ := exists_int_of_exp_mul_I_eq h
  have h1 : Real.sin (3 * s) = Real.sin (3 * t) := by
    have h2 : 3 * s = 3 * t + (3 * k : ℤ) * (2 * Real.pi) := by
      push_cast
      linarith
    rw [h2, Real.sin_add_int_mul_two_pi]
  simp only [stdTube, h1, h]

/-- Both symmetries of the band map the box on which the charts overlap into itself. -/
theorem stdOverlap_stdFlip_mem (b : Bool) {q : ℝ × ℂ} (hq : q ∈ stdOverlap) :
    stdFlip b q ∈ stdOverlap := by
  obtain ⟨h1, h2, h3, h4⟩ := hq
  cases b
  · refine ⟨by simpa [stdFlip] using h1, ?_, ?_, ?_⟩
    · simp [stdFlip]; norm_num at *; linarith
    · simp [stdFlip]; norm_num at *; linarith
    · simpa [stdFlip] using h4
  · refine ⟨by simpa [stdFlip] using h1, ?_, ?_, ?_⟩
    · simp [stdFlip]; norm_num at *; linarith
    · simp [stdFlip]; norm_num at *; linarith
    · simpa [stdFlip] using h4

/-- A place for an end of an edge is determined by its constituent and its slot. -/
theorem eq_of_endConstituent_eq_of_endSlot_eq {nl nd nn : ℕ}
    {x y : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} (h1 : endConstituent x = endConstituent y)
    (h2 : endSlot x = endSlot y) : x = y := by
  rcases x with a | a | ⟨a, i⟩ <;> rcases y with b | b | ⟨b, j⟩ <;>
    simp_all [endConstituent, endSlot]

/-- A point of the standard solid torus, rotated to a slot, lies in the rotated box around the
band of a slot only if the two slots are equal. -/
theorem eq_of_slotRot_stdTube_eq_slotRot {k k' : Fin 3} {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 2)
    {q : ℝ × ℂ} (hq : q ∈ stdOverlap) (h : slotRot k (stdTube (t, w)) = slotRot k' q) :
    k = k' := by
  by_contra hne
  obtain ⟨hρ1, hρ2, -⟩ := stdTube_radius_mem hw
  obtain ⟨-, a2, a3⟩ := stdTube_coords t w
  obtain ⟨-, hq2, -, -⟩ := hq
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsc := Real.sin_sq_add_cos_sq t
  have h2 : slotDir k * (stdTube (t, w)).2 = slotDir k' * q.2 := congrArg Prod.snd h
  have hr2 : (2 + w.re / 20) ^ 2 ≤ (21 / 10) ^ 2 := by nlinarith
  have hx2 : (22 / 10 : ℝ) ^ 2 < (q.2.re + 1 / 2) ^ 2 := by nlinarith
  have hrr : (2 + w.re / 20) ^ 2 =
      ((2 + w.re / 20) * Real.cos t) ^ 2 + ((2 + w.re / 20) * Real.sin t) ^ 2 := by
    linear_combination (-(2 + w.re / 20) ^ 2) * hsc
  rcases slotDir_eq_mul_of_ne hne with hk | hk
  · rw [hk, mul_assoc] at h2
    have h4 := mul_left_cancel₀ (slotDir_ne_zero k) h2
    have hre := congrArg Complex.re h4
    have him := congrArg Complex.im h4
    rw [a2] at hre
    rw [a3] at him
    simp only [Complex.mul_re, Complex.mul_im] at hre him
    have e1 : (2 + w.re / 20) * Real.cos t = -q.2.re / 2 - Real.sqrt 3 / 2 * q.2.im - 1 := by
      linarith
    have e2 : (2 + w.re / 20) * Real.sin t = Real.sqrt 3 / 2 * q.2.re - q.2.im / 2 := by
      linarith
    have key : (2 + w.re / 20) ^ 2 =
        (q.2.re + 1 / 2) ^ 2 + (q.2.im + Real.sqrt 3 / 2) ^ 2 := by
      rw [hrr, e1, e2]
      linear_combination ((q.2.re ^ 2 + q.2.im ^ 2 - 1) / 4) * h3
    nlinarith [sq_nonneg (q.2.im + Real.sqrt 3 / 2)]
  · rw [hk, mul_assoc] at h2
    have h4 := mul_left_cancel₀ (slotDir_ne_zero k) h2
    have hre := congrArg Complex.re h4
    have him := congrArg Complex.im h4
    rw [a2] at hre
    rw [a3] at him
    simp only [Complex.mul_re, Complex.mul_im] at hre him
    have e1 : (2 + w.re / 20) * Real.cos t = -q.2.re / 2 + Real.sqrt 3 / 2 * q.2.im - 1 := by
      linarith
    have e2 : (2 + w.re / 20) * Real.sin t = -(Real.sqrt 3 / 2 * q.2.re) - q.2.im / 2 := by
      linarith
    have key : (2 + w.re / 20) ^ 2 =
        (q.2.re + 1 / 2) ^ 2 + (q.2.im - Real.sqrt 3 / 2) ^ 2 := by
      rw [hrr, e1, e2]
      linear_combination ((q.2.re ^ 2 + q.2.im ^ 2 - 1) / 4) * h3
    nlinarith [sq_nonneg (q.2.im - Real.sqrt 3 / 2)]

/-! ### The solid torus at a place -/

/-- A disc compression: a smooth injective map of the plane into the closed disc of radius `2`
which is the identity on the closed unit disc and has injective differential everywhere. -/
def IsDiscCompression (ρ : ℂ → ℂ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ (∀ w, ‖w‖ ≤ 1 → ρ w = w) ∧ (∀ w, ‖ρ w‖ ≤ 2) ∧ Function.Injective ρ ∧
    ∀ w, Function.Injective (fderiv ℝ ρ w)

/-- The radial compression `Clasper.discCompress` of the plane into the disc of radius `2` is a
disc compression. -/
theorem isDiscCompression_discCompress : IsDiscCompression discCompress :=
  ⟨contDiff_discCompress, fun _ hw => discCompress_of_norm_le_one hw, norm_discCompress_le_two,
    discCompress_injective, injective_fderiv_discCompress⟩

/-- The map `(t, w) ↦ (t, ρ w)` of `ℝ × ℂ` given by a map `ρ` of the plane. -/
def discMap (ρ : ℂ → ℂ) (p : ℝ × ℂ) : ℝ × ℂ := (p.1, ρ p.2)

/-- The map `(t, w) ↦ (t, ρ w)` of a disc compression is smooth. -/
theorem contDiff_discMap {ρ : ℂ → ℂ} (hρ : IsDiscCompression ρ) : ContDiff ℝ ∞ (discMap ρ) :=
  contDiff_fst.prodMk (hρ.1.comp contDiff_snd)

/-- The derivative of the map `(t, w) ↦ (t, ρ w)`. -/
theorem hasFDerivAt_discMap {ρ : ℂ → ℂ} (hρ : IsDiscCompression ρ) (p : ℝ × ℂ) :
    HasFDerivAt (discMap ρ) ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((fderiv ℝ ρ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) p := by
  have h1 : HasFDerivAt ρ (fderiv ℝ ρ p.2) p.2 :=
    ((hρ.1.differentiable (by simp)) p.2).hasFDerivAt
  exact hasFDerivAt_fst.prodMk (h1.comp p hasFDerivAt_snd)

/-- The derivative of the map `(t, w) ↦ (t, ρ w)` of a disc compression is bijective. -/
theorem bijective_fderiv_discMap {ρ : ℂ → ℂ} (hρ : IsDiscCompression ρ) (p : ℝ × ℂ) :
    Function.Bijective (fderiv ℝ (discMap ρ) p) := by
  rw [(hasFDerivAt_discMap hρ p).fderiv]
  have hinj : Function.Injective ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((fderiv ℝ ρ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) := by
    intro a b hab
    have hab' : ((a.1, fderiv ℝ ρ p.2 a.2) : ℝ × ℂ) = (b.1, fderiv ℝ ρ p.2 b.2) := hab
    exact Prod.ext (Prod.mk.inj hab').1 (hρ.2.2.2.2 p.2 (Prod.mk.inj hab').2)
  exact ⟨hinj, (LinearMap.injective_iff_surjective
    (f := ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      ((fderiv ℝ ρ p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))).toLinearMap)).1 hinj⟩

/-- A disc compression preserves the standard orientation of `ℝ × ℂ`. -/
theorem preservesAt_discMap {ρ : ℂ → ℂ} (hρ : IsDiscCompression ρ) (p : ℝ × ℂ) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
      (discMap ρ) p := by
  refine Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
    (fun x _ => ((contDiff_discMap hρ).contMDiff.of_le (by simp)).contMDiffAt)
    (fun x _ => ?_) (mem_univ (0 : ℝ × ℂ)) ?_ (mem_univ p)
  · rw [mfderiv_eq_fderiv]
    exact bijective_fderiv_discMap hρ x
  · refine (Manifold.Orientation.preservesAt_id _ (0 : ℝ × ℂ)).congr_of_eventuallyEq ?_
    have h1 : {q : ℝ × ℂ | ‖q.2‖ < 1} ∈ 𝓝 (0 : ℝ × ℂ) :=
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).mem_nhds (by simp)
    filter_upwards [h1] with q hq
    exact Prod.ext rfl (hρ.2.1 q.2 (le_of_lt hq)).symm

variable {M : Type*} {nl nd nn ne : ℕ} {ρ : ℂ → ℂ}

/-- The solid torus at the place `x` for an end of an edge, in the star charts `χ`: the image,
under the chart of the constituent at `x`, of the standard solid torus at the slot of `x`, the
disc coordinate being compressed by `ρ`. -/
def placeTube (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (ρ : ℂ → ℂ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (p : ℝ × ℂ) : M :=
  χ (endConstituent x) (slotRot (endSlot x) (stdTube (discMap ρ p)))

/-- On the closed unit disc the solid torus at a place is the one prescribed by the standard
solid torus. -/
theorem placeTube_of_norm_le_one (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M)
    (hρ : IsDiscCompression ρ) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ ≤ 1) :
    placeTube χ ρ x (t, w) = χ (endConstituent x) (slotRot (endSlot x) (stdTube (t, w))) := by
  rw [placeTube, discMap, hρ.2.1 w hw]

/-- The solid torus at a place has period `2π` in its first variable. -/
theorem placeTube_add_two_pi (χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M) (ρ : ℂ → ℂ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (t : ℝ) (w : ℂ) :
    placeTube χ ρ x (t + 2 * Real.pi, w) = placeTube χ ρ x (t, w) := by
  simp only [placeTube, discMap, stdTube_add_two_pi]

/-- The compressed standard solid torus at the slot of a place lies in the domain of the star
chart of the constituent at that place. -/
theorem slotRot_stdTube_discMap_mem (hρ : IsDiscCompression ρ)
    (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) (p : ℝ × ℂ) :
    slotRot (endSlot x) (stdTube (discMap ρ p)) ∈ chartDomain (endConstituent x) :=
  slotRot_stdTube_mem_chartDomain_of_norm_le_two x p.1 (hρ.2.2.1 p.2)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M} {γ : Set M}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

namespace IsAtlas

/-- The solid torus at a place is smooth. -/
theorem contMDiff_placeTube (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hρ : IsDiscCompression ρ) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    ContMDiff 𝓘(ℝ, ℝ × ℂ) I ∞ (placeTube χ ρ x) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => slotRot (endSlot x) (stdTube (discMap ρ p)) :=
    (contDiff_slotRot _).comp (contDiff_stdTube.comp (contDiff_discMap hρ))
  exact (h.1 (endConstituent x)).comp_contMDiff h1.contMDiff
    fun p => slotRot_stdTube_discMap_mem hρ x p

/-- The solid torus at a place preserves orientation. -/
theorem preserves_placeTube (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hρ : IsDiscCompression ρ) (x : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex).Preserves
      o (placeTube χ ρ x) := by
  intro p
  have hmem := slotRot_stdTube_discMap_mem hρ x p
  have hre : -40 < (discMap ρ p).2.re := by
    have h1 : |(ρ p.2).re| ≤ 2 := (Complex.abs_re_le_norm _).trans (hρ.2.2.1 p.2)
    have h2 := (abs_le.1 h1).1
    change -40 < (ρ p.2).re
    linarith
  have d1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (discMap ρ) p :=
    (contDiff_discMap hρ).contMDiff.mdifferentiableAt (by simp)
  have d2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) stdTube (discMap ρ p) :=
    contDiff_stdTube.contMDiff.mdifferentiableAt (by simp)
  have d3 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (slotRot (endSlot x))
      (stdTube (discMap ρ p)) :=
    (contDiff_slotRot _).contMDiff.mdifferentiableAt (by simp)
  have d4 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I (χ (endConstituent x))
      (slotRot (endSlot x) (stdTube (discMap ρ p))) :=
    ((h.1 (endConstituent x)).contMDiffAt
      ((isOpen_chartDomain _).mem_nhds hmem)).mdifferentiableAt (by simp)
  have p2 := Manifold.Orientation.PreservesAt.comp (preservesAt_stdTube hre)
    (preservesAt_discMap hρ p) d2 d1
  have p3 := Manifold.Orientation.PreservesAt.comp (preservesAt_slotRot (endSlot x) _) p2 d3
    (d2.comp p d1)
  exact Manifold.Orientation.PreservesAt.comp (h.2.1 _ _ hmem).2 p3 d4 (d3.comp p (d2.comp p d1))

/-- The solid tori at the places are disjoint and embedded: two of their points agree only if
the places agree, the disc coordinates agree and the circle coordinates differ by a multiple of
`2π`. -/
theorem eq_of_placeTube_eq (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hρ : IsDiscCompression ρ) {x x' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3} {s t : ℝ} {w w' : ℂ}
    (heq : placeTube χ ρ x (s, w) = placeTube χ ρ x' (t, w')) :
    x = x' ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hw := hρ.2.2.1 w
  have hw' := hρ.2.2.1 w'
  have hm := slotRot_stdTube_discMap_mem hρ x (s, w)
  have hm' := slotRot_stdTube_discMap_mem hρ x' (t, w')
  rcases (h.2.2.2.2.2.2.1 _ _ _ _ hm hm').1 heq with
    ⟨hc, hp⟩ | ⟨x₁, y₁, -, -, -, -, q, hq, hp, hp'⟩
  · have hslot : endSlot x = endSlot x' := by
      by_contra hne
      exact slotRot_stdTube_ne_of_ne hne s t hw hw' hp
    have hx : x = x' := eq_of_endConstituent_eq_of_endSlot_eq hc hslot
    subst hx
    have h1 : stdTube (s, ρ w) = stdTube (t, ρ w') := slotRot_injective _ hp
    have hre : ∀ z : ℂ, ‖z‖ ≤ 2 → -40 < z.re := fun z hz => by
      have h2 := (abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).1
      linarith
    obtain ⟨h2, m, hm⟩ := exists_int_of_stdTube_eq (hre _ hw) (hre _ hw') h1
    refine ⟨rfl, hρ.2.2.2.1 h2, -m, ?_⟩
    push_cast
    linarith
  · exfalso
    have hq' := stdOverlap_stdFlip_mem (twist (ends x₁).1) hq
    have e1 : endSlot x = endSlot x₁ := eq_of_slotRot_stdTube_eq_slotRot hw hq hp
    have e2 : endSlot x' = endSlot y₁ := eq_of_slotRot_stdTube_eq_slotRot hw' hq' hp'
    rw [← e1] at hp
    rw [← e2] at hp'
    have h1 : stdTube (s, ρ w) = q := slotRot_injective _ hp
    have h2 : stdTube (t, ρ w') = stdFlip (twist (ends x₁).1) q := slotRot_injective _ hp'
    rw [← h1] at h2
    exact stdTube_ne_stdFlip_stdTube _ t s hw' hw h2

end IsAtlas

/-- The solid tori of the framed link of a graph clasper are framed solid tori in the sense of
`Clasper.IsFramedTubes`: finitely many, smooth on the solid tori `‖w‖ ≤ 1`, orientation
preserving, embedded up to the period of the angle, and disjoint. -/
theorem GraphClasper.IsSurgeryTube.isFramedTubes {G : GraphClasper o γ} {N : Set M}
    {κ : Fin G.numEdges × Bool → ℝ × ℂ → M} (h : G.IsSurgeryTube N κ) : IsFramedTubes o κ := by
  obtain ⟨ends, twist, χ, hχ, -, hκ⟩ := h
  have hρ := isDiscCompression_discCompress
  have hκ' : ∀ (y : Fin G.numEdges × Bool) (q : ℝ × ℂ),
      q ∈ (univ : Set ℝ) ×ˢ Metric.closedBall (0 : ℂ) 1 →
      κ y q = placeTube χ discCompress (ends.symm y) q := by
    intro y q hq
    have hw : ‖q.2‖ ≤ 1 := mem_closedBall_zero_iff.1 hq.2
    have h1 := hκ (ends.symm y) q.1 q.2 hw
    rw [Equiv.apply_symm_apply] at h1
    exact h1.trans (placeTube_of_norm_le_one χ hρ _ q.1 hw).symm
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : ℂ) 1) :=
    isOpen_univ.prod Metric.isOpen_ball
  refine ⟨inferInstance, fun y => ?_, fun y q hq => ?_, fun y y' q hq q' hq' => ?_⟩
  · exact (hχ.contMDiff_placeTube hρ (ends.symm y)).contMDiffOn.congr fun q hq => hκ' y q hq
  · refine (hχ.preserves_placeTube hρ (ends.symm y) q).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hq] with q' hq'
    exact (hκ' y q' ⟨mem_univ _, Metric.ball_subset_closedBall hq'.2⟩).symm
  · rw [hκ' y q hq, hκ' y' q' hq']
    constructor
    · intro heq
      obtain ⟨h1, h2, k, hk⟩ := hχ.eq_of_placeTube_eq hρ (s := q.1) (t := q'.1) (w := q.2)
        (w' := q'.2) heq
      exact ⟨ends.symm.injective h1, h2, exp_mul_I_eq_of_sub_eq hk⟩
    · rintro ⟨rfl, h2, h3⟩
      have h4 : stdTube (discMap discCompress q) = stdTube (discMap discCompress q') := by
        have h5 : discMap discCompress q = (q.1, discCompress q'.2) := by
          rw [discMap, h2]
        rw [h5]
        exact stdTube_eq_of_exp_eq h3 _
      simp only [placeTube, h4]

/-- A map is a surgery map of a graph clasper as soon as, for some system of solid tori of the
clasper, it is the identity outside a compact subset of their neighbourhood and, with some new
solid tori, presents the manifold as itself reglued along the solid tori: the solid tori of a
clasper are framed solid tori. -/
theorem GraphClasper.IsSurgeryMap.of_isTubeRegluing {G : GraphClasper o γ} {N : Set M}
    {κ ν : Fin G.numEdges × Bool → ℝ × ℂ → M} {f : M → M} (hκ : G.IsSurgeryTube N κ)
    (h : (∃ K, IsCompact K ∧ K ⊆ N ∧ ∀ p, p ∉ K → f p = p) ∧ IsTubeRegluing o κ o f ν) :
    G.IsSurgeryMap f :=
  ⟨N, κ, ν, hκ, h.1, hκ.isFramedTubes, h.2⟩

end General

section Three

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {γ : Set M}
  {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M} {node : Fin nn → Set M}
  {edge : Fin ne → Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {twist : Fin ne → Bool} {χ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

namespace IsAtlas

/-- The solid tori at the places of an atlas of star charts, for a disc compression, form a
tube around a link, the link of their cores, and preserve orientation. -/
theorem exists_tube [T2Space M] (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (hρ : IsDiscCompression ρ) :
    ∃ (c : ℕ) (e : Fin c ≃ Fin ne × Bool) (L : Knot.Link (𝓡 3) M c) (T : Knot.Tube L),
      (∀ j, T j = placeTube χ ρ (ends.symm (e j))) ∧
        ∀ j, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
          Manifold3.stdOrientationRealComplex).Preserves o (T j) := by
  let e : Fin (ne * 2) ≃ Fin ne × Bool :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finTwoEquiv)
  let g : Fin (ne * 2) → ℝ × ℂ → M := fun j => placeTube χ ρ (ends.symm (e j))
  have hs : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (g j) := by
    intro j
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h.contMDiff_placeTube hρ _
  have hper : ∀ j t w, g j (t + 2 * Real.pi, w) = g j (t, w) := fun j t w =>
    placeTube_add_two_pi χ ρ _ t w
  have hinj : ∀ j x, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (g j) x) := by
    intro j x
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt
      (h.preserves_placeTube hρ _ x)).1
  have heq : ∀ i j t t' w w', g i (t, w) = g j (t', w') →
      i = j ∧ w = w' ∧ ∃ k : ℤ, t - t' = k * (2 * Real.pi) := by
    intro i j t t' w w' hij
    obtain ⟨h1, h2, h3⟩ := h.eq_of_placeTube_eq hρ hij
    exact ⟨e.injective (ends.symm.injective h1), h2, h3⟩
  exact ⟨ne * 2, e, _, Manifold3.SurgeryData.coreTube g hs hper hinj heq, fun j => rfl,
    fun j => h.preserves_placeTube hρ _⟩

end IsAtlas

namespace GraphClasper

/-- Given a disc compression, every graph clasper has a system of solid tori around its framed
link, as in `IsSurgeryTube`, which is a tube around a link, the link of its cores, and preserves
orientation. -/
theorem exists_isSurgeryTube_tube_of_isDiscCompression [T2Space M] (hρ : IsDiscCompression ρ)
    (G : GraphClasper o γ) :
    ∃ (U : Set M) (κ : Fin G.numEdges × Bool → ℝ × ℂ → M), G.IsSurgeryTube U κ ∧
      ∃ (c : ℕ) (e : Fin c ≃ Fin G.numEdges × Bool) (L : Knot.Link (𝓡 3) M c)
        (T : Knot.Tube L), (∀ j, T j = κ (e j)) ∧
          ∀ j, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
            Manifold3.stdOrientationRealComplex).Preserves o (T j) := by
  obtain ⟨ends, twist, χ, hχ⟩ := G.exists_atlas'
  obtain ⟨c, e, L, T, hT, hTo⟩ := hχ.exists_tube hρ
  refine ⟨⋃ c, χ c '' chartDomain c, fun y => placeTube χ ρ (ends.symm y),
    ⟨ends, twist, χ, hχ, rfl, fun x t w hw => ?_⟩, c, e, L, T, hT, hTo⟩
  change placeTube χ ρ (ends.symm (ends x)) (t, w) = _
  rw [Equiv.symm_apply_apply]
  exact placeTube_of_norm_le_one χ hρ x t hw

/-- Every graph clasper in an oriented 3-manifold has a system of solid tori around its framed
link which forms a tube of a link and preserves orientation: the solid tori of
`Clasper.placeTube` for the radial compression `Clasper.discCompress`. -/
theorem exists_isSurgeryTube_tube [T2Space M] (G : GraphClasper o γ) :
    ∃ (U : Set M) (κ : Fin G.numEdges × Bool → ℝ × ℂ → M), G.IsSurgeryTube U κ ∧
      ∃ (c : ℕ) (e : Fin c ≃ Fin G.numEdges × Bool) (L : Knot.Link (𝓡 3) M c)
        (T : Knot.Tube L), (∀ j, T j = κ (e j)) ∧
          ∀ j, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
            Manifold3.stdOrientationRealComplex).Preserves o (T j) :=
  exists_isSurgeryTube_tube_of_isDiscCompression isDiscCompression_discCompress G

end GraphClasper

end Three

end Clasper
