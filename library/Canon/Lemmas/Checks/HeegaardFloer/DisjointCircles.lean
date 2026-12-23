/-
With several basepoints the hat Heegaard Floer homology needs an admissible diagram.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.INV.GenusZero
import Canon.Lemmas.FloerAnalysis.INV.SurfaceReduction
import Canon.Lemmas.FloerAnalysis.INV.TorusHomology
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Canon.Lemmas.HeegaardFloer.GenericPathIntersection
import Canon.Lemmas.HeegaardFloer.SphereCircles
import Canon.Lemmas.HeegaardFloer.SphereDiagram
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Lemmas.Manifold3.SphereHandleslide
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# A diagram of the 3-sphere without generators

On the equatorial sphere of the 3-sphere take a lower circle and an upper circle that are disjoint,
with a basepoint in each of the two discs that they bound away from each other.  This is a pointed
Heegaard diagram of genus zero with two basepoints, and it is not admissible.  It has no generator,
so its hat homology vanishes.  Hence the formula of Ozsváth and Szabó for the hat homology of a
diagram with `k` basepoints, the tensor product with the homology of the torus of dimension
`k - 1`, fails for diagrams of the 3-sphere that are not admissible.

## Main results

* `Checks.DisjointCircles.isComplexHeegaardDiagram`: the diagram, with the Riemann sphere.
* `Checks.DisjointCircles.not_isAdmissibleDiagram`: it is not admissible.
* `Checks.DisjointCircles.subsingleton_hatFloerHomology`: the homology of disjoint families of
  curves vanishes.
* `Checks.DisjointCircles.not_exists_linearEquiv_tensor`: the formula fails.
-/

open Set Metric Topology HeegaardFloer Manifold3 Manifold3.SphereSlide Manifold3.UnknotDiagram
open scoped Manifold ContDiff TensorProduct DirectSum

noncomputable section

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace
  Canon.Models.RiemannSphereOnePoint.sphere_isManifold

namespace Checks.DisjointCircles

/-! ### Smooth round circles -/

/-- The stereographic projection of `ℝ⁴` onto the plane, from the pole of the sphere `x₁ = 0`. -/
private def proj (e : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  (((e 0 : ℝ) : ℂ) + ((e 2 : ℝ) : ℂ) * Complex.I) / ((1 - e 3 : ℝ) : ℂ)

/-- The denominator of the projection at a point of the sphere. -/
private theorem one_sub_height (ζ : ℂ) :
    1 - 1 * (‖ζ‖ ^ 2 - 1) / (1 + ‖ζ‖ ^ 2) = 2 / (1 + ‖ζ‖ ^ 2) := by
  have h := one_add_sq_pos ζ
  field_simp
  ring

/-- The projection is a left inverse of the stereographic parametrisation. -/
private theorem proj_stereoVec (ζ : ℂ) : proj (stereoVec 1 ζ) = ζ := by
  have h := one_add_sq_pos ζ
  have h0 : (2 : ℝ) / (1 + ‖ζ‖ ^ 2) ≠ 0 := by positivity
  change (((2 * ζ.re / (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ) + ((2 * ζ.im / (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ) * Complex.I) /
    ((1 - 1 * (‖ζ‖ ^ 2 - 1) / (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ) = ζ
  rw [one_sub_height, div_eq_iff (Complex.ofReal_ne_zero.2 h0)]
  refine Eq.trans ?_ (congrArg (· * ((2 / (1 + ‖ζ‖ ^ 2) : ℝ) : ℂ)) (Complex.re_add_im ζ))
  push_cast
  ring

/-- The stereographic parametrisation of the sphere `x₁ = 0` is smooth with injective
derivative. -/
theorem contMDiff_and_injective_mfderiv_stereo : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ stereo ∧
    ∀ ζ, Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) stereo ζ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hG : ContDiff ℝ ∞ (stereoVec 1) := by
    have hN : ContDiff ℝ ∞ fun ζ : ℂ => 1 + ‖ζ‖ ^ 2 := contDiff_const.add (contDiff_norm_sq ℝ)
    have h0 : ∀ ζ : ℂ, 1 + ‖ζ‖ ^ 2 ≠ 0 := fun ζ => (one_add_sq_pos ζ).ne'
    exact SmoothEmbedding.contDiff_vec4
      ((contDiff_const.mul Complex.reCLM.contDiff).div hN h0) contDiff_const
      ((contDiff_const.mul Complex.imCLM.contDiff).div hN h0)
      ((contDiff_const.mul ((contDiff_norm_sq ℝ).sub contDiff_const)).div hN h0)
  refine SmoothEmbedding.contMDiff_and_injective_mfderiv continuous_stereo
    (fun _ => stereoVec 1) (fun _ => proj) (fun _ => hG.contDiffAt)
    (fun _ => Filter.Eventually.of_forall fun _ => rfl) (fun ζ => ?_)
    fun _ => Filter.Eventually.of_forall proj_stereoVec
  have h3 : 1 - (stereo ζ : EuclideanSpace ℝ (Fin 4)) 3 ≠ 0 := by
    have h := one_add_sq_pos ζ
    rw [stereo_three, one_sub_height]
    positivity
  have hc := SmoothEmbedding.differentiable_coord
  have hd : Differentiable ℝ fun e : EuclideanSpace ℝ (Fin 4) => ((1 - e 3 : ℝ) : ℂ) :=
    Complex.ofRealCLM.differentiable.comp ((differentiable_const (1 : ℝ)).sub (hc 3))
  have key : DifferentiableAt ℝ (fun e : EuclideanSpace ℝ (Fin 4) =>
      (((e 0 : ℝ) : ℂ) + ((e 2 : ℝ) : ℂ) * Complex.I) * ((1 - e 3 : ℝ) : ℂ)⁻¹) (stereo ζ) :=
    (SmoothEmbedding.differentiable_ofReal_add_ofReal_mul_I (hc 0) (hc 2)).differentiableAt.mul
      (hd.differentiableAt.inv (Complex.ofReal_ne_zero.2 h3))
  exact key

/-- A round circle of the sphere `x₁ = 0` is smoothly embedded in the 3-sphere. -/
theorem isSmoothEmbedding_circ (c : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (circ c ρ) := by
  refine SmoothEmbedding.isSmoothEmbedding_comp_circle (a := fun u : Circle => (c + ρ * u : ℂ))
    contMDiff_and_injective_mfderiv_stereo.1 contMDiff_and_injective_mfderiv_stereo.2
    (fun _ => rfl) (isEmbedding_circ c hρ).injective ?_ fun s => ?_
  · refine ContDiff.contMDiff (contDiff_const.add (contDiff_const.mul ?_))
    simp only [Circle.coe_exp]
    exact (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  · have h1 : HasDerivAt (fun θ : ℝ => Complex.exp ((θ : ℂ) * Complex.I))
        (Complex.exp (((0 : ℝ) : ℂ) * Complex.I) * (1 * Complex.I)) 0 :=
      HasDerivAt.cexp (HasDerivAt.mul_const (HasDerivAt.ofReal_comp (hasDerivAt_id 0)) Complex.I)
    have h2 : deriv (fun θ : ℝ => chartAt ℂ (c + ρ * s : ℂ)
        (c + ρ * ((s * Circle.exp θ : Circle) : ℂ) : ℂ)) 0 = _ :=
      (((h1.const_mul (s : ℂ)).const_mul (ρ : ℂ)).const_add (c : ℂ)).deriv
    rw [h2]
    simp [hρ, Circle.coe_ne_zero s]

/-! ### The diagram -/

/-- The two basepoints: the image of `0`, and the pole. -/
def points : Fin 2 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ![stereo 0, pole]

/-- The points of the sphere inside a circle about `0`. -/
theorem inside_eq {r : ℝ} (hr : 0 < r) :
    (lower ∩ upper) ∩ {y | side 0 r y < 0} = stereo '' {ζ : ℂ | ‖ζ - (0 : ℝ)‖ < r} := by
  ext y
  constructor
  · rintro ⟨hy, hy'⟩
    rcases eq_or_ne y pole with rfl | hp
    · rw [mem_ofPred_eq, side_pole] at hy'
      norm_num at hy'
    · obtain ⟨ζ, rfl⟩ := exists_stereo_eq hy hp
      exact ⟨ζ, (side_stereo_neg_iff 0 hr.le ζ).1 hy', rfl⟩
  · rintro ⟨ζ, hζ, rfl⟩
    exact ⟨stereo_mem ζ, (side_stereo_neg_iff 0 hr.le ζ).2 hζ⟩

/-- The points of the sphere outside a circle about `0`. -/
theorem outside_eq {r : ℝ} (hr : 0 < r) :
    (lower ∩ upper) ∩ {y | 0 < side 0 r y} =
      insert pole (stereo '' {ζ : ℂ | r < ‖ζ - (0 : ℝ)‖}) := by
  ext y
  constructor
  · rintro ⟨hy, hy'⟩
    rcases eq_or_ne y pole with rfl | hp
    · exact Or.inl rfl
    · obtain ⟨ζ, rfl⟩ := exists_stereo_eq hy hp
      exact Or.inr ⟨ζ, (side_stereo_pos_iff 0 hr.le ζ).1 hy', rfl⟩
  · rintro (rfl | ⟨ζ, hζ, rfl⟩)
    · refine ⟨stereoN_mem 0, ?_⟩
      rw [mem_ofPred_eq, side_pole]
      norm_num
    · exact ⟨stereo_mem ζ, (side_stereo_pos_iff 0 hr.le ζ).2 hζ⟩

/-- A circle about `0` is the zero set of its side function on the sphere. -/
theorem mem_range_circ_iff {r : ℝ} (hr : 0 < r) {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hy : y ∈ lower ∩ upper) : y ∈ range (circ 0 r) ↔ side 0 r y = 0 := by
  rcases eq_or_ne y pole with rfl | hp
  · rw [side_pole]
    exact iff_of_false (pole_notMem_range_circ 0 r) two_ne_zero
  · obtain ⟨ζ, rfl⟩ := exists_stereo_eq hy hp
    rw [stereo_mem_range_circ hr]
    have h1 := side_stereo_neg_iff 0 hr.le ζ
    have h2 := side_stereo_pos_iff 0 hr.le ζ
    constructor
    · intro h
      rw [h] at h1 h2
      exact le_antisymm (not_lt.1 fun h' => lt_irrefl r (h2.1 h'))
        (not_lt.1 fun h' => lt_irrefl r (h1.1 h'))
    · intro h
      rw [h] at h1 h2
      exact le_antisymm (not_lt.1 fun h' => lt_irrefl 0 (h2.2 h'))
        (not_lt.1 fun h' => lt_irrefl 0 (h1.2 h'))

/-- Off a circle about `0` each component of the sphere holds one of the two basepoints. -/
theorem existsUnique_points {r : ℝ} (hr : 0 < r) :
    (∀ i, points i ∈ (lower ∩ upper) \ circleSet fun _ : Fin 1 => circ 0 r) ∧
      ∀ x ∈ (lower ∩ upper) \ circleSet fun _ : Fin 1 => circ 0 r, ∃! i, points i ∈
        connectedComponentIn ((lower ∩ upper) \ circleSet fun _ : Fin 1 => circ 0 r) x := by
  have hc : (circleSet fun _ : Fin 1 => circ 0 r) = range (circ 0 r) := iUnion_const _
  have hF : ∀ y ∈ lower ∩ upper,
      y ∈ (circleSet fun _ : Fin 1 => circ 0 r) ↔ side 0 r y = 0 := fun y hy => by
    rw [hc]
    exact mem_range_circ_iff hr hy
  set F := (lower ∩ upper) \ circleSet fun _ : Fin 1 => circ 0 r with hFdef
  have hin : F ∩ {y | side 0 r y < 0} = stereo '' {ζ : ℂ | ‖ζ - (0 : ℝ)‖ < r} := by
    rw [← inside_eq hr]
    ext y
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, fun h' => (h.2 : _ < _).ne ((hF y h.1).1 h')⟩, h.2⟩⟩
  have hout : F ∩ {y | 0 < side 0 r y} = insert pole (stereo '' {ζ : ℂ | r < ‖ζ - (0 : ℝ)‖}) := by
    rw [← outside_eq hr]
    ext y
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, fun h' => (h.2 : _ < _).ne' ((hF y h.1).1 h')⟩, h.2⟩⟩
  have h0 : points 0 ∈ F ∩ {y | side 0 r y < 0} := by
    rw [hin]
    exact ⟨0, by simpa using hr, rfl⟩
  have h1 : points 1 ∈ F ∩ {y | 0 < side 0 r y} := by
    rw [hout]
    exact Or.inl rfl
  refine ⟨Fin.forall_fin_two.2 ⟨h0.1, h1.1⟩, existsUnique_mem_connectedComponentIn
    ![{y | side 0 r y < 0}, {y | 0 < side 0 r y}]
    ![F ∩ {y | side 0 r y < 0}, F ∩ {y | 0 < side 0 r y}] (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    ?_ ?_ (Fin.forall_fin_two.2 ⟨?_, ?_⟩) (Fin.forall_fin_two.2 ⟨subset_rfl, subset_rfl⟩)
    (Fin.forall_fin_two.2 ⟨inter_subset_left, inter_subset_left⟩)
    (Fin.forall_fin_two.2 ⟨h0, h1⟩) (Fin.forall_fin_two.2 ⟨h0.2, h1.2⟩)⟩
  · exact isOpen_lt (continuous_side 0 r) continuous_const
  · exact isOpen_lt continuous_const (continuous_side 0 r)
  · intro i j hij
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact eq_empty_of_forall_notMem fun y hy =>
      lt_asymm (show side 0 r y < 0 from hy.2.1) (show 0 < side 0 r y from hy.2.2)
  · intro y hy
    rcases lt_trichotomy (side 0 r y) 0 with h | h | h
    · exact mem_iUnion.2 ⟨0, h⟩
    · exact absurd ((hF y hy.1).2 h) hy.2
    · exact mem_iUnion.2 ⟨1, h⟩
  · change IsPreconnected (F ∩ {y | side 0 r y < 0})
    rw [hin]
    exact (isPreconnected_norm_sub_lt 0 r).image _ continuous_stereo.continuousOn
  · change IsPreconnected (F ∩ {y | 0 < side 0 r y})
    rw [hout]
    refine isPreconnected_insert_pole ?_ hr fun ξ hξ => by simpa using hξ
    simpa using isPreconnected_norm_mem (s := Ioi r) isPreconnected_Ioi fun t ht => (hr.trans ht).le

/-- The two circles of different radii about `0` are disjoint. -/
theorem disjoint_circ {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    Disjoint (range (circ 0 r)) (range (circ 0 s)) :=
  disjoint_range_circ hr hs fun _ h h' => hrs (h.symm.trans h')

/-- **The diagram.** On the hemispheres of the 3-sphere, with the Riemann sphere embedded onto the
equatorial sphere, the lower circle of radius `r` and the upper circle of radius `s` about `0`,
with the basepoints `0` and the pole, form a Heegaard diagram of genus zero with a complex
structure. -/
theorem isComplexHeegaardDiagram {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 0 2 lower upper
      (fun _ => circ 0 r) (fun _ => circ 0 s) points SphereDiagram.embed := by
  have hd := disjoint_circ hr hs hrs
  have hsub : Subsingleton (Fin (0 + 2 - 1)) := inferInstanceAs (Subsingleton (Fin 1))
  refine ⟨⟨isHeegaardSplitting, fun _ => isEmbedding_circ 0 hr.ne',
    fun _ => isEmbedding_circ 0 hs.ne', fun _ => range_circ_subset 0 r,
    fun _ => range_circ_subset 0 s, fun i j hij => absurd (Subsingleton.elim i j) hij,
    fun i j hij => absurd (Subsingleton.elim i j) hij, fun _ => exists_disc_lower 0 hr.ne',
    fun _ => exists_disc_upper 0 hs.ne', ?_, two_pos, ?_,
    fun i => ⟨((existsUnique_points hr).1 i).1, fun h => h.elim ((existsUnique_points hr).1 i).2
      ((existsUnique_points hs).1 i).2⟩, (existsUnique_points hr).2, (existsUnique_points hs).2⟩,
    (SphereDiagram.isComplexHeegaardDiagram (fun i => i.elim0) fun i => i.elim0).complexStructure,
    fun _ => isSmoothEmbedding_circ 0 hr.ne', fun _ => isSmoothEmbedding_circ 0 hs.ne',
    fun _ _ u v h => absurd ⟨v, h.symm⟩ (disjoint_left.1 hd ⟨u, rfl⟩)⟩
  · rintro p ⟨hp, hp'⟩
    obtain ⟨-, u, rfl⟩ := mem_circleSet.1 hp
    obtain ⟨-, hv⟩ := mem_circleSet.1 hp'
    exact absurd hv (disjoint_left.1 hd ⟨u, rfl⟩)
  · exact Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => absurd h
      (stereo_ne_pole 0)⟩, Fin.forall_fin_two.2 ⟨fun h => absurd h.symm (stereo_ne_pole 0),
        fun _ => rfl⟩⟩

/-- The diagram is not admissible: the annulus between the circles holds no basepoint. -/
theorem not_isAdmissibleDiagram {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    ¬ IsAdmissibleDiagram (lower ∩ upper) (fun _ : Fin (0 + 2 - 1) => circ 0 r)
      (fun _ => circ 0 s) (range points) := by
  intro h
  have hc : ∀ ρ : ℝ, (circleSet fun _ : Fin (0 + 2 - 1) => circ 0 ρ) = range (circ 0 ρ) :=
    fun ρ => iUnion_const (ι := Fin 1) _
  set m := min r s with hm
  set n := max r s with hn
  have hmn : m < n := min_lt_max.2 hrs
  have hm0 : 0 < m := lt_min hr hs
  have hn0 : 0 < n := hm0.trans hmn
  have hu : (circleSet fun _ : Fin (0 + 2 - 1) => circ 0 r) ∪
      (circleSet fun _ : Fin (0 + 2 - 1) => circ 0 s) = range (circ 0 m) ∪ range (circ 0 n) := by
    rw [hc, hc]
    rcases le_total r s with h' | h'
    · rw [hm, hn, min_eq_left h', max_eq_right h']
    · rw [hm, hn, min_eq_right h', max_eq_left h', union_comm]
  have hv : ‖(((m + n) / 2 : ℝ) : ℂ) - (0 : ℝ)‖ = (m + n) / 2 := by
    rw [Complex.ofReal_zero, sub_zero, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hy : stereo ((m + n) / 2 : ℝ) ∈
      (lower ∩ upper) \ (range (circ 0 m) ∪ range (circ 0 n)) := by
    refine ⟨stereo_mem _, ?_⟩
    rintro (h' | h') <;> rw [stereo_mem_range_circ ‹_›, hv] at h' <;> linarith
  have key := h.not_disjoint_of_inter_eq_empty (by
    rw [hc, hc]
    exact (disjoint_circ hr hs hrs).inter_eq) (hu ▸ hy)
  rw [hu] at key
  have hC := mem_connectedComponentIn hy
  have hne : ∀ ρ, 0 < ρ → range (circ 0 ρ) ⊆ range (circ 0 m) ∪ range (circ 0 n) →
      ∀ z ∈ connectedComponentIn ((lower ∩ upper) \ (range (circ 0 m) ∪ range (circ 0 n)))
        (stereo ((m + n) / 2 : ℝ)), side 0 ρ z ≠ 0 := fun ρ hρ hsub z hz h0 => by
    obtain ⟨hz1, hz2⟩ := connectedComponentIn_subset _ _ hz
    exact hz2 (hsub ((mem_range_circ_iff hρ hz1).2 h0))
  refine key (disjoint_right.2 ?_)
  rintro _ ⟨i, rfl⟩ hi
  revert i
  refine Fin.forall_fin_two.2 ⟨fun hi => ?_, fun hi => ?_⟩
  · have h1 := pos_of_isPreconnected_of_ne_zero isPreconnected_connectedComponentIn
      (continuous_side 0 m).continuousOn (hne m hm0 subset_union_left) hC hi
      ((side_stereo_pos_iff 0 hm0.le _).2 (by rw [hv]; linarith))
    have h2 := (side_stereo_pos_iff 0 hm0.le 0).1 h1
    simp only [Complex.ofReal_zero, sub_zero, norm_zero] at h2
    exact lt_asymm h2 hm0
  · have h1 := pos_of_isPreconnected_of_ne_zero isPreconnected_connectedComponentIn
      (continuous_side 0 n).neg.continuousOn
      (fun z hz => neg_ne_zero.2 (hne n hn0 subset_union_right z hz)) hC hi
      (neg_pos.2 ((side_stereo_neg_iff 0 hn0.le _).2 (by rw [hv]; linarith)))
    have h2 : 0 < -side 0 n pole := h1
    rw [side_pole] at h2
    norm_num at h2

/-! ### No generators -/

/-- Disjoint families of curves have disjoint tori, so their hat homology vanishes. -/
theorem subsingleton_hatFloerHomology {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d k : ℕ} (hd : 0 < d) {a b : Fin d → Set S}
    (hab : ∀ i j, Disjoint (a i) (b j)) (w : Fin k → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    Subsingleton (hatFloerHomology a b w J) := by
  have hE : IsEmpty ↥(torus.model SymmetricProductSpace.mk a ∩
      torus.model SymmetricProductSpace.mk b) := by
    refine ⟨?_⟩
    rintro ⟨_, ⟨p, hp, rfl⟩, p', hp', h⟩
    obtain ⟨σ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
    exact disjoint_left.1 (hab ⟨0, hd⟩ (σ ⟨0, hd⟩)) (hp _) (hp' _)
  exact (Submodule.mkQ_surjective _).subsingleton

/-- The homology of the torus of dimension `k` as a factor: `V ⊗ H_*(T^k)` is the space of
functions on `Fin k → Bool` with values in `V`. -/
theorem nonempty_tensor_linearEquiv (V : Type) [AddCommGroup V] [Module (ZMod 2) V] (k : ℕ) :
    Nonempty ((V ⊗[ZMod 2] ⨁ n : ℕ,
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
        (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (Fin k → Circle))) ≃ₗ[ZMod 2]
      ((Fin k → Bool) → V)) := by
  obtain ⟨e⟩ := FloerAnalysis.INV.nonempty_linearEquiv_torusHomology k
  exact ⟨(TensorProduct.congr (LinearEquiv.refl _ V) e).trans
    (TensorProduct.piScalarRight (ZMod 2) (ZMod 2) V (Fin k → Bool))⟩

/-- A property of generic paths for all data of a diagram holds for some path. -/
theorem exists_path {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M} {S : Type*} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {ι : S → M}
    {a b : Fin (g + k - 1) → Circle → S} (h : IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι)
    (hab : ∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u)
    {P : (ℝ → ∀ x : SymmetricProductSpace S (g + k - 1),
      TangentSpace 𝓘(ℝ, Fin (g + k - 1) → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (g + k - 1) → ℂ) x) → Prop}
    (hP : ∀ (B : Set S) (V' : Set (SymmetricProductSpace S (g + k - 1)))
      (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
      (hT : ∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B V' η J₀),
      MeetsEveryRegion (range ∘ a) (range ∘ b) B →
      Disjoint (closure V') (torus (range ∘ a) ∪ torus (range ∘ b)) →
      HoldsForGenericPath hT P) : ∃ J, P J := by
  have := FloerAnalysis.INV.compactSpace_surface h
  obtain ⟨ha, hb, hc⟩ := DiagramClasses.isCurveFamily_and_crosses h hab
  obtain ⟨B, V', η, -, hmeet, hdisj, hJ⟩ :=
    FloerAnalysis.Diag.exists_analyticData ha hb hc finite_empty (empty_disjoint _)
  exact (hP B V' η hJ hmeet hdisj).exists_path

/-- **Admissibility is needed for several basepoints.** There is no vector space `V` such that the
hat homology of every pointed Heegaard diagram of the 3-sphere with `k` basepoints, admissible or
not, is the tensor product of `V` with the homology of the torus of dimension `k - 1`: with one
basepoint and no circles it is the field with two elements, and with two basepoints and two
disjoint circles it is zero. -/
theorem not_exists_linearEquiv_tensor :
    ¬ ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V),
      ∀ (g k : ℕ) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (α β : Fin (g + k - 1) → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (w : Fin k → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
        (ι : S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (a b : Fin (g + k - 1) → Circle → S) (w' : Fin k → S),
        IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g k H₁ H₂ α β w ι →
        (∀ i, ι (w' i) = w i) → (∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) →
        ∀ (B : Set S) (V' : Set (SymmetricProductSpace S (g + k - 1)))
          (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
            fun p : S => TangentSpace 𝓘(ℝ, ℂ) p)
          (hT : ∃ J₀, IsNearlySymmetric (range ∘ a) (range ∘ b) B V' η J₀),
          MeetsEveryRegion (range ∘ a) (range ∘ b) B →
          Disjoint (closure V') (torus (range ∘ a) ∪ torus (range ∘ b)) →
          HoldsForGenericPath hT fun J =>
            Nonempty (hatFloerHomology (range ∘ a) (range ∘ b) w' J ≃ₗ[ZMod 2]
              V ⊗[ZMod 2] ⨁ n : ℕ,
                ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
                  (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (Fin (k - 1) → Circle))) := by
  rintro ⟨V, _, _, h⟩
  have hS := Canon.Models.RiemannSphereOnePoint.sphere_riemannSurface
  have hV : Nontrivial V := by
    obtain ⟨J, ⟨e⟩⟩ := exists_path (a := fun i => i.elim0) (b := fun i => i.elim0)
      (SphereDiagram.isComplexHeegaardDiagram (fun i => i.elim0) fun i => i.elim0)
      (fun i => i.elim0) (h 0 1 _ _ _ _ _ _ _ _ _ ![((0 : ℂ) : OnePoint ℂ)]
        (SphereDiagram.isComplexHeegaardDiagram (fun i => i.elim0) fun i => i.elim0)
        (fun i => by rw [Subsingleton.elim i 0]; rfl) fun i => i.elim0)
    obtain ⟨f⟩ := FloerAnalysis.INV.nonempty_hatFloerHomology_equiv_of_noCircles rfl
      (range ∘ fun i => i.elim0) (range ∘ fun i => i.elim0) ![((0 : ℂ) : OnePoint ℂ)] J
    obtain ⟨g⟩ := nonempty_tensor_linearEquiv V (1 - 1)
    by_contra hV
    rw [not_nontrivial_iff_subsingleton] at hV
    exact not_subsingleton (ZMod 2) ((f.symm.trans (e.trans g)).injective.subsingleton)
  have hD := isComplexHeegaardDiagram one_pos two_pos one_lt_two.ne
  have hmem : ∀ y ∈ lower ∩ upper, ∃ x, SphereDiagram.embed x = y := fun y hy =>
    SphereDiagram.range_embed.symm.subset hy
  choose a ha using fun u => hmem _ (range_circ_subset 0 1 ⟨u, rfl⟩)
  choose b hb using fun u => hmem _ (range_circ_subset 0 2 ⟨u, rfl⟩)
  choose w' hw using fun i => hmem _ ((existsUnique_points one_pos).1 i).1
  obtain ⟨J, ⟨e⟩⟩ := exists_path (a := fun _ => a) (b := fun _ => b) hD (fun _ u => ⟨ha u, hb u⟩)
    (h 0 2 _ _ _ _ _ _ _ _ _ w' hD hw fun _ u => ⟨ha u, hb u⟩)
  have hsub := subsingleton_hatFloerHomology (a := range ∘ fun _ : Fin (0 + 2 - 1) => a)
    (b := range ∘ fun _ => b) one_pos (fun _ _ => disjoint_left.2 ?_) w' J
  · obtain ⟨g⟩ := nonempty_tensor_linearEquiv V (2 - 1)
    have : Nontrivial ((Fin (2 - 1) → Bool) → V) := inferInstance
    exact not_subsingleton ((Fin (2 - 1) → Bool) → V) ((e.trans g).surjective.subsingleton)
  · rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    exact disjoint_left.1 (disjoint_circ one_pos two_pos one_lt_two.ne) ⟨u, rfl⟩
      ⟨v, (hb v).symm.trans ((congrArg SphereDiagram.embed hv).trans (ha u))⟩

end Checks.DisjointCircles
