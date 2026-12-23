/-
The differential of the chart of the tubes of a cylinder along the vertical segments.
-/
import Canon.Lemmas.CGP.TubeChart

/-!
# The differential of the chart of the tubes

The chart `CGP.MarkDiscs.chart` of the tubes of a cylinder is a product over every tube.  This
file computes its differential on vertical vectors and on horizontal vectors, in particular at
the points of the vertical segment over a marked point: the vertical vector goes to the velocity
of the segment, and a horizontal vector to the image, in the surface at that height, of its
image under the differential of the disc of the marked point.

## Main results

* `CGP.MarkDiscs.mfderiv_chart_vertical`, `CGP.MarkDiscs.mfderiv_chart_horizontal`: the two
  differentials along the vertical segment over a marked point.
* `CGP.MarkDiscs.mfderiv_disc_planeCoord`: the differential at the centre of a square of its
  map into the surface.
-/

open scoped Manifold ContDiff Topology
open AlgebraicTopology BordismB Set Metric

noncomputable section

namespace CGP

namespace MarkDiscs

variable {r : ℕ} {S : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S n)

/-- The differential of the rescaling of a square. -/
theorem hasFDerivAt_planeCoord (i : Fin n) (q : ℝ × ℝ) :
    HasFDerivAt (D.planeCoord i)
      ((planeEuclid : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (D.scale • ContinuousLinearMap.id ℝ (ℝ × ℝ))) q :=
  planeEuclid.hasFDerivAt.comp q (((hasFDerivAt_id q).sub_const _).const_smul D.scale)

/-- The differential of the rescaling of a square, on a vector. -/
theorem mfderiv_planeCoord (i : Fin n) (q w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (D.planeCoord i) q w = planeEuclid (D.scale • w) := by
  rw [mfderiv_eq_fderiv, (D.hasFDerivAt_planeCoord i q).fderiv]
  rfl

/-- The differential, at a point of the square of the `i`-th marked point, of the map of this
square into the surface. -/
theorem mfderiv_disc_planeCoord_of_mem (i : Fin n) (q w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => D.disc i (D.planeCoord i q)) q w =
      mfderiv (𝓡 2) (𝓡 2) (D.disc i) (D.planeCoord i q) (planeEuclid (D.scale • w)) := by
  have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) (D.disc i) (D.planeCoord i q) :=
    (D.contMDiff_disc i).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (D.planeCoord i) q :=
    (D.hasFDerivAt_planeCoord i q).differentiableAt.mdifferentiableAt
  have h3 := mfderiv_comp q h1 h2
  have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => D.disc i (D.planeCoord i q)) q w =
      mfderiv (𝓡 2) (𝓡 2) (D.disc i) (D.planeCoord i q)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (D.planeCoord i) q w) :=
    congrArg (fun L => L w) h3
  rw [h4, D.mfderiv_planeCoord]

/-- The differential, at the centre of the square of the `i`-th marked point, of the map of
this square into the surface. -/
theorem mfderiv_disc_planeCoord (i : Fin n) (w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => D.disc i (D.planeCoord i q)) (tubeCentre n i) w =
      mfderiv (𝓡 2) (𝓡 2) (D.disc i) 0 (planeEuclid (D.scale • w)) := by
  have key : ∀ (w₀ : EuclideanSpace ℝ (Fin 2)), D.planeCoord i (tubeCentre n i) = w₀ →
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => D.disc i (D.planeCoord i q)) (tubeCentre n i) w =
        mfderiv (𝓡 2) (𝓡 2) (D.disc i) w₀ (planeEuclid (D.scale • w)) := by
    rintro w₀ rfl
    exact D.mfderiv_disc_planeCoord_of_mem i _ w
  exact key 0 (D.planeCoord_tubeCentre i)

variable [Nonempty S.surface.carrier]

/-- The chart of the tubes is differentiable on its domain. -/
theorem mdifferentiableAt_chart {p : ℝ × ℝ × ℝ} (hp : p ∈ D.nhd) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart p :=
  ((D.contMDiffOn_chart p hp).contMDiffAt (D.isOpen_nhd.mem_nhds hp)).mdifferentiableAt
    (by simp)

/-- The differential of the chart on the vertical vector, at a point of a tube. -/
theorem mfderiv_chart_vertical_of_mem {i : Fin n} {x y t : ℝ} (hq : (x, y) ∈ tube n i)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart (x, y, t) (0, 0, 1) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1))
        (fun s => cylinderPoint S.surface s (D.disc i (D.planeCoord i (x, y)))) t 1 := by
  have hfun : (fun s : ℝ => cylinderPoint S.surface s (D.disc i (D.planeCoord i (x, y)))) =
      D.chart ∘ fun s : ℝ => (x, y, s) := by
    funext s
    exact (D.chart_of_mem (p := (x, y, s)) hq).symm
  have hline : HasDerivAt (fun s : ℝ => (x, y, s)) ((0 : ℝ), (0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart (x, y, t) :=
    D.mdifferentiableAt_chart ⟨⟨i, hq⟩, ht⟩
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s : ℝ => (x, y, s)) t :=
    hline.differentiableAt.mdifferentiableAt
  have h3 := mfderiv_comp t h1 h2
  have h4 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun s : ℝ => (x, y, s)) t 1 = (0, 0, 1) := by
    rw [mfderiv_eq_fderiv]
    exact hline.deriv
  rw [hfun, h3]
  exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart (x, y, t)) h4).symm

/-- The differential of the chart on a horizontal vector, at a point of a tube. -/
theorem mfderiv_chart_horizontal_of_mem {i : Fin n} {x y t : ℝ} (hq : (x, y) ∈ tube n i)
    (ht : t ∈ Ioo (0 : ℝ) 1) (w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart (x, y, t) (w.1, w.2, 0) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint S.surface t)
        (D.disc i (D.planeCoord i (x, y)))
        (mfderiv (𝓡 2) (𝓡 2) (D.disc i) (D.planeCoord i (x, y)) (planeEuclid (D.scale • w))) := by
  have hslice : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2, t))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (0 : ℝ × ℝ →L[ℝ] ℝ))) (x, y) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const t _))
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart (x, y, t) :=
    D.mdifferentiableAt_chart ⟨⟨i, hq⟩, ht⟩
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, q.2, t))
      (x, y) :=
    hslice.differentiableAt.mdifferentiableAt
  have h3 := mfderiv_comp (x, y) h1 h2
  have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun q : ℝ × ℝ => (q.1, q.2, t)) (x, y) w =
      (w.1, w.2, 0) := by
    rw [mfderiv_eq_fderiv, hslice.fderiv]
    rfl
  have hev : (D.chart ∘ fun q : ℝ × ℝ => (q.1, q.2, t)) =ᶠ[𝓝 (x, y)]
      (cylinderPoint S.surface t ∘ fun q => D.disc i (D.planeCoord i q)) := by
    filter_upwards [(isOpen_tube n i).mem_nhds hq] with q hq'
    exact D.chart_of_mem (p := (q.1, q.2, t)) hq'
  have h5 : MDifferentiableAt (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint S.surface t)
      (D.disc i (D.planeCoord i (x, y))) :=
    (contMDiff_cylinderPoint_right S.surface ht).mdifferentiableAt (by simp)
  have h6 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun q => D.disc i (D.planeCoord i q)) (x, y) :=
    ((D.contMDiff_disc i).mdifferentiableAt (by simp)).comp (x, y)
      (D.hasFDerivAt_planeCoord i (x, y)).differentiableAt.mdifferentiableAt
  have h7 := mfderiv_comp (x, y) h5 h6
  have h8 := hev.mfderiv_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡∂ (2 + 1))
  have s1 : (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart (x, y, t) (w.1, w.2, 0) :
      EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (D.chart ∘ fun q : ℝ × ℝ => (q.1, q.2, t)) (x, y) w := by
    rw [h3]
    exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart (x, y, t)) h4).symm
  have s2 : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1)) (D.chart ∘ fun q : ℝ × ℝ => (q.1, q.2, t)) (x, y) w :
      EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
        (cylinderPoint S.surface t ∘ fun q => D.disc i (D.planeCoord i q)) (x, y) w :=
    congrArg (fun L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 + 1)) => L w) h8
  have s3 : (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ (2 + 1))
        (cylinderPoint S.surface t ∘ fun q => D.disc i (D.planeCoord i q)) (x, y) w :
      EuclideanSpace ℝ (Fin (2 + 1))) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint S.surface t)
        (D.disc i (D.planeCoord i (x, y)))
        (mfderiv (𝓡 2) (𝓡 2) (D.disc i) (D.planeCoord i (x, y)) (planeEuclid (D.scale • w))) := by
    rw [h7]
    exact congrArg (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint S.surface t)
      (D.disc i (D.planeCoord i (x, y)))) (D.mfderiv_disc_planeCoord_of_mem i (x, y) w)
  exact s1.trans (s2.trans s3)

/-- The chart at the points of the vertical segment over the `i`-th marked point. -/
theorem chart_tubeCentre (i : Fin n) (s : ℝ) :
    D.chart ((tubeCentre n i).1, (tubeCentre n i).2, s) =
      cylinderPoint S.surface s (D.mark i).pt := by
  rw [D.chart_of_mem (p := ((tubeCentre n i).1, (tubeCentre n i).2, s))
    (tubeCentre_mem_tube n i)]
  show cylinderPoint S.surface s (D.disc i (D.planeCoord i (tubeCentre n i))) = _
  rw [D.planeCoord_tubeCentre, D.disc_zero]

/-- The differential of the chart on the vertical vector, at a point of the vertical segment
over a marked point, is the velocity of the segment. -/
theorem mfderiv_chart_vertical (i : Fin n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart
        ((tubeCentre n i).1, (tubeCentre n i).2, t) (0, 0, 1) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint S.surface s (D.mark i).pt) t 1 := by
  have key : ∀ x : S.surface.carrier, D.disc i (D.planeCoord i (tubeCentre n i)) = x →
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart
          ((tubeCentre n i).1, (tubeCentre n i).2, t) (0, 0, 1) =
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => cylinderPoint S.surface s x) t 1 := by
    rintro x rfl
    exact D.mfderiv_chart_vertical_of_mem (tubeCentre_mem_tube n i) ht
  exact key _ (by rw [D.planeCoord_tubeCentre, D.disc_zero])

/-- The differential of the chart on a horizontal vector, at a point of the vertical segment
over a marked point: the image, in the surface at this height, of the image of the vector under
the differential of the disc of the marked point. -/
theorem mfderiv_chart_horizontal (i : Fin n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (w : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart
        ((tubeCentre n i).1, (tubeCentre n i).2, t) (w.1, w.2, 0) =
      mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint S.surface t) (D.mark i).pt
        (mfderiv (𝓡 2) (𝓡 2) (D.disc i) 0 (planeEuclid (D.scale • w))) := by
  have key : ∀ w₀ : EuclideanSpace ℝ (Fin 2), D.planeCoord i (tubeCentre n i) = w₀ →
      ∀ x : S.surface.carrier, D.disc i w₀ = x →
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) D.chart
          ((tubeCentre n i).1, (tubeCentre n i).2, t) (w.1, w.2, 0) =
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (cylinderPoint S.surface t) x
          (mfderiv (𝓡 2) (𝓡 2) (D.disc i) w₀ (planeEuclid (D.scale • w))) := by
    rintro w₀ rfl x rfl
    exact D.mfderiv_chart_horizontal_of_mem (tubeCentre_mem_tube n i) ht w
  exact key 0 (D.planeCoord_tubeCentre i) _ (D.disc_zero i)

end MarkDiscs

end CGP
