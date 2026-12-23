/-
The orientation of the lifted tetrahedra of the Whitehead octahedron.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.JacobianDegree
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.DegreeOne

/-!
# The orientation of the lifted tetrahedra of the Whitehead octahedron

The first tetrahedron is affine of positive determinant in Klein coordinates, and the passage from
these to the coordinates of the upper half-space keeps the orientation, as its derivative at the
centre of the ball is the identity. So it is positive.

## Main results

* `FiniteTypeFoundations.Whitehead.sign_octData`: the signs of the lifts are `1, -1, -1, 1`.
-/

noncomputable section

open Set Topology Filter Matrix
open Hyperbolic hiding translation
open Hyperbolic.Whitehead
open FiniteTypeFoundations.LocalDegree TopManifold
open scoped Matrix

namespace FiniteTypeFoundations.Whitehead

/-- The coordinates in the half-space of the point with given Klein coordinates. -/
def halfCoord (k : E3) : E3 :=
  !₂[k 0 / (1 - k 2), k 1 / (1 - k 2), √(1 - ∑ j, k j ^ 2) / (1 - k 2)]

/-- Inside the ball it gives the coordinates of that point. -/
theorem halfCoord_eq {k : E3} (hk : ∑ j, k j ^ 2 < 1) :
    halfCoord k = (kleinInv k.ofLp hk).coordinates := by
  ext i
  fin_cases i <;> simp [halfCoord, kleinInv, UpperHalfSpace.coordinates]

/-- The open ball of Klein coordinates. -/
theorem ball_eq : {k : E3 | ∑ j, k j ^ 2 < 1} = Metric.ball 0 1 := by
  ext k
  simp [EuclideanSpace.norm_eq, Real.sqrt_lt' one_pos]

/-- The passage to the half-space is continuous and injective on the ball. -/
theorem continuousOn_injOn_halfCoord :
    ContinuousOn halfCoord (Metric.ball 0 1) ∧ InjOn halfCoord (Metric.ball 0 1) := by
  rw [← ball_eq]
  refine ⟨?_, fun k hk k' hk' h => ?_⟩
  · intro k hk
    have h2 : 1 - k 2 ≠ 0 := (one_sub_third_pos (k := k.ofLp) hk).ne'
    refine ((PiLp.continuous_toLp 2 _).continuousAt.comp
      (continuousAt_pi.2 fun i => ?_)).continuousWithinAt
    fin_cases i <;> simp <;> fun_prop (disch := exact h2)
  · rw [halfCoord_eq hk, halfCoord_eq hk'] at h
    have e := congrArg Hyperbolic.IsBorromeanStructure.kleinCoord (coordinates_injective h)
    rw [kleinCoord_kleinInv, kleinCoord_kleinInv] at e
    exact WithLp.ofLp_injective 2 e

/-- The derivative of the passage at the centre is the identity. -/
theorem hasFDerivAt_halfCoord : HasFDerivAt halfCoord (ContinuousLinearMap.id ℝ E3) (0 : E3) := by
  have p : ∀ i : Fin 3, HasFDerivAt (fun k : E3 => k i)
      (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) 0 := fun i =>
    (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt
  have hd : HasFDerivAt (fun k : E3 => (1 - k 2)⁻¹)
      (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ) 0 := by
    refine ((hasFDerivAt_inv (by simp : (1 : ℝ) - (0 : E3) 2 ≠ 0)).comp (0 : E3)
      ((p 2).const_sub 1)).congr_fderiv ?_
    ext v
    simp
  have hq : HasFDerivAt (fun k : E3 => √(1 - ∑ j, k j ^ 2)) (0 : E3 →L[ℝ] ℝ) 0 := by
    refine (((HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => (p j).pow 2).const_sub 1).sqrt
      (by simp)).congr_fderiv ?_
    ext v
    simp
  refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i =>
    hasFDerivWithinAt_univ.2 ?_)
  fin_cases i <;> simp only [halfCoord, div_eq_mul_inv]
  · refine ((p 0).mul hd).congr_fderiv ?_
    ext v
    simp
  · refine ((p 1).mul hd).congr_fderiv ?_
    ext v
    simp
  · refine (hq.mul hd).congr_fderiv ?_
    ext v
    simp

/-- The passage to the half-space has degree one. -/
theorem carries_halfCoord {k : E3} (hk : k ∈ Metric.ball (0 : E3) 1) :
    Carries stdClass stdClass halfCoord k := by
  obtain ⟨hc, hi⟩ := continuousOn_injOn_halfCoord
  obtain ⟨d, hd, h⟩ := exists_mapDegree Metric.isOpen_ball
    (convex_ball (0 : E3) 1).isPreconnected hc hi
  have h0 := carries_of_hasFDerivAt Metric.isOpen_ball hc hi (Metric.mem_ball_self one_pos)
    hasFDerivAt_halfCoord (by simp [ContinuousLinearMap.det])
  have e : d = 1 := degree_unique hd (.inl rfl) (h 0 (Metric.mem_ball_self one_pos))
    (by simpa [ContinuousLinearMap.det] using h0)
  subst e
  simpa using h k hk

/-- The linear part of the first tetrahedron in Klein coordinates. -/
def firstMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 0, 1; 0, 1, 0; -2, -1, -1]

/-- It has determinant `2`. -/
theorem det_firstMatrix : firstMatrix.det = 2 := by
  simp [firstMatrix, Matrix.det_fin_three]

/-- The first tetrahedron in Klein coordinates. -/
def firstKlein (u : E3) : E3 :=
  !₂[(0 : ℝ), 0, 1] + toEuclideanCLM (𝕜 := ℝ) firstMatrix u

/-- It is the affine map of the vertices. -/
theorem ofLp_firstKlein {u : E3} (hu : u ∈ openSimplex) :
    (firstKlein u).ofLp = kleinPoint 0 (openSimplex.toStdSimplex ⟨u, hu⟩).1 := by
  funext j
  have h1 : (openSimplex.toStdSimplex ⟨u, hu⟩).1 (1 : Fin 4) = u 0 := rfl
  have h2 : (openSimplex.toStdSimplex ⟨u, hu⟩).1 (2 : Fin 4) = u 1 := rfl
  have h3 : (openSimplex.toStdSimplex ⟨u, hu⟩).1 (3 : Fin 4) = u 2 := rfl
  have h0 : (openSimplex.toStdSimplex ⟨u, hu⟩).1 (0 : Fin 4) = 1 - (u 0 + u 1 + u 2) := by
    show 1 - ∑ i, u i = _
    rw [Fin.sum_univ_three]
  fin_cases j <;>
    simp [firstKlein, firstMatrix, kleinPoint, h0, h1, h2, h3, Fin.sum_univ_three, Matrix.mulVec,
      dotProduct]
  ring

/-- The first tetrahedron has degree one. -/
theorem carries_firstKlein (u : E3) : Carries stdClass stdClass firstKlein u := by
  have h := carries_toEuclideanCLM firstMatrix (by rw [det_firstMatrix]; norm_num) u
  rw [det_firstMatrix, sign_pos (by norm_num : (0 : ℝ) < 2), SignType.coe_one] at h
  have h2 := carries_comp_degree h (b := 1) (g := fun v => !₂[(0 : ℝ), 0, 1] + v)
    (by rw [one_smul]; exact carries_add_left _ _)
  simp at h2
  exact h2

/-- **The first lifted tetrahedron is positive.** -/
theorem simplexSign_octLift_zero :
    simplexSign (fun x => (octLift 0 x).toPoint.coordinates) = 1 := by
  refine if_pos fun o => ?_
  set g : E3 → E3 := fun u => open Classical in
    if h : u ∈ openSimplex then
      (octLift 0 (openSimplex.toStdSimplex ⟨u, h⟩)).toPoint.coordinates else u
  let A := affineMatrix (Complex.log ((1 + Complex.I) / 2)) ((1 + Complex.I) / 2)
  have hball : ∀ u ∈ openSimplex, ∑ j, (firstKlein u) j ^ 2 < 1 := fun u hu => by
    have := sum_sq_kleinPoint_lt 0 (x := openSimplex.toStdSimplex ⟨u, hu⟩) fun i h => by
      have hpos : ∀ j, (openSimplex.toStdSimplex ⟨u, hu⟩).1 j ≠ 0 := by
        intro j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp [openSimplex.toStdSimplex]
          linarith [hu.2]
        · simp [openSimplex.toStdSimplex]
          linarith [hu.1 i]
      refine hpos (i + 1) ?_
      rw [h]
      fin_cases i <;> simp
    rwa [← ofLp_firstKlein hu] at this
  have heq : ∀ u ∈ openSimplex, g u = coordMap (moebius A) (halfCoord (firstKlein u)) := by
    intro u hu
    rw [show g u = _ from dif_pos hu, halfCoord_eq (hball u hu), coordMap_apply,
      show octLift 0 _ = octLiftFun 0 _ from rfl,
      octLiftFun_of_lt 0 _ (by rw [← ofLp_firstKlein hu]; exact hball u hu)]
    simp only [← ofLp_firstKlein hu]
    rfl
  obtain ⟨hmc, hmi⟩ := continuousOn_injOn_coordMap (moebius A).continuous (moebius A).injective
  obtain ⟨hc, hi⟩ := continuousOn_injOn_halfCoord
  have hin : MapsTo firstKlein openSimplex (Metric.ball (0 : E3) 1) := fun u hu =>
    ball_eq.le (hball u hu)
  have hout : MapsTo (halfCoord ∘ firstKlein) openSimplex (range UpperHalfSpace.coordinates) :=
    fun u hu => ⟨_, (halfCoord_eq (hball u hu)).symm⟩
  have hFc : Continuous firstKlein := by unfold firstKlein; fun_prop
  have hFi : Function.Injective firstKlein := fun u v h =>
    (matrixHomeomorph firstMatrix (by rw [det_firstMatrix]; norm_num)).injective
      (add_left_cancel h)
  refine (preservesStandardOrientation_iff isOpen_openSimplex
    ((hmc.comp (hc.comp hFc.continuousOn hin) hout).congr heq)
    (((hmi.comp (hi.comp hFi.injOn hin) hout)).congr fun u hu => (heq u hu).symm)).2
    (fun u hu => ?_) o
  refine Carries.congr ?_ (Filter.eventuallyEq_of_mem (isOpen_openSimplex.mem_nhds hu)
    fun v hv => (heq v hv).symm)
  have h := (carries_firstKlein u).comp (carries_halfCoord (hin hu))
  obtain ⟨p, hp⟩ := hout hu
  have hm := carries_moebius A p
  rw [hp] at hm
  exact h.comp hm

/-- **The signs of the lifts are `1, -1, -1, 1`.** -/
theorem sign_octData (t : Fin 4) : octData.sign t = octSign t := by
  obtain ⟨d, -, h⟩ := exists_sign_octData
  have h0 : octData.sign (0 : Fin 4) = 1 := simplexSign_octLift_zero
  have e := h 0
  rw [h0] at e
  rw [h t, show d = 1 by simpa [octSign] using e.symm, one_mul]

/-- The class of the shapes is `2 [i] - 2 [-i]`. -/
theorem sum_sign_symbol_eq :
    ∑ t : Fin 4, octData.sign t • PreBloch.Group.symbol (octData.idealization.shape t) =
      (2 : ℤ) • PreBloch.Group.symbol shapeI - (2 : ℤ) • PreBloch.Group.symbol shapeNegI := by
  simp [Fin.sum_univ_four, sign_octData, shape_octData_eq, octSign]
  module

/-- It is not minus that class. -/
theorem two_smul_symbol_sub_ne_neg :
    (2 : ℤ) • PreBloch.Group.symbol shapeI - (2 : ℤ) • PreBloch.Group.symbol shapeNegI ≠
      -((2 : ℤ) • PreBloch.Group.symbol shapeI - (2 : ℤ) • PreBloch.Group.symbol shapeNegI) := by
  intro e
  have hI := blochWignerHom_symbol_I shapeI rfl
  have hJ := blochWignerHom_symbol_neg_I shapeNegI rfl
  have hpos := Hyperbolic.lt_lobachevsky_pi_div_four
  have e' := congrArg blochWignerHom e
  simp [hI, hJ] at e'
  linarith

end FiniteTypeFoundations.Whitehead

end
