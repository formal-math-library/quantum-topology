/-
Tests of the relative invariants that make up the ECH index.
-/
import Canon.EmbeddedContact.Index
import Canon.Lemmas.Manifold3.RadialForm
import Canon.Lemmas.Manifold3.ConleyZehnder
import Canon.Lemmas.EmbeddedContact.ChernNumber.Additive
import Canon.Lemmas.EmbeddedContact.ChernNumber.ChangeFrame
import Canon.Lemmas.EmbeddedContact.ChernNumber.Exists
import Canon.Lemmas.EmbeddedContact.DiscPlaneIndex
import Canon.Lemmas.EmbeddedContact.ECHIndex.Add
import Canon.Lemmas.EmbeddedContact.ECHIndex.Exists
import Canon.Lemmas.EmbeddedContact.EllipticTube
import Canon.Lemmas.EmbeddedContact.FrameIndex
import Canon.Lemmas.EmbeddedContact.Hyperboloid.Index
import Canon.Lemmas.EmbeddedContact.Intersection.Additive
import Canon.Lemmas.EmbeddedContact.Intersection.ChangeFrame
import Canon.Lemmas.EmbeddedContact.SaddleStructure
import Canon.Lemmas.EmbeddedContact.ShiftedCylinder
import Canon.EmbeddedContact.Current.Sanity
import Canon.Manifold3.ReebOrbit.Sanity
import Canon.Models.FurtherNotions.EllipsoidIndex

/-!
# Tests of the ingredients of the ECH index

In three-space with the contact form `dz + x dy - y dx` the complex line through `∂/∂s` and the Reeb
vector meets a contact plane positively.  For the plane with its end at the round orbit of
`DiscPlane.form` the sections of the contact planes that wind once, backwards and not at all give
the relative Chern numbers `1`, `-1` and `0` and no others, and pushing along `(1, 0, y)` gives
self-intersection number `-1` and no other.  The elliptic tube has orbits of index `2⌊kc⌋ + 1`, and
the cylinder over a nondegenerate hyperbolic orbit, with any multiplicity, has ECH index `0`.  For
the hyperboloid form the plane over a hyperbolic orbit, taken `d` times, has ECH index `d` and no
other, whatever frame, parametrisation and motion are used; in a frame that winds once the covers of
its orbit have index `-2k`.  A field that vanishes on an orbit, or leaves the contact planes there,
gives no trivialisation, so none of the relative invariants; a degenerate cover has no index, such
as the double cover of an orbit that turns by a half.

On a closed contact manifold the relative invariants exist and do not depend on the section, the
motion, the pushed copy or the flow.  They are additive under disjoint unions, and in another
trivialisation they change by the turns of the new frame.  For a nondegenerate form each current has
exactly one ECH index.  On the boundary of the ellipsoid in which the squares of the half-axes have
the irrational ratio `c > 1`, the plane over the longer of the two closed orbits, taken `d` times,
has the index `2 ∑ k ∈ {1, …, d}, (⌊k c⌋ + 1)`.
-/

noncomputable section

namespace EmbeddedContact.IndexTests

open scoped Manifold ContDiff Topology
open Set Filter Manifold3.RadialForm

/-- Euclidean three-space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The form `dz + x dy - y dx`. -/
def stdForm : (x : E3) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
  radialForm (fun _ => 1) (fun _ => 1)

theorem extDeriv_stdForm (p u v : E3) :
    Manifold.extDeriv (𝓡 3) stdForm p ![u, v] = 2 * (u 0 * v 1 - u 1 * v 0) :=
  (extDeriv_radialForm p u v (hasDerivAt_const _ 1) (hasDerivAt_const _ 1)).trans (by simp)

theorem wedge_stdForm (p u v w : E3) :
    Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) stdForm
        (Manifold.extDeriv (𝓡 3) stdForm) p ![u, v, w] =
      2 * (u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) +
        u 2 * (v 0 * w 1 - v 1 * w 0)) :=
  (wedge_radialForm p u v w (hasDerivAt_const _ 1) (hasDerivAt_const _ 1)).trans (by simp)

/-- The determinant with rows `u`, `v`, `w`. -/
def det3 (u v w : E3) : ℝ :=
  u 0 * (v 1 * w 2 - v 2 * w 1) - u 1 * (v 0 * w 2 - v 2 * w 0) + u 2 * (v 0 * w 1 - v 1 * w 0)

theorem volume_stdForm (p : E3) (a b c d : ℝ × E3) :
    volume stdForm p ![a, b, c, d] =
      2 * (a.1 * det3 b.2 c.2 d.2 - b.1 * det3 a.2 c.2 d.2 + c.1 * det3 a.2 b.2 d.2 -
        d.1 * det3 a.2 b.2 c.2) := by
  have h : ∀ (i : Fin 4) (u v w : E3),
      (fun j => (![a, b, c, d] (i.succAbove j)).2) = ![u, v, w] →
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) stdForm
        (Manifold.extDeriv (𝓡 3) stdForm) p (fun j => (![a, b, c, d] (i.succAbove j)).2) =
      2 * det3 u v w := fun i u v w e =>
    (congrArg (fun f : Fin 3 → E3 => (show E3 [⋀^Fin 3]→L[ℝ] ℝ from
      Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) stdForm
        (Manifold.extDeriv (𝓡 3) stdForm) p) f) e).trans (wedge_stdForm p u v w)
  simp only [volume, Fin.sum_univ_four]
  erw [h 0 b.2 c.2 d.2 (by funext j; fin_cases j <;> rfl),
    h 1 a.2 c.2 d.2 (by funext j; fin_cases j <;> rfl),
    h 2 a.2 b.2 d.2 (by funext j; fin_cases j <;> rfl),
    h 3 a.2 b.2 c.2 (by funext j; fin_cases j <;> rfl)]
  simp
  ring

theorem sectionDeriv_eq {f : ℂ → E3} {s : ℂ → E3} {L : ℂ →L[ℝ] E3} {z : ℂ}
    (hs : HasFDerivAt s L z) : sectionDeriv f s z = L := by
  have e : (fun z' => tangentCoordChange (𝓡 3) (f z') (f z) (f z') (s z')) = s := by
    funext z'
    simp [tangentCoordChange]
  rw [sectionDeriv, e]
  exact hs.hasMFDerivAt.mfderiv

theorem pairDeriv_eq {a : ℂ → ℝ} {f : ℂ → E3} {A : ℂ →L[ℝ] ℝ} {F : ℂ →L[ℝ] E3} {z : ℂ}
    (ha : HasFDerivAt a A z) (hf : HasFDerivAt f F z) (h : ℂ) :
    pairDeriv (fun w => (a w, f w)) z h = (A h, F h) :=
  Prod.ext
    (congrArg (fun L : ℂ →L[ℝ] ℝ => L h) ha.hasMFDerivAt.mfderiv)
    (congrArg (fun L : ℂ →L[ℝ] E3 => L h) hf.hasMFDerivAt.mfderiv)

/-- The linear map `a + b i ↦ a u + b v`. -/
def frame (u v : E3) : ℂ →L[ℝ] E3 :=
  Complex.reCLM.smulRight u + Complex.imCLM.smulRight v

@[local simp]
theorem frame_apply (u v : E3) (h : ℂ) : frame u v h = h.re • u + h.im • v := rfl

/-- The plane through `∂/∂x` and `∂/∂y`. -/
def planeMap : ℂ →L[ℝ] E3 := frame !₂[1, 0, 0] !₂[0, 1, 0]

/-- The same plane read with the opposite orientation. -/
def reversedPlaneMap : ℂ →L[ℝ] E3 := frame !₂[1, 0, 0] !₂[0, -1, 0]

/-- The line along the axis. -/
def axisMap : ℂ →L[ℝ] E3 := frame 0 !₂[0, 0, 1]

/-- A positively oriented zero of a section has sign `1`. -/
theorem zeroSign_planeMap : zeroSign stdForm (fun z => planeMap z) (fun z => planeMap z) 0 = 1 := by
  rw [zeroSign, sectionDeriv_eq planeMap.hasFDerivAt, extDeriv_stdForm]
  simp [planeMap]

/-- Along a constant map the section `a + bi ↦ a ∂x + b ∂y` has a positive zero. -/
theorem zeroSign_constant :
    zeroSign (M := EuclideanSpace ℝ (Fin 3)) (radialForm (fun _ => 1) (fun _ => 1))
      (fun _ : ℂ => (0 : EuclideanSpace ℝ (Fin 3)))
      (fun z : ℂ => z.re • (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) + z.im • !₂[0, 1, 0])
        0 = 1 := by
  have h : HasFDerivAt (fun z : ℂ => z.re • (!₂[1, 0, 0] : E3) + z.im • (!₂[0, 1, 0] : E3))
      planeMap 0 := planeMap.hasFDerivAt
  unfold zeroSign
  rw [sectionDeriv_eq h]
  refine (congrArg (fun x : ℝ => ((SignType.sign x : SignType) : ℤ))
    (extDeriv_stdForm 0 _ _)).trans ?_
  simp [planeMap]

/-- A negatively oriented zero of a section has sign `-1`. -/
theorem zeroSign_reversedPlaneMap :
    zeroSign stdForm (fun z => planeMap z) (fun z => reversedPlaneMap z) 0 = -1 := by
  rw [zeroSign, sectionDeriv_eq reversedPlaneMap.hasFDerivAt, extDeriv_stdForm]
  simp [reversedPlaneMap]

/-- The line of `∂/∂s` and the Reeb vector meets the contact plane positively. -/
theorem intersectionSign_axis_plane :
    intersectionSign stdForm (fun z : ℂ => (z.re, axisMap z)) (fun w : ℂ => ((0 : ℝ), planeMap w))
      0 0 = 1 := by
  rw [intersectionSign, pairDeriv_eq (a := fun z : ℂ => z.re) Complex.reCLM.hasFDerivAt
    axisMap.hasFDerivAt,
    pairDeriv_eq (a := fun z : ℂ => z.re) Complex.reCLM.hasFDerivAt axisMap.hasFDerivAt,
    pairDeriv_eq (hasFDerivAt_const (0 : ℝ) _) planeMap.hasFDerivAt,
    pairDeriv_eq (hasFDerivAt_const (0 : ℝ) _) planeMap.hasFDerivAt]
  rw [volume_stdForm]
  simp [axisMap, planeMap, det3]

/-- The volume `ds ∧ α ∧ dα` changes sign when the first two vectors are exchanged. -/
theorem volume_exchanged :
    volume (M := EuclideanSpace ℝ (Fin 3)) (radialForm (fun _ => 1) (fun _ => 1)) 0
      ![((0 : ℝ), (!₂[0, 0, 1] : EuclideanSpace ℝ (Fin 3))), (1, 0), (0, !₂[1, 0, 0]),
        (0, !₂[0, 1, 0])] = -2 := by
  refine (volume_stdForm 0 _ _ _ _).trans ?_
  simp [det3]

section Plane

open DiscPlane ContinuousLog

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The field `(x, y, 0)`, which winds once round the round orbit. -/
def windingField : E3 → E3 := fun p => !₂[p 0, p 1, 0]

/-- The field `(x, -y, 2xy)`, which winds the other way. -/
def reversedField : E3 → E3 := fun p => !₂[p 0, -p 1, 2 * p 0 * p 1]

theorem contDiff_windingField : ContDiff ℝ ∞ windingField := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  · exact (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  · exact contDiff_const

theorem contDiff_reversedField : ContDiff ℝ ∞ reversedField := by
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff
  · exact (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff.neg
  · exact (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).contDiff).mul
      (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).contDiff

theorem form_windingField (p : E3) : DiscPlane.form p (fun _ => windingField p) = 0 :=
  (form_eq_zero_iff _ _).2 (by simp [windingField]; ring)

theorem form_reversedField (p : E3) : DiscPlane.form p (fun _ => reversedField p) = 0 :=
  (form_eq_zero_iff _ _).2 (by simp [reversedField]; ring)

/-- A positive continuous function has a logarithm. -/
theorem hasLogOn_of_pos {f : ℂ → ℂ} {g : ℂ → ℝ} {S : Set ℂ} (hg : ContinuousOn g S)
    (hpos : ∀ w ∈ S, 0 < g w) (hf : ∀ w ∈ S, f w = g w) : HasLogOn f S :=
  (hasLogOn_exp (Complex.continuous_ofReal.comp_continuousOn
    (hg.log fun w hw => (hpos w hw).ne'))).congr fun w hw => by
      simp [← Complex.ofReal_exp, Real.exp_log (hpos w hw), hf w hw]

/-- Only the centre of the disc lies on the axis. -/
theorem eq_zero_of_discMap {w : ℂ} (h0 : discMap w 0 = 0) (h1 : discMap w 1 = 0) : w = 0 := by
  simp [discMap, (shrink_pos w).ne'] at h0 h1
  exact Complex.ext h0 h1

/-- At the centre the disc has the horizontal plane as tangent plane. -/
theorem hasFDerivAt_discMap_zero : HasFDerivAt discMap planeMap 0 := by
  have hs : shrink 0 = 1 := by simp [shrink]
  refine (contDiff_planeFun.differentiable (by simp) (0 : ℂ)).hasFDerivAt.snd.congr_fderiv
    (ContinuousLinearMap.ext fun v => ?_)
  have e : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
  calc _ = v.re • (fderiv ℝ planeFun 0 1).2 + v.im • (fderiv ℝ planeFun 0 Complex.I).2 := by
        conv_lhs => rw [e]
        simp only [map_add, map_smul, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_snd']
    _ = _ := by simp [(fderiv_planeFun 0).1, (fderiv_planeFun 0).2, hs, planeMap]

/-- The plane has relative Chern number `1` for the field that winds once, and no other. -/
theorem hasRelativeChernNumber_windingField (c : ℤ) :
    HasRelativeChernNumber DiscPlane.form windingField plane c ↔ c = 1 := by
  refine ⟨fun h => eq_of_hasRelativeChernNumber h fun R hR => ?_, ?_⟩
  · refine hasLogOn_of_pos contDiff_shrink.continuous.continuousOn
      (fun w _ => shrink_pos w) fun w hw => ?_
    have hw0 : w ≠ 0 := ne_zero_of_mem_sphere (zero_lt_one.trans_le hR).ne' ⟨w, hw⟩
    have e : horizontal (windingField (discMap w)) = shrink w * w := by
      rw [horizontal_apply]
      apply Complex.ext <;> simp [windingField, discMap]
    rw [e, zpow_neg_one, mul_assoc, mul_inv_cancel₀ hw0, mul_one]
  · rintro rfl
    have hd : HasFDerivAt (fun v => windingField (discMap v)) planeMap 0 :=
      hasFDerivAt_discMap_zero.congr_of_eventuallyEq (Eventually.of_forall fun v => by
        ext i
        fin_cases i <;> simp [windingField, discMap])
    have hdet : planeDet (horizontal.comp planeMap) = 1 := by
      simp [planeDet, horizontal_apply, planeMap]
    have h := hasRelativeChernNumber_of_zeros contDiff_windingField
      (isFramedSurface_plane contDiff_windingField form_windingField fun p hp _ h => by
        have h0 : p 0 = 0 := by simpa [windingField] using congrArg (fun v : E3 => v 0) h
        have h1 : p 1 = 0 := by simpa [windingField] using congrArg (fun v : E3 => v 1) h
        simp [h0, h1] at hp)
      form_windingField {0}
      (fun w => ⟨fun h => Finset.mem_singleton.2 (eq_zero_of_discMap
        (by simpa [windingField] using congrArg (fun v : E3 => v 0) h)
        (by simpa [windingField] using congrArg (fun v : E3 => v 1) h)), fun h => by
        ext i
        fin_cases i <;> simp [Finset.mem_singleton.1 h, windingField, discMap]⟩)
      (fun _ => planeMap) fun w hw => ⟨Finset.mem_singleton.1 hw ▸ hd, hdet ▸ one_ne_zero⟩
    simpa [orientationSign, hdet] using h

/-- The plane has relative Chern number `-1` for the field that winds backwards, and no other. -/
theorem hasRelativeChernNumber_reversedField (c : ℤ) :
    HasRelativeChernNumber DiscPlane.form reversedField plane c ↔ c = -1 := by
  refine ⟨fun h => eq_of_hasRelativeChernNumber h fun R hR => ?_, ?_⟩
  · refine hasLogOn_of_pos (g := fun w => shrink w * Complex.normSq w)
      (contDiff_shrink.continuous.mul Complex.continuous_normSq).continuousOn
      (fun w hw => mul_pos (shrink_pos w) (Complex.normSq_pos.2
        (ne_zero_of_mem_sphere (zero_lt_one.trans_le hR).ne' ⟨w, hw⟩))) fun w _ => ?_
    rw [horizontal_apply, neg_neg, zpow_one]
    apply Complex.ext <;> simp [reversedField, discMap, Complex.normSq_apply] <;> ring
  · rintro rfl
    let L : ℂ →L[ℝ] E3 := reversedPlaneMap
    have hd : HasFDerivAt (fun v => reversedField (discMap v)) L 0 := by
      have hp : ∀ i : Fin 3, HasFDerivAt (fun v => discMap v i)
          ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).comp planeMap) 0 := fun i =>
        (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).hasFDerivAt.comp 0 hasFDerivAt_discMap_zero
      refine hasFDerivWithinAt_univ.1
        (hasFDerivWithinAt_euclidean.2 fun i => HasFDerivAt.hasFDerivWithinAt ?_)
      fin_cases i
      · exact (hp 0).congr_fderiv (by ext v; simp [L, reversedPlaneMap, planeMap])
      · exact (hp 1).neg.congr_fderiv (by ext v; simp [L, reversedPlaneMap, planeMap])
      · exact (((hp 0).const_mul 2).mul (hp 1)).congr_fderiv
          (by ext v; simp [L, reversedPlaneMap, discMap])
    have hdet : planeDet (horizontal.comp L) = -1 := by
      simp [planeDet, horizontal_apply, L, reversedPlaneMap]
    have h := hasRelativeChernNumber_of_zeros contDiff_reversedField
      (isFramedSurface_plane contDiff_reversedField form_reversedField fun p hp _ h => by
        have h0 : p 0 = 0 := by simpa [reversedField] using congrArg (fun v : E3 => v 0) h
        have h1 : p 1 = 0 := by simpa [reversedField] using congrArg (fun v : E3 => v 1) h
        simp [h0, h1] at hp)
      form_reversedField {0}
      (fun w => ⟨fun h => Finset.mem_singleton.2 (eq_zero_of_discMap
        (by simpa [reversedField] using congrArg (fun v : E3 => v 0) h)
        (by simpa [reversedField] using congrArg (fun v : E3 => v 1) h)), fun h => by
        ext i
        fin_cases i <;> simp [Finset.mem_singleton.1 h, reversedField, discMap]⟩)
      (fun _ => L) fun w hw =>
        ⟨Finset.mem_singleton.1 hw ▸ hd, hdet ▸ neg_ne_zero.2 one_ne_zero⟩
    simpa [orientationSign, hdet] using h

/-- The plane has relative Chern number `0` for the field `(1, 0, y)`, and no other. -/
theorem hasRelativeChernNumber_pushField (c : ℤ) :
    HasRelativeChernNumber DiscPlane.form DiscPlane.pushField plane c ↔ c = 0 := by
  refine ⟨fun h => eq_of_hasRelativeChernNumber h fun R _ =>
    (hasLogOn_const one_ne_zero _).congr fun w _ => ?_, fun h => ?_⟩
  · rw [horizontal_apply, neg_zero, zpow_zero, mul_one]
    apply Complex.ext <;> simp [DiscPlane.pushField]
  · subst h
    simpa using hasRelativeChernNumber_of_zeros contDiff_pushField isFramedSurface_pushField
      form_pushField ∅ (fun w => by
        simpa using fun h => by simpa [DiscPlane.pushField] using congrArg (fun v : E3 => v 0) h)
      (fun _ => 0) (by simp)

/-- Pushed along `(1, 0, y)` the plane meets itself once, negatively. -/
theorem hasRelativeIntersection_plane :
    HasRelativeIntersection DiscPlane.form DiscPlane.pushField DiscPlane.plane DiscPlane.plane
      (-1) :=
  hasRelativeIntersection_pushField

/-- The plane has no other self-intersection number in this frame, whatever motion is used. -/
theorem hasRelativeIntersection_plane_iff (q : ℤ) :
    HasRelativeIntersection DiscPlane.form DiscPlane.pushField DiscPlane.plane DiscPlane.plane q ↔
      q = -1 :=
  hasRelativeIntersection_pushField_iff q

/-- The zero field gives no trivialisation over the round orbit, so no relative Chern number. -/
theorem not_hasRelativeChernNumber_zero (c : ℤ) :
    ¬ HasRelativeChernNumber DiscPlane.form (fun _ => 0) plane c := by
  rintro ⟨⟨-, -, -, -, h⟩, -⟩
  obtain ⟨σ, C, m, ⟨-, γ, T, a, -, rfl, -, -⟩, hC⟩ := h OnePoint.infty
    (Finset.mem_singleton_self _)
  exact (hC.1 (γ a) ⟨a, rfl⟩).2 rfl

end Plane

/-- The `d`-fold plane over the hyperbolic orbit of the hyperboloid form has ECH index `d` and no
other, whatever frame, parametrisation and motion are used. -/
theorem hasECHIndex_hyperboloidPlane_iff {d : ℕ} (hd : d ≠ 0) (I : ℤ) :
    HasECHIndex Hyperboloid.form Hyperboloid.structureMap
      (Finsupp.single (range Hyperboloid.circle) d) 0
      (Finsupp.single (range Hyperboloid.planeFun) d) I ↔ I = d :=
  Hyperboloid.hasECHIndex_plane_iff hd I

/-- In a frame that winds once round the hyperbolic orbit its `k`-fold cover has index `-2k`. -/
theorem hasOrbitIndex_hyperboloid_iff {k : ℕ} (hk : 0 < k) (n : ℤ) :
    HasOrbitIndex Hyperboloid.form Hyperboloid.structureMap Hyperboloid.windingField
      (range Hyperboloid.circle) k n ↔ n = -(2 * k) :=
  Hyperboloid.hasOrbitIndex_windingField_iff hk n

/-- Without a compatible structure not even the empty current has an index. -/
theorem not_hasECHIndex_zeroStructure :
    ¬ HasECHIndex (M := EuclideanSpace ℝ (Fin 3)) (radialForm (fun _ => 1) (fun _ => 1))
      (fun _ => 0) 0 0 0 0 := by
  rintro ⟨⟨-, -, -, h⟩, -⟩
  have h1 := (h 0 !₂[1, 0, 0] (by
    refine (congrArg _ (show (fun _ : Fin 1 => (!₂[1, 0, 0] : E3)) = ![!₂[1, 0, 0]] by
      funext i; fin_cases i; rfl)).trans ((form_apply _ _ _).trans ?_)
    simp [radialCoeff])).1
  have h2 : (0 : E3) = -!₂[1, 0, 0] := h1
  simpa using congrArg (fun v : E3 => v 0) h2

/-- A doubly covered component with `c = 3` and self-intersection `5`, positive ends of total
multiplicity three at one orbit whose covers have indices `1, 1, 3`, and a negative end at an
orbit of index `-1`, have the index `6 + 20 + 5 + 1`. -/
theorem indexValue_example :
    indexValue (fun _ : Fin 1 => 2) (fun _ => 3) (fun _ _ => 5)
      (fun (C : Bool) k => if C then (if k = 3 then 3 else 1) else -1)
      (Finsupp.single true 3) (Finsupp.single false 1) = 32 := by
  simp [indexValue, coverSum, Finsupp.support_single, Finset.sum_Icc_succ_top]

/-- Two different components meet in both orders. -/
theorem indexValue_pair :
    indexValue (fun _ : Fin 2 => 1) (fun _ => 0) (fun i j => if i = j then 0 else 4)
      (fun (_ : Bool) _ => 0) 0 0 = 8 := by
  simp [indexValue, coverSum, Fin.sum_univ_two]

/-- For orbit sets and current all empty the index is `0` and nothing else. -/
theorem hasECHIndex_empty_iff {J : (x : E3) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    (hJ : IsCompatibleStructure stdForm J) (I : ℤ) :
    HasECHIndex stdForm J 0 0 0 I ↔ I = 0 := by
  have : IsEmpty ↥(0 : Set (ℝ × E3) →₀ ℕ).support :=
    ⟨fun ⟨_, hi⟩ => Finsupp.mem_support_iff.1 hi rfl⟩
  refine ⟨fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, hI⟩ => ?_, fun h => ⟨hJ, fun _ => 0,
    Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3)), fun x => ?_, fun i => isEmptyElim i,
    ⟨isEmptyElim, isEmptyElim, fun _ => 0, fun _ => 0, isEmptyElim, by simp, by simp⟩,
    isEmptyElim, fun i => isEmptyElim i, fun _ _ => 0, isEmptyElim, fun i => isEmptyElim i,
    by simp, by simp [h, indexValue, coverSum]⟩⟩
  · simpa [indexValue, coverSum] using hI
  · exact (stdForm x).map_coord_zero (0 : Fin 1) rfl

open EmbeddedContact.EllipticTube in
/-- At the core of the elliptic tube the linearised flow in the frame of `∂/∂u` turns by `c t`. -/
theorem framedFlow_core (c t : ℝ) :
    framedFlow (EllipticTube.form c) (structureMap c) (fun p => frameU c p.1) (flow c) corePoint t =
      Complex.exp ((c * t : ℝ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ := by
  have hp : (flow c t corePoint : E3) = !₂[Real.cos t, Real.sin t, 0] := core_coe c t
  have hU : ∀ s : ℝ, frameU c (!₂[Real.cos s, Real.sin s, 0] : E3) =
      (1 / 2 : ℝ) • (!₂[Real.cos s, Real.sin s, 0] : E3) := fun s => by
    have hs : sq (!₂[Real.cos s, Real.sin s, 0] : E3) = 1 := by
      simp [EllipticTube.sq]
    ext i
    fin_cases i <;> simp [frameU, hs]
  have hZ : ∀ s : ℝ, frameZ c (!₂[Real.cos s, Real.sin s, 0] : E3) = !₂[0, 0, 1] := fun s => by
    have hs : sq (!₂[Real.cos s, Real.sin s, 0] : E3) = 1 := by
      simp [EllipticTube.sq]
    simp [frameZ, hs]
  have hc0 : (corePoint : E3) = !₂[Real.cos 0, Real.sin 0, 0] := by simp [corePoint]
  have hJ : ∀ (p : tube) (s : ℝ), (p : E3) = !₂[Real.cos s, Real.sin s, 0] →
      (show E3 from structureMap c p (frameU c p.1)) = !₂[0, 0, 1] := fun p s hs => by
    have h := coord_combination c p 1 0
    rw [one_smul, zero_smul, add_zero] at h
    refine (structureMap_apply c p _).trans ?_
    rw [h.1, h.2, one_smul, zero_smul, sub_zero, hs, hZ]
  ext z
  let y : tube := flow c t corePoint
  let w : E3 := Manifold3.flowDifferential (flow c) t corePoint
    (z.re • frameU c corePoint.1 +
      z.im • (show E3 from structureMap c corePoint (frameU c corePoint.1)))
  let D : E3 [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) (EllipticTube.form c) y
  let b : E3 := structureMap c y (frameU c y.1)
  have e1 : D.toContinuousLinearMap ![b, 0] 1 w = D ![b, w] :=
    congrArg D (by funext i; fin_cases i <;> rfl)
  have e2 : D.toContinuousLinearMap ![frameU c y.1, 0] 1 w = D ![frameU c y.1, w] :=
    congrArg D (by funext i; fin_cases i <;> rfl)
  have h : framedFlow (EllipticTube.form c) (structureMap c) (fun p => frameU c p.1) (flow c)
      corePoint t z = (-(D ![frameU c y.1, b])⁻¹ * D.toContinuousLinearMap ![b, 0] 1 w) • (1 : ℂ) +
        ((D ![frameU c y.1, b])⁻¹ * D.toContinuousLinearMap ![frameU c y.1, 0] 1 w) • Complex.I :=
    rfl
  have hb : b = !₂[0, 0, 1] := hJ y t hp
  have hy : frameU c y.1 = (1 / 2 : ℝ) • (!₂[Real.cos t, Real.sin t, 0] : E3) := by
    rw [show (y : E3) = !₂[Real.cos t, Real.sin t, 0] from hp, hU]
  have hw : w = (Real.cos (c * t) * (z.re / 2) - Real.sin (c * t) / 2 * z.im) •
      (!₂[Real.cos t, Real.sin t, 0] : E3) +
        (Real.sin (c * t) * z.re + Real.cos (c * t) * z.im) • (!₂[0, 0, 1] : E3) := by
    refine (flowDifferential_core c t _).trans ?_
    rw [show (show E3 from structureMap c corePoint (frameU c corePoint.1)) = !₂[0, 0, 1] from
      hJ corePoint 0 hc0, hc0, hU]
    ext i
    fin_cases i <;> simp <;> ring_nf <;> simp
  rw [h, e1, e2, hb, hy, hw]
  simp only [D]
  erw [extDeriv_form, extDeriv_form, extDeriv_form]
  have hd : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
    rw [← Real.cos_sq_add_sin_sq t]; ring
  have hq : EllipticTube.sq (!₂[Real.cos t, Real.sin t, 0] : E3) = 1 := by
    simp [EllipticTube.sq]
  rw [show (y : E3) = !₂[Real.cos t, Real.sin t, 0] from hp, hq]
  apply Complex.ext <;>
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul,
      -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_div, -Complex.ofReal_pow] <;>
    field_simp <;> ring

/-- At time `0` the linearised flow fixes the first vector of the frame. -/
theorem framedFlow_zero :
    framedFlow (EllipticTube.form 0) (EllipticTube.structureMap 0)
      (fun p => EllipticTube.frameU 0 p.1) (EllipticTube.flow 0)
      EllipticTube.corePoint 0 1 = 1 := by
  simp [framedFlow_core]

open EmbeddedContact.EllipticTube in
/-- A continuous field of three-space gives a continuous field on the tube. -/
theorem continuous_tubeSection {F : E3 → E3} (hF : ∀ p : tube, ContinuousAt F p.1) :
    Continuous (fun y : tube => (⟨y, F y.1⟩ : TangentBundle (𝓡 3) tube)) := by
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  rw [FiberBundle.continuousAt_totalSpace]
  refine ⟨continuousAt_id, (ContinuousAt.comp (hF y₀) continuous_subtype_val.continuousAt).congr
    ?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) y₀] with y hy
  show F y.1 = tangentCoordChange (𝓡 3) y y₀ y (F y.1)
  rw [Manifold.tangentCoordChange_opens]
  simp [tangentCoordChange]

open EmbeddedContact.EllipticTube in
/-- The field over `∂/∂u` is continuous. -/
theorem continuousOn_frameU (c : ℝ) {C : Set tube} :
    ContinuousOn (fun y : tube => (⟨y, frameU c y.1⟩ : TangentBundle (𝓡 3) tube)) C :=
  (continuous_tubeSection fun p => by
    have hs : EllipticTube.sq p.1 ≠ 0 := (sq_pos p).ne'
    have hR : ContinuousAt (reebField c) p.1 := by
      unfold reebField EllipticTube.sq at *
      fun_prop (disch := simp_all)
    unfold frameU
    unfold EllipticTube.sq at *
    fun_prop (disch := simp_all)).continuousOn

open EmbeddedContact.EllipticTube in
/-- The structure turns the field over `∂/∂u` to a continuous field. -/
theorem continuousOn_structureMap_frameU (c : ℝ) {C : Set tube} :
    ContinuousOn (fun y : tube =>
      (⟨y, structureMap c y (frameU c y.1)⟩ : TangentBundle (𝓡 3) tube)) C := by
  have e : ∀ y : tube, (show E3 from structureMap c y (frameU c y.1)) = frameZ c y.1 := fun y => by
    have h := coord_combination c y 1 0
    rw [one_smul, zero_smul, add_zero] at h
    refine (structureMap_apply c y _).trans ?_
    rw [h.1, h.2, one_smul, zero_smul, sub_zero]
  refine ((continuous_tubeSection (F := frameZ c) fun p => ?_).continuousOn).congr fun y _ =>
    congrArg (Bundle.TotalSpace.mk y) (e y)
  have hs : EllipticTube.sq p.1 ≠ 0 := (sq_pos p).ne'
  unfold frameZ reebField EllipticTube.sq at *
  fun_prop (disch := simp_all)

/-- A plane that turns at the speed `c` for the time `T`, not a whole number of times, has the
index `2⌊cT/2π⌋ + 1`. -/
theorem conleyZehnderIndex_turn {c T : ℝ} (hT : 0 ≤ T)
    (hc : ∀ n : ℤ, c * T / (2 * Real.pi) ≠ n) :
    Manifold3.conleyZehnderIndex (fun t => Complex.exp ((c * t : ℝ) * Complex.I) •
      ContinuousLinearMap.id ℝ ℂ) T = 2 * ⌊c * T / (2 * Real.pi)⌋ + 1 := by
  refine Manifold3.conleyZehnderIndex_eq_two_mul_add_one fun v hv => ?_
  rw [Manifold3.turns_eq hT (φ := fun t => c * t + Complex.arg v) (by fun_prop) fun t _ =>
    ⟨1, one_pos, ?_⟩]
  · rw [show (c * T + Complex.arg v - (c * 0 + Complex.arg v)) / (2 * Real.pi) =
      c * T / (2 * Real.pi) by ring]
    exact ⟨(Int.floor_le _).lt_of_ne' (hc _), Int.lt_floor_add_one _⟩
  · have hv' := Complex.norm_mul_exp_arg_mul_I v
    rw [hv, Complex.ofReal_one, one_mul] at hv'
    rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Complex.ofReal_add, add_mul,
      Complex.exp_add, hv', Complex.ofReal_one, one_mul]

/-- The turn by the angle `θ` fixes a non-zero vector only if it is a whole number of turns. -/
theorem eq_zero_of_turn_fixed {θ : ℝ} (h : ∀ n : ℤ, θ / (2 * Real.pi) ≠ n) {v : ℂ}
    (hv : (Complex.exp (θ * Complex.I) • ContinuousLinearMap.id ℝ ℂ) v = v) : v = 0 := by
  by_contra h0
  rw [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hv
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 ((mul_eq_right₀ h0).1 hv)
  have h1 := congrArg Complex.im hm
  simp at h1
  refine h m ?_
  rw [h1]
  field_simp

open EmbeddedContact.EllipticTube in
/-- In the elliptic tube the `k`-fold core has index `2⌊kc⌋ + 1`. -/
theorem hasOrbitIndex_core {c : ℝ} {k : ℕ} (hk : 0 < k) (hc : ∀ n : ℤ, (k : ℝ) * c ≠ n) :
    HasOrbitIndex (EllipticTube.form c) (structureMap c) (fun p => frameU c p.1)
      (range (core c)) k (2 * ⌊(k : ℝ) * c⌋ + 1) := by
  have e : c * (k * (2 * Real.pi)) / (2 * Real.pi) = k * c := by
    field_simp
  refine ⟨hk, ?_, ?_, continuousOn_frameU c, continuousOn_structureMap_frameU c, flow c, core c,
    2 * Real.pi, isReebFlow_flow c, isReebOrbit_core c, rfl, fun v hv => ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨(form_eq c _ _).trans (form_frameU c _), fun h => ?_⟩
    have h3 := (coord_combination c (core c t) 1 0).1
    rw [one_smul, zero_smul, add_zero] at h3
    have h2 : coordU c (core c t) (frameU c (core c t).1) = coordU c (core c t) (0 : E3) :=
      congrArg (fun v : E3 => coordU c (core c t) v) h
    rw [h3] at h2
    simp [coordU] at h2
  · intro y _
    refine ((isCompatibleStructure_form c).2.2.2 y (frameU c y.1)
      ((form_eq c y _).trans (form_frameU c y))).2 fun h => ?_
    have h3 := (coord_combination c y 1 0).1
    rw [one_smul, zero_smul, add_zero] at h3
    have h2 : coordU c y (frameU c y.1) = coordU c y (0 : E3) :=
      congrArg (fun v : E3 => coordU c y v) h
    rw [h3] at h2
    simp [coordU] at h2
  · rw [show core c 0 = corePoint from flow_zero c corePoint, framedFlow_core] at hv
    exact eq_zero_of_turn_fixed (fun m hm => hc m (e ▸ hm)) hv
  · rw [show core c 0 = corePoint from flow_zero c corePoint, funext (framedFlow_core c),
      conleyZehnderIndex_turn (by positivity) fun m hm => hc m (e ▸ hm), e]

section Cylinder

open Manifold3 EmbeddedContact.CurrentSanity EmbeddedContact.StandardTube

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The cylinder lies over the axis. -/
theorem map_cylinder_mem_axis {k : ℕ} {x : OnePoint ℂ} (hx : x ∈ (cylinder k).interior) :
    ((cylinder k).map x).2 ∈ range SaddleTube.axis := by
  obtain ⟨w, -, rfl⟩ := mem_interior_cylinder_iff.1 hx
  exact ⟨_, rfl⟩

theorem isEnd_saddleCylinder (s : ℝ) {x : OnePoint ℂ} (hx : x ∈ (cylinder 1).punctures) {σ : ℤˣ}
    {C : Set SolidTube} {k : ℕ} (h : (cylinder 1).IsEnd (SaddleTube.saddleForm 0) x σ C k) :
    (cylinder 1).IsEnd (SaddleTube.saddleForm s) x σ C k := by
  have hC : C = range SaddleTube.axis := by
    classical
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact (h.unique (isEnd_zero one_pos)).2.1
    · obtain rfl := Finset.mem_singleton.1 hx
      exact (h.unique (isEnd_infty one_pos)).2.1
  subst hC
  exact (SaddleStructure.isEnd_iff_standard s).2 h

theorem isCurve_saddleCylinder (s : ℝ) :
    (cylinder 1).IsCurve (SaddleTube.saddleForm s) (SaddleStructure.structureMap s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := isCurve_cylinder
  refine ⟨h1, h2, h3, h4, h5, fun x hx =>
    (SaddleStructure.isHolomorphicAt_iff_standard s (map_cylinder_mem_axis hx)).2 (h6 x hx),
    fun x hx => ?_, h8⟩
  obtain ⟨σ, C, k, h⟩ := h7 x hx
  exact ⟨σ, C, k, isEnd_saddleCylinder s hx h⟩

theorem hasEnds_saddleCylinder (s : ℝ) :
    (cylinder 1).HasEnds (SaddleTube.saddleForm s) (Finsupp.single (range SaddleTube.axis) 1)
      (Finsupp.single (range SaddleTube.axis) 1) := by
  obtain ⟨σ, C, k, hσ, hp, hm⟩ := hasEnds_cylinder (k := 1) one_pos
  exact ⟨σ, C, k, fun z hz => isEnd_saddleCylinder s hz (hσ z hz), hp, hm⟩

theorem parametrises_saddleCylinder (s : ℝ) {d : ℕ} (hd : d ≠ 0) :
    Parametrises (SaddleTube.saddleForm s) (SaddleStructure.structureMap s)
      (Finsupp.single (range SaddleTube.axis) d) (Finsupp.single (range SaddleTube.axis) d)
      (Finsupp.single (univ ×ˢ range SaddleTube.axis) d) (fun _ => cylinder 1) := by
  have hs : (Finsupp.single (univ ×ˢ range SaddleTube.axis) d :
      Set (ℝ × SolidTube) →₀ ℕ).support = {univ ×ˢ range SaddleTube.axis} :=
    Finsupp.support_single _ hd
  refine ⟨fun _ => isCurve_saddleCylinder s, (parametrises_cylinder hd).1.image_eq,
    fun _ => Finsupp.single (range SaddleTube.axis) 1,
    fun _ => Finsupp.single (range SaddleTube.axis) 1, fun _ => hasEnds_saddleCylinder s, ?_, ?_⟩
  all_goals
    refine ((Finset.sum_coe_sort (Finsupp.single (univ ×ˢ range SaddleTube.axis) d).support
      fun S => (Finsupp.single (univ ×ˢ range SaddleTube.axis) d) S • _).trans ?_).symm
    rw [hs, Finset.sum_singleton, Finsupp.single_eq_same, Finsupp.smul_single, smul_eq_mul,
      mul_one]

/-- The field frames the contact planes over both ends of the cylinder. -/
theorem isFramedSurface_cylinder (s : ℝ) :
    IsFramedSurface (SaddleTube.saddleForm s) (SaddleStructure.field s) (cylinder 1) := by
  obtain ⟨hc, ht, -, hman, hsm, -, hend, -⟩ := isCurve_saddleCylinder s
  refine ⟨hman, hc, ht, hsm, fun p hp => ?_⟩
  obtain ⟨σ, C, m, h⟩ := hend p hp
  exact ⟨σ, C, m, h,
    fun y _ => ⟨SaddleStructure.saddleForm_field s y, SaddleStructure.field_ne_zero s y⟩,
    fun _ _ => (SaddleStructure.contMDiff_field s).continuous.continuousAt⟩

theorem hasRelativeChernNumber_cylinder (s : ℝ) :
    HasRelativeChernNumber (SaddleTube.saddleForm s) (SaddleStructure.field s) (cylinder 1) 0 := by
  refine ⟨isFramedSurface_cylinder s, fun z => SaddleStructure.field s ((cylinder 1).map z).2, ∅,
    isCompact_empty, empty_subset _, ?_,
    fun z _ => SaddleStructure.saddleForm_field s _, fun z _ => rfl, ∅, ?_, by simp, by simp⟩
  · exact (SaddleStructure.contMDiff_field s).comp_contMDiffOn
      (contMDiff_snd.comp_contMDiffOn isCurve_cylinder.2.2.2.2.1)
  · rw [Finset.coe_empty]
    exact (Set.eq_empty_iff_forall_notMem.2 fun z hz =>
      SaddleStructure.field_ne_zero s _ hz.2).symm

theorem hasRelativeIntersection_cylinder (s : ℝ) :
    HasRelativeIntersection (SaddleTube.saddleForm s) (SaddleStructure.field s) (cylinder 1)
      (cylinder 1) 0 := by
  refine ⟨isFramedSurface_cylinder s, isFramedSurface_cylinder s, SaddleStructure.push s,
    SaddleStructure.contMDiff_push s, SaddleStructure.push_zero s,
    SaddleStructure.hasMFDerivAt_push s, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hf := isCurve_cylinder.2.2.2.2.1
  have hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun z => (((cylinder 1).map z).1, SaddleStructure.push s ε ((cylinder 1).map z).2))
      (cylinder 1).interior :=
    (contMDiff_fst.comp_contMDiffOn hf).prodMk
      (((SaddleStructure.contMDiff_push s).comp
        (contMDiff_const.prodMk contMDiff_id)).comp_contMDiffOn
        (contMDiff_snd.comp_contMDiffOn hf))
  refine ⟨fun z => (((cylinder 1).map z).1, SaddleStructure.push s ε ((cylinder 1).map z).2), ∅,
    ⟨hg, ∅, fun _ z => (((cylinder 1).map z).1, SaddleStructure.push s ε ((cylinder 1).map z).2),
      isCompact_empty, empty_subset _, hg.continuousOn.comp continuousOn_snd fun _ hq => hq.2,
      fun _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ => rfl⟩, ?_, by simp, by simp⟩
  rw [Finset.coe_empty]
  refine (Set.eq_empty_iff_forall_notMem.2 fun r hr => ?_).symm
  obtain ⟨⟨h1, h2⟩, h⟩ := hr
  obtain ⟨a, ha⟩ := map_cylinder_mem_axis h1
  obtain ⟨c, hc⟩ := map_cylinder_mem_axis h2
  have hx := congrArg (fun v : ℝ × SolidTube => v.2.1.1) h
  simp only [← ha, ← hc, SaddleStructure.push_axis] at hx
  simp [SaddleTube.axis] at hx
  linarith

/-- The path `t ↦ diag(exp (s t), exp (-s t))`. -/
def saddlePath (s t : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight ((Real.exp (s * t) : ℝ) : ℂ) +
    Complex.imCLM.smulRight ((Real.exp (-(s * t)) : ℝ) * Complex.I)

theorem saddlePath_apply (s t : ℝ) (z : ℂ) :
    saddlePath s t z = (Real.exp (s * t) * z.re : ℝ) +
      (Real.exp (-(s * t)) * z.im : ℝ) * Complex.I := by
  simp [saddlePath, Complex.real_smul]
  ring

/-- A non-zero `s` leaves no vector fixed after a non-zero time. -/
theorem eq_zero_of_saddlePath {s T : ℝ} (hs : s ≠ 0) (hT : T ≠ 0) {w : ℂ}
    (hw : saddlePath s T w = w) : w = 0 := by
  have h1 : Real.exp (s * T) ≠ 1 := fun e => mul_ne_zero hs hT ((Real.exp_eq_one_iff _).1 e)
  have h2 : Real.exp (-(s * T)) ≠ 1 := fun e =>
    neg_ne_zero.2 (mul_ne_zero hs hT) ((Real.exp_eq_one_iff _).1 e)
  refine Complex.ext ?_ ?_
  · have h := congrArg Complex.re hw
    simp [saddlePath, -Complex.ofReal_exp] at h
    by_contra hx
    exact h1 (mul_left_cancel₀ hx (by linarith))
  · have h := congrArg Complex.im hw
    simp [saddlePath, -Complex.ofReal_exp] at h
    by_contra hx
    exact h2 (mul_left_cancel₀ hx (by linarith))

theorem conleyZehnderIndex_saddlePath {s T : ℝ} (hs : s ≠ 0) (hT : 0 < T) :
    conleyZehnderIndex (saddlePath s) T = 0 := by
  have hre : ∀ t z, (saddlePath s t z).re = Real.exp (s * t) * z.re := fun t z => by
    simp [saddlePath, -Complex.ofReal_exp, mul_comm]
  have him : ∀ t z, (saddlePath s t z).im = Real.exp (-(s * t)) * z.im := fun t z => by
    simp [saddlePath, -Complex.ofReal_exp, mul_comm]
  have hc : Continuous (saddlePath s) := by
    unfold saddlePath
    fun_prop
  refine (conleyZehnderIndex_eq_two_mul hT.le hc.continuousOn (fun t _ z w h => ?_) ?_ ?_
    (fun _ hw => eq_zero_of_saddlePath hs hT.ne' hw) (k := 0) (v := 1) norm_one ?_).trans
    (mul_zero _)
  · refine Complex.ext ?_ ?_
    · simpa [hre, (Real.exp_pos (s * t)).ne'] using congrArg Complex.re h
    · simpa [him, (Real.exp_pos (-(s * t))).ne'] using congrArg Complex.im h
  · ext z
    simp [saddlePath_apply]
  · rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, saddlePath, -Complex.ofReal_exp, ← Real.exp_add]
  · rw [turns_eq hT.le (φ := fun _ => 0) continuousOn_const fun t _ =>
      ⟨Real.exp (s * t), Real.exp_pos _, by simp [saddlePath_apply]⟩]
    simp

/-- Over the axis the frame is made of the first two coordinate vectors. -/
theorem frame_axis (s : ℝ) {q : SolidTube} (hq : q.1 = ((0 : ℝ), (0 : ℝ))) :
    (show E3 from SaddleStructure.field s q) = !₂[1, 0, 0] ∧
      (show E3 from SaddleStructure.structureMap s q (SaddleStructure.field s q)) =
        !₂[0, 1, 0] := by
  have h1 : (show E3 from SaddleStructure.field s q) = !₂[1, 0, 0] := by
    simp [SaddleStructure.field, SaddleStructure.fieldUpstairs, hq]
  refine ⟨h1, (SaddleStructure.structureMap_apply s q _).trans ?_⟩
  rw [show SaddleStructure.field s q = (!₂[1, 0, 0] : E3) from h1]
  simp [hq]
  rfl

/-- At any point of the axis of the saddle the linearised flow is the diagonal path. -/
theorem framedFlow_saddle (s c : ℝ) :
    framedFlow (SaddleTube.saddleForm s) (SaddleStructure.structureMap s) (SaddleStructure.field s)
      (SaddleTube.flow s) (SaddleTube.axis c) = saddlePath s := by
  funext t
  ext z
  let y : SolidTube := SaddleTube.flow s t (SaddleTube.axis c)
  have hy : y.1 = ((0 : ℝ), (0 : ℝ)) := by simp [y, SaddleTube.flow, SaddleTube.axis]
  let D : E3 [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) (SaddleTube.saddleForm s) y
  let a : E3 := SaddleStructure.field s y
  let b : E3 := (SaddleStructure.structureMap s) y (SaddleStructure.field s y)
  let w : E3 := Manifold3.flowDifferential (SaddleTube.flow s) t (SaddleTube.axis c)
    (z.re • (show E3 from SaddleStructure.field s (SaddleTube.axis c)) +
      z.im • (show E3 from (SaddleStructure.structureMap s) (SaddleTube.axis c)
        (SaddleStructure.field s (SaddleTube.axis c))))
  have e1 : D.toContinuousLinearMap ![b, 0] 1 w = D ![b, w] :=
    congrArg D (by funext i; fin_cases i <;> rfl)
  have e2 : D.toContinuousLinearMap ![a, 0] 1 w = D ![a, w] :=
    congrArg D (by funext i; fin_cases i <;> rfl)
  have h : framedFlow (SaddleTube.saddleForm s) (SaddleStructure.structureMap s)
      (SaddleStructure.field s)
      (SaddleTube.flow s) (SaddleTube.axis c) t z =
      (-(D ![a, b])⁻¹ * D.toContinuousLinearMap ![b, 0] 1 w) • (1 : ℂ) +
        ((D ![a, b])⁻¹ * D.toContinuousLinearMap ![a, 0] 1 w) • Complex.I := rfl
  obtain ⟨hax, hbx⟩ := frame_axis s (q := SaddleTube.axis c) rfl
  have hw : w = !₂[Real.exp (s * t) * z.re, Real.exp (-(s * t)) * z.im, 0] := by
    refine (SaddleTube.mfderiv_flow s t _ _).trans ?_
    rw [hax, hbx]
    simp
  rw [h, e1, e2, hw, show a = !₂[1, 0, 0] from (frame_axis s hy).1,
    show b = !₂[0, 1, 0] from (frame_axis s hy).2, saddlePath_apply]
  simp only [D]
  erw [SaddleTube.extDeriv_saddleForm, SaddleTube.extDeriv_saddleForm,
    SaddleTube.extDeriv_saddleForm]
  simp [hy]

/-- The frame of the axis is positive. -/
theorem isFrameOn_axis (s : ℝ) :
    IsFrameOn (SaddleTube.saddleForm s) (SaddleStructure.field s) (range SaddleTube.axis) ∧
      ∀ y ∈ range SaddleTube.axis, 0 < Manifold.extDeriv (𝓡 3) (SaddleTube.saddleForm s) y
        ![SaddleStructure.field s y,
          SaddleStructure.structureMap s y (SaddleStructure.field s y)] :=
  ⟨fun y _ => ⟨SaddleStructure.saddleForm_field s y, SaddleStructure.field_ne_zero s y⟩,
    fun y _ => ((SaddleStructure.isCompatibleStructure_structureMap s).2.2.2 y _
      (SaddleStructure.saddleForm_field s y)).2 (SaddleStructure.field_ne_zero s y)⟩

/-- Example: the hyperbolic axis of the saddle has index `0` in every multiplicity, whichever
flow, starting point and period are used. -/
theorem hasOrbitIndex_saddle_iff {s : ℝ} (hs : s ≠ 0) {k : ℕ} (hk : 0 < k) (n : ℤ) :
    HasOrbitIndex (SaddleTube.saddleForm s) (SaddleStructure.structureMap s)
      (SaddleStructure.field s) (range SaddleTube.axis) k n ↔ n = 0 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  constructor
  · rintro ⟨-, -, -, -, -, φ, γ, T, hφ, hγ, -, -, h⟩
    obtain rfl := (ReebOrbitSanity.isReebFlow_saddle_iff s φ).1 hφ
    obtain ⟨rfl, c, rfl⟩ := ReebOrbitSanity.eq_axis_of_isReebOrbit hs hγ
    simp only [add_zero] at h
    rw [framedFlow_saddle, mul_one, conleyZehnderIndex_saddlePath hs hk'] at h
    exact h.symm
  · rintro rfl
    refine ⟨hk, (isFrameOn_axis s).1, (isFrameOn_axis s).2,
      (SaddleStructure.contMDiff_field s).continuous.continuousOn,
      (SaddleStructure.contMDiff_turnedField s).continuous.continuousOn,
      SaddleTube.flow s, SaddleTube.axis, 1, ReebOrbitSanity.isReebFlow_flow s,
      ReebOrbitSanity.isReebOrbit_axis s, rfl, fun v hv => ?_, ?_⟩
    · rw [framedFlow_saddle, mul_one] at hv
      exact eq_zero_of_saddlePath hs hk'.ne' hv
    · rw [framedFlow_saddle, mul_one, conleyZehnderIndex_saddlePath hs hk']

/-- Non-example: when `s` is zero every cover of the axis is degenerate, so none has an index. -/
theorem not_hasOrbitIndex_flat (k : ℕ) (n : ℤ) :
    ¬ HasOrbitIndex (SaddleTube.saddleForm 0) (SaddleStructure.structureMap 0)
      (SaddleStructure.field 0) (range SaddleTube.axis) k n := by
  rintro ⟨-, -, -, -, -, φ, γ, T, hφ, -, hC, h, -⟩
  obtain rfl := (ReebOrbitSanity.isReebFlow_saddle_iff 0 φ).1 hφ
  obtain ⟨c, hc⟩ : γ 0 ∈ range SaddleTube.axis := hC ▸ mem_range_self 0
  refine one_ne_zero (h 1 ?_)
  rw [← hc, framedFlow_saddle]
  simp [saddlePath_apply]

/-- Example: for a nondegenerate saddle the cylinder over the closed orbit with any multiplicity
has ECH index `0`. -/
theorem hasECHIndex_cylinder {s : ℝ} (hs : s ≠ 0) {d : ℕ} (hd : d ≠ 0) :
    HasECHIndex (SaddleTube.saddleForm s) (SaddleStructure.structureMap s)
      (Finsupp.single (range SaddleTube.axis) d) (Finsupp.single (range SaddleTube.axis) d)
      (Finsupp.single (univ ×ˢ range SaddleTube.axis) d) 0 := by
  refine ⟨SaddleStructure.isCompatibleStructure_structureMap s, SaddleStructure.field s,
    SaddleStructure.contMDiff_field s, SaddleStructure.saddleForm_field s,
    fun _ => cylinder 1, parametrises_saddleCylinder s hd, fun _ => 0, fun _ _ => 0,
    fun _ _ => 0, fun _ => hasRelativeChernNumber_cylinder s,
    fun _ _ => hasRelativeIntersection_cylinder s,
    fun C hC k hk => ?_, by simp [indexValue, coverSum]⟩
  obtain rfl : C = range SaddleTube.axis := by
    simpa [Finsupp.support_single _ hd] using hC
  exact (hasOrbitIndex_saddle_iff hs (Finset.mem_Icc.1 hk).1 0).2 rfl

/-- The field of the axis, doubled at one point. -/
def brokenField : (q : SolidTube) → TangentSpace (𝓡 3) q :=
  open Classical in
  fun q => if q = SaddleTube.axis 0 then (2 : ℝ) • SaddleStructure.field 1 q
    else SaddleStructure.field 1 q

/-- A section over the axis that is constant but for one point, where it is doubled, is not
continuous. -/
theorem not_continuousOn_doubled {F G : (q : SolidTube) → TangentSpace (𝓡 3) q} {v : E3}
    (hv : v ≠ 0) (hF : ∀ c, (show E3 from F (SaddleTube.axis c)) = v)
    (hG : ∀ q ≠ SaddleTube.axis 0, G q = F q)
    (hG0 : G (SaddleTube.axis 0) = (2 : ℝ) • F (SaddleTube.axis 0)) :
    ¬ ContinuousOn (fun q => (⟨q, G q⟩ : TangentBundle (𝓡 3) SolidTube))
      (range SaddleTube.axis) := by
  intro hc
  let a : ℕ → SolidTube := fun i => SaddleTube.axis (1 / (i + 2 : ℝ))
  let q₀ : SolidTube := SaddleTube.axis 0
  have ha0 : ∀ i, a i ≠ q₀ := fun i e => by
    have h1 : (1 : ℝ) / (i + 2) ∈ Ico (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith [i.cast_nonneg (α := ℝ)]⟩
    have h2 := SaddleTube.axis_injOn h1 ⟨le_rfl, one_pos⟩ e
    simp at h2
    linarith [i.cast_nonneg (α := ℝ)]
  have hcont : Continuous SaddleTube.axis :=
    continuous_const.prodMk (AddCircle.continuous_mk' 1)
  have ha : Tendsto a atTop (𝓝[range SaddleTube.axis] q₀) :=
    tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto 0).comp
      ((tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))),
      Eventually.of_forall fun _ => mem_range_self _⟩
  have h := ((FiberBundle.continuousWithinAt_totalSpace E3 _).1
    (hc q₀ (mem_range_self 0))).2.tendsto.comp ha
  have hsrc := (tendsto_nhdsWithin_iff.1 ha).1.eventually
    (extChartAt_source_mem_nhds (I := 𝓡 3) q₀)
  have hlim : Tendsto (fun i => (show E3 from F (a i))) atTop
      (𝓝 (show E3 from tangentCoordChange (𝓡 3) q₀ q₀ q₀ (G q₀))) := by
    refine h.congr' ?_
    filter_upwards [hsrc] with i hi
    show tangentCoordChange (𝓡 3) (a i) q₀ (a i) (G (a i)) = _
    rw [SolidTube.tangentCoordChange_eq_id (mem_extChartAt_source _) hi, hG _ (ha0 i)]
    rfl
  have h' := tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun i => (hF _).symm)
  rw [SolidTube.tangentCoordChange_eq_id (mem_extChartAt_source q₀) (mem_extChartAt_source q₀),
    hG0] at h'
  have h'' : (2 : ℝ) • (show E3 from F q₀) = v := h'
  rw [hF, two_smul, add_eq_left] at h''
  exact hv h''

/-- Non-example: a frame that jumps along the orbit gives no index. -/
theorem not_hasOrbitIndex_brokenField (n : ℤ) :
    ¬ HasOrbitIndex (SaddleTube.saddleForm 1) (SaddleStructure.structureMap 1) brokenField
      (range SaddleTube.axis) 1 n := by
  rintro ⟨-, -, -, hc, -⟩
  refine not_continuousOn_doubled (F := SaddleStructure.field 1) (G := brokenField)
    (v := !₂[1, 0, 0]) (fun h => ?_) (fun c => ?_) (fun q hq => if_neg hq) (if_pos rfl) hc
  · simpa using congrArg (fun v : E3 => v 0) h
  · simp [SaddleStructure.field, SaddleStructure.fieldUpstairs, SaddleTube.axis]

/-- The structure of the saddle tube, doubled at one point of the axis. -/
def brokenStructure (q : SolidTube) : TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q :=
  open Classical in
  if q = SaddleTube.axis 0 then (2 : ℝ) • SaddleStructure.structureMap 1 q
    else SaddleStructure.structureMap 1 q

/-- Non-example: nor does a frame whose second vector jumps along the orbit. -/
theorem not_hasOrbitIndex_brokenStructure (n : ℤ) :
    ¬ HasOrbitIndex (SaddleTube.saddleForm 1) brokenStructure (SaddleStructure.field 1)
      (range SaddleTube.axis) 1 n := by
  rintro ⟨-, -, -, -, hc, -⟩
  refine not_continuousOn_doubled (v := !₂[0, 1, 0])
    (F := fun q => SaddleStructure.structureMap 1 q (SaddleStructure.field 1 q))
    (G := fun q => brokenStructure q (SaddleStructure.field 1 q)) (fun h => ?_) (fun c => ?_)
    (fun q hq => ?_) ?_ hc
  · simpa using congrArg (fun v : E3 => v 1) h
  · refine (SaddleStructure.structureMap_apply 1 _ _).trans (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [SaddleStructure.field, SaddleStructure.fieldUpstairs, SaddleTube.axis]
  · exact congrArg (fun L : TangentSpace (𝓡 3) q →L[ℝ] TangentSpace (𝓡 3) q =>
      L (SaddleStructure.field 1 q)) (if_neg hq)
  · exact congrArg (fun L : TangentSpace (𝓡 3) (SaddleTube.axis 0) →L[ℝ]
      TangentSpace (𝓡 3) (SaddleTube.axis 0) => L (SaddleStructure.field 1 _)) (if_pos rfl)

/-- A field that vanishes on the axis gives no relative Chern number for a cylinder whose ends
approach the axis, though it has no zero on the cylinder. -/
theorem not_hasRelativeChernNumber_vanishing (c : ℤ) :
    ¬ HasRelativeChernNumber (SaddleTube.saddleForm 0) ShiftedCylinder.field
      ShiftedCylinder.curve c := by
  rintro ⟨⟨-, -, -, -, h⟩, -⟩
  classical
  obtain ⟨σ, C, m, ⟨-, γ, T, a, -, rfl, -, hW⟩, hC⟩ := h ((0 : ℂ) : OnePoint ℂ)
    (show ((0 : ℂ) : OnePoint ℂ) ∈ ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Finset (OnePoint ℂ))
      by simp)
  have hne : γ a ≠ SaddleTube.axis 0 := fun e => (hC.1 (γ a) ⟨a, rfl⟩).2 <| by
    rw [e]
    show (!₂[_, _, _] : E3) = 0
    ext i
    fin_cases i <;> simp [SaddleTube.axis]
  have : RegularSpace SolidTube := inferInstanceAs (RegularSpace ((ℝ × ℝ) × UnitAddCircle))
  obtain ⟨F, hF, hFc, hFsub⟩ := exists_mem_nhds_isClosed_subset
    (isOpen_compl_singleton.mem_nhds (show SaddleTube.axis 0 ∈
      ({γ a}ᶜ : Set SolidTube) from hne.symm))
  have hopen : (F ×ˢ {γ a})ᶜ ∈ 𝓝ˢ (diagonal SolidTube) :=
    (hFc.prod isClosed_singleton).isOpen_compl.mem_nhdsSet.2 fun x hx hx' =>
      hFsub hx'.1 ((mem_diagonal_iff.1 hx).trans hx'.2)
  have h1 := (hW _ hopen).and
    (ShiftedCylinder.tendsto_shiftedMap.eventually_mem hF)
  obtain ⟨r, hr, hr'⟩ := h1.exists
  refine hr 0 ⟨?_, by simp⟩
  have he : ShiftedCylinder.curve.endPoint ((0 : ℂ) : OnePoint ℂ) σ (r, 0)
      = ((r : ℂ) : OnePoint ℂ) := by
    show Canon.Models.RiemannSphereOnePoint.chartZero.symm
      (Canon.Models.RiemannSphereOnePoint.chartZero ((0 : ℂ) : OnePoint ℂ) +
        (r : ℂ) * Complex.exp (-((σ : ℤ) : ℂ) * (2 * Real.pi * 0 : ℝ) * Complex.I)) = _
    simp [Canon.Models.RiemannSphereOnePoint.chartZero_coe,
      Canon.Models.RiemannSphereOnePoint.chartZero_symm_apply]
  rw [he]
  exact hr'

/-- The zero field gives no intersection number with the cylinder in the second place. -/
theorem not_hasRelativeIntersection_right (q : ℤ) :
    ¬ HasRelativeIntersection (SaddleTube.saddleForm 0) (fun _ => 0) ShiftedCylinder.farPoint
      ShiftedCylinder.curve q := by
  rintro ⟨-, ⟨-, -, -, -, h⟩, -⟩
  classical
  obtain ⟨σ, C, m, ⟨-, γ, T, a, -, rfl, -, -⟩, hC⟩ := h OnePoint.infty
    (show OnePoint.infty ∈ ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Finset (OnePoint ℂ))
      by simp)
  exact (hC.1 (γ a) ⟨a, rfl⟩).2 rfl

/-- The zero field gives no intersection number with the cylinder in the first place. -/
theorem not_hasRelativeIntersection_left (q : ℤ) :
    ¬ HasRelativeIntersection (SaddleTube.saddleForm 0) (fun _ => 0) ShiftedCylinder.curve
      ShiftedCylinder.farPoint q := by
  rintro ⟨⟨-, -, -, -, h⟩, -⟩
  classical
  obtain ⟨σ, C, m, ⟨-, γ, T, a, -, rfl, -, -⟩, hC⟩ := h OnePoint.infty
    (show OnePoint.infty ∈ ({((0 : ℂ) : OnePoint ℂ), OnePoint.infty} : Finset (OnePoint ℂ))
      by simp)
  exact (hC.1 (γ a) ⟨a, rfl⟩).2 rfl

/-- A curve of the whole line without punctures comes from no compact surface, so it has no
relative Chern number. -/
theorem not_hasRelativeChernNumber_constant (c : ℤ) :
    ¬ HasRelativeChernNumber (M := EuclideanSpace ℝ (Fin 3)) (radialForm (fun _ => 1) (fun _ => 1))
      (fun p => !₂[1, 0, p 1])
      { Domain := ℂ, punctures := ∅, map := fun _ => ((0 : ℝ), 0) } c := by
  rintro ⟨⟨-, h, -⟩, -⟩
  exact noncompact_univ ℂ (@CompactSpace.isCompact_univ ℂ _ h)

open EmbeddedContact.EllipticTube in
/-- Without an orientation of the frame there is no index: the zero map is no `J` for one. -/
theorem not_hasOrbitIndex_degenerate (n : ℤ) :
    ¬ HasOrbitIndex (EllipticTube.form 0) (fun _ => 0) (fun p => frameU 0 p.1)
      (range (core 0)) 1 n := fun h => by
  have h1 := h.2.2.1 _ ⟨0, rfl⟩
  simp at h1
  exact lt_irrefl 0 (h1.trans_eq (ContinuousAlternatingMap.map_coord_zero _ (1 : Fin 2) rfl))

/-- A multiplicity of zero, a vanishing field and the Reeb field give no index on the axis. -/
theorem not_hasOrbitIndex (n : ℤ) :
    ¬ HasOrbitIndex (SaddleTube.saddleForm 1) (SaddleStructure.structureMap 1)
        (SaddleStructure.field 1) (range SaddleTube.axis) 0 n ∧
      ¬ HasOrbitIndex (SaddleTube.saddleForm 1) (SaddleStructure.structureMap 1) (fun _ => 0)
        (range SaddleTube.axis) 1 n ∧
      ¬ HasOrbitIndex (SaddleTube.saddleForm 1) (SaddleStructure.structureMap 1)
        (SaddleTube.reebVector 1) (range SaddleTube.axis) 1 n := by
  refine ⟨fun h => lt_irrefl 0 h.1, fun h => (h.2.1 _ ⟨0, rfl⟩).2 rfl, fun h => ?_⟩
  have h1 := (h.2.1 _ ⟨0, rfl⟩).1
  rw [(SaddleTube.reebVector_spec 1 (SaddleTube.axis 0)).1] at h1
  exact one_ne_zero h1

/-- Along the axis of a twist form the linearised flow turns backwards at the speed `c`. -/
theorem framedFlow_twist (c s t : ℝ) :
    framedFlow (TwistTube.twistForm c) (SaddleStructure.structureMap 0) (SaddleStructure.field 0)
      (TwistTube.flow c) (SaddleTube.axis s) t =
        Complex.exp ((-c * t : ℝ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ := by
  ext z
  let y : SolidTube := TwistTube.flow c t (SaddleTube.axis s)
  have hy : y.1 = ((0 : ℝ), (0 : ℝ)) := by simp [y, TwistTube.flow, SaddleTube.axis]
  let D : E3 [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) (TwistTube.twistForm c) y
  let a : E3 := SaddleStructure.field 0 y
  let b : E3 := (SaddleStructure.structureMap 0) y (SaddleStructure.field 0 y)
  let w : E3 := Manifold3.flowDifferential (TwistTube.flow c) t (SaddleTube.axis s)
    (z.re • (show E3 from SaddleStructure.field 0 (SaddleTube.axis s)) +
      z.im • (show E3 from (SaddleStructure.structureMap 0) (SaddleTube.axis s)
        (SaddleStructure.field 0 (SaddleTube.axis s))))
  have e : ∀ u : E3, D.toContinuousLinearMap ![u, 0] 1 w = D ![u, w] := fun u =>
    congrArg D (by funext i; fin_cases i <;> rfl)
  have h : framedFlow (TwistTube.twistForm c) (SaddleStructure.structureMap 0)
      (SaddleStructure.field 0) (TwistTube.flow c) (SaddleTube.axis s) t z =
      (-(D ![a, b])⁻¹ * D.toContinuousLinearMap ![b, 0] 1 w) • (1 : ℂ) +
        ((D ![a, b])⁻¹ * D.toContinuousLinearMap ![a, 0] 1 w) • Complex.I := rfl
  obtain ⟨hax, hbx⟩ := frame_axis 0 (q := SaddleTube.axis s) rfl
  have hw : w = !₂[Real.cos (c * t) * z.re + Real.sin (c * t) * z.im,
      -Real.sin (c * t) * z.re + Real.cos (c * t) * z.im, 0] := by
    refine (TwistTube.mfderiv_flow c t _ _).trans ?_
    rw [hax, hbx]
    simp
  have hD : ∀ u v : E3, D ![u, v] = u 0 * v 1 - u 1 * v 0 := fun u v =>
    (TwistTube.extDeriv_twistForm _ _ u v).trans (by simp [hy])
  rw [h, e, e, hD, hD, hD, hw, show a = !₂[1, 0, 0] from (frame_axis 0 hy).1,
    show b = !₂[0, 1, 0] from (frame_axis 0 hy).2]
  apply Complex.ext <;>
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, -Complex.ofReal_mul,
      -Complex.ofReal_cos, -Complex.ofReal_sin, -Complex.ofReal_neg, add_comm]

/-- Example: in a twist form the `k`-fold cover of the axis has an index exactly when it does not
turn a whole number of times.  For `c = π` the axis has the index `-1` and its double cover none. -/
theorem hasOrbitIndex_twist_iff (c : ℝ) {k : ℕ} (hk : 0 < k) (n : ℤ) :
    HasOrbitIndex (TwistTube.twistForm c) (SaddleStructure.structureMap 0)
      (SaddleStructure.field 0) (range SaddleTube.axis) k n ↔
        (∀ m : ℤ, -c * k / (2 * Real.pi) ≠ m) ∧ n = 2 * ⌊-c * k / (2 * Real.pi)⌋ + 1 := by
  constructor
  · rintro ⟨-, -, -, -, -, φ, γ, T, hφ, hγ, hC, h, h'⟩
    obtain rfl := (ReebOrbitSanity.isReebFlow_twist_iff c φ).1 hφ
    obtain ⟨s, hs⟩ : γ 0 ∈ range SaddleTube.axis := hC ▸ mem_range_self 0
    have hflow : γ = fun t => SaddleTube.axis (s + t) := by
      refine (Reeb.trajectory_eq (TwistTube.isContactForm_twistForm c) hφ hγ.2.1 (hφ.2.2 (γ 0))
        (t₀ := 0) (hφ.2.1 (γ 0)).symm).trans (funext fun t => ?_)
      rw [← hs]
      refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp [SaddleTube.axis, TwistTube.flow]
    obtain ⟨m, rfl⟩ : ∃ m : ℤ, T = m := by
      have hT := congrArg (fun q : SolidTube => q.2) (hγ.2.2.1 0)
      simp only [hflow, SaddleTube.axis, zero_add, AddCircle.coe_add, AddCircle.coe_zero, add_zero,
        add_eq_left] at hT
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).1 hT
      exact ⟨m, by simpa using hm.symm⟩
    have hm : (0 : ℤ) < m := by exact_mod_cast hγ.1
    obtain rfl : m = 1 := by
      by_contra h1
      refine zero_ne_one (hγ.2.2.2 (⟨le_rfl, hγ.1⟩ : (0 : ℝ) ∈ Ico (0 : ℝ) m)
        (⟨zero_le_one, by exact_mod_cast (by omega : 1 < m)⟩ : (1 : ℝ) ∈ Ico (0 : ℝ) m) ?_)
      rw [hflow]
      exact Prod.ext rfl (by simp [SaddleTube.axis])
    rw [← hs, funext (framedFlow_twist c s), Int.cast_one, mul_one] at h h'
    have hn : ∀ m : ℤ, -c * k / (2 * Real.pi) ≠ m := fun m hm => one_ne_zero (h 1 ?_)
    · exact ⟨hn, h'.symm.trans (conleyZehnderIndex_turn k.cast_nonneg hn)⟩
    · have e : -c * k = m * (2 * Real.pi) := by rw [← hm]; field_simp
      have e1 : Complex.exp ((-c * k : ℝ) * Complex.I) = 1 :=
        Complex.exp_eq_one_iff.2 ⟨m, by rw [e]; push_cast; ring⟩
      show (Complex.exp ((-c * k : ℝ) * Complex.I) • ContinuousLinearMap.id ℝ ℂ) 1 = 1
      rw [e1, one_smul]
      rfl
  · rintro ⟨hn, rfl⟩
    refine ⟨hk, ?_, ?_, (SaddleStructure.contMDiff_field 0).continuous.continuousOn,
      (SaddleStructure.contMDiff_turnedField 0).continuous.continuousOn,
      TwistTube.flow c, SaddleTube.axis, 1, ReebOrbitSanity.isReebFlow_twist c,
      ReebOrbitSanity.isReebOrbit_axis_twist c, rfl, fun v hv => ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      refine ⟨(TwistTube.twistForm_apply c _ _).trans ?_, SaddleStructure.field_ne_zero 0 _⟩
      have h2 := congrArg (fun v : E3 => v 2) (frame_axis 0 (q := SaddleTube.axis t) rfl).1
      simpa [SaddleTube.axis] using h2
    · rintro _ ⟨t, rfl⟩
      have h2 := congrArg₂ (fun u v : E3 => u 0 * v 1 - u 1 * v 0)
        (frame_axis 0 (q := SaddleTube.axis t) rfl).1 (frame_axis 0 (q := SaddleTube.axis t) rfl).2
      refine one_pos.trans_eq (((TwistTube.extDeriv_twistForm c _ _ _).trans ?_).trans
        (h2.trans (by simp))).symm
      simp [SaddleTube.axis]
    · rw [framedFlow_twist, mul_one] at hv
      exact eq_zero_of_turn_fixed hn hv
    · rw [funext (framedFlow_twist c 0), mul_one]
      exact conleyZehnderIndex_turn k.cast_nonneg hn

/-- Non-example: with the opposite structure the frame is negative, so it gives no index. -/
theorem not_hasOrbitIndex_reversed (n : ℤ) :
    ¬ HasOrbitIndex (TwistTube.twistForm Real.pi) (fun q => -SaddleStructure.structureMap 0 q)
      (SaddleStructure.field 0) (range SaddleTube.axis) 1 n := fun h => by
  have h1 := congrArg₂ (fun u v : E3 => u 0 * (-v) 1 - u 1 * (-v) 0)
    (frame_axis 0 (q := SaddleTube.axis 0) rfl).1 (frame_axis 0 (q := SaddleTube.axis 0) rfl).2
  have h2 := (h.2.2.1 _ ⟨0, rfl⟩).trans_eq (TwistTube.extDeriv_twistForm _ _ _ _)
  simp only [SaddleTube.axis, mul_zero, zero_mul, add_zero] at h2
  have h3 : (0 : ℝ) < -1 := h2.trans_eq (h1.trans (by simp))
  linarith

/-- The frame of the axis, leaning towards the Reeb vector. -/
def leaningField (q : SolidTube) : TangentSpace (𝓡 3) q :=
  (show E3 from SaddleStructure.field 0 q) + TwistTube.reebVector Real.pi q

/-- Non-example: a frame that leans towards the Reeb vector leaves the contact planes. -/
theorem not_hasOrbitIndex_leaningField (n : ℤ) :
    ¬ HasOrbitIndex (TwistTube.twistForm Real.pi) (SaddleStructure.structureMap 0) leaningField
      (range SaddleTube.axis) 1 n := fun h => by
  have h1 := congrArg (fun v : E3 => v 2 + 1) (frame_axis 0 (q := SaddleTube.axis 0) rfl).1
  have h2 := (TwistTube.twistForm_apply Real.pi _ _).symm.trans (h.2.1 _ ⟨0, rfl⟩).1
  simp only [SaddleTube.axis, zero_div, neg_zero, zero_mul, mul_zero, add_zero, zero_add,
    one_mul] at h2
  exact one_ne_zero ((h1.trans (by simp)).symm.trans h2)

end Cylinder

/-! ### The choices are harmless -/

section Choices

universe u

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {u u' v : Parametrisation M}

omit [CompactSpace M] in
/-- A framed curve has exactly one relative Chern number: it does not depend on the section whose
zeros are counted. -/
theorem existsUnique_hasRelativeChernNumber (hα : Manifold3.IsContactForm o α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hψα : ∀ x, α x (fun _ => ψ x) = 0) (hu : IsFramedSurface α ψ u) :
    ∃! c, HasRelativeChernNumber α ψ u c :=
  EmbeddedContact.existsUnique_hasRelativeChernNumber hα hψ hψα hu

omit [CompactSpace M] in
/-- The relative Chern number is additive under disjoint unions. -/
theorem hasRelativeChernNumber_sum_iff (hα : Manifold3.IsContactForm o α) {c c' : ℤ}
    (h : HasRelativeChernNumber α ψ u c) (h' : HasRelativeChernNumber α ψ u' c') (n : ℤ) :
    HasRelativeChernNumber α ψ (u.sum u') n ↔ n = c + c' :=
  ⟨fun hn => hn.eq hα (h.sum h'), fun hn => hn ▸ h.sum h'⟩

/-- In another trivialisation the relative Chern number changes by the turns of the new field with
respect to the old one along the ends, counted with sign and multiplicity. -/
theorem hasRelativeChernNumber_turned (hα : Manifold3.IsContactForm o α) {c c' : ℤ}
    (h : HasRelativeChernNumber α ψ u c) (h' : HasRelativeChernNumber α ψ' u c')
    {σ : u.Domain → ℤˣ} {C : u.Domain → Set M} {m : u.Domain → ℕ} {w : u.Domain → ℤ}
    (he : ∀ p ∈ u.punctures, u.IsEnd α p (σ p) (C p) (m p))
    (hw : ∀ p ∈ u.punctures, HasFrameTurns α ψ ψ' (C p) (w p)) :
    c' = c + ∑ p ∈ u.punctures, (σ p : ℤ) * (m p * w p) :=
  h.change_frame hα h' he hw

/-- Two framed curves have exactly one relative intersection number: it depends neither on the
motion along the frame nor on the pushed copy. -/
theorem existsUnique_hasRelativeIntersection (hα : Manifold3.IsContactForm o α)
    (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
    (hu : IsFramedSurface α ψ u) (hv : IsFramedSurface α ψ v) :
    ∃! q, HasRelativeIntersection α ψ u v q :=
  EmbeddedContact.existsUnique_hasRelativeIntersection hα hψ hu hv

/-- The relative intersection number is symmetric. -/
theorem hasRelativeIntersection_comm (hα : Manifold3.IsContactForm o α) (q : ℤ) :
    HasRelativeIntersection α ψ u v q ↔ HasRelativeIntersection α ψ v u q :=
  ⟨fun h => h.symm hα, fun h => h.symm hα⟩

/-- The relative intersection number is additive under disjoint unions. -/
theorem hasRelativeIntersection_sum_iff (hα : Manifold3.IsContactForm o α) {q q' : ℤ}
    (h : HasRelativeIntersection α ψ u v q) (h' : HasRelativeIntersection α ψ u' v q') (n : ℤ) :
    HasRelativeIntersection α ψ (u.sum u') v n ↔ n = q + q' :=
  ⟨fun hn => hn.unique hα (h.sum_left hα h'), fun hn => hn ▸ h.sum_left hα h'⟩

/-- In another trivialisation the relative intersection number changes by the turns of the new field
with respect to the old one, for two ends at one orbit and of one sign, with both multiplicities. -/
theorem hasRelativeIntersection_turned (hα : Manifold3.IsContactForm o α) {q q' : ℤ}
    (h : HasRelativeIntersection α ψ u v q) (h' : HasRelativeIntersection α ψ' u v q')
    {σ : u.Domain → ℤˣ} {C : u.Domain → Set M} {m : u.Domain → ℕ} {τ : v.Domain → ℤˣ}
    {D : v.Domain → Set M} {n : v.Domain → ℕ} {w : Set M → ℤ}
    (hu : ∀ p ∈ u.punctures, u.IsEnd α p (σ p) (C p) (m p))
    (hv : ∀ r ∈ v.punctures, v.IsEnd α r (τ r) (D r) (n r))
    (hw : ∀ p ∈ u.punctures, HasFrameTurns α ψ ψ' (C p) (w (C p))) :
    q' = q + ∑ r ∈ u.punctures ×ˢ v.punctures with σ r.1 = τ r.2 ∧ C r.1 = D r.2,
      (σ r.1 : ℤ) * (m r.1 * n r.2 * w (C r.1)) :=
  h.change_frame hα h' hu hv hw

/-- The index of a cover depends neither on the flow nor on the starting point, and a frame that
makes `w` turns more lowers the index of the `k`-fold cover by `2 k w`. -/
theorem hasOrbitIndex_turned (hα : Manifold3.IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {C : Set M} {k : ℕ} {n n' w : ℤ} (h : HasOrbitIndex α J ψ C k n)
    (h' : HasOrbitIndex α J ψ' C k n') (hw : HasFrameTurns α ψ ψ' C w) : n' = n - 2 * (k * w) :=
  h.eq_sub hα hJ h' hw

/-- On a closed three-manifold with a nondegenerate contact form each current has exactly one ECH
index: it depends neither on the parametrisations nor on the trivialisation. -/
theorem existsUnique_hasECHIndex (hα : Manifold3.IsContactForm o α)
    (hN : Manifold3.IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J) {p m : Set M →₀ ℕ}
    {𝒞 : Set (ℝ × M) →₀ ℕ} (h : IsCurrent α J p m 𝒞) : ∃! I, HasECHIndex α J p m 𝒞 I :=
  EmbeddedContact.existsUnique_hasECHIndex hα hN hJ h

/-- The ECH index is additive for currents without common orbits and common points. -/
theorem hasECHIndex_add (hα : Manifold3.IsContactForm o α) {p m p' m' : Set M →₀ ℕ}
    {𝒞 𝒞' : Set (ℝ × M) →₀ ℕ} {I I' : ℤ} (h : HasECHIndex α J p m 𝒞 I)
    (h' : HasECHIndex α J p' m' 𝒞' I')
    (ho : Disjoint (p.support ∪ m.support) (p'.support ∪ m'.support))
    (hd : ∀ S ∈ 𝒞.support, ∀ S' ∈ 𝒞'.support, Disjoint S S') :
    HasECHIndex α J (p + p') (m + m') (𝒞 + 𝒞') (I + I') :=
  h.add hα h' ho hd

end Choices

/-! ### A closed example -/

section Ellipsoid

open ComplementaryLemmas Supplements Manifold3.ContactSanity

variable {c : ℝ}

/-- On the boundary of an irrational ellipsoid the plane over the closed orbit of period `2 π`,
taken `d` times, has the index `2 ∑ k ∈ {1, …, d}, (⌊k c⌋ + 1)` and no other. -/
theorem hasECHIndex_ellipsoidPlane_iff (hc : 1 < c) (hi : Irrational c) {d : ℕ} (hd : d ≠ 0)
    (I : ℤ) :
    HasECHIndex (EllipsoidSphere.form c) (EllipsoidPlane.structureMap c)
      (Finsupp.single EllipsoidSphere.firstCircle d) 0
      (Finsupp.single (EllipsoidPlane.plane hc).image d) I ↔
        I = 2 * ∑ k ∈ Finset.Icc 1 d, (⌊k * c⌋ + 1) :=
  EllipsoidPlane.hasECHIndex_plane_iff hc hi hd I

/-- The ellipsoid and its plane, in formulas. -/
theorem ellipsoidPlane_eq (hc : 1 < c) (hi : Irrational c) :
    (∀ (x : S3) (v : TangentSpace (𝓡 3) x) (a : E4),
      mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) x v = a →
        EllipsoidSphere.form c x (fun _ => v) =
          ((x : E4) 0 * a 1 - (x : E4) 1 * a 0 + (x : E4) 2 * a 3 - (x : E4) 3 * a 2) /
            ((x : E4) 0 ^ 2 + (x : E4) 1 ^ 2 + c * ((x : E4) 2 ^ 2 + (x : E4) 3 ^ 2))) ∧
    EllipsoidSphere.firstCircle = {x : S3 | (x : E4) 2 = 0 ∧ (x : E4) 3 = 0} ∧
    (∀ w : ℂ, ∃ (s : ℝ) (y : S3), (EllipsoidPlane.plane hc).map (w : OnePoint ℂ) = (s, y) ∧
      ‖w‖ ^ 2 = Real.exp (2 * s) - Real.exp (2 * (1 - c) * s) ∧
      (y : E4) = !₂[Real.exp (-s) * w.re, Real.exp (-s) * w.im, Real.exp (-(c * s)), 0]) ∧
    HasECHIndex (EllipsoidSphere.form c) (EllipsoidPlane.structureMap c)
      (Finsupp.single EllipsoidSphere.firstCircle 1) 0
      (Finsupp.single (EllipsoidPlane.plane hc).image 1) (2 * (⌊c⌋ + 1)) := by
  refine ⟨fun x v a h => h ▸ EllipsoidPlane.form_apply c x v, rfl, fun w =>
    ⟨EllipsoidPlane.height hc w, EllipsoidPlane.point hc w, rfl, ?_, EllipsoidPlane.coords_eq hc w⟩,
    (hasECHIndex_ellipsoidPlane_iff hc hi one_ne_zero _).2 (by simp)⟩
  rw [← Complex.normSq_eq_norm_sq, ← EllipsoidPlane.growth_height hc w]
  rfl

end Ellipsoid

/-! ### The examples in formulas -/

section Formulas

open Manifold3 EmbeddedContact.CurrentSanity

attribute [local instance] Canon.Models.RiemannSphereOnePoint.sphereChartedSpace

/-- The form `dz + x dy - y dx` and the volume it gives. -/
theorem stdForm_eq :
    stdForm = radialForm (fun _ => 1) (fun _ => 1) ∧
    (∀ x y z a b c : ℝ, stdForm !₂[x, y, z] (fun _ => !₂[a, b, c]) = c + x * b - y * a) ∧
    volume stdForm 0 ![(1, 0), (0, !₂[0, 0, 1]), (0, !₂[1, 0, 0]), (0, !₂[0, 1, 0])] = 2 := by
  refine ⟨rfl, fun x y z a b c => ?_, (volume_stdForm 0 _ _ _ _).trans (by simp [det3])⟩
  refine (congrArg _ (show (fun _ : Fin 1 => (!₂[a, b, c] : E3)) = ![!₂[a, b, c]] by
    funext i; fin_cases i; rfl)).trans ((form_apply _ _ _).trans ?_)
  simp [radialCoeff]
  ring

/-- The plane with its end at the unit circle, in formulas. -/
theorem discPlane_eq :
    (∀ x y z a b c : ℝ, DiscPlane.form !₂[x, y, z] (fun _ => !₂[a, b, c]) =
      (c + x * b - y * a) / (1 + (x ^ 2 + y ^ 2) ^ 2)) ∧
    (∀ x y z : ℝ, DiscPlane.pushField !₂[x, y, z] = !₂[1, 0, y]) ∧
    (∀ w : ℂ, DiscPlane.plane.map (w : OnePoint ℂ) =
      (Real.log (1 + ‖w‖ ^ 2), (√(1 + ‖w‖ ^ 2))⁻¹ • !₂[w.re, w.im, 0])) ∧
    HasRelativeChernNumber DiscPlane.form DiscPlane.pushField DiscPlane.plane 0 ∧
    HasRelativeIntersection DiscPlane.form DiscPlane.pushField DiscPlane.plane DiscPlane.plane
      (-1) := by
  refine ⟨fun x y z a b c => ?_, fun _ _ _ => rfl, fun w => ?_,
    (hasRelativeChernNumber_pushField 0).2 rfl, hasRelativeIntersection_plane⟩
  · rw [DiscPlane.form_eq, DiscPlane.weight]
    simp
    ring
  · rw [← Complex.normSq_eq_norm_sq]
    rfl

/-- The saddle tube, in formulas. -/
theorem saddleTube_eq {s : ℝ} (hs : s ≠ 0) :
    SolidTube = ((ℝ × ℝ) × UnitAddCircle) ∧
    (∀ (x y a b c : ℝ) (θ : UnitAddCircle),
      SaddleTube.saddleForm s ((x, y), θ) (fun _ => (!₂[a, b, c] : E3)) =
        (x * b - y * a) / 2 + (1 + s * x * y) * c) ∧
    (∀ t : ℝ, SaddleTube.axis t = ((0, 0), (t : UnitAddCircle)) ∧
      SaddleStructure.field s (SaddleTube.axis t) = (!₂[1, 0, 0] : E3)) ∧
    HasOrbitIndex (SaddleTube.saddleForm s) (SaddleStructure.structureMap s)
      (SaddleStructure.field s) (range SaddleTube.axis) 1 0 := by
  refine ⟨rfl, fun x y a b c θ => ?_, fun t => ⟨rfl, ?_⟩,
    (hasOrbitIndex_saddle_iff hs one_pos 0).2 rfl⟩
  · refine (SaddleTube.saddleForm_apply s _ _).trans ?_
    simp
    ring
  · show SaddleStructure.fieldUpstairs s _ = _
    simp [SaddleStructure.fieldUpstairs, SaddleTube.axis]

/-- The elliptic tube, in formulas. -/
theorem ellipticTube_eq {c : ℝ} (hc : ∀ n : ℤ, c ≠ n) :
    (∀ x y z : ℝ, !₂[x, y, z] ∈ EllipticTube.tube ↔ (x ^ 2 + y ^ 2 - 1) ^ 2 + z ^ 2 < 1) ∧
    (∀ (p : EllipticTube.tube) (x y z u v w : ℝ), p = (!₂[x, y, z] : E3) →
      EllipticTube.form c p (fun _ => (!₂[u, v, w] : E3)) =
        (1 - c * ((x ^ 2 + y ^ 2 - 1) ^ 2 + z ^ 2)) * (x * v - y * u) / (x ^ 2 + y ^ 2) +
          (x ^ 2 + y ^ 2 - 1) * w - 2 * z * (x * u + y * v)) ∧
    (∀ t, (EllipticTube.core c t : E3) = !₂[Real.cos t, Real.sin t, 0]) ∧
    HasOrbitIndex (EllipticTube.form c) (EllipticTube.structureMap c)
      (fun p => EllipticTube.frameU c p.1) (range (EllipticTube.core c)) 1 (2 * ⌊c⌋ + 1) := by
  refine ⟨fun _ _ _ => Iff.rfl, fun p x y z u v w hp => ?_, EllipticTube.core_coe c, ?_⟩
  · refine (EllipticTube.form_eq c p _).trans ?_
    rw [hp]
    simp [EllipticTube.weight, EllipticTube.sq]
    ring
  · simpa using hasOrbitIndex_core (k := 1) one_pos (c := c) (by simpa using hc)

/-- The hyperboloid form and its plane, in formulas. -/
theorem hyperboloid_eq :
    (∀ x y z a b c N D : ℝ, N = √(1 + z ^ 2) → D = 1 + x ^ 2 + y ^ 2 →
      Hyperboloid.form !₂[x, y, z] (fun _ => !₂[a, b, c]) =
        4 * N * (N * (x * b - y * a) + z * (x * a + y * b)) / D ^ 2 + (2 - D) / (N * D) * c) ∧
    (∀ t, Hyperboloid.circle t = !₂[Real.cos t, Real.sin t, 0]) ∧
    (∀ w : ℂ, Hyperboloid.planeFun w =
      (Real.log √(1 + ‖w‖ ^ 2), (1 + √(1 + ‖w‖ ^ 2))⁻¹ • !₂[w.re, w.im, 0])) ∧
    HasECHIndex Hyperboloid.form Hyperboloid.structureMap
      (Finsupp.single (range Hyperboloid.circle) 1) 0
      (Finsupp.single (range Hyperboloid.planeFun) 1) 1 := by
  refine ⟨fun x y z a b c N D hN hD => ?_, fun _ => rfl, fun w => ?_,
    (hasECHIndex_hyperboloidPlane_iff one_ne_zero 1).2 rfl⟩
  · rw [Hyperboloid.form_eq, show D = 1 + (x ^ 2 + y ^ 2) by rw [hD]; ring]
    simp [Hyperboloid.coeff, Hyperboloid.radiusSq, Hyperboloid.root, ← hN]
    ring
  · rw [← Complex.normSq_eq_norm_sq]
    rfl

/-- The cylinder over the axis and the cylinder beside it, in formulas. -/
theorem cylinder_eq (s : ℝ) :
    (∀ w : ℂ, (cylinder 1).map (w : OnePoint ℂ) =
      (1 / (2 * Real.pi) * Real.log ‖w‖, SaddleTube.axis (1 / (2 * Real.pi) * w.arg))) ∧
    (∀ z : OnePoint ℂ, ShiftedCylinder.curve.map z =
      (((cylinder 1).map z).1,
        ((Real.exp (-((cylinder 1).map z).1 ^ 2), 0), ((cylinder 1).map z).2.2))) ∧
    (∀ q, ShiftedCylinder.field q = (!₂[q.1.1, 0, q.1.1 * (q.1.2 / 2)] : E3)) ∧
    HasRelativeChernNumber (SaddleTube.saddleForm s) (SaddleStructure.field s) (cylinder 1) 0 ∧
    ∀ c, ¬ HasRelativeChernNumber (SaddleTube.saddleForm 0) ShiftedCylinder.field
      ShiftedCylinder.curve c := by
  refine ⟨fun w => ?_, fun _ => rfl, fun _ => rfl, hasRelativeChernNumber_cylinder s,
    not_hasRelativeChernNumber_vanishing⟩
  simp only [← Nat.cast_one (R := ℝ)]
  rfl

universe u

/-- The turns of a frame, in formulas: the second field is a positive multiple of the first one
turned by an angle that grows by `2πw` over a period. -/
theorem hasFrameTurns_of_angle {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
    {ψ ψ' : (x : M) → TangentSpace (𝓡 3) x} {γ : ℝ → M} {T : ℝ} {θ r : ℝ → ℝ} {w : ℤ}
    (hJ : IsCompatibleStructure α J) (hγ : IsReebOrbit α γ T) (hψ : IsFrameOn α ψ (range γ))
    (hθ : Continuous θ) (hw : ∀ t, θ (t + T) = θ t + 2 * Real.pi * w) (hr : ∀ t, 0 < r t)
    (h : ∀ t, ψ' (γ t) =
      r t • (Real.cos (θ t) • ψ (γ t) + Real.sin (θ t) • J (γ t) (ψ (γ t)))) :
    HasFrameTurns α ψ ψ' (range γ) w := by
  refine ⟨γ, T, fun t => Circle.exp (θ (T * t)), hγ, rfl,
    ⟨⟨fun t => θ (T * t), by fun_prop⟩, fun _ => rfl, fun t => ?_⟩, fun t => ?_⟩
  · show θ (T * (t + 1)) = θ (T * t) + _
    rw [mul_add, mul_one, hw]
    ring
  · obtain ⟨h1, h2⟩ := hψ _ (mem_range_self (T * t))
    refine ⟨r (T * t), J _ (ψ (γ (T * t))), hr _, (GaugeAnalysis.covector_apply _ _).trans
      (hJ.2.2.1 _ _), ?_, ?_⟩
    · exact ((hJ.2.2.2 _ _ h1).2 h2).trans_eq (GaugeAnalysis.bilinear_apply _ _ _).symm
    · rw [h, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rfl

end Formulas

end EmbeddedContact.IndexTests

end
