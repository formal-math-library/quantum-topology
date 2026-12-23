/-
The density of a configuration space integral as a Jacobian determinant.
-/
import Canon.Jacobi.KnotCompactification
import Canon.Lemmas.Jacobi.Convergence.Integrable
import Canon.Lemmas.Jacobi.LineFormValues

/-!
# The pull-back of the volume form by the directions of the edges

The directions of the edges of a diagram map its configurations to a product of spheres, one for
each edge.  The value of the pulled-back product of the area forms of total mass one is the Jacobian
determinant of this map, divided by `4π` for each edge: its rows are the components along positive
orthonormal frames of the spheres, its columns the coordinates of the configurations, both listed
by the half-edges.

## Main results

* `Checks.KnotIntegral.directionFormValue_eq_det`: the value for any motions of the vertices.
* `Checks.KnotIntegral.knotConfigurationDensity_eq_det`: the density of the integral over the
  configurations on a knot.
-/

open Jacobi Module
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Checks.KnotIntegral

open Jacobi.Diagram Jacobi.Convergence

variable {t s : ℕ}

/-- A positive orthonormal frame of the tangent plane of the unit sphere at `x`, completed by the
outward normal `x` to a positive orthonormal basis of space. -/
structure IsPositiveFrame (x : Space) (b : OrthonormalBasis (Fin 3) ℝ Space) : Prop where
  normal : b 0 = x
  orientation : b.toBasis.orientation = (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation

/-- Every unit vector has a positive frame. -/
theorem exists_isPositiveFrame {x : Space} (hx : ‖x‖ = 1) : ∃ b, IsPositiveFrame x b := by
  have h : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => x) :=
    ⟨fun _ => hx, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := h.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have h0 : b 0 = x := hb 0 rfl
  rcases lt_or_ge 0 (b.toBasis.det (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis) with hp | hn
  · exact ⟨b, h0, (Basis.orientation_eq_iff_det_pos _ _).2 hp⟩
  · refine ⟨b.reindex (Equiv.swap 1 2), ?_, (Basis.orientation_eq_iff_det_pos _ _).2 ?_⟩
    · rw [OrthonormalBasis.reindex_apply, Equiv.symm_swap,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), h0]
    · rw [OrthonormalBasis.reindex_toBasis, Basis.det_reindex,
        AlternatingMap.map_swap _ _ (by decide)]
      exact neg_pos.2 (lt_of_le_of_ne hn (b.toBasis.isUnit_det _).ne_zero)

/-- The Jacobian matrix of the directions of the edges: the row of a half-edge `a` has the
components of the velocity `V h v` of the direction of its edge `h` along the first tangent vector
`b h 1` if `a` is the tail `h`, and along the second one `b h 2` if it is the head; the column of
`a'` belongs to the motion `w a'`. -/
def directionMatrix {M : Type*} (D : Diagram (Fin t) (Fin s))
    (T : Finset (HalfEdge (Fin t) (Fin s)))
    (b : HalfEdge (Fin t) (Fin s) → OrthonormalBasis (Fin 3) ℝ Space)
    (V : HalfEdge (Fin t) (Fin s) → M → Space) (w : HalfEdge (Fin t) (Fin s) → M) :
    Matrix (HalfEdge (Fin t) (Fin s)) (HalfEdge (Fin t) (Fin s)) ℝ := fun a a' =>
  if a ∈ T then ⟪b a 1, V a (w a')⟫ else ⟪b (D.pair a) 2, V (D.pair a) (w a')⟫

/-- The solid angle form at a multiple of the normal of a positive frame. -/
theorem solidAngleForm_frame {x : Space} {b : OrthonormalBasis (Fin 3) ℝ Space}
    (hb : IsPositiveFrame x b) {r : ℝ} (hr : 0 < r) :
    Manifold.solidAngleForm (r • x) ![r • b 1, r • b 2] = (4 * Real.pi)⁻¹ := by
  have : Fact (finrank ℝ Space = 3) := ⟨finrank_euclideanSpace_fin⟩
  have h1 : Manifold.spaceVolume ![b 0, b 1, b 2] = 1 := by
    show (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm
      (![b 0, b 1, b 2] ∘ Fin.cast rfl) = _
    rw [Orientation.volumeForm_robust _ b hb.orientation]
    have e : (![b 0, b 1, b 2] ∘ Fin.cast rfl : Fin 3 → Space) = b.toBasis := by
      funext i
      fin_cases i <;> simp
    rw [e, Basis.det_self]
  have h2 : Manifold.spaceVolume ![r • b 0, r • b 1, r • b 2] = r ^ 3 := by
    have e : ![r • b 0, r • b 1, r • b 2] = fun i => r • ![b 0, b 1, b 2] i := by
      funext i
      fin_cases i <;> simp
    rw [e]
    have h := Manifold.spaceVolume.toMultilinearMap.map_smul_univ (fun _ => r) ![b 0, b 1, b 2]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    refine h.trans ?_
    rw [show Manifold.spaceVolume.toMultilinearMap ![b 0, b 1, b 2] = 1 from h1, mul_one]
  have hn : ‖x‖ = 1 := by rw [← hb.normal]; exact b.norm_eq_one 0
  rw [solidAngleForm_apply, ← hb.normal, h2, norm_smul, hb.normal, hn, mul_one,
    Real.norm_of_nonneg hr.le]
  field_simp

/-- **The product of the direction forms is a Jacobian determinant.**  On motions `w` of the
vertices at places `q` the value is the determinant of the velocities of the directions along
positive frames of the spheres, divided by `4π` for every edge. -/
theorem directionFormValue_eq_det (D : Diagram (Fin t) (Fin s))
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T)
    (q : Fin t ⊕ Fin s → Space) (w : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → Space)
    (hq : ∀ h ∈ T, q (vertexOf h) ≠ q (vertexOf (D.pair h)))
    {b : HalfEdge (Fin t) (Fin s) → OrthonormalBasis (Fin 3) ℝ Space}
    (hb : ∀ h ∈ T, IsPositiveFrame (‖q (vertexOf (D.pair h)) - q (vertexOf h)‖⁻¹ •
      (q (vertexOf (D.pair h)) - q (vertexOf h))) (b h)) :
    D.directionFormValue T q w = ((4 * Real.pi)⁻¹) ^ T.card *
      (directionMatrix D T b (fun h v => ‖q (vertexOf (D.pair h)) - q (vertexOf h)‖⁻¹ •
        (v (vertexOf (D.pair h)) - v (vertexOf h))) w).det := by
  set d : HalfEdge (Fin t) (Fin s) → Space := fun h => q (vertexOf (D.pair h)) - q (vertexOf h)
    with hd
  have hd0 : ∀ h ∈ T, 0 < ‖d h‖ := fun h hh => norm_pos_iff.2 (sub_ne_zero.2 (hq h hh).symm)
  set N := directionMatrix D T b (fun h v => ‖d h‖⁻¹ •
    (v (vertexOf (D.pair h)) - v (vertexOf h))) w with hN
  have hfac : ∀ h ∈ T, Manifold.solidAngleForm (d h) ![‖d h‖ • b h 1, ‖d h‖ • b h 2] =
      (4 * Real.pi)⁻¹ := fun h hh => by
    have e := solidAngleForm_frame (hb h hh) (hd0 h hh)
    rwa [smul_smul, mul_inv_cancel₀ (hd0 h hh).ne', one_smul] at e
  rw [Convergence.directionFormValue_eq_det_mul_prod D hT q w 1 (Matrix.toLin' N)
    (fun h => ‖d h‖ • b h 1) (fun h => ‖d h‖ • b h 2) ?_, Finset.prod_congr rfl hfac,
    Finset.prod_const, LinearMap.det_toLin']
  · simp [mul_comm]
  · intro h hh z
    set X := edgeVelocity D h (Fintype.linearCombination ℝ
      (w ∘ (1 : Equiv.Perm (HalfEdge (Fin t) (Fin s)))) z) with hX
    have hsum : X = ∑ a, z a • (w a (vertexOf (D.pair h)) - w a (vertexOf h)) := by
      rw [hX, Fintype.linearCombination_apply, map_sum]
      simp [edgeVelocity]
    have hrow : ∀ i : Fin 3, ∑ a, ⟪b h i, ‖d h‖⁻¹ •
        (w a (vertexOf (D.pair h)) - w a (vertexOf h))⟫ * z a = ‖d h‖⁻¹ * ⟪b h i, X⟫ := by
      intro i
      rw [hsum, inner_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_smul_right, inner_smul_right]
      ring
    have h1 : Matrix.toLin' N z h = ‖d h‖⁻¹ * ⟪b h 1, X⟫ := by
      rw [← hrow 1, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      simp [hN, directionMatrix, hh]
    have h2 : Matrix.toLin' N z (D.pair h) = ‖d h‖⁻¹ * ⟪b h 2, X⟫ := by
      rw [← hrow 2, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      simp [hN, directionMatrix, (hT h).1 hh, D.pair_pair]
    refine ⟨‖d h‖⁻¹ * ⟪b h 0, X⟫, ?_⟩
    conv_lhs => rw [← (b h).sum_repr' X]
    have hn := (hb h hh).normal
    rw [Fin.sum_univ_three, h1, h2, smul_smul, smul_smul]
    have e : ∀ r : ℝ, ‖d h‖⁻¹ * r * ‖d h‖ = r := fun r => by
      field_simp [(hd0 h hh).ne']
    rw [e, e, mul_smul, smul_comm, ← hn]
    abel

/-- The derivative of a direction sees, along a tangent vector of the sphere, the derivative of the
difference of the points. -/
theorem inner_fderiv_direction {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {P : X → Space} {P' : X →L[ℝ] Space} {c : X} (hP : HasFDerivAt P P' c) (h0 : P c ≠ 0)
    {β : Space} (hβ : ⟪β, P c⟫ = 0) (v : X) :
    ⟪β, fderiv ℝ (fun x => ‖P x‖⁻¹ • P x) c v⟫ = ⟪β, ‖P c‖⁻¹ • P' v⟫ := by
  have hr : DifferentiableAt ℝ (fun x => ‖P x‖⁻¹) c :=
    (hP.differentiableAt.norm ℝ h0).inv (norm_ne_zero_iff.2 h0)
  have h : HasFDerivAt (fun x => ‖P x‖⁻¹ • P x) _ c := hr.hasFDerivAt.smul hP
  rw [h.fderiv]
  simp [inner_add_right, inner_smul_right, hβ]

/-- **The density is the pull-back of the volume form of total mass one.**  At a configuration of
distinct points on a smooth curve it is the Jacobian determinant of the directions
`Ψ : C(K; Γ) → (S²)^E` of the edges, divided by `4π` for every edge: the rows are the components
along positive orthonormal frames of the spheres, the columns the coordinates of the configuration,
all in the order of the half-edges. -/
theorem knotConfigurationDensity_eq_det {D : Diagram (Fin t) (Fin s)} (hD : D.IsLoopFree)
    {T : Finset (HalfEdge (Fin t) (Fin s))} (hT : D.IsEdgeDirection T) {γ : ℝ → Space}
    (hγ : ContDiff ℝ ∞ γ) {c : Config t s} (hc : Function.Injective (knotPosition γ c))
    {b : HalfEdge (Fin t) (Fin s) → OrthonormalBasis (Fin 3) ℝ Space}
    (hb : ∀ h ∈ T, IsPositiveFrame (knotGaussMap D γ h c) (b h)) :
    D.knotConfigurationDensity T γ c = ((4 * Real.pi)⁻¹) ^ T.card *
      (directionMatrix D T b (fun h => fderiv ℝ (knotGaussMap D γ h) c) configBasis).det := by
  have hne : ∀ h, knotPosition γ c (vertexOf h) ≠ knotPosition γ c (vertexOf (D.pair h)) :=
    fun h e => hD h (hc e).symm
  rw [knotConfigurationDensity, directionFormValue_eq_det D hT _ _ (fun h _ => hne h) hb]
  congr 2
  have key : ∀ h ∈ T, ∀ i : Fin 3, i ≠ 0 → ∀ a, ⟪b h i,
      fderiv ℝ (knotGaussMap D γ h) c (configBasis a)⟫ =
        ⟪b h i, ‖knotPosition γ c (vertexOf (D.pair h)) - knotPosition γ c (vertexOf h)‖⁻¹ •
          (knotCoordinateVector γ c a (vertexOf (D.pair h)) -
            knotCoordinateVector γ c a (vertexOf h))⟫ := by
    intro h hh i hi a
    have hP : HasFDerivAt (fun c => knotPosition γ c (vertexOf (D.pair h)) -
        knotPosition γ c (vertexOf h)) _ c :=
      (hasFDerivAt_knotPosition hγ c _).sub (hasFDerivAt_knotPosition hγ c _)
    refine (inner_fderiv_direction hP (sub_ne_zero.2 (hne h).symm) ?_ (configBasis a)).trans ?_
    · have hn := (hb h hh).normal
      have h0 : ⟪b h i, b h 0⟫ = 0 := (b h).inner_eq_zero hi
      rw [hn, knotGaussMap, inner_smul_right] at h0
      exact (mul_eq_zero.1 h0).resolve_left
        (inv_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 (hne h).symm)))
    · simp [velocity_configBasis]
  ext a a'
  by_cases ha : a ∈ T
  · simp only [directionMatrix, if_pos ha]
    exact (key a ha 1 (by decide) a').symm
  · simp only [directionMatrix, if_neg ha]
    exact (key (D.pair a) ((hT _).2 (by rwa [D.pair_pair])) 2 (by decide) a').symm

end Checks.KnotIntegral

end
