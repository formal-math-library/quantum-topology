/-
The periods of the velocities of the two sides.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.FiniteComplex
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TransportVelocity
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.UnitaryMatrix
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.WordDegree.Quaternion

/-!
# Periods of the velocities of the sides

When a family of connections is flat on an open set and the tuple of its holonomies on loops there
is a smooth map of tuples of a parameter, the period of minus its velocity is the velocity of that
tuple, left translated, carried to the end of the loop: for the two sides of a collar these are
the differentials of the layered left and of the right restriction.  The covariant derivative of a
function has the periods of the orbit of its value at the base point, and forms with matching
periods differ by one with no periods.

## Main results

* `FarTopology.InstantonClosed.Casson.period_velocity_eq`: the velocity of the tuple.
* `FarTopology.InstantonClosed.Casson.period_eq_orbit`: conjugation.
* `FarTopology.InstantonClosed.Casson.pairDifferential_mulVec`: the jump of the differentials.
* `FarTopology.InstantonClosed.Casson.hasZeroPeriod_jump`: the jump less the form with its periods.
-/

noncomputable section

open Set Filter Matrix InstantonFloer.Closed Canon.CassonHeegaard
open Canon.CharacterVariety (toCoords ofCoords)
open scoped Manifold ContDiff Quaternion Topology

namespace FarTopology.InstantonClosed.Casson

/-- The coordinates of the matrix of an imaginary quaternion are its own. -/
theorem imQuaternion_toCoords_toMatrix {q : ℍ[ℝ]} (hq : q.re = 0) :
    imQuaternion (toCoords (Quaternion.toMatrix q)) = q := by
  ext <;> simp [toCoords, Quaternion.toMatrix_apply, hq]

/-- A differentiable curve of unit quaternions gives one of matrices. -/
theorem hasTangent_unitaryMatrix {u : ℝ → unitary ℍ[ℝ]} {D : ℍ[ℝ]}
    (h : HasDerivAt (fun w => (u w : ℍ[ℝ])) D 0) :
    HasTangent (fun w => unitaryMatrix (u w)) (Quaternion.toMatrix D) := fun r s =>
  (LinearMap.toContinuousLinearMap
    ((entryLinearMap ℝ ℂ r s).comp Quaternion.toMatrix.toLinearMap)).hasFDerivAt.comp_hasDerivAt 0 h

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {U : Set M} {X : Type} [TopologicalSpace X] {j : X → M} {x₀ : X} {ι : Type*}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The velocity of the tuple.**  The tuple of the holonomies of a flat family on loops moves
with the periods of minus the velocity, carried back to the start. -/
theorem period_velocity_eq {A : ℝ → Form M} (hA : ∀ w, IsConnection (A w)) (hs : IsSmoothPath A)
    (hU : IsOpen U) (hflat : ∀ w, ∀ x ∈ U, ∀ a, starCurvature e (A w) a x = 0)
    (hj : Continuous j) (hjU : ∀ x, j x ∈ U) {τ : ℝ → PathTransport X (unitary ℍ[ℝ])}
    (hτ : ∀ w, IsFlatTransport e (A w) j (τ w)) (p : ι → Path x₀ x₀) :
    HasTangents (fun w i => unitaryMatrix ((τ w).toFun (p i))⁻¹) ∧
      ∀ i, period e (A 0) ((-1 : ℝ) • formVelocity A 0) ((p i).map hj) =
        star ((τ 0).toFun (p i) : ℍ[ℝ]) * imQuaternion (fun l =>
          velocity (fun w i => unitaryMatrix ((τ w).toFun (p i))⁻¹) (i, l)) *
          ((τ 0).toFun (p i) : ℍ[ℝ]) := by
  obtain ⟨S, hS⟩ := exists_clm_eq_star
  set P : ι → ℍ[ℝ] := fun i => period e (A 0) (formVelocity A 0) ((p i).map hj) with hP
  set T : ι → ℍ[ℝ] := fun i => ((τ 0).toFun (p i) : ℍ[ℝ]) with hT
  have hd : ∀ i, HasDerivAt (fun w => ((((τ w).toFun (p i))⁻¹ : unitary ℍ[ℝ]) : ℍ[ℝ]))
      (-(P i * star (T i))) 0 := fun i => by
    have h : HasDerivAt (fun w => star ((τ w).toFun (p i) : ℍ[ℝ])) (star (T i * P i)) 0 := by
      simpa only [← hS, Function.comp_def] using
        S.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_toFun hA hs hU hflat hj hjU hτ (p i))
    refine h.congr_deriv ?_
    rw [star_mul, Quaternion.star_eq_neg.2 (re_period (e := e) ((p i).map hj)), neg_mul]
  have htan := fun i => hasTangent_unitaryMatrix (hd i)
  refine ⟨fun i => ⟨_, htan i⟩, fun i => ?_⟩
  have hone : T i * star (T i) = 1 ∧ star (T i) * T i = 1 :=
    ⟨(Unitary.mem_iff.1 ((τ 0).toFun (p i)).2).2, (Unitary.mem_iff.1 ((τ 0).toFun (p i)).2).1⟩
  have hre : (-(T i * P i * star (T i))).re = 0 := by
    have h := re_star_mul_mul (p := star (T i)) (by rw [star_star]; exact hone.1) (P i)
    rw [star_star] at h
    rw [Quaternion.re_neg, h, hP]
    simp [re_period]
  have hvel : (fun l => velocity (fun w i => unitaryMatrix ((τ w).toFun (p i))⁻¹) (i, l)) =
      toCoords (Quaternion.toMatrix (-(T i * P i * star (T i)))) := by
    funext l
    rw [velocity_eq htan, coe_unitaryMatrix, ← Quaternion.toMatrix_star, ← map_mul]
    show toCoords (Quaternion.toMatrix (star (star (T i)) * -(P i * star (T i)))) l = _
    rw [star_star, mul_neg, mul_assoc]
  rw [hvel, imQuaternion_toCoords_toMatrix hre,
    period_smul (hA 0) (isConnection_formVelocity hs hA 0) hU (hflat 0)
      (fun x hx a => starCovCurl_formVelocity_eq_zero hs hflat hx a) (-1) (fun t => hjU _)]
  show (-1 : ℝ) • P i = star (T i) * -(T i * P i * star (T i)) * T i
  simp only [neg_one_smul, mul_neg, neg_mul, ← mul_assoc, hone.2, one_mul]
  rw [mul_assoc (P i), hone.2, mul_one]

/-- **The chain rule.**  When the tuple of the holonomies is a smooth map of a moving tuple its
periods are the differential applied to the velocity. -/
theorem period_velocity_comp {A : ℝ → Form M} (hA : ∀ w, IsConnection (A w))
    (hs : IsSmoothPath A) (hU : IsOpen U)
    (hflat : ∀ w, ∀ x ∈ U, ∀ a, starCurvature e (A w) a x = 0) (hj : Continuous j)
    (hjU : ∀ x, j x ∈ U) {τ : ℝ → PathTransport X (unitary ℍ[ℝ])}
    (hτ : ∀ w, IsFlatTransport e (A w) j (τ w)) (p : ι → Path x₀ x₀)
    {φ : SUTwoTuple κ → SUTwoTuple ι} (hφ : Canon.CassonHeegaard.IsSmoothFamily fun _ : ℝ => φ)
    {a : ℝ → SUTwoTuple κ} (ha : HasTangents a)
    (heq : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ i, unitaryMatrix ((τ w).toFun (p i))⁻¹ = φ (a w) i) (i : ι) :
    period e (A 0) ((-1 : ℝ) • formVelocity A 0) ((p i).map hj) =
      star ((τ 0).toFun (p i) : ℍ[ℝ]) *
        imQuaternion (fun l => (differentialMatrix φ (a 0) *ᵥ velocity a) (i, l)) *
        ((τ 0).toFun (p i) : ℍ[ℝ]) := by
  obtain ⟨hc, h⟩ := period_velocity_eq hA hs hU hflat hj hjU hτ p
  have hv : velocity (fun w i => unitaryMatrix ((τ w).toFun (p i))⁻¹) =
      differentialMatrix φ (a 0) *ᵥ velocity a := by
    rw [← hφ.velocity_comp 0 rfl ha]
    choose D hD using hc
    have hD' : ∀ i, HasTangent (fun w => φ (a w) i) (D i) := fun i r s =>
      (hD i r s).congr_of_eventuallyEq (heq.mono fun w hw => by simp only [hw i])
    funext ⟨i, l⟩
    rw [velocity_eq hD, velocity_eq hD']
    simp only [heq.self_of_nhds i]
  rw [h i, hv]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [T2Space M] [Fintype κ] [DecidableEq κ] in
/-- **Conjugation.**  The covariant derivative of a function has the periods of the orbit of its
value at the base point. -/
theorem period_eq_orbit {A b : Form M} (hA : IsConnection A) (hU : IsOpen U)
    (hflat : ∀ x ∈ U, ∀ a, starCurvature e A a x = 0) (hj : Continuous j) (hjU : ∀ x, j x ∈ U)
    {τ : PathTransport X (unitary ℍ[ℝ])} (hτ : IsFlatTransport e A j τ) {φ : M → ℍ[ℝ]}
    (hφ : IsPrimitiveOn e A b U φ) (p : ι → Path x₀ x₀) (i : ι) :
    period e A b ((p i).map hj) = star (τ.toFun (p i) : ℍ[ℝ]) *
      imQuaternion (fun l => (orbitMatrix (fun i => unitaryMatrix (τ.toFun (p i))⁻¹) *ᵥ
        imCoords (φ (j x₀))) (i, l)) * (τ.toFun (p i) : ℍ[ℝ]) := by
  set T : ℍ[ℝ] := (τ.toFun (p i) : ℍ[ℝ])
  set q : ℍ[ℝ] := φ (j x₀) with hq
  have hone : T * star T = 1 ∧ star T * T = 1 :=
    ⟨(Unitary.mem_iff.1 (τ.toFun (p i)).2).2, (Unitary.mem_iff.1 (τ.toFun (p i)).2).1⟩
  have hqre : q.re = 0 := (hφ _ (hjU x₀)).2.1
  have hsum : Quaternion.toMatrix q = ∑ l, imCoords q l • suTwoUnit l := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [Quaternion.toMatrix_apply, imCoords, suTwoUnit, Fin.sum_univ_three, hqre,
        Complex.real_smul]
  have hre : (T * q * star T - q).re = 0 := by
    have h := re_star_mul_mul (p := star T) (by rw [star_star]; exact hone.1) q
    rw [star_star] at h
    rw [Quaternion.re_sub, h, hqre, sub_zero]
  have horb : (fun l => (orbitMatrix (fun i => unitaryMatrix (τ.toFun (p i))⁻¹) *ᵥ imCoords q)
      (i, l)) = toCoords (Quaternion.toMatrix (T * q * star T - q)) := by
    funext m
    rw [map_sub, map_mul, map_mul, hsum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_sub_distrib, map_sum, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, orbitMatrix_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, map_smul, Pi.smul_apply, smul_eq_mul,
      mul_comm, coe_unitaryMatrix, ← Quaternion.toMatrix_star]
    show _ = imCoords q l * _
    congr 1
    show toCoords (Quaternion.toMatrix (star (star T)) * suTwoUnit l *
      Quaternion.toMatrix (star T) - suTwoUnit l) m = _
    rw [star_star]
  rw [period_eq_of_isPrimitiveOn hA hU hflat hj hjU hτ hφ, ← hq, horb,
    imQuaternion_toCoords_toMatrix hre]
  show q - star T * q * T = star T * (T * q * star T - q) * T
  simp only [mul_sub, sub_mul, ← mul_assoc, hone.2, one_mul]
  rw [mul_assoc q, hone.2, mul_one]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [TopologicalSpace X] [Fintype κ] [DecidableEq κ] in
/-- The differentials of a pair at a vector of the slots: that of the first at the slots of the
first side less that of the second at those of the second. -/
theorem pairDifferential_mulVec {g : ℕ}
    (f h : SUTwoTuple (Fin g) → SUTwoTuple (Fin g × Fin 2)) (a b : SUTwoTuple (Fin g))
    (v : (Fin g × Fin 2) × Fin 3 → ℝ) :
    pairDifferential f h a b *ᵥ v =
      differentialMatrix f a *ᵥ (fun q => v (pairSlot.symm (Sum.inl q))) -
        differentialMatrix h b *ᵥ fun q => v (pairSlot.symm (Sum.inr q)) := by
  rw [pairDifferential, submatrix_mulVec_equiv, Function.comp_id, fromCols_mulVec, neg_mulVec,
    ← sub_eq_add_neg]
  rfl

omit [Fintype κ] [DecidableEq κ] in
/-- **The jump.**  Where the difference of the periods of two closed forms is that of a third,
the difference less the third has none. -/
theorem hasZeroPeriod_jump {A bU bV bz : Form M} (hA : IsConnection A) (hU : IsOpen U)
    (hflat : ∀ x ∈ U, ∀ a, starCurvature e A a x = 0) (hbU : IsConnection bU)
    (hbV : IsConnection bV) (hbz : IsConnection bz)
    (hcU : ∀ x ∈ U, ∀ a, starCovCurl e A bU a x = 0)
    (hcV : ∀ x ∈ U, ∀ a, starCovCurl e A bV a x = 0)
    (hcz : ∀ x ∈ U, ∀ a, starCovCurl e A bz a x = 0) (hj : Continuous j) (hjU : ∀ x, j x ∈ U)
    (p : Path x₀ x₀)
    (hper : period e A bU (p.map hj) - period e A bV (p.map hj) = period e A bz (p.map hj)) :
    HasZeroPeriod e A (bU + (-1 : ℝ) • bV + (-1 : ℝ) • bz) (p.map hj) := by
  obtain ⟨u, hu, hu0⟩ := exists_isPrimitiveAlong_zero hA hbU hU hflat hcU
    (p := p.map hj) fun t => hjU _
  obtain ⟨v, hv, hv0⟩ := exists_isPrimitiveAlong_zero hA hbV hU hflat hcV
    (p := p.map hj) fun t => hjU _
  obtain ⟨z, hz, hz0⟩ := exists_isPrimitiveAlong_zero hA hbz hU hflat hcz
    (p := p.map hj) fun t => hjU _
  rw [period_eq hA hu hu0, period_eq hA hv hv0, period_eq hA hz hz0] at hper
  refine ⟨_, (hu.add (hv.smul (-1))).add (hz.smul (-1)), by simp [hu0, hv0, hz0], ?_⟩
  simp only [Pi.add_apply, Pi.neg_apply, neg_one_smul]
  rw [← hper]
  abel

end FarTopology.InstantonClosed.Casson

end
