/-
Real projective three-space is the space of lines of four-space, the group of rotations and the
unit tangent bundle of the sphere.
-/
import Canon.Lemmas.Gauge.ClassicalGroupTopology
import Canon.Lemmas.Manifold.ProjectiveSpaceCover
import Canon.Lemmas.Skein.ProjectiveSpace.Cover
import Canon.Manifold3.RealProjectiveSpace

/-!
# Four descriptions of real projective three-space

A manifold is real projective three-space, the quotient of the 3-sphere by the antipodal map,
exactly when it is diffeomorphic to the space of lines through the origin of `ℝ⁴`.  It is then
homeomorphic to the group `SO(3)`, by the rotations which the unit quaternions give, and to the
space of unit tangent vectors of the 2-sphere.

## Main results

* `Checks.RealProjectiveSpace.isRealProjectiveSpace_iff_nonempty_diffeomorph`
* `Checks.RealProjectiveSpace.nonempty_homeomorph_specialOrthogonalGroup`
* `Checks.RealProjectiveSpace.nonempty_homeomorph_unitTangentVectors`
-/

open Manifold3 Matrix Metric Topology
open scoped Manifold ContDiff Quaternion

namespace Checks.RealProjectiveSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

attribute [local instance] Quaternion.fact_finrank_euclideanSpace_four in
/-- A smooth manifold is real projective three-space exactly when it is diffeomorphic to the space
of lines through the origin of `ℝ⁴`. -/
theorem isRealProjectiveSpace_iff_nonempty_diffeomorph :
    IsRealProjectiveSpace I M ↔ Nonempty (FinRealProjectiveSpace 3 ≃ₘ^∞⟮𝓡 3, I⟯ M) := by
  have hl := FinRealProjectiveSpace.isLocalDiffeomorph_proj (n := 3)
  have hs := FinRealProjectiveSpace.surjective_proj 3
  constructor
  · rintro ⟨π, hπ, hsurj, hfib⟩
    let e := (hl.isOpenMap.isQuotientMap hl.contMDiff.continuous hs).homeomorphOfKerEq
      (hπ.isOpenMap.isQuotientMap hπ.contMDiff.continuous hsurj)
      fun x y => FinRealProjectiveSpace.proj_eq_proj_iff.trans (hfib x y).symm
    have : T2Space M := e.t2Space
    have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
      isConnected_iff_connectedSpace.1 (isConnected_sphere (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
    have : ConnectedSpace (FinRealProjectiveSpace 3) := hs.connectedSpace hl.contMDiff.continuous
    have : ConnectedSpace M := e.surjective.connectedSpace e.continuous
    obtain ⟨Φ, -⟩ := Skein.RP3.exists_diffeomorph_of_cover π hπ hfib
    obtain ⟨Ψ, -⟩ := Skein.RP3.exists_diffeomorph_of_cover (FinRealProjectiveSpace.proj 3) hl
      fun _ _ => FinRealProjectiveSpace.proj_eq_proj_iff
    exact ⟨Ψ.symm.trans Φ⟩
  · rintro ⟨Φ⟩
    exact ⟨Φ ∘ FinRealProjectiveSpace.proj 3,
      fun x => (hl x).comp I M (Φ.isLocalDiffeomorph _), Φ.surjective.comp hs,
      fun _ _ => Φ.injective.eq_iff.trans FinRealProjectiveSpace.proj_eq_proj_iff⟩

/-- Real projective three-space is homeomorphic to the group of rotations of space. -/
theorem nonempty_homeomorph_specialOrthogonalGroup (h : IsRealProjectiveSpace I M) :
    Nonempty (M ≃ₜ specialOrthogonalGroup (Fin 3) ℝ) := by
  obtain ⟨π, hπ, hsurj, hfib⟩ := h
  let e := Quaternion.linearIsometryEquivTuple
  have hq : IsQuotientMap π := hπ.isOpenMap.isQuotientMap hπ.contMDiff.continuous hsurj
  have : CompactSpace M := hsurj.compactSpace hπ.contMDiff.continuous
  have hn : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ‖e.symm x‖ = 1 := fun x => by
    rw [LinearIsometryEquiv.norm_map, norm_eq_of_mem_sphere]
  let F : C(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, specialOrthogonalGroup (Fin 3) ℝ) :=
    ⟨fun x => ⟨Gauge.rotationMatrix (e.symm x),
      Gauge.rotationMatrix_mem_specialOrthogonalGroup (hn x)⟩,
      (Gauge.continuous_rotationMatrix.comp
        (e.symm.continuous.comp continuous_subtype_val)).subtype_mk _⟩
  have hF : ∀ x y, F x = F y ↔ π x = π y := fun x y => by
    rw [hfib, Subtype.ext_iff]
    refine (Gauge.rotationMatrix_eq_iff (hn x) (hn y)).trans (or_congr ?_ ?_)
    · rw [e.symm.injective.eq_iff, eq_comm, Subtype.ext_iff]
    · rw [← map_neg, e.symm.injective.eq_iff, Subtype.ext_iff, eq_comm, neg_eq_iff_eq_neg]
      rfl
  let G := hq.lift (f := ⟨π, hπ.contMDiff.continuous⟩) F fun x y h => (hF x y).2 h
  have hG : ∀ x, G (π x) = F x := fun x => DFunLike.congr_fun
    (hq.lift_comp (f := ⟨π, hπ.contMDiff.continuous⟩) F fun x y h => (hF x y).2 h) x
  have hbij : Function.Bijective G := by
    constructor
    · intro a b hab
      obtain ⟨x, rfl⟩ := hsurj a
      obtain ⟨y, rfl⟩ := hsurj b
      exact (hF x y).1 ((hG x).symm.trans (hab.trans (hG y)))
    · rintro ⟨R, hR⟩
      obtain ⟨q, hq, rfl⟩ := Gauge.exists_rotationMatrix_eq hR
      refine ⟨π ⟨e q, mem_sphere_zero_iff_norm.2 ((e.norm_map q).trans hq)⟩, (hG _).trans ?_⟩
      exact Subtype.ext (congrArg Gauge.rotationMatrix (e.symm_apply_apply q))
  exact ⟨G.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hbij)⟩

/-- Real projective three-space is homeomorphic to the space of unit tangent vectors `(P, v)` of
the 2-sphere: `P` is a point of the sphere and `v` a unit vector perpendicular to it. -/
theorem nonempty_homeomorph_unitTangentVectors (h : IsRealProjectiveSpace I M) :
    Nonempty (M ≃ₜ {x : (Fin 3 → ℝ) × (Fin 3 → ℝ) //
      x.1 ⬝ᵥ x.1 = 1 ∧ x.2 ⬝ᵥ x.2 = 1 ∧ x.1 ⬝ᵥ x.2 = 0}) := by
  obtain ⟨e⟩ := nonempty_homeomorph_specialOrthogonalGroup h
  obtain ⟨π, hπ, hsurj, -⟩ := h
  have := (e.surjective.comp hsurj).compactSpace (e.continuous.comp hπ.contMDiff.continuous)
  have hR : ∀ R : specialOrthogonalGroup (Fin 3) ℝ, R.1ᵀ * R.1 = 1 := fun R =>
    (mem_orthogonalGroup_iff' (Fin 3) ℝ).1 (mem_specialOrthogonalGroup_iff.1 R.2).1
  have hcol : ∀ (R : specialOrthogonalGroup (Fin 3) ℝ) (i j : Fin 3),
      R.1.col i ⬝ᵥ R.1.col j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := fun R i j =>
    congrFun (congrFun (hR R) i) j
  have hadj : ∀ R : specialOrthogonalGroup (Fin 3) ℝ, R.1ᵀ = R.1.adjugate := fun R => by
    have h1 : R.1 * R.1ᵀ = 1 := mul_eq_one_comm.1 (hR R)
    calc R.1ᵀ = (R.1.adjugate * R.1) * R.1ᵀ := by
          rw [adjugate_mul, (mem_specialOrthogonalGroup_iff.1 R.2).2, one_smul, one_mul]
      _ = R.1.adjugate := by rw [mul_assoc, h1, mul_one]
  let f (R : specialOrthogonalGroup (Fin 3) ℝ) : {x : (Fin 3 → ℝ) × (Fin 3 → ℝ) //
      x.1 ⬝ᵥ x.1 = 1 ∧ x.2 ⬝ᵥ x.2 = 1 ∧ x.1 ⬝ᵥ x.2 = 0} :=
    ⟨(R.1.col 0, R.1.col 1), by rw [hcol]; rfl, by rw [hcol]; rfl, by rw [hcol]; rfl⟩
  have hf : Continuous f := by
    refine Continuous.subtype_mk (.prodMk ?_ ?_) _ <;>
    · exact continuous_pi fun i => (continuous_subtype_val.matrix_elem i _)
  have hbij : Function.Bijective f := by
    constructor
    · intro R S hRS
      obtain ⟨h0, h1⟩ := Prod.ext_iff.1 (congrArg Subtype.val hRS)
      have h2 : ∀ i, R.1 i 0 = S.1 i 0 := congrFun h0
      have h3 : ∀ i, R.1 i 1 = S.1 i 1 := congrFun h1
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      fin_cases j
      · exact h2 i
      · exact h3 i
      · have hR2 := congrFun (congrFun (hadj R) 2) i
        have hS2 := congrFun (congrFun (hadj S) 2) i
        rw [adjugate_fin_three] at hR2 hS2
        change R.1 i 2 = S.1 i 2
        rw [transpose_apply] at hR2 hS2
        rw [hR2, hS2]
        fin_cases i <;> simp [h2, h3]
    · rintro ⟨⟨P, v⟩, hP, hv, hPv⟩
      simp only [dotProduct, Fin.sum_univ_three] at hP hv hPv
      let R : Matrix (Fin 3) (Fin 3) ℝ := !![P 0, v 0, P 1 * v 2 - P 2 * v 1;
        P 1, v 1, P 2 * v 0 - P 0 * v 2; P 2, v 2, P 0 * v 1 - P 1 * v 0]
      have hR1 : Rᵀ * R = 1 := by
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp only [R, mul_apply, Fin.sum_univ_three, transpose_apply, of_apply, Fin.zero_eta,
            Fin.mk_one, Fin.reduceFinMk, cons_val, one_apply, Fin.reduceEq, if_true, if_false]
        all_goals first
          | linear_combination hP
          | linear_combination hv
          | linear_combination hPv
          | ring1
          | linear_combination (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * hP + hv -
              (P 0 * v 0 + P 1 * v 1 + P 2 * v 2) * hPv
      have hR2 : R.det = 1 := by
        simp only [R, det_fin_three, of_apply, cons_val]
        linear_combination (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * hP + hv -
          (P 0 * v 0 + P 1 * v 1 + P 2 * v 2) * hPv
      refine ⟨⟨R, mem_specialOrthogonalGroup_iff.2
        ⟨(mem_orthogonalGroup_iff' (Fin 3) ℝ).2 hR1, hR2⟩⟩, Subtype.ext (Prod.ext ?_ ?_)⟩ <;>
      · funext i
        fin_cases i <;> rfl
  exact ⟨e.trans (hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij))⟩

end Checks.RealProjectiveSpace
