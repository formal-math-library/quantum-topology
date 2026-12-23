/-
Lemmas only: the orientation of six-space by tamed complex structures.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.AlmostComplexOrientation
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.Hits
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Manifold.SpinHalfPlane

/-!
# The orientation of six-space

Complex structures that are tamed by the same two-form give the same orientation.  So a map to
six-space preserves the orientation if the form of the structure is positive on the complex lines of
six-space.

## Main results

* `SkeinCount.AlmostComplex.orientation_eq_of_det_pos`: near structures give one orientation.
* `SkeinCount.AlmostComplex.orientation_eq_of_tame`: tamed structures give one orientation.
* `BareCurves.roomOrientation_eq`: the standard orientation of six-space.
* `BareCurves.preservesAt_roomOrientation`: maps that preserve the orientation.
-/

open Filter Function Manifold Module Set SkeinCount
open scoped ContDiff

noncomputable section

/-- Complex structures `J` and `J'` give the same orientation if `1 - J J'` has a positive
determinant: it carries frames of `J'` to frames of `J`. -/
theorem SkeinCount.AlmostComplex.orientation_eq_of_det_pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {J J' : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) (h : 0 < LinearMap.det (1 - J ∘ₗ J'))
    {b b' : Basis (Fin (finrank ℝ V)) ℝ V} (hb : IsComplexFrame J b)
    (hb' : IsComplexFrame J' b') : b.orientation = b'.orientation := by
  have hJJ (v : V) : J (J v) = -v := LinearMap.congr_fun hJ v
  have hJJ' (v : V) : J' (J' v) = -v := LinearMap.congr_fun hJ' v
  let S : V ≃ₗ[ℝ] V := LinearMap.equivOfDetNeZero (1 - J ∘ₗ J') h.ne'
  have hS (v : V) : S v = v - J (J' v) := rfl
  have h1 : IsComplexFrame J (b'.map S) := fun k l hk hl => by
    rw [Basis.map_apply, Basis.map_apply, hS, hS, hb' k l hk hl, hJJ', map_sub, hJJ, map_neg,
      sub_neg_eq_add, sub_neg_eq_add, add_comm]
  rw [orientation_eq hJ hb h1, eq_comm, Basis.orientation_eq_iff_det_pos]
  have h2 : (b'.map S : Fin (finrank ℝ V) → V) =
      (1 - J ∘ₗ J' : V →ₗ[ℝ] V) ∘ b' := rfl
  rwa [h2, Basis.det_comp, Basis.det_self, mul_one]

/-- Complex structures that are tamed by the same form give the same orientation. -/
theorem SkeinCount.AlmostComplex.orientation_eq_of_tame {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {J J' : V →ₗ[ℝ] V} (hJ : J ∘ₗ J = -LinearMap.id)
    (hJ' : J' ∘ₗ J' = -LinearMap.id) {β : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (h : ∀ v ≠ 0, 0 < β v (J v))
    (h' : ∀ v ≠ 0, 0 < β v (J' v)) {b b' : Basis (Fin (finrank ℝ V)) ℝ V}
    (hb : IsComplexFrame J b) (hb' : IsComplexFrame J' b') : b.orientation = b'.orientation := by
  have hJJ (v : V) : J (J v) = -v := LinearMap.congr_fun hJ v
  -- the maps `1 - s J J'` are invertible
  let A : V →L[ℝ] V := (J ∘ₗ J').toContinuousLinearMap
  have h1 (s : ℝ) (hs : 0 ≤ s) : (1 - s • A).det ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have h2 : v = s • J (J' v) := sub_eq_zero.1 hv
    have h3 : J v = -(s • J' v) := by
      conv_lhs => rw [h2, map_smul, hJJ, smul_neg]
    have h4 := h v hv0
    rw [h3, map_neg, map_smul, smul_eq_mul] at h4
    nlinarith [h' v hv0]
  have h2 : 0 < (1 - (1 : ℝ) • A).det := by
    by_contra h0
    have hc : ContinuousOn (fun s : ℝ => (1 - s • A).det) (Icc 0 1) :=
      (ContinuousLinearMap.continuous_det.comp (by fun_prop)).continuousOn
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' zero_le_one hc ⟨not_lt.1 h0, by
      rw [zero_smul, sub_zero]
      exact zero_le_one.trans_eq LinearMap.det_id.symm⟩
    exact h1 s hs.1 hs0
  rw [one_smul] at h2
  exact orientation_eq_of_det_pos hJ hJ' h2 hb hb'

namespace BareCurves

/-- The standard basis of a product of two Euclidean spaces. -/
def pairBasis (m n : ℕ) :
    Basis (Fin (m + n)) ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) :=
  ((EuclideanSpace.basisFun (Fin m) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis).reindex finSumFinEquiv

/-- The first vectors of the standard basis. -/
theorem pairBasis_inl {m n : ℕ} (a : Fin m) :
    pairBasis m n (finSumFinEquiv (Sum.inl a)) = (EuclideanSpace.single a 1, 0) := by
  rw [pairBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
  simp

/-- The last vectors of the standard basis. -/
theorem pairBasis_inr {m n : ℕ} (a : Fin n) :
    pairBasis m n (finSumFinEquiv (Sum.inr a)) = (0, EuclideanSpace.single a 1) := by
  rw [pairBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
  simp

/-- The dimension of six-space. -/
theorem finrank_room : 2 + 4 = finrank ℝ Room := by
  rw [Module.finrank_prod]
  simp

/-- The standard orientation of six-space. -/
theorem roomOrientation_eq (r : Room) :
    roomOrientation.toFun r = ((pairBasis 2 4).reindex (finCongr finrank_room)).orientation := by
  refine Eq.trans ?_ (Orientation.prod_reindex_orientation finrank_euclideanSpace_fin
    finrank_euclideanSpace_fin (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis finrank_room)
  rw [Manifold.orientation_basisFun_reindex 2 0, Manifold.orientation_basisFun_reindex 4 0]
  rfl

/-- Multiplication by `i` on six-space. -/
def roomTurn : Room →ₗ[ℝ] Room where
  toFun r := (!₂[-r.1 1, r.1 0], !₂[-r.2 1, r.2 0, -r.2 3, r.2 2])
  map_add' r s := by ext i <;> fin_cases i <;> simp [add_comm]
  map_smul' a r := by ext i <;> fin_cases i <;> simp

private theorem roomTurn_comp_self : roomTurn ∘ₗ roomTurn = -LinearMap.id :=
  LinearMap.ext fun r => by ext i <;> fin_cases i <;> simp [roomTurn]

/-- The standard basis of six-space is a complex frame. -/
private theorem isComplexFrame_room :
    AlmostComplex.IsComplexFrame roomTurn ((pairBasis 2 4).reindex (finCongr finrank_room)) := by
  have key (k l : Fin 6) (hk : Even (k : ℕ)) (hl : (l : ℕ) = k + 1) :
      pairBasis 2 4 l = roomTurn (pairBasis 2 4 k) := by
    fin_cases k <;> fin_cases l <;>
      first | exact absurd hl (by decide) | exact absurd hk (by decide) | skip
    · refine (pairBasis_inl 1).trans (Eq.trans ?_ (congrArg roomTurn (pairBasis_inl 0)).symm)
      ext i <;> fin_cases i <;> simp [roomTurn]
    · refine (pairBasis_inr 1).trans (Eq.trans ?_ (congrArg roomTurn (pairBasis_inr 0)).symm)
      ext i <;> fin_cases i <;> simp [roomTurn]
    · refine (pairBasis_inr 3).trans (Eq.trans ?_ (congrArg roomTurn (pairBasis_inr 2)).symm)
      ext i <;> fin_cases i <;> simp [roomTurn]
  intro k l hk hl
  rw [Basis.reindex_apply, Basis.reindex_apply]
  exact key _ _ hk hl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {room : X → Room}

/-- A map to six-space preserves the orientation if the almost complex structure and multiplication
by `i` are tamed by the same form. -/
theorem preservesAt_roomOrientation {J : EndoField E X} (hJ : IsAlmostComplexStructure J) {x : X}
    {K : E →L[ℝ] E} (hK : K = J x) {L : E ≃ₗ[ℝ] Room}
    (hL : ∀ v, L v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Room) room x v) {β : E →ₗ[ℝ] E →ₗ[ℝ] ℝ}
    (h : ∀ v ≠ 0, 0 < β v (K v)) (h' : ∀ v ≠ 0, 0 < β v (L.symm (roomTurn (L v)))) :
    (almostComplexOrientation hJ).PreservesAt roomOrientation room x := by
  refine ⟨L, hL, ?_⟩
  let b : Basis (Fin (finrank ℝ E)) ℝ E := (AlmostComplex.exists_frame hJ x).choose
  have hb : AlmostComplex.IsComplexFrame K.toLinearMap b := by
    rw [hK]
    exact (AlmostComplex.exists_frame hJ x).choose_spec
  have hKK (v : E) : K (K v) = -v := by
    rw [hK]
    exact congrArg (fun T : E →L[ℝ] E => T v) (hJ.comp_self x)
  rw [roomOrientation_eq]
  refine Eq.trans (b := ((b.map L).reindex (finCongr L.finrank_eq)).orientation) ?_ ?_
  · rw [Basis.orientation_reindex, Basis.orientation_map]
    rfl
  · refine AlmostComplex.orientation_eq_of_tame (J := L.toLinearMap ∘ₗ K.toLinearMap ∘ₗ
      L.symm.toLinearMap) (J' := roomTurn) (β := β.compl₁₂ L.symm.toLinearMap L.symm.toLinearMap)
      (LinearMap.ext fun r => ?_) roomTurn_comp_self (fun r hr => ?_) (fun r hr => ?_)
      (fun k l hk hl => ?_) isComplexFrame_room
    · simp [hKK]
    · simpa using h (L.symm r) (L.symm.map_ne_zero_iff.2 hr)
    · simpa using h' (L.symm r) (L.symm.map_ne_zero_iff.2 hr)
    · rw [Basis.reindex_apply, Basis.reindex_apply, Basis.map_apply, Basis.map_apply,
        hb ((finCongr L.finrank_eq).symm k) ((finCongr L.finrank_eq).symm l) hk hl]
      simp

end BareCurves
