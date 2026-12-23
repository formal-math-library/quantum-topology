/-
The determinant of the coordinates adapted to a cluster at the boundary.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterFace
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterModel
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.PolarModel
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingDeterminant

/-!
# The determinant of the coordinates of a cluster at the boundary

The scale of a cluster, the outer configuration and the relative positions at scale one are
coordinates of configurations.  Their standard frame has as determinant the sign of the order of
the points in the face of the cluster, so that the change of variables needs only the power of
the scale.

## Main definitions

* `BVBFV.boundaryPolarMap`: the linear coordinates.

## Main results

* `BVBFV.det_boundaryPolarFrame`: the determinant.
* `BVBFV.det_relativeFrame`: the sign of the frame of relative positions at the boundary.

This file contains lemmas and auxiliary definitions only.
-/

open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m : ℕ}

/-- The horizontal part of a horizontal coordinate vector. -/
theorem horizontalPart_single_succ (a : Fin n) :
    horizontalPart (EuclideanSpace.single a.succ (1 : ℝ)) = EuclideanSpace.single a 1 := by
  ext i
  simp [horizontalPart, Fin.succ_inj]

/-- The horizontal part of the vertical vector. -/
theorem horizontalPart_single_zero (r : ℝ) :
    horizontalPart (EuclideanSpace.single (0 : Fin (n + 1)) r) = 0 := by
  ext i
  simp [horizontalPart, Fin.succ_ne_zero]

/-- The horizontal part of zero. -/
theorem horizontalPart_zero : horizontalPart (0 : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
  ext i
  simp [horizontalPart]

/-- The lift of a coordinate vector. -/
theorem horizontalLift_single_one (a : Fin n) :
    horizontalLift n (EuclideanSpace.single a 1) = EuclideanSpace.single a.succ 1 := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [horizontalLift_apply_zero, (Fin.succ_ne_zero a).symm]
  · simp [horizontalLift_apply_succ, Fin.succ_inj]

/-- The list of points of a configuration in the order of the factors is free of repetition. -/
theorem nodup_of_forall_mem {L : List (Fin k ⊕ Fin m)} (hlen : L.length = k + m)
    (h : ∀ p, p ∈ L) : L.Nodup := by
  have hcard : L.toFinset.card = L.length := by
    rw [Finset.eq_univ_iff_forall.2 fun p => List.mem_toFinset.2 (h p), Finset.card_univ, hlen]
    simp
  rw [List.card_toFinset] at hcard
  exact List.dedup_eq_self.1 ((List.dedup_sublist L).eq_of_length hcard)

/-- The sign of the frame of relative positions at the boundary. -/
theorem det_relativeFrame {k' m' : ℕ} :
    (configurationBasis n k' m').det relativeFrame = (-1) ^ k' := by
  let s : Fin (k' * (n + 1) + m' * n) → ℝ := fun i => match coordinateIndex n k' m' i with
    | Sum.inl (_, a) => if a = 0 then -1 else 1
    | Sum.inr _ => 1
  have hrel : (relativeFrame : Fin (k' * (n + 1) + m' * n) → ConfigurationVector n k' m') =
      fun i => s i • configurationBasis n k' m' i := funext fun i => by
    rw [configurationBasis_apply]
    simp only [relativeFrame, s]
    rcases coordinateIndex n k' m' i with ⟨v, a⟩ | ⟨v, a⟩
    · by_cases ha : a = 0
      · simp only [ha, if_true, neg_one_smul, Prod.neg_mk, neg_zero]
        refine Prod.ext ?_ rfl
        dsimp only
        rw [← Pi.single_neg]
        refine congrArg _ ?_
        ext i'
        simp [apply_ite]
      · simp [ha]
    · simp
  rw [hrel, AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one,
    ← Equiv.prod_comp (coordinateIndex n k' m').symm, Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp [s]

section Boundary

variable {k' kOut m' mOut : ℕ} (σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k)
  (π : Fin m' ⊕ Fin mOut ≃ Fin m)

/-- The scale, outer configuration and relative positions as coordinates of configurations. -/
def boundaryPolarMap : PolarModel n kOut (mOut + 1) k' m' →L[ℝ] ConfigurationVector n k m :=
  (boundaryModelMap σ π 1).comp
    (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))

/-- The coordinates by the model map. -/
theorem boundaryPolarMap_apply (z : PolarModel n kOut (mOut + 1) k' m') :
    boundaryPolarMap σ π z = boundaryModelMap σ π 1 (z.2.1, (z.1, z.2.2)) :=
  rfl

/-- Scaled relative positions are a scaled slice. -/
theorem boundaryPolarMap_polarScale (z : PolarModel n kOut (mOut + 1) k' m') :
    boundaryPolarMap σ π (polarScale z) =
      boundaryModelMap σ π 1 (z.2.1, z.1 • boundarySlice z.2.2) := by
  simp [boundaryPolarMap_apply, polarScale, boundarySlice]

include σ π in
/-- The dimensions add up. -/
theorem boundaryPolar_card :
    k * (n + 1) + m * n = kOut * (n + 1) + (mOut + 1) * n + 1 + (k' * (n + 1) + m' * n) := by
  have hk : k = k' + 1 + kOut := by simpa using (Fintype.card_congr σ).symm
  have hm : m = m' + mOut := by simpa using (Fintype.card_congr π).symm
  subst hk hm
  ring

/-- The shift of the cluster along with its first point. -/
def boundaryShear : ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m :=
  let F : ConfigurationVector n k m →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (horizontalProj n).comp
      ((ContinuousLinearMap.proj (σ (Sum.inl 0))).comp (ContinuousLinearMap.fst ℝ _ _))
  (ContinuousLinearMap.pi fun v => Sum.elim
      (Fin.cases (motive := fun _ => ConfigurationVector n k m →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))) 0 fun _ => (horizontalLift n).comp F)
      (fun _ => 0) (σ.symm v)).prod
    (ContinuousLinearMap.pi fun b => Sum.elim (fun _ => F) (fun _ => 0) (π.symm b))

/-- The shift squares to zero. -/
theorem boundaryShear_comp_self (w : ConfigurationVector n k m) :
    boundaryShear σ π (boundaryShear σ π w) = 0 := by
  have h0 : (boundaryShear σ π w).1 (σ (Sum.inl 0)) = 0 := by simp [boundaryShear]
  refine Prod.ext (funext fun v => ?_) (funext fun b => ?_)
  · obtain ⟨i | i, rfl⟩ := σ.surjective v
    · obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
      · simp [boundaryShear]
      · have h1 : ∀ w', (boundaryShear σ π w').1 (σ (Sum.inl i.succ)) =
            horizontalLift n (horizontalProj n (w'.1 (σ (Sum.inl 0)))) := fun w' => by
          simp [boundaryShear]
        rw [h1, h0, map_zero, map_zero]
        rfl
    · simp [boundaryShear]
  · obtain ⟨i | i, rfl⟩ := π.surjective b
    · have h1 : ∀ w', (boundaryShear σ π w').2 (π (Sum.inl i)) =
          horizontalProj n (w'.1 (σ (Sum.inl 0))) := fun w' => by
        simp [boundaryShear]
      rw [h1, h0, map_zero]
      rfl
    · simp [boundaryShear]

/-- The coordinate of the configuration to an outer one. -/
def boundaryOuterCoordinate :
    (Fin kOut × Fin (n + 1)) ⊕ (Fin (mOut + 1) × Fin n) →
      (Fin k × Fin (n + 1)) ⊕ (Fin m × Fin n)
  | Sum.inl (v, a) => Sum.inl (σ (Sum.inr v), a)
  | Sum.inr (b, a) =>
      Fin.cases (Sum.inl (σ (Sum.inl 0), a.succ)) (fun b => Sum.inr (π (Sum.inr b), a)) b

/-- The coordinate of the configuration to a relative one. -/
def boundaryInnerCoordinate :
    (Fin k' × Fin (n + 1)) ⊕ (Fin m' × Fin n) → (Fin k × Fin (n + 1)) ⊕ (Fin m × Fin n)
  | Sum.inl (v, a) => Sum.inl (σ (Sum.inl v.succ), a)
  | Sum.inr (b, a) => Sum.inr (π (Sum.inl b), a)

/-- The values of the coordinates at the points. -/
theorem boundaryPolarMap_values (z : PolarModel n kOut (mOut + 1) k' m') :
    (boundaryPolarMap σ π z).1 (σ (Sum.inl 0)) =
        horizontalLift n (z.2.1.2 0) + z.1 • EuclideanSpace.single 0 1 ∧
      (∀ i : Fin k', (boundaryPolarMap σ π z).1 (σ (Sum.inl i.succ)) =
        horizontalLift n (z.2.1.2 0) + z.2.2.1 i) ∧
      (∀ i, (boundaryPolarMap σ π z).1 (σ (Sum.inr i)) = z.2.1.1 i) ∧
      (∀ i, (boundaryPolarMap σ π z).2 (π (Sum.inl i)) = z.2.1.2 0 + z.2.2.2 i) ∧
      ∀ i, (boundaryPolarMap σ π z).2 (π (Sum.inr i)) = z.2.1.2 i.succ := by
  refine ⟨?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;>
    simp [boundaryPolarMap_apply, boundaryModelMap_fst_inl, boundaryModelMap_fst_inr,
      boundaryModelMap_snd_inl, boundaryModelMap_snd_inr, boundaryModelBulk]

/-- The shift at the points. -/
theorem boundaryShear_values (w : ConfigurationVector n k m) :
    (boundaryShear σ π w).1 (σ (Sum.inl 0)) = 0 ∧
      (∀ i : Fin k', (boundaryShear σ π w).1 (σ (Sum.inl i.succ)) =
        horizontalLift n (horizontalProj n (w.1 (σ (Sum.inl 0))))) ∧
      (∀ i, (boundaryShear σ π w).1 (σ (Sum.inr i)) = 0) ∧
      (∀ i, (boundaryShear σ π w).2 (π (Sum.inl i)) =
        horizontalProj n (w.1 (σ (Sum.inl 0)))) ∧
      ∀ i, (boundaryShear σ π w).2 (π (Sum.inr i)) = 0 := by
  refine ⟨?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩ <;> simp [boundaryShear]

/-- The frame is the shift of coordinate vectors. -/
theorem boundaryPolarMap_vectors :
    boundaryPolarMap σ π (1, 0) =
        (1 + (boundaryShear (n := n) σ π).toLinearMap)
          (coordinateVector (Sum.inl (σ (Sum.inl 0), 0))) ∧
      (∀ c, boundaryPolarMap σ π (0, (coordinateVector c, 0)) =
        (1 + (boundaryShear (n := n) σ π).toLinearMap)
          (coordinateVector (boundaryOuterCoordinate σ π c))) ∧
      ∀ c, boundaryPolarMap σ π (0, (0, coordinateVector c)) =
        (1 + (boundaryShear (n := n) σ π).toLinearMap)
          (coordinateVector (boundaryInnerCoordinate σ π c)) := by
  obtain H := fun z => boundaryPolarMap_values (n := n) σ π z
  obtain S := fun w => boundaryShear_values (n := n) σ π w
  have key : ∀ z w,
      (∀ v, (boundaryPolarMap σ π z).1 v = w.1 v + (boundaryShear σ π w).1 v) →
      (∀ b, (boundaryPolarMap σ π z).2 b = w.2 b + (boundaryShear σ π w).2 b) →
      boundaryPolarMap σ π z = (1 + (boundaryShear (n := n) σ π).toLinearMap) w :=
    fun z w h1 h2 => Prod.ext (funext h1) (funext h2)
  refine ⟨key _ _ ?_ ?_, fun c => key _ _ ?_ ?_, fun c => key _ _ ?_ ?_⟩
  all_goals
    intro v
    first
      | obtain ⟨i | i, rfl⟩ := σ.surjective v
      | obtain ⟨i | i, rfl⟩ := π.surjective v
  all_goals try obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
  all_goals try rcases c with ⟨u, a⟩ | ⟨u, a⟩
  all_goals try obtain rfl | ⟨u, rfl⟩ := Fin.eq_zero_or_eq_succ u
  all_goals
    simp [(H _).1, (H _).2.1, (H _).2.2.1, (H _).2.2.2.1, (H _).2.2.2.2, (S _).1, (S _).2.1,
      (S _).2.2.1, (S _).2.2.2.1, (S _).2.2.2.2, coordinateVector_eq, boundaryOuterCoordinate,
      boundaryInnerCoordinate, Pi.single_apply, σ.injective.eq_iff, π.injective.eq_iff,
      horizontalPart_single_succ, horizontalPart_single_zero, horizontalLift_single_one,
      apply_ite, Fin.succ_inj, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, horizontalPart_zero]
  all_goals exact fun h1 h2 => absurd h1 h2

/-- The points in the order of the face. -/
def boundaryPointList : List (Fin k ⊕ Fin m) :=
  Sum.inl (σ (Sum.inl 0)) ::
    ((List.finRange kOut).map fun i => Sum.inl (σ (Sum.inr i))) ++
    ((List.finRange mOut).map fun i => Sum.inr (π (Sum.inr i))) ++
    ((List.finRange k').map fun i => Sum.inl (σ (Sum.inl i.succ))) ++
    (List.finRange m').map fun i => Sum.inr (π (Sum.inl i))

/-- The points in the order of the face are distinct. -/
theorem nodup_boundaryPointList : (boundaryPointList σ π).Nodup := by
  refine nodup_of_forall_mem ?_ fun p => ?_
  · have hk : k = k' + 1 + kOut := by simpa using (Fintype.card_congr σ).symm
    have hm : m = m' + mOut := by simpa using (Fintype.card_congr π).symm
    simp [boundaryPointList]
    omega
  · rcases p with v | b
    · obtain ⟨i | i, rfl⟩ := σ.surjective v
      · obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;> simp [boundaryPointList]
      · simp [boundaryPointList]
    · obtain ⟨i | i, rfl⟩ := π.surjective b <;> simp [boundaryPointList]

/-- **The determinant of the frame of a boundary cluster.** -/
theorem det_boundaryPolarFrame :
    (configurationBasis n k m).det
        (polarFrame (boundaryPolarMap σ π) (boundaryPolar_card σ π)
          ⇑(configurationBasis n k' m')) =
      signValue (sortingSign (boundaryClusterOrder (n := n) σ π)) := by
  obtain ⟨h1, h2, h3⟩ := boundaryPolarMap_vectors (n := n) σ π
  set T := 1 + (boundaryShear (n := n) σ π).toLinearMap
  let r : (Fin k × Fin (n + 1)) ⊕ (Fin m × Fin n) := Sum.inl (σ (Sum.inl 0), 0)
  let B := (List.finRange kOut).flatMap fun i =>
    pointCoordinates (k := k) (m := m) n (Sum.inl (σ (Sum.inr i)))
  let F : List ((Fin k × Fin (n + 1)) ⊕ (Fin m × Fin n)) :=
    (List.finRange n).map fun a => Sum.inl (σ (Sum.inl 0), a.succ)
  let post :=
    ((List.finRange mOut).flatMap fun i =>
      pointCoordinates (k := k) (m := m) n (Sum.inr (π (Sum.inr i)))) ++
    (((List.finRange k').flatMap fun i =>
      pointCoordinates (k := k) (m := m) n (Sum.inl (σ (Sum.inl i.succ)))) ++
    (List.finRange m').flatMap fun i =>
      pointCoordinates (k := k) (m := m) n (Sum.inr (π (Sum.inl i))))
  have hP : (boundaryPointList σ π).flatMap (pointCoordinates n) =
      [r] ++ (F ++ (B ++ post)) := by
    simp [boundaryPointList, r, F, B, post, pointCoordinates, List.finRange_succ,
      List.flatMap_map, Function.comp_def]
  have hnd : ([r] ++ (B ++ (F ++ post))).Nodup := by
    have := hP ▸ nodup_flatMap_pointCoordinates (n := n) (nodup_boundaryPointList σ π)
    refine (List.Perm.nodup_iff ?_).1 this
    refine List.Perm.append_left _ ?_
    simpa [List.append_assoc] using
      (List.perm_append_comm (l₁ := F) (l₂ := B)).append_right post
  have hv : List.ofFn (polarFrame (boundaryPolarMap σ π) (boundaryPolar_card σ π)
      ⇑(configurationBasis n k' m')) =
      ([r] ++ (B ++ (F ++ post))).map fun c => T (coordinateVector c) := by
    have hg := List.ofFn_congr (boundaryPolar_card (n := n) σ π).symm fun i =>
      boundaryPolarMap σ π (Fin.append
        (Fin.cons (1, 0) fun i => (0, (configurationBasis n kOut (mOut + 1) i, 0)))
        (fun i => (0, (0, configurationBasis n k' m' i))) i)
    unfold polarFrame
    rw [← hg, ← Function.comp_def (boundaryPolarMap σ π), ← List.map_ofFn, List.ofFn_fin_append,
      List.ofFn_cons, List.map_append, List.map_cons, h1,
      List.ofFn_comp' (configurationBasis n kOut (mOut + 1)) fun u =>
        ((0 : ℝ), (u, (0 : ConfigurationVector n k' m'))),
      List.ofFn_comp' (configurationBasis n k' m') fun u =>
        ((0 : ℝ), ((0 : ConfigurationVector n kOut (mOut + 1)), u)),
      ofFn_configurationBasis, ofFn_configurationBasis]
    simp only [List.map_map, Function.comp_def, h2, h3]
    simp [r, B, F, post, pointCoordinates, boundaryOuterCoordinate, boundaryInnerCoordinate,
      List.finRange_succ, List.map_flatMap, List.flatMap_map, Function.comp_def]
  rw [det_configurationBasis_of_map_list hnd T hv,
    det_one_add_of_comp_self_eq_zero _ (LinearMap.ext (boundaryShear_comp_self σ π)), one_mul]
  congr 1
  simp only [keyed, List.map_append]
  rw [sortingSign_swap_blocks]
  · have hdeg : Even (degreeTotal (B.map fun c => ((1 : ℤ), coordinateKey c)) *
        degreeTotal (F.map fun c => ((1 : ℤ), coordinateKey c))) := by
      have e1 : degreeTotal (B.map fun c => ((1 : ℤ), coordinateKey c)) =
          (kOut * (n + 1) : ℕ) := by
        simp [B, degreeTotal, pointCoordinates, Function.comp_def, List.length_flatMap]
      have e2 : degreeTotal (F.map fun c => ((1 : ℤ), coordinateKey c)) = (n : ℕ) := by
        simp [F, degreeTotal, Function.comp_def]
      rw [e1, e2, ← Nat.cast_mul, Int.even_coe_nat, mul_assoc]
      exact Even.mul_left (by simpa [mul_comm] using Nat.even_mul_succ_self n) _
    rw [Int.negOnePow_even _ hdeg, one_mul]
    simp only [← List.map_append]
    rw [← hP]
    exact (sortingSign_pointCoordinates _ (nodup_boundaryPointList σ π)).trans (by
      simp [keyed, boundaryPointList, boundaryClusterOrder, pointDimension, pointKey,
        Function.comp_def])
  · intro x hx y hy he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    have hcd : d = c := (coordinateIndex n k m).symm.injective (Fin.ext he)
    subst hcd
    simp [B, F, pointCoordinates] at hc hd
    obtain ⟨a, rfl⟩ := hd
    simp [σ.injective.eq_iff] at hc

end Boundary

end BVBFV
