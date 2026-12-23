/-
The determinant of the coordinates adapted to a cluster in the interior.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ClusterFace
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FaceBound
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ModelDeterminant

/-!
# The determinant of the coordinates of a cluster in the interior

The first coordinate of the second point, the outer configuration and the relative positions on
the slice where that coordinate is one are coordinates of configurations.  On the slice `ε` their
standard frame has as determinant `ε` times the sign of the order of the points in the face of
the cluster, up to the parity of the dimension of the boundary points.

## Main definitions

* `BVBFV.interiorPolarMap`: the linear coordinates.

## Main results

* `BVBFV.interiorPolarMap_polarScale`: scaled relative positions are a scaled slice.
* `BVBFV.det_interiorPolarFrame`: the determinant.
* `BVBFV.abs_interiorPolarSign`: it has absolute value one on the slices `± 1`.

This file contains lemmas and auxiliary definitions only.
-/

open Module

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k m j kOut : ℕ} (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k)

/-- The scale, outer configuration and relative positions on the slice `ε` as coordinates of
configurations. -/
def interiorPolarMap (ε : ℝ) : PolarModel n (kOut + 1) m j 1 →L[ℝ] ConfigurationVector n k m :=
  (interiorModelMap σ 1).comp
    (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
      ((interiorSliceCone ε).comp
        ((ContinuousLinearMap.fst ℝ _ _).prod
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))))

/-- The coordinates by the model map. -/
theorem interiorPolarMap_apply (ε : ℝ) (z : PolarModel n (kOut + 1) m j 1) :
    interiorPolarMap σ ε z = interiorModelMap σ 1 (z.2.1, interiorSlice (ε * z.1) z.2.2) :=
  rfl

/-- Scaled relative positions are a scaled slice. -/
theorem interiorPolarMap_polarScale (ε : ℝ) (z : PolarModel n (kOut + 1) m j 1) :
    interiorPolarMap σ ε (polarScale z) =
      interiorModelMap σ 1 (z.2.1, z.1 • interiorSlice ε z.2.2) := by
  have h := (interiorSliceCone (n := n) (j := j) ε).map_smul z.1 ((1 : ℝ), z.2.2)
  simp only [Prod.smul_mk, smul_eq_mul, mul_one, interiorSliceCone_apply] at h
  rw [interiorPolarMap_apply, ← h]
  rfl

include σ in
/-- The dimensions add up. -/
theorem interiorPolar_card :
    k * (n + 1) + m * n = (kOut + 1) * (n + 1) + m * n + 1 + (j * (n + 1) + 1 * n) := by
  have hk : k = j + 2 + kOut := by simpa using (Fintype.card_congr σ).symm
  subst hk
  ring

/-- The shift of the cluster along with its first point. -/
def interiorShear : ConfigurationVector n k m →L[ℝ] ConfigurationVector n k m :=
  (ContinuousLinearMap.pi fun v => Sum.elim
      (Fin.cases (motive := fun _ => ConfigurationVector n k m →L[ℝ]
        EuclideanSpace ℝ (Fin (n + 1))) 0 fun _ =>
          (ContinuousLinearMap.proj (σ (Sum.inl 0))).comp (ContinuousLinearMap.fst ℝ _ _))
      (fun _ => 0) (σ.symm v)).prod 0

/-- The shift at the points. -/
theorem interiorShear_values (w : ConfigurationVector n k m) :
    (interiorShear σ w).1 (σ (Sum.inl 0)) = 0 ∧
      (∀ i : Fin (j + 1), (interiorShear σ w).1 (σ (Sum.inl i.succ)) = w.1 (σ (Sum.inl 0))) ∧
      (∀ i, (interiorShear σ w).1 (σ (Sum.inr i)) = 0) ∧
      (interiorShear σ w).2 = 0 := by
  refine ⟨?_, fun i => ?_, fun i => ?_, ?_⟩ <;> simp [interiorShear]

/-- The shift squares to zero. -/
theorem interiorShear_comp_self (w : ConfigurationVector n k m) :
    interiorShear σ (interiorShear σ w) = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := interiorShear_values σ (interiorShear σ w)
  refine Prod.ext (funext fun v => ?_) h4
  obtain ⟨i | i, rfl⟩ := σ.surjective v
  · obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
    · exact h1
    · exact (h2 i).trans (interiorShear_values σ w).1
  · exact h3 i

/-- The coordinate of the configuration to an outer one. -/
def interiorOuterCoordinate :
    (Fin (kOut + 1) × Fin (n + 1)) ⊕ (Fin m × Fin n) →
      (Fin k × Fin (n + 1)) ⊕ (Fin m × Fin n)
  | Sum.inl (v, a) =>
      Fin.cases (Sum.inl (σ (Sum.inl 0), a)) (fun v => Sum.inl (σ (Sum.inr v), a)) v
  | Sum.inr c => Sum.inr c

/-- The coordinate of the configuration to a relative one. -/
def interiorInnerCoordinate :
    (Fin j × Fin (n + 1)) ⊕ (Fin 1 × Fin n) → (Fin k × Fin (n + 1)) ⊕ (Fin m × Fin n)
  | Sum.inl (v, a) => Sum.inl (σ (Sum.inl v.succ.succ), a)
  | Sum.inr (_, a) => Sum.inl (σ (Sum.inl 1), a.succ)

/-- The values of the coordinates at the points. -/
theorem interiorPolarMap_values (ε : ℝ) (z : PolarModel n (kOut + 1) m j 1) :
    (∀ i : Fin (j + 2), (interiorPolarMap σ ε z).1 (σ (Sum.inl i)) =
        z.2.1.1 0 + interiorRelative (ε * z.1) z.2.2 i) ∧
      (∀ i, (interiorPolarMap σ ε z).1 (σ (Sum.inr i)) = z.2.1.1 i.succ) ∧
      (interiorPolarMap σ ε z).2 = z.2.1.2 := by
  refine ⟨fun i => ?_, fun i => ?_, rfl⟩
  · rw [interiorPolarMap_apply, interiorModelMap_fst_inl, one_smul,
      interiorModelBulk_interiorSlice]
  · rw [interiorPolarMap_apply, interiorModelMap_fst_inr]

/-- The vector with a first coordinate only. -/
theorem toLp_cons_zero (r : ℝ) :
    WithLp.toLp 2 (Fin.cons r fun _ : Fin n => (0 : ℝ)) =
      EuclideanSpace.single (0 : Fin (n + 1)) r := by
  ext l
  refine Fin.cases ?_ (fun l => ?_) l <;> simp

/-- A horizontal coordinate vector. -/
theorem toLp_cons_single (a : Fin n) :
    WithLp.toLp 2 (Fin.cons 0 fun i => if i = a then (1 : ℝ) else 0) =
      EuclideanSpace.single a.succ (1 : ℝ) := by
  ext l
  refine Fin.cases ?_ (fun l => ?_) l <;> simp [Fin.succ_inj, (Fin.succ_ne_zero a).symm]

/-- The frame is the shift of coordinate vectors. -/
theorem interiorPolarMap_vectors :
    interiorPolarMap (m := m) σ 1 (1, 0) =
        (1 + (interiorShear (n := n) σ).toLinearMap)
          (coordinateVector (Sum.inl (σ (Sum.inl 1), 0))) ∧
      (∀ c, interiorPolarMap σ 1 (0, (coordinateVector c, 0)) =
        (1 + (interiorShear (n := n) σ).toLinearMap)
          (coordinateVector (interiorOuterCoordinate (m := m) σ c))) ∧
      ∀ c, interiorPolarMap (m := m) σ 1 (0, (0, coordinateVector c)) =
        (1 + (interiorShear (n := n) σ).toLinearMap)
          (coordinateVector (interiorInnerCoordinate σ c)) := by
  have key : ∀ z w,
      (∀ i, z.2.1.1 0 + interiorRelative (1 * z.1) z.2.2 i =
        w.1 (σ (Sum.inl i)) + (interiorShear (n := n) (m := m) σ w).1 (σ (Sum.inl i))) →
      (∀ i : Fin kOut, z.2.1.1 i.succ = w.1 (σ (Sum.inr i))) → z.2.1.2 = w.2 →
      interiorPolarMap σ 1 z = (1 + (interiorShear (n := n) σ).toLinearMap) w := by
    intro z w h1 h2 h3
    obtain ⟨H1, H2, H3⟩ := interiorPolarMap_values σ 1 z
    obtain ⟨-, -, S3, S4⟩ := interiorShear_values σ w
    refine Prod.ext (funext fun v => ?_) ?_
    · obtain ⟨i | i, rfl⟩ := σ.surjective v
      · exact (H1 i).trans (h1 i)
      · refine (H2 i).trans ((h2 i).trans ?_)
        simp [S3]
    · refine H3.trans (h3.trans ?_)
      simp [S4]
  have S1 : ∀ w : ConfigurationVector n k m,
      (interiorShear σ w).1 (σ (Sum.inl 1)) = w.1 (σ (Sum.inl 0)) :=
    fun w => (interiorShear_values σ w).2.1 0
  have S2 : ∀ i : Fin j, i.succ.succ ≠ (1 : Fin (j + 2)) :=
    fun i h => Fin.succ_ne_zero i (Fin.succ_injective _ h)
  obtain S := fun w => interiorShear_values (n := n) (m := m) σ w
  refine ⟨key _ _ ?_ ?_ ?_, fun c => key _ _ ?_ ?_ ?_, fun c => key _ _ ?_ ?_ ?_⟩
  all_goals try intro i
  all_goals try obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
  all_goals try obtain rfl | ⟨i, rfl⟩ := Fin.eq_zero_or_eq_succ i
  all_goals try rcases c with ⟨u, a⟩ | ⟨u, a⟩
  all_goals try obtain rfl | ⟨u, rfl⟩ := Fin.eq_zero_or_eq_succ u
  all_goals
    simp [(S _).1, (S _).2.1, S1, interiorRelative, coordinateVector_eq,
      interiorOuterCoordinate, interiorInnerCoordinate, Pi.single_apply, σ.injective.eq_iff,
      toLp_cons_zero, toLp_cons_single, Fin.succ_inj, Fin.succ_ne_zero,
      (Fin.succ_ne_zero _).symm, S2, (S2 _).symm, apply_ite]
  all_goals first | exact fun h h' => absurd h h' | exact Fin.elim0 u

/-- The points in the order of the face. -/
def interiorPointList : List (Fin k ⊕ Fin m) :=
  Sum.inl (σ (Sum.inl 1)) :: Sum.inl (σ (Sum.inl 0)) ::
    ((List.finRange kOut).map fun i => Sum.inl (σ (Sum.inr i))) ++
    (List.finRange m).map Sum.inr ++
    (List.finRange j).map fun i => Sum.inl (σ (Sum.inl i.succ.succ))

/-- The points in the order of the face are distinct. -/
theorem nodup_interiorPointList : (interiorPointList (m := m) σ).Nodup := by
  refine nodup_of_forall_mem ?_ fun p => ?_
  · have hk : k = j + 2 + kOut := by simpa using (Fintype.card_congr σ).symm
    simp [interiorPointList]
    omega
  · rcases p with v | b
    · obtain ⟨i | i, rfl⟩ := σ.surjective v
      · obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ
        · simp [interiorPointList]
        · obtain rfl | ⟨i, rfl⟩ := i.eq_zero_or_eq_succ <;> simp [interiorPointList]
      · simp [interiorPointList]
    · simp [interiorPointList]

/-- The determinant of the frame on the slice `1`. -/
theorem det_interiorPolarFrame_one :
    (configurationBasis n k m).det
        (polarFrame (interiorPolarMap σ 1) (interiorPolar_card σ)
          ⇑(configurationBasis n j 1)) =
      (-1) ^ (n * m) * signValue (sortingSign (interiorClusterOrder (n := n) (m := m) σ)) := by
  obtain ⟨h1, h2, h3⟩ := interiorPolarMap_vectors (n := n) (m := m) σ
  set T := 1 + (interiorShear (n := n) (m := m) σ).toLinearMap
  let r : (Fin k × Fin (n + 1)) ⊕ (Fin m × Fin n) := Sum.inl (σ (Sum.inl 1), 0)
  let F : List ((Fin k × Fin (n + 1)) ⊕ (Fin m × Fin n)) :=
    (List.finRange n).map fun a => Sum.inl (σ (Sum.inl 1), a.succ)
  let R := (Sum.inl (σ (Sum.inl 0)) ::
      ((List.finRange kOut).map fun i => (Sum.inl (σ (Sum.inr i)) : Fin k ⊕ Fin m)) ++
      (List.finRange m).map Sum.inr ++
      (List.finRange j).map fun i : Fin j => Sum.inl (σ (Sum.inl i.succ.succ))).flatMap
    (pointCoordinates n)
  have hP : (interiorPointList σ).flatMap (pointCoordinates n) = [r] ++ (F ++ R) := by
    simp [interiorPointList, r, F, R, pointCoordinates, List.finRange_succ, List.flatMap_map,
      Function.comp_def]
  have hnd : ([r] ++ (R ++ F)).Nodup :=
    (List.Perm.nodup_iff (List.perm_append_comm.append_left _)).1
      (hP ▸ nodup_flatMap_pointCoordinates (n := n) (nodup_interiorPointList σ))
  have hv : List.ofFn (polarFrame (interiorPolarMap σ 1) (interiorPolar_card σ)
      ⇑(configurationBasis n j 1)) = ([r] ++ (R ++ F)).map fun c => T (coordinateVector c) := by
    have hg := List.ofFn_congr (interiorPolar_card (n := n) (m := m) σ).symm fun i =>
      interiorPolarMap σ 1 (Fin.append
        (Fin.cons (1, 0) fun i => (0, (configurationBasis n (kOut + 1) m i, 0)))
        (fun i => (0, (0, configurationBasis n j 1 i))) i)
    unfold polarFrame
    rw [← hg, ← Function.comp_def (interiorPolarMap σ 1), ← List.map_ofFn, List.ofFn_fin_append,
      List.ofFn_cons, List.map_append, List.map_cons, h1,
      List.ofFn_comp' (configurationBasis n (kOut + 1) m) fun u =>
        ((0 : ℝ), (u, (0 : ConfigurationVector n j 1))),
      List.ofFn_comp' (configurationBasis n j 1) fun u =>
        ((0 : ℝ), ((0 : ConfigurationVector n (kOut + 1) m), u)),
      ofFn_configurationBasis, ofFn_configurationBasis]
    simp only [List.map_map, Function.comp_def, h2, h3]
    simp [r, R, F, pointCoordinates, interiorOuterCoordinate, interiorInnerCoordinate,
      List.finRange_succ, List.map_flatMap, List.flatMap_map, Function.comp_def]
  rw [det_configurationBasis_of_map_list hnd T hv,
    det_one_add_of_comp_self_eq_zero _ (LinearMap.ext (interiorShear_comp_self σ)), one_mul]
  have hswap := sortingSign_swap_blocks (keyed (fun _ => (1 : ℤ)) coordinateKey [r])
    (keyed (fun _ => (1 : ℤ)) coordinateKey R) (keyed (fun _ => (1 : ℤ)) coordinateKey F) [] ?_
  · have e1 : degreeTotal (keyed (fun _ => (1 : ℤ)) coordinateKey R) =
        (((kOut + 1 + j) * (n + 1) + m * n : ℕ) : ℤ) := by
      simp [R, keyed, degreeTotal, pointCoordinates, Function.comp_def, List.length_flatMap]
      ring
    have e2 : degreeTotal (keyed (fun _ => (1 : ℤ)) coordinateKey F) = (n : ℕ) := by
      simp [F, keyed, degreeTotal, Function.comp_def]
    have hlist : keyed (fun _ => (1 : ℤ)) coordinateKey ([r] ++ (R ++ F)) =
        keyed (fun _ => (1 : ℤ)) coordinateKey [r] ++
          (keyed (fun _ => (1 : ℤ)) coordinateKey R ++
            (keyed (fun _ => (1 : ℤ)) coordinateKey F ++ [])) := by
      simp [keyed]
    have hlist' : keyed (fun _ => (1 : ℤ)) coordinateKey [r] ++
          (keyed (fun _ => (1 : ℤ)) coordinateKey F ++
            (keyed (fun _ => (1 : ℤ)) coordinateKey R ++ [])) =
        keyed (fun _ => (1 : ℤ)) coordinateKey ([r] ++ (F ++ R)) := by
      simp [keyed]
    have hsign : sortingSign (keyed (fun _ => (1 : ℤ)) coordinateKey ([r] ++ (F ++ R))) =
        sortingSign (interiorClusterOrder (n := n) (m := m) σ) := by
      rw [← hP]
      exact (sortingSign_pointCoordinates _ (nodup_interiorPointList σ)).trans (by
        simp [keyed, interiorPointList, interiorClusterOrder, pointDimension, pointKey,
          Function.comp_def])
    rw [hlist, hswap, hlist', hsign, e1, e2, ← Nat.cast_mul]
    have hpar : (((kOut + 1 + j) * (n + 1) + m * n) * n : ℕ) % 2 = n * m % 2 := by
      have he := Nat.even_iff.1 (Nat.even_mul_succ_self n)
      have hn : n * n % 2 = n % 2 := by
        rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.mul_mod, h]
      rw [show ((kOut + 1 + j) * (n + 1) + m * n) * n =
        (kOut + 1 + j) * (n * (n + 1)) + m * (n * n) by ring, Nat.add_mod, Nat.mul_mod, he,
        mul_zero, Nat.zero_mod, zero_add, Nat.mod_mod, Nat.mul_mod m, hn, ← Nat.mul_mod,
        mul_comm]
    rw [neg_one_pow_eq_pow_mod_two (R := ℝ), ← hpar, ← neg_one_pow_eq_pow_mod_two]
    rw [signValue_mul, signValue_negOnePow]
  · intro x hx y hy he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    have hcd : d = c := (coordinateIndex n k m).symm.injective (Fin.ext he)
    subst hcd
    obtain ⟨-, -, hdisj⟩ := List.nodup_append.1 (List.nodup_append.1 hnd).2.1
    exact hdisj _ hc _ hd rfl

/-- The frame on the slice `ε` is that on the slice `1` with the vector of the scale multiplied
by `ε`. -/
theorem polarFrame_interiorPolarMap (ε : ℝ)
    (w : Fin (j * (n + 1) + 1 * n) → ConfigurationVector n j 1)
    (i : Fin (k * (n + 1) + m * n)) :
    polarFrame (interiorPolarMap σ ε) (interiorPolar_card σ) w i =
      (if i.1 = 0 then ε else 1) •
        polarFrame (interiorPolarMap σ 1) (interiorPolar_card σ) w i := by
  obtain ⟨i', rfl⟩ := (finCongr (interiorPolar_card (n := n) (m := m) σ)).symm.surjective i
  simp only [polarFrame, finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self,
    Fin.val_cast]
  refine Fin.addCases (fun a => ?_) (fun a => ?_) i'
  · refine Fin.cases ?_ (fun b => ?_) a
    · rw [← ContinuousLinearMap.map_smul]
      simp only [Fin.append_left, Fin.cons_zero, Fin.val_castAdd, Fin.val_zero, if_true,
        Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, interiorPolarMap_apply, one_mul]
    · simp [interiorPolarMap_apply]
  · simp [interiorPolarMap_apply]

/-- **The determinant of the frame of an interior cluster** on the slice `ε`. -/
theorem det_interiorPolarFrame (ε : ℝ) :
    (configurationBasis n k m).det
        (polarFrame (interiorPolarMap σ ε) (interiorPolar_card σ)
          ⇑(configurationBasis n j 1)) =
      ε * ((-1) ^ (n * m) * signValue (sortingSign (interiorClusterOrder (n := n) (m := m) σ))) := by
  rw [funext (polarFrame_interiorPolarMap σ ε _), AlternatingMap.map_smul_univ,
    det_interiorPolarFrame_one, smul_eq_mul]
  congr 1
  have hpos : 0 < k * (n + 1) + m * n := by
    have hk : k = j + 2 + kOut := by simpa using (Fintype.card_congr σ).symm
    subst hk
    positivity
  rw [Finset.prod_eq_single (⟨0, hpos⟩ : Fin (k * (n + 1) + m * n)) (fun i _ hi => ?_)
    (fun h => absurd (Finset.mem_univ _) h)]
  · simp
  · rw [if_neg fun h => hi (Fin.ext h)]

/-- The determinant has absolute value one on the slices `± 1`. -/
theorem abs_interiorPolarSign {ε : ℝ} (hε : |ε| = 1) :
    |ε * ((-1) ^ (n * m) *
      signValue (sortingSign (interiorClusterOrder (n := n) (m := m) σ)))| = 1 := by
  rcases Int.units_eq_one_or (sortingSign (interiorClusterOrder (n := n) (m := m) σ)) with h | h <;>
    simp [h, signValue, abs_mul, abs_pow, hε]

end BVBFV
