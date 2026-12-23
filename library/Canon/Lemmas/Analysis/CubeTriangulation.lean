/-
The unit cube as a chain of affine simplices.
-/
import Canon.Lemmas.SingularHomology.Subdivision
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The cube cut into simplices

For a permutation `π` of the coordinates of `Fin k → ℝ` the affine simplex with the vertices
`0, e_{π 0}, e_{π 0} + e_{π 1}, …` is the part of the unit cube where the coordinates decrease
along `π`.  With the signs of the permutations these simplices form a chain whose boundary is
that of the cube, and they compute the integral over the cube.

## Main results

* `CubeTriangulation.sbdry_cubeChain`: the boundary.
* `CubeTriangulation.det_linearPart`: the Jacobian of a simplex is the sign of its permutation.
* `CubeTriangulation.sum_setIntegral_comp_linearPart`: the simplices compute the integral over
  the cube.
* `CubeTriangulation.setIntegral_cube_two`, `CubeTriangulation.setIntegral_cube_three`: the
  integrals over the square and the cube as iterated integrals.
-/

open Finset MeasureTheory Equiv SingularSubdivision
open scoped ContinuousMap

namespace CubeTriangulation

variable {k m : ℕ} {X : Type*} [TopologicalSpace X]

/-! ### The simplices -/

/-- The vertices `0, e_{π 0}, e_{π 0} + e_{π 1}, …` of the simplex of `π`. -/
def vertex (π : Perm (Fin k)) (i : Fin (k + 1)) : Fin k → ℝ := fun j =>
  if (π.symm j : ℕ) < i then 1 else 0

/-- The affine simplex of `π`. -/
noncomputable def simplexMap (π : Perm (Fin k)) : C(Splx k, Fin k → ℝ) :=
  ⟨fun t j => ∑ i, t i * vertex π i j,
    continuous_pi fun _ => continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp continuous_subtype_val).mul continuous_const⟩

/-- The coordinates of the simplex of `π`. -/
theorem simplexMap_apply (π : Perm (Fin k)) (t : Splx k) (j : Fin k) :
    simplexMap π t j = ∑ i, t i * vertex π i j := rfl

/-- The cube as a chain: the simplices with the signs of their permutations, pushed along `F`. -/
noncomputable def cubeChain (F : C(Fin k → ℝ, X)) : SChain X k :=
  ∑ π : Perm (Fin k), ((Perm.sign π : ℤˣ) : ℤ) • Finsupp.single (F.comp (simplexMap π)) 1

/-! ### The boundary -/

/-- A point of a face has the coordinates of the vertices of the face, averaged. -/
theorem simplexMap_face (π : Perm (Fin (m + 1))) (i : Fin (m + 2)) (t : Splx m)
    (j : Fin (m + 1)) :
    simplexMap π (face m i t) j = ∑ l, t l * vertex π (i.succAbove l) j := by
  rw [simplexMap_apply, Fin.sum_univ_succAbove _ i]
  have h0 : (face m i t : Fin (m + 2) → ℝ) i = 0 := by
    show (stdSimplex.map i.succAbove t : Fin (m + 2) → ℝ) i = 0
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun l hl =>
      absurd (Finset.mem_filter.1 hl).2 (Fin.succAbove_ne i l)
  have h1 : ∀ l, (face m i t : Fin (m + 2) → ℝ) (i.succAbove l) = t l := fun l => by
    show (stdSimplex.map i.succAbove t : Fin (m + 2) → ℝ) (i.succAbove l) = t l
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    rw [Finset.sum_eq_single_of_mem l (by simp) fun a ha hne =>
      absurd (Fin.succAbove_right_injective (Finset.mem_filter.1 ha).2) hne]
  change (face m i t : Fin (m + 2) → ℝ) i * _ +
    ∑ l, (face m i t : Fin (m + 2) → ℝ) (i.succAbove l) * _ = _
  simp only [h0, h1, zero_mul, zero_add]

/-- The face opposite to an inner vertex is shared with the simplex of `π` composed with the
transposition of the two neighbouring indices. -/
theorem simplexMap_comp_face_inner (π : Perm (Fin (m + 1))) (i : Fin m) :
    (simplexMap (π * swap i.castSucc i.succ)).comp (face m i.castSucc.succ) =
      (simplexMap π).comp (face m i.castSucc.succ) := by
  refine ContinuousMap.ext fun t => funext fun j => ?_
  simp only [ContinuousMap.comp_apply, simplexMap_face]
  refine Finset.sum_congr rfl fun l _ => congrArg (t l * ·) ?_
  have hl : ((i.castSucc.succ.succAbove l : Fin (m + 2)) : ℕ) ≠ i + 1 := fun h =>
    Fin.succAbove_ne i.castSucc.succ l (Fin.ext (by simpa using h))
  have hs : (π * swap i.castSucc i.succ).symm j = swap i.castSucc i.succ (π.symm j) := rfl
  simp only [vertex, hs, swap_apply_def]
  split_ifs <;> simp_all <;> omega

/-- The permutation of `m + 1` coordinates that begins with `p` and continues with `σ` on the
others. -/
noncomputable def startPerm (p : Fin (m + 1)) (σ : Perm (Fin m)) : Perm (Fin (m + 1)) :=
  p.cycleRange.symm * Perm.decomposeFin.symm (0, σ)

/-- The permutation of `m + 1` coordinates that ends with `p` and begins with `σ` on the
others. -/
noncomputable def endPerm (p : Fin (m + 1)) (σ : Perm (Fin m)) : Perm (Fin (m + 1)) :=
  startPerm p σ * finRotate (m + 1)

theorem startPerm_zero (p : Fin (m + 1)) (σ : Perm (Fin m)) : startPerm p σ 0 = p := by
  simp [startPerm]

theorem startPerm_succ (p : Fin (m + 1)) (σ : Perm (Fin m)) (l : Fin m) :
    startPerm p σ l.succ = p.succAbove (σ l) := by
  simp [startPerm]

theorem endPerm_last (p : Fin (m + 1)) (σ : Perm (Fin m)) : endPerm p σ (Fin.last m) = p := by
  show startPerm p σ (finRotate (m + 1) (Fin.last m)) = p
  rw [finRotate_last, startPerm_zero]

theorem endPerm_castSucc (p : Fin (m + 1)) (σ : Perm (Fin m)) (l : Fin m) :
    endPerm p σ l.castSucc = p.succAbove (σ l) := by
  show startPerm p σ (finRotate (m + 1) l.castSucc) = _
  rw [show finRotate (m + 1) l.castSucc = l.succ from
    Fin.ext (by rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last l).ne]; rfl), startPerm_succ]

theorem bijective_startPerm :
    Function.Bijective fun q : Fin (m + 1) × Perm (Fin m) => startPerm q.1 q.2 := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun ⟨p, σ⟩ ⟨p', σ'⟩ h => ?_, ?_⟩
  · have hp : p = p' := by
      rw [← startPerm_zero p σ, ← startPerm_zero p' σ']
      exact congrArg (fun e : Perm (Fin (m + 1)) => e 0) h
    subst hp
    exact Prod.ext rfl (Equiv.ext fun l => p.succAbove_right_injective (by
      rw [← startPerm_succ, ← startPerm_succ]
      exact congrArg (fun e : Perm (Fin (m + 1)) => e l.succ) h))
  · simp [Fintype.card_perm, Nat.factorial_succ]

theorem sign_startPerm (p : Fin (m + 1)) (σ : Perm (Fin m)) :
    ((Perm.sign (startPerm p σ) : ℤˣ) : ℤ) = (-1) ^ (p : ℕ) * (Perm.sign σ : ℤˣ) := by
  rw [startPerm, map_mul, Perm.sign_symm, Fin.sign_cycleRange, Perm.decomposeFin.symm_sign]
  simp

theorem sign_endPerm (p : Fin (m + 1)) (σ : Perm (Fin m)) :
    ((Perm.sign (endPerm p σ) : ℤˣ) : ℤ) =
      (-1) ^ m * ((-1) ^ (p : ℕ) * (Perm.sign σ : ℤˣ)) := by
  rw [endPerm, map_mul, sign_finRotate, Units.val_mul, sign_startPerm, mul_comm]
  simp

/-- The inclusion of the side `x_p = c` of the cube. -/
noncomputable def side (p : Fin (m + 1)) (c : ℝ) : C(Fin m → ℝ, Fin (m + 1) → ℝ) :=
  ⟨fun y => p.insertNth c y, continuous_const.finInsertNth p continuous_id⟩

/-- The face opposite to the first vertex lies on a side `x_p = 1`. -/
theorem simplexMap_comp_face_zero (p : Fin (m + 1)) (σ : Perm (Fin m)) :
    (simplexMap (startPerm p σ)).comp (face m 0) = (side p 1).comp (simplexMap σ) := by
  refine ContinuousMap.ext fun t => funext fun j => ?_
  simp only [ContinuousMap.comp_apply, simplexMap_face, side, ContinuousMap.coe_mk]
  cases j using Fin.succAboveCases p with
  | x =>
    have h : (startPerm p σ).symm p = 0 := (Equiv.symm_apply_eq _).2 (startPerm_zero p σ).symm
    simp [vertex, h, stdSimplex.sum_eq_one t]
  | p j =>
    have h : (startPerm p σ).symm (p.succAbove j) = (σ.symm j).succ :=
      (Equiv.symm_apply_eq _).2 (by rw [startPerm_succ, Equiv.apply_symm_apply])
    simp [vertex, h, simplexMap_apply]

/-- The face opposite to the last vertex lies on a side `x_p = 0`. -/
theorem simplexMap_comp_face_last (p : Fin (m + 1)) (σ : Perm (Fin m)) :
    (simplexMap (endPerm p σ)).comp (face m (Fin.last (m + 1))) =
      (side p 0).comp (simplexMap σ) := by
  refine ContinuousMap.ext fun t => funext fun j => ?_
  simp only [ContinuousMap.comp_apply, simplexMap_face, side, ContinuousMap.coe_mk]
  cases j using Fin.succAboveCases p with
  | x =>
    have h : (endPerm p σ).symm p = Fin.last m :=
      (Equiv.symm_apply_eq _).2 (endPerm_last p σ).symm
    simp [vertex, h]
    exact Finset.sum_eq_zero fun x _ => if_neg (not_lt.2 (Fin.is_le x))
  | p j =>
    have h : (endPerm p σ).symm (p.succAbove j) = (σ.symm j).castSucc :=
      (Equiv.symm_apply_eq _).2 (by rw [endPerm_castSucc, Equiv.apply_symm_apply])
    simp [vertex, h, simplexMap_apply]

/-- **The boundary of the cube.** -/
theorem sbdry_cubeChain (F : C(Fin (m + 1) → ℝ, X)) :
    sbdry X m (cubeChain F) = ∑ p : Fin (m + 1),
      (-1 : ℤ) ^ (p : ℕ) • (cubeChain (F.comp (side p 1)) - cubeChain (F.comp (side p 0))) := by
  set T : Fin (m + 2) → Perm (Fin (m + 1)) → SChain X m := fun i π =>
    ((Perm.sign π : ℤˣ) : ℤ) •
      Finsupp.single (F.comp ((simplexMap π).comp (face m i))) (1 : ℤ)
  have hb : sbdry X m (cubeChain F) = ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • ∑ π, T i π := by
    simp only [cubeChain, map_sum, map_zsmul, sbdry_single, Finset.smul_sum, T,
      ContinuousMap.comp_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun π _ => smul_comm _ _ _
  have hinner : ∀ i : Fin m, ∑ π, T i.castSucc.succ π = 0 := fun i => by
    have h := Equiv.sum_comp (Equiv.mulRight (swap i.castSucc i.succ)) (T i.castSucc.succ)
    have hT : ∀ π, T i.castSucc.succ (Equiv.mulRight (swap i.castSucc i.succ) π) =
        -T i.castSucc.succ π := fun π => by
      simp only [T, Equiv.coe_mulRight, simplexMap_comp_face_inner, Perm.sign_mul,
        Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne]
      simp
    simp only [hT, Finset.sum_neg_distrib] at h
    exact self_eq_neg.1 h.symm
  have hfirst : ∑ π, T 0 π =
      ∑ p : Fin (m + 1), (-1 : ℤ) ^ (p : ℕ) • cubeChain (F.comp (side p 1)) := by
    rw [← (bijective_startPerm (m := m)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cubeChain, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [T, simplexMap_comp_face_zero, sign_startPerm, ContinuousMap.comp_assoc, smul_smul]
  have hlast : ∑ π, T (Fin.last (m + 1)) π =
      (-1 : ℤ) ^ m • ∑ p : Fin (m + 1), (-1 : ℤ) ^ (p : ℕ) • cubeChain (F.comp (side p 0)) := by
    rw [← Equiv.sum_comp (Equiv.mulRight (finRotate (m + 1))),
      ← (bijective_startPerm (m := m)).sum_comp, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [cubeChain, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    show T (Fin.last (m + 1)) (endPerm p σ) = _
    simp only [T, simplexMap_comp_face_last, sign_endPerm, ContinuousMap.comp_assoc, smul_smul]
  have hin : ∑ i : Fin m, (-1 : ℤ) ^ ((i.castSucc.succ : Fin (m + 2)) : ℕ) •
      ∑ π, T i.castSucc.succ π = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hinner i, smul_zero]
  rw [hb, Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last, hin, zero_add, hfirst, hlast,
    smul_smul]
  simp only [smul_sub, Finset.sum_sub_distrib, Fin.val_zero, pow_zero, one_smul, Fin.val_last]
  rw [show (-1 : ℤ) ^ (m + 1) * (-1) ^ m = -1 by
    rw [pow_succ, mul_right_comm, ← mul_pow]; simp, neg_one_smul, sub_eq_add_neg]

/-! ### The linear parts -/

/-- The linear map `x ↦ ∑ x_i • vertex π (i + 1)` behind the simplex of `π`. -/
noncomputable def linearPart (π : Perm (Fin k)) : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
  Matrix.toLin' (Matrix.of fun j i => vertex π i.succ j)

theorem linearPart_apply (π : Perm (Fin k)) (x : Fin k → ℝ) (j : Fin k) :
    linearPart π x j = ∑ i, if π.symm j ≤ i then x i else 0 := by
  simp [linearPart, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, vertex]

/-- The simplex of `π` is its linear part in the coordinates after the first. -/
theorem simplexMap_eq_linearPart (π : Perm (Fin k)) (t : Splx k) :
    simplexMap π t = linearPart π fun i => t i.succ := by
  funext j
  rw [simplexMap_apply, linearPart_apply, Fin.sum_univ_succ]
  simp [vertex]

/-- **The Jacobian of a simplex is the sign of its permutation.** -/
theorem det_linearPart (π : Perm (Fin k)) :
    LinearMap.det (linearPart π) = ((Perm.sign π : ℤˣ) : ℤ) := by
  have hM : (Matrix.of fun j i => vertex π i.succ j : Matrix (Fin k) (Fin k) ℝ) =
      (Matrix.of fun a i : Fin k => if a ≤ i then (1 : ℝ) else 0).submatrix π.symm id := by
    ext j i
    simp [vertex]
  rw [linearPart, LinearMap.det_toLin', hM, Matrix.det_permute,
    Matrix.det_of_isUpperTriangular fun a i (h : i < a) => by simp [not_le.2 h]]
  simp

/-- The corner simplex `x ≥ 0`, `∑ x ≤ 1`. -/
def corner (k : ℕ) : Set (Fin k → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}

/-- The part of the unit cube where the coordinates decrease along `π`. -/
def chamber (π : Perm (Fin k)) : Set (Fin k → ℝ) :=
  {y | (∀ j, y j ∈ Set.Icc (0 : ℝ) 1) ∧ Antitone fun l => y (π l)}

theorem linearPart_image_corner (π : Perm (Fin k)) : linearPart π '' corner k = chamber π := by
  refine Set.Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, ⟨hx, hx1⟩, rfl⟩
    refine ⟨fun j => ⟨?_, le_trans ?_ hx1⟩, fun a b hab => ?_⟩
    · rw [linearPart_apply]
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> simp [hx i]
    · rw [linearPart_apply]
      exact Finset.sum_le_sum fun i _ => by split_ifs <;> simp [hx i]
    · simp only [linearPart_apply, Equiv.symm_apply_apply]
      refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hab.trans h1) h2
      · exact hx i
      · exact le_rfl
  · have hdet : LinearMap.det (linearPart π) ≠ 0 := by
      rw [det_linearPart]
      exact Int.cast_ne_zero.2 (Units.ne_zero _)
    obtain ⟨x, hx⟩ := (LinearMap.equivOfDetNeZero _ hdet).surjective y
    change linearPart π x = y at hx
    have hz : ∀ a, y (π a) = ∑ i, if a ≤ i then x i else 0 := fun a => by
      rw [← hx, linearPart_apply, Equiv.symm_apply_apply]
    refine ⟨x, ⟨fun a => ?_, ?_⟩, hx⟩
    · have hsplit : y (π a) = x a + ∑ i, if a < i then x i else 0 := by
        rw [hz]
        calc ∑ i, (if a ≤ i then x i else 0)
            = ∑ i, ((if a = i then x i else 0) + if a < i then x i else 0) :=
              Finset.sum_congr rfl fun i _ => by
                rcases lt_trichotomy a i with h | rfl | h
                · simp [h, h.le, h.ne]
                · simp
                · simp [not_le.2 h, h.not_gt, h.ne']
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ a)]
      by_cases h : (a : ℕ) + 1 < k
      · have hb : y (π ⟨a + 1, h⟩) = ∑ i, if a < i then x i else 0 := by
          rw [hz]
          exact Finset.sum_congr rfl fun i _ => if_congr Nat.succ_le_iff rfl rfl
        linarith [hy.2 (show a ≤ ⟨a + 1, h⟩ from Nat.le_succ a)]
      · rw [Finset.sum_eq_zero fun i _ => if_neg fun hi : a < i => h (by omega)] at hsplit
        linarith [(hy.1 (π a)).1]
    · cases k with
      | zero => simp
      | succ k =>
        have h0 := hz 0
        simp only [Fin.zero_le, if_true] at h0
        exact h0 ▸ (hy.1 _).2

/-! ### The integral -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The unit cube is the union of the chambers. -/
theorem iUnion_chamber : ⋃ π : Perm (Fin k), chamber π = Set.Icc (0 : Fin k → ℝ) 1 := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_Icc, Pi.le_def]
  refine ⟨fun ⟨π, hy, _⟩ => ⟨fun j => (hy j).1, fun j => (hy j).2⟩, fun h =>
    ⟨Tuple.sort fun j => -y j, fun j => ⟨h.1 j, h.2 j⟩, fun a b hab => ?_⟩⟩
  exact neg_le_neg_iff.1 (Tuple.monotone_sort (fun j => -y j) hab)

/-- Two chambers share only points with two equal coordinates, a null set. -/
theorem aedisjoint_chamber :
    Pairwise (Function.onFun (AEDisjoint (volume : Measure (Fin k → ℝ)))
      fun π : Perm (Fin k) => chamber π) := by
  intro π σ hne
  refine measure_mono_null (t := ⋃ (i) (j) (_ : i ≠ j), {y : Fin k → ℝ | y i = y j}) ?_ ?_
  · rintro y ⟨⟨-, hπ⟩, -, hσ⟩
    by_contra h
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at h
    have hinj : Function.Injective y := fun i j hij => by_contra fun hn => h i j hn hij
    exact hne (Equiv.ext fun l => hinj (congrFun (Tuple.unique_antitone (f := y) hπ hσ) l))
  · simp only [measure_iUnion_null_iff]
    intro i j hij
    have h : {y : Fin k → ℝ | y i = y j} = (LinearMap.ker
        (LinearMap.proj i - LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j) : Set (Fin k → ℝ)) := by
      ext y
      simp [sub_eq_zero]
    rw [h]
    refine Measure.addHaar_submodule _ _ fun htop => ?_
    have hm : Pi.single i (1 : ℝ) ∈ LinearMap.ker
        (LinearMap.proj i - LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j) :=
      htop ▸ Submodule.mem_top
    simp [Pi.single_eq_of_ne hij.symm] at hm

theorem measurableSet_chamber (π : Perm (Fin k)) : MeasurableSet (chamber π) := by
  refine IsClosed.measurableSet ?_
  rw [show chamber π = (⋂ j, (fun y : Fin k → ℝ => y j) ⁻¹' Set.Icc 0 1) ∩
    ⋂ (a) (b) (_ : a ≤ b), {y | y (π b) ≤ y (π a)} by ext; simp [chamber, Antitone]]
  exact (isClosed_iInter fun j => isClosed_Icc.preimage (continuous_apply j)).inter
    (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_le (continuous_apply _) (continuous_apply _))

/-- The chamber of `π` carries the integral over the corner simplex along its linear part. -/
theorem setIntegral_chamber (π : Perm (Fin k)) (ρ : (Fin k → ℝ) → E) :
    ∫ x in corner k, ρ (linearPart π x) = ∫ y in chamber π, ρ y := by
  have hmeas : MeasurableSet (corner k) := by
    refine IsClosed.measurableSet ?_
    rw [show corner k = (⋂ i, {x | 0 ≤ x i}) ∩ {x | ∑ i, x i ≤ 1} by ext; simp [corner]]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_le (by fun_prop) continuous_const)
  let L := LinearMap.toContinuousLinearMap (linearPart π)
  have hdet : |LinearMap.det (linearPart π)| = 1 := by
    rw [det_linearPart]
    rcases Int.units_eq_one_or (Perm.sign π) with h | h <;> simp [h]
  have hinj : Set.InjOn L (corner k) :=
    ((LinearMap.equivOfDetNeZero (linearPart π) fun h => zero_ne_one ((abs_zero (α := ℝ)).symm.trans
      (h ▸ hdet))).injective.injOn : Set.InjOn (linearPart π) (corner k))
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hmeas
    (fun x _ => L.hasFDerivAt.hasFDerivWithinAt) hinj ρ
  have hd : |L.det| = 1 := hdet
  simp only [hd, one_smul] at h
  rw [show ⇑L '' corner k = chamber π from linearPart_image_corner π] at h
  exact h.symm

/-- **The simplices compute the integral over the cube.** -/
theorem sum_setIntegral_comp_linearPart (ρ : (Fin k → ℝ) → E) (hρ : Continuous ρ) :
    ∑ π : Perm (Fin k), ∫ x in corner k, ρ (linearPart π x) =
      ∫ y in Set.Icc (0 : Fin k → ℝ) 1, ρ y := by
  rw [← iUnion_chamber,
    integral_iUnion_ae (fun π => (measurableSet_chamber π).nullMeasurableSet) aedisjoint_chamber
    (by rw [iUnion_chamber]; exact hρ.integrableOn_Icc), tsum_fintype]
  exact Finset.sum_congr rfl fun π _ => setIntegral_chamber π ρ

/-- The integral over the cube of an integrable function is that of the integrals over its slices
`x₀ = a`. -/
theorem setIntegral_cube_succ' (ρ : (Fin (m + 1) → ℝ) → E)
    (hρ : IntegrableOn ρ (Set.Icc 0 1)) :
    ∫ y in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ρ y =
      ∫ a in (0 : ℝ)..1, ∫ y in Set.Icc (0 : Fin m → ℝ) 1, ρ (Fin.cons a y) := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm
  rw [← he.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _),
    intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  have hpre : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm ⁻¹'
      Set.Icc (0 : Fin (m + 1) → ℝ) 1 = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : Fin m → ℝ) 1 := by
    ext ⟨a, y⟩
    simp only [Set.mem_preimage, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Equiv.coe_fn_mk, Fin.insertNth_zero', Set.mem_Icc, Set.mem_prod, Pi.le_def,
      Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, Pi.one_apply]
    tauto
  rw [hpre, Measure.volume_eq_prod, setIntegral_prod]
  · simp [Fin.insertNthEquiv, Fin.insertNth_zero']
  · rw [← hpre, ← Measure.volume_eq_prod]
    exact (he.integrableOn_comp_preimage (MeasurableEquiv.measurableEmbedding _)).2 hρ

/-- The integral over the cube is that of the integrals over its slices `x₀ = a`. -/
theorem setIntegral_cube_succ (ρ : (Fin (m + 1) → ℝ) → E) (hρ : Continuous ρ) :
    ∫ y in Set.Icc (0 : Fin (m + 1) → ℝ) 1, ρ y =
      ∫ a in (0 : ℝ)..1, ∫ y in Set.Icc (0 : Fin m → ℝ) 1, ρ (Fin.cons a y) :=
  setIntegral_cube_succ' ρ hρ.integrableOn_Icc

variable [CompleteSpace E]

theorem setIntegral_cube_zero (ρ : (Fin 0 → ℝ) → E) :
    ∫ y in Set.Icc (0 : Fin 0 → ℝ) 1, ρ y = ρ 0 := by
  rw [show Set.Icc (0 : Fin 0 → ℝ) 1 = Set.univ from Set.eq_univ_of_forall fun y => by
    simp [Subsingleton.elim y 0], setIntegral_univ, Measure.volume_pi_eq_dirac (0 : Fin 0 → ℝ),
    integral_dirac]

/-- The integral over the square. -/
theorem setIntegral_cube_two (ρ : (Fin 2 → ℝ) → E) (hρ : Continuous ρ) :
    ∫ y in Set.Icc (0 : Fin 2 → ℝ) 1, ρ y = ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ρ ![a, b] := by
  rw [setIntegral_cube_succ ρ hρ]
  refine intervalIntegral.integral_congr fun a _ => ?_
  rw [setIntegral_cube_succ _ (by fun_prop)]
  refine intervalIntegral.integral_congr fun b _ => ?_
  rw [setIntegral_cube_zero]
  exact congrArg ρ (by ext i; fin_cases i <;> rfl)

/-- The integral over the cube of dimension three. -/
theorem setIntegral_cube_three (ρ : (Fin 3 → ℝ) → E) (hρ : Continuous ρ) :
    ∫ y in Set.Icc (0 : Fin 3 → ℝ) 1, ρ y =
      ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, ∫ c in (0 : ℝ)..1, ρ ![a, b, c] := by
  rw [setIntegral_cube_succ ρ hρ]
  refine intervalIntegral.integral_congr fun a _ => ?_
  rw [setIntegral_cube_two _ (by fun_prop)]
  rfl

end CubeTriangulation
