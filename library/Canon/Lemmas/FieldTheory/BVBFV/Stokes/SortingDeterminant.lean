/-
Sorting signs as determinants of lists of coordinate vectors.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.ConfigurationScales
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.ConfigurationDifferential
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.SortingBlocks
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList

/-!
# Sorting signs and determinants

The sorting sign of factors of degree one is the sign of a permutation.  So a list of all the
coordinate vectors of configurations has as determinant its sorting sign, and one listed point by
point that of sorting the points with their dimensions.

## Main definitions

* `BVBFV.pointCoordinates`: the coordinates of a point.
* `BVBFV.coordinateVector`: the vector of a coordinate.

## Main results

* `BVBFV.sign_eq_sortingSign`: the sign of a permutation.
* `BVBFV.sortingSign_swap_blocks`: exchanging two blocks.
* `BVBFV.det_configurationBasis_of_list`: the determinant of a list of coordinate vectors.
* `BVBFV.det_configurationBasis_of_map_list`: the same after a linear map.
* `BVBFV.sortingSign_pointCoordinates`: coordinates listed point by point.

This file contains lemmas and auxiliary definitions only.
-/

open Module

noncomputable section

namespace BVBFV

/-- The product of a dual family of covectors on its vectors is one. -/
theorem wedgeValue_ofFn_dual {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    ∀ {N : ℕ} (a : Fin N → V →L[ℝ] ℝ) (v : Fin N → V),
      (∀ i j, a i (v j) = if i = j then 1 else 0) →
      wedgeValue (List.ofFn fun i =>
        (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (a i)⟩ : HomForm V)) v = 1
  | 0, a, v, _ => by
    rw [List.ofFn_zero]
    exact dif_pos rfl
  | N + 1, a, v, h => by
    have hd : degreeSum (List.ofFn fun i : Fin N =>
        (⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1) (a i.succ)⟩ : HomForm V)) =
          N := by
      rw [List.ofFn_eq_map, degreeSum_map (List.finRange N) (fun _ => 1)]
      simp
    rw [List.ofFn_succ, wedgeValue_cons_wedgeForm _ _ hd (Nat.add_comm 1 N),
      ← alternatizeUncurryFin_smulRight, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      Finset.sum_eq_single 0]
    · simp only [Fin.val_zero, pow_zero, one_smul, ContinuousLinearMap.smulRight_apply, h,
        if_true, wedgeForm_apply, Fin.removeNth_zero]
      exact wedgeValue_ofFn_dual (fun i => a i.succ) (Fin.tail v) fun i j => by
        simp [Fin.tail, h, Fin.succ_inj]
    · intro i _ hi
      simp [h, hi.symm]
    · simp

/-- **The sign of a permutation** sorts its values as factors of degree one. -/
theorem sign_eq_sortingSign {N : ℕ} (e : Equiv.Perm (Fin N)) :
    Equiv.Perm.sign e =
      sortingSign (keyed (fun _ => (1 : ℤ)) (fun i : Fin N => i.val) (List.ofFn e)) := by
  let F : Fin N → HomForm (Fin N → ℝ) := fun i =>
    ⟨1, ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1) (ContinuousLinearMap.proj i)⟩
  let v : Fin N → Fin N → ℝ := fun j => Pi.single j 1
  have h1 : ∀ f : Equiv.Perm (Fin N), wedgeValue ((List.ofFn f).map F) (v ∘ f) = 1 := fun f => by
    rw [List.map_ofFn]
    exact wedgeValue_ofFn_dual (fun i => ContinuousLinearMap.proj (f i)) (v ∘ f) fun i j => by
      simp [v, Pi.single_apply, f.injective.eq_iff]
  have hperm : (List.ofFn e).Perm (List.finRange N) :=
    (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 e.injective) (List.nodup_finRange N)).2
      fun i => by simp [List.mem_ofFn, e.surjective i]
  have h := wedgeValue_perm F (g := fun i : Fin N => i.val) hperm
    ((List.nodup_ofFn.2 e.injective).map Fin.val_injective) (v ∘ e)
  have hsorted : sortingSign (keyed (fun a => ((F a).1 : ℤ)) (fun i : Fin N => i.val)
      (List.finRange N)) = 1 :=
    sortingSign_eq_one (List.pairwise_map.2 ((List.pairwise_le_finRange N).imp fun h => h))
  rw [h1 e, mul_one, hsorted,
    show (List.finRange N).map F = (List.ofFn (Equiv.refl (Fin N))).map F by simp [← List.ofFn_id],
    ← wedgeForm_apply] at h
  rw [show (wedgeForm N ((List.ofFn (Equiv.refl (Fin N))).map F)) (v ∘ e) = _ from
    (wedgeForm N ((List.ofFn (Equiv.refl (Fin N))).map F)).toAlternatingMap.map_perm v e] at h
  have h2 : wedgeForm N ((List.ofFn (Equiv.refl (Fin N))).map F) v = 1 :=
    (wedgeForm_apply _ _).trans (h1 (Equiv.refl _))
  simp only [ContinuousAlternatingMap.coe_toAlternatingMap, h2, signValue, Units.val_one,
    Int.cast_one, one_mul, Units.smul_def, zsmul_eq_mul, mul_one] at h
  exact Units.ext (Int.cast_injective h).symm

/-- The exchanges in either direction between one factor and a list. -/
theorem crossParity_singleton_add {α : Type*} [LinearOrder α] (x : ℤ × α) (l : List (ℤ × α))
    (h : ∀ y ∈ l, y.2 ≠ x.2) :
    crossParity [x] l + crossParity l [x] = x.1 * degreeTotal l := by
  induction l with
  | nil => simp [crossParity, degreeTotal]
  | cons y l ih =>
    have hy := h y List.mem_cons_self
    have e := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    simp only [crossParity, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil,
      degreeTotal, List.filter_cons, List.filter_nil, add_zero] at e ⊢
    rcases lt_or_gt_of_ne hy with hlt | hlt
    · simp only [hlt, hlt.not_gt, decide_true, decide_false, if_true, List.map_cons, List.sum_cons,
        Bool.false_eq_true, if_false, List.map_nil, List.sum_nil, mul_zero, zero_add]
      linear_combination e
    · simp only [hlt, hlt.not_gt, decide_true, decide_false, if_true, List.map_cons, List.sum_cons,
        Bool.false_eq_true, if_false, List.map_nil, List.sum_nil, add_zero]
      linear_combination e

/-- The exchanges in either direction between two lists. -/
theorem crossParity_add_crossParity {α : Type*} [LinearOrder α] (B F : List (ℤ × α))
    (h : ∀ x ∈ B, ∀ y ∈ F, y.2 ≠ x.2) :
    crossParity B F + crossParity F B = degreeTotal B * degreeTotal F := by
  induction B with
  | nil => simp [crossParity, degreeTotal]
  | cons x B ih =>
    have e := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    have e1 := crossParity_singleton_add x F (h x List.mem_cons_self)
    have hl : crossParity (x :: B) F = crossParity [x] F + crossParity B F := by
      simp [crossParity]
    rw [hl, show x :: B = [x] ++ B from rfl, crossParity_append_right, degreeTotal_append,
      show degreeTotal [x] = x.1 by simp [degreeTotal]]
    linear_combination e + e1

/-- **Exchanging two blocks** costs the product of their degrees. -/
theorem sortingSign_swap_blocks {α : Type*} [LinearOrder α] (pre B F post : List (ℤ × α))
    (h : ∀ x ∈ B, ∀ y ∈ F, y.2 ≠ x.2) :
    sortingSign (pre ++ (B ++ (F ++ post))) =
      (degreeTotal B * degreeTotal F).negOnePow * sortingSign (pre ++ (F ++ (B ++ post))) := by
  simp only [sortingSign, sortingParity_append, crossParity_append_right, ← Int.negOnePow_add,
    Int.negOnePow_eq_iff, ← crossParity_add_crossParity B F h]
  exact ⟨-crossParity F B, by ring⟩

variable {n k m : ℕ}

/-- The dimension of the manifold of a point. -/
def pointDimension (n : ℕ) : Fin k ⊕ Fin m → ℤ
  | Sum.inl _ => (n : ℤ) + 1
  | Sum.inr _ => n

/-- The position of a point in the order of the factors. -/
def pointKey : Fin k ⊕ Fin m → ℕ
  | Sum.inl v => v.1
  | Sum.inr b => k + b.1

/-- The coordinates of a point. -/
def pointCoordinates (n : ℕ) :
    Fin k ⊕ Fin m → List ((Fin k × Fin (n + 1)) ⊕ (Fin m × Fin n))
  | Sum.inl v => (List.finRange (n + 1)).map fun a => Sum.inl (v, a)
  | Sum.inr b => (List.finRange n).map fun a => Sum.inr (b, a)

/-- The position of a coordinate. -/
def coordinateKey (c : (Fin k × Fin (n + 1)) ⊕ (Fin m × Fin n)) : ℕ :=
  ((coordinateIndex n k m).symm c).1

/-- The vector of a coordinate. -/
def coordinateVector (c : (Fin k × Fin (n + 1)) ⊕ (Fin m × Fin n)) :
    ConfigurationVector n k m :=
  configurationBasis n k m ((coordinateIndex n k m).symm c)

/-- The position of a bulk coordinate. -/
theorem coordinateKey_inl (v : Fin k) (a : Fin (n + 1)) :
    coordinateKey (m := m) (Sum.inl (v, a)) = a + (n + 1) * v := by
  simp [coordinateKey, coordinateIndex, finSumFinEquiv]

/-- The position of a boundary coordinate. -/
theorem coordinateKey_inr (b : Fin m) (a : Fin n) :
    coordinateKey (k := k) (Sum.inr (b, a)) = k * (n + 1) + (a + n * b) := by
  simp [coordinateKey, coordinateIndex, finSumFinEquiv]

/-- The coordinate vectors as tuples. -/
theorem coordinateVector_eq (c : (Fin k × Fin (n + 1)) ⊕ (Fin m × Fin n)) :
    coordinateVector c = match c with
      | Sum.inl (v, a) => (Pi.single v (EuclideanSpace.single a 1), 0)
      | Sum.inr (v, a) => (0, Pi.single v (EuclideanSpace.single a 1)) := by
  rw [coordinateVector, configurationBasis_apply, Equiv.apply_symm_apply]
  rcases c with ⟨v, a⟩ | ⟨v, a⟩ <;> rfl

/-- The standard basis listed point by point. -/
theorem ofFn_configurationBasis :
    List.ofFn ⇑(configurationBasis n k m) =
      ((((List.finRange k).map Sum.inl ++ (List.finRange m).map Sum.inr) :
        List (Fin k ⊕ Fin m)).flatMap (pointCoordinates n)).map coordinateVector := by
  have hB : List.ofFn ⇑(configurationBasis n k m) =
      (List.ofFn fun i => coordinateIndex n k m i).map coordinateVector := by
    rw [List.map_ofFn]
    congr 1
    funext i
    simp [coordinateVector]
  rw [hB]
  congr 1
  rw [List.flatMap_append, List.flatMap_map, List.flatMap_map, List.ofFn_add, List.ofFn_mul,
    List.ofFn_mul]
  congr 1
  · rw [List.flatMap_def, List.ofFn_eq_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp only [pointCoordinates, List.ofFn_eq_map]
    refine List.map_congr_left fun a _ => ?_
    rw [← Equiv.eq_symm_apply]
    exact Fin.ext (by simp [coordinateIndex, finSumFinEquiv]; ring)
  · rw [List.flatMap_def, List.ofFn_eq_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    simp only [pointCoordinates, List.ofFn_eq_map]
    refine List.map_congr_left fun a _ => ?_
    rw [← Equiv.eq_symm_apply]
    exact Fin.ext (by simp [coordinateIndex, finSumFinEquiv]; ring)

/-- **The determinant of a list of all coordinate vectors** is its sorting sign. -/
theorem det_configurationBasis_of_list
    {L : List ((Fin k × Fin (n + 1)) ⊕ (Fin m × Fin n))} (hnd : L.Nodup)
    {v : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m}
    (hv : List.ofFn v = L.map coordinateVector) :
    (configurationBasis n k m).det v =
      signValue (sortingSign (keyed (fun _ => (1 : ℤ)) coordinateKey L)) := by
  have hlen : k * (n + 1) + m * n = L.length := by simpa using congrArg List.length hv
  let f : Fin (k * (n + 1) + m * n) → Fin (k * (n + 1) + m * n) := fun i =>
    (coordinateIndex n k m).symm (L.get (Fin.cast hlen i))
  have hinj : Function.Injective f := fun i j hij =>
    Fin.cast_injective hlen (List.nodup_iff_injective_get.1 hnd
      ((coordinateIndex n k m).symm.injective hij))
  let e : Equiv.Perm (Fin (k * (n + 1) + m * n)) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj)
  have hofn : List.ofFn e = L.map (coordinateIndex n k m).symm := by
    refine List.ext_getElem (by simp [hlen]) fun i _ _ => ?_
    simp [e, f]
  have hve : v = ⇑(configurationBasis n k m) ∘ e := List.ofFn_injective <| by
    rw [hv, ← List.map_ofFn, hofn, List.map_map]
    rfl
  rw [hve, (configurationBasis n k m).det.map_perm, Basis.det_self, sign_eq_sortingSign, hofn]
  simp [signValue, Units.smul_def, keyed, Function.comp_def, coordinateKey]

/-- The determinant of the images of all coordinate vectors. -/
theorem det_configurationBasis_of_map_list
    {L : List ((Fin k × Fin (n + 1)) ⊕ (Fin m × Fin n))} (hnd : L.Nodup)
    (T : ConfigurationVector n k m →ₗ[ℝ] ConfigurationVector n k m)
    {v : Fin (k * (n + 1) + m * n) → ConfigurationVector n k m}
    (hv : List.ofFn v = L.map fun c => T (coordinateVector c)) :
    (configurationBasis n k m).det v =
      LinearMap.det T * signValue (sortingSign (keyed (fun _ => (1 : ℤ)) coordinateKey L)) := by
  have hlen : k * (n + 1) + m * n = L.length := by simpa using congrArg List.length hv
  have hv' : v = ⇑T ∘ (fun i => coordinateVector (L.get (Fin.cast hlen i))) :=
    List.ofFn_injective <| by
      rw [hv]
      refine List.ext_getElem (by simp [hlen]) fun i _ _ => ?_
      simp
  rw [hv', Basis.det_comp, det_configurationBasis_of_list hnd]
  refine List.ext_getElem (by simp [hlen]) fun i _ _ => ?_
  simp

/-- The coordinates of distinct points are distinct. -/
theorem nodup_flatMap_pointCoordinates {L : List (Fin k ⊕ Fin m)} (hL : L.Nodup) :
    (L.flatMap (pointCoordinates n)).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun p _ => ?_, hL.imp fun {p q} hpq c hc hd => hpq ?_⟩
  · rcases p with v | b <;>
      exact (List.nodup_finRange _).map fun a a' h => by simpa using h
  · rcases p with v | b <;> rcases q with w | b' <;>
      simp only [pointCoordinates, List.mem_map] at hc hd <;>
      obtain ⟨a, -, rfl⟩ := hc <;> obtain ⟨a', -, he⟩ := hd <;> simp_all

/-- **Coordinates listed point by point** are sorted like the points with their dimensions. -/
theorem sortingSign_pointCoordinates (L : List (Fin k ⊕ Fin m)) (hL : L.Nodup) :
    sortingSign (keyed (fun _ => (1 : ℤ)) coordinateKey (L.flatMap (pointCoordinates n))) =
      sortingSign (keyed (pointDimension n) pointKey L) := by
  have hinj : Function.Injective (pointKey : Fin k ⊕ Fin m → ℕ) := by
    rintro (v | b) (w | c) h <;> simp [pointKey] at h
    · rw [Fin.ext h]
    · omega
    · omega
    · rw [Fin.ext h]
  rw [keyed, List.map_flatMap,
    sortingSign_flatMap (fun p => (pointCoordinates n p).map fun c => ((1 : ℤ), coordinateKey c))
      pointKey L (hL.map hinj) ?_, List.prod_eq_one ?_, mul_one]
  · congr 1
    refine List.map_congr_left fun p _ => ?_
    rcases p with v | b <;> simp [pointDimension, pointCoordinates, degreeTotal, Function.comp_def]
  · intro z hz
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz
    refine sortingSign_eq_one (List.pairwise_map.2 ?_)
    rcases p with v | b <;>
      refine List.pairwise_map.2 ((List.pairwise_le_finRange _).imp fun h => ?_) <;>
      simp only [coordinateKey_inl, coordinateKey_inr] <;>
      simpa using h
  · rintro p - q - hpq x hx y hy
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    rcases p with v | b <;> rcases q with w | b' <;>
      simp only [pointCoordinates, List.mem_map] at hc hd <;>
      obtain ⟨a, -, rfl⟩ := hc <;> obtain ⟨a', -, rfl⟩ := hd <;>
      simp only [coordinateKey_inl, coordinateKey_inr, pointKey] at hpq ⊢
    · nlinarith [a.isLt, Nat.mul_le_mul_left (n + 1) (Nat.succ_le_of_lt hpq)]
    · nlinarith [a.isLt, Nat.mul_le_mul_left (n + 1) (Nat.succ_le_of_lt v.isLt)]
    · omega
    · nlinarith [a.isLt, Nat.mul_le_mul_left n (Nat.succ_le_of_lt (Nat.add_lt_add_iff_left.1 hpq))]

end BVBFV
