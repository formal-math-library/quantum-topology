/-
Classical observables as formal functions on the graded space of the fields.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.DegreePart
import Canon.Lemmas.FieldTheory.BV.FormalFunctions.Product
import Canon.Lemmas.FieldTheory.BV.ObservableMul
import Canon.Lemmas.FieldTheory.BV.ProductForm

/-!
# Observables as formal functions on the fields

Classical observables are formal functions on the graded space of the smooth fields, of the same
degree, and are determined by them.  Their product is that of formal functions.

## Main results

* `BVTheory.IsClassicalObservable.fieldFunction_mem`: observables are formal functions.
* `BVTheory.eq_of_fieldFunction_eq`: they are determined by these.
* `BVTheory.observableMul_eq_iff`: their product.
-/

open scoped Manifold ContDiff Topology
open Finset
open BVBFV (GradedSpace)

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k : ℕ} {U : Set M} {d : ℤ} {A B : Jet E}

/-- The value at fields of which one is singled out. -/
theorem fieldFunction_append_cons (A : Jet E) (pre post : List (fieldSpace E).Point)
    (x : (fieldSpace E).Point) : fieldFunction A (pre ++ x :: post) =
      reversalSign (pre ++ x :: post) * A (pre.length + (post.length + 1))
        (fieldProduct (Fin.append pre.get (Fin.cons x post.get))) := by
  have h : pre ++ x :: post = List.ofFn (Fin.append pre.get (Fin.cons x post.get)) := by
    rw [List.ofFn_fin_append, List.ofFn_cons, List.ofFn_get, List.ofFn_get]
  conv_lhs => rw [h, fieldFunction_ofFn, ← h]

/-- A tensor product of fields of which one is singled out. -/
theorem fieldProduct_append_cons {a b : ℕ} (φ : Fin a → (fieldSpace E).Point)
    (ψ : Fin b → (fieldSpace E).Point) (x : (fieldSpace E).Point) (y : Fin (a + (b + 1)) → M)
    (α : Fin (a + (b + 1)) → Fin E.size) :
    fieldProduct (Fin.append φ (Fin.cons x ψ)) y α =
      fieldProduct φ (fun i => y (Fin.castAdd _ i)) (fun i => α (Fin.castAdd _ i)) *
        (toField x (y (Fin.natAdd a 0)) (α (Fin.natAdd a 0)) *
          fieldProduct ψ (fun i => y (Fin.natAdd a i.succ)) fun i => α (Fin.natAdd a i.succ)) := by
  simp only [fieldProduct, Fin.prod_univ_add, Fin.prod_univ_succ, Fin.append_left, Fin.append_right,
    Fin.cons_zero, Fin.cons_succ]

/-- The sign of exchanging two neighbours. -/
theorem prod_inversions_swap {p q : Fin k} (hpq : (q : ℕ) = p + 1) (D : Fin k → ℤ) :
    (∏ i, ∏ j, if i < j ∧ Equiv.swap p q j < Equiv.swap p q i then (-1 : ℝ) ^ (D i * D j) else 1) =
      BVBFV.koszulSign ℝ (D p) (D q) := by
  have h (i j : Fin k) : (i < j ∧ Equiv.swap p q j < Equiv.swap p q i) ↔ i = p ∧ j = q := by
    simp only [Equiv.swap_apply_def, Fin.lt_def, Fin.ext_iff]
    split_ifs <;> omega
  simp only [h, ite_and]
  rw [Finset.prod_eq_single p (fun i _ hi => by simp [hi]) (by simp),
    Finset.prod_eq_single q (fun i _ hi => by simp [hi]) (by simp), if_pos rfl, if_pos rfl]
  exact (Int.cast_negOnePow ℝ _).symm

variable [IsManifold (𝓡 n) ∞ M] [T2Space M]

/-- **An observable is a formal function of the fields**, of the same degree. -/
theorem IsClassicalObservable.fieldFunction_mem (hA : IsClassicalObservable U d A) :
    fieldFunction A ∈ BVBFV.formalFunctions (fieldSpace E) ℝ ∧
      BVBFV.HasDegree d (fieldFunction A) := by
  have hc (k : ℕ) : IsCompact (distSupport (A k)) :=
    (hA.hasCompactSupportIn k).isCompact_distSupport
  have hs {k : ℕ} (φ : Fin k → (fieldSpace E).Point) : IsAdmissible (A k) (fieldProduct φ) :=
    (isAdmissible_iff (hc k)).2 (isSmoothKernel_fieldProduct φ)
  refine ⟨⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩,
    fun l hl => ?_⟩
  · rw [fieldFunction_append_cons, fieldFunction_append_cons, fieldFunction_append_cons]
    have h1 : fieldProduct (Fin.append pre.get (Fin.cons ⟨i, v + v'⟩ post.get)) =
        fieldProduct (Fin.append pre.get (Fin.cons ⟨i, v⟩ post.get)) +
          fieldProduct (Fin.append pre.get (Fin.cons ⟨i, v'⟩ post.get)) := by
      funext y α
      simp only [Pi.add_apply, fieldProduct_append_cons]
      rw [← mul_add, ← add_mul]
      rfl
    rw [h1, (hA.isDistribution _).map_add _ _ (hs _) (hs _), mul_add]
    simp only [reversalSign_append]
    rfl
  · rw [fieldFunction_append_cons, fieldFunction_append_cons]
    have h1 : fieldProduct (Fin.append pre.get (Fin.cons ⟨i, c • v⟩ post.get)) =
        c • fieldProduct (Fin.append pre.get (Fin.cons ⟨i, v⟩ post.get)) := by
      funext y α
      simp only [Pi.smul_apply, fieldProduct_append_cons, smul_eq_mul]
      rw [mul_left_comm c, ← mul_assoc c]
      rfl
    rw [h1, (hA.isDistribution _).map_smul _ _ (hs _), smul_eq_mul, mul_left_comm]
    simp only [reversalSign_append]
    rfl
  · have hφ (x y : (fieldSpace E).Point) : pre ++ x :: y :: post =
        List.ofFn (Fin.append pre.get (Fin.cons x (Fin.cons y post.get))) := by
      rw [List.ofFn_fin_append, List.ofFn_cons, List.ofFn_cons, List.ofFn_get, List.ofFn_get]
    let p : Fin (pre.length + (post.length + 1 + 1)) := Fin.natAdd _ 0
    let q : Fin (pre.length + (post.length + 1 + 1)) := Fin.natAdd _ 1
    rw [hφ x y, fieldFunction_ofFn, ← hφ x y, hφ y x, fieldFunction_ofFn, ← hφ y x,
      ← (hA.isSymmetric _).apply_reindex (hA.isDistribution _) (hc _) (Equiv.swap p q)
        (isSmoothKernel_fieldProduct _), reindex_fieldProduct,
      prod_inversions_swap (by simp [p, q]), (hA.isDistribution _).map_smul _ _ (hs _),
      mul_left_comm, reversalSign_perm ((List.Perm.swap y x post).append_left pre)]
    have h1 : Fin.append pre.get (Fin.cons x (Fin.cons y post.get)) ∘ (Equiv.swap p q).symm =
        Fin.append pre.get (Fin.cons y (Fin.cons x post.get)) := by
      have hne (j : Fin pre.length) (i) : Fin.castAdd (post.length + 1 + 1) j ≠ Fin.natAdd _ i :=
        fun h => by
          have := congrArg Fin.val h
          rw [Fin.val_castAdd, Fin.val_natAdd] at this
          omega
      refine funext fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne (hne j _) (hne j _),
          Fin.append_left, Fin.append_left]
      · refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
        · rw [Function.comp_apply, Equiv.symm_swap, Equiv.swap_apply_left]
          simp [q]
        · rw [Function.comp_apply, Equiv.symm_swap, show Fin.natAdd _ (Fin.succ 0) = q from rfl,
            Equiv.swap_apply_right]
          simp [q, p]
        · have hinj {i i' : Fin (post.length + 1 + 1)} (h : i ≠ i') :
              Fin.natAdd pre.length i ≠ Fin.natAdd pre.length i' :=
            (Fin.natAdd_injective _ _).ne h
          have e : Equiv.swap p q (Fin.natAdd _ j.succ.succ) = Fin.natAdd _ j.succ.succ :=
            Equiv.swap_apply_of_ne_of_ne (hinj (Fin.succ_ne_zero _))
              (hinj fun h => Fin.succ_ne_zero j (Fin.succ_injective _ h))
          rw [Function.comp_apply, Equiv.symm_swap, e]
          simp
    rw [h1]
    simp only [p, q, Fin.append_right]
    rfl
  · refine mul_eq_zero_of_right _ ((hA.isOfDegree _).apply_eq_zero (hA.isDistribution _) (hc _)
      (isSmoothKernel_fieldProduct _) fun x α hα => by_contra fun h => hl ?_)
    rw [wordDegree_of_fieldProduct_ne_zero h, List.ofFn_get] at hα
    omega

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- A sign is not zero. -/
theorem reversalSign_ne_zero {W : GradedSpace} (l : List W.Point) : reversalSign l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons x l ih =>
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one (BVBFV.koszulSign_mul_self _ _)) ih

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] in
/-- The projection of a product to the fields. -/
theorem projectKernel_prod (e : Fin k → M → Fin E.size → ℝ) :
    E.projectKernel (fun x α => ∏ i, e i (x i) (α i)) =
      fun x α => ∏ i, E.projectField (e i) (x i) (α i) := by
  funext x α
  simp only [FieldBundle.projectKernel, FieldBundle.projectField, Matrix.mulVec, dotProduct,
    ← Finset.prod_mul_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ]

/-- **A functional is determined by its formal function of the fields.** -/
theorem eq_of_fieldFunction_eq
    (hA : ∀ k, IsDistribution (A k) ∧ IsCompact (distSupport (A k)))
    (hB : ∀ k, IsDistribution (B k) ∧ IsCompact (distSupport (B k)))
    (h : fieldFunction A = fieldFunction B) : A = B := by
  funext k s
  by_cases hs : IsSmoothKernel s
  swap
  · rw [(hA k).1.apply_of_not_isAdmissible s fun h => hs h.1,
      (hB k).1.apply_of_not_isAdmissible s fun h => hs h.1]
  have adm {F : Functional E k} (hF : IsDistribution F ∧ IsCompact (distSupport F)) {t : Kernel E k}
      (ht : IsSmoothKernel t) : IsAdmissible F t := (isAdmissible_iff hF.2).2 ht
  refine sub_eq_zero.1 (eq_zero_of_forall_prod (Δ := fun t => A k t - B k t)
    (C := ⋃ j, (fun x => x j) '' (distSupport (A k) ∪ distSupport (B k)))
    (isCompact_iUnion fun j => ((hA k).2.union (hB k).2).image (continuous_apply j)) k
    (fun t t' ht ht' => ?_) (fun a t ht => ?_) (fun φ hφ h1 t ht => ?_) (fun m σ hσ => ?_)
    (fun e he => ?_) hs)
  · simp only [(hA k).1.map_add _ _ (adm (hA k) ht) (adm (hA k) ht'),
      (hB k).1.map_add _ _ (adm (hB k) ht) (adm (hB k) ht')]
    ring
  · simp only [(hA k).1.map_smul _ _ (adm (hA k) ht), (hB k).1.map_smul _ _ (adm (hB k) ht)]
    ring
  · have h2 : ∀ x ∈ distSupport (A k) ∪ distSupport (B k), φ =ᶠ[𝓝 x] 1 := fun x hx =>
      h1 x fun j _ => Set.mem_iUnion.2 ⟨j, x, hx, rfl⟩
    simp only [(hA k).1.apply_mul_fun (hA k).2 hφ (fun x hx => h2 x (Or.inl hx)) ht,
      (hB k).1.apply_mul_fun (hB k).2 hφ (fun x hx => h2 x (Or.inr hx)) ht]
  · exact ((hA k).1.contDiff_family m σ hσ fun _ => ⟨Set.univ, Filter.univ_mem, _, (hA k).2,
      fun _ _ => Set.inter_subset_right⟩).sub ((hB k).1.contDiff_family m σ hσ fun _ =>
        ⟨Set.univ, Filter.univ_mem, _, (hB k).2, fun _ _ => Set.inter_subset_right⟩)
  · let φ (P : Fin k → ℤ) (j : Fin k) : (fieldSpace E).Point :=
      ⟨⟨P j⟩, ⟨componentsOfDegree E (P j) (E.projectField (e j)),
        contMDiff_componentsOfDegree _ (contMDiff_projectField (he j).1),
        by rw [← componentsOfDegree_projectField, projectField_idem],
        fun x a ha => if_neg ha⟩⟩
    have hsum : (fun x α => ∏ i, E.projectField (e i) (x i) (α i) : Kernel E k) =
        ∑ P ∈ Fintype.piFinset fun _ => univ.image E.degree, fieldProduct (φ P) := by
      funext x α
      rw [Finset.sum_apply, Finset.sum_apply]
      refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) (Finset.prod_univ_sum _ fun i p =>
        componentsOfDegree E p (E.projectField (e i)) (x i) (α i))
      simp only [componentsOfDegree]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ _))]
    have hval (P : Fin k → ℤ) : A k (fieldProduct (φ P)) = B k (fieldProduct (φ P)) := by
      have h1 := congrFun h (List.ofFn (φ P))
      rw [fieldFunction_ofFn, fieldFunction_ofFn] at h1
      exact mul_left_cancel₀ (reversalSign_ne_zero _) h1
    have hes : IsSmoothKernel (fun x α => ∏ i, e i (x i) (α i) : Kernel E k) :=
      contMDiff_pi_space.2 fun α => contMDiff_finsetProd fun i _ =>
        (contMDiff_pi_space.1 (he i).1 (α i)).comp (contMDiff_pow_apply i)
    simp only [← (hA k).1.apply_projectKernel _ (adm (hA k) hes),
      ← (hB k).1.apply_projectKernel _ (adm (hB k) hes), projectKernel_prod, hsum,
      (hA k).1.map_sum (hA k).2 _ fun P _ => isSmoothKernel_fieldProduct (φ P),
      (hB k).1.map_sum (hB k).2 _ fun P _ => isSmoothKernel_fieldProduct (φ P), hval, sub_self]

/-- **The product of observables is the product of formal functions of the fields**, which
determines it. -/
theorem observableMul_eq_iff {C : Jet E} {e f : ℤ} (hA : IsClassicalObservable U d A)
    (hB : IsClassicalObservable U e B) (hC : IsClassicalObservable U f C) :
    observableMul A B = C ↔
      BVBFV.mul (fieldFunction A) (fieldFunction B) = fieldFunction C := by
  have h {O : Jet E} {g : ℤ} (hO : IsClassicalObservable U g O) (k : ℕ) :
      IsDistribution (O k) ∧ IsCompact (distSupport (O k)) :=
    ⟨hO.isDistribution k, (hO.hasCompactSupportIn k).isCompact_distSupport⟩
  have h1 : fieldFunction (observableMul A B) = fieldFunction (jetMul A B) := funext fun l =>
    congrArg (_ * ·) (onSmooth_apply _ (isSmoothKernel_fieldProduct _))
  rw [← fieldFunction_jetMul (h hA) (h hB), ← h1]
  exact ⟨congrArg _, eq_of_fieldFunction_eq (h (observableMul_mem hA hB)) (h hC)⟩

end BVTheory
