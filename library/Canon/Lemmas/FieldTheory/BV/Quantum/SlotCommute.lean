/-
Operators applied in the two places of a two point array.
-/
import Canon.Lemmas.FieldTheory.BV.DiffOp.Field
import Canon.Lemmas.FieldTheory.BV.Fubini

/-!
# Operators in the two places of an array

The value of a field operator at a point is a functional supported at that point, so by Fubini's
theorem for functionals operators in different places commute.  With the Koszul signs two
operators of odd degree anticommute, two operators in one place compose, and exchanging the
places moves an operator of degree zero from one to the other.

## Main results

* `BVTheory.IsFieldOperator.apply_apply_comm`: the commutation.
* `BVTheory.IsFieldOperator.apply_scale`: operators shift functions of the degree.
* `BVTheory.IsFieldOperator.applyAt_applyAt_two`: the anticommutation.
* `BVTheory.applyAt_one_applyAt_one`: composition in one place.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {A B : FieldOp E} {d e : ℤ}

open scoped Classical in
/-- The value at a point of the image of a map under an operator, as a functional of degree one. -/
def pointFunctional (A : FieldOp E) (x₀ : M) (a : Fin E.size) : Functional E 1 :=
  fun w => if IsSmoothKernel w then A (fun y c => w (fun _ => y) fun _ => c) x₀ a else 0

/-- A smooth array of one variable is a smooth map. -/
theorem IsSmoothKernel.contMDiff_const_slot {w : Kernel E 1} (hw : IsSmoothKernel w) :
    ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ fun y c => w (fun _ => y) fun _ => c :=
  contMDiff_pi_space.2 fun _ => (contMDiff_pi_space.1 hw _).comp
    (contMDiff_pow_iff.2 fun _ => contMDiff_id)

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]

/-- The value at a point is a functional supported at the point. -/
theorem IsFieldOperator.pointFunctional_spec (hA : IsFieldOperator d A) (x₀ : M)
    (a : Fin E.size) :
    IsDistribution (pointFunctional A x₀ a) ∧
      distSupport (pointFunctional A x₀ a) ⊆ {fun _ => x₀} := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  refine isDistribution_of_localised isCompact_singleton (fun s t hs ht => ?_) (fun c s hs => ?_)
    (fun s hs => if_neg hs) (fun φ hφ h1 s hs => ?_) (fun s hs => ?_) fun m σ hσ => ?_
  · simp only [pointFunctional, if_pos hs, if_pos ht, if_pos (hs.add ht)]
    exact congrFun (congrFun (hr.map_add _ _ hs.contMDiff_const_slot ht.contMDiff_const_slot) x₀) a
  · simp only [pointFunctional, if_pos hs, if_pos (hs.const_smul c)]
    exact congrFun (congrFun (hr.map_smul c _ hs.contMDiff_const_slot) x₀) a
  · simp only [pointFunctional, if_pos hs, if_pos (hs.mul_fun hφ)]
    refine congrFun (hr.apply_congr_nhds (hs.mul_fun hφ).contMDiff_const_slot
      hs.contMDiff_const_slot ?_) a
    have hc : Filter.Tendsto (fun (y : M) (_ : Fin 1) => y) (𝓝 x₀) (𝓝 fun _ => x₀) :=
      (continuous_pi fun _ => continuous_id).tendsto x₀
    filter_upwards [hc.eventually (h1 _ rfl)] with y hy
    funext c
    simp [Pi.smul_apply', hy]
  · simp only [pointFunctional, if_pos hs, if_pos hs.projectKernel]
    have e : (fun y c => E.projectKernel s (fun _ => y) fun _ => c) =
        E.projectField fun y c => s (fun _ => y) fun _ => c := by
      funext y c
      simp only [FieldBundle.projectKernel, FieldBundle.projectField, Matrix.mulVec, dotProduct]
      have hb : ∀ b, (Equiv.funUnique (Fin 1) (Fin E.size)).symm b = fun _ => b :=
        fun b => funext fun _ => rfl
      rw [← (Equiv.funUnique (Fin 1) (Fin E.size)).symm.sum_comp]
      exact Finset.sum_congr rfl fun b _ => by simp [hb]
    rw [e, hA.apply_projectField _ hs.contMDiff_const_slot]
  · have hs : ∀ t, IsSmoothKernel (σ t) := fun t => hσ.comp (contMDiff_const.prodMk contMDiff_id)
    simp only [pointFunctional, if_pos (hs _)]
    refine contMDiff_iff_contDiff.1 ?_
    have h := hr.contMDiff_apply_family (Φ := fun t y c => σ t (fun _ => y) fun _ => c)
      (contMDiff_pi_space.2 fun c => (contMDiff_pi_space.1 hσ _).comp
        (contMDiff_fst.prodMk (contMDiff_pow_iff.2 fun _ => contMDiff_snd)))
    exact (contMDiff_pi_space.1 h a).comp (contMDiff_id.prodMk (contMDiff_const (c := x₀)))

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
private theorem update_two_zero {X : Type*} (x : Fin 2 → X) (y : X) :
    update x 0 y = ![y, x 1] := by
  funext i; fin_cases i <;> rfl

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
private theorem update_two_one {X : Type*} (x : Fin 2 → X) (y : X) :
    update x 1 y = ![x 0, y] := by
  funext i; fin_cases i <;> rfl

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
private theorem append_const_two {X : Type*} (y z : X) :
    Fin.append (fun _ : Fin 1 => y) (fun _ : Fin 1 => z) = ![y, z] := by
  funext i; fin_cases i <;> rfl

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- An operator in the first of two places. -/
theorem applyAt_zero_two (p : ℤ) (A : FieldOp E) (s : Kernel E 2) (x : Fin 2 → M)
    (α : Fin 2 → Fin E.size) :
    applyAt p A 0 s x α = A (fun y c => s ![y, x 1] ![c, α 1]) (x 0) (α 0) := by
  simp [applyAt, update_two_zero]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- An operator in the second of two places. -/
theorem applyAt_one_two (p : ℤ) (A : FieldOp E) (s : Kernel E 2) (x : Fin 2 → M)
    (α : Fin 2 → Fin E.size) :
    applyAt p A 1 s x α =
      (-1 : ℝ) ^ (p * E.degree (α 0)) * A (fun z c => s ![x 0, z] ![α 0, c]) (x 1) (α 1) := by
  have h : Finset.univ.filter (· < (1 : Fin 2)) = {0} := by decide
  simp only [applyAt, h, Finset.sum_singleton, update_two_one]

namespace IsFieldOperator

/-- **Operators in two different places commute.** -/
theorem apply_apply_comm (hA : IsFieldOperator d A) (hB : IsFieldOperator e B) {s : Kernel E 2}
    (hs : IsSmoothKernel s) (y₀ z₀ : M) (a b : Fin E.size) :
    A (fun y c => B (fun z c' => s ![y, z] ![c, c']) z₀ b) y₀ a =
      B (fun z c' => A (fun y c => s ![y, z] ![c, c']) y₀ a) z₀ b := by
  obtain ⟨hF, hFs⟩ := hA.pointFunctional_spec y₀ a
  obtain ⟨hG, hGs⟩ := hB.pointFunctional_spec z₀ b
  have h := hF.apply_comm (isCompact_singleton.of_isClosed_subset (isClosed_distSupport _) hFs)
    hG (isCompact_singleton.of_isClosed_subset (isClosed_distSupport _) hGs) (s := s) hs
  have hl : ∀ (x : Fin 1 → M) (α : Fin 1 → Fin E.size), IsSmoothKernel
      (fun y β => s (Fin.append x y) (Fin.append α β) : Kernel E 1) := fun x α =>
    contMDiff_pi_space.2 fun γ => (contMDiff_pi_space.1 hs (Fin.append α γ)).comp
      ((contMDiff_append (k := 1) (l := 1)).comp ((contMDiff_const (c := x)).prodMk contMDiff_id))
  have hr : ∀ (y : Fin 1 → M) (β : Fin 1 → Fin E.size), IsSmoothKernel
      (fun x α => s (Fin.append x y) (Fin.append α β) : Kernel E 1) := fun y β =>
    contMDiff_pi_space.2 fun γ => (contMDiff_pi_space.1 hs (Fin.append γ β)).comp
      ((contMDiff_append (k := 1) (l := 1)).comp (contMDiff_id.prodMk (contMDiff_const (c := y))))
  have hx : ∀ x : Fin 1 → M, ∃ y, x = fun _ => y := fun x =>
    ⟨x 0, funext fun i => by fin_cases i; rfl⟩
  have hα : ∀ α : Fin 1 → Fin E.size, ∃ c, α = fun _ => c := fun α =>
    ⟨α 0, funext fun i => by fin_cases i; rfl⟩
  have hU : IsSmoothKernel (fun x α => pointFunctional B z₀ b
      fun y β => s (Fin.append x y) (Fin.append α β) : Kernel E 1) := by
    refine contMDiff_pi_space.2 fun α => ((contMDiff_pi_space.1
      (hB.isSmoothKernel_applyAt 0 1 hs) ![α 0, b]).comp ((contMDiff_pow_iff
        (f := fun x : Fin 1 → M => ![x 0, z₀])).2 fun i => ?_)).congr fun x => ?_
    · fin_cases i
      · exact contMDiff_pow_apply 0
      · exact contMDiff_const
    · obtain ⟨y, rfl⟩ := hx x
      obtain ⟨c, rfl⟩ := hα α
      rw [pointFunctional, if_pos (hl _ _), Function.comp_apply, applyAt_one_two]
      simp [append_const_two]
  have hV : IsSmoothKernel (fun y β => pointFunctional A y₀ a
      fun x α => s (Fin.append x y) (Fin.append α β) : Kernel E 1) := by
    refine contMDiff_pi_space.2 fun β => ((contMDiff_pi_space.1
      (hA.isSmoothKernel_applyAt 0 0 hs) ![a, β 0]).comp ((contMDiff_pow_iff
        (f := fun y : Fin 1 → M => ![y₀, y 0])).2 fun i => ?_)).congr fun y => ?_
    · fin_cases i
      · exact contMDiff_const
      · exact contMDiff_pow_apply 0
    · obtain ⟨z, rfl⟩ := hx y
      obtain ⟨c, rfl⟩ := hα β
      rw [pointFunctional, if_pos (hr _ _), Function.comp_apply, applyAt_zero_two]
      simp [append_const_two]
  have e1 : ∀ y c, pointFunctional B z₀ b (fun w β => s (Fin.append (fun _ : Fin 1 => y) w)
      (Fin.append (fun _ : Fin 1 => c) β)) = B (fun z c' => s ![y, z] ![c, c']) z₀ b := fun y c => by
    rw [pointFunctional, if_pos (hl _ _)]
    simp only [append_const_two]
  have e2 : ∀ z c', pointFunctional A y₀ a (fun w α => s (Fin.append w fun _ : Fin 1 => z)
      (Fin.append α fun _ : Fin 1 => c')) = A (fun y c => s ![y, z] ![c, c']) y₀ a := fun z c' => by
    rw [pointFunctional, if_pos (hr _ _)]
    simp only [append_const_two]
  rw [pointFunctional, if_pos hU, pointFunctional, if_pos hV] at h
  simpa only [e1, e2] using h

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- An operator of degree `d` moves a function of the degree past it with a shift by `d`. -/
theorem apply_scale (hA : IsFieldOperator d A) (g : ℤ → ℝ) {u : M → Fin E.size → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u) (x : M) (a : Fin E.size) :
    A (fun y c => g (E.degree c) * u y c) x a = g (E.degree a - d) * A u x a := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  have hw : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞
      fun y c => (g (E.degree c) - g (E.degree a - d)) * u y c :=
    contMDiff_pi_space.2 fun c => contMDiff_const.mul (contMDiff_pi_space.1 hu c)
  have h0 := hA.apply_eq_zero _ hw a x fun y c hc => by
    simp [show E.degree a - d = E.degree c by omega]
  have hc : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (g (E.degree a - d) • u) :=
    (contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := g (E.degree a - d))).smul hu
  rw [show (fun y c => g (E.degree c) * u y c) =
      (fun y c => (g (E.degree c) - g (E.degree a - d)) * u y c) + g (E.degree a - d) • u from
    funext fun y => funext fun c => by simp; ring, hr.map_add _ _ hw hc, hr.map_smul _ _ hu]
  simp [h0]

/-- **Two operators of odd degree in different places anticommute.** -/
theorem applyAt_applyAt_two (hA : IsFieldOperator d A) (hB : IsFieldOperator e B) (hd : Odd d)
    {s : Kernel E 2} (hs : IsSmoothKernel s) :
    applyAt 1 A 0 (applyAt 1 B 1 s) = -applyAt 1 B 1 (applyAt 1 A 0 s) := by
  funext x α
  have hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞
      fun y c => B (fun z c' => s ![y, z] ![c, c']) (x 1) (α 1) := by
    refine contMDiff_pi_space.2 fun c => ((contMDiff_pi_space.1
      (hB.isSmoothKernel_applyAt 0 1 hs) ![c, α 1]).comp ((contMDiff_pow_iff
        (f := fun y : M => ![y, x 1])).2 fun i => ?_)).congr fun y => ?_
    · fin_cases i
      · exact contMDiff_id
      · exact contMDiff_const
    · simp [applyAt_one_two]
  simp only [applyAt_zero_two, applyAt_one_two, Pi.neg_apply, one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hA.apply_scale (fun q => (-1 : ℝ) ^ q) hu, hA.apply_apply_comm hB hs,
    zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), Odd.neg_one_zpow hd]
  ring

end IsFieldOperator

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- Two operators in one place compose. -/
theorem applyAt_one_applyAt_one {k : ℕ} (hA : IsFieldOperator d A) (hB : IsFieldOperator e B)
    (i : Fin k) {s : Kernel E k} (hs : IsSmoothKernel s) :
    applyAt 1 A i (applyAt 1 B i s) = applyAt 0 (fun u => A (B u)) i s := by
  obtain ⟨r, hr⟩ := hA.isDiffOp
  obtain ⟨r', hr'⟩ := hB.isDiffOp
  funext x α
  have hf : slotField i x α (applyAt 1 B i s) =
      ((-1 : ℝ) ^ (1 * ∑ j ∈ Finset.univ.filter (· < i), E.degree (α j))) •
        B (slotField i x α s) := by
    funext y c
    have h1 : ∑ j ∈ Finset.univ.filter (· < i), E.degree (update α i c j) =
        ∑ j ∈ Finset.univ.filter (· < i), E.degree (α j) :=
      Finset.sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_lt (Finset.mem_filter.1 hj).2)]
    rw [slotField, applyAt_eq, h1]
    simp only [Pi.smul_apply, smul_eq_mul, update_self]
    rw [show slotField i (update x i y) (update α i c) s = slotField i x α s from
      funext fun y' => funext fun c' => by simp [slotField, update_idem]]
  rw [applyAt_eq, hf, hr.map_smul _ _ (hr'.contMDiff_apply _ (hs.contMDiff_slotField i x α)),
    applyAt_eq, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← mul_zpow]
  norm_num

end BVTheory
