/-
Differential operators on powers of a manifold and products of differential operators.
-/
import Canon.Lemmas.FieldTheory.BV.DiffOp.ChainRule
import Canon.Lemmas.FieldTheory.BV.Quantum.Convergence.SmoothlyMaps
import Canon.Lemmas.FurtherTheory.BV.LinearTheory
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Products of differential operators

Differential operators on a manifold, one for each place, give an operator on the arrays on the
power of the manifold.  Conversely every operator with scalar values is, along the diagonal, a
finite sum of such products.

## Main results

* `BVTheory.exists_prod_operator`: the product of operators.
* `BVTheory.IsDiffOpOfOrder.exists_sum_prod`: the decomposition along the diagonal.
-/

open scoped Manifold ContDiff Topology
open Function EllipticTorus DifferentialOperator

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [T2Space M] [IsManifold (𝓡 n) ∞ M] {E : FieldBundle n M} {k r : ℕ}

/-- The product of differential operators in the places of an array of a trivial bundle. -/
theorem exists_prod_operator_of_trivial (hE : ∀ x, E.proj x = 1) (hd : ∀ a, E.degree a = 0)
    {A : Fin k → (M → Fin E.size → ℝ) → M → ℝ} (hA : ∀ j, ∃ r, IsDiffOpOfOrder (𝓡 n) r (A j)) :
    ∃ D : Kernel E k → (Fin k → M) → ℝ, (∃ r, IsDiffOpOfOrder (powModel n k) r D) ∧
      ∀ e : Fin k → M → Fin E.size → ℝ, (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j)) →
        ∀ y, D (fun y α => ∏ j, e j (y j) (α j)) y = ∏ j, A j (e j) (y j) := by
  classical
  let B : Fin k → FieldOp E := fun j u x _ => A j u x
  have hB : ∀ j, ∃ r, IsDiffOpOfOrder (𝓡 n) r (B j) := fun j => by
    obtain ⟨r, hr⟩ := hA j
    exact ⟨_, (isDiffOpOfOrder_clm (IX := 𝓡 n) (X := M)
      (ContinuousLinearMap.pi fun _ : Fin E.size => ContinuousLinearMap.id ℝ ℝ)).comp hr⟩
  have hp : ∀ u, E.projectField u = u := fun u => funext fun x => by
    rw [FieldBundle.projectField, hE, Matrix.one_mulVec]
  have hF : ∀ j, IsFieldOperator 0 (B j) := fun j => by
    refine ⟨hB j, fun u _ => by rw [hp], fun u _ => hp _, fun u _ a x h0 => ?_⟩
    obtain ⟨r, hr⟩ := hA j
    have : u = 0 := funext fun y => funext fun c => h0 y c (by rw [hd, hd, add_zero])
    exact this ▸ congrFun hr.map_zero x
  have key : ∀ t : Finset (Fin k), ∃ D : Kernel E k → Kernel E k,
      (∃ r, IsDiffOpOfOrder (powModel n k) r D) ∧
      ∀ e : Fin k → M → Fin E.size → ℝ, (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j)) →
        D (fun y α => ∏ j, e j (y j) (α j)) =
          fun y α => ∏ j, if j ∈ t then A j (e j) (y j) else e j (y j) (α j) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      exact ⟨fun s => s, ⟨0, isDiffOpOfOrder_clm (ContinuousLinearMap.id ℝ _)⟩, fun e _ => by simp⟩
    | insert i t hi ih =>
      obtain ⟨D, ⟨r, hD⟩, h⟩ := ih
      obtain ⟨r', hr'⟩ := hB i
      obtain ⟨r₀, hr₀⟩ := hA i
      refine ⟨fun s => applyAt 0 (B i) i (D s),
        ⟨_, ((hF i).isDiffOpOfOrder_applyAt hr' 0 i).comp hD⟩, fun e he => ?_⟩
      simp only [h e he]
      funext y α
      let K : ℝ := ∏ j ∈ Finset.univ.erase i, if j ∈ t then A j (e j) (y j) else e j (y j) (α j)
      have e1 : (fun y' c => ∏ j, if j ∈ t then A j (e j) (update y i y' j) else
          e j (update y i y' j) (update α i c j)) = K • e i := by
        funext y' c
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_neg hi, update_self, update_self,
          mul_comm]
        exact congrArg (· * e i y' c) (Finset.prod_congr rfl fun j hj => by
          rw [update_of_ne (Finset.ne_of_mem_erase hj), update_of_ne (Finset.ne_of_mem_erase hj)])
      have e2 : ∏ j, (if j ∈ insert i t then A j (e j) (y j) else e j (y j) (α j)) =
          A i (e i) (y i) * K := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), if_pos (Finset.mem_insert_self i t)]
        exact congrArg _ (Finset.prod_congr rfl fun j hj => by
          simp only [Finset.mem_insert, Finset.ne_of_mem_erase hj, false_or])
      simp only [applyAt, B, zero_mul, zpow_zero, one_mul, e1, e2, hr₀.map_smul K _ (he i)]
      exact mul_comm _ _
  obtain ⟨D, ⟨r, hD⟩, h⟩ := key Finset.univ
  rcases isEmpty_or_nonempty (Fin k → Fin E.size) with hk | ⟨⟨α⟩⟩
  · obtain ⟨⟨j⟩, hm⟩ := isEmpty_fun.1 hk
    obtain ⟨r', hr'⟩ := hA j
    refine ⟨fun _ _ => 0, ⟨0, isDiffOpOfOrder_clm 0⟩, fun e _ y => (Finset.prod_eq_zero
      (Finset.mem_univ j) ?_).symm⟩
    rw [Subsingleton.elim (e j) 0, hr'.map_zero]
    rfl
  · refine ⟨fun s y => D s y α, ⟨_, (isDiffOpOfOrder_clm (ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin k → Fin E.size => ℝ) α)).comp hD⟩, fun e he y => ?_⟩
    simpa using congrFun (congrFun (h e he) y) α

/-- **The product of differential operators in the places of an array.** -/
theorem exists_prod_operator {A : Fin k → (M → Fin E.size → ℝ) → M → ℝ}
    (hA : ∀ j, ∃ r, IsDiffOpOfOrder (𝓡 n) r (A j)) :
    ∃ D : Kernel E k → (Fin k → M) → ℝ, (∃ r, IsDiffOpOfOrder (powModel n k) r D) ∧
      ∀ e : Fin k → M → Fin E.size → ℝ, (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j)) →
        ∀ y, D (fun y α => ∏ j, e j (y j) (α j)) y = ∏ j, A j (e j) (y j) :=
  exists_prod_operator_of_trivial (E :=
    { size := E.size
      degree := fun _ => 0
      proj := fun _ => 1
      contMDiff_proj := fun _ _ => contMDiff_const
      proj_mul_proj := fun _ => one_mul 1
      proj_transpose := fun _ => Matrix.transpose_one
      proj_eq_zero := fun _ _ _ h => absurd rfl h }) (fun _ => rfl) (fun _ => rfl) hA

variable [SigmaCompactSpace M]

/-- **A differential operator on the power is a finite sum of products of differential operators**,
along the diagonal and on products of fields. -/
theorem IsDiffOpOfOrder.exists_sum_prod {D : Kernel E k → (Fin k → M) → ℝ}
    (hD : IsDiffOpOfOrder (powModel n k) r D) :
    ∃ (κ : Type) (_ : Fintype κ) (b : κ → M → ℝ) (Q : κ → Fin k → (M → Fin E.size → ℝ) → M → ℝ),
      (∀ w, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (b w)) ∧ (∀ w j, ∃ r', IsDiffOpOfOrder (𝓡 n) r' (Q w j)) ∧
      ∀ e : Fin k → M → Fin E.size → ℝ, (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j)) →
        ∀ x, D (fun y α => ∏ j, e j (y j) (α j)) (fun _ => x) =
          ∑ w, b w x * ∏ j, Q w j (e j) x := by
  classical
  have := boundaryless_powModel n k
  obtain ⟨κ, _, Q, hQ, h⟩ := exists_partialList_prod n M k r
  let t : M → Set (κ × (Fin k → Fin E.size) → ℝ) := fun x => {b |
    ∀ e : Fin k → M → Fin E.size → ℝ, (∀ j, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ (e j)) →
      D (fun y α => ∏ j, e j (y j) (α j)) (fun _ => x) =
        ∑ w, b w * ∏ j, Q w.1 j (fun y => e j y (w.2 j)) x}
  have hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ g : M → κ × (Fin k → Fin E.size) → ℝ,
      ContMDiffOn (𝓡 n) 𝓘(ℝ, κ × (Fin k → Fin E.size) → ℝ) ∞ g U ∧ ∀ x ∈ U, g x ∈ t x := by
    intro x₀
    let x₁ : Fin k → M := fun _ => x₀
    let L := (Module.finBasis ℝ (Fin k → EuclideanSpace ℝ (Fin n))).equivFunL
    obtain ⟨ρ, hρ, hρe⟩ := exists_smooth_chart_symm (IX := powModel n k) x₁ L
    obtain ⟨a, O, hO, hx₁, hOs, ha, hform⟩ := hD.exists_chart_form hρ hρe
    let p : (Fin k → M) → Fin _ → ℝ := fun y => L (extChartAt (powModel n k) x₁ y)
    have hp : ContMDiffOn (powModel n k) 𝓘(ℝ, Fin _ → ℝ) ∞ p O :=
      (L.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_extChartAt).mono hOs
    have hinv : ∀ᶠ y in 𝓝 x₁, ρ (p y) = y := by
      filter_upwards [(L.continuous.continuousAt.comp (continuousAt_extChartAt (I := powModel n k)
        x₁)).eventually hρe, extChartAt_source_mem_nhds (I := powModel n k) x₁] with y h1 h2
      rw [show ρ (p y) = _ from h1, Function.comp_apply, L.symm_apply_apply,
        (extChartAt (powModel n k) x₁).left_inv h2]
    have hl : ∀ α ∈ multiIndices (Fin (Module.finrank ℝ (Fin k → EuclideanSpace ℝ (Fin n)))) r,
        (indexList α).length ≤ r := fun α hα => by
      rw [length_indexList]
      exact mem_multiIndices.1 hα
    choose! c hc hce using fun α hα => h _ (fun j z => ρ z j)
      (fun j => (contMDiff_pow_apply j).comp hρ) (indexList α) (hl α hα)
    have hδ : ContMDiff (𝓡 n) (powModel n k) ∞ fun (x : M) (_ : Fin k) => x :=
      contMDiff_pow_iff.2 fun _ => contMDiff_id
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1
      ((hδ.continuous.tendsto x₀).eventually (hinv.and (hO.eventually_mem hx₁)))
    refine ⟨U, hUo.mem_nhds hxU, fun x w => ∑ α ∈ multiIndices (Fin _) r,
      a α (p fun _ => x) (fun β => if w.2 = β then 1 else 0) * c α w.1 (p fun _ => x),
        fun x hx => ?_, fun x hx e he => ?_⟩
    · have hx' := (hU x hx).2
      refine (contMDiffAt_pi_space.2 fun w => contMDiffAt_finsetSum fun α hα =>
        ((ContMDiffAt.comp x (ha α hα _ hx') hδ.contMDiffAt).clm_apply contMDiffAt_const).mul
          ((hc α hα w.1).contMDiff.contMDiffAt.comp x ((hp.contMDiffAt (hO.mem_nhds hx')).comp x
            hδ.contMDiffAt))).contMDiffWithinAt
    · have hs : IsSmoothKernel (E := E) fun y α => ∏ j, e j (y j) (α j) :=
        contMDiff_pi_space.2 fun α => contMDiff_finsetProd fun j _ =>
          (contMDiff_pi_space.1 (he j) (α j)).comp (contMDiff_pow_apply j)
      have hm : ∀ α ∈ multiIndices (Fin _) r, ∀ z, multiPartial α
          ((fun (y : Fin k → M) (β : Fin k → Fin E.size) => ∏ j, e j (y j) (β j)) ∘ ρ) z =
            fun β => ∑ w, c α w z * ∏ j, Q w j (fun y => e j y (β j)) (ρ z j) := fun α hα z =>
        funext fun β => (multiPartial_clm_comp isOpen_univ α
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k → Fin E.size => ℝ) β)
          (contMDiff_iff_contDiff.1 (ContMDiff.comp hs hρ)).contDiffOn trivial).symm.trans
            (hce α hα (fun j y => e j y (β j)) (fun j => contMDiff_pi_space.1 (he j) (β j)) z)
      have hx' : ρ (p fun _ => x) = fun _ => x := (hU x hx).1
      simp only [Finset.sum_mul]
      rw [hform _ hs _ (hU x hx).2, Finset.sum_comm]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [hm α hα, ← ContinuousLinearMap.coe_coe, LinearMap.pi_apply_eq_sum_univ,
        Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [show ρ _ = _ from hx']
      simp only [ContinuousLinearMap.coe_coe]
      ring
  obtain ⟨b, hb⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := ⊤) (𝓡 n) (t := t)
    (fun x b hb b' hb' s s' _ _ hs e he => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← hb e he, ← hb' e he]
      rw [← add_mul, hs, one_mul]) hloc
  refine ⟨κ × (Fin k → Fin E.size), inferInstance, fun w x => b x w,
    fun w j e => Q w.1 j fun y => e y (w.2 j), contMDiff_pi_space.1 b.contMDiff,
    fun w j => ?_, fun e he x => hb x e he⟩
  obtain ⟨r', hr'⟩ := hQ w.1 j
  exact ⟨_, hr'.comp (isDiffOpOfOrder_clm (IX := 𝓡 n) (X := M)
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin E.size => ℝ) (w.2 j)))⟩

end BVTheory
