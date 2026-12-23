/-
Rules for partial derivatives with multi-indices on the standard coordinate space.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Partial

/-!
# Rules for partial derivatives with multi-indices

Rules for the partial derivatives `EllipticTorus.multiPartial α f` of a map on `ι → ℝ` which is
smooth on an open set: they add in the multi-index, are additive in the map and commute with
continuous linear maps.

## Main results

* `DifferentialOperator.multiPartial_add_single`: one further derivative.
* `DifferentialOperator.multiPartial_add`: derivatives add.
* `DifferentialOperator.multiIndex_induction`: induction on multi-indices, one unit at a time.
-/

open Set Filter EllipticTorus
open scoped ContDiff Topology

noncomputable section

namespace DifferentialOperator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G]
  [NormedSpace ℝ G]

/-- The coordinate vectors of `ι → ℝ`. -/
abbrev coordVector (i : ι) : ι → ℝ := Pi.single i 1

/-- A coordinate occurs in the list of a multi-index as often as the multi-index says. -/
theorem count_indexList (α : ι → ℕ) (i : ι) : (indexList α).count i = α i := by
  rw [indexList, List.count_flatMap, Finset.sum_map_toList,
    Finset.sum_eq_single i] <;> simp +contextual [List.count_replicate]

/-- The list of a sum of multi-indices is a rearrangement of the two lists. -/
theorem indexList_add (α β : ι → ℕ) :
    (indexList (α + β)).Perm (indexList α ++ indexList β) :=
  List.perm_iff_count.2 fun i => by simp [count_indexList]

/-- The list of a unit multi-index is the coordinate. -/
theorem indexList_single (i : ι) : (indexList (Pi.single i 1)).Perm [i] :=
  List.perm_iff_count.2 fun j => by
    rw [count_indexList, List.count_singleton]
    rcases eq_or_ne j i with rfl | h
    · simp
    · simp [h, Ne.symm h]

omit [Fintype ι] in
/-- Derivatives along an appended list are iterated derivatives. -/
theorem partialList_append (L L' : List ι) (f : (ι → ℝ) → F) :
    partialList (L ++ L') f = partialList L (partialList L' f) := by
  induction L with
  | nil => rfl
  | cons i L ih => exact congrArg (partialAlong i) ih

omit [Fintype ι] in
/-- A derivative along a list with one coordinate appended takes that derivative first. -/
theorem partialList_concat (L : List ι) (i : ι) (f : (ι → ℝ) → F) :
    partialList (L ++ [i]) f = partialList L fun x => fderiv ℝ f x (coordVector i) :=
  partialList_append L [i] f

/-- The derivative of order zero is the map itself. -/
@[simp]
theorem multiPartial_zero (f : (ι → ℝ) → F) : multiPartial 0 f = f := by
  rw [multiPartial, show indexList (0 : ι → ℕ) = [] by simp [indexList]]; rfl

variable {U : Set (ι → ℝ)}

/-- Partial derivatives of a smooth map are smooth. -/
theorem contDiff_multiPartial (α : ι → ℕ) {f : (ι → ℝ) → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (multiPartial α f) :=
  contDiffOn_univ.1 (contDiffOn_multiPartial isOpen_univ hf.contDiffOn α)

/-- Partial derivatives of maps equal near a point agree at the point. -/
theorem multiPartial_eq_of_eventuallyEq (α : ι → ℕ) {f g : (ι → ℝ) → F} {x : ι → ℝ}
    (h : f =ᶠ[𝓝 x] g) : multiPartial α f x = multiPartial α g x := by
  obtain ⟨U, hfg, hU, hx⟩ := _root_.mem_nhds_iff.1 h
  exact partialList_congr hU hfg _ hx

/-- Derivatives of multi-indices add. -/
theorem multiPartial_add (hU : IsOpen U) (α β : ι → ℕ) {f : (ι → ℝ) → F}
    (hf : ContDiffOn ℝ ∞ f U) :
    EqOn (multiPartial (α + β) f) (multiPartial α (multiPartial β f)) U := by
  have h := partialList_eqOn_of_perm hU hf (indexList_add α β)
  rwa [partialList_append] at h

/-- The derivative of a unit multi-index is the partial derivative. -/
theorem multiPartial_single (i : ι) (f : (ι → ℝ) → F) :
    multiPartial (Pi.single i 1) f = fun x => fderiv ℝ f x (coordVector i) := by
  rw [multiPartial, List.perm_singleton.1 (indexList_single i)]; rfl

/-- One further derivative, taken first. -/
theorem multiPartial_add_single (hU : IsOpen U) (α : ι → ℕ) (i : ι) {f : (ι → ℝ) → F}
    (hf : ContDiffOn ℝ ∞ f U) :
    EqOn (multiPartial (α + Pi.single i 1) f)
      (multiPartial α fun x => fderiv ℝ f x (coordVector i)) U :=
  fun x hx => by rw [multiPartial_add hU α _ hf hx, multiPartial_single]

/-- One further derivative, taken last. -/
theorem multiPartial_single_add (hU : IsOpen U) (α : ι → ℕ) (i : ι) {f : (ι → ℝ) → F}
    (hf : ContDiffOn ℝ ∞ f U) :
    EqOn (multiPartial (α + Pi.single i 1) f)
      (fun x => fderiv ℝ (multiPartial α f) x (coordVector i)) U := fun x hx => by
  rw [add_comm, multiPartial_add hU _ α hf hx, multiPartial_single]

/-- Induction on multi-indices, one unit at a time. -/
theorem multiIndex_induction {P : (ι → ℕ) → Prop} (zero : P 0)
    (add_single : ∀ α i, P α → P (α + Pi.single i 1)) (α : ι → ℕ) : P α := by
  obtain ⟨n, hn⟩ : ∃ n, ∑ i, α i = n := ⟨_, rfl⟩
  induction n generalizing α with
  | zero =>
    rw [show α = 0 from funext fun i => Finset.sum_eq_zero_iff.1 hn i (Finset.mem_univ i)]
    exact zero
  | succ n ih =>
    obtain ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by
      by_contra! h
      simp [h] at hn
    obtain ⟨β, rfl⟩ : ∃ β, α = β + Pi.single i 1 :=
      ⟨α - Pi.single i 1, funext fun j => by
        rcases eq_or_ne j i with rfl | h
        · simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]; omega
        · simp [Pi.single_eq_of_ne h]⟩
    refine add_single β i (ih β ?_)
    simpa [Finset.sum_add_distrib, Finset.sum_pi_single'] using hn

/-- The derivative along a list of a sum. -/
theorem partialList_fun_add (hU : IsOpen U) (L : List ι) {f g : (ι → ℝ) → F}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    EqOn (partialList L fun x => f x + g x) (fun x => partialList L f x + partialList L g x)
      U := by
  induction L with
  | nil => exact fun _ _ => rfl
  | cons i L ih =>
    intro x hx
    simp only [partialList, partialAlong]
    rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hx) ih).fderiv_eq,
      fderiv_fun_add
        (((contDiffOn_partialList hU hf L).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
        (((contDiffOn_partialList hU hg L).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))]
    rfl

/-- Derivatives along a list commute with continuous linear maps. -/
theorem partialList_clm_comp (hU : IsOpen U) (L : List ι) (T : F →L[ℝ] G) {f : (ι → ℝ) → F}
    (hf : ContDiffOn ℝ ∞ f U) :
    EqOn (partialList L fun x => T (f x)) (fun x => T (partialList L f x)) U := by
  induction L with
  | nil => exact fun _ _ => rfl
  | cons i L ih =>
    intro x hx
    simp only [partialList, partialAlong]
    rw [(Filter.eventuallyEq_of_mem (hU.mem_nhds hx) ih).fderiv_eq,
      show (fun y => T (partialList L f y)) = T ∘ partialList L f from rfl,
      (T.hasFDerivAt.comp x (((contDiffOn_partialList hU hf L).contDiffAt
        (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl

/-- The derivative of a sum. -/
theorem multiPartial_fun_add (hU : IsOpen U) (α : ι → ℕ) {f g : (ι → ℝ) → F}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) :
    EqOn (multiPartial α fun x => f x + g x) (fun x => multiPartial α f x + multiPartial α g x)
      U :=
  partialList_fun_add hU _ hf hg

/-- Partial derivatives commute with continuous linear maps. -/
theorem multiPartial_clm_comp (hU : IsOpen U) (α : ι → ℕ) (T : F →L[ℝ] G)
    {f : (ι → ℝ) → F} (hf : ContDiffOn ℝ ∞ f U) :
    EqOn (multiPartial α fun x => T (f x)) (fun x => T (multiPartial α f x)) U :=
  partialList_clm_comp hU _ T hf

/-- Partial derivatives commute with constant scalar multiples. -/
theorem multiPartial_const_smul {𝕜 : Type*} [NormedField 𝕜] [NormedSpace 𝕜 F]
    [SMulCommClass ℝ 𝕜 F] (hU : IsOpen U) (α : ι → ℕ) (c : 𝕜) {f : (ι → ℝ) → F}
    (hf : ContDiffOn ℝ ∞ f U) :
    EqOn (multiPartial α fun x => c • f x) (fun x => c • multiPartial α f x) U :=
  multiPartial_clm_comp hU α (c • ContinuousLinearMap.id ℝ F) hf

/-- The derivative of a finite sum. -/
theorem multiPartial_fun_sum (hU : IsOpen U) (α : ι → ℕ) {κ : Type*} (s : Finset κ)
    {f : κ → (ι → ℝ) → F} (hf : ∀ k ∈ s, ContDiffOn ℝ ∞ (f k) U) :
    EqOn (multiPartial α fun x => ∑ k ∈ s, f k x) (fun x => ∑ k ∈ s, multiPartial α (f k) x)
      U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    simpa using multiPartial_clm_comp hU α (0 : F →L[ℝ] F) (f := fun _ => 0) contDiffOn_const hx
  | insert k s hk ih =>
    intro x hx
    simp only [Finset.sum_insert hk]
    rw [multiPartial_fun_add hU α (hf k (Finset.mem_insert_self k s))
      (ContDiffOn.sum fun j hj => hf j (Finset.mem_insert_of_mem hj)) hx]
    exact congrArg₂ (· + ·) rfl (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) hx)

end DifferentialOperator
