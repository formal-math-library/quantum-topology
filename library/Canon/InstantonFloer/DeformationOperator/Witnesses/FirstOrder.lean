/-
First order operators on orbifold 1-forms and their continuity in the connection.
-/
import Canon.InstantonFloer.DeformationOperator.Witnesses.Estimates
import Canon.Lemmas.InstantonFloer.GaugeAction
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# First order operators on 1-forms

An operator of order zero on 2-tensors with smooth coefficients, applied to the covariant derivative
of a 1-form, is a first order operator.  If it is natural, its values are orbifold forms.  It passes
to the Sobolev completions, of index `k + 1` for the 1-forms and `k` for the values, and there it
depends continuously on the connection.

## Main results

* `InstantonFloer.ConeBundle.firstOrderMap`: the operator.
* `InstantonFloer.ConeBundle.firstOrderMap_mem`: its values are orbifold forms.
* `InstantonFloer.ConeBundle.exists_tendsto`: its extension to the completions.
-/

open Matrix Filter Set
open scoped ContDiff Topology NNReal

noncomputable section

namespace InstantonFloer

/-! ### Operators of order zero -/

section Operators

variable {p p' q : ℕ} {D : Set Coord} {T T' : TensorField p → TensorField p'}

/-- Reading a tensor at other indices is a smooth operator. -/
theorem isSmoothOperator_index (D : Set Coord) (f : (Fin p' → Fin 4) → Fin p → Fin 4) :
    IsSmoothOperator D fun (a : TensorField p) x u => a x (f u) := by
  classical
  refine ⟨fun u t u' t' _ => if f u = u' ∧ t = t' then 1 else 0,
    fun _ _ _ _ => contDiffOn_const, fun a r _ u t => ?_⟩
  simp only [ite_mul, one_mul, zero_mul, ite_and, Finset.sum_ite_irrel, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, Finset.sum_const_zero]

/-- A sum of two smooth operators is one. -/
theorem IsSmoothOperator.add (h : IsSmoothOperator D T) (h' : IsSmoothOperator D T') :
    IsSmoothOperator D fun a x u => T a x u + T' a x u := by
  obtain ⟨c, hc, e⟩ := h
  obtain ⟨c', hc', e'⟩ := h'
  refine ⟨fun u t u' t' x => c u t u' t' x + c' u t u' t' x,
    fun u t u' t' => (hc _ _ _ _).add (hc' _ _ _ _), fun a r hr u t => ?_⟩
  simp only [Pi.add_apply, e a r hr, e' a r hr, add_mul, Finset.sum_add_distrib]

/-- A smooth operator followed by smooth linear maps of the fibre is one. -/
theorem IsSmoothOperator.mulVec {M : (Fin p' → Fin 4) → Coord → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ∀ u s t, ContDiffOn ℝ ∞ (fun x => M u x s t) D) (h : IsSmoothOperator D T) :
    IsSmoothOperator D fun a x u => M u x *ᵥ T a x u := by
  obtain ⟨c, hc, e⟩ := h
  refine ⟨fun u t u' t' x => ∑ s, M u x t s * c u s u' t' x, fun u t u' t' =>
    ContDiffOn.sum fun s _ => (hM _ _ _).mul (hc _ _ _ _), fun a r hr u t => ?_⟩
  simp only [Matrix.mulVec, dotProduct, e a r hr, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A smooth operator times smooth functions is one. -/
theorem IsSmoothOperator.smul {c : (Fin p' → Fin 4) → Coord → ℝ}
    (hc : ∀ u, ContDiffOn ℝ ∞ (c u) D) (h : IsSmoothOperator D T) :
    IsSmoothOperator D fun a x u => c u x • T a x u := by
  have := h.mulVec (M := fun u x => c u x • 1) fun u s t => by
    simpa [Matrix.smul_apply] using (hc u).mul contDiffOn_const
  simpa [smul_mulVec] using this

/-- A finite sum of smooth operators is one. -/
theorem IsSmoothOperator.sum {ι : Type*} (s : Finset ι) {T : ι → TensorField p → TensorField p'}
    (h : ∀ i ∈ s, IsSmoothOperator D (T i)) :
    IsSmoothOperator D fun a x u => ∑ i ∈ s, T i a x u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ _ _ _ => 0, fun _ _ _ _ => contDiffOn_const, fun _ _ _ _ _ => by simp⟩
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Smooth operators compose. -/
theorem IsSmoothOperator.comp {T' : TensorField p' → TensorField q} (h' : IsSmoothOperator D T')
    (h : IsSmoothOperator D T) : IsSmoothOperator D fun a => T' (T a) := by
  obtain ⟨c, hc, e⟩ := h
  obtain ⟨c', hc', e'⟩ := h'
  refine ⟨fun u t w s x => ∑ u', ∑ t', c' u t u' t' x * c u' t' w s x, fun u t w s =>
    ContDiffOn.sum fun u' _ => ContDiffOn.sum fun t' _ => (hc' _ _ _ _).mul (hc _ _ _ _),
    fun a r hr u t => ?_⟩
  simp only [e' _ r hr, e a r hr, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  calc _ = ∑ u', ∑ w, ∑ t', ∑ s, c' u t u' t' r * (c u' t' w s r * a r w s) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ w, ∑ u', ∑ s, ∑ t', c' u t u' t' r * (c u' t' w s r * a r w s) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- A smooth operator carries smooth fields to smooth fields. -/
theorem IsSmoothOperator.contDiffOn (h : IsSmoothOperator D T) {a : TensorField p}
    (ha : ∀ idx, ContDiffOn ℝ ∞ (fun x => a x idx) D) (u : Fin p' → Fin 4) (t : Fin 3) :
    ContDiffOn ℝ ∞ (fun x => T a x u t) D := by
  obtain ⟨c, hc, e⟩ := h
  exact (ContDiffOn.sum fun u' _ => ContDiffOn.sum fun t' _ =>
    (hc u t u' t').mul (contDiffOn_pi.1 (ha u') t')).congr fun x hx => e a x hx u t

/-- The value of a smooth operator is linear in the value of the field. -/
theorem IsSmoothOperator.apply_add_smul (h : IsSmoothOperator D T) {w a b : TensorField p} {c : ℝ}
    {x : Coord} (hx : x ∈ D) (hw : w x = a x + c • b x) : T w x = T a x + c • T b x := by
  obtain ⟨c', -, e⟩ := h
  funext u t
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e _ x hx, hw, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm c]

/-- The bracket of a 1-form with a tensor. -/
def bracket (w : TensorField 1) (v : TensorField p) : TensorField (p + 1) := fun x idx =>
  crossProduct (w x ![idx 0]) (v x (Fin.tail idx))

/-- The bracket with a smooth tensor is a smooth operator. -/
theorem isSmoothOperator_bracket {v : TensorField p}
    (hv : ∀ idx, ContDiffOn ℝ ∞ (fun x => v x idx) D) :
    IsSmoothOperator D fun w => bracket w v := by
  have h := (isSmoothOperator_index (p := 1) (p' := p + 1) D fun idx => ![idx 0]).mulVec
    (M := fun idx x => Matrix.of fun s t => crossProduct (Pi.single t 1) (v x (Fin.tail idx)) s)
    fun idx s t => contDiffOn_cross (u := fun _ => Pi.single t 1) (fun _ => contDiffOn_const)
      (contDiffOn_pi.1 (hv _)) s
  refine (congrArg (IsSmoothOperator D) ?_).mp h
  funext w x idx s
  fin_cases s <;> simp [bracket, mulVec, dotProduct, Fin.sum_univ_three, cross_apply] <;> ring

end Operators

/-! ### Operators of order one -/

namespace ConeBundle

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] {S : Set X}
  (B : ConeBundle X S) {p p' q : ℕ}

/-- The covariant derivative of a form by the connection of the bundle, in a chart. -/
abbrev nabla (u : B.Index → TensorField p) (i : B.Index) : TensorField (p + 1) :=
  covDeriv (B.metric i) (B.connection i) (u i)

/-- A change of the connection changes the covariant derivative by the bracket. -/
theorem nabla_shift (a a' : B.forms 1) (u : B.Index → TensorField p) (i : B.Index) (x : Coord) :
    (B.shift a).nabla u i x = (B.shift a').nabla u i x +
      (1 : ℝ) • bracket ((a - a' : B.forms 1).1 i) (u i) x := by
  funext idx
  have h : ∀ c : B.forms 1, (B.shift c).nabla u i x idx =
      B.nabla u i x idx + crossProduct (c.1 i x ![idx 0]) (u i x (Fin.tail idx)) := fun c => by
    change partialDeriv _ _ _ + crossProduct (B.connection i x (idx 0) + c.1 i x ![idx 0]) _ - _ = _
    rw [map_add, LinearMap.add_apply]
    simp only [covDeriv]
    abel
  rw [Pi.add_apply, h, h]
  simp [bracket]

variable {B}

/-- A map of orbifold charts over the identity keeps the orientation and the metric, and carries the
covariant derivative of a form to itself, off the surface. -/
theorem nabla_transition {i j : B.Index} {U : Set Coord} {φ : Coord → Coord} (hU : IsOpen U)
    (hUi : U ⊆ B.coverDomain i) (hm : MapsTo φ U (B.coverDomain j)) (hφ : ContDiffOn ℝ ∞ φ U)
    (hl : ∀ r ∈ U, B.coverChart j (φ r) = B.coverChart i r) {r : Coord} (hr : r ∈ U)
    (hS : B.coverChart i r ∉ S) :
    0 < (jacobian φ r).det ∧
      (jacobian φ r)ᵀ * B.metric j (φ r) * jacobian φ r = B.metric i r ∧
      ∀ u ∈ B.forms p, ∀ idx, pullTensor φ (B.nabla u j) r idx =
        B.transition i j r (φ r) *ᵥ B.nabla u i r idx := by
  have hj : ∀ {V : Set Coord} {ψ : Coord → Coord}, IsOpen V → r ∈ V → ContDiffOn ℝ ∞ ψ V →
      ψ r = φ r → MapsTo ψ V (B.coverDomain j) →
      (∀ x ∈ V, B.coverChart j (ψ x) = B.coverChart i x) → jacobian φ r = jacobian ψ r := by
    intro V ψ hV hrV hψ he hmV hlV
    refine jacobian_eq_of_branchedCover (differentiableAt_of_contDiffOn hU hφ hr)
      (differentiableAt_of_contDiffOn hV hψ hrV) he.symm (fun hp => hS ?_) ?_
    · rw [← hl r hr, B.coverChart_mem_iff (hm hr)]
      exact hp
    · filter_upwards [hU.mem_nhds hr, hV.mem_nhds hrV] with x hxU hxV
      exact B.injOn_chart j (hm hxU) (hmV hxV) ((hl x hxU).trans (hlV x hxV).symm)
  refine ⟨?_, ?_, fun u hu idx => ?_⟩
  · obtain ⟨V, ψ, h, hV, hrV, -, he, hmV, hψ, -, hall⟩ :=
      B.exists_lift i j r (hUi hr) (φ r) (hm hr) (hl r hr).symm
    rw [hj hV hrV hψ he hmV fun x hx => (hall x hx).1]
    exact (hall r hrV).2.1
  · obtain ⟨V, ψ, h, hV, hrV, -, he, hmV, hψ, -, hall⟩ :=
      B.exists_lift i j r (hUi hr) (φ r) (hm hr) (hl r hr).symm
    rw [hj hV hrV hψ he hmV fun x hx => (hall x hx).1, ← he]
    exact (hall r hrV).2.2.2.1
  · obtain ⟨V, ψ, h, hc, hVi, hrV, he, hV⟩ :=
      B.exists_isChartChange (hUi hr) (hm hr) (hl r hr).symm hS
    rw [pullTensor, hj hc.isOpen_source hrV hc.contDiffOn_map he hc.mapsTo fun x hx => (hV x hx).1,
      ← he, ← (hV r hrV).2.2.1]
    exact hc.pullTensor_covDeriv (fun idx => (contDiffOn_form hu i idx).mono hVi)
      (contDiffOn_form hu j) (pullTensor_form hu hc hVi hV) hrV idx

variable {T : B.Index → TensorField 2 → TensorField q}
  (hT : ∀ i, IsSmoothOperator (B.coverDomain i) (T i))

/-- The operator on 1-forms that applies a smooth operator to the covariant derivative. -/
def firstOrderMap : B.forms 1 →ₗ[ℝ] B.Index → TensorField q :=
  linearMapOfAddSMul (fun u i x => (B.coverDomain i).indicator (T i (B.nabla u.1 i)) x)
    fun c u v => funext fun i => funext fun x => by
      by_cases hx : x ∈ B.coverDomain i
      · simp only [Pi.add_apply, Pi.smul_apply, indicator_of_mem hx]
        exact (hT i).apply_add_smul hx (covDeriv_add_smul c
          (fun idx => differentiableAt_of_contDiffOn (B.isOpen_coverDomain i)
            (contDiffOn_form u.2 i idx) hx)
          fun idx => differentiableAt_of_contDiffOn (B.isOpen_coverDomain i)
            (contDiffOn_form v.2 i idx) hx)
      · simp [hx]

/-- The value of the operator in a chart. -/
theorem firstOrderMap_apply (u : B.forms 1) {i : B.Index} {x : Coord} (hx : x ∈ B.coverDomain i) :
    firstOrderMap hT u i x = T i (B.nabla u.1 i) x :=
  indicator_of_mem hx _

/-- The values of the operator are smooth orbifold forms if it is natural under oriented changes of
coordinates that keep the metric. -/
theorem firstOrderMap_mem
    (hσ : ∀ i w x idx (σ : Equiv.Perm (Fin q)), x ∈ B.coverDomain i →
      T i w x (idx ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) • T i w x idx)
    (hn : ∀ i j x y (J : Matrix (Fin 4) (Fin 4) ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
      (w w' : TensorField 2), 0 < J.det → Jᵀ * B.metric j y * J = B.metric i x →
      (∀ idx, ∑ idx' : Fin 2 → Fin 4, (∏ s, J (idx' s) (idx s)) • w' y idx' = R *ᵥ w x idx) →
      ∀ idx, ∑ idx' : Fin q → Fin 4, (∏ s, J (idx' s) (idx s)) • T j w' y idx' = R *ᵥ T i w x idx)
    (u : B.forms 1) : firstOrderMap hT u ∈ B.forms q := by
  refine ⟨fun i idx b => ?_, fun i x hx => indicator_of_notMem hx _, fun i x idx σ => ?_,
    fun i j U φ hU hUi hm hφ hl r hr hS idx => ?_⟩
  · refine ((hT i).contDiffOn (a := B.nabla u.1 i) (contDiffOn_iterCovDeriv (B.isOpen_coverDomain i)
      (B.contDiffOn_metric i) (B.posDef_metric i) (B.contDiffOn_connection i)
      (contDiffOn_form u.2 i) 1) idx b).congr fun x hx => ?_
    rw [firstOrderMap_apply hT u hx]
  · by_cases hx : x ∈ B.coverDomain i
    · rw [firstOrderMap_apply hT u hx]
      exact hσ i _ x idx σ hx
    · simp [firstOrderMap, linearMapOfAddSMul, indicator_of_notMem hx]
  · obtain ⟨hJ, hG, hu⟩ := nabla_transition hU hUi hm hφ hl hr hS (p := 1)
    simp only [firstOrderMap_apply hT u (hUi hr), firstOrderMap_apply hT u (hm hr)]
    exact hn i j r (φ r) _ _ _ _ hJ hG (fun idx => hu u.1 u.2 idx) idx

variable {k k' : ℕ} {N : Submodule ℝ (B.Index → TensorField p)}
  {N' : Submodule ℝ (B.Index → TensorField p')} {H H' : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  {e : N →ₗ[ℝ] H} {e' : N' →ₗ[ℝ] H'}

/-- A bound on Sobolev norms is one on the norms of the completions. -/
theorem IsNormCompletion.norm_le (h : B.IsNormCompletion k N H e)
    (h' : B.IsNormCompletion k' N' H' e') {C : ℝ≥0} {a : N} {b : N'}
    (hC : B.sobolevNormSq k a.1 ≤ C * B.sobolevNormSq k' b.1) : ‖e a‖ ≤ √C * ‖e' b‖ := by
  rw [← h.2, ← h'.2, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hC
  simpa [Real.sqrt_sq] using Real.sqrt_le_sqrt hC

/-- A family of first order operators, one for each smooth connection, passes to the completions. -/
theorem exists_tendsto {e₁ : B.forms 1 →ₗ[ℝ] H'} (h₁ : B.IsSobolevCompletion 1 (k + 1) H' e₁)
    (hN : N ≤ B.forms p) (h : B.IsNormCompletion k N H e)
    {T : B.Index → TensorField 2 → TensorField p}
    (hT : ∀ i, IsSmoothOperator (B.coverDomain i) (T i)) (f : B.forms 1 → B.forms 1 →ₗ[ℝ] N)
    (hf : ∀ a u i, ∀ x ∈ B.coverDomain i, (f a u).1 i x = T i ((B.shift a).nabla u.1 i) x)
    (a₀ : B.forms 1) :
    ∃ L : H' →L[ℝ] H, ∀ an : ℕ → B.forms 1, Tendsto (fun n => e₁ (an n)) atTop (𝓝 (e₁ a₀)) →
      ∀ u, Tendsto (fun n => e (f (an n) u)) atTop (𝓝 (L (e₁ u))) := by
  have hex : ∃ C, ∀ u, ‖(e ∘ₗ f a₀) u‖ ≤ C * ‖e₁ u‖ := by
    obtain ⟨C, hC⟩ := (B.shift a₀).exists_sobolevNormSq_le (p := 1) (m := 1) k hT
    obtain ⟨E, hE⟩ := B.exists_sobolevNormSq_shift_le a₀ k p
    obtain ⟨E', hE'⟩ := B.exists_sobolevNormSq_shift_le a₀ (k + 1) 1
    refine ⟨√(E * (C * E') : ℝ≥0), fun u => h.norm_le h₁ ?_⟩
    have h2 := hC u.1 u.2 (f a₀ u).1 (hN (f a₀ u).2) (hf a₀ u)
    rw [add_comm 1 k] at h2
    calc _ ≤ E * (C * (E' * B.sobolevNormSq (k + 1) u.1)) := ((hE _ (hN (f a₀ u).2)).2.trans
          (mul_le_mul_right (h2.trans (mul_le_mul_right (hE' _ u.2).1 _)) _))
      _ = _ := by push_cast; ring
  refine ⟨(e ∘ₗ f a₀).extendOfNorm e₁, fun an han u => ?_⟩
  rw [LinearMap.extendOfNorm_eq h₁.1 hex]
  obtain ⟨C, hC⟩ := B.exists_sobolevNormSq_le (p := 1) (m := 0) k fun i =>
    (hT i).comp (isSmoothOperator_bracket (contDiffOn_form u.2 i))
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h0 : Tendsto (fun n => √C * ‖e₁ (an n) - e₁ a₀‖) atTop (𝓝 0) := by
    simpa using (tendsto_iff_norm_sub_tendsto_zero.1 han).const_mul √C
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
  rw [LinearMap.comp_apply, ← map_sub, ← map_sub]
  refine h.norm_le h₁ ((hC (an n - a₀ : B.forms 1).1 (an n - a₀ : B.forms 1).2 _
    (hN (f (an n) u - f a₀ u).2) fun i x hx => ?_).trans (mul_le_mul_right ?_ _))
  · change (f (an n) u).1 i x - (f a₀ u).1 i x = _
    rw [hf _ _ i x hx, hf _ _ i x hx,
      (hT i).apply_add_smul hx (B.nabla_shift (an n) a₀ u.1 i x), one_smul, add_sub_cancel_left]
    rfl
  · exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))

end ConeBundle

end InstantonFloer
