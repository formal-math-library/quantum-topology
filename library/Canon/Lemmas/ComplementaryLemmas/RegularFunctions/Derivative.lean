/-
Algebraic representations of a group with regular functions: expansions and constructions.
-/
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.MatrixRepresentation
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Subquotient
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RepresentationTheory.Basic

/-!
# Algebraic representations and their derivatives

Let `K` be an affine group, given by its regular functions.  A representation `ρ` of `K` is
algebraic with derivative `a` exactly when every vector `v` has an expansion: finitely many regular
functions `fᵢ` and vectors `wᵢ` with `ρ(x) v = ∑ fᵢ(x) wᵢ` for all `x` and `a(ξ) v = ∑ ξ(fᵢ) wᵢ` for
every tangent vector `ξ` at the unit.  So the usual constructions with algebraic representations
have the usual derivatives.

## Main results

All names are in `ComplementaryLemmas.RegularFunctions`.

* `isAlgebraic_iff_forall_exists_sum`: the criterion by expansions.
* `isAlgebraic_of_span`: it is enough to expand the vectors of a spanning set.
* `isAlgebraic_trivial`, `IsAlgebraic.directSum`, `IsAlgebraic.prod`, `IsAlgebraic.dual`: the
  constructions.
-/

noncomputable section

open TensorProduct HopfAlgebra

namespace ComplementaryLemmas.RegularFunctions

variable {k K : Type*} [Field k] [Group K] {S : RegularFunctions k K}
  {V : Type*} [AddCommGroup V] [Module k V]

variable (S) in
/-- The tensor `t ∈ V ⊗ k[K]` expands the action on the vector `v`: its value at `x` is `ρ(x) v`,
and its derivative at the unit in the direction `ξ` is `a(ξ) v`. -/
def IsExpansion (ρ : K → Module.End k V) (a : PointDerivation k S.Ring → Module.End k V) (v : V)
    (t : V ⊗[k] S.Ring) : Prop :=
  (∀ x, TensorProduct.rid k V ((S.eval x).toLinearMap.lTensor V t) = ρ x v) ∧
    ∀ ξ, TensorProduct.rid k V ((PointDerivation.toForm k S.Ring ξ).lTensor V t) = a ξ v

/-- The vectors with an expansion form a subspace. -/
def expandable (ρ : K → Module.End k V) (a : PointDerivation k S.Ring → Module.End k V) :
    Submodule k V where
  carrier := {v | ∃ t, S.IsExpansion ρ a v t}
  zero_mem' := ⟨0, fun x ↦ by simp, fun ξ ↦ by simp⟩
  add_mem' := by
    rintro v w ⟨t, ht, ht'⟩ ⟨u, hu, hu'⟩
    exact ⟨t + u, fun x ↦ by rw [map_add, map_add, ht, hu, map_add], fun ξ ↦ by
      rw [map_add, map_add, ht', hu', map_add]⟩
  smul_mem' := by
    rintro c v ⟨t, ht, ht'⟩
    exact ⟨c • t, fun x ↦ by rw [map_smul, map_smul, ht, map_smul], fun ξ ↦ by
      rw [map_smul, map_smul, ht', map_smul]⟩

/-- A linear form on the functions and one on the vectors may be applied in either order. -/
theorem apply_lid_rTensor (φ : S.Ring →ₗ[k] k) (ℓ : Module.Dual k V) (t : V ⊗[k] S.Ring) :
    φ (TensorProduct.lid k S.Ring (ℓ.rTensor S.Ring t)) =
      ℓ (TensorProduct.rid k V (φ.lTensor V t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v f => simp [mul_comm]
  | add t u ht hu => simp only [map_add, ht, hu]

variable {ρ : Representation k K V} {a : PointDerivation k S.Ring → Module.End k V}

/-- In an algebraic representation every vector has an expansion. -/
theorem IsAlgebraic.exists_isExpansion (h : S.IsAlgebraic ρ a) (v : V) :
    ∃ t, S.IsExpansion ρ a v t := by
  obtain ⟨W, hv, hfin, hW⟩ := h.locallyFinite v
  let b := Module.finBasis k W
  have hb : ∀ i, ∃ ℓ : Module.Dual k V, ∀ w : W, ℓ w = b.coord i w := fun i ↦ by
    obtain ⟨ℓ, hℓ⟩ := (b.coord i).exists_extend
    exact ⟨ℓ, fun w ↦ LinearMap.congr_fun hℓ w⟩
  choose ℓ hℓ using hb
  choose f hf hf' using fun i ↦ h.hasDerivative (ℓ i) v
  have hexp : ∀ x, ρ x v = ∑ i, S.eval x (f i) • (b i : V) := fun x ↦ by
    have := congrArg Subtype.val (b.sum_repr ⟨ρ x v, hW x hv⟩)
    rw [Submodule.coe_sum] at this
    refine this.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [hf, Submodule.coe_smul]
    congr 1
    exact (hℓ i ⟨ρ x v, hW x hv⟩).symm
  refine ⟨∑ i, (b i : V) ⊗ₜ f i, fun x ↦ ?_, fun ξ ↦ ?_⟩
  · rw [hexp, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  · rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff k]
    intro m
    obtain ⟨g, hg, hg'⟩ := h.hasDerivative m v
    have hgf : g = ∑ i, m (b i) • f i := Ring.ext fun x ↦ by
      rw [hg, hexp, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
    rw [map_sub, ← hg', hgf, map_sum, map_sum, map_sum, map_sum, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- If every vector has an expansion, the representation is algebraic. -/
theorem isAlgebraic_of_forall_exists (h : ∀ v, ∃ t, S.IsExpansion ρ a v t) : S.IsAlgebraic ρ a where
  locallyFinite v := by
    obtain ⟨t, ht, -⟩ := h v
    obtain ⟨n, w, f, rfl⟩ := exists_eq_sum_tmul t
    let W : Submodule k V := Submodule.span k (Set.range fun x ↦ ρ x v)
    have hle : W ≤ Submodule.span k (Set.range w) := Submodule.span_le.2 <| by
      rintro _ ⟨x, rfl⟩
      simp only [← ht, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have : FiniteDimensional k (Submodule.span k (Set.range w)) :=
      FiniteDimensional.span_of_finite k (Set.finite_range w)
    refine ⟨W, Submodule.subset_span ⟨1, by simp⟩, Submodule.finiteDimensional_of_le hle,
      fun y ↦ Submodule.span_le.2 ?_⟩
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨y * x, by simp⟩
  hasDerivative ℓ v := by
    obtain ⟨t, ht, ht'⟩ := h v
    exact ⟨TensorProduct.lid k S.Ring (ℓ.rTensor S.Ring t),
      fun x ↦ (apply_lid_rTensor (S.eval x).toLinearMap ℓ t).trans (congrArg ℓ (ht x)),
      fun ξ ↦ (apply_lid_rTensor _ ℓ t).trans (congrArg ℓ (ht' ξ))⟩

/-- A representation is algebraic exactly when every vector has an expansion. -/
theorem isAlgebraic_iff_forall_exists :
    S.IsAlgebraic ρ a ↔ ∀ v, ∃ t, S.IsExpansion ρ a v t :=
  ⟨IsAlgebraic.exists_isExpansion, isAlgebraic_of_forall_exists⟩

/-- A representation is algebraic with derivative `a` exactly when for every `v` there are finitely
many regular functions `fᵢ` and vectors `wᵢ` with `ρ(x) v = ∑ fᵢ(x) wᵢ` and
`a(ξ) v = ∑ ξ(fᵢ) wᵢ`. -/
theorem isAlgebraic_iff_forall_exists_sum :
    S.IsAlgebraic ρ a ↔ ∀ v, ∃ (n : ℕ) (f : Fin n → S.Ring) (w : Fin n → V),
      (∀ x, ρ x v = ∑ i, S.eval x (f i) • w i) ∧
        ∀ ξ, a ξ v = ∑ i, PointDerivation.toForm k S.Ring ξ (f i) • w i := by
  refine isAlgebraic_iff_forall_exists.trans (forall_congr' fun v ↦ ⟨?_, ?_⟩)
  · rintro ⟨t, ht, ht'⟩
    obtain ⟨n, w, f, rfl⟩ := exists_eq_sum_tmul t
    exact ⟨n, f, w, fun x ↦ by simp [← ht], fun ξ ↦ by simp [← ht']⟩
  · rintro ⟨n, f, w, h, h'⟩
    exact ⟨∑ i, w i ⊗ₜ f i, fun x ↦ by simp [h], fun ξ ↦ by simp [h']⟩

/-- It is enough to expand the vectors of a set that spans the space. -/
theorem isAlgebraic_of_span {s : Set V} (hs : Submodule.span k s = ⊤)
    (h : ∀ v ∈ s, ∃ t, S.IsExpansion ρ a v t) : S.IsAlgebraic ρ a :=
  isAlgebraic_of_forall_exists fun v ↦ by
    have hv : v ∈ Submodule.span k s := hs ▸ Submodule.mem_top
    exact (Submodule.span_le (p := expandable (S := S) ρ a)).2 h hv

/-- The trivial representation is algebraic with derivative zero. -/
theorem isAlgebraic_trivial : S.IsAlgebraic (Representation.trivial k K V) fun _ ↦ 0 :=
  isAlgebraic_of_forall_exists fun v ↦ ⟨v ⊗ₜ 1, fun x ↦ by simp, fun ξ ↦ by
    simp [PointDerivation.toForm_one]⟩

/-- A linear form on the functions and a linear map on the vectors may be applied in any order. -/
theorem apply_rid_lTensor {W : Type*} [AddCommGroup W] [Module k W] (φ : S.Ring →ₗ[k] k)
    (f : V →ₗ[k] W) (t : V ⊗[k] S.Ring) :
    TensorProduct.rid k W (φ.lTensor W (f.rTensor S.Ring t)) =
      f (TensorProduct.rid k V (φ.lTensor V t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v q => simp
  | add t u ht hu => simp only [map_add, ht, hu]

/-- An equivariant map carries expansions to expansions. -/
theorem IsExpansion.map {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k K W}
    {b : PointDerivation k S.Ring → Module.End k W} {v : V} {t : V ⊗[k] S.Ring}
    (h : S.IsExpansion ρ a v t) (f : V →ₗ[k] W) (hρ : ∀ x v, f (ρ x v) = σ x (f v))
    (ha : ∀ ξ v, f (a ξ v) = b ξ (f v)) : S.IsExpansion σ b (f v) (f.rTensor S.Ring t) :=
  ⟨fun x ↦ by rw [apply_rid_lTensor, h.1, hρ], fun ξ ↦ by rw [apply_rid_lTensor, h.2, ha]⟩

/-- The direct sum of algebraic representations is algebraic; the derivative acts summand by
summand. -/
theorem IsAlgebraic.directSum {ι : Type*} {V : ι → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k (V i)] {ρ : ∀ i, Representation k K (V i)}
    {a : ∀ i, PointDerivation k S.Ring → Module.End k (V i)} (h : ∀ i, S.IsAlgebraic (ρ i) (a i)) :
    S.IsAlgebraic (Representation.directSum ρ) fun ξ ↦ DirectSum.lmap fun i ↦ a i ξ := by
  classical
  refine isAlgebraic_of_span (s := ⋃ i, Set.range (DirectSum.lof k ι V i)) ?_ ?_
  · refine eq_top_iff.2 fun z _ ↦ ?_
    induction z using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of i v => exact Submodule.subset_span (Set.mem_iUnion.2 ⟨i, v, rfl⟩)
    | add y z hy hz => exact add_mem (hy trivial) (hz trivial)
  · simp only [Set.mem_iUnion]
    rintro _ ⟨i, v, rfl⟩
    obtain ⟨t, ht⟩ := (h i).exists_isExpansion v
    exact ⟨_, ht.map (DirectSum.lof k ι V i) (fun x v ↦ by simp) fun ξ v ↦ by simp⟩

/-- The product of two algebraic representations is algebraic; the derivative acts factor by
factor. -/
theorem IsAlgebraic.prod {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k K W}
    {b : PointDerivation k S.Ring → Module.End k W} (h : S.IsAlgebraic ρ a)
    (h' : S.IsAlgebraic σ b) : S.IsAlgebraic (ρ.prod σ) fun ξ ↦ (a ξ).prodMap (b ξ) :=
  isAlgebraic_of_forall_exists fun ⟨v, w⟩ ↦ by
    obtain ⟨t, ht⟩ := h.exists_isExpansion v
    obtain ⟨u, hu⟩ := h'.exists_isExpansion w
    have ht' := ht.map (σ := ρ.prod σ) (b := fun ξ ↦ (a ξ).prodMap (b ξ)) (LinearMap.inl k V W)
      (fun x v ↦ by simp) fun ξ v ↦ by simp
    have hu' := hu.map (σ := ρ.prod σ) (b := fun ξ ↦ (a ξ).prodMap (b ξ)) (LinearMap.inr k V W)
      (fun x v ↦ by simp) fun ξ v ↦ by simp
    have := (expandable (S := S) (ρ.prod σ) fun ξ ↦ (a ξ).prodMap (b ξ)).add_mem ⟨_, ht'⟩ ⟨_, hu'⟩
    rwa [LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at this

/-- The dual of a finite-dimensional algebraic representation is algebraic; the derivative is minus
the transpose. -/
theorem IsAlgebraic.dual [FiniteDimensional k V] (h : S.IsAlgebraic ρ a) :
    S.IsAlgebraic ρ.dual fun ξ ↦ -Module.Dual.transpose (R := k) (a ξ) :=
  isAlgebraic_of_forall_exists fun ℓ ↦ by
    let b := Module.finBasis k V
    choose f hf hf' using fun i ↦ h.hasDerivative ℓ (b i)
    refine ⟨∑ i, b.coord i ⊗ₜ HopfAlgebra.antipode k (f i), fun x ↦ b.ext fun j ↦ ?_,
      fun ξ ↦ b.ext fun j ↦ ?_⟩
    · have e : ∀ i, S.eval x (HopfAlgebra.antipode k (f i)) = ℓ (ρ x⁻¹ (b i)) := fun i ↦ hf i x⁻¹
      simp [Module.Dual.transpose_apply, Finsupp.single_apply, e]
    · simp [Module.Dual.transpose_apply, Finsupp.single_apply, toForm_antipode, hf']

end ComplementaryLemmas.RegularFunctions
