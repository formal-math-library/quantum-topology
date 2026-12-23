import Canon.Lemmas.ComplementaryLemmas.UpperShriek.TraceTower
import Mathlib.RingTheory.IsTensorProduct

/-!
# Traces and base change

Let `S` be étale over `A`, let `B` be an `A`-algebra and `T = S ⊗ B`. Near zero the trace of `T`
over `B` is the trace of `S` over `A` (`IsTrace.eventually_baseChange`).
-/

namespace ComplementaryLemmas.UpperShriek

open Filter TensorProduct

variable {A S B T : Type*} [CommRing A] [CommRing S] [CommRing B] [CommRing T] [Algebra A S]
  [Algebra A B] [Algebra A T] [Algebra S T] [Algebra B T] [IsScalarTower A S T]
  [IsScalarTower A B T]

theorem exists_sum_smul_algebraMap [h : Algebra.IsPushout A S B T] (t : T) :
    ∃ (n : ℕ) (b : Fin n → B) (s : Fin n → S), t = ∑ i, b i • algebraMap S T (s i) := by
  obtain ⟨n, s, b, h⟩ := TensorProduct.exists_sum_tmul_eq ((Algebra.IsPushout.equiv A S B T).symm t)
  refine ⟨n, b, s, ?_⟩
  rw [AlgEquiv.symm_apply_eq, map_sum] at h
  rw [h]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Algebra.IsPushout.equiv_tmul, Algebra.smul_def, mul_comm]

/-- The base change of a conductor. -/
theorem IsConductor.baseChange [Algebra.IsPushout A S B T] {J : Submodule A S}
    (hJ : IsConductor A S J) :
    IsConductor B T (Submodule.span B (algebraMap S T '' (J : Set S))) where
  fg := by
    obtain ⟨s, hs⟩ := hJ.fg
    have : Submodule.span B (algebraMap S T '' (J : Set S)) =
        Submodule.span B (algebraMap S T '' (s : Set S)) := by
      refine le_antisymm (Submodule.span_le.2 ?_)
        (Submodule.span_mono (Set.image_mono (hs ▸ Submodule.subset_span)))
      rintro _ ⟨x, hx, rfl⟩
      rw [SetLike.mem_coe, ← hs] at hx
      induction hx using Submodule.span_induction with
      | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul a x _ hx =>
        rw [algebraMap.smul, ← algebraMap_smul B a]
        exact Submodule.smul_mem _ _ hx
    rw [this]
    exact Submodule.fg_span (s.finite_toSet.image _)
  mul_le := by
    rw [Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x * y, hJ.mul_le (Submodule.mul_mem_mul hx hy), map_mul _ _ _⟩
  span_eq_top := by
    have := congrArg (Ideal.map (algebraMap S T)) hJ.span_eq_top
    rw [Ideal.map_span, Ideal.map_top] at this
    rw [eq_top_iff, ← this]
    exact Ideal.span_mono Submodule.subset_span
  exists_mul_mem t := by
    obtain ⟨m, b, s, rfl⟩ := exists_sum_smul_algebraMap (A := A) (S := S) (B := B) t
    obtain ⟨n, hn⟩ := hJ.exists_mul_pow_le (K := Submodule.span A (Set.range s))
      (Submodule.fg_span (Set.finite_range _))
    refine ⟨n, fun x hx => ?_⟩
    have h : Submodule.span B (algebraMap S T '' (J : Set S)) ^ (n + 1) ≤
        Submodule.span B (algebraMap S T '' ((J ^ (n + 1) : Submodule A S) : Set S)) := by
      clear hn hx
      induction n with
      | zero => rw [zero_add, pow_one, pow_one]
      | succ n ih =>
        rw [pow_succ]
        refine (mul_le_mul' ih le_rfl).trans ?_
        rw [Submodule.span_mul_span]
        refine Submodule.span_mono ?_
        rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨x * y, ?_, map_mul _ _ _⟩
        rw [pow_succ _ (n + 1)]
        exact Submodule.mul_mem_mul hx hy
    have hx' := h hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [smul_mul_assoc, ← map_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hn (Submodule.mul_mem_mul
        (Submodule.subset_span (Set.mem_range_self i)) hx), rfl⟩)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
    | smul b x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ b hx

theorem IsCentral.baseChange [Algebra.IsPushout A S B T] {ι : Type*} [Fintype ι] {p q : ι → S}
    (h : IsCentral A p q) :
    IsCentral B (fun i => algebraMap S T (p i)) fun i => algebraMap S T (q i) := fun t => by
  have hsmul (a : A) (x : S) : algebraMap S T (a • x) = algebraMap A B a • algebraMap S T x := by
    rw [algebraMap.smul, algebraMap_smul]
  let Φ : S ⊗[A] S →+ T ⊗[B] T := TensorProduct.liftAddHom
    { toFun := fun x =>
        { toFun := fun y => algebraMap S T x ⊗ₜ[B] algebraMap S T y
          map_zero' := by rw [map_zero, TensorProduct.tmul_zero]
          map_add' := fun y y' => by rw [map_add, TensorProduct.tmul_add] }
      map_zero' := AddMonoidHom.ext fun y => by
        change algebraMap S T 0 ⊗ₜ[B] algebraMap S T y = 0
        rw [map_zero, TensorProduct.zero_tmul]
      map_add' := fun x x' => AddMonoidHom.ext fun y => by
        change algebraMap S T (x + x') ⊗ₜ[B] algebraMap S T y =
          algebraMap S T x ⊗ₜ[B] algebraMap S T y + algebraMap S T x' ⊗ₜ[B] algebraMap S T y
        rw [map_add, TensorProduct.add_tmul] }
    fun a x y => by
      change algebraMap S T (a • x) ⊗ₜ[B] algebraMap S T y =
        algebraMap S T x ⊗ₜ[B] algebraMap S T (a • y)
      rw [hsmul, hsmul, TensorProduct.smul_tmul]
  have hΦ (x y : S) : Φ (x ⊗ₜ y) = algebraMap S T x ⊗ₜ[B] algebraMap S T y := rfl
  obtain ⟨m, b, s, rfl⟩ := exists_sum_smul_algebraMap (A := A) (S := S) (B := B) t
  have h1 (j : Fin m) : ∑ i, (algebraMap S T (s j) * algebraMap S T (p i)) ⊗ₜ[B]
      algebraMap S T (q i) = ∑ i, algebraMap S T (p i) ⊗ₜ[B]
        (algebraMap S T (s j) * algebraMap S T (q i)) := by
    have := congrArg Φ (h (s j))
    simpa only [map_sum, hΦ, map_mul] using this
  simp only [Finset.sum_mul, TensorProduct.sum_tmul, TensorProduct.tmul_sum, smul_mul_assoc]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := ι))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', ← Finset.smul_sum]
  rw [h1 j]

variable [Algebra.FiniteType A S] [Algebra.QuasiFinite A S] [Algebra.FiniteType B T]
  [Algebra.QuasiFinite B T]

theorem eventually_algebraMap [Algebra.IsPushout A S B T] {P : T → Prop}
    (hP : ∀ᶠ t in nhdZero B T, P t) : ∀ᶠ s in nhdZero A S, P (algebraMap S T s) := by
  obtain ⟨K, hK, hP⟩ := hP
  obtain ⟨J, hJ⟩ := exists_isConductor (A := A) (B := S)
  obtain ⟨n, hn⟩ := hK.exists_pow_le (hJ.baseChange (B := B) (T := T))
  refine ⟨_, hJ.pow n, fun s hs => hP (hn ?_)⟩
  clear hn
  induction n generalizing s with
  | zero =>
    rw [zero_add, pow_one] at hs ⊢
    exact Submodule.subset_span ⟨s, hs, rfl⟩
  | succ n ih =>
    rw [pow_succ] at hs ⊢
    rw [SetLike.mem_coe] at hs
    induction hs using Submodule.mul_induction_on' with
    | mem_mul_mem x hx y hy =>
      rw [map_mul]
      exact Submodule.mul_mem_mul (ih x hx) (Submodule.subset_span ⟨y, hy, rfl⟩)
    | add x _ y _ hx hy => rw [map_add]; exact add_mem hx hy

/-- Near zero, traces are compatible with base change. -/
theorem IsTrace.eventually_baseChange [Algebra.IsPushout A S B T] [Algebra.FormallyUnramified A S]
    {J : Submodule A S} {K : Submodule B T} {τ : S → A} {τ' : T → B} (h : IsTrace J τ)
    (h' : IsTrace K τ') :
    ∀ᶠ s in nhdZero A S, τ' (algebraMap S T s) = algebraMap A B (τ s) := by
  obtain ⟨ι, _, p, q, hpq, h1, hq⟩ := exists_isCentral (A := A)
    (eventually_algebraMap (A := A) (S := S) h'.isConductor.eventually_mem)
  -- the tensor of `S` has product one after base change
  have h2 : ∑ i, p i ⊗ₜ[A] τ' (algebraMap S T (q i)) = (1 : S) ⊗ₜ[A] (1 : B) := by
    apply (Algebra.IsPushout.equiv A S B T).injective
    simp only [map_sum, Algebra.IsPushout.equiv_tmul, map_one, mul_one]
    have h3 := h'.sum_smul (hpq.baseChange (B := B) (T := T)).symm hq
    simp only [← map_mul, ← map_sum] at h3
    rw [Finset.sum_congr rfl fun i _ => mul_comm (q i) (p i), h1, map_one] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]
  have h3 := congrArg (h.tensorMap B) h2
  rw [h.tensorMap_sum, h.tensorMap_tmul, germ_eq_germ_iff
    (sum_mul_mem_nearlyLinear (θ := fun i x => τ x • τ' (algebraMap S T (q i))) _ p fun i => by
      simpa only [one_mul] using h.smul_mem_nearlyLinear 1 (τ' (algebraMap S T (q i))))
    (h.smul_mem_nearlyLinear 1 (1 : B))] at h3
  filter_upwards [h3, eventually_all.2 fun i => (tendsto_mul_nhdZero (p i)).eventually
    h.isConductor.eventually_mem] with s hs hs'
  have h4 := h.sum_smul (hpq.mul s) fun i => by rw [mul_comm]; exact hs' i
  simp only [mul_assoc s] at h4
  rw [← Finset.mul_sum, h1, mul_one] at h4
  rw [one_mul, ← Algebra.algebraMap_eq_smul_one] at hs
  rw [← hs]
  conv_lhs => rw [← h4, map_sum]
  have hsmul (a : A) (x : S) : algebraMap S T (a • x) = algebraMap A B a • algebraMap S T x := by
    rw [algebraMap.smul, algebraMap_smul]
  rw [Finset.sum_congr rfl fun i _ => hsmul _ _, h'.linearOn.map_sum _ _ fun i _ =>
    K.smul_mem _ (hq i)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [h'.linearOn.map_smul _ _ (hq i), algebraMap_smul, mul_comm s]

end ComplementaryLemmas.UpperShriek
