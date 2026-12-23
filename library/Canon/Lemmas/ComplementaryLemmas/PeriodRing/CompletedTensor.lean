import Canon.Lemmas.ComplementaryLemmas.PeriodRing.Coordinate
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Coordinates of completed tensor products

A coordinate `y` of a ring `A` over a complete ring `B` is also a coordinate of the completion of
`A`. This is applied to the `p`-adic completion of `A^ ⊗ R`, for algebras `A` and `R` over a ring
`W` and the `p`-adic completion `A^` of `A`.

## Main results

* `ComplementaryLemmas.PeriodRing.IsCoordinate.of_isAdicComplete`: a coordinate stays one after completion.
* `ComplementaryLemmas.PeriodRing.IsCoordinate.completedTensor`: a coordinate of `A ⊗ R` over `R` is one of
  the completion of `A^ ⊗ R`.
-/

open TensorProduct

namespace ComplementaryLemmas.PeriodRing

section Complete

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- An element of a complete ring is the limit of a sequence of approximations. -/
theorem exists_forall_sub_mem (L : Ideal C) [IsPrecomplete L C] (f : ℕ → C)
    (h : ∀ n, f (n + 1) - f n ∈ L ^ n) : ∃ l : C, ∀ n, l - f n ∈ L ^ n := by
  have hle : ∀ m k, f (m + k) - f m ∈ L ^ m := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      have : f (m + (k + 1)) - f m = (f (m + k + 1) - f (m + k)) + (f (m + k) - f m) := by
        rw [← add_assoc]; ring
      rw [this]
      exact add_mem (Ideal.pow_le_pow_right (Nat.le_add_right m k) (h _)) ih
  obtain ⟨l, hl⟩ := IsPrecomplete.prec (I := L) (M := C) inferInstance (f := f) fun {m n} hmn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub]
    exact neg_mem (hle m k)
  refine ⟨l, fun n => ?_⟩
  have := hl n
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← neg_sub] at this
  simpa using neg_mem this

/-- In a separated ring an element of every power of the ideal is zero. -/
theorem eq_zero_of_forall_mem_pow (L : Ideal C) [IsHausdorff L C] {c : C} (h : ∀ n, c ∈ L ^ n) :
    c = 0 :=
  IsHausdorff.haus (I := L) (M := C) inferInstance c fun n => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero]
    exact h n

/-- For a coordinate `y` of `A` over `B` and an ideal `K` of `B`, the element `g b + y a` lies in
`K A` exactly when `b` lies in `K` and `a` lies in `K A`. -/
theorem IsCoordinate.mem_map_iff {g : B →+* A} {y : A} (hy : IsCoordinate g y) (K : Ideal B) {b : B}
    {a : A} : g b + y * a ∈ K.map g ↔ b ∈ K ∧ a ∈ K.map g := by
  refine ⟨fun h => ?_, fun h => add_mem (Ideal.mem_map_of_mem g h.1) (Ideal.mul_mem_left _ _ h.2)⟩
  suffices H : ∀ c ∈ K.map g, ∃ b' ∈ K, ∃ a' ∈ K.map g, c = g b' + y * a' by
    obtain ⟨b', hb', a', ha', h'⟩ := H _ h
    obtain ⟨rfl, rfl⟩ := hy.eq_and_eq h'
    exact ⟨hb', ha'⟩
  intro c hc
  induction hc using Submodule.span_induction with
  | mem c hc =>
    obtain ⟨k, hk, rfl⟩ := hc
    exact ⟨k, hk, 0, zero_mem _, by rw [mul_zero, add_zero]⟩
  | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by rw [map_zero, mul_zero, add_zero]⟩
  | add c d _ _ hc hd =>
    obtain ⟨b, hb, a, ha, rfl⟩ := hc
    obtain ⟨b', hb', a', ha', rfl⟩ := hd
    exact ⟨b + b', add_mem hb hb', a + a', add_mem ha ha', by rw [map_add]; ring⟩
  | smul d c _ hc =>
    obtain ⟨b, hb, a, ha, rfl⟩ := hc
    obtain ⟨b', a', rfl⟩ := hy.exists_eq d
    exact ⟨b' * b, Ideal.mul_mem_left _ _ hb, a' * g b + (g b' + y * a') * a,
      add_mem (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem g hb)) (Ideal.mul_mem_left _ _ ha), by
        rw [map_mul, smul_eq_mul]; ring⟩

/-- Let `B` be complete for the ideal `K` and let `C` be the `K`-adic completion of `A`. A
coordinate of `A` over `B` is one of `C` over `B`. -/
theorem IsCoordinate.of_isAdicComplete {g : B →+* A} {y : A} (hy : IsCoordinate g y) (K : Ideal B)
    [IsAdicComplete K B] (φ : A →+* C) [IsAdicComplete (K.map (φ.comp g)) C]
    (hsurj : ∀ (n : ℕ) (c : C), ∃ a, c - φ a ∈ K.map (φ.comp g) ^ n)
    (hinj : ∀ (n : ℕ) (a : A), φ a ∈ K.map (φ.comp g) ^ n → a ∈ (K ^ n).map g) :
    IsCoordinate (φ.comp g) (φ y) := by
  have hmap (n : ℕ) {a : A} (ha : a ∈ (K ^ n).map g) : φ a ∈ K.map (φ.comp g) ^ n := by
    rw [← Ideal.map_pow, ← Ideal.map_map]
    exact Ideal.mem_map_of_mem φ ha
  constructor
  · intro c
    choose f hf using fun n => hsurj n c
    choose b a hba using fun n => hy.exists_eq (f n)
    have hstep (n : ℕ) : b (n + 1) - b n ∈ K ^ n ∧ a (n + 1) - a n ∈ (K ^ n).map g := by
      rw [← hy.mem_map_iff]
      refine hinj n _ ?_
      have : φ (g (b (n + 1) - b n) + y * (a (n + 1) - a n)) =
          (c - φ (f n)) - (c - φ (f (n + 1))) := by
        rw [sub_sub_sub_cancel_left, ← map_sub, hba, hba n, map_sub]
        congr 1
        ring
      rw [this]
      exact sub_mem (hf n) (Ideal.pow_le_pow_right (Nat.le_succ n) (hf (n + 1)))
    obtain ⟨b', hb'⟩ := exists_forall_sub_mem K b fun n => (hstep n).1
    obtain ⟨c', hc'⟩ := exists_forall_sub_mem (K.map (φ.comp g)) (fun n => φ (a n)) fun n => by
      rw [← map_sub]
      exact hmap n (hstep n).2
    refine ⟨b', c', sub_eq_zero.1 (eq_zero_of_forall_mem_pow (K.map (φ.comp g)) fun n => ?_)⟩
    have h : c - (φ.comp g b' + φ y * c') =
        (c - φ (f n)) - φ.comp g (b' - b n) - φ y * (c' - φ (a n)) := by
      rw [hba n, map_add, map_mul, map_sub, RingHom.comp_apply, RingHom.comp_apply]
      ring
    rw [h]
    refine sub_mem (sub_mem (hf n) ?_) (Ideal.mul_mem_left _ _ (hc' n))
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ (hb' n)
  · intro b c h
    have key (n : ℕ) : b ∈ K ^ n ∧ c ∈ K.map (φ.comp g) ^ n := by
      obtain ⟨a, ha⟩ := hsurj n c
      have h1 : φ (g b + y * a) = -(φ y * (c - φ a)) := by
        rw [map_add, map_mul]
        rw [RingHom.comp_apply] at h
        linear_combination h
      have h2 := hinj n (g b + y * a) (h1 ▸ neg_mem (Ideal.mul_mem_left _ _ ha))
      rw [hy.mem_map_iff] at h2
      exact ⟨h2.1, by simpa using add_mem ha (hmap n h2.2)⟩
    exact ⟨eq_zero_of_forall_mem_pow K fun n => (key n).1,
      eq_zero_of_forall_mem_pow (K.map (φ.comp g)) fun n => (key n).2⟩

/-- Coordinates are carried to coordinates by isomorphisms. -/
theorem IsCoordinate.comp_ringEquiv {g : B →+* A} {y : A} (hy : IsCoordinate g y) (e : A ≃+* C) :
    IsCoordinate ((e : A →+* C).comp g) (e y) where
  exists_eq c := by
    obtain ⟨b, a, h⟩ := hy.exists_eq (e.symm c)
    refine ⟨b, e a, ?_⟩
    rw [← e.apply_symm_apply c, h, map_add, map_mul]
    rfl
  eq_zero {b c} h := by
    have h1 : g b + y * e.symm c = 0 := by
      refine e.injective ?_
      rw [map_add, map_mul, e.apply_symm_apply, map_zero]
      exact h
    exact ⟨(hy.eq_zero h1).1, by simpa using (hy.eq_zero h1).2⟩

end Complete

section Completion

variable (A : Type*) [CommRing A] (p : ℕ)

/-- The ideal `(p)` of a ring maps to the ideal `(p)` of an algebra over it. -/
theorem map_span_natCast (B : Type*) [CommRing B] (f : A →+* B) :
    (Ideal.span {(p : A)}).map f = Ideal.span {(p : B)} := by
  rw [Ideal.map_span, Set.image_singleton, map_natCast]

/-- The `p`-adic completion of a ring is `p`-adically complete. -/
theorem isAdicComplete_completion :
    IsAdicComplete (Ideal.span {(p : AdicCompletion (Ideal.span {(p : A)}) A)})
      (AdicCompletion (Ideal.span {(p : A)}) A) := by
  have h := AdicCompletion.isAdicComplete_self (Ideal.span {(p : A)})
    (Submodule.fg_span_singleton _)
  rwa [map_span_natCast] at h

/-- An element of the `p`-adic completion that vanishes modulo `pⁿ` is a multiple of `pⁿ`, and
conversely. -/
theorem mem_span_pow_iff_evalₐ (n : ℕ) (c : AdicCompletion (Ideal.span {(p : A)}) A) :
    c ∈ Ideal.span {(p : AdicCompletion (Ideal.span {(p : A)}) A)} ^ n ↔
      AdicCompletion.evalₐ (Ideal.span {(p : A)}) n c = 0 := by
  have h := AdicCompletion.pow_smul_top_eq_ker_eval (I := Ideal.span {(p : A)}) (M := A) (n := n)
    (Submodule.fg_span_singleton _)
  have h1 : c ∈ (Ideal.span {(p : A)} ^ n • ⊤ :
      Submodule A (AdicCompletion (Ideal.span {(p : A)}) A)) ↔
      c ∈ Ideal.span {(p : AdicCompletion (Ideal.span {(p : A)}) A)} ^ n := by
    rw [← map_span_natCast A p _ (algebraMap A (AdicCompletion (Ideal.span {(p : A)}) A)),
      ← Ideal.map_pow, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
  rw [← h1, h, LinearMap.mem_ker]
  rw [← AdicCompletion.factor_eval_eq_evalₐ (Ideal.span {(p : A)}) c (by simp)]
  constructor
  · intro h0
    rw [h0, map_zero]
  · intro h0
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _
      (AdicCompletion.eval (Ideal.span {(p : A)}) A n c)
    rw [← ha] at h0 ⊢
    rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul, Ideal.mul_top]
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0

/-- Every element of the `p`-adic completion is an element of the ring modulo `pⁿ`. -/
theorem exists_sub_algebraMap_mem (n : ℕ) (c : AdicCompletion (Ideal.span {(p : A)}) A) :
    ∃ a : A, c - algebraMap A _ a ∈
      Ideal.span {(p : AdicCompletion (Ideal.span {(p : A)}) A)} ^ n := by
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ (Ideal.span {(p : A)}) n c)
  refine ⟨a, ?_⟩
  rw [mem_span_pow_iff_evalₐ, map_sub, ← ha, AlgHom.commutes]
  exact sub_self _

/-- An element of the ring that is a multiple of `pⁿ` in the completion is one in the ring. -/
theorem mem_span_pow_of_algebraMap_mem (n : ℕ) (a : A)
    (h : algebraMap A (AdicCompletion (Ideal.span {(p : A)}) A) a ∈
      Ideal.span {(p : AdicCompletion (Ideal.span {(p : A)}) A)} ^ n) :
    a ∈ Ideal.span {(p : A)} ^ n := by
  rw [mem_span_pow_iff_evalₐ, AlgHom.commutes] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp h

end Completion

section Tensor

variable (W A R : Type*) [CommRing W] [CommRing A] [CommRing R] [Algebra W A] [Algebra W R] (p : ℕ)

/-- The map `A ⊗ R → A^ ⊗ R`, for the `p`-adic completion `A^` of `A`. -/
noncomputable def tensorCompletionMap :
    A ⊗[W] R →ₐ[W] AdicCompletion (Ideal.span {(p : A)}) A ⊗[W] R :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom W A _) (AlgHom.id W R)

/-- Modulo `pⁿ` every element of `A^ ⊗ R` comes from `A ⊗ R`. -/
theorem exists_sub_tensorCompletionMap_mem (n : ℕ)
    (d : AdicCompletion (Ideal.span {(p : A)}) A ⊗[W] R) :
    ∃ a : A ⊗[W] R, d - tensorCompletionMap W A R p a ∈
      Ideal.span {(p : AdicCompletion (Ideal.span {(p : A)}) A ⊗[W] R)} ^ n := by
  induction d using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | add d d' h h' =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨a', ha'⟩ := h'
    refine ⟨a + a', ?_⟩
    rw [map_add, add_sub_add_comm]
    exact add_mem ha ha'
  | tmul c r =>
    obtain ⟨a, ha⟩ := exists_sub_algebraMap_mem A p n c
    refine ⟨a ⊗ₜ r, ?_⟩
    have h1 : c ⊗ₜ[W] r - tensorCompletionMap W A R p (a ⊗ₜ r) =
        Algebra.TensorProduct.includeLeftRingHom (R := W) (B := R)
          (c - algebraMap A (AdicCompletion (Ideal.span {(p : A)}) A) a) * (1 ⊗ₜ r) := by
      change c ⊗ₜ[W] r - algebraMap A (AdicCompletion (Ideal.span {(p : A)}) A) a ⊗ₜ r =
        (c - algebraMap A (AdicCompletion (Ideal.span {(p : A)}) A) a) ⊗ₜ 1 * 1 ⊗ₜ r
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.sub_tmul]
    rw [h1]
    refine Ideal.mul_mem_right _ _ ?_
    have h2 := Ideal.mem_map_of_mem (Algebra.TensorProduct.includeLeftRingHom (R := W) (B := R)) ha
    rwa [Ideal.map_pow, map_span_natCast] at h2

/-- The reduction `A^ ⊗ R → (A ⊗ R) / pⁿ`. -/
noncomputable def tensorReduction (n : ℕ) :
    AdicCompletion (Ideal.span {(p : A)}) A ⊗[W] R →ₐ[W]
      (A ⊗[W] R) ⧸ Ideal.span {(p : A ⊗[W] R)} ^ n :=
  Algebra.TensorProduct.productMap
    ((Ideal.quotientMapₐ (Ideal.span {(p : A ⊗[W] R)} ^ n)
      (Algebra.TensorProduct.includeLeft (R := W) (S := W) (A := A) (B := R)) (by
        rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
        exact Ideal.pow_right_mono (map_span_natCast A p _ _).le n)).comp
      ((AdicCompletion.evalₐ (Ideal.span {(p : A)}) n).restrictScalars W))
    ((Ideal.Quotient.mkₐ W _).comp Algebra.TensorProduct.includeRight)

/-- The reduction of an element of `A ⊗ R` is its residue class. -/
theorem tensorReduction_tensorCompletionMap (n : ℕ) (a : A ⊗[W] R) :
    tensorReduction W A R p n (tensorCompletionMap W A R p a) = Ideal.Quotient.mk _ a := by
  have h : (tensorReduction W A R p n).comp (tensorCompletionMap W A R p) =
      Ideal.Quotient.mkₐ W _ := by
    refine Algebra.TensorProduct.ext' fun a r => ?_
    change tensorReduction W A R p n (algebraMap A _ a ⊗ₜ r) = _
    rw [tensorReduction, Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply,
      AlgHom.restrictScalars_apply, AlgHom.commutes]
    change Ideal.Quotient.mk _ (a ⊗ₜ 1) * Ideal.Quotient.mk _ (1 ⊗ₜ r) = _
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rfl
  exact AlgHom.congr_fun h a

/-- The `p`-adic completion of `A^ ⊗ R`, for the `p`-adic completion `A^` of `A`. -/
abbrev CompletedTensor : Type _ :=
  AdicCompletion (Ideal.span {(p : AdicCompletion (Ideal.span {(p : A)}) A ⊗[W] R)})
    (AdicCompletion (Ideal.span {(p : A)}) A ⊗[W] R)

/-- The map from `A ⊗ R` to the `p`-adic completion of `A^ ⊗ R`. -/
noncomputable def toCompletedTensor : A ⊗[W] R →+* CompletedTensor W A R p :=
  (algebraMap _ _).comp (tensorCompletionMap W A R p).toRingHom

/-- The map from `R` to the `p`-adic completion of `A^ ⊗ R`, `r ↦ 1 ⊗ r`. -/
noncomputable def completedTensorMap : R →+* CompletedTensor W A R p :=
  (algebraMap _ _).comp (Algebra.TensorProduct.includeRight :
    R →ₐ[W] AdicCompletion (Ideal.span {(p : A)}) A ⊗[W] R).toRingHom

/-- The map from `R` to the completion of `A^ ⊗ R` factors through `A ⊗ R`. -/
theorem toCompletedTensor_comp_includeRight :
    (toCompletedTensor W A R p).comp
      (Algebra.TensorProduct.includeRight : R →ₐ[W] A ⊗[W] R).toRingHom =
      completedTensorMap W A R p :=
  RingHom.ext fun r => congrArg (algebraMap _ (CompletedTensor W A R p)) (by
    change tensorCompletionMap W A R p (1 ⊗ₜ r) = 1 ⊗ₜ r
    rw [tensorCompletionMap, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply])

variable {W A R} in
/-- If `R` is `p`-adically complete, a coordinate of `A ⊗ R` over `R` is a coordinate over `R` of
the `p`-adic completion of `A^ ⊗ R`. -/
theorem IsCoordinate.completedTensor [IsAdicComplete (Ideal.span {(p : R)}) R] {y : A ⊗[W] R}
    (hy : IsCoordinate (Algebra.TensorProduct.includeRight : R →ₐ[W] A ⊗[W] R).toRingHom y) :
    IsCoordinate (completedTensorMap W A R p) (toCompletedTensor W A R p y) := by
  rw [← toCompletedTensor_comp_includeRight]
  have hK : (Ideal.span {(p : R)}).map ((toCompletedTensor W A R p).comp
      (Algebra.TensorProduct.includeRight : R →ₐ[W] A ⊗[W] R).toRingHom) =
      Ideal.span {(p : CompletedTensor W A R p)} := map_span_natCast R p _ _
  have : IsAdicComplete ((Ideal.span {(p : R)}).map ((toCompletedTensor W A R p).comp
      (Algebra.TensorProduct.includeRight : R →ₐ[W] A ⊗[W] R).toRingHom))
      (CompletedTensor W A R p) := by
    rw [hK]
    exact isAdicComplete_completion _ p
  refine hy.of_isAdicComplete (Ideal.span {(p : R)}) _ (fun n c => ?_) fun n a ha => ?_
  · obtain ⟨d, hd⟩ := exists_sub_algebraMap_mem _ p n c
    obtain ⟨a, ha⟩ := exists_sub_tensorCompletionMap_mem W A R p n d
    refine ⟨a, ?_⟩
    have h2 := Ideal.mem_map_of_mem (algebraMap _ (CompletedTensor W A R p)) ha
    rw [Ideal.map_pow, map_span_natCast, map_sub] at h2
    have := add_mem hd h2
    rwa [sub_add_sub_cancel, ← hK] at this
  · rw [hK] at ha
    have h1 := mem_span_pow_of_algebraMap_mem _ p n _ ha
    have h2 := Ideal.mem_map_of_mem (tensorReduction W A R p n).toRingHom h1
    have h3 : (Ideal.span {(p : AdicCompletion (Ideal.span {(p : A)}) A ⊗[W] R)} ^ n).map
        (tensorReduction W A R p n).toRingHom = ⊥ := by
      rw [Ideal.map_pow, map_span_natCast,
        ← map_span_natCast (A ⊗[W] R) p _ (Ideal.Quotient.mk (Ideal.span {(p : A ⊗[W] R)} ^ n)),
        ← Ideal.map_pow, Ideal.map_quotient_self]
    rw [h3, Ideal.mem_bot] at h2
    have h4 : tensorReduction W A R p n (tensorCompletionMap W A R p a) = 0 := h2
    rw [tensorReduction_tensorCompletionMap, Ideal.Quotient.eq_zero_iff_mem] at h4
    rwa [Ideal.map_pow, map_span_natCast]

variable {W A R} in
/-- The map from `A ⊗ R` to the completion of `A^ ⊗ R` on `t ⊗ 1 - 1 ⊗ a`. -/
theorem toCompletedTensor_sub (t : A) (a : R) :
    toCompletedTensor W A R p (t ⊗ₜ 1 - 1 ⊗ₜ a) =
      algebraMap (AdicCompletion (Ideal.span {(p : A)}) A ⊗[W] R) (CompletedTensor W A R p)
        (algebraMap A (AdicCompletion (Ideal.span {(p : A)}) A) t ⊗ₜ 1 - 1 ⊗ₜ a) :=
  congrArg (algebraMap _ (CompletedTensor W A R p)) (by
    change tensorCompletionMap W A R p (t ⊗ₜ 1 - 1 ⊗ₜ a) = _
    rw [map_sub, tensorCompletionMap, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one, map_one, AlgHom.id_apply])

end Tensor

end ComplementaryLemmas.PeriodRing
