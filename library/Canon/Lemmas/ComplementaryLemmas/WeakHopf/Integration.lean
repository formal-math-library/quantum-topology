import Canon.Lemmas.ComplementaryLemmas.WeakHopf.Commutant

/-!
# Integration over the last factor

A normalized Haar functional `φ` of a weak Hopf algebra gives maps from `T ⊗ A` to `T`. They respect
the elements that commute with a pair, and they undo the last coface.
-/

open Coalgebra TensorProduct WithConv WeakHopfAlgebra

namespace ComplementaryLemmas.WeakHopf

variable {R A T : Type*} [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A] [Semiring T]
  [Algebra R T]

/-- The map `h ↦ D(h₁) ⊗ h₂`. -/
noncomputable def extend (D : A →ₗ[R] T) : A →ₗ[R] T ⊗[R] A := D.rTensor A ∘ₗ comul

theorem rTensor_mul {T' : Type*} [Semiring T'] [Algebra R T'] {g : T →ₗ[R] T'}
    (hg : ∀ a b, g (a * b) = g a * g b) (s t : T ⊗[R] A) :
    g.rTensor A (s * t) = g.rTensor A s * g.rTensor A t := by
  induction s with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | tmul a b =>
    induction t with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul c d => simp [hg]

theorem extend_mul {D : A →ₗ[R] T} (hD : ∀ a b, D (a * b) = D a * D b) (a b : A) :
    extend D (a * b) = extend D a * extend D b := by
  rw [extend, LinearMap.comp_apply, comul_mul, rTensor_mul hD]
  rfl

/-- The last factor put through a functional. -/
noncomputable def integrate (T : Type*) [Semiring T] [Algebra R T] (φ : A →ₗ[R] R) :
    T ⊗[R] A →ₗ[R] T :=
  (TensorProduct.rid R T).toLinearMap ∘ₗ φ.lTensor T

variable {φ : A →ₗ[R] R}

theorem integrate_tmul (t : T) (a : A) : integrate T φ (t ⊗ₜ a) = φ a • t := by
  simp [integrate]

theorem integrate_mul_tmul_one (x : T ⊗[R] A) (t : T) :
    integrate T φ (x * (t ⊗ₜ 1)) = integrate T φ x * t := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | tmul a b => simp [integrate_tmul]

theorem integrate_tmul_one_mul (t : T) (x : T ⊗[R] A) :
    integrate T φ ((t ⊗ₜ 1) * x) = t * integrate T φ x := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul a b => simp [integrate_tmul]

/-- A functional with the rules of a normalized Haar functional: `a₁ φ(a₂)` lies in the target
base, `1₁ φ(1₂) = 1`, and `φ(a S(S(b))) = φ(b a)`. -/
structure IsHaar (φ : A →ₗ[R] R) : Prop where
  mem_target (a : A) : rightSlice φ (comul a) ∈ LinearMap.range (targetCounitalMap R A)
  comul_one : rightSlice φ (comul 1) = 1
  mul_antipode (a b : A) : φ (a * antipode R (antipode R b)) = φ (b * a)

theorem IsHaar.integrate_one_tmul_mul (hφ : IsHaar φ) (a : A) (x : T ⊗[R] A) :
    integrate T φ ((1 ⊗ₜ a) * x) = integrate T φ (x * (1 ⊗ₜ antipode R (antipode R a))) := by
  induction x with
  | zero => simp
  | add x y hx hy => simp only [mul_add, add_mul, map_add, hx, hy]
  | tmul c b => simp [integrate_tmul, hφ.mul_antipode]

variable {D : A →ₗ[R] T} {B : Subalgebra R A} {f : T ⊗[R] A}

/-- Integration over the last factor respects the commutant of the pair. -/
theorem IsHaar.integrate_comm (hφ : IsHaar φ) (hD : ∀ a b, D (a * b) = D a * D b)
    (hB : IsCoclosed B) (hf : f * extend D 1 = f) (hc : ∀ b ∈ B, extend D b * f = f * extend D b)
    {b : A} (hb : b ∈ B) : D b * integrate T φ f = integrate T φ f * D b := by
  have hf' : extend D 1 * f = f := by rw [hc 1 B.one_mem, hf]
  obtain ⟨S, hS⟩ := hB.exists_sum hb
  let W : T := ∑ i ∈ S, integrate T φ (extend D i.1 * f * (1 ⊗ₜ antipode R (i.2 : A)))
  have h1 : integrate T φ f * D b = W := by
    let K : A ⊗[R] (A ⊗[R] A) →ₗ[R] T ⊗[R] A :=
      TensorProduct.map D (LinearMap.mul' R A ∘ₗ (antipode R).lTensor A)
    have k1 : ∀ t : A ⊗[R] A, D.rTensor A ((targetCounitalMap R A).lTensor A t) =
        K ((comul (R := R)).lTensor A t) := by
      intro t
      induction t with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a c => simp [K, ← mul_antipode_lTensor_comul]
    have k2 : ∀ (s : A ⊗[R] A) (c : A), K (TensorProduct.assoc R A A A (s ⊗ₜ c)) =
        D.rTensor A s * (1 ⊗ₜ antipode R c) := by
      intro s c
      induction s with
      | zero => simp
      | add x y hx hy => simp only [add_tmul, map_add, add_mul, hx, hy]
      | tmul a d => simp [K]
    have k3 : extend D 1 * (D b ⊗ₜ[R] (1 : A)) =
        ∑ i ∈ S, extend D i.1 * (1 ⊗ₜ antipode R (i.2 : A)) := by
      have h3 : D b ⊗ₜ[R] (1 : A) = D.rTensor A (b ⊗ₜ[R] 1) := rfl
      rw [h3, extend, LinearMap.comp_apply, ← rTensor_mul hD, ← lTensor_targetCounitalMap_comul,
        k1, ← Coalgebra.coassoc_apply, hS, map_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => k2 _ _
    rw [← integrate_mul_tmul_one, ← hf, mul_assoc, k3, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, hc _ i.1.2]
  have h2 : D b * integrate T φ f = W := by
    let K : A ⊗[R] A →ₗ[R] T := integrate T φ ∘ₗ LinearMap.mul' R (T ⊗[R] A) ∘ₗ
      TensorProduct.map (LinearMap.mulRight R f ∘ₗ (TensorProduct.mk R T A).flip 1 ∘ₗ D)
        (TensorProduct.mk R T A 1 ∘ₗ antipode R)
    have k0 : ∀ a c : A, K (a ⊗ₜ c) =
        integrate T φ ((D a ⊗ₜ 1) * f * (1 ⊗ₜ antipode R c)) := fun a c => rfl
    have k1 : ∀ t : A ⊗[R] A, integrate T φ (D.rTensor A t * f) =
        K ((antipode R).lTensor A t) := by
      intro t
      induction t with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_mul, hx, hy]
      | tmul a c =>
        rw [LinearMap.lTensor_tmul, k0, mul_assoc, integrate_tmul_one_mul,
          ← hφ.integrate_one_tmul_mul, ← integrate_tmul_one_mul, ← mul_assoc]
        simp
    have k2 : ∀ t : A ⊗[R] A, K ((sourceCounitalMap R A).lTensor A t) = K ((LinearMap.mul' R A ∘ₗ
        (antipode R).rTensor A).lTensor A ((comul (R := R)).lTensor A t)) := by
      intro t
      induction t with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul a c => simp [← mul_antipode_rTensor_comul]
    have k3 : ∀ (s : A ⊗[R] A) (c : A), K ((LinearMap.mul' R A ∘ₗ (antipode R).rTensor A).lTensor A
        (TensorProduct.assoc R A A A (s ⊗ₜ c))) =
        integrate T φ (D.rTensor A s * f * (1 ⊗ₜ antipode R c)) := by
      intro s c
      induction s with
      | zero => simp
      | add x y hx hy => simp only [add_tmul, map_add, add_mul, hx, hy]
      | tmul a d =>
        have h4 : K ((LinearMap.mul' R A ∘ₗ (antipode R).rTensor A).lTensor A
            (TensorProduct.assoc R A A A ((a ⊗ₜ d) ⊗ₜ c))) = K (a ⊗ₜ (antipode R d * c)) := rfl
        have h5 : (1 : T) ⊗ₜ[R] (antipode R c * antipode R (antipode R d)) =
            (1 ⊗ₜ antipode R c) * (1 ⊗ₜ antipode R (antipode R d)) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
        have h6 : D.rTensor A (a ⊗ₜ[R] d) = (1 ⊗ₜ d) * (D a ⊗ₜ 1) := by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
          rfl
        rw [h4, k0, antipode_mul, h5, ← mul_assoc, ← hφ.integrate_one_tmul_mul, h6, mul_assoc,
          mul_assoc, mul_assoc]
    have h3 : D b ⊗ₜ[R] (1 : A) = D.rTensor A (b ⊗ₜ[R] 1) := rfl
    have h4 : (antipode R).lTensor A ((b ⊗ₜ[R] 1) * comul (R := R) (1 : A)) =
        (b ⊗ₜ[R] 1) * (antipode R).lTensor A (comul (R := R) (1 : A)) := by
      generalize comul (R := R) (1 : A) = t
      induction t with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]
      | tmul a d => simp
    rw [← integrate_tmul_one_mul, ← hf', ← mul_assoc, h3, extend, LinearMap.comp_apply,
      ← rTensor_mul hD, k1, h4, ← lTensor_sourceCounitalMap_comul, k2, ← Coalgebra.coassoc_apply,
      hS, map_sum, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => k3 _ _
  rw [h1, h2]

theorem extend_one_mul_tmul_one (hD : ∀ a b, D (a * b) = D a * D b) :
    extend D 1 * (D 1 ⊗ₜ[R] (1 : A)) = extend D 1 := by
  have h : D 1 ⊗ₜ[R] (1 : A) = D.rTensor A (1 ⊗ₜ[R] 1) := rfl
  rw [h, extend, LinearMap.comp_apply, ← rTensor_mul hD, ← Algebra.TensorProduct.one_def, mul_one]

theorem tmul_one_mul_extend_one (hD : ∀ a b, D (a * b) = D a * D b) :
    (D 1 ⊗ₜ[R] (1 : A)) * extend D 1 = extend D 1 := by
  have h : D 1 ⊗ₜ[R] (1 : A) = D.rTensor A (1 ⊗ₜ[R] 1) := rfl
  rw [h, extend, LinearMap.comp_apply, ← rTensor_mul hD, ← Algebra.TensorProduct.one_def, one_mul]

theorem integrate_mul_one (hD : ∀ a b, D (a * b) = D a * D b) (hf : f * extend D 1 = f) :
    integrate T φ f * D 1 = integrate T φ f := by
  rw [← integrate_mul_tmul_one]
  conv_lhs => rw [← hf]
  rw [mul_assoc, extend_one_mul_tmul_one hD, hf]

section Coface

variable {T' : Type*} [Semiring T'] [Algebra R T'] {D' : A →ₗ[R] T'} {g : T →ₗ[R] T'}

theorem rTensor_mul_tmul_one (hs : ∀ y ∈ LinearMap.range (sourceCounitalMap R A),
    g (D y) * D' 1 = D' y) (t : A ⊗[R] A) :
    g.rTensor A (D.rTensor A ((sourceCounitalMap R A).rTensor A t)) * (D' 1 ⊗ₜ 1) =
      D'.rTensor A ((sourceCounitalMap R A).rTensor A t) := by
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul a b => simp [hs _ (LinearMap.mem_range_self _ a)]

/-- The rule `g(D(y)) D'(1) = D'(y)` on the source base passes to one more factor. -/
theorem rTensor_extend_mul (hD' : ∀ a b, D' (a * b) = D' a * D' b)
    (hs : ∀ y ∈ LinearMap.range (sourceCounitalMap R A), g (D y) * D' 1 = D' y)
    {y : A} (hy : y ∈ LinearMap.range (sourceCounitalMap R A)) :
    g.rTensor A (extend D y) * extend D' 1 = extend D' y := by
  have h1 : comul (R := R) y = (sourceCounitalMap R A).rTensor A (comul 1 * (1 ⊗ₜ[R] y)) := by
    have h2 : ∀ t : A ⊗[R] A, (sourceCounitalMap R A).rTensor A (t * (1 ⊗ₜ[R] y)) =
        (sourceCounitalMap R A).rTensor A t * (1 ⊗ₜ[R] y) := by
      intro t
      induction t with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_mul, hx, hy]
      | tmul a b => simp
    rw [h2, comul_one_eq_rTensor, comul_of_mem_source' hy]
  have h3 : g.rTensor A (extend D y) * (D' 1 ⊗ₜ 1) = extend D' y := by
    rw [extend, extend, LinearMap.comp_apply, LinearMap.comp_apply, h1]
    exact rTensor_mul_tmul_one hs _
  rw [← tmul_one_mul_extend_one hD', ← mul_assoc, h3, ← extend_mul hD', mul_one]

theorem rTensor_mul_extend_one (hg : ∀ a b, g (a * b) = g a * g b)
    (hD' : ∀ a b, D' (a * b) = D' a * D' b)
    (hs : ∀ y ∈ LinearMap.range (sourceCounitalMap R A), g (D y) * D' 1 = D' y)
    (hf : f * extend D 1 = f) :
    g.rTensor A f * extend D' 1 = g.rTensor A f * (D' 1 ⊗ₜ 1) := by
  have h1 : g.rTensor A (extend D 1) * (D' 1 ⊗ₜ 1) = extend D' 1 := by
    have h2 := rTensor_mul_tmul_one hs (comul 1)
    rw [comul_one_eq_rTensor] at h2
    exact h2
  rw [← hf, rTensor_mul hg, mul_assoc, mul_assoc, h1, rTensor_extend_mul hD' hs one_mem_source]

/-- Integration over the last factor and a coface on the other factors. -/
theorem integrate_rTensor_mul (hg : ∀ a b, g (a * b) = g a * g b)
    (hD' : ∀ a b, D' (a * b) = D' a * D' b)
    (hs : ∀ y ∈ LinearMap.range (sourceCounitalMap R A), g (D y) * D' 1 = D' y)
    (hf : f * extend D 1 = f) :
    integrate T' φ (g.rTensor A f * extend D' 1) = g (integrate T φ f) * D' 1 := by
  have h1 : integrate T' φ (g.rTensor A f) = g (integrate T φ f) := by
    clear hf
    induction f with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [integrate_tmul]
  rw [rTensor_mul_extend_one hg hD' hs hf, integrate_mul_tmul_one, h1]

end Coface

theorem counit_rightSlice_comul (φ : A →ₗ[R] R) (a : A) :
    counit (R := R) (rightSlice φ (comul a)) = φ a := by
  have h : ∀ t : A ⊗[R] A, counit (R := R) (rightSlice φ t) =
      φ (TensorProduct.lid R A ((counit (R := R) (A := A)).rTensor A t)) := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [rightSlice_tmul, mul_comm]
  rw [h, rTensor_counit_comul]
  simp

theorem rightSlice_comul_mul (φ : A →ₗ[R] R) (a : A) {z : A}
    (hz : z ∈ LinearMap.range (targetCounitalMap R A)) :
    rightSlice φ (comul (a * z)) = rightSlice φ (comul a) * z := by
  rw [comul_mul, comul_of_mem_target' hz, ← mul_assoc, comul_mul_comul_one]
  generalize comul (R := R) a = t
  induction t with
  | zero => simp
  | add x y hx hy => simp only [map_add, add_mul, hx, hy]
  | tmul a b => simp [rightSlice_tmul]

/-- `1₁ φ(a 1₂) = S(a₁ φ(a₂))`. -/
theorem IsHaar.rightSlice_mul (hφ : IsHaar φ) (a : A) :
    rightSlice φ ((1 ⊗ₜ[R] a) * comul 1) = antipode R (rightSlice φ (comul a)) := by
  have h : ∀ t : A ⊗[R] A, rightSlice φ ((1 ⊗ₜ[R] a) * (targetCounitalMap R A).lTensor A t) =
      rightSlice (counit (R := R) ∘ₗ LinearMap.mulLeft R (rightSlice φ (comul a)))
        ((targetCounitalMap R A).lTensor A t) := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul c d =>
      simp [rightSlice_tmul, ← rightSlice_comul_mul φ a (LinearMap.mem_range_self _ d),
        counit_rightSlice_comul]
  have h1 := h (comul 1)
  rw [comul_one_eq_lTensor, ← sourceCounitalMap_eq] at h1
  rw [h1, sourceCounitalMap_of_mem_target (hφ.mem_target a)]

/-- The comultiplication of the last factor. -/
noncomputable def comulLast (R A T : Type*) [CommSemiring R] [Semiring A] [WeakHopfAlgebra R A]
    [Semiring T] [Algebra R T] : T ⊗[R] A →ₗ[R] (T ⊗[R] A) ⊗[R] A :=
  (TensorProduct.assoc R T A A).symm.toLinearMap ∘ₗ comul.lTensor T

theorem integrate_comulLast (φ : A →ₗ[R] R) (f : T ⊗[R] A) :
    integrate (T ⊗[R] A) φ (comulLast R A T f) = (rightSlice φ ∘ₗ comul).lTensor T f := by
  have h : ∀ (t : T) (s : A ⊗[R] A), integrate (T ⊗[R] A) φ
      ((TensorProduct.assoc R T A A).symm (t ⊗ₜ s)) = t ⊗ₜ rightSlice φ s := by
    intro t s
    induction s with
    | zero => simp
    | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
    | tmul a b => simp [integrate_tmul, rightSlice_tmul]
  induction f with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul t a => exact h t _

theorem comulLast_mul (s t : T ⊗[R] A) :
    comulLast R A T (s * t) = comulLast R A T s * comulLast R A T t := by
  have h : ∀ (a b : T) (u v : A ⊗[R] A), (TensorProduct.assoc R T A A).symm ((a * b) ⊗ₜ (u * v)) =
      (TensorProduct.assoc R T A A).symm (a ⊗ₜ u) * (TensorProduct.assoc R T A A).symm (b ⊗ₜ v) :=
    fun a b u v => by
      rw [← Algebra.TensorProduct.tmul_mul_tmul]
      exact map_mul (Algebra.TensorProduct.assoc R R R T A A).symm _ _
  induction s with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy]
  | tmul a b =>
    induction t with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, hx, hy]
    | tmul c d =>
      rw [Algebra.TensorProduct.tmul_mul_tmul]
      simp only [comulLast, LinearMap.comp_apply, LinearMap.lTensor_tmul, comul_mul]
      exact h _ _ _ _

theorem comulLast_extend (D : A →ₗ[R] T) (a : A) :
    comulLast R A T (extend D a) = extend (extend D) a := by
  have h1 : ∀ t : A ⊗[R] A, comulLast R A T (D.rTensor A t) = (D.rTensor A).rTensor A
      ((TensorProduct.assoc R A A A).symm ((comul (R := R)).lTensor A t)) := by
    have h2 : ∀ (b : A) (s : A ⊗[R] A), (TensorProduct.assoc R T A A).symm (D b ⊗ₜ s) =
        (D.rTensor A).rTensor A ((TensorProduct.assoc R A A A).symm (b ⊗ₜ s)) := by
      intro b s
      induction s with
      | zero => simp
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]
      | tmul c d => simp
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b c => exact h2 b _
  have h3 : ∀ t : A ⊗[R] A, (extend D).rTensor A t =
      (D.rTensor A).rTensor A ((comul (R := R)).rTensor A t) := fun t => by
    rw [← LinearMap.rTensor_comp_apply]
    rfl
  rw [extend, LinearMap.comp_apply, h1, ← Coalgebra.coassoc_apply, LinearEquiv.symm_apply_apply,
    ← h3]
  rfl

/-- Integration over the last factor after its comultiplication. -/
theorem IsHaar.integrate_comulLast (hφ : IsHaar φ) (hD : ∀ a b, D (a * b) = D a * D b)
    (hf : f * extend D 1 = f) :
    integrate (T ⊗[R] A) φ (comulLast R A T f) = (integrate T φ f ⊗ₜ 1) * extend D 1 := by
  rw [WeakHopf.integrate_comulLast]
  have h1 : ∀ x : T ⊗[R] A, (rightSlice φ ∘ₗ comul).lTensor T (x * extend D 1) =
      (integrate T φ (x * extend D 1) ⊗ₜ 1) * extend D 1 := by
    intro x
    induction x with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, add_tmul, hx, hy]
    | tmul t a =>
      have h2 : integrate T φ ((t ⊗ₜ a) * extend D 1) =
          t * D (antipode R (rightSlice φ (comul a))) := by
        rw [← hφ.rightSlice_mul, extend, LinearMap.comp_apply]
        generalize comul (R := R) (1 : A) = s
        induction s with
        | zero => simp
        | add x y hx hy => simp only [mul_add, map_add, hx, hy]
        | tmul c d => simp [integrate_tmul, rightSlice_tmul]
      have h3 : (rightSlice φ ∘ₗ comul).lTensor T ((t ⊗ₜ a) * extend D 1) =
          (t ⊗ₜ rightSlice φ (comul a)) * extend D 1 := by
        have h4 : ∀ s : A ⊗[R] A, (rightSlice φ ∘ₗ comul).lTensor T
            ((t ⊗ₜ a) * D.rTensor A ((targetCounitalMap R A).lTensor A s)) =
            (t ⊗ₜ rightSlice φ (comul a)) *
              D.rTensor A ((targetCounitalMap R A).lTensor A s) := by
          intro s
          induction s with
          | zero => simp
          | add x y hx hy => simp only [mul_add, map_add, hx, hy]
          | tmul c d => simp [rightSlice_comul_mul φ a (LinearMap.mem_range_self _ d)]
        have h5 := h4 (comul 1)
        rw [comul_one_eq_lTensor] at h5
        exact h5
      have h6 : ∀ u : A, (t ⊗ₜ[R] u) * extend D 1 =
          (t ⊗ₜ 1) * D.rTensor A ((1 ⊗ₜ[R] u) * comul 1) := by
        intro u
        rw [extend, LinearMap.comp_apply]
        generalize comul (R := R) (1 : A) = s
        induction s with
        | zero => simp
        | add x y hx hy => simp only [mul_add, map_add, hx, hy]
        | tmul c d => simp
      rw [h2, h3, h6, one_tmul_mul_comul_one (hφ.mem_target a), rTensor_mul hD,
        ← mul_assoc, LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rfl
  have h2 := h1 f
  rwa [hf] at h2

/-- Integration over an added factor. -/
theorem IsHaar.integrate_tmul_one (hφ : IsHaar φ) (D : A →ₗ[R] T) (f : T) :
    integrate T φ ((f ⊗ₜ 1) * extend D 1) = f * D 1 := by
  rw [integrate_tmul_one_mul]
  have h : ∀ t : A ⊗[R] A, integrate T φ (D.rTensor A t) = D (rightSlice φ t) := by
    intro t
    induction t with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => simp [integrate_tmul, rightSlice_tmul]
  rw [extend, LinearMap.comp_apply, h, hφ.comul_one]

end ComplementaryLemmas.WeakHopf
