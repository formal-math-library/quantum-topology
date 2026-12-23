import Canon.Lemmas.ComplementaryLemmas.Clifford.Normalizer
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Vectors in a Clifford algebra after extension of scalars

Let `q` be a quadratic form on a space `V` over a commutative algebra `L` over a field `F`, and `T`
a commutative `F`-algebra. In `C(q) ⊗ T` the vectors `V ⊗ T` are stable under the central subring
`L ⊗ T`, which contains their squares. Homomorphisms `T → S` preserve the elements that normalise
the vectors.
-/

open CliffordAlgebra QuadraticMap TensorProduct

noncomputable section

namespace ComplementaryLemmas.Clifford

variable {F L V : Type*} [Field F] [CommRing L] [Algebra F L] [AddCommGroup V] [Module F V]
  [Module L V] [IsScalarTower F L V] (q : QuadraticForm L V) (T : Type*) [CommRing T] [Algebra F T]

variable (F) in
/-- The vectors `V ⊗ T` in `C(q) ⊗ T`. -/
def tensorVectors : Submodule F (CliffordAlgebra q ⊗[F] T) :=
  LinearMap.range (((ι q).restrictScalars F).rTensor T)

variable (F) in
/-- The map `L ⊗ T → C(q) ⊗ T`. -/
def tensorScalars : L ⊗[F] T →ₐ[F] CliffordAlgebra q ⊗[F] T :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom F L _) (AlgHom.id F T)

variable {q T}

/-- `L ⊗ T` is central in `C(q) ⊗ T`. -/
theorem tensorScalars_mul (z : L ⊗[F] T) (x : CliffordAlgebra q ⊗[F] T) :
    tensorScalars F q T z * x = x * tensorScalars F q T z := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul, mul_zero]
  | tmul l t =>
    induction x using TensorProduct.induction_on with
    | zero => rw [mul_zero, zero_mul]
    | tmul c s =>
      simp [tensorScalars, Algebra.commutes, mul_comm]
    | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | add z w hz hw => rw [map_add, add_mul, mul_add, hz, hw]

/-- The vectors are stable under `L ⊗ T`. -/
theorem tensorScalars_mul_mem (z : L ⊗[F] T) {x : CliffordAlgebra q ⊗[F] T}
    (hx : x ∈ tensorVectors F q T) : tensorScalars F q T z * x ∈ tensorVectors F q T := by
  obtain ⟨y, rfl⟩ := hx
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul]; exact zero_mem _
  | tmul l t =>
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, mul_zero]; exact zero_mem _
    | tmul v s =>
      refine ⟨(l • v) ⊗ₜ (t * s), ?_⟩
      simp [tensorScalars, Algebra.smul_def]
    | add x y hx hy => rw [map_add, mul_add]; exact add_mem hx hy
  | add z w hz hw => rw [map_add, add_mul]; exact add_mem hz hw

/-- The anticommutator of two vectors lies in `L ⊗ T`. -/
theorem mul_add_mul_mem {x y : CliffordAlgebra q ⊗[F] T} (hx : x ∈ tensorVectors F q T)
    (hy : y ∈ tensorVectors F q T) : x * y + y * x ∈ (tensorScalars F q T).range := by
  obtain ⟨x, rfl⟩ := hx
  obtain ⟨y, rfl⟩ := hy
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul, mul_zero, add_zero]; exact zero_mem _
  | tmul v s =>
    induction y using TensorProduct.induction_on with
    | zero => rw [map_zero, zero_mul, mul_zero, add_zero]; exact zero_mem _
    | tmul w t =>
      refine ⟨polar q v w ⊗ₜ (s * t), ?_⟩
      simp [tensorScalars, ← ι_mul_ι_add_swap, add_tmul, mul_comm t s]
    | add y z hy hz =>
      rw [map_add, mul_add, add_mul, add_add_add_comm]
      exact add_mem hy hz
  | add x z hx hz =>
    rw [map_add, mul_add, add_mul, add_add_add_comm]
    exact add_mem hx hz

/-- The square of a vector lies in `L ⊗ T`. -/
theorem mul_self_mem {x : CliffordAlgebra q ⊗[F] T} (hx : x ∈ tensorVectors F q T) :
    x * x ∈ (tensorScalars F q T).range := by
  obtain ⟨y, rfl⟩ := hx
  induction y using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_mul]; exact zero_mem _
  | tmul v s =>
    refine ⟨q v ⊗ₜ (s * s), ?_⟩
    simp [tensorScalars]
  | add x y hx hy =>
    have h : ∀ a b : CliffordAlgebra q ⊗[F] T,
        (a + b) * (a + b) = a * a + b * b + (a * b + b * a) := fun a b => by noncomm_ring
    rw [map_add, h]
    exact add_mem (add_mem hx hy) (mul_add_mul_mem ⟨x, rfl⟩ ⟨y, rfl⟩)

/-- For vectors `u`, `w` and `a`, `b` in `L ⊗ T`: if `a + u w b` is a unit whose inverse has the
same form, then it normalises the vectors. -/
theorem normalizes_tensorVectors {u w : CliffordAlgebra q ⊗[F] T} (hu : u ∈ tensorVectors F q T)
    (hw : w ∈ tensorVectors F q T) {a b c d : L ⊗[F] T}
    (h : (tensorScalars F q T a + u * w * tensorScalars F q T b) *
      (tensorScalars F q T c + u * w * tensorScalars F q T d) = 1)
    (h' : (tensorScalars F q T c + u * w * tensorScalars F q T d) *
      (tensorScalars F q T a + u * w * tensorScalars F q T b) = 1) :
    Normalizes (tensorVectors F q T : Set (CliffordAlgebra q ⊗[F] T))
      (tensorScalars F q T a + u * w * tensorScalars F q T b) :=
  normalizes_add_mul (V := (tensorVectors F q T).toAddSubgroup)
    (Z := (tensorScalars F q T).toRingHom.range)
    (by rintro _ ⟨z, rfl⟩ x; exact tensorScalars_mul z x)
    (by rintro _ ⟨z, rfl⟩ x hx; exact tensorScalars_mul_mem z hx)
    (fun v hv => mul_self_mem hv) hu hw ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩ ⟨d, rfl⟩ h h'

/-- A homomorphism `T → S` maps vectors to vectors. -/
theorem map_mem_tensorVectors {S : Type*} [CommRing S] [Algebra F S] (f : T →ₐ[F] S)
    {x : CliffordAlgebra q ⊗[F] T} (hx : x ∈ tensorVectors F q T) :
    Algebra.TensorProduct.map (AlgHom.id F (CliffordAlgebra q)) f x ∈ tensorVectors F q S := by
  obtain ⟨y, rfl⟩ := hx
  refine ⟨f.toLinearMap.lTensor V y, ?_⟩
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul v t => simp
  | add y z hy hz => simp only [map_add, hy, hz]

/-- A homomorphism `T → S` preserves the elements that normalise the vectors. -/
theorem Normalizes.map {S : Type*} [CommRing S] [Algebra F S] (f : T →ₐ[F] S)
    {x : CliffordAlgebra q ⊗[F] T}
    (hx : Normalizes (tensorVectors F q T : Set (CliffordAlgebra q ⊗[F] T)) x) :
    Normalizes (tensorVectors F q S : Set (CliffordAlgebra q ⊗[F] S))
      (Algebra.TensorProduct.map (AlgHom.id F (CliffordAlgebra q)) f x) := by
  set φ := Algebra.TensorProduct.map (AlgHom.id F (CliffordAlgebra q)) f
  have hc : ∀ (s : S) (y : CliffordAlgebra q ⊗[F] S), (1 ⊗ₜ s) * y = y * 1 ⊗ₜ s := fun s y => by
    simpa [tensorScalars] using tensorScalars_mul (1 ⊗ₜ s) y
  have hm : ∀ s : S, ∀ y ∈ tensorVectors F q S, y * 1 ⊗ₜ s ∈ tensorVectors F q S := fun s y hy => by
    rw [← hc]
    simpa [tensorScalars] using tensorScalars_mul_mem (1 ⊗ₜ s) hy
  have key : ∀ (r : CliffordAlgebra q ⊗[F] T → CliffordAlgebra q ⊗[F] T → Prop)
      (r' : CliffordAlgebra q ⊗[F] S → CliffordAlgebra q ⊗[F] S → Prop), r' 0 0 →
      (∀ a b c d, r' a b → r' c d → r' (a + c) (b + d)) →
      (∀ a b s, r a b → r' (φ a * 1 ⊗ₜ s) (φ b * 1 ⊗ₜ s)) →
      (∀ a ∈ tensorVectors F q T, ∃ b ∈ tensorVectors F q T, r a b) →
      ∀ a ∈ tensorVectors F q S, ∃ b ∈ tensorVectors F q S, r' a b := by
    rintro r r' h0 hadd hr h _ ⟨y, rfl⟩
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, zero_mem _, by rwa [map_zero]⟩
    | tmul v s =>
      obtain ⟨w, hw, hvw⟩ := h (ι q v ⊗ₜ 1) ⟨v ⊗ₜ 1, by simp⟩
      refine ⟨φ w * 1 ⊗ₜ s, hm s _ (map_mem_tensorVectors f hw), ?_⟩
      convert hr _ _ s hvw using 1
      simp [φ]
    | add y z hy hz =>
      obtain ⟨w, hw, h⟩ := hy
      obtain ⟨w', hw', h'⟩ := hz
      exact ⟨w + w', add_mem hw hw', by rw [map_add]; exact hadd _ _ _ _ h h'⟩
  exact ⟨key (fun v w => x * v = w * x) (fun v w => φ x * v = w * φ x) (by rw [mul_zero, zero_mul])
      (fun _ _ _ _ h h' => by rw [mul_add, h, h', add_mul])
      (fun _ _ s h => by rw [← mul_assoc, ← map_mul, h, map_mul, mul_assoc, mul_assoc, hc]) hx.1,
    key (fun w v => x * v = w * x) (fun w v => φ x * v = w * φ x) (by rw [mul_zero, zero_mul])
      (fun _ _ _ _ h h' => by rw [mul_add, h, h', add_mul])
      (fun _ _ s h => by rw [← mul_assoc, ← map_mul, h, map_mul, mul_assoc, mul_assoc, hc]) hx.2⟩

end ComplementaryLemmas.Clifford
