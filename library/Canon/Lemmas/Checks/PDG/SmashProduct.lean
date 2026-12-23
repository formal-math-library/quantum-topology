/-
The smash product of a p-DG algebra with the Hopf algebra of p-complexes.
-/
import Canon.Algebra.PDG.Module
import Canon.Lemmas.Checks.PDG.HopfAlgebra
import Canon.Lemmas.PDG.TensorDerivation
import Canon.Lemmas.PDG.TensorFiltration

/-!
# The smash product of a p-DG algebra

For a p-DG algebra `A` the smash product `A_∂` is the space `A ⊗ H`, `H = k[∂]/(∂ᵖ)`, with the
product in which `A` and `H` are subalgebras, `(a ⊗ 1) (1 ⊗ h) = a ⊗ h` and
`(1 ⊗ ∂) (a ⊗ 1) = (a ⊗ 1) (1 ⊗ ∂) + ∂ a ⊗ 1`.
-/

noncomputable section

open TensorProduct PDG

namespace Checks.PComplexHopf

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ}

/-- The map `a ⊗ h ↦ α a ρ h` of two maps of algebras. -/
def joint {B T : Type*} [Ring B] [Algebra k B] [Ring T] [Algebra k T] (α : B →ₐ[k] T)
    (ρ : H k p →ₐ[k] T) : B ⊗[k] H k p →ₗ[k] T :=
  (LinearMap.mul' k T).comp (TensorProduct.map α.toLinearMap ρ.toLinearMap)

/-- The value on pure tensors. -/
theorem joint_tmul {B T : Type*} [Ring B] [Algebra k B] [Ring T] [Algebra k T] (α : B →ₐ[k] T)
    (ρ : H k p →ₐ[k] T) (a : B) (h : H k p) : joint α ρ (a ⊗ₜ h) = α a * ρ h :=
  rfl

/-- The smash product `A_∂` of a p-DG algebra `A` with `H`, as a space `A ⊗ H`. -/
def Smash (A : Alg k p δ) : Type u := A.carrier ⊗[k] H k p

namespace Smash

variable (A : Alg k p δ)

instance : AddCommGroup (Smash A) := inferInstanceAs (AddCommGroup (A.carrier ⊗[k] H k p))

instance : Module k (Smash A) := inferInstanceAs (Module k (A.carrier ⊗[k] H k p))

variable {A}

/-- The element `a ⊗ h`. -/
def mk (a : A.carrier) (h : H k p) : Smash A := a ⊗ₜ[k] h

/-- The differential kills the unit of a p-DG algebra. -/
theorem d_one : A.d 1 = 0 := by simpa using A.isPDGAlgebra.leibniz 1 1

variable (A)

/-- The action of `A` on `A ⊗ H`. -/
def left : A.carrier →ₐ[k] Module.End k (A.carrier ⊗[k] H k p) :=
  (Module.End.rTensorAlgHom k A.carrier (H k p)).comp (Algebra.lmul k A.carrier)

variable [Fact p.Prime] [CharP k p]

/-- The action of `H` on `A ⊗ H`, in which `∂ (a ⊗ h) = ∂ a ⊗ h + a ⊗ ∂ h`. -/
def diag : H k p →ₐ[k] Module.End k (A.carrier ⊗[k] H k p) :=
  lift (TensorProduct.map A.d LinearMap.id +
      TensorProduct.map LinearMap.id (LinearMap.mulLeft k (del k p)))
    (PComplex.tensorDerivation_pow Fact.out (CharP.cast_eq_zero k p) A.isPDGAlgebra.pow_eq_zero
      (by rw [LinearMap.pow_mulLeft, del_pow_self]; exact LinearMap.ext fun x => zero_mul x))

/-- The differential on `A ⊗ H`. -/
theorem diag_del (a : A.carrier) (h : H k p) :
    diag A (del k p) (a ⊗ₜ h) = A.d a ⊗ₜ h + a ⊗ₜ (del k p * h) := by
  rw [diag, lift_del]
  rfl

/-- The algebra `H` acts on the unit as on itself. -/
theorem diag_one (h : H k p) : diag A h (1 ⊗ₜ 1) = 1 ⊗ₜ h := by
  induction h using induction_on with
  | hpow i =>
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, diag_del, d_one, zero_tmul, zero_add]
  | hadd x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, tmul_add]
  | hsmul c x hx => rw [map_smul, LinearMap.smul_apply, hx, tmul_smul]

variable {A}

/-- Maps of `A` and `H` to an algebra in which `∂` commutes with `a` up to `∂ a` carry the product
of the smash product to that of the algebra. -/
theorem joint_mul {T : Type*} [Ring T] [Algebra k T] {α : A.carrier →ₐ[k] T} {ρ : H k p →ₐ[k] T}
    (h : ∀ a, ρ (del k p) * α a = α (A.d a) + α a * ρ (del k p)) (x y : A.carrier ⊗[k] H k p) :
    joint α ρ (joint (left A) (diag A) x y) = joint α ρ x * joint α ρ y := by
  have h₁ : ∀ y, joint α ρ (diag A (del k p) y) = ρ (del k p) * joint α ρ y := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, mul_add, hs, ht]
    | tmul b g =>
      rw [diag_del, map_add, joint_tmul, joint_tmul, joint_tmul, map_mul, ← mul_assoc, ← mul_assoc,
        h, add_mul]
  have h₂ : ∀ g y, joint α ρ (diag A g y) = ρ g * joint α ρ y := fun g => by
    induction g using induction_on with
    | hpow i =>
      induction i with
      | zero => simp
      | succ i ih =>
        intro y
        rw [pow_succ', map_mul, map_mul, Module.End.mul_apply, h₁, ih, mul_assoc]
    | hadd x y hx hy =>
      intro t
      rw [map_add, map_add, LinearMap.add_apply, map_add, hx, hy, add_mul]
    | hsmul c x hx =>
      intro t
      rw [map_smul, map_smul, LinearMap.smul_apply, map_smul, hx, smul_mul_assoc]
  have h₃ : ∀ a y, joint α ρ (left A a y) = α a * joint α ρ y := fun a y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, mul_add, hs, ht]
    | tmul b g =>
      change joint α ρ ((a * b) ⊗ₜ g) = _
      rw [joint_tmul, joint_tmul, map_mul, mul_assoc]
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => rw [map_add, LinearMap.add_apply, map_add, hs, ht, map_add, add_mul]
  | tmul a g => rw [joint_tmul, Module.End.mul_apply, h₃, h₂, joint_tmul, mul_assoc]

/-- On `A ⊗ H` the differential commutes with `a` up to `∂ a`. -/
theorem diag_left (a : A.carrier) :
    diag A (del k p) * left A a = left A (A.d a) + left A a * diag A (del k p) :=
  TensorProduct.ext' fun b g => by
    change diag A (del k p) ((a * b) ⊗ₜ g) = (A.d a * b) ⊗ₜ g + left A a (diag A (del k p) (b ⊗ₜ g))
    rw [diag_del, diag_del, map_add, A.isPDGAlgebra.leibniz, add_tmul, add_assoc]
    rfl

/-- The ring `A_∂`. -/
instance : Ring (Smash A) :=
  { (inferInstance : AddCommGroup (Smash A)) with
    mul := fun x y => joint (left A) (diag A) x y
    one := mk 1 1
    left_distrib := fun x y z => map_add (joint (left A) (diag A) x) y z
    right_distrib := fun x y z =>
      congrArg (fun f : Module.End k (A.carrier ⊗[k] H k p) => f z)
        (map_add (joint (left A) (diag A)) x y)
    zero_mul := fun x =>
      congrArg (fun f : Module.End k (A.carrier ⊗[k] H k p) => f x)
        (map_zero (joint (left A) (diag A)))
    mul_zero := fun x => map_zero (joint (left A) (diag A) x)
    mul_assoc := fun x y z =>
      congrArg (fun f : Module.End k (A.carrier ⊗[k] H k p) => f z) (joint_mul diag_left x y)
    one_mul := fun x => by
      change joint (left A) (diag A) (1 ⊗ₜ 1) x = x
      rw [joint_tmul, map_one, map_one, one_mul]
      rfl
    mul_one := fun (x : A.carrier ⊗[k] H k p) => by
      change joint (left A) (diag A) x (1 ⊗ₜ 1) = x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add s t hs ht => rw [map_add, LinearMap.add_apply, hs, ht]
      | tmul a g =>
        rw [joint_tmul, Module.End.mul_apply, diag_one]
        change (a * 1) ⊗ₜ g = _
        rw [mul_one] }

/-- The product of `A_∂`. -/
theorem mul_def (x y : Smash A) : x * y = joint (left A) (diag A) x y :=
  rfl

instance : Algebra k (Smash A) :=
  Algebra.ofModule
    (fun r x y => by
      rw [mul_def, mul_def]
      exact congrArg (fun f : Module.End k (A.carrier ⊗[k] H k p) => f y)
        (map_smul (joint (left A) (diag A)) r x))
    fun r x y => map_smul (joint (left A) (diag A) x) r y

/-- **The rules of the smash product**: `A` and `H` are subalgebras, `a ⊗ h` is the product of `a`
and `h`, and `∂` commutes with `a` up to `∂ a`. -/
theorem rules :
    (1 : Smash A) = mk 1 1 ∧
    (∀ a b : A.carrier, mk a 1 * mk b 1 = mk (a * b) 1) ∧
    (∀ g h : H k p, (mk 1 g * mk 1 h : Smash A) = mk 1 (g * h)) ∧
    (∀ (a : A.carrier) (h : H k p), mk a 1 * mk 1 h = mk a h) ∧
    ∀ a : A.carrier, mk 1 (del k p) * mk a 1 = mk a 1 * mk 1 (del k p) + mk (A.d a) 1 := by
  refine ⟨rfl, fun a b => ?_, fun g h => ?_, fun a h => ?_, fun a => ?_⟩
  · change joint (left A) (diag A) (a ⊗ₜ 1) (b ⊗ₜ 1) = _
    rw [joint_tmul, map_one, mul_one]
    rfl
  · change joint (left A) (diag A) (1 ⊗ₜ g) (1 ⊗ₜ h) = _
    rw [joint_tmul, map_one, one_mul, ← diag_one, ← Module.End.mul_apply, ← map_mul, diag_one]
    rfl
  · change joint (left A) (diag A) (a ⊗ₜ 1) (1 ⊗ₜ h) = _
    rw [joint_tmul, map_one, mul_one]
    change (a * 1) ⊗ₜ h = _
    rw [mul_one]
    rfl
  · change joint (left A) (diag A) (1 ⊗ₜ del k p) (a ⊗ₜ 1) =
      joint (left A) (diag A) (a ⊗ₜ 1) (1 ⊗ₜ del k p) + A.d a ⊗ₜ 1
    rw [joint_tmul, joint_tmul, map_one, map_one, one_mul, mul_one, diag_del, mul_one, add_comm]
    change _ = (a * 1) ⊗ₜ _ + _
    rw [mul_one]
    rfl

/-- The inclusion `a ↦ a ⊗ 1` of `A`. -/
def ofAlg : A.carrier →ₐ[k] Smash A :=
  AlgHom.ofLinearMap ((TensorProduct.mk k A.carrier (H k p)).flip 1) rfl
    fun a b => (rules.2.1 a b).symm

/-- The inclusion `h ↦ 1 ⊗ h` of `H`. -/
def ofHopf : H k p →ₐ[k] Smash A :=
  AlgHom.ofLinearMap (TensorProduct.mk k A.carrier (H k p) 1) rfl
    fun g h => (rules.2.2.1 g h).symm

/-- An element `a ⊗ ∂ⁱ` as a product. -/
theorem mk_pow (a : A.carrier) (i : ℕ) :
    (mk a (del k p ^ i) : Smash A) = ofAlg a * ofHopf (del k p) ^ i := by
  rw [← map_pow]
  exact (rules.2.2.2.1 a _).symm

/-- A property of the elements of `A_∂` holds once it holds for the `a ⊗ ∂ⁱ` and is stable under
sums. -/
theorem induction_on {P : Smash A → Prop} (x : Smash A) (hmk : ∀ a (i : ℕ), P (mk a (del k p ^ i)))
    (hadd : ∀ x y, P x → P y → P (x + y)) : P x := by
  refine TensorProduct.induction_on (motive := P) x ?_ (fun a h => ?_) hadd
  · have := hmk 0 0
    rwa [mk, zero_tmul] at this
  · induction h using PComplexHopf.induction_on generalizing a with
    | hpow i => exact hmk a i
    | hadd g h hg hh => rw [tmul_add]; exact hadd _ _ (hg a) (hh a)
    | hsmul c h hh => rw [← smul_tmul]; exact hh (c • a)

variable (A) in
/-- The piece of degree `n` of `A_∂`, spanned by the `a ⊗ h` whose degrees add up to `n`. -/
def grading (n : ℤ) : Submodule k (Smash A) :=
  Submodule.tensorGrading A.grading (piece k p δ) n

/-- `A_∂` is the direct sum of its pieces. -/
theorem isInternal_grading : DirectSum.IsInternal (grading A) :=
  PComplex.isInternal_tensorGrading A.grading A.isPDGAlgebra.isInternal (isInternal_piece δ)

/-- The element `a ⊗ ∂ⁱ` has the degree of `a` plus `i δ`. -/
theorem mk_pow_mem {n : ℤ} {a : A.carrier} (ha : a ∈ A.grading n) (i : ℕ) :
    mk a (del k p ^ i) ∈ grading A (n + i * δ) :=
  Submodule.tmul_mem_tensorGrading ha (del_pow_mem δ i)

/-- The piece of degree `n` is spanned by the `a ⊗ ∂ⁱ` of degree `n`. -/
theorem grading_le {n : ℤ} {W : Submodule k (Smash A)}
    (h : ∀ l, ∀ a ∈ A.grading l, ∀ i : ℕ, l + i * δ = n → mk a (del k p ^ i) ∈ W) :
    grading A n ≤ W := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨l, b, hlb, a, ha, x, hx, rfl⟩
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl, rfl⟩ := hx
    exact h l a ha i hlb
  | zero => rw [tmul_zero]; exact W.zero_mem
  | add x y _ _ hx hy => rw [tmul_add]; exact W.add_mem hx hy
  | smul c x _ hx => rw [tmul_smul]; exact W.smul_mem c hx

/-- Degrees add up in `A_∂`. -/
theorem mul_mem_grading {m n : ℤ} {x y : Smash A} (hx : x ∈ grading A m) (hy : y ∈ grading A n) :
    x * y ∈ grading A (m + n) := by
  have hd : ∀ (i : ℕ) {n : ℤ} {y : Smash A}, y ∈ grading A n →
      ofHopf (del k p) ^ i * y ∈ grading A (n + i * δ) := fun i n y hy => by
    induction i with
    | zero => simpa using hy
    | succ i ih =>
      rw [pow_succ', mul_assoc, Nat.cast_succ, add_one_mul, ← add_assoc]
      revert ih
      generalize ofHopf (del k p) ^ i * y = z
      generalize n + i * δ = l
      refine fun hz => grading_le (W := (grading A (l + δ)).comap
        (LinearMap.mulLeft k (ofHopf (del k p)))) (fun j a ha i hi => ?_) hz
      change ofHopf (del k p) * mk a (del k p ^ i) ∈ grading A (l + δ)
      rw [mk_pow, ← mul_assoc]
      have hr : ofHopf (del k p) * ofAlg a = ofAlg a * ofHopf (del k p) + ofAlg (A.d a) :=
        rules.2.2.2.2 a
      rw [hr, add_mul, mul_assoc, ← pow_succ', ← mk_pow, ← mk_pow]
      refine add_mem ?_ ?_
      · have := mk_pow_mem ha (i + 1)
        rwa [Nat.cast_succ, add_one_mul, ← add_assoc, hi] at this
      · have := mk_pow_mem (A.isPDGAlgebra.map_mem _ _ ha) i
        rwa [add_right_comm, hi] at this
  refine grading_le (W := (grading A (m + n)).comap (LinearMap.mulRight k y))
    (fun l a ha i hi => ?_) hx
  change mk a (del k p ^ i) * y ∈ grading A (m + n)
  rw [mk_pow, mul_assoc]
  have hz := hd i hy
  revert hz
  generalize ofHopf (del k p) ^ i * y = z
  intro hz
  refine grading_le (W := (grading A (m + n)).comap (LinearMap.mulLeft k (ofAlg a)))
    (fun j b hb s hs => ?_) hz
  change ofAlg a * mk b (del k p ^ s) ∈ grading A (m + n)
  rw [mk_pow, ← mul_assoc, ← map_mul, ← mk_pow]
  have := mk_pow_mem (A.isPDGAlgebra.graded.mul_mem ha hb) s
  rwa [add_assoc, hs, add_left_comm, hi, add_comm] at this

end Smash

end Checks.PComplexHopf
