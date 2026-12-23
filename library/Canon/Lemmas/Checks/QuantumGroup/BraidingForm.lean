/-
A braiding of `Rep_q(G)` fixes its form on every pair of a weight and a simple root.
-/
import Canon.QuantumGroup.LusztigRepTensor
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples
import Canon.Lemmas.TensorCat.HomTensor

/-!
# The form of a braiding of `Rep_q(G)` on weights and simple roots

A braiding of `Rep_q(G)` that sends `v ⊗ w`, for `v` of degree `x` killed by the `E_j^(n)` and `w`
of degree `y`, to a multiple `p x y • w ⊗ v` with `p` bilinear commutes with `E_i` only if
`p x α_i = q ^ (d_i ⟨x, α_i^∨⟩)`, for every weight `x` of such a vector and every simple root
`α_i`.  For a semisimple group this follows from the case where `x` is a simple root too.  For
`GL₂` it does not: a symmetric form with the right value on the simple root can have a wrong value
on the determinant character, and then no morphism `X ⊗ Y ⟶ Y ⊗ X` has these values.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup RestrictedUq

namespace Checks.BraidingForm

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [Field k] {q : kˣ}

/-- The vector `v` of degree `x` is a highest weight vector: all divided powers `E_i^(n)` with
`n ≥ 1` kill it. -/
def IsHighest (X : LusztigRep G k q) (x : Λ) (v : X.V) : Prop :=
  v ∈ X.weight x ∧ ∀ (i : I) (n : ℕ), n ≠ 0 → X.ρ (E G.latticeDatum k q i n) v = 0

/-- The linear map `c : X ⊗ Y → Y ⊗ X` has the values `p x y • w ⊗ v` on the tensors `v ⊗ w` of a
highest weight vector `v` of degree `x` with a vector `w` of degree `y`. -/
def HasValues (p : Λ → Λ → kˣ) (X Y : LusztigRep G k q)
    (c : X.V ⊗[k] Y.V →ₗ[k] Y.V ⊗[k] X.V) : Prop :=
  ∀ (x y : Λ) (v : X.V) (w : Y.V), IsHighest X x v → w ∈ Y.weight y →
    c (v ⊗ₜ[k] w) = ((p x y : kˣ) : k) • w ⊗ₜ[k] v

/-- `E_i` acts on a pure tensor through `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem tensorRep_E_tmul (X Y : LusztigRep G k q) (i : I) (v : X.V) (w : Y.V) :
    tensorRep G.isFiniteType X.ρ Y.ρ (E G.latticeDatum k q i 1) (v ⊗ₜ[k] w) =
      X.ρ (E G.latticeDatum k q i 1) v ⊗ₜ[k] Y.ρ (K G.latticeDatum k q (G.latticeDatum.root i)) w +
        v ⊗ₜ[k] Y.ρ (E G.latticeDatum k q i 1) w := by
  rw [tensorRep_E, Finset.sum_range_succ, Finset.sum_range_one]
  simp [E_zero, add_comm]

/-- **A braiding fixes its form on a weight and a simple root.**  Let `p` be additive in its second
variable and let a morphism `c : X ⊗ Y ⟶ Y ⊗ X` of `Rep_q(G)` over a field have the values
`c (v ⊗ w) = p x y • w ⊗ v` on highest weight vectors `v`.  If `X` has a highest weight vector
`v ≠ 0` of degree `x` and `Y` has a vector `w` of some degree with `E_i w ≠ 0`, then
`p x α_i = q ^ (d_i ⟨x, α_i^∨⟩)`. -/
theorem apply_root_eq {p : Λ → Λ → kˣ} (hp : ∀ x y y', p x (y + y') = p x y * p x y')
    {X Y : LusztigRep G k q} (c : X ⊗ Y ⟶ Y ⊗ X) (hc : HasValues p X Y c.1) {i : I} {x y : Λ}
    {v : X.V} {w : Y.V} (hv : IsHighest X x v) (hv0 : v ≠ 0) (hw : w ∈ Y.weight y)
    (hEw : Y.ρ (E G.latticeDatum k q i 1) w ≠ 0) :
    p x (G.root i) = q ^ ((G.cartan.d i : ℤ) * G.coroot i x) := by
  have hE : Y.ρ (E G.latticeDatum k q i 1) w ∈ Y.weight (y + G.root i) := by
    simpa using Y.E_mem i 1 y w hw
  have key : ∀ f : X.V ⊗[k] Y.V →ₗ[k] Y.V ⊗[k] X.V, HasValues p X Y f →
      (∀ a, f ∘ₗ tensorRep G.isFiniteType X.ρ Y.ρ a = tensorRep G.isFiniteType Y.ρ X.ρ a ∘ₗ f) →
      p x (G.root i) = q ^ ((G.cartan.d i : ℤ) * G.coroot i x) := by
    intro f hf hfρ
    have h1 := LinearMap.congr_fun (hfρ (E G.latticeDatum k q i 1)) (v ⊗ₜ[k] w)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, tensorRep_E_tmul, hv.2 i 1 one_ne_zero,
      TensorProduct.zero_tmul, zero_add, hf x _ v _ hv hE, hf x y v w hv hw, map_smul,
      tensorRep_E_tmul, hv.2 i 1 one_ne_zero, TensorProduct.tmul_zero, add_zero,
      X.K_apply _ x v hv.1, TensorProduct.tmul_smul, smul_smul] at h1
    have h2 := smul_left_injective k (TensorCat.tmul_ne_zero_of_ne_zero hEw hv0) h1
    rw [hp, Units.val_mul] at h2
    refine (Units.ext (mul_left_cancel₀ (p x y).ne_zero h2)).trans ?_
    rw [G.latticeDatum_root, AddMonoidHom.smul_apply, smul_eq_mul]
  exact key c.1 hc c.2.1

/-- **For a semisimple group the values on the simple roots suffice.**  If every weight has a
nonzero multiple in the span of the simple roots, an integer-valued form `B` on the weights with
`B(α_j, α_i) = d (α_i · α_j)` for all simple roots has `B(x, α_i) = d d_i ⟨x, α_i^∨⟩` for every
weight `x`. -/
theorem apply_root_of_semisimple
    (hG : ∀ x : Λ, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ AddSubgroup.closure (Set.range G.root))
    (B : Λ →+ Λ →+ ℤ) (d : ℤ) (hB : ∀ i j, B (G.root j) (G.root i) = d * G.cartan.pairing i j)
    (x : Λ) (i : I) : B x (G.root i) = d * G.rootPairing i x := by
  have key : ∀ z ∈ AddSubgroup.closure (Set.range G.root),
      B z (G.root i) = d * G.rootPairing i z := fun z hz => by
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨j, rfl⟩ := hz
      rw [hB, G.rootPairing_root, CartanDatum.pairing]
    | zero => rw [map_zero, map_zero, AddMonoidHom.zero_apply, mul_zero]
    | add a b _ _ ha hb => rw [map_add, AddMonoidHom.add_apply, ha, hb, map_add, mul_add]
    | neg a _ ha => rw [map_neg, AddMonoidHom.neg_apply, ha, map_neg, mul_neg]
  obtain ⟨n, hn, hx⟩ := hG x
  have h := key _ hx
  rw [map_zsmul, AddMonoidHom.smul_apply, map_zsmul, smul_eq_mul, smul_eq_mul,
    mul_left_comm] at h
  exact mul_left_cancel₀ hn h

/-- **For `GL₂` the value on the simple root alone gives no braiding.**  The symmetric form
`B((a, b), (c, d)) = 2 a c` on the weights of `GL₂` has `B(α, α) = 2 = α · α` on the simple root
`α = (1, -1)`, and `B(x, α) = 2` for the determinant `x = (1, 1)`, which vanishes on the coroot.
Over every field, for `q² ≠ 1`, there are objects `X` and `Y` of `Rep_q(GL₂)`, the determinant
character and the vector representation, for which no morphism `X ⊗ Y ⟶ Y ⊗ X` has the values
`q ^ B(x, y) • w ⊗ v` on highest weight vectors `v`. -/
theorem exists_form_gl2 :
    ∃ B : ℤ × ℤ →+ ℤ × ℤ →+ ℤ, (∀ x y, B x y = B y x) ∧
      (∀ i j, B (ReductiveDatum.gl2.root j) (ReductiveDatum.gl2.root i) =
        ReductiveDatum.gl2.cartan.pairing i j) ∧
      (∀ i, ReductiveDatum.gl2.coroot i (1, 1) = 0 ∧ B (1, 1) (ReductiveDatum.gl2.root i) ≠ 0) ∧
      ∀ (k : Type u) [Field k] (q : kˣ), q ^ 2 ≠ 1 → ∃ X Y : LusztigRep ReductiveDatum.gl2 k q,
        ¬ ∃ c : X ⊗ Y ⟶ Y ⊗ X, HasValues (fun x y => q ^ B x y) X Y c.1 := by
  let B : ℤ × ℤ →+ ℤ × ℤ →+ ℤ :=
    (((2 : ℤ) • (AddMonoidHom.mul : ℤ →+ ℤ →+ ℤ)).comp (AddMonoidHom.fst ℤ ℤ)).compl₂
      (AddMonoidHom.fst ℤ ℤ)
  have hB : ∀ x y, B x y = 2 * (x.1 * y.1) := fun x y => rfl
  have hx : ∀ i, ReductiveDatum.gl2.coroot i (1, 1) = 0 := by decide
  have hx' : ∀ i, B (1, 1) (ReductiveDatum.gl2.root i) ≠ 0 := by decide
  refine ⟨B, fun x y => by rw [hB, hB, mul_comm x.1], by decide, fun i => ⟨hx i, hx' i⟩,
    fun k _ q hq => ?_⟩
  have hn : ReductiveDatum.gl2.coroot default (1, 0) = ((1 : ℕ) : ℤ) := by decide
  refine ⟨LusztigRep.ofCharacter ReductiveDatum.gl2 k q hx k,
    LusztigRep.weyl ReductiveDatum.gl2 k q (1, 0) 1 hn, fun ⟨c, hc⟩ => hq ?_⟩
  have h := apply_root_eq (i := 0) (x := (1, 1)) (v := (1 : k)) (w := Pi.single 1 (1 : k))
    (fun x y y' => by rw [map_add, zpow_add]) c hc ?_ (one_ne_zero (α := k))
    (ReductiveDatum.gl2.single_mem_weylDegree k (1, 0) 1 1 1) ?_
  · have h2 : B (1, 1) (ReductiveDatum.gl2.root 0) = 2 := by decide
    rw [h2, hx, mul_zero, zpow_zero] at h
    exact_mod_cast h
  · refine ⟨?_, fun i n hn => weightRep_E _ _ _ _ _ _ i hn _⟩
    change (1 : k) ∈ singleDegree k k ((1, 1) : ℤ × ℤ) (1, 1)
    rw [singleDegree_self]
    exact Submodule.mem_top
  · intro h0
    have h1 := congrFun h0 0
    change ReductiveDatum.gl2.weylRep k q (1, 0) 1 hn (E _ k q 0 1) (Pi.single 1 1) 0 = 0 at h1
    rw [ReductiveDatum.weylRep_E_single] at h1
    simp at h1

end Checks.BraidingForm
