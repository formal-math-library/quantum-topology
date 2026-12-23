/-
Tests for the cluster variables of the quiver of the once punctured disc.
-/
import Canon.Cluster.CoordinateSequence.Sanity
import Canon.Lemmas.QuantumGroup.ClusterRealisation.DiscPathForm
import Canon.Lemmas.QuantumTorus.NotUnit
import Canon.FurtherTheorems.SchraderShapiro

/-!
# Tests: the cluster variables of the `D_n`-quiver

The initial variables, the four variables of `D_1` after a mutation, one of which is no Laurent
polynomial, and the variable of `D_2` that is the sum along a path.
-/

namespace FurtherTheorems.SchraderShapiro.Sanity

open Cluster QuantumGroup.ClusterRealisation Skein

variable {k : Type*} [Field k] (v : kˣ) {n : ℕ}

/-- The variables of the initial cluster are the generators of `D_n`. -/
theorem clusterVariable_nil (a : DiscVertex n) :
    clusterVariable v [] a = DiscTorus.monomial v (Pi.single a 1) /ₒ 1 := rfl

/-- In every cluster a mutation inverts the variable of its own vertex. -/
theorem clusterVariable_append_self (ks : List (DiscVertex n)) (b : DiscVertex n) :
    clusterVariable v (ks ++ [b]) b = (clusterVariable v ks b)⁻¹ := by
  rw [clusterVariable, CoordinateSequence.Sanity.coordinatesAlong_append]
  exact CoordinateSequence.Sanity.coordinatesAlong_self _ _ _ _

/-- Two mutations at one unfrozen vertex, whose row of the doubled matrix is even, give back the
initial cluster. -/
theorem clusterVariable_twice (b : DiscVertex n) (hb : ∀ a, Even (discMatrix n a b)) :
    clusterVariable v [b, b] = clusterVariable v [] := by
  have hq : ∀ x : QuantumTorus.FractionField k v (quiverForm (discMatrix n)),
      Commute (algebraMap k _ ((v ^ 2 : kˣ) : k)) x := Algebra.commutes _
  refine CoordinateSequence.Sanity.coordinatesAlong_twice hq
    (fun x y => (discMatrix n y x : ℚ) / 2) (clusterVariable v []) b (fun a => ?_) fun a => ?_
  · obtain ⟨e, he⟩ := hb a
    exact ⟨e, by rw [he]; push_cast; ring⟩
  · obtain ⟨e, he⟩ : ∃ e : ℤ, ⌊(discMatrix n a b : ℚ) / 2⌋ = e := ⟨_, rfl⟩
    rw [he]
    refine List.prod_ne_zero fun h => ?_
    obtain ⟨m, hm, h0⟩ := List.mem_map.1 h
    have he0 : e ≠ 0 := fun h0 => by simp [h0] at hm
    refine zpow_ne_zero _ ?_ h0
    obtain ⟨c, hc, hX⟩ : ∃ c : DiscVertex n → ℤ, c ≠ 0 ∧ clusterVariable v [] b ^ (-e.sign) =
        QuantumTorus.toFractionField v _ (DiscTorus.monomial v c) := by
      have hb0 : (Pi.single b 1 : DiscVertex n → ℤ) ≠ 0 := by simp
      rcases lt_or_gt_of_ne he0 with h | h
      · exact ⟨_, hb0, by rw [Int.sign_eq_neg_one_of_neg h, neg_neg, zpow_one]; rfl⟩
      · refine ⟨_, neg_ne_zero.2 hb0, ?_⟩
        have h' := form_discMatrix_swap (Pi.single b 1) (Pi.single b 1)
        have := QuantumTorus.FractionField.inv_toFractionField_e (R := k) (q := v)
          (ω := quiverForm (discMatrix n)) (Pi.single b 1)
        rw [show quiverForm (discMatrix n) (Pi.single b 1) (Pi.single b 1) = 0 by omega,
          zpow_zero, Units.val_one, one_smul] at this
        rw [Int.sign_eq_one_of_pos h, zpow_neg_one]
        exact this
    have := QuantumTorus.toFractionField_ne_zero (q := v) (ω := quiverForm (discMatrix n))
      (QuantumTorus.one_add_smul_e_ne_zero (((v ^ 2 : kˣ) : k) ^ (2 * m - 1)) hc)
    rw [map_add, map_one, map_smul, Algebra.smul_def, map_pow] at this
    rwa [hX]

/-- After a mutation at an unfrozen vertex the variables are those of the quantum torus of the
mutated quiver: `X a X c = q ^ (2 ε c a) X c X a` for its exchange matrix `ε`. -/
theorem clusterVariable_mul (hv : ∀ m : ℕ, 0 < m → (v : k) ^ m ≠ 1) (b : DiscVertex n)
    (hb : ∀ a, Even (discMatrix n a b)) (a c : DiscVertex n) :
    ∃ m : ℤ, (m : ℚ) = 2 * mutatedExchange (fun x y => (discMatrix n y x : ℚ) / 2) [b] c a ∧
      clusterVariable v [b] a * clusterVariable v [b] c =
        ((v ^ (2 * m) : kˣ) : k) • (clusterVariable v [b] c * clusterVariable v [b] a) := by
  refine CoordinateSequence.Sanity.coordinatesAlong_quantumTorus
    (fun m hm => by rw [← pow_mul]; exact hv _ (by omega)) form_discMatrix_swap
    (fun x y => (discMatrix n y x : ℚ) / 2) (fun x y => ?_) b (fun a => ?_) a c
  · rw [show quiverForm (discMatrix n) = TorusModel.form (discMatrix n) from rfl,
      TorusModel.form_single]
    ring
  · obtain ⟨e, he⟩ := hb a
    exact ⟨e, by rw [he]; push_cast; ring⟩

/-- The variables of `D_1`, whose quiver is the four-cycle through `V_(1, -1)`, `V_(1, 0)`,
`V_(1, 1)` and `Λ_(1, 0)`, after the mutation at `V_(1, 0)`: for `X = V_(1, 0)` the other variables
are multiplied by `1 + q X`, `(1 + q X⁻¹)⁻¹` and `1`. -/
theorem clusterVariable_one :
    clusterVariable v [pathVertex (n := 1) false 0 1] (pathVertex false 0 0) =
        clusterVariable v [] (pathVertex false 0 0) *
          (1 + ((v ^ 2 : kˣ) : k) • clusterVariable v [] (pathVertex false 0 1)) ∧
      clusterVariable v [pathVertex (n := 1) false 0 1] (pathVertex false 0 2) =
        clusterVariable v [] (pathVertex false 0 2) *
          (1 + ((v ^ 2 : kˣ) : k) • (clusterVariable v [] (pathVertex false 0 1))⁻¹)⁻¹ ∧
      clusterVariable v [pathVertex (n := 1) false 0 1] (pathVertex true 0 1) =
        clusterVariable v [] (pathVertex true 0 1) := by
  have h : (discMatrix 1 (pathVertex false 0 0) (pathVertex false 0 1) : ℚ) / 2 = -1 ∧
      (discMatrix 1 (pathVertex false 0 2) (pathVertex false 0 1) : ℚ) / 2 = 1 ∧
      (discMatrix 1 (pathVertex true 0 1) (pathVertex false 0 1) : ℚ) / 2 = 0 := by decide +kernel
  have hne : (pathVertex false 0 0 : DiscVertex 1) ≠ pathVertex false 0 1 ∧
      (pathVertex false 0 2 : DiscVertex 1) ≠ pathVertex false 0 1 ∧
      (pathVertex true 0 1 : DiscVertex 1) ≠ pathVertex false 0 1 := by decide +kernel
  have hf : ⌊(-1 : ℚ)⌋ = -1 := by norm_num
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [clusterVariable, coordinatesAlong, IsQuantumXVariety.mutationFactor, hf, h, hne,
      Algebra.smul_def]

/-- After the mutation of `D_1` at `Λ_(1, 0)`, for `X = Λ_(1, 0)`, the variable at `Λ_(1, -1)` is
multiplied by `1 + q X` and that at `Λ_(1, 1)` by `(1 + q X⁻¹)⁻¹`. -/
theorem clusterVariable_one_right :
    clusterVariable v [pathVertex (n := 1) true 0 1] (pathVertex true 0 0) =
        clusterVariable v [] (pathVertex true 0 0) *
          (1 + ((v ^ 2 : kˣ) : k) • clusterVariable v [] (pathVertex true 0 1)) ∧
      clusterVariable v [pathVertex (n := 1) true 0 1] (pathVertex true 0 2) =
        clusterVariable v [] (pathVertex true 0 2) *
          (1 + ((v ^ 2 : kˣ) : k) • (clusterVariable v [] (pathVertex true 0 1))⁻¹)⁻¹ := by
  have h : (discMatrix 1 (pathVertex true 0 0) (pathVertex true 0 1) : ℚ) / 2 = -1 ∧
      (discMatrix 1 (pathVertex true 0 2) (pathVertex true 0 1) : ℚ) / 2 = 1 := by decide +kernel
  have hne : (pathVertex true 0 0 : DiscVertex 1) ≠ pathVertex true 0 1 ∧
      (pathVertex true 0 2 : DiscVertex 1) ≠ pathVertex true 0 1 := by decide +kernel
  have hf : ⌊(-1 : ℚ)⌋ = -1 := by norm_num
  constructor <;>
    simp [clusterVariable, coordinatesAlong, IsQuantumXVariety.mutationFactor, hf, h, hne,
      Algebra.smul_def]

/-- A cluster variable need not lie in the quantum torus: `V_(1, 1) (1 + q V_(1, 0)⁻¹)⁻¹` does
not. -/
theorem clusterVariable_one_ne (x : DiscTorus k v 1) :
    x /ₒ 1 ≠ clusterVariable v [pathVertex false 0 1] (pathVertex false 0 2) := by
  intro h
  let e := QuantumTorus.e v (quiverForm (discMatrix 1))
  let j := QuantumTorus.toFractionField v (quiverForm (discMatrix 1))
  let b : DiscVertex 1 → ℤ := Pi.single (pathVertex false 0 1) 1
  let c : DiscVertex 1 → ℤ := Pi.single (pathVertex false 0 2) 1
  let u : DiscTorus k v 1 := 1 + ((v ^ 2 : kˣ) : k) • e (-b)
  have hb : (j (e b))⁻¹ = j (e (-b)) := by
    rw [QuantumTorus.FractionField.inv_toFractionField_e,
      show quiverForm (discMatrix 1) b b = 0 by decide +kernel]
    simp [e, j]
  have hu : j u = 1 + ((v ^ 2 : kˣ) : k) • (j (e b))⁻¹ := by
    rw [hb, map_add, map_one, map_smul]
  have hu0 : u ≠ 0 := QuantumTorus.one_add_smul_e_ne_zero _ (by decide +kernel)
  have h1 : x * u = e c := QuantumTorus.toFractionField_injective <| by
    rw [map_mul, show QuantumTorus.toFractionField v _ x = _ from h, (clusterVariable_one v).2.1]
    exact (congrArg (_ * (_)⁻¹ * ·) hu).trans (inv_mul_cancel_right₀
      (hu ▸ QuantumTorus.toFractionField_ne_zero hu0) _)
  have h2 : e (-c) * x * u = 1 := by
    rw [mul_assoc, h1, QuantumTorus.e_mul_e,
      show quiverForm (discMatrix 1) (-c) c = 0 by decide +kernel, neg_add_cancel]
    simp [QuantumTorus.e_zero]
  have h3 : u * (e (-c) * x) = 1 :=
    mul_right_cancel₀ hu0 (by rw [mul_assoc, h2, mul_one, one_mul])
  exact QuantumTorus.one_add_smul_e_mul_ne_one (v ^ 2).ne_zero
    (Pi.evalAddMonoidHom _ (pathVertex false 0 1)) (by simp [b]) _ h3

/-- The variable of `D_2` at `V_(2, -2)` after the mutations at `V_(2, 1)`, `V_(2, 0)` and
`V_(2, -1)`, in this order, is the sum along the path up to `V_(2, 1)`. -/
theorem clusterVariable_two :
    clusterVariable v
        [pathVertex (n := 2) false 1 3, pathVertex false 1 2, pathVertex false 1 1]
        (pathVertex false 1 0) =
      clusterVariable v [] (pathVertex false 1 0) *
        (1 + ((v ^ 2 : kˣ) : k) • (clusterVariable v [] (pathVertex false 1 1) *
          (1 + ((v ^ 2 : kˣ) : k) • (clusterVariable v [] (pathVertex false 1 2) *
            (1 + ((v ^ 2 : kˣ) : k) • clusterVariable v [] (pathVertex false 1 3)))))) := by
  let V (j : Fin 5) : DiscVertex 2 := pathVertex false 1 j
  let ε : DiscVertex 2 → DiscVertex 2 → ℚ := fun x y => (discMatrix 2 y x : ℚ) / 2
  let ε₁ := CoordinateSeed.mutateExchange ε (V 3)
  let ε₂ := CoordinateSeed.mutateExchange ε₁ (V 2)
  have h : ε (V 3) (V 2) = -1 ∧ ε (V 3) (V 1) = 0 ∧ ε (V 3) (V 0) = 0 ∧ ε₁ (V 2) (V 1) = -1 ∧
      ε₁ (V 2) (V 0) = 0 ∧ ε₂ (V 1) (V 0) = -1 := by
    decide +kernel
  have hne : V 0 ≠ V 3 ∧ V 0 ≠ V 2 ∧ V 0 ≠ V 1 ∧ V 1 ≠ V 3 ∧ V 1 ≠ V 2 ∧ V 2 ≠ V 3 := by
    decide +kernel
  have hf : ⌊(-1 : ℚ)⌋ = -1 := by norm_num
  simp only [ε, ε₁, ε₂] at h
  change clusterVariable v [V 3, V 2, V 1] (V 0) = clusterVariable v [] (V 0) *
    (1 + _ • (clusterVariable v [] (V 1) * (1 + _ • (clusterVariable v [] (V 2) *
      (1 + _ • clusterVariable v [] (V 3))))))
  simp [clusterVariable, coordinatesAlong, IsQuantumXVariety.mutationFactor, hf, h, hne,
    Algebra.smul_def]

end FurtherTheorems.SchraderShapiro.Sanity
