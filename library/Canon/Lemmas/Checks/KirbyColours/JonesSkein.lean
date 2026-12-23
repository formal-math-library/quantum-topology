/-
The quantum invariant of a link coloured by the vector module satisfies the skein relation of the
Jones polynomial.
-/
import Canon.Lemmas.Braid.ClosureSurgeryBasic
import Canon.Lemmas.QuantumInvariant.LinkValueUnique
import Canon.Lemmas.QuantumInvariant.TypeACabling.ColouredValue
import Canon.Lemmas.Disproofs.LogarithmicGrowth.SlotSum

/-!
# The skein relation of the Jones polynomial

Three links are closures of braid words that differ in one place: a positive crossing, a negative
crossing, and no crossing.  The invariants of the three links, with the vector module of the
quantum group of type `A_n` on every component, satisfy a linear relation
(`Checks.KirbyColours.skein_of_isLinkValue`).  For `n = 1`, after the change to the writhe `0`, it
is the relation of the Jones polynomial (`Checks.KirbyColours.jones_skein_of_isLinkValue`).
-/

open scoped Manifold

namespace Checks.KirbyColours

open QuantumInvariant QuantumInvariant.IsLinkValue QuantumGroup CartanDatum

variable {K : Type*} [Field K] {n k : ℕ} {s : Kˣ}

/-- With the vector module on every component the invariant is the trace of the operator of the
braid word. -/
theorem eq_trace_of_isLinkValue (hs : ¬ IsOfFinOrder s)
    {ρ : Uq K (s ^ (typeA n).index) (RootDatum.rootLattice (typeA n)) →ₐ[K]
      Matrix (Fin (n + 1)) (Fin (n + 1)) K}
    (hρ : IsHighestWeightSum (typeA n) s ρ fun _ i => if i.val = 0 then 1 else 0)
    {w₀ : List (Fin n)} (hw₀ : (typeA n).IsLongestWord w₀) {w : List (Fin (k - 1) × Bool)} {m : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → ReshetikhinTuraev.Component w} (hL : Braid.IsFramedClosure w L e) {x : K}
    (hx : IsLinkValue (typeA n) s L (fun _ i => if i.val = 0 then 1 else 0) x) :
    x = (powOp (ρ (Uq.K K (s ^ (typeA n).index) (RootDatum.rootLattice (typeA n))
      (-(typeA n).twoRho))) * wordOp (braiding (typeA n) s ρ ρ w₀) w).trace := by
  have h := hx.unique ⟨hs, k, w, e, hL, n + 1, ρ, _, hρ, fun _ => ⟨0, rfl⟩, w₀, hw₀, rfl⟩
  rw [h, braidValue, Matrix.trace]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.prod_eq_one fun j _ => ?_, one_mul, Matrix.diag_apply]
  obtain ⟨c, hc⟩ := hL.bijective.2 (ReshetikhinTuraev.Component.mk w j)
  exact (ite_congr rfl (fun _ => if_pos ⟨c, hc, rfl⟩) fun _ => rfl).trans (ite_self _)

/-- **The skein relation.**  Let three framed links be the closures of braid words that agree but
for one letter, which is a positive crossing in the first, a negative crossing in the second and is
missing in the third.  Their invariants for the vector module of type `A_n` satisfy
`s x₁ - s⁻¹ x₂ = (v - v⁻¹) x₃`, where `v = s ^ (n + 1)`. -/
theorem skein_of_isLinkValue (u w : List (Fin (k - 1) × Bool)) (i : Fin (k - 1)) {m₁ m₂ m₃ : ℕ}
    {L₁ : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m₁}
    {L₂ : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m₂}
    {L₃ : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m₃}
    {e₁ : Fin m₁ → ReshetikhinTuraev.Component (u ++ (i, true) :: w)}
    {e₂ : Fin m₂ → ReshetikhinTuraev.Component (u ++ (i, false) :: w)}
    {e₃ : Fin m₃ → ReshetikhinTuraev.Component (u ++ w)}
    (h₁ : Braid.IsFramedClosure _ L₁ e₁) (h₂ : Braid.IsFramedClosure _ L₂ e₂)
    (h₃ : Braid.IsFramedClosure _ L₃ e₃) {x₁ x₂ x₃ : K}
    (hx₁ : IsLinkValue (typeA n) s L₁ (fun _ i => if i.val = 0 then 1 else 0) x₁)
    (hx₂ : IsLinkValue (typeA n) s L₂ (fun _ i => if i.val = 0 then 1 else 0) x₂)
    (hx₃ : IsLinkValue (typeA n) s L₃ (fun _ i => if i.val = 0 then 1 else 0) x₃) :
    (s : K) * x₁ - (s : K)⁻¹ * x₂ = ((s : K) ^ (n + 1) - ((s : K) ^ (n + 1))⁻¹) * x₃ := by
  have hs := hx₁.1
  obtain ⟨ρ, hE, hF, hK⟩ := exists_chain_generators (n := n) (s ^ (typeA n).index)
    (pow_index_sub_inv_ne_zero (typeA n) s (isFiniteType_typeA n) hs)
  have hρ := isHighestWeightSum_of_chain_generators s ρ hE hF hK
  obtain ⟨w₀, hw₀⟩ := ((typeA n).exists_isLongestWord_iff).2 (isFiniteType_typeA n)
  rw [eq_trace_of_isLinkValue hs hρ hw₀ h₁ hx₁, eq_trace_of_isLinkValue hs hρ hw₀ h₂ hx₂,
    eq_trace_of_isLinkValue hs hρ hw₀ h₃ hx₃, braiding_eq_vectorCrossing s ρ hs hE hF hK w₀ hw₀]
  have h := siteOp_skein _ (vectorCrossing_skein (n := n) s) i
  have hcons : ∀ b : Bool, wordOp (vectorCrossing (n := n) s) (u ++ (i, b) :: w) =
      wordOp (vectorCrossing s) w *
        siteOp i (if b then vectorCrossing s else (vectorCrossing s)⁻¹) *
          wordOp (vectorCrossing s) u := fun b => by
    rw [Disproofs.wordOp_append]
    rfl
  have key : ∀ P A B : Matrix (Fin k → Fin (n + 1)) (Fin k → Fin (n + 1)) K,
      (s : K) * (P * (B * siteOp i (vectorCrossing s) * A)).trace -
        (s : K)⁻¹ * (P * (B * siteOp i (vectorCrossing s)⁻¹ * A)).trace =
      ((s : K) ^ (n + 1) - ((s : K) ^ (n + 1))⁻¹) * (P * (B * A)).trace := fun P A B => by
    simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, inv_inv] at h
    have h' := congrArg (fun X => (P * (B * X * A)).trace) h
    simpa only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.trace_sub,
      Matrix.trace_smul, smul_eq_mul, mul_one] using h'
  rw [hcons, hcons, Disproofs.wordOp_append]
  exact key _ _ _

/-- **The skein relation without framings.**  Let `ε` be the writhe of the third word, so that the
writhes of the first and the second are `ε + 1` and `ε - 1`, and divide each invariant by the power
of `s ^ (n (n + 2))`, the factor of a positive kink, to the writhe.  The quotients `y` satisfy
`v ^ (n + 1) y₁ - v ^ (-(n + 1)) y₂ = (v - v⁻¹) y₃`, where `v = s ^ (n + 1)`.  For `n = 1` and
`t = v⁻²` the coefficients on the left are `t⁻¹` and `t`, as for the Jones polynomial. -/
theorem jones_skein_of_isLinkValue (u w : List (Fin (k - 1) × Bool)) (i : Fin (k - 1))
    {m₁ m₂ m₃ : ℕ}
    {L₁ : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m₁}
    {L₂ : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m₂}
    {L₃ : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m₃}
    {e₁ : Fin m₁ → ReshetikhinTuraev.Component (u ++ (i, true) :: w)}
    {e₂ : Fin m₂ → ReshetikhinTuraev.Component (u ++ (i, false) :: w)}
    {e₃ : Fin m₃ → ReshetikhinTuraev.Component (u ++ w)}
    (h₁ : Braid.IsFramedClosure _ L₁ e₁) (h₂ : Braid.IsFramedClosure _ L₂ e₂)
    (h₃ : Braid.IsFramedClosure _ L₃ e₃) {y₁ y₂ y₃ : K} (ε : ℤ)
    (hy₁ : IsLinkValue (typeA n) s L₁ (fun _ i => if i.val = 0 then 1 else 0)
      (((s : K) ^ (n * (n + 2))) ^ (ε + 1) * y₁))
    (hy₂ : IsLinkValue (typeA n) s L₂ (fun _ i => if i.val = 0 then 1 else 0)
      (((s : K) ^ (n * (n + 2))) ^ (ε - 1) * y₂))
    (hy₃ : IsLinkValue (typeA n) s L₃ (fun _ i => if i.val = 0 then 1 else 0)
      (((s : K) ^ (n * (n + 2))) ^ ε * y₃)) {v : K} (hv : v = (s : K) ^ (n + 1)) :
    v ^ (n + 1) * y₁ - (v ^ (n + 1))⁻¹ * y₂ = (v - v⁻¹) * y₃ := by
  have h := skein_of_isLinkValue u w i h₁ h₂ h₃ hy₁ hy₂ hy₃
  have hs0 : (s : K) ≠ 0 := s.ne_zero
  have ha : (s : K) ^ (n * (n + 2)) ≠ 0 := pow_ne_zero _ hs0
  have hva : v ^ (n + 1) = s * (s : K) ^ (n * (n + 2)) := by
    rw [hv, ← pow_mul, ← pow_succ']
    congr 1
    ring
  rw [hva, hv]
  rw [zpow_add₀ ha, zpow_sub₀ ha, zpow_one] at h
  refine mul_left_cancel₀ (zpow_ne_zero ε ha) ?_
  rw [mul_inv]
  linear_combination h

end Checks.KirbyColours
