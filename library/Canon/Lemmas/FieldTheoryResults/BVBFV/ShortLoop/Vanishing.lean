/-
Short loops on manifolds of Euler characteristic zero.
-/
import Canon.Lemmas.FurtherNotions.BVBFV.ShortLoopKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.DualComplex
import Canon.Lemmas.FieldTheoryResults.BVBFV.BulkFace
import Canon.Lemmas.FieldTheoryResults.BVBFV.ShortLoop.EulerCharacteristic
import Canon.FieldTheoryResults.BVBFV.ShortLoop

/-!
# Short loops if the Euler characteristic vanishes

If the Euler characteristic vanishes, the differential of the form of a short loop is exact.  It may
then be subtracted from a representative that is dual to a constant.  So for a suitable gauge fixing
short loops may carry the form zero, and no condition on the theory is needed.

## Main results

* `FieldTheoryResults.BVBFV.ResidualSpace.exists_forall_shortLoopsVanish`: **a gauge fixing without short
  loops**, in all theories.
-/

open Manifold Manifold.LocalCohomology
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

section Constant

variable {n : ℕ} {P : PolarisedManifold n}

/-- The value of a product on no vectors. -/
theorem wedgeValue_of_isEmpty {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (l : List (HomForm V)) {N : ℕ} (hN : N = 0) (w : Fin N → V) :
    wedgeValue l w = wedgeValue l (![] : Fin 0 → V) := by
  subst hN
  rw [Subsingleton.elim w ![]]

/-- In degree zero a class has one closed form. -/
theorem eq_of_dirichletClass_eq {s : Set P.N} {hs : IsOpen s} {q : ℕ} (hq : q = 0)
    {α β : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q)}
    (h : P.dirichletClass ⟨s, hs⟩ q α = P.dirichletClass ⟨s, hs⟩ q β) : α.1.1 = β.1.1 := by
  subst hq
  exact sub_eq_zero.1 (StatementNotions.BVBFV.sub_mem_relativeExactForms h)

/-- The constant one as a closed form of degree zero. -/
theorem exists_unitForm {s : Set P.N} (hs : s = ∅) {q : ℕ} (hq : q = 0) :
    ∃ α : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s q),
      ∀ (x : P.M) (u : Fin q → EuclideanSpace ℝ (Fin (n + 1))), α.1.1 x u = 1 := by
  subst hs hq
  exact ⟨⟨⟨constantForm 1, isSmoothForm_constantForm 1, fun _ h => h.elim⟩,
    extDeriv_constantForm 1⟩, fun _ _ => rfl⟩

/-- **Without the part `∂₁M` of the boundary** the constant one is a combination of the forms of the
`A`-fields. -/
theorem exists_sum_chi_eq_one (hA : P.aPart = ∅) (W : ResidualSpace P) :
    ∃ a : W.Res → ℝ, (∀ r, W.deg r ≠ 0 → a r = 0) ∧ ∀ x, ∑ r, a r *
      wedgeValue [⟨W.deg r, (W.chi r).1 x⟩] (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) = 1 := by
  obtain ⟨α, hα⟩ := exists_unitForm (P := P) hA rfl
  obtain ⟨a, ha, -, β, hβ, hval⟩ := W.exists_cycle 0 α
  refine ⟨a, ha, fun x => ?_⟩
  rw [← hval, eq_of_dirichletClass_eq rfl hβ, hα]

/-- **Without the part `∂₂M` of the boundary** the constant one is a combination of the forms of the
`B`-fields. -/
theorem exists_sum_chiDual_eq_one (hB : P.bPart = ∅) (W : ResidualSpace P) :
    ∃ b : W.Res → ℝ, (∀ r, W.deg r ≠ n + 1 → b r = 0) ∧ ∀ x, ∑ r, b r *
      wedgeValue [⟨n + 1 - W.deg r, (W.chiDual r).1 x⟩]
        (![] : Fin 0 → EuclideanSpace ℝ (Fin (n + 1))) = 1 := by
  have hq : n + 1 - (n + 1) = 0 := Nat.sub_self _
  obtain ⟨α, hα⟩ := exists_unitForm (P := P) hB hq
  obtain ⟨b, hb, h, hval⟩ := exists_cocycle W le_rfl (P.classB _ α)
  refine ⟨b, hb, fun x => ?_⟩
  have h1 := hα x 0
  rw [← eq_of_dirichletClass_eq hq hval] at h1
  refine Eq.trans ?_ ((formB_apply W _ b x 0).symm.trans h1)
  exact Finset.sum_congr rfl fun r _ => congrArg (b r * ·) (wedgeValue_of_isEmpty _ hq 0).symm

end Constant

/-- A sum changed by a combination with the sum one. -/
theorem sum_add_smul_eq_zero {R : Type*} [Fintype R] {σ a w k : R → ℝ} {r K : ℝ}
    (hK : ∑ t, σ t * k t = K) (hσ : ∀ t, a t ≠ 0 → σ t * r = -1) (hw : ∑ t, a t * w t = 1) :
    ∑ t, σ t * (k t + r * a t * (w t * K)) = 0 := by
  have h : ∀ t, σ t * (k t + r * a t * (w t * K)) = σ t * k t - a t * w t * K := fun t => by
    by_cases ha : a t = 0
    · simp [ha]
    · linear_combination a t * w t * K * hσ t ha
  rw [Finset.sum_congr rfl fun t _ => h t, Finset.sum_sub_distrib, hK, ← Finset.sum_mul, hw,
    one_mul, sub_self]

/-- A function times a form on the diagonal. -/
theorem crossValue_of_degree_eq_zero_left {n p q : ℕ} (hp : p = 0)
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (u : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a b (fun i => (u i, u i)) = wedgeValue [⟨p, a⟩] ![] * b u := by
  subst hp
  rw [wedgeValue_singleton_apply]
  exact FurtherNotions.BVBFV.crossValue_function_left a b u

/-- A form times a function on the diagonal. -/
theorem crossValue_of_degree_eq_zero_right {n p q : ℕ} (hq : q = 0)
    (a : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ)
    (b : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ)
    (u : Fin p → EuclideanSpace ℝ (Fin (n + 1))) :
    crossValue a b (fun i => (u i, u i)) = wedgeValue [⟨q, b⟩] ![] * a u := by
  subst hq
  rw [crossValue_diagonal, wedgeValue_swap, ← crossValue_diagonal,
    crossValue_of_degree_eq_zero_left rfl, Nat.mul_zero, pow_zero, one_mul]

namespace ResidualSpace

variable {m : ℕ} {P : PolarisedManifold (m + 1)}

/-- **If the Euler characteristic `χ(M, ∂₁M)` vanishes**, short loops may be disregarded in all
theories, for a suitable gauge fixing: if `M` is connected and its boundary is in one
representation, there are a gauge fixing and coordinates of the residual fields for which short
loops vanish. -/
theorem exists_forall_shortLoopsVanish [ConnectedSpace P.M] (hP : P.aPart = ∅ ∨ P.bPart = ∅)
    (hχ : ∑ q ∈ Finset.range (m + 1 + 2),
      (-1 : ℤ) ^ q * (Module.finrank ℝ (P.cohomologyA q) : ℤ) = 0) :
    ∃ (g : GaugeFixing P) (c : ResidualBases g), ∀ (ι : Type)
      (V : BFLikeTheory (m + 1) P.M (1 : ι → ℤ)), (ofBases c).ShortLoopsVanish V := by
  obtain ⟨g⟩ := nonempty_gaugeFixing (P := P)
  obtain ⟨c⟩ := nonempty_residualBases g
  set K := (ofBases c).shortLoopDifferential
  obtain ⟨η, hη, hd⟩ := (ofBases c).exists_relativeForm_extDeriv_eq_shortLoopDifferential_iff.2 hχ
  have hK (s : Set P.N) (q : ℕ) : degreeCast q K ∈
      relativeExactForms (𝓡∂ (m + 1 + 1)) P.M (𝓡 (m + 1)) P.incl s q :=
    (congrArg (degreeCast q) hd).symm ▸ degreeCast_extDeriv_mem_relativeExactForms
      ⟨η, hη.1, fun z _ => hη.2 z trivial⟩ q
  rcases hP with hA | hB
  · obtain ⟨a, ha, hsum⟩ := exists_sum_chi_eq_one hA (ofBases c)
    obtain ⟨g', h1, h2⟩ := StatementNotions.BVBFV.exists_gaugeFixing_exactChange c (fun _ => 0)
      (fun t => ((-1) ^ (m + 1 + 1) * a t) • degreeCast (m + 1 + 1 - c.gaugeData.deg t) K)
      (fun _ => Submodule.zero_mem _) fun t => Submodule.smul_mem _ _ (hK _ _)
    refine ⟨g', transportedBases c g', fun ι V => Or.inr (funext fun x =>
      ContinuousAlternatingMap.ext fun u => ?_)⟩
    refine ((ofBases (transportedBases c g')).shortLoopDifferential_apply x u).trans ?_
    refine Eq.trans ?_ (sum_add_smul_eq_zero (R := c.gaugeData.Res) (r := (-1) ^ (m + 1 + 1))
      (a := a) ((ofBases c).shortLoopDifferential_apply x u).symm (fun t ht => ?_) (hsum x))
    · refine Finset.sum_congr rfl fun t _ => congrArg (_ * ·) ?_
      refine (congrArg₂ (fun (a : (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin _]→L[ℝ] ℝ)
        (b : (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin _]→L[ℝ] ℝ) =>
          crossValue (a x) (b x) fun i => (u i, u i)) ((h1 t).trans (add_zero _)) (h2 t)).trans
        ((crossValue_add_right _ _ _ _ _).trans (congrArg (_ + ·) ?_))
      refine (crossValue_smul_right _ _ _ _ _).trans ?_
      by_cases hat : a t = 0
      · simp [hat]
      · have h0 : c.gaugeData.deg t = 0 := by_contra fun h => hat (ha t h)
        have h3 : c.gaugeData.deg t + (m + 1 + 1 - c.gaugeData.deg t) = m + 1 + 1 := by omega
        exact congrArg (_ * ·) ((crossValue_degreeCast_right h3 _ K x _).trans
          (crossValue_of_degree_eq_zero_left h0 _ (K x) u))
    · have h0 : (ofBases c).gaugeData.deg t = 0 := by_contra fun h => ht (ha t h)
      rw [h0, Nat.mul_zero, Nat.add_zero, pow_succ (-1 : ℝ) (m + 1), ← mul_assoc, ← mul_pow]
      norm_num
  · obtain ⟨b, hb, hsum⟩ := exists_sum_chiDual_eq_one hB (ofBases c)
    obtain ⟨g', h1, h2⟩ := StatementNotions.BVBFV.exists_gaugeFixing_exactChange c
      (fun t => (1 * b t) • degreeCast (c.gaugeData.deg t) K) (fun _ => 0)
      (fun t => Submodule.smul_mem _ _ (hK _ _)) fun _ => Submodule.zero_mem _
    refine ⟨g', transportedBases c g', fun ι V => Or.inr (funext fun x =>
      ContinuousAlternatingMap.ext fun u => ?_)⟩
    refine ((ofBases (transportedBases c g')).shortLoopDifferential_apply x u).trans ?_
    refine Eq.trans ?_ (sum_add_smul_eq_zero (R := c.gaugeData.Res) (r := 1)
      (a := b) ((ofBases c).shortLoopDifferential_apply x u).symm (fun t ht => ?_) (hsum x))
    · refine Finset.sum_congr rfl fun t _ => congrArg (_ * ·) ?_
      refine (congrArg₂ (fun (a : (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin _]→L[ℝ] ℝ)
        (b : (x : P.M) → TangentSpace (𝓡∂ (m + 1 + 1)) x [⋀^Fin _]→L[ℝ] ℝ) =>
          crossValue (a x) (b x) fun i => (u i, u i)) (h1 t) ((h2 t).trans (add_zero _))).trans
        ((crossValue_add_left _ _ _ _ _).trans (congrArg (_ + ·) ?_))
      refine (crossValue_smul_left _ _ _ _ _).trans ?_
      by_cases hbt : b t = 0
      · simp [hbt]
      · have h0 : c.gaugeData.deg t = m + 1 + 1 := by_contra fun h => hbt (hb t h)
        have h3 : c.gaugeData.deg t + (m + 1 + 1 - c.gaugeData.deg t) = m + 1 + 1 := by omega
        exact congrArg (_ * ·) ((crossValue_degreeCast_left h3 K _ x _).trans
          (crossValue_of_degree_eq_zero_right (by omega) (K x) _ u))
    · have h0 : (ofBases c).gaugeData.deg t = m + 1 + 1 := by_contra fun h => ht (hb t h)
      rw [h0, mul_one]
      exact Odd.neg_one_pow (by simp [parity_simps])

end ResidualSpace

end FieldTheoryResults.BVBFV
