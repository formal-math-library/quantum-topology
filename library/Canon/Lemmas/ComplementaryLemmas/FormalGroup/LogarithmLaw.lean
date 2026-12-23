import Canon.RingTheory.FormalGroup.FormalAModule.Universal
import Canon.Lemmas.ComplementaryLemmas.FormalGroup.ModEqDegree

/-!
# The formal group law with a given logarithm, in several variables

For an `m`-tuple `f(X) ≡ X` modulo degree `2` over a commutative ring `K`, the series
`FormalAModule.compInv f` is the two-sided compositional inverse of `f`, and
`FormalAModule.lawOfLog f = f⁻¹(f(X) + f(Y))` is a commutative formal group law over `K`. If its
coefficients come from a subring `A`, it is the image of a law over `A`.
-/

noncomputable section

open Finset MvPowerSeries

namespace ComplementaryLemmas.FunctionalEquation

open FormalAModule MvFormalGroup

variable {K : Type*} [CommRing K] {m : ℕ} {f : Fin m → MvPowerSeries (Fin m) K}

/-- One step `g ↦ X - (f - X)(g)` of the iteration that converges to the inverse of `f`. -/
def invStep (f g : Fin m → MvPowerSeries (Fin m) K) : Fin m → MvPowerSeries (Fin m) K :=
  fun j ↦ X j - (f j - X j).subst g

/-- The iterates of `invStep` have no constant term. -/
theorem constantCoeff_iterate_invStep (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (k : ℕ) (j : Fin m) :
    constantCoeff ((invStep f)^[k] X j) = 0 := by
  induction k generalizing j with
  | zero => exact constantCoeff_X j
  | succ k ih =>
    rw [Function.iterate_succ_apply', invStep, map_sub, constantCoeff_X,
      constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ih) ih, sub_zero]
    rw [← coeff_zero_eq_constantCoeff_apply, map_sub, hf j 0 (by simp), sub_self]

/-- `invStep` gains one degree of congruence. -/
theorem modEqDegree_invStep (hf : ∀ j, ModEqDegree 2 (f j) (X j)) {N : ℕ}
    {g g' : Fin m → MvPowerSeries (Fin m) K} (h : ∀ j, ModEqDegree N (g j) (g' j))
    (hg : ∀ j, constantCoeff (g j) = 0) (hg' : ∀ j, constantCoeff (g' j) = 0) (j : Fin m) :
    ModEqDegree (N + 1) (invStep f g j) (invStep f g' j) := fun n hn ↦ by
  rw [invStep, invStep, map_sub, map_sub, modEqDegree_subst_succ h hg hg'
    (fun n hn ↦ by rw [map_sub, hf j n hn, sub_self]) n hn]

/-- Consecutive iterates agree in ever more degrees. -/
theorem modEqDegree_iterate_succ (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (k : ℕ) (j : Fin m) :
    ModEqDegree (k + 2) ((invStep f)^[k] X j) ((invStep f)^[k + 1] X j) := by
  induction k generalizing j with
  | zero =>
    intro n hn
    rw [Function.iterate_one, Function.iterate_zero, id, invStep, map_sub, subst_self, id, map_sub,
      hf j n hn, sub_self, sub_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply' _ k, Function.iterate_succ_apply' _ (k + 1)]
    exact modEqDegree_invStep hf ih (constantCoeff_iterate_invStep hf k)
      (constantCoeff_iterate_invStep hf (k + 1)) j

/-- Later iterates agree with the `k`-th one in degrees at most `k + 1`. -/
theorem modEqDegree_iterate_add (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (k l : ℕ) (j : Fin m) :
    ModEqDegree (k + 2) ((invStep f)^[k] X j) ((invStep f)^[k + l] X j) := by
  induction l with
  | zero => exact fun _ _ ↦ rfl
  | succ l ih =>
    exact modEqDegree_trans ih fun n hn ↦
      modEqDegree_iterate_succ hf (k + l) j n (by omega)

/-- `compInv f` agrees with the `k`-th iterate in degrees at most `k`. -/
theorem modEqDegree_compInv (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (k : ℕ) (j : Fin m) :
    ModEqDegree (k + 1) (compInv f j) ((invStep f)^[k] X j) := fun n hn ↦ by
  obtain ⟨l, hl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ hn)
  rw [hl]
  exact modEqDegree_iterate_add hf n.degree l j n (by omega)

/-- `f⁻¹(0) = 0`. -/
theorem constantCoeff_compInv (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (j : Fin m) :
    constantCoeff (compInv f j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, modEqDegree_compInv hf 0 j 0 (by simp),
    coeff_zero_eq_constantCoeff_apply, constantCoeff_iterate_invStep hf]

/-- `f⁻¹(X) ≡ X` modulo degree `2`. -/
theorem modEqDegree_two_compInv (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (j : Fin m) :
    ModEqDegree 2 (compInv f j) (X j) :=
  modEqDegree_trans (modEqDegree_compInv hf 1 j)
    (modEqDegree_symm (modEqDegree_iterate_succ hf 0 j))

/-- `f(f⁻¹(X)) = X`. -/
theorem subst_compInv (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (j : Fin m) :
    (f j).subst (compInv f) = X j := by
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_compInv hf)
  have hfix : invStep f (compInv f) j = compInv f j := by
    ext n
    have h1 := modEqDegree_invStep hf (modEqDegree_compInv hf n.degree) (constantCoeff_compInv hf)
      (constantCoeff_iterate_invStep hf n.degree) j n (by omega)
    rw [h1, ← Function.iterate_succ_apply' (invStep f),
      modEqDegree_compInv hf (n.degree + 1) j n (by omega)]
  rw [invStep, subst_sub hs, subst_X hs] at hfix
  linear_combination -hfix

/-- `f⁻¹(f(X)) = X`. -/
theorem compInv_subst (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (j : Fin m) :
    (compInv f j).subst f = X j := by
  have hg := modEqDegree_two_compInv hf
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_compInv hf)
  have hs' := hasSubst_of_constantCoeff_zero (constantCoeff_compInv hg)
  have hfu : f = compInv (compInv f) := by
    funext i
    have h1 : ((f i).subst (compInv f)).subst (compInv (compInv f)) = compInv (compInv f) i := by
      rw [subst_compInv hf, subst_X hs']
    rw [subst_comp_subst_apply hs hs', funext (subst_compInv hg), subst_self] at h1
    exact h1
  exact (congrArg (fun u ↦ (compInv f j).subst u) hfu).trans (subst_compInv hg j)

/-- `f(0) = 0`. -/
theorem constantCoeff_of_modEqDegree (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (j : Fin m) :
    constantCoeff (f j) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, hf j 0 (by simp), coeff_zero_X]

variable {τ : Type*}

/-- A tuple is determined by its image under `f`. -/
theorem eq_of_subst_eq (hf : ∀ j, ModEqDegree 2 (f j) (X j)) {φ ψ : Fin m → MvPowerSeries τ K}
    (hφ : ∀ j, constantCoeff (φ j) = 0) (hψ : ∀ j, constantCoeff (ψ j) = 0)
    (h : ∀ j, (f j).subst φ = (f j).subst ψ) : φ = ψ := by
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_of_modEqDegree hf)
  have hsφ := hasSubst_of_constantCoeff_zero hφ
  have hsψ := hasSubst_of_constantCoeff_zero hψ
  funext j
  rw [← subst_X (R := K) hsφ j, ← subst_X (R := K) hsψ j, ← compInv_subst hf,
    subst_comp_subst_apply hs hsφ, subst_comp_subst_apply hs hsψ, funext h]

section Inverse

variable {y : Fin m → MvPowerSeries τ K}

/-- `f⁻¹(y)` has no constant term if `y` has none. -/
theorem constantCoeff_compInv_subst (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hy : ∀ j, constantCoeff (y j) = 0) (j : Fin m) : constantCoeff ((compInv f j).subst y) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero hy) hy (constantCoeff_compInv hf j)

/-- `f(f⁻¹(y)) = y`. -/
theorem subst_compInv_subst (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (hy : ∀ j, constantCoeff (y j) = 0) (j : Fin m) :
    (f j).subst (fun i ↦ (compInv f i).subst y) = y j := by
  have hs := hasSubst_of_constantCoeff_zero hy
  have h := subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_compInv hf)) hs
    (f j)
  rw [subst_compInv hf, subst_X hs] at h
  exact h.symm

/-- Base change of `f⁻¹(y)`. -/
theorem map_compInv_subst {L : Type*} [CommRing L] (ρ : K →+* L)
    (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (hy : ∀ j, constantCoeff (y j) = 0) (j : Fin m) :
    MvPowerSeries.map ρ ((compInv f j).subst y) =
      (compInv (fun j ↦ MvPowerSeries.map ρ (f j)) j).subst fun j ↦ MvPowerSeries.map ρ (y j) := by
  have hf' (j : Fin m) := modEqDegree_map_X ρ (hf j)
  have hy' (j : Fin m) : constantCoeff (MvPowerSeries.map ρ (y j)) = 0 := by
    rw [constantCoeff_map, hy, map_zero]
  refine congrFun (eq_of_subst_eq hf' (φ := fun j ↦ MvPowerSeries.map ρ ((compInv f j).subst y))
    (fun j ↦ ?_) (constantCoeff_compInv_subst hf' hy') fun j ↦ ?_) j
  · rw [constantCoeff_map, constantCoeff_compInv_subst hf hy, map_zero]
  · rw [← map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_compInv_subst hf hy)),
      subst_compInv_subst hf hy, subst_compInv_subst hf' hy']

end Inverse

/-- The right-hand side `f(X) + f(Y)` of the logarithm equation. -/
def logSum (f : Fin m → MvPowerSeries (Fin m) K) (j : Fin m) : MvPowerSeries (Fin 2 × Fin m) K :=
  (f j).subst (fun k ↦ (X (0, k) : MvPowerSeries (Fin 2 × Fin m) K)) +
    (f j).subst fun k ↦ (X (1, k) : MvPowerSeries (Fin 2 × Fin m) K)

/-- Any substitution by variables is admissible. -/
theorem hasSubst_X_comp (c : Fin 2) :
    HasSubst fun k : Fin m ↦ (X (c, k) : MvPowerSeries (Fin 2 × Fin m) K) :=
  hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _

/-- `f(X) + f(Y)` has no constant term. -/
theorem constantCoeff_logSum (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (j : Fin m) :
    constantCoeff (logSum f j) = 0 := by
  have hf0 := constantCoeff_of_modEqDegree hf j
  rw [logSum, map_add,
    constantCoeff_subst_eq_zero (hasSubst_X_comp 0) (fun _ ↦ constantCoeff_X _) hf0,
    constantCoeff_subst_eq_zero (hasSubst_X_comp 1) (fun _ ↦ constantCoeff_X _) hf0, add_zero]

/-- `F(0, 0) = 0` for `F = lawOfLog f`. -/
theorem constantCoeff_lawOfLog (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (j : Fin m) :
    constantCoeff (lawOfLog f j) = 0 :=
  constantCoeff_compInv_subst hf (constantCoeff_logSum hf) j

/-- `f(F(X, Y)) = f(X) + f(Y)` for `F = lawOfLog f`. -/
theorem subst_lawOfLog (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (j : Fin m) :
    (f j).subst (lawOfLog f) = logSum f j :=
  subst_compInv_subst hf (constantCoeff_logSum hf) j

/-- If `g ≡ X_j` modulo degree `2`, then `g(φ) ≡ φ_j` modulo degree `2`. -/
theorem modEqDegree_two_subst {g : MvPowerSeries (Fin m) K} {j : Fin m} (hg : ModEqDegree 2 g (X j))
    {φ : Fin m → MvPowerSeries τ K} (hφ : ∀ j, constantCoeff (φ j) = 0) :
    ModEqDegree 2 (g.subst φ) (φ j) := by
  have h := modEqDegree_subst_left hg hφ
  rwa [subst_X (hasSubst_of_constantCoeff_zero hφ)] at h

/-- `F(X, Y) ≡ X + Y` modulo degree `2` for `F = lawOfLog f`. -/
theorem modEqDegree_lawOfLog (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (j : Fin m) :
    ModEqDegree 2 (lawOfLog f j) (X (0, j) + X (1, j)) := by
  refine modEqDegree_trans
    (modEqDegree_two_subst (modEqDegree_two_compInv hf j) (constantCoeff_logSum hf)) ?_
  intro n hn
  rw [map_add, map_add, modEqDegree_two_subst (hf j) (fun _ ↦ constantCoeff_X _) n hn,
    modEqDegree_two_subst (hf j) (fun _ ↦ constantCoeff_X _) n hn]

/-- `a f(X)` has no constant term. -/
theorem constantCoeff_smul_log (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (a : K) (j : Fin m) :
    constantCoeff (a • f j) = 0 := by
  rw [smul_eq_C_mul, map_mul, constantCoeff_of_modEqDegree hf, mul_zero]

/-- The endomorphism `f⁻¹(a f(X))` has no constant term. -/
theorem constantCoeff_smulOfLog (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (a : K) (j : Fin m) :
    constantCoeff (smulOfLog f a j) = 0 :=
  constantCoeff_compInv_subst hf (constantCoeff_smul_log hf a) j

/-- `f([a](X)) = a f(X)` for `[a] = smulOfLog f a`. -/
theorem subst_smulOfLog (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (a : K) (j : Fin m) :
    (f j).subst (smulOfLog f a) = a • f j :=
  subst_compInv_subst hf (constantCoeff_smul_log hf a) j

/-- `[a](X) ≡ a X` modulo degree `2` for `[a] = smulOfLog f a`. -/
theorem modEqDegree_smulOfLog (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (a : K) (j : Fin m) :
    ModEqDegree 2 (smulOfLog f a j) (a • X j) := by
  refine modEqDegree_trans
    (modEqDegree_two_subst (modEqDegree_two_compInv hf j) (constantCoeff_smul_log hf a)) ?_
  intro n hn
  rw [coeff_smul, coeff_smul, hf j n hn]

section Map

variable {L : Type*} [CommRing L] (ρ : K →+* L)

/-- Base change of `f(X) + f(Y)`. -/
theorem map_logSum (f : Fin m → MvPowerSeries (Fin m) K) (j : Fin m) :
    MvPowerSeries.map ρ (logSum f j) = logSum (fun j ↦ MvPowerSeries.map ρ (f j)) j := by
  rw [logSum, logSum, map_add, map_subst (hasSubst_X_comp 0), map_subst (hasSubst_X_comp 1)]
  simp only [map_X]

/-- Base change of the law with logarithm `f`. -/
theorem map_lawOfLog (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (j : Fin m) :
    MvPowerSeries.map ρ (lawOfLog f j) = lawOfLog (fun j ↦ MvPowerSeries.map ρ (f j)) j :=
  (map_compInv_subst ρ hf (constantCoeff_logSum hf) j).trans (by rw [funext (map_logSum ρ f)]; rfl)

/-- Base change of the endomorphisms with logarithm `f`. -/
theorem map_smulOfLog (hf : ∀ j, ModEqDegree 2 (f j) (X j)) (a : K) (j : Fin m) :
    MvPowerSeries.map ρ (smulOfLog f a j) =
      smulOfLog (fun j ↦ MvPowerSeries.map ρ (f j)) (ρ a) j :=
  (map_compInv_subst ρ hf (constantCoeff_smul_log hf a) j).trans (by
    simp only [smul_eq_C_mul, map_mul, map_C]
    simp only [← smul_eq_C_mul]
    rfl)

end Map

/-- The entries of a pair of tuples without constant term have no constant term. -/
theorem constantCoeff_pair {R : Type*} [CommRing R] {a b : Fin m → MvPowerSeries τ R}
    (ha : ∀ j, constantCoeff (a j) = 0) (hb : ∀ j, constantCoeff (b j) = 0) (p : Fin 2 × Fin m) :
    constantCoeff (![a, b] p.1 p.2) = 0 := by
  obtain ⟨c, j⟩ := p
  fin_cases c
  exacts [ha j, hb j]

/-- `f(F(a, b)) = f(a) + f(b)` for `F = lawOfLog f`. -/
theorem subst_subst₂_lawOfLog (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    {a b : Fin m → MvPowerSeries τ K} (ha : ∀ j, constantCoeff (a j) = 0)
    (hb : ∀ j, constantCoeff (b j) = 0) (j : Fin m) :
    (f j).subst (subst₂ (lawOfLog f) a b) = (f j).subst a + (f j).subst b := by
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_pair ha hb)
  have h := subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_lawOfLog hf)) hs
    (f j)
  rw [subst_lawOfLog hf, logSum, subst_add hs, subst_comp_subst_apply (hasSubst_X_comp 0) hs,
    subst_comp_subst_apply (hasSubst_X_comp 1) hs] at h
  simp only [subst_X hs] at h
  exact h.symm

/-- `F(a, b)` has no constant term if `F`, `a`, `b` have none. -/
theorem constantCoeff_subst₂ {R : Type*} [CommRing R]
    {P : Fin m → MvPowerSeries (Fin 2 × Fin m) R} (hP : ∀ j, constantCoeff (P j) = 0)
    {a b : Fin m → MvPowerSeries τ R} (ha : ∀ j, constantCoeff (a j) = 0)
    (hb : ∀ j, constantCoeff (b j) = 0) (j : Fin m) : constantCoeff (subst₂ P a b j) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero (constantCoeff_pair ha hb))
    (constantCoeff_pair ha hb) (hP j)

/-- Associativity of `F = lawOfLog f`. -/
theorem lawOfLog_assoc (hf : ∀ j, ModEqDegree 2 (f j) (X j)) {a b c : Fin m → MvPowerSeries τ K}
    (ha : ∀ j, constantCoeff (a j) = 0) (hb : ∀ j, constantCoeff (b j) = 0)
    (hc : ∀ j, constantCoeff (c j) = 0) :
    subst₂ (lawOfLog f) (subst₂ (lawOfLog f) a b) c =
      subst₂ (lawOfLog f) a (subst₂ (lawOfLog f) b c) := by
  have h0 := constantCoeff_lawOfLog hf
  refine eq_of_subst_eq hf (constantCoeff_subst₂ h0 (constantCoeff_subst₂ h0 ha hb) hc)
    (constantCoeff_subst₂ h0 ha (constantCoeff_subst₂ h0 hb hc)) fun j ↦ ?_
  rw [subst_subst₂_lawOfLog hf (constantCoeff_subst₂ h0 ha hb) hc, subst_subst₂_lawOfLog hf ha hb,
    subst_subst₂_lawOfLog hf ha (constantCoeff_subst₂ h0 hb hc), subst_subst₂_lawOfLog hf hb hc,
    add_assoc]

/-- Commutativity of `F = lawOfLog f`. -/
theorem lawOfLog_comm (hf : ∀ j, ModEqDegree 2 (f j) (X j)) {a b : Fin m → MvPowerSeries τ K}
    (ha : ∀ j, constantCoeff (a j) = 0) (hb : ∀ j, constantCoeff (b j) = 0) :
    subst₂ (lawOfLog f) b a = subst₂ (lawOfLog f) a b := by
  have h0 := constantCoeff_lawOfLog hf
  refine eq_of_subst_eq hf (constantCoeff_subst₂ h0 hb ha) (constantCoeff_subst₂ h0 ha hb)
    fun j ↦ ?_
  rw [subst_subst₂_lawOfLog hf hb ha, subst_subst₂_lawOfLog hf ha hb, add_comm]

/-- `F(X, Y) = F`. -/
theorem subst₂_X {R : Type*} [CommRing R] (P : Fin m → MvPowerSeries (Fin 2 × Fin m) R) :
    subst₂ P (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) R)) (fun j ↦ X (1, j)) = P := by
  funext i
  rw [subst₂]
  have : (fun p : Fin 2 × Fin m ↦ (![fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) R),
      fun j ↦ X (1, j)] p.1 p.2)) = X := by
    funext ⟨c, j⟩
    fin_cases c <;> rfl
  rw [this, subst_self, id]

/-- Base change of a composite. -/
theorem map_subst₂ {A : Type*} [CommRing A] (φ : A →+* K)
    (P : Fin m → MvPowerSeries (Fin 2 × Fin m) A) {a b : Fin m → MvPowerSeries τ A}
    (ha : ∀ j, constantCoeff (a j) = 0) (hb : ∀ j, constantCoeff (b j) = 0) (i : Fin m) :
    MvPowerSeries.map φ (subst₂ P a b i) = subst₂ (fun j ↦ MvPowerSeries.map φ (P j))
      (fun j ↦ MvPowerSeries.map φ (a j)) (fun j ↦ MvPowerSeries.map φ (b j)) i := by
  rw [subst₂, map_subst (hasSubst_of_constantCoeff_zero (constantCoeff_pair ha hb)), subst₂]
  congr 1
  funext ⟨c, j⟩
  fin_cases c <;> rfl

/-- If the coefficients of `f⁻¹(f(X) + f(Y))` come from a subring `A` of `K`, then there is a
commutative formal group law over `A` with logarithm `f` over `K`. -/
theorem exists_mvFormalGroup_of_lawOfLog {A : Type*} [CommRing A] {φ : A →+* K}
    (hφ : Function.Injective φ) (hf : ∀ j, ModEqDegree 2 (f j) (X j))
    (h : ∀ i e, coeff e (lawOfLog f i) ∈ φ.range) :
    ∃ F : MvFormalGroup A m, F.IsComm ∧ (∀ i, MvPowerSeries.map φ (F.toFun i) = lawOfLog f i) ∧
      ∀ i, (f i).subst (fun j ↦ (F.toFun j).map φ) =
        (f i).subst (fun j ↦ (X (0, j) : MvPowerSeries (Fin 2 × Fin m) K)) +
          (f i).subst fun j ↦ (X (1, j) : MvPowerSeries (Fin 2 × Fin m) K) := by
  obtain ⟨P, hmap⟩ : ∃ P : Fin m → MvPowerSeries (Fin 2 × Fin m) A,
      ∀ i, MvPowerSeries.map φ (P i) = lawOfLog f i :=
    ⟨fun i e ↦ (h i e).choose, fun i ↦ MvPowerSeries.ext fun e ↦ (h i e).choose_spec⟩
  have hinj {τ : Type} {a b : MvPowerSeries τ A}
      (h : MvPowerSeries.map φ a = MvPowerSeries.map φ b) : a = b :=
    MvPowerSeries.ext fun e ↦ hφ <| by rw [← coeff_map, ← coeff_map, h]
  have hP0 (i : Fin m) : constantCoeff (P i) = 0 := hφ <| by
    rw [← constantCoeff_map, hmap, constantCoeff_lawOfLog hf, map_zero]
  have hX {τ : Type} (s : Fin m → τ) (j : Fin m) :
      constantCoeff (X (s j) : MvPowerSeries τ A) = 0 := constantCoeff_X _
  have hX' {τ : Type} (s : Fin m → τ) (j : Fin m) :
      constantCoeff (X (s j) : MvPowerSeries τ K) = 0 := constantCoeff_X _
  let F : MvFormalGroup A m :=
    { toFun := P
      truncTotal_two := fun i ↦ by
        ext e
        rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
        split_ifs with he
        · refine hφ ?_
          rw [← coeff_map, ← coeff_map, hmap, modEqDegree_lawOfLog hf i e he,
            map_add (MvPowerSeries.map φ), map_X, map_X]
        · rfl
      assoc := by
        funext i
        refine hinj ?_
        rw [map_subst₂ φ P (constantCoeff_subst₂ hP0 (hX _) (hX _)) (hX _),
          map_subst₂ φ P (hX _) (constantCoeff_subst₂ hP0 (hX _) (hX _))]
        simp only [map_subst₂ φ P (hX _) (hX _), hmap, map_X]
        exact congrFun (lawOfLog_assoc hf (hX' _) (hX' _) (hX' _)) i }
  refine ⟨F, ⟨?_⟩, hmap, fun i ↦ ?_⟩
  · funext i
    refine hinj ?_
    rw [map_subst₂ φ P (hX _) (hX _), hmap]
    simp only [hmap, map_X]
    rw [lawOfLog_comm hf (hX' _) (hX' _), subst₂_X]
  · rw [show (fun j ↦ (F.toFun j).map φ) = lawOfLog f from funext hmap, subst_lawOfLog hf]
    rfl

end ComplementaryLemmas.FunctionalEquation
