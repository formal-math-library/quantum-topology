import Canon.Lemmas.AlgebraicTopology.CochainCup
import Mathlib.Algebra.Algebra.Bilinear
import Mathlib.GroupTheory.Perm.Fin

/-!
# Cup products on a torus

The classifying space of a free abelian group of rank `n` is a torus.  Its fundamental cycle is the
alternating sum over the permutations of the basis, and the cup product of the `n` standard
`1`-cocycles has the value `1` on it.

## Main definitions and results

* `ComplementaryLemmas.EilenbergMacLane.torus`: the simplicial set.
* `ComplementaryLemmas.EilenbergMacLane.permSimplex`, `ComplementaryLemmas.EilenbergMacLane.sum_sign_smul_sum`:
  the simplices of the fundamental cycle, and that its boundary vanishes.
* `ComplementaryLemmas.EilenbergMacLane.monomial`: the cup products of the standard `1`-cocycles.
-/

open CategoryTheory Simplicial Opposite Equiv AlgebraicTopology

noncomputable section

namespace ComplementaryLemmas.EilenbergMacLane

/-- The classifying space of the free abelian group on a finite set `K`: an `m`-simplex is a family
`c i j` of group elements for the vertices of the `m`-simplex with `c i j + c j k = c i k`. -/
def torus (K : Type) : SSet.{0} where
  obj m := {c : Fin (m.unop.len + 1) → Fin (m.unop.len + 1) → K → ℤ //
    ∀ i j k, c i j + c j k = c i k}
  map θ := TypeCat.ofHom fun c => ⟨fun i j => c.1 (θ.unop.toOrderHom i) (θ.unop.toOrderHom j),
    fun _ _ _ => c.2 _ _ _⟩

/-- The simplex with the edges `e_{σ 0}`, …, `e_{σ (n - 1)}` between successive vertices. -/
def permSimplex {n : ℕ} (σ : Perm (Fin n)) : (torus (Fin n)) _⦋n⦌ :=
  ⟨fun i j k => (if (σ.symm k).val < j.val then 1 else 0) -
    (if (σ.symm k).val < i.val then 1 else 0), fun i j k => by
      funext l
      simp⟩

/-- The edges of a face. -/
theorem torus_δ_val {K : Type} {m : ℕ} (c : (torus K) _⦋m + 1⦌) (i : Fin (m + 2))
    (a b : Fin (m + 1)) :
    ((torus K).δ i c).1 a b = c.1 (i.succAbove a) (i.succAbove b) :=
  rfl

variable {n : ℕ} {D : Type} [AddCommGroup D]

/-- Exchanging two successive edges changes only the vertex between them. -/
theorem swap_lt_iff (i : Fin n) (l : Fin (n + 1)) (a : Fin (n + 1)) :
    (swap i.castSucc i.succ l).val < (i.castSucc.succ.succAbove a).val ↔
      l.val < (i.castSucc.succ.succAbove a).val := by
  have h : (i.castSucc.succ.succAbove a).val ≠ i.val + 1 := fun h =>
    Fin.succAbove_ne i.castSucc.succ a (Fin.ext (by simpa using h))
  rcases eq_or_ne l i.castSucc with rfl | h₁
  · rw [swap_apply_left, Fin.val_succ, Fin.val_castSucc]
    omega
  rcases eq_or_ne l i.succ with rfl | h₂
  · rw [swap_apply_right, Fin.val_succ, Fin.val_castSucc]
    omega
  rw [swap_apply_of_ne_of_ne h₁ h₂]

/-- The sum of an inner face over all permutations vanishes. -/
theorem sum_sign_smul_inner (t : (torus (Fin (n + 1))) _⦋n⦌ → D) (i : Fin n) :
    ∑ σ : Perm (Fin (n + 1)), (Perm.sign σ : ℤ) •
      t ((torus (Fin (n + 1))).δ i.castSucc.succ (permSimplex σ)) = 0 := by
  have hne : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne
  refine Finset.sum_involution (fun σ _ => σ * swap i.castSucc i.succ) (fun σ _ => ?_)
    (fun σ _ _ h => hne (swap_eq_one_iff.1 (mul_eq_left.1 h))) (fun _ _ => Finset.mem_univ _)
    (fun σ _ => by rw [mul_assoc, swap_mul_self, mul_one])
  have h : (torus (Fin (n + 1))).δ i.castSucc.succ (permSimplex (σ * swap i.castSucc i.succ)) =
      (torus (Fin (n + 1))).δ i.castSucc.succ (permSimplex σ) := by
    refine Subtype.ext (funext fun a => funext fun b => funext fun k => ?_)
    refine congrArg₂ (· - ·) (if_congr (swap_lt_iff i (σ.symm k) b) rfl rfl)
      (if_congr (swap_lt_iff i (σ.symm k) a) rfl rfl)
  rw [h, Perm.sign_mul, Perm.sign_swap hne]
  simp

/-- Passing the first edge to the end changes the first face to the last one. -/
theorem finRotate_sub_eq (m a b : Fin (n + 1)) :
    ((if m.val < b.val then 1 else 0) - (if m.val < a.val then 1 else 0) : ℤ) =
      (if (finRotate (n + 1) m).val < b.val + 1 then 1 else 0) -
        (if (finRotate (n + 1) m).val < a.val + 1 then 1 else 0) := by
  rw [coe_finRotate]
  split_ifs <;> simp_all <;> omega

/-- The sums of the two outer faces over all permutations agree up to sign. -/
theorem sum_sign_smul_outer (t : (torus (Fin (n + 1))) _⦋n⦌ → D) :
    ∑ σ : Perm (Fin (n + 1)), (Perm.sign σ : ℤ) •
      t ((torus (Fin (n + 1))).δ 0 (permSimplex σ)) =
    (-1 : ℤ) ^ n • ∑ σ : Perm (Fin (n + 1)), (Perm.sign σ : ℤ) •
      t ((torus (Fin (n + 1))).δ (Fin.last (n + 1)) (permSimplex σ)) := by
  rw [← Equiv.sum_comp (Equiv.mulRight (finRotate (n + 1))) fun σ =>
    (Perm.sign σ : ℤ) • t ((torus (Fin (n + 1))).δ (Fin.last (n + 1)) (permSimplex σ)),
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : (torus (Fin (n + 1))).δ (Fin.last (n + 1)) (permSimplex (σ * finRotate (n + 1))) =
      (torus (Fin (n + 1))).δ 0 (permSimplex σ) := by
    refine Subtype.ext (funext fun a => funext fun b => funext fun k => ?_)
    have h' := finRotate_sub_eq ((finRotate (n + 1)).symm (σ.symm k)) a b
    rw [Equiv.apply_symm_apply] at h'
    rw [torus_δ_val, torus_δ_val, Fin.succAbove_last, Fin.succAbove_zero]
    exact h'
  rw [Equiv.coe_mulRight, h, Perm.sign_mul, sign_finRotate, smul_smul]
  refine congrArg (· • _) ?_
  push_cast
  rw [mul_comm, mul_assoc, ← mul_pow]
  simp

/-- The alternating sum over the permutations is a cycle. -/
theorem sum_sign_smul_sum (t : (torus (Fin (n + 1))) _⦋n⦌ → D) :
    ∑ σ : Perm (Fin (n + 1)), (Perm.sign σ : ℤ) • ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      t ((torus (Fin (n + 1))).δ i (permSimplex σ)) = 0 := by
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [smul_comm _ ((-1 : ℤ) ^ _), ← Finset.smul_sum]
  have h : ∀ i : Fin n, (-1 : ℤ) ^ (i.castSucc.succ : ℕ) • ∑ σ : Perm (Fin (n + 1)),
      (Perm.sign σ : ℤ) • t ((torus (Fin (n + 1))).δ i.castSucc.succ (permSimplex σ)) = 0 :=
    fun i => by rw [sum_sign_smul_inner, smul_zero]
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_const_zero, zero_add, sum_sign_smul_outer,
    Fin.succ_last, smul_smul, ← add_smul]
  refine (congrArg (· • _) ?_).trans (zero_smul ℤ _)
  simp [pow_succ]

/-! ### The cup products of the standard cocycles -/

variable {K : Type} {d e : ℕ}

/-- The standard `1`-cocycle of a basis element. -/
def coordinate (k : K) (c : (torus K) _⦋1⦌) : ℤ :=
  c.1 0 1 k

/-- The product of the coordinates of the successive edges of a simplex, the cup product of the
standard `1`-cocycles of a sequence of basis elements. -/
def monomial (κ : Fin d → K) (c : (torus K) _⦋d⦌) : ℤ :=
  ∏ i : Fin d, c.1 i.castSucc i.succ (κ i)

/-- The product of the coordinates is a cup product. -/
theorem monomial_succ (κ : Fin (d + 1) → K) :
    monomial κ = cochainCup (LinearMap.mul ℤ ℤ) d 1 (monomial (κ ∘ Fin.castSucc))
      (coordinate (κ (Fin.last d))) := by
  funext c
  rw [cochainCup_apply, monomial, Fin.prod_univ_castSucc]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) ?_
  · refine congrArg₂ (fun a b => c.1 a b (κ i.castSucc)) (Fin.ext ?_) (Fin.ext ?_)
    · exact (min_eq_left (by simp; omega)).symm
    · exact (min_eq_left (by simp)).symm
  · refine congrArg₂ (fun a b => c.1 a b (κ (Fin.last d))) (Fin.ext ?_) (Fin.ext ?_)
    · simp [backFace_val]
    · simp [backFace_val]

/-- The standard cochains are cocycles. -/
theorem sum_coordinate (k : K) (c : (torus K) _⦋2⦌) :
    ∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) • coordinate k ((torus K).δ i c) = 0 := by
  have h := congrFun (c.2 0 1 2) k
  have e₀ : coordinate k ((torus K).δ 0 c) = c.1 1 2 k := rfl
  have e₁ : coordinate k ((torus K).δ 1 c) = c.1 0 2 k := rfl
  have e₂ : coordinate k ((torus K).δ 2 c) = c.1 0 1 k := rfl
  rw [Fin.sum_univ_three, e₀, e₁, e₂]
  simp only [Pi.add_apply] at h
  simp
  omega

/-- Cup products of the standard cocycles are cocycles. -/
theorem sum_monomial (κ : Fin d → K) (c : (torus K) _⦋d + 1⦌) :
    ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • monomial κ ((torus K).δ i c) = 0 := by
  induction d with
  | zero => simp [monomial, Fin.sum_univ_two]
  | succ d ih =>
    rw [monomial_succ]
    refine (cochainCupAux_leibniz (LinearMap.mul ℤ ℤ) d 1 (monomial (κ ∘ Fin.castSucc))
      (coordinate (κ (Fin.last d))) c).trans ?_
    rw [funext (ih (κ ∘ Fin.castSucc)), funext (sum_coordinate (κ (Fin.last d)))]
    simp [cochainCupAux_apply]

/-- The coordinates of the edge between successive vertices. -/
theorem permSimplex_edge (σ : Perm (Fin n)) (a b : Fin (n + 1)) (h : b.val = a.val + 1)
    (k : Fin n) : (permSimplex σ).1 a b k = if (σ.symm k).val = a.val then 1 else 0 := by
  show (if (σ.symm k).val < b.val then 1 else 0) - (if (σ.symm k).val < a.val then 1 else 0) = _
  split_ifs <;> omega

/-- The value on a simplex of the fundamental cycle of the cup product of the standard cocycles is
`1` for the identity and `0` for the other permutations. -/
theorem monomial_front_mul_monomial_back (σ : Perm (Fin (d + e))) :
    monomial (Fin.castAdd e) ((torus _).map (frontFace d (d + e)).op (permSimplex σ)) *
      monomial (Fin.natAdd d) ((torus _).map (backFace e (d + e)).op (permSimplex σ)) =
      if σ = 1 then 1 else 0 := by
  have h : ∏ i : Fin (d + e), (if (σ.symm i).val = i.val then (1 : ℤ) else 0) =
      if σ = 1 then 1 else 0 := by
    by_cases hσ : σ = 1
    · rw [if_pos hσ, hσ]
      exact Finset.prod_eq_one fun i _ => if_pos rfl
    · obtain ⟨i, hi⟩ := not_forall.1 fun h => hσ (Equiv.ext h)
      rw [if_neg hσ]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun h =>
        hi ((Equiv.symm_apply_eq σ).1 (Fin.ext h)).symm)
  rw [← h, Fin.prod_univ_add]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_)
    (Finset.prod_congr rfl fun i _ => ?_)
  · have hi := i.isLt
    refine (permSimplex_edge σ _ _ ?_ _).trans (if_congr (Eq.congr rfl ?_) rfl rfl)
    · show min (i.val + 1) (d + e) = min i.val (d + e) + 1
      omega
    · show min i.val (d + e) = i.val
      omega
  · have hi := i.isLt
    refine (permSimplex_edge σ _ _ ?_ _).trans (if_congr (Eq.congr rfl ?_) rfl rfl)
    · show d + e - (e - (i.val + 1)) = d + e - (e - i.val) + 1
      omega
    · show d + e - (e - i.val) = d + i.val
      omega

/-- The cup products of the standard cocycles with values in an abelian group are cocycles. -/
theorem sum_monomial_smul (κ : Fin d → K) (a : D) (c : (torus K) _⦋d + 1⦌) :
    ∑ i : Fin (d + 2), (-1 : ℤ) ^ (i : ℕ) • monomial κ ((torus K).δ i c) • a = 0 := by
  refine Eq.trans ?_ ((congrArg (· • a) (sum_monomial κ c)).trans (zero_smul ℤ a))
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _ |>.trans rfl

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

/-- The value of a cup product on the fundamental cycle is the value of the pairing. -/
theorem sum_sign_smul_cochainCup (β : A →ₗ[ℤ] B →ₗ[ℤ] D) (a : A) (b : B) :
    ∑ σ : Perm (Fin (d + e)), (Perm.sign σ : ℤ) • cochainCup β d e
      (fun c => monomial (Fin.castAdd e) c • a) (fun c => monomial (Fin.natAdd d) c • b)
        (permSimplex σ) = β a b := by
  have h : ∀ σ : Perm (Fin (d + e)), cochainCup β d e
      (fun c => monomial (Fin.castAdd e) c • a) (fun c => monomial (Fin.natAdd d) c • b)
        (permSimplex σ) = (if σ = 1 then 1 else 0 : ℤ) • β a b := fun σ => by
    rw [cochainCup_apply, ← monomial_front_mul_monomial_back, map_smul, map_smul,
      LinearMap.smul_apply, smul_smul, mul_comm]
  simp [h]

end ComplementaryLemmas.EilenbergMacLane
