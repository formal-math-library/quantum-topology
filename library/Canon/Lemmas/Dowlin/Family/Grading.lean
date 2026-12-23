/-
Gradings of families of matrix factorisations and of their resolutions.
-/
import Canon.Lemmas.Dowlin.Family.Iterate
import Canon.Lemmas.Dowlin.PolyOp
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Gradings of families

Over a polynomial ring `MvPolynomial σ K` the entries of a family are polynomials in two sets of
variables, all of degree one.  A family is graded by `g` when the entry of `mat c` at `x`, `y`
has degree `g c y - g c x + 1` and the intertwiner of a block has the degree by which `g` rises
from the choice `false` to `true`.  Then the map between the two choices preserves the gradings,
the resolution at a block is graded by `Dowlin.Family.slotGrading`, and the resolution at all
blocks lowers `Dowlin.Family.totalGrading` by one, the variables having degree minus one.

## Main declarations

* `Dowlin.IsTotalDegree`, `Dowlin.Family.IsGraded`.
* `Dowlin.Family.IsGraded.res`, `Dowlin.Family.IsGraded.total`.
-/

open MvPolynomial Function Matrix

namespace Dowlin

variable {K : Type*} [CommRing K] {σ : Type*} {m : ℕ}

/-- Every monomial, in the two sets of variables together, has degree `d`. -/
def IsTotalDegree (d : ℤ) (P : MvPolynomial (Fin m) (MvPolynomial σ K)) : Prop :=
  ∀ a b, coeff b (coeff a P) ≠ 0 → (a.degree : ℤ) + b.degree = d

namespace IsTotalDegree

variable {d d' : ℤ} {P Q : MvPolynomial (Fin m) (MvPolynomial σ K)}

theorem of_eq (hP : IsTotalDegree d P) (h : d = d') : IsTotalDegree d' P := h ▸ hP

theorem zero : IsTotalDegree d (0 : MvPolynomial (Fin m) (MvPolynomial σ K)) := fun a b h => by
  simp at h

theorem add (hP : IsTotalDegree d P) (hQ : IsTotalDegree d Q) : IsTotalDegree d (P + Q) :=
  fun a b h => by
  rw [coeff_add, coeff_add] at h
  by_cases hb : coeff b (coeff a P) = 0
  · rw [hb, zero_add] at h
    exact hQ a b h
  · exact hP a b hb

theorem neg (hP : IsTotalDegree d P) : IsTotalDegree d (-P) := fun a b h => by
  rw [coeff_neg, coeff_neg, neg_ne_zero] at h
  exact hP a b h

theorem sub (hP : IsTotalDegree d P) (hQ : IsTotalDegree d Q) : IsTotalDegree d (P - Q) :=
  sub_eq_add_neg P Q ▸ hP.add hQ.neg

theorem sum {α : Type*} {s : Finset α} {f : α → MvPolynomial (Fin m) (MvPolynomial σ K)}
    (h : ∀ i ∈ s, IsTotalDegree d (f i)) : IsTotalDegree d (∑ i ∈ s, f i) :=
  Finset.sum_induction f (IsTotalDegree d) (fun _ _ => add) zero h

theorem mul (hP : IsTotalDegree d P) (hQ : IsTotalDegree d' Q) :
    IsTotalDegree (d + d') (P * Q) := fun a b h => by
  classical
  rw [coeff_mul, coeff_sum] at h
  obtain ⟨⟨a₁, a₂⟩, ha, h₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [coeff_mul] at h₁
  obtain ⟨⟨b₁, b₂⟩, hb, h₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero h₁
  rw [Finset.mem_antidiagonal] at ha hb
  have hp := hP a₁ b₁ (left_ne_zero_of_mul h₂)
  have hq := hQ a₂ b₂ (right_ne_zero_of_mul h₂)
  rw [← ha, ← hb, map_add, map_add]
  push_cast
  omega

theorem one : IsTotalDegree 0 (1 : MvPolynomial (Fin m) (MvPolynomial σ K)) := fun a b h => by
  classical
  rw [MvPolynomial.coeff_one] at h
  split_ifs at h with ha
  · rw [MvPolynomial.coeff_one] at h
    split_ifs at h with hb
    · simp [← ha, ← hb]
    · exact absurd rfl h
  · exact absurd (coeff_zero b) h

theorem pow (hP : IsTotalDegree d P) : ∀ k : ℕ, IsTotalDegree (k * d) (P ^ k)
  | 0 => (pow_zero P).symm ▸ one.of_eq (by simp)
  | k + 1 => (pow_succ P k).symm ▸ ((hP.pow k).mul hP).of_eq (by push_cast; ring)

/-- A variable of a block has degree one. -/
theorem X (j : Fin m) :
    IsTotalDegree 1 (MvPolynomial.X j : MvPolynomial (Fin m) (MvPolynomial σ K)) := fun a b h => by
  classical
  rw [coeff_X] at h
  split_ifs at h with ha
  · rw [MvPolynomial.coeff_one] at h
    split_ifs at h with hb
    · simp [← ha, ← hb]
    · exact absurd rfl h
  · exact absurd (coeff_zero b) h

/-- A coefficient that is homogeneous has its degree. -/
theorem C_of_isHomogeneous {d : ℕ} {p : MvPolynomial σ K} (hp : p.IsHomogeneous d) :
    IsTotalDegree (d : ℤ) (C p : MvPolynomial (Fin m) (MvPolynomial σ K)) := fun a b h => by
  classical
  rw [coeff_C] at h
  split_ifs at h with ha
  · subst ha
    have hb : b.degree = d := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp h
    rw [map_zero, hb, Nat.cast_zero, zero_add]
  · exact absurd (coeff_zero b) h

/-- A product has the sum of the degrees. -/
theorem prod {α : Type*} (s : Finset α) {f : α → MvPolynomial (Fin m) (MvPolynomial σ K)}
    {d : α → ℤ} (h : ∀ i ∈ s, IsTotalDegree (d i) (f i)) :
    IsTotalDegree (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- A substitution of elements of degree one keeps the degree. -/
theorem aeval (hP : IsTotalDegree d P) {f : Fin m → MvPolynomial (Fin m) (MvPolynomial σ K)}
    (hf : ∀ i, IsTotalDegree 1 (f i)) : IsTotalDegree d (MvPolynomial.aeval f P) := by
  rw [aeval_def, eval₂_eq']
  refine sum fun a _ => ?_
  have hterm : ∀ (r : MvPolynomial σ K), (∀ b, coeff b r ≠ 0 → (b.degree : ℤ) = d - a.degree) →
      IsTotalDegree (d - a.degree) (C r : MvPolynomial (Fin m) (MvPolynomial σ K)) := by
    intro r hr a' b h
    classical
    rw [coeff_C] at h
    split_ifs at h with ha
    · rw [← ha, map_zero, hr b h]; simp
    · exact absurd (coeff_zero b) h
  have hprod : ∀ s : Finset (Fin m), IsTotalDegree (∑ i ∈ s, (a i : ℤ))
      (∏ i ∈ s, f i ^ a i) := by
    intro s
    induction s using Finset.induction with
    | empty => simpa using one
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      refine IsTotalDegree.mul ?_ ih
      exact ((hf i).pow (a i)).of_eq (mul_one _)
  refine ((hterm (coeff a P) fun b hb => ?_).mul (hprod Finset.univ)).of_eq ?_
  · have := hP a b hb
    omega
  · rw [Finsupp.degree_eq_sum]
    push_cast
    ring

/-- A substitution by something of degree one keeps the degree. -/
theorem substVar (hP : IsTotalDegree d P) (j : Fin m)
    {x : MvPolynomial (Fin m) (MvPolynomial σ K)} (hx : IsTotalDegree 1 x) :
    IsTotalDegree d (Dowlin.substVar j x P) := by
  refine hP.aeval fun i => ?_
  rcases eq_or_ne i j with rfl | hij
  · rwa [update_self]
  · rw [update_of_ne hij]
    exact IsTotalDegree.X i

/-- The divided difference lowers the degree by one. -/
theorem divDiff (hP : IsTotalDegree d P) (j : Fin m) :
    IsTotalDegree (d - 1) (Dowlin.divDiff j P) := fun a b h => by
  have h0 : IsTotalDegree d (MvPolynomial.X j * Dowlin.divDiff j P) := by
    rw [X_mul_divDiff]
    exact hP.sub (hP.substVar j zero)
  have := h0 (Finsupp.single j 1 + a) b (by rwa [coeff_X_mul])
  rw [map_add, Finsupp.degree_single] at this
  omega

end IsTotalDegree

namespace Family

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- A family is graded by `g`. -/
structure IsGraded (F : Family (MvPolynomial σ K) m ι) (g : (Fin m → Bool) → ι → ℤ) : Prop where
  mat : ∀ c x y, IsTotalDegree (g c y - g c x + 1) (F.mat c x y)
  gauge : ∀ c j x,
    IsTotalDegree (g (update c j true) x - g (update c j false) x)
      (C (F.gauge j x) : MvPolynomial (Fin m) (MvPolynomial σ K))
  slope : ∀ j b, IsTotalDegree 1 (C (F.slope j b) : MvPolynomial (Fin m) (MvPolynomial σ K))

/-- The choice of a slot of the crossing `s`. -/
def slotChoice : Bool → Fin 3 → Bool
  | false => ![true, true, false]
  | true => ![false, true, false]

/-- The shift of the grading of a slot of the crossing `s`. -/
def slotShift : Bool → Fin 3 → ℤ
  | false => ![0, -1, 0]
  | true => ![1, 0, 0]

/-- The grading of the resolution at the block `j` of the crossing `s`. -/
def slotGrading (g : (Fin m → Bool) → ι → ℤ) (j : Fin m) (s : Bool) (c : Fin m → Bool)
    (p : Fin 3 × ι) : ℤ :=
  g (update c j (slotChoice s p.1)) p.2 + slotShift s p.1

variable {F : Family (MvPolynomial σ K) m ι} {g : (Fin m → Bool) → ι → ℤ}

/-- The evaluated matrices are graded. -/
theorem IsGraded.evalMat (hF : F.IsGraded g) {κ : MvPolynomial σ K}
    (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K))) (j : Fin m)
    (c : Fin m → Bool) (b : Bool) (x y : ι) :
    IsTotalDegree (g (update c j b) y - g (update c j b) x + 1) (F.evalMat κ j c b x y) :=
  (hF.mat _ x y).substVar j
    ((map_mul C κ (F.slope j !b)).symm ▸ (hκ.mul (hF.slope j !b)).of_eq (zero_add 1))

/-- The map between the two choices preserves the gradings. -/
theorem IsGraded.edgeMap (hF : F.IsGraded g) {κ : MvPolynomial σ K}
    (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K))) (j : Fin m)
    (c : Fin m → Bool) (x y : ι) :
    IsTotalDegree (g (update c j true) y - g (update c j false) x) (F.edgeMap κ j c x y) := by
  have hdiff : ∀ b x y, IsTotalDegree (g (update c j b) y - g (update c j b) x)
      (F.evalDiff κ j c b x y) := fun b x y => by
    have h := ((hF.mat (update c j b) x y).divDiff j).substVar j
      (x := C (κ * F.slope j (!b))) ((map_mul C κ (F.slope j !b)).symm ▸
        (hκ.mul (hF.slope j !b)).of_eq (zero_add 1))
    exact h.of_eq (by ring)
  rw [Family.edgeMap, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine IsTotalDegree.add ?_ ?_
  · rcases eq_or_ne x y with rfl | hxy
    · rw [diagonal_apply_eq]
      exact hF.gauge c j x
    · rw [diagonal_apply_ne _ hxy]
      exact IsTotalDegree.zero
  · refine (hκ.mul (IsTotalDegree.sum (d := g (update c j true) y - g (update c j false) x)
      fun z _ => ?_)).of_eq (zero_add _)
    simp only [mul_diagonal]
    exact (((hdiff false x z).mul (hF.gauge c j z)).mul (hdiff true z y)).of_eq (by ring)

/-- **The resolution at a block is graded.** -/
theorem IsGraded.res (hF : F.IsGraded g) {κ : MvPolynomial σ K}
    (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K))) (j : Fin m) (s : Bool) :
    (F.res κ j s).IsGraded (slotGrading g j s) where
  mat c p q := by
    obtain ⟨a, x⟩ := p
    obtain ⟨b, y⟩ := q
    show IsTotalDegree (slotGrading g j s c (b, y) - slotGrading g j s c (a, x) + 1)
      (F.slotMatrix κ j c s a b x y)
    have he := fun b' => hF.evalMat hκ j c b' x y
    have hF' := hF.edgeMap hκ j c x y
    have h1 : ∀ b' : Bool, IsTotalDegree (g (update c j b') y - g (update c j b') x)
        ((1 : Matrix ι ι (MvPolynomial (Fin m) (MvPolynomial σ K))) x y) := fun b' => by
      rcases eq_or_ne x y with rfl | hxy
      · rw [one_apply_eq]
        exact IsTotalDegree.one.of_eq (sub_self _).symm
      · rw [one_apply_ne hxy]
        exact IsTotalDegree.zero
    unfold slotMatrix
    generalize F.evalMat κ j c = E at he ⊢
    generalize F.edgeMap κ j c = T at hF' ⊢
    generalize (1 : Matrix ι ι (MvPolynomial (Fin m) (MvPolynomial σ K))) = I at h1 ⊢
    cases s <;> fin_cases a <;> fin_cases b <;>
      simp only [ slotGrading, slotChoice, slotShift, Bool.false_eq_true, ↓reduceIte,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val,
        Matrix.of_apply, Matrix.zero_apply, Matrix.neg_apply] <;>
      with_reducible first
      | exact IsTotalDegree.zero
      | refine IsTotalDegree.of_eq (he true) ?_
      | refine IsTotalDegree.of_eq (he false) ?_
      | refine IsTotalDegree.of_eq (he true).neg ?_
      | refine IsTotalDegree.of_eq (he false).neg ?_
      | refine IsTotalDegree.of_eq hF' ?_
      | (refine IsTotalDegree.of_eq (h1 true) ?_; omega)
      | refine IsTotalDegree.of_eq (h1 false) ?_
    all_goals omega
  gauge c i p := by
    obtain ⟨a, x⟩ := p
    show IsTotalDegree _ (C ((if i = j then fun _ => 1 else fun x : Fin 3 × ι => F.gauge i x.2)
      (a, x)))
    rcases eq_or_ne i j with rfl | hij
    · simp only [slotGrading, update_idem, sub_self, if_true, map_one]
      exact IsTotalDegree.one
    · simp only [if_neg hij, slotGrading]
      exact (hF.gauge (update c j (slotChoice s a)) i x).of_eq (by
        simp only [update_comm hij.symm]; ring)
  slope i b := by
    show IsTotalDegree 1 (C (update F.slope j 0 i b))
    rcases eq_or_ne i j with rfl | hij
    · rw [update_self, Pi.zero_apply, map_zero]
      exact IsTotalDegree.zero
    · rw [update_of_ne hij]
      exact hF.slope i b

/-- A renamed family is graded by the renamed grading. -/
theorem IsGraded.reindex (hF : F.IsGraded g) (e : ι ≃ ι') :
    (F.reindex e).IsGraded fun c x => g c (e.symm x) :=
  ⟨fun c _ _ => hF.mat c _ _, fun c j _ => hF.gauge c j _, hF.slope⟩

variable (g) (crossing : Fin m → Bool)

/-- The grading of the resolution at the first `k` blocks. -/
def resGrading (k : ℕ) (h : k ≤ m) (c : Fin m → Bool) (p : (Fin k → Fin 3) × ι) : ℤ :=
  g (fun i => if hi : (i : ℕ) < k then slotChoice (crossing i) (p.1 ⟨i, hi⟩) else c i) p.2 +
    ∑ i, slotShift (crossing (Fin.castLE h i)) (p.1 i)

/-- The grading of the resolution at all blocks. -/
def totalGrading (p : (Fin m → Fin 3) × ι) : ℤ :=
  g (fun i => slotChoice (crossing i) (p.1 i)) p.2 + ∑ i, slotShift (crossing i) (p.1 i)

variable {g}

omit [Fintype ι] [DecidableEq ι] in
/-- The grading after one more resolution. -/
theorem resGrading_succ (k : ℕ) (h : k + 1 ≤ m) (c : Fin m → Bool)
    (p : (Fin (k + 1) → Fin 3) × ι) :
    resGrading g crossing (k + 1) h c p =
      slotGrading (resGrading g crossing k (Nat.le_of_succ_le h)) ⟨k, h⟩ (crossing ⟨k, h⟩) c
        ((slotsEquiv k ι).symm p) := by
  obtain ⟨a, x⟩ := p
  have hsymm : (slotsEquiv k ι).symm (a, x) = (a (Fin.last k), (fun i => a i.castSucc, x)) :=
    rfl
  rw [hsymm]
  simp only [resGrading, slotGrading, Fin.sum_univ_castSucc]
  rw [← add_assoc]
  congr 2
  refine congrArg (g · x) (funext fun i => ?_)
  rcases Nat.lt_trichotomy i k with hi | hi | hi
  · rw [dif_pos (by omega), dif_pos hi]
    rfl
  · obtain rfl : i = ⟨k, h⟩ := Fin.ext hi
    rw [dif_pos (Nat.lt_succ_self k), dif_neg (lt_irrefl k), update_self]
    rfl
  · rw [dif_neg (by omega), dif_neg (by omega),
      update_of_ne fun e => by rw [e] at hi; exact lt_irrefl k hi]

/-- The resolution of the first blocks is graded. -/
theorem IsGraded.resUpTo (hF : F.IsGraded g) {κ : MvPolynomial σ K}
    (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K))) :
    ∀ k (h : k ≤ m), (F.resUpTo κ crossing k h).IsGraded (resGrading g crossing k h)
  | 0, h => by
    have key : resGrading g crossing 0 h =
        fun c p => g c ((Equiv.uniqueProd ι (Fin 0 → Fin 3)).symm.symm p) :=
      funext fun c => funext fun p => by simp [resGrading]
    rw [key]
    exact hF.reindex _
  | k + 1, h => by
    rw [show resGrading g crossing (k + 1) h = fun c p => _ from
      funext₂ fun c p => resGrading_succ crossing k h c p]
    exact ((IsGraded.resUpTo hF hκ k (Nat.le_of_succ_le h)).res hκ ⟨k, h⟩
      (crossing ⟨k, h⟩)).reindex (slotsEquiv k ι)

/-- **The resolution at all blocks lowers the grading by one**, the variables having degree minus
one. -/
theorem IsGraded.total [Fintype σ] (hF : F.IsGraded g) {κ : MvPolynomial σ K}
    (hκ : IsTotalDegree 0 (C κ : MvPolynomial (Fin m) (MvPolynomial σ K))) :
    IsShift (totalGrading g crossing) (totalGrading g crossing) (-1) (F.total κ crossing) := by
  intro x y e he
  have h := (hF.resUpTo crossing hκ m le_rfl).mat crossing x y 0 e (by
    simpa [Family.total, constantCoeff_eq] using he)
  have hg : ∀ p : (Fin m → Fin 3) × ι,
      resGrading g crossing m le_rfl crossing p = totalGrading g crossing p := fun p => by
    simp [resGrading, totalGrading]
  rw [hg, hg, map_zero, Finsupp.degree_eq_sum] at h
  push_cast at h
  omega

end Family

end Dowlin
