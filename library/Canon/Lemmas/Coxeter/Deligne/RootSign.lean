import Canon.Coxeter.TitsCone
import Canon.GroupTheory.Coxeter.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.GroupTheory.Coxeter.Length

/-!
# Signs of the roots in the canonical representation

For a Coxeter matrix `M` the root `w⁻¹ e_s` has non-negative coordinates when `s` is not a left
descent of `w` and non-positive ones when it is. The proof strips the longest alternating prefix
in two generators and computes in the dihedral subgroup.

* `CoxeterMatrix.altWord`: the alternating word that starts with a given letter.
* `CoxeterMatrix.exists_altWord_prefix`: stripping of the descents in two generators.
* `CoxeterMatrix.root_nonneg`, `CoxeterMatrix.root_nonpos`: the signs of the roots.
* `CoxeterMatrix.dualTitsRepresentation_apply`: the action on `V*` evaluates on roots.
-/

namespace CoxeterMatrix

variable {B : Type*} (M : CoxeterMatrix B)

/-- The alternating word of length `k` in `s` and `t` that starts with `s`. -/
def altWord : B → B → ℕ → List B
  | _, _, 0 => []
  | s, t, k + 1 => s :: altWord t s k

/-- The alternating word of length `k` has `k` letters. -/
theorem length_altWord (s t : B) (k : ℕ) : (altWord s t k).length = k := by
  induction k generalizing s t with
  | zero => rfl
  | succ k ih => simp [altWord, ih]

/-- The alternating word that starts with `s` is one of the two that end with a given letter. -/
theorem altWord_eq_alternatingWord (s t : B) (k : ℕ) :
    altWord s t k = if Even k then CoxeterSystem.alternatingWord s t k
      else CoxeterSystem.alternatingWord t s k := by
  induction k generalizing s t with
  | zero => simp [altWord, CoxeterSystem.alternatingWord]
  | succ k ih =>
    rw [altWord, ih t s]
    by_cases h : Even k
    · simp [h, CoxeterSystem.alternatingWord_succ' t s k, Nat.even_add_one]
    · simp [h, CoxeterSystem.alternatingWord_succ' s t k, Nat.even_add_one]

/-- A map satisfying the braid relations takes equal products on the two alternating words of
length `M s t` that start with `s` and with `t`. -/
theorem prod_map_altWord_comm {G : Type*} [Monoid G] {f : B → G} (hf : M.BraidRelationsHold f)
    (s t : B) :
    ((altWord s t (M s t)).map f).prod = ((altWord t s (M s t)).map f).prod := by
  have h := hf s t
  simp only [CoxeterSystem.braidWord, M.symmetric t s] at h
  rw [altWord_eq_alternatingWord, altWord_eq_alternatingWord]
  by_cases he : Even (M s t)
  · simpa [he] using h
  · simpa [he] using h.symm

/-- The simple reflections satisfy the braid relations. -/
theorem simple_braidRelationsHold : M.BraidRelationsHold M.simple := fun i j => by
  simpa only [CoxeterSystem.wordProd, toCoxeterSystem_simple] using
    M.toCoxeterSystem.wordProd_braidWord_eq i j

/-- Left descents of `w` in `{s, t}` can be stripped off as an alternating prefix starting with
any given one of them, until none is left. -/
theorem exists_altWord_prefix (w : M.Group) (s t : B)
    (h : ¬M.toCoxeterSystem.IsLeftDescent w t) :
    ∃ (k : ℕ) (w' : M.Group), w = M.toCoxeterSystem.wordProd (altWord s t k) * w' ∧
      M.toCoxeterSystem.length w = k + M.toCoxeterSystem.length w' ∧
      ¬M.toCoxeterSystem.IsLeftDescent w' s ∧ ¬M.toCoxeterSystem.IsLeftDescent w' t := by
  set cs := M.toCoxeterSystem
  induction hn : cs.length w using Nat.strong_induction_on generalizing w s t with
  | _ n ih =>
    by_cases hs : cs.IsLeftDescent w s
    · have hl := cs.isLeftDescent_iff.1 hs
      obtain ⟨k, w', hw, hl', h1, h2⟩ := ih _ (hn ▸ hs) (cs.simple s * w) t s
        (cs.isLeftDescent_iff_not_isLeftDescent_mul.1 hs) rfl
      refine ⟨k + 1, w', ?_, by omega, h2, h1⟩
      rw [altWord, CoxeterSystem.wordProd_cons, mul_assoc, ← hw,
        cs.simple_mul_simple_cancel_left]
    · exact ⟨0, w, by simp [altWord], by simp [hn], hs, h⟩

/-- An alternating word splits into two alternating words. -/
theorem exists_altWord_add (s t : B) (a j : ℕ) :
    ∃ p q : B, altWord s t (a + j) = altWord s t a ++ altWord p q j := by
  induction a generalizing s t with
  | zero => exact ⟨s, t, by simp [altWord]⟩
  | succ a iha =>
    obtain ⟨p, q, hpq⟩ := iha t s
    exact ⟨p, q, by rw [Nat.succ_add, altWord, hpq, altWord, List.cons_append]⟩

/-- An element with a reduced alternating prefix of length at least `M s t` that starts with `t`
has the left descent `s` too. -/
theorem isLeftDescent_of_altWord_prefix (w w' : M.Group) (s t : B) (k : ℕ) (h0 : M s t ≠ 0)
    (hle : M s t ≤ k) (hwk : w = M.toCoxeterSystem.wordProd (altWord t s k) * w')
    (hlen : M.toCoxeterSystem.length w = k + M.toCoxeterSystem.length w') :
    M.toCoxeterSystem.IsLeftDescent w s := by
  set cs := M.toCoxeterSystem with hcs
  obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero h0
  obtain ⟨p, q, hpq⟩ := exists_altWord_add t s (M s t) (k - M s t)
  rw [Nat.add_sub_cancel' hle] at hpq
  have hbr : cs.wordProd (altWord t s (M s t)) = cs.wordProd (altWord s t (M s t)) := by
    simp only [CoxeterSystem.wordProd, hcs, toCoxeterSystem_simple]
    exact (M.prod_map_altWord_comm M.simple_braidRelationsHold s t).symm
  have hw2 : cs.simple s * w =
      cs.wordProd (altWord t s m') * (cs.wordProd (altWord p q (k - M s t)) * w') := by
    rw [hwk, hpq, CoxeterSystem.wordProd_append, hbr, hm', altWord,
      CoxeterSystem.wordProd_cons]
    simp only [mul_assoc, cs.simple_mul_simple_cancel_left]
  change cs.length (cs.simple s * w) < cs.length w
  rw [hw2]
  calc _ ≤ cs.length (cs.wordProd (altWord t s m')) +
        (cs.length (cs.wordProd (altWord p q (k - M s t))) + cs.length w') :=
        (cs.length_mul_le _ _).trans (by gcongr; exact cs.length_mul_le _ _)
    _ ≤ m' + ((k - M s t) + cs.length w') := by
        gcongr <;> exact (cs.length_wordProd_le _).trans_eq (length_altWord _ _ _)
    _ < cs.length w := by omega

variable [Fintype B] [DecidableEq B]

/-- The action of a generator on `V`, coordinate by coordinate. -/
theorem titsRepresentation_simple_apply' (s r : B) (v : B → ℝ) :
    M.titsRepresentation (M.simple s) v r =
      v r - if r = s then ∑ q, v q * M.geometricCartanMatrix q s else 0 := by
  have h : M.titsRepresentation (M.simple s) v =
      Finsupp.linearEquivFunOnFinite ℝ ℝ B
        (M.geometricReflection s ((Finsupp.linearEquivFunOnFinite ℝ ℝ B).symm v)) := by
    rw [← CoxeterSystem.lift_apply_simple M.toCoxeterSystem M.isLiftable_geometricReflection s,
      M.toCoxeterSystem_simple]
    rfl
  rw [h]
  simp [geometricReflection, Module.preReflection_apply, geometricRoot, Finsupp.single_apply,
    Finsupp.linearCombination_apply, Finsupp.sum_fintype, eq_comm]

/-- The root `w⁻¹ e_s`, in coordinates. -/
noncomputable def root (w : M.Group) (s : B) : B → ℝ :=
  M.titsRepresentation w⁻¹ (Pi.single s 1)

omit [Fintype B] [DecidableEq B] in
/-- The diagonal entries of the geometric Cartan matrix are `2`. -/
theorem geometricCartanMatrix_self (s : B) : M.geometricCartanMatrix s s = 2 := by
  simp [geometricCartanMatrix]

omit [Fintype B] [DecidableEq B] in
/-- The geometric Cartan matrix is symmetric. -/
theorem geometricCartanMatrix_comm (s t : B) :
    M.geometricCartanMatrix t s = M.geometricCartanMatrix s t := by
  simp [geometricCartanMatrix, M.symmetric t s]

/-- A generator negates its own root. -/
theorem root_simple_mul_self (w : M.Group) (s : B) : M.root (M.simple s * w) s = -M.root w s := by
  have h : M.titsRepresentation (M.simple s) (Pi.single s 1) = -Pi.single s 1 := by
    funext r
    rw [M.titsRepresentation_simple_apply' s r]
    by_cases hr : r = s
    · subst hr
      simp [Pi.single_apply, geometricCartanMatrix_self]
      norm_num
    · simp [hr]
  have hinv : (M.simple s)⁻¹ = M.simple s := by simpa using M.toCoxeterSystem.inv_simple s
  rw [root, mul_inv_rev, hinv, map_mul, Module.End.mul_apply, h, map_neg]
  rfl

omit [Fintype B] [DecidableEq B] in
/-- The coefficients met along a dihedral orbit of a root. -/
theorem exists_dihedral_coeffs (s t : B) (hst : s ≠ t) :
    ∃ b : ℕ → ℝ, b 0 = 0 ∧ b 1 = 1 ∧
      (∀ n, b (n + 2) = -M.geometricCartanMatrix s t * b (n + 1) - b n) ∧
      ∀ n, M s t = 0 ∨ n ≤ M s t → 0 ≤ b n := by
  by_cases h0 : M s t = 0
  · exact ⟨fun n => n, by simp, by simp,
      fun n => by simp [geometricCartanMatrix, h0]; ring, fun n _ => by positivity⟩
  have h2 : 2 ≤ M s t := by have := M.off_diagonal s t hst; omega
  set m : ℕ := M s t with hm
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  set θ : ℝ := Real.pi / m with hθ
  have hθ0 : 0 < θ := by positivity
  have hθπ : θ < Real.pi := by
    rw [hθ, div_lt_iff₀ hmpos]
    nlinarith [Real.pi_pos, show (2 : ℝ) ≤ m by exact_mod_cast h2]
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθπ
  refine ⟨fun n => Real.sin (n * θ) / Real.sin θ, by simp, by simp [hsin.ne'], fun n => ?_, ?_⟩
  · have hc : M.geometricCartanMatrix s t = -2 * Real.cos θ := by
      simp [geometricCartanMatrix, ← hm, h0, hθ]
    rw [hc]
    push_cast
    rw [show ((n : ℝ) + 2) * θ = ((n : ℝ) + 1) * θ + θ by ring,
      show (n : ℝ) * θ = ((n : ℝ) + 1) * θ - θ by ring, Real.sin_add, Real.sin_sub]
    field_simp
    ring
  · rintro n (h | h)
    · exact absurd h h0
    · refine div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_) hsin.le
      have hn : (n : ℝ) ≤ m := by exact_mod_cast h
      calc (n : ℝ) * θ ≤ m * θ := by gcongr
        _ = Real.pi := by rw [hθ]; field_simp

/-- A dihedral prefix shorter than `M s t` not starting with `s` sends `e_s` to a non-negative
combination of `e_s` and `e_t`. -/
theorem exists_root_altWord (s t : B) (hst : s ≠ t) (k : ℕ) (hk : M s t = 0 ∨ k < M s t) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
      M.root (M.toCoxeterSystem.wordProd (altWord t s k)) s =
        x • Pi.single s 1 + y • Pi.single t 1 := by
  obtain ⟨b, hb0, hb1, hb, hbn⟩ := M.exists_dihedral_coeffs s t hst
  suffices H : ∀ k j (s' t' : B), (s' = s ∧ t' = t ∨ s' = t ∧ t' = s) →
      (M s t = 0 ∨ j + 1 + k ≤ M s t) →
      ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧
        M.titsRepresentation (M.toCoxeterSystem.wordProd (altWord t' s' k))⁻¹
            (b (j + 1) • Pi.single s' 1 + b j • Pi.single t' 1) =
          x • Pi.single s 1 + y • Pi.single t 1 by
    obtain ⟨x, y, hx, hy, h⟩ := H k 0 s t (Or.inl ⟨rfl, rfl⟩) (by omega)
    exact ⟨x, y, hx, hy, by simpa [hb0, hb1, root] using h⟩
  intro k
  induction k with
  | zero =>
    intro j s' t' hp hj
    have h1 : 0 ≤ b (j + 1) := hbn _ (by omega)
    have h2 : 0 ≤ b j := hbn _ (by omega)
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨_, _, h1, h2, by simp [altWord]⟩
    · exact ⟨_, _, h2, h1, by simp [altWord, add_comm]⟩
  | succ k ih =>
    intro j s' t' hp hj
    obtain ⟨x, y, hx, hy, h⟩ := ih (j + 1) t' s'
      (by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp) (by omega)
    refine ⟨x, y, hx, hy, ?_⟩
    rw [altWord, CoxeterSystem.wordProd_cons, mul_inv_rev, CoxeterSystem.inv_simple, map_mul,
      Module.End.mul_apply, ← h]
    congr 1
    have hne : s' ≠ t' := by rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hst, hst.symm]
    have hc : M.geometricCartanMatrix s' t' = M.geometricCartanMatrix s t := by
      rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [geometricCartanMatrix_comm]
    funext r
    rw [M.toCoxeterSystem_simple, M.titsRepresentation_simple_apply' t' r]
    by_cases hr : r = t'
    · subst hr
      simp [Finset.sum_add_distrib, add_mul, Pi.single_apply,
        geometricCartanMatrix_self, hb, hne.symm, hc]
      ring
    · simp [hr, Pi.single_apply, add_comm]

/-- The root of a product is the root of the first factor moved by the second. -/
theorem root_mul (w w' : M.Group) (s : B) :
    M.root (w * w') s = M.titsRepresentation w'⁻¹ (M.root w s) := by
  rw [root, root, mul_inv_rev, map_mul, Module.End.mul_apply]

/-- The root `w⁻¹ e_s` has non-negative coordinates when `s` is not a left descent of `w`. -/
theorem root_nonneg (w : M.Group) (s : B) (h : ¬M.toCoxeterSystem.IsLeftDescent w s) :
    0 ≤ M.root w s := by
  induction hn : M.toCoxeterSystem.length w using Nat.strong_induction_on generalizing w s with
  | _ n ih =>
    by_cases hw : w = 1
    · subst hw
      simp [root, Pi.single_nonneg]
    obtain ⟨t, ht⟩ := M.toCoxeterSystem.exists_leftDescent_of_ne_one hw
    have hst : s ≠ t := by rintro rfl; exact h ht
    obtain ⟨k, w', hwk, hlen, ht', hs'⟩ := M.exists_altWord_prefix w t s h
    have hk0 : k ≠ 0 := by
      rintro rfl
      simp [altWord] at hwk
      exact ht' (hwk ▸ ht) |>.elim
    have hkm : M s t = 0 ∨ k < M s t := by
      by_contra hc
      obtain ⟨hm0, hle⟩ := not_or.1 hc
      exact h (M.isLeftDescent_of_altWord_prefix w w' s t k hm0 (not_lt.1 hle) hwk hlen)
    obtain ⟨x, y, hx, hy, hroot⟩ := M.exists_root_altWord s t hst k hkm
    have hlt : M.toCoxeterSystem.length w' < n := by omega
    rw [hwk, M.root_mul, hroot, map_add, map_smul, map_smul]
    exact add_nonneg (smul_nonneg hx (ih _ hlt w' s hs' rfl))
      (smul_nonneg hy (ih _ hlt w' t ht' rfl))

/-- The root `w⁻¹ e_s` has non-positive coordinates when `s` is a left descent of `w`. -/
theorem root_nonpos (w : M.Group) (s : B) (h : M.toCoxeterSystem.IsLeftDescent w s) :
    M.root w s ≤ 0 := by
  have h' := M.root_nonneg _ s (M.toCoxeterSystem.isLeftDescent_iff_not_isLeftDescent_mul.1 h)
  rw [M.toCoxeterSystem_simple, M.root_simple_mul_self] at h'
  exact neg_nonneg.1 h'

/-- Roots are not zero. -/
theorem root_ne_zero (w : M.Group) (s : B) : M.root w s ≠ 0 := by
  intro h
  have := congrArg (M.titsRepresentation w) h
  rw [root, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, map_zero] at this
  simpa using congrFun this s

omit [Fintype B] [DecidableEq B] in
/-- A generator acts on `V*` by subtracting the multiple of its row. -/
theorem dualTitsRepresentation_simple_apply' (s r : B) (f : B → ℝ) :
    M.dualTitsRepresentation (M.simple s) f r = f r - M.geometricCartanMatrix r s * f s := by
  have hinv : (M.simple s)⁻¹ = M.simple s := by simpa using M.toCoxeterSystem.inv_simple s
  have h : M.dualTitsRepresentation (M.simple s) f r =
      Finsupp.llift ℝ ℝ ℝ B f (M.geometricReflection s (Finsupp.single r 1)) := by
    rw [← CoxeterSystem.lift_apply_simple M.toCoxeterSystem M.isLiftable_geometricReflection s,
      M.toCoxeterSystem_simple]
    change Finsupp.llift ℝ ℝ ℝ B f (M.geometricRepresentation M.toCoxeterSystem
      M.isLiftable_geometricReflection (M.simple s)⁻¹ (Finsupp.single r 1)) = _
    rw [hinv]
    rfl
  rw [h, show M.geometricReflection s (Finsupp.single r 1) =
      Finsupp.single r 1 - M.geometricCartanMatrix r s • Finsupp.single s 1 by
    simp [geometricReflection, Module.preReflection_apply, geometricRoot], map_sub, map_smul]
  simp [Finsupp.llift_apply, Finsupp.lift_apply]

/-- The action on `V*` evaluates on the roots: `(w f)(e_s) = f (w⁻¹ e_s)`. -/
theorem dualTitsRepresentation_apply (w : M.Group) (f : B → ℝ) (s : B) :
    M.dualTitsRepresentation w f s = ∑ r, M.root w s r * f r := by
  have hpair : ∀ (g : M.Group) (f v : B → ℝ),
      ∑ r, M.dualTitsRepresentation g f r * v r =
        ∑ r, f r * M.titsRepresentation g⁻¹ v r := by
    intro g
    induction g using M.toCoxeterSystem.simple_induction_left with
    | one => simp
    | mul_simple_left g i ih =>
      intro f v
      have hinv : (M.simple i)⁻¹ = M.simple i := by simpa using M.toCoxeterSystem.inv_simple i
      rw [M.toCoxeterSystem_simple, mul_inv_rev, hinv, map_mul, map_mul]
      simp only [Module.End.mul_apply]
      rw [← ih]
      simp only [M.dualTitsRepresentation_simple_apply' i, M.titsRepresentation_simple_apply' i,
        mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun r _ => by ring
  have h := hpair w f (Pi.single s 1)
  simpa [root, Pi.single_apply, mul_comm] using h

end CoxeterMatrix
