import Mathlib.GroupTheory.Finiteness
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.LeastGreatest
import Mathlib.Algebra.Module.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integer-valued sublinear functions on abelian groups

An integer-valued function `q` on an abelian group is *sublinear* here if it is subadditive and
commutes with multiplication by natural numbers.  On a finitely generated group such a function
is the maximum of the finitely many homomorphisms to `ℤ` below it.  This is the algebraic core of
the theorem that a seminorm with integral values on a lattice has a rational polyhedron as unit
ball.

The proof passes from `q` to its derivative in the direction `v`, namely the eventual value of
`m ↦ q (m • v + w) - m * q v`.  It is again integral and sublinear, lies below `q`, and is linear
along `v`; doing this for each generator in turn leaves a homomorphism.

## Main results

* `IntegralSublinear.exists_addMonoidHom_le`: a supporting integral homomorphism at any element.
* `IntegralSublinear.finite_setOf_le`: there are finitely many homomorphisms below `q`.
* `IntegralSublinear.exists_finset_sup_natAbs`: a symmetric such function with natural values is
  the maximum of finitely many absolute values of homomorphisms.
-/

namespace IntegralSublinear

variable {A : Type*} [AddCommGroup A]

/-- A sublinear integer-valued function `q` on an abelian group has, in every direction `v`, a
derivative: an integral sublinear function below `q` that is linear along `v`, has the same
value at `v`, and is linear wherever `q` is. -/
theorem exists_derivative {q : A → ℤ} (hadd : ∀ a b, q (a + b) ≤ q a + q b)
    (hsmul : ∀ (n : ℕ) a, q (n • a) = n * q a) (v : A) :
    ∃ r : A → ℤ, (∀ a b, r (a + b) ≤ r a + r b) ∧ (∀ (n : ℕ) a, r (n • a) = n * r a) ∧
      (∀ a, r a ≤ q a) ∧ r v = q v ∧ r (-v) = -q v ∧
      ∀ a, q a + q (-a) = 0 → r a + r (-a) = 0 := by
  have hanti : ∀ a, Antitone fun m : ℕ ↦ q (m • v + a) - m * q v := by
    intro a
    refine antitone_nat_of_succ_le fun m ↦ ?_
    have h := hadd v (m • v + a)
    rw [← add_assoc, ← succ_nsmul'] at h
    push_cast
    linarith
  have hlow : ∀ a (m : ℕ), -q (-a) ≤ q (m • v + a) - m * q v := by
    intro a m
    have h := hadd (m • v + a) (-a)
    rw [add_neg_cancel_right, hsmul] at h
    linarith
  have hev : ∀ a, ∃ (c : ℤ) (N : ℕ), ∀ m, N ≤ m → q (m • v + a) - m * q v = c := by
    intro a
    obtain ⟨c, ⟨N, hN⟩, hc⟩ := Int.exists_least_of_bdd
      (P := fun c ↦ ∃ m : ℕ, q (m • v + a) - m * q v = c)
      ⟨-q (-a), fun c ⟨m, hm⟩ ↦ hm ▸ hlow a m⟩ ⟨_, 0, rfl⟩
    exact ⟨c, N, fun m hm ↦ le_antisymm (hN ▸ hanti a hm) (hc _ ⟨m, rfl⟩)⟩
  choose r N hr using hev
  have hq0 : q 0 = 0 := by simpa using hsmul 0 v
  have hle : ∀ a, r a ≤ q a := by
    intro a
    simpa [← hr a (N a) le_rfl] using hanti a (Nat.zero_le (N a))
  have hradd : ∀ a b, r (a + b) ≤ r a + r b := by
    intro a b
    rw [← hr (a + b) (N a + N b + N (a + b) + (N a + N b + N (a + b))) (by omega),
      ← hr a (N a + N b + N (a + b)) (by omega), ← hr b (N a + N b + N (a + b)) (by omega)]
    have h := hadd ((N a + N b + N (a + b)) • v + a) ((N a + N b + N (a + b)) • v + b)
    rw [add_add_add_comm, ← add_nsmul] at h
    push_cast at h ⊢
    linarith
  refine ⟨r, hradd, fun n a ↦ ?_, hle, ?_, ?_, fun a ha ↦ le_antisymm ?_ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [zero_nsmul, Nat.cast_zero, zero_mul, ← hr 0 (N 0) le_rfl, add_zero, hsmul, sub_self]
    · have hk : N a + N (n • a) ≤ n * (N a + N (n • a)) := Nat.le_mul_of_pos_left _ hn
      rw [← hr (n • a) (n * (N a + N (n • a))) (by omega), ← hr a (N a + N (n • a)) (by omega),
        mul_nsmul', ← nsmul_add, hsmul]
      push_cast
      ring
  · rw [← hr v (N v) le_rfl, ← succ_nsmul, hsmul]
    push_cast
    ring
  · rw [← hr (-v) (N (-v) + 1) (by omega), succ_nsmul, add_neg_cancel_right, hsmul]
    push_cast
    ring
  · linarith [hle a, hle (-a)]
  · have h := hradd a (-a)
    rw [add_neg_cancel] at h
    have h0 : r 0 = 0 := by rw [← hr 0 (N 0) le_rfl, add_zero, hsmul, sub_self]
    linarith

/-- A sublinear integer-valued function on a finitely generated abelian group has, at every
element `v`, a supporting homomorphism to `ℤ`. -/
theorem exists_addMonoidHom_le [AddGroup.FG A] {q : A → ℤ}
    (hadd : ∀ a b, q (a + b) ≤ q a + q b) (hsmul : ∀ (n : ℕ) a, q (n • a) = n * q a) (v : A) :
    ∃ f : A →+ ℤ, (∀ a, f a ≤ q a) ∧ f v = q v := by
  classical
  obtain ⟨S, hS⟩ := AddGroup.fg_def.1 (inferInstance : AddGroup.FG A)
  have key : ∀ T : Finset A, ∃ r : A → ℤ, (∀ a b, r (a + b) ≤ r a + r b) ∧
      (∀ (n : ℕ) a, r (n • a) = n * r a) ∧ (∀ a, r a ≤ q a) ∧ r v = q v ∧
      (r v + r (-v) = 0) ∧ ∀ a ∈ T, r a + r (-a) = 0 := by
    intro T
    induction T using Finset.induction with
    | empty =>
      obtain ⟨r, h1, h2, h3, h4, h5, -⟩ := exists_derivative hadd hsmul v
      exact ⟨r, h1, h2, h3, h4, by omega, by simp⟩
    | @insert x T _ ih =>
      obtain ⟨r, h1, h2, h3, h4, h5, h6⟩ := ih
      obtain ⟨s, g1, g2, g3, g4, g5, g6⟩ := exists_derivative h1 h2 x
      have hv := g6 v h5
      refine ⟨s, g1, g2, fun a ↦ (g3 a).trans (h3 a), ?_, hv, ?_⟩
      · have := g3 v
        have := g3 (-v)
        omega
      · simp only [Finset.mem_insert, forall_eq_or_imp]
        exact ⟨by omega, fun a ha ↦ g6 a (h6 a ha)⟩
  obtain ⟨r, h1, h2, h3, h4, -, h6⟩ := key S
  have h0 : r 0 = 0 := by simpa using h2 0 v
  have hlin : ∀ x : A, r x + r (-x) = 0 := by
    intro x
    have hx : x ∈ AddSubgroup.closure (S : Set A) := hS ▸ AddSubgroup.mem_top x
    induction hx using AddSubgroup.closure_induction with
    | mem y hy => exact h6 y hy
    | zero => simp [h0]
    | add y z _ _ hy hz =>
      have := h1 y z
      have := h1 (-y) (-z)
      have := h1 (y + z) (-(y + z))
      rw [add_neg_cancel, h0] at this
      rw [neg_add] at this ⊢
      omega
    | neg y _ hy => rw [neg_neg]; omega
  refine ⟨AddMonoidHom.mk' r fun a b ↦ le_antisymm (h1 a b) ?_, h3, h4⟩
  have := h1 (a + b) (-b)
  rw [add_neg_cancel_right] at this
  linarith [hlin b]

/-- Only finitely many homomorphisms to `ℤ` lie below a given function on a finitely generated
abelian group. -/
theorem finite_setOf_le [AddGroup.FG A] (q : A → ℤ) :
    {f : A →+ ℤ | ∀ a, f a ≤ q a}.Finite := by
  obtain ⟨S, hS⟩ := AddGroup.fg_def.1 (inferInstance : AddGroup.FG A)
  refine Set.Finite.of_finite_image (f := fun f (s : S) ↦ f s)
    ((Set.Finite.pi fun s : S ↦ Set.finite_Icc (-q (-(s : A))) (q s)).subset ?_) ?_
  · rintro _ ⟨f, hf, rfl⟩ s -
    exact ⟨by simpa using neg_le_neg (hf (-(s : A))), hf s⟩
  · intro f _ g _ hfg
    exact AddMonoidHom.eq_of_eqOn_dense hS fun x hx ↦ congrFun hfg ⟨x, hx⟩

/-- A function with natural values on a finitely generated abelian group which is subadditive and
absolutely homogeneous over `ℤ` is the maximum of the absolute values of finitely many
homomorphisms to `ℤ`. -/
theorem exists_finset_sup_natAbs [AddGroup.FG A] {q : A → ℕ}
    (hadd : ∀ a b, q (a + b) ≤ q a + q b) (hsmul : ∀ (n : ℤ) a, q (n • a) = n.natAbs * q a) :
    ∃ B : Finset (A →+ ℤ), B.Nonempty ∧ ∀ a, q a = B.sup fun f ↦ (f a).natAbs := by
  have hsmul' : ∀ (n : ℕ) a, ((q (n • a) : ℕ) : ℤ) = n * (q a : ℤ) := by
    intro n a
    have := hsmul n a
    rw [natCast_zsmul, Int.natAbs_natCast] at this
    exact_mod_cast this
  have hadd' : ∀ a b, ((q (a + b) : ℕ) : ℤ) ≤ (q a : ℤ) + q b := fun a b ↦ mod_cast hadd a b
  have hfin := finite_setOf_le fun a ↦ (q a : ℤ)
  refine ⟨hfin.toFinset, ?_, fun a ↦ le_antisymm ?_ (Finset.sup_le ?_)⟩
  · obtain ⟨f, hf, -⟩ := exists_addMonoidHom_le hadd' hsmul' (0 : A)
    exact ⟨f, hfin.mem_toFinset.2 hf⟩
  · obtain ⟨f, hf, hfa⟩ := exists_addMonoidHom_le hadd' hsmul' a
    exact le_trans (by omega) (Finset.le_sup (f := fun f ↦ (f a).natAbs) (hfin.mem_toFinset.2 hf))
  · intro f hf
    rw [hfin.mem_toFinset] at hf
    have := hsmul (-1) a
    rw [neg_one_zsmul] at this
    have h1 := hf a
    have h2 := hf (-a)
    rw [map_neg] at h2
    simp only [Int.natAbs_neg, Int.natAbs_one, one_mul] at this
    omega

end IntegralSublinear
