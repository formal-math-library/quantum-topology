import Canon.LinearAlgebra.RootSystem.GeneralizedCartan
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Tactic.Linarith

/-!
# Independent simple roots

Simple roots and coroots of a generalised Cartan matrix, with functionals that show that the simple
roots are independent. Weights are ordered by the sums of simple roots.
-/

namespace ComplementaryLemmas.KacMoodyGroup

/-- The difference `b - a` is a positive multiple of `d`. -/
def Along {Y : Type*} [AddCommGroup Y] (d a b : Y) : Prop := ∃ n : ℕ, b = a + (n + 1) • d

instance {Y : Type*} [AddCommGroup Y] (d : Y) : IsTrans Y (Along d) := ⟨by
  rintro a _ _ ⟨n, rfl⟩ ⟨m, rfl⟩
  exact ⟨n + m + 1, by rw [add_assoc, ← add_nsmul]; congr 2; ring⟩⟩

/-- Simple roots and coroots of a generalised Cartan matrix in a group of weights. The functional
`level i` vanishes on the simple root `i` and is one on the others. -/
structure GradedRoots {I : Type*} [DecidableEq I] (A : Matrix I I ℤ) (Y : Type*)
    [AddCommGroup Y] where
  /-- The simple roots. -/
  root : I → Y
  /-- The simple coroots. -/
  coroot : I → Y →+ ℤ
  /-- The sum of the coefficients of all simple roots except one. -/
  level : I → Y →+ ℤ
  isGeneralizedCartan : A.IsGeneralizedCartan
  coroot_root (i j : I) : coroot i (root j) = A i j
  level_root (i j : I) : level i (root j) = if j = i then 0 else 1

namespace GradedRoots

variable {I : Type*} [DecidableEq I] {A : Matrix I I ℤ} {Y : Type*} [AddCommGroup Y]
  (G : GradedRoots A Y)

/-- The difference `y' - y` is a sum of simple roots. -/
def Below (y y' : Y) : Prop := y' - y ∈ AddSubmonoid.closure (Set.range G.root)

variable {G} {y y' y'' : Y}

lemma below_refl (y : Y) : G.Below y y := by
  rw [Below, sub_self]
  exact zero_mem _

lemma below_add_root (y : Y) (i : I) : G.Below y (y + G.root i) := by
  rw [Below, add_sub_cancel_left]
  exact AddSubmonoid.subset_closure ⟨i, rfl⟩

lemma Below.trans (h : G.Below y y') (h' : G.Below y' y'') : G.Below y y'' := by
  rw [Below, ← sub_add_sub_cancel y'' y' y]
  exact add_mem h' h

/-- A sum of simple roots has nonnegative level; if the level is zero, it is a multiple of one
simple root. -/
lemma level_of_mem {d : Y} (h : d ∈ AddSubmonoid.closure (Set.range G.root)) (i : I) :
    0 ≤ G.level i d ∧ (G.level i d = 0 → ∃ n : ℕ, d = n • G.root i) := by
  induction h using AddSubmonoid.closure_induction with
  | mem d hd =>
    obtain ⟨j, rfl⟩ := hd
    rw [G.level_root]
    split_ifs with hj
    · exact ⟨le_rfl, fun _ ↦ ⟨1, by rw [hj, one_nsmul]⟩⟩
    · exact ⟨zero_le_one, fun h ↦ absurd h one_ne_zero⟩
  | zero => exact ⟨(map_zero _).ge, fun _ ↦ ⟨0, (zero_nsmul _).symm⟩⟩
  | add d d' _ _ hd hd' =>
    rw [map_add]
    refine ⟨add_nonneg hd.1 hd'.1, fun h ↦ ?_⟩
    obtain ⟨n, hn⟩ := hd.2 (by linarith [hd.1, hd'.1])
    obtain ⟨m, hm⟩ := hd'.2 (by linarith [hd.1, hd'.1])
    exact ⟨n + m, by rw [add_nsmul, ← hn, ← hm]⟩

lemma Below.level_le (h : G.Below y y') (i : I) : G.level i y ≤ G.level i y' := by
  have := (level_of_mem h i).1
  rw [map_sub] at this
  linarith

lemma Below.eq_add (h : G.Below y y') {i : I} (hi : G.level i y' ≤ G.level i y) :
    ∃ n : ℕ, y' = y + n • G.root i := by
  obtain ⟨n, hn⟩ := (level_of_mem h i).2 (by rw [map_sub]; linarith [h.level_le i])
  exact ⟨n, by rw [← hn, add_sub_cancel]⟩

lemma Below.antisymm (h : G.Below y y') (h' : G.Below y' y) : y = y' := by
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
  · have := h
    rw [Below, Set.range_eq_empty, AddSubmonoid.closure_empty, AddSubmonoid.mem_bot,
      sub_eq_zero] at this
    exact this.symm
  · obtain ⟨n, hn⟩ := h.eq_add (h'.level_le i)
    obtain ⟨m, hm⟩ := h'.eq_add (h.level_le i)
    have h1 := congrArg (G.coroot i) hn
    have h2 := congrArg (G.coroot i) hm
    rw [map_add, map_nsmul, G.coroot_root, G.isGeneralizedCartan.diag, nsmul_eq_mul] at h1 h2
    have h3 : n = 0 := by
      have : (0 : ℤ) ≤ n := n.cast_nonneg
      have : (0 : ℤ) ≤ m := m.cast_nonneg
      have : (n : ℤ) = 0 := by linarith
      exact_mod_cast this
    rw [hn, h3, zero_nsmul, add_zero]

variable (G)

/-- The simple reflection `y ↦ y - α_i^∨(y) α_i`. -/
def reflection (i : I) : AddMonoid.End Y :=
  AddMonoidHom.mk' (fun y ↦ y - G.coroot i y • G.root i) fun y y' ↦ by
    rw [map_add, add_smul, add_sub_add_comm]

lemma reflection_apply (i : I) (y : Y) : G.reflection i y = y - G.coroot i y • G.root i := rfl

/-- The simple reflections are involutions. -/
lemma reflection_reflection (i : I) (y : Y) : G.reflection i (G.reflection i y) = y := by
  rw [reflection_apply, reflection_apply, map_sub, map_zsmul, G.coroot_root,
    G.isGeneralizedCartan.diag, sub_sub, ← add_smul, smul_eq_mul]
  convert sub_zero y using 2
  convert zero_smul ℤ (G.root i) using 2
  ring

/-- The weight `b` is higher than `a` for the functional `level i`. -/
def LevelLT (i : I) (a b : Y) : Prop := G.level i a < G.level i b

/-- The difference `b - a` is a sum of simple roots, but not a multiple of the simple root `i`. -/
def Outside (i : I) (a b : Y) : Prop := G.Below a b ∧ G.level i a < G.level i b

/-- The difference `b - a` is a nonzero sum of simple roots. -/
def StrictlyBelow (a b : Y) : Prop := G.Below a b ∧ a ≠ b

instance (i : I) : IsTrans Y (G.LevelLT i) := ⟨fun _ _ _ h h' ↦ h.trans h'⟩

instance (i : I) : IsTrans Y (G.Outside i) := ⟨fun _ _ _ h h' ↦ ⟨h.1.trans h'.1, h.2.trans h'.2⟩⟩

instance : IsTrans Y G.StrictlyBelow :=
  ⟨fun _ _ _ h h' ↦ ⟨h.1.trans h'.1, fun h'' ↦ h'.2 (h'.1.antisymm (h'' ▸ h.1))⟩⟩

variable {G}

lemma strictlyBelow_of_along {i : I} {a b : Y} (h : Along (G.root i) a b) :
    G.StrictlyBelow a b := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨?_, fun h ↦ ?_⟩
  · rw [Below, add_sub_cancel_left]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) _
  · have h1 := congrArg (G.coroot i) h
    rw [map_add, map_nsmul, G.coroot_root, G.isGeneralizedCartan.diag, nsmul_eq_mul] at h1
    push_cast at h1
    linarith

lemma level_eq_of_along {i : I} {a b : Y} (h : Along (G.root i) a b) :
    G.level i b = G.level i a := by
  obtain ⟨n, rfl⟩ := h
  rw [map_add, map_nsmul, G.level_root, if_pos rfl, smul_zero, add_zero]

lemma StrictlyBelow.along {i : I} {a b : Y} (h : G.StrictlyBelow a b)
    (hi : G.level i b ≤ G.level i a) : Along (G.root i) a b := by
  obtain ⟨n, hn⟩ := h.1.eq_add hi
  cases n with
  | zero => exact absurd (by rw [hn, zero_nsmul, add_zero]) h.2
  | succ n => exact ⟨n, hn⟩

end GradedRoots

end ComplementaryLemmas.KacMoodyGroup
