/-
Tests for the statistics of the ends of strings.
-/
import Canon.Lemmas.FusionTheory.Cyclic
import Canon.Lemmas.FusionTheory.PointedBraiding
import Canon.Lemmas.FusionTheory.SemionBraiding
import Canon.FurtherTheorems.WalkerWang.Statistics

/-!
# Tests for the statistics of the ends of strings

* For every fusion theory there are strings with its fusion statistics, and for every braiding of it
  independent strings with its braiding statistics.
* Independent strings have the statistics of at most one braiding. If they change their places, then
  they have those of the reversed braiding.
* Two operators are strings of semions exactly when their two orders differ by the phase `i`. The
  clock and the shift matrix of order four are such operators; operators that anticommute are not.
* Two operators are strings of abelian anyons exactly when their two orders differ by the phase with
  which the anyons are exchanged.
* An operator is a string of the boson of order two exactly when its square is one, and never one of
  the semion, whose strings see the labels where they end.
* The phases of the cocycle of a group of order three give strings with the fusion statistics of the
  theory with these associativity relations, and the conjugate phases do not.
-/

namespace FurtherTheorems.WalkerWang.StatisticsSanity

open FusionTheory Matrix

universe u

section General

variable {M A : Type*} [Fintype M] [DecidableEq M] {T : FusionTheory M} [Ring A] [Algebra ℂ A]
  {s t : M} {W : (Σ x y, T.V s x y) → A} {W' : (Σ x y, T.V t x y) → A}

/-- The strings along a path of length zero have the fusion statistics of every fusion theory. -/
theorem hasFusionStatistics_point (T : FusionTheory M) :
    HasFusionStatistics (T := T) fun _ κ ι => if κ = ι then (1 : ℂ) else 0 := by
  intro t s p x u ν χ x' y' u' k j
  simp only [joinedOp, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : x' = x ∧ u' = u
  · obtain ⟨rfl, rfl⟩ := h
    rw [Finset.sum_eq_single ⟨y', k, j⟩ ?_ (by simp), Finset.sum_eq_single χ ?_ (by simp)]
    · simp
    · intro χ' _ hne
      exact if_neg fun h => hne (by simpa using h)
    · rintro ⟨y, k', j'⟩ _ hne
      refine ite_eq_right_iff.2 fun h1 => ite_eq_right_iff.2 fun h2 => absurd ?_ hne
      simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h1 h2
      obtain ⟨rfl, h1⟩ := h1
      simp_all
  · have key : ∀ {a b c b' c' : M} {i : T.V a b c} {i' : T.V a b' c'},
        (⟨b, c, i⟩ : Σ b c, T.V a b c) = ⟨b', c', i'⟩ → b = b' ∧ c = c' := fun h =>
      ⟨congrArg (·.1) h, congrArg (·.2.1) h⟩
    rw [Finset.sum_eq_zero fun r _ => ?_,
      Finset.sum_eq_zero fun χ' _ => if_neg fun h1 => h (key h1)]
    refine ite_eq_right_iff.2 fun h1 => ite_eq_right_iff.2 fun h2 => ?_
    exact absurd ⟨(key h1).1, (key h2).2⟩ h

/-- If the products of two strings are independent, then so are those with one total charge. -/
theorem linearIndependent_joinedOp {p x u : M} (χ : T.V p x u)
    (h : LinearIndependent ℂ fun r : Σ y, T.V t y u × T.V s x y =>
      W' ⟨r.1, u, r.2.1⟩ * W ⟨x, r.1, r.2.2⟩) :
    LinearIndependent ℂ fun ν => joinedOp W' W ν χ := by
  refine Fintype.linearIndependent_iff.2 fun g hg ν₀ => ?_
  have h := Fintype.linearIndependent_iff.1 h (fun r => ∑ ν, g ν * T.F t s x u ⟨p, ν, χ⟩ r) (by
    refine Eq.trans ?_ hg
    simp only [joinedOp, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm)
  calc g ν₀ = ∑ ν, g ν * ∑ r, T.F t s x u ⟨p, ν, χ⟩ r * star (T.F t s x u ⟨p, ν₀, χ⟩ r) := by
        simp only [T.F_mul_star]
        simp
    _ = ∑ r, (∑ ν, g ν * T.F t s x u ⟨p, ν, χ⟩ r) * star (T.F t s x u ⟨p, ν₀, χ⟩ r) := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = 0 := Finset.sum_eq_zero fun r _ => by rw [h r, zero_mul]

/-- **The strings determine the braiding**: two braidings whose statistics the same independent
strings have agree on their labels. -/
theorem braiding_unique {B B' : T.Braiding} (h : HasBraidStatistics B W W')
    (h' : HasBraidStatistics B' W W')
    (h0 : ∀ x u, LinearIndependent ℂ fun r : Σ y, T.V s y u × T.V t x y =>
      W ⟨r.1, u, r.2.1⟩ * W' ⟨x, r.1, r.2.2⟩) (p : M) : B.R t s p = B'.R t s p := by
  ext ν ν'
  have h1 := linearIndependent_joinedOp (T.unitL p) (h0 T.one p)
  have h2 : ∑ ν', (B.R t s p ν ν' - B'.R t s p ν ν') • joinedOp W W' ν' (T.unitL p) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 ((h ν (T.unitL p)).symm.trans (h' ν (T.unitL p)))
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 h1 _ h2 ν')

/-- **Strings that change their places** have the statistics of the reversed braiding. -/
theorem hasBraidStatistics_reverse {B B' : T.Braiding}
    (hB : ∀ a b c, B'.R a b c = (B.R b a c)ᴴ) (h : HasBraidStatistics B W W') :
    HasBraidStatistics B' W' W := fun p x u ν' χ => by
  simp_rw [hB, h _ χ, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, B.conjTranspose_mul_R, Matrix.one_apply]
  simp

end General

section Existence

/-- The products of two families of operators, in both orders, can be any vectors. -/
theorem exists_mul_eq {J N : Type u} [Fintype J] [DecidableEq J] [AddCommGroup N] [Module ℂ N]
    (a b : J → J → N) :
    ∃ (A : Type u) (_ : Ring A) (_ : Algebra ℂ A) (i : N →ₗ[ℂ] A) (w w' : J → A),
      Function.Injective i ∧ ∀ e' e, w' e' * w e = i (a e' e) ∧ w e * w' e' = i (b e' e) := by
  refine ⟨Module.End ℂ (ℂ × (J → ℂ) × (J → ℂ) × N), inferInstance, inferInstance,
    ⟨⟨fun n => .inr ℂ _ _ ∘ₗ .inr ℂ _ _ ∘ₗ .inr ℂ _ _ ∘ₗ .toSpanSingleton ℂ N n ∘ₗ .fst ℂ _ _,
      fun m n => ?_⟩, fun c n => ?_⟩,
    fun e => .prod 0 (.prod (.single ℂ _ e ∘ₗ .fst ℂ _ _) (.prod 0
      (Fintype.linearCombination ℂ (b · e) ∘ₗ .fst ℂ _ _ ∘ₗ .snd ℂ _ _ ∘ₗ .snd ℂ _ _))),
    fun e' => .prod 0 (.prod 0 (.prod (.single ℂ _ e' ∘ₗ .fst ℂ _ _)
      (Fintype.linearCombination ℂ (a e') ∘ₗ .fst ℂ _ _ ∘ₗ .snd ℂ _ _))), fun m n h => ?_,
    fun e' e => ⟨?_, ?_⟩⟩
  · exact LinearMap.ext fun v => by simp
  · exact LinearMap.ext fun v => by simp [smul_comm v.1 c]
  · simpa using congrArg (fun f : Module.End ℂ _ => (f (1, 0, 0, 0)).2.2.2) h
  · exact LinearMap.ext fun v => by simp
  · exact LinearMap.ext fun v => by simp

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The coefficient in a tree of two strings, joined where they start, that are laid one by one. -/
def tree (T : FusionTheory M) (e' e : Σ a b c, T.V a b c) :
    (Σ t s x u p, T.V t s p × T.V p x u) → ℂ := fun ⟨t, s, x, u, l⟩ =>
  ∑ r, if e' = ⟨t, r.1, u, r.2.1⟩ ∧ e = ⟨s, x, r.1, r.2.2⟩ then star (T.F t s x u l r) else 0

/-- Its values at the trees with the same labels at the edge. -/
theorem tree_apply {t s x u : M} (r : Σ y, T.V t y u × T.V s x y) (l : Σ p, T.V t s p × T.V p x u) :
    tree T ⟨t, r.1, u, r.2.1⟩ ⟨s, x, r.1, r.2.2⟩ ⟨t, s, x, u, l⟩ = star (T.F t s x u l r) := by
  rw [tree, Finset.sum_eq_single r ?_ (by simp), if_pos ⟨rfl, rfl⟩]
  refine fun r' _ hr => if_neg fun h => hr ?_
  obtain ⟨y, i, j⟩ := r
  obtain ⟨y', i', j'⟩ := r'
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
  obtain ⟨⟨rfl, h1⟩, h2⟩ := h
  simp_all

/-- The orthogonality relations of the F-symbols. -/
theorem sum_tree {t s x u : M} (l : Σ p, T.V t s p × T.V p x u) (k) :
    ∑ r, T.F t s x u l r * tree T ⟨t, r.1, u, r.2.1⟩ ⟨s, x, r.1, r.2.2⟩ k =
      if ⟨t, s, x, u, l⟩ = k then 1 else 0 := by
  obtain ⟨t', s', x', u', l'⟩ := k
  by_cases h : t = t' ∧ s = s' ∧ x = x' ∧ u = u'
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp_rw [tree_apply]
    exact (T.F_mul_star t s x u l l').trans (if_congr (by simp) rfl rfl)
  · rw [if_neg fun h1 => h ⟨congrArg (·.1) h1, congrArg (·.2.1) h1, congrArg (·.2.2.1) h1,
      congrArg (·.2.2.2.1) h1⟩]
    refine Finset.sum_eq_zero fun r _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r' _ =>
      if_neg fun h1 => h ⟨congrArg (·.1) h1.1, congrArg (·.1) h1.2, congrArg (·.2.1) h1.2,
        congrArg (·.2.2.1) h1.1⟩)

/-- **Every braiding** of a fusion theory is the braiding of some independent strings. -/
theorem exists_hasBraidStatistics (B : T.Braiding) : ∃ (A : Type u) (_ : Ring A) (_ : Algebra ℂ A)
    (W W' : (Σ a b c, T.V a b c) → A), ∀ s t,
      HasBraidStatistics B (fun ι => W ⟨s, ι⟩) (fun κ => W' ⟨t, κ⟩) ∧
      ∀ x u, LinearIndependent ℂ fun r : Σ y, T.V t y u × T.V s x y =>
        W' ⟨t, r.1, u, r.2.1⟩ * W ⟨s, x, r.1, r.2.2⟩ := by
  obtain ⟨A, _, _, i, w, w', hi, h⟩ := exists_mul_eq (tree T) fun e' e ⟨t, s, x, u, p, ν, χ⟩ =>
    ∑ ν', star (B.R t s p ν ν') * tree T e e' ⟨s, t, x, u, p, ν', χ⟩
  refine ⟨A, ‹_›, ‹_›, w, w', fun s t => ⟨fun p x u ν χ => ?_, fun x u => ?_⟩⟩
  · have h1 : joinedOp (fun κ => w' ⟨t, κ⟩) (fun ι => w ⟨s, ι⟩) ν χ =
        i fun k => if ⟨t, s, x, u, p, ν, χ⟩ = k then 1 else 0 := by
      simp_rw [joinedOp, (h _ _).1, ← map_smul, ← map_sum, ← sum_tree]
      exact congrArg i (Finset.sum_fn ..)
    rw [h1]
    simp_rw [joinedOp, (h _ _).2, ← map_smul, ← map_sum, ← map_smul, ← map_sum]
    refine congrArg i (funext fun ⟨t', s', x', u', p', ν', χ'⟩ => ?_)
    have h2 (ν₁ : T.V s t p) : ∑ r, T.F s t x u ⟨p, ν₁, χ⟩ r * ∑ ν₂, star (B.R t' s' p' ν' ν₂) *
        tree T ⟨s, r.1, u, r.2.1⟩ ⟨t, x, r.1, r.2.2⟩ ⟨s', t', x', u', p', ν₂, χ'⟩ =
        ∑ ν₂, star (B.R t' s' p' ν' ν₂) *
          if (⟨s, t, x, u, p, ν₁, χ⟩ : Σ t s x u p, T.V t s p × T.V p x u) =
            ⟨s', t', x', u', p', ν₂, χ'⟩ then 1 else 0 := by
      simp_rw [← sum_tree, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, h2]
    by_cases h3 : (⟨t, s, x, u, p, χ⟩ : Σ (_ _ x u p : M), T.V p x u) = ⟨t', s', x', u', p', χ'⟩
    · cases h3
      have h4 := congrFun (congrFun (B.R_mul_conjTranspose t s p) ν) ν'
      rw [Matrix.mul_apply, Matrix.one_apply] at h4
      simpa using h4.symm
    · rw [if_neg fun h4 => h3 (by cases h4; rfl)]
      refine (Finset.sum_eq_zero fun ν₁ _ => mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ν₂ _ =>
        mul_eq_zero_of_right _ (if_neg fun h4 => h3 (by cases h4; rfl)))).symm
  · refine Fintype.linearIndependent_iff.2 fun g hg r₀ => ?_
    simp_rw [(h _ _).1, ← map_smul, ← map_sum] at hg
    have h1 (l : Σ p, T.V t s p × T.V p x u) : ∑ r, g r * star (T.F t s x u l r) = 0 := by
      have h2 := congrFun ((map_eq_zero_iff i hi).1 hg) ⟨t, s, x, u, l⟩
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, tree_apply, Pi.zero_apply] using h2
    calc g r₀ = ∑ r, g r * ∑ l, star (T.F t s x u l r) * T.F t s x u l r₀ := by
          simp only [T.star_F_mul]
          simp
      _ = ∑ l, (∑ r, g r * star (T.F t s x u l r)) * T.F t s x u l r₀ := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
          exact Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero fun l _ => by rw [h1 l, zero_mul]

end Existence

section Semion

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Where there is at most one way to join the strings, the sum over these ways has one term. -/
theorem joinedOp_eq_smul {G : Type*} [Mul G] [Fintype G] [DecidableEq G] {T : FusionTheory G}
    [∀ a b c, Subsingleton (T.V a b c)] (hT : ∀ {a b c}, T.V a b c → a * b = c) {t s p x y u : G}
    (W' : (Σ x y, T.V t x y) → A) (W : (Σ x y, T.V s x y) → A) (ν : T.V t s p) (χ : T.V p x u)
    (i : T.V t y u) (j : T.V s x y) :
    joinedOp W' W ν χ = T.F t s x u ⟨p, ν, χ⟩ ⟨y, i, j⟩ • (W' ⟨y, u, i⟩ * W ⟨x, y, j⟩) := by
  refine Fintype.sum_eq_single (⟨y, i, j⟩ : Σ y, T.V t y u × T.V s x y) fun r hr => absurd ?_ hr
  obtain ⟨y', i', j'⟩ := r
  obtain rfl : y = y' := (hT j).symm.trans (hT j')
  rw [Subsingleton.elim i i', Subsingleton.elim j j']

/-- The semion theory has no fusion multiplicities. -/
local instance subsingleton_semion (a b c : ℤˣ) : Subsingleton (semion.V a b c) :=
  inferInstanceAs (Subsingleton (PLift _))

/-- Nor has the pointed theory of the group of order two. -/
local instance subsingleton_pointed (a b c : ℤˣ) : Subsingleton ((pointed ℤˣ).V a b c) :=
  inferInstanceAs (Subsingleton (PLift _))

/-- The basis vector of an allowed vertex of the semion theory. -/
def vertex {a b c : ℤˣ} (h : a * b = c) : semion.V a b c := ⟨h⟩

/-- The basis vector of an allowed vertex of the pointed theory. -/
def pointedVertex {a b c : ℤˣ} (h : a * b = c) : (pointed ℤˣ).V a b c := ⟨h⟩

/-- In both theories the labels at a vertex multiply. -/
theorem mul_eq {a b c : ℤˣ} :
    (semion.V a b c → a * b = c) ∧ ((pointed ℤˣ).V a b c → a * b = c) :=
  ⟨PLift.down, PLift.down⟩

/-- **The semions**: two strings with the label of the semion that act by the operators `X` and `Z`
have the semion statistics exactly when the two orders of the operators differ by the phase `i`. -/
theorem hasBraidStatistics_semion_iff {X Z : A} :
    HasBraidStatistics semionBraiding (s := -1) (t := -1) (fun _ => X) (fun _ => Z) ↔
      Z * X = Complex.I • (X * Z) := by
  have hop (X Z : A) {x u : ℤˣ} (ν : semion.V (-1) (-1) 1) (χ : semion.V 1 x u) :
      joinedOp (fun _ => Z) (fun _ => X) ν χ = semionCocycle (-1) (-1) x • (Z * X) :=
    joinedOp_eq_smul mul_eq.1 _ _ ν χ (y := -1 * x) (vertex (by
      rw [← mul_eq.1 χ, ← mul_assoc]; rfl)) (vertex rfl)
  have hsum {x u : ℤˣ} (ν : semion.V (-1) (-1) 1) (χ : semion.V 1 x u) :
      ∑ ν' : semion.V (-1) (-1) 1, semionBraiding.R (-1) (-1) 1 ν ν' •
        joinedOp (fun _ => X) (fun _ => Z) ν' χ =
          Complex.I • semionCocycle (-1) (-1) x • (X * Z) := by
    refine (Fintype.sum_eq_single ν fun i hi => absurd (Subsingleton.elim _ _) hi).trans ?_
    rw [hop, show semionBraiding.R (-1) (-1) 1 ν ν = semionPhase (-1) (-1) from rfl]
    simp +decide [semionPhase]
  constructor
  · intro h
    have h1 := h (vertex (by decide)) (vertex (a := 1) (b := 1) rfl)
    rw [hop, hsum] at h1
    simpa [semionCocycle] using h1
  · intro h p x u ν χ
    obtain rfl : 1 = p := mul_eq.1 ν
    rw [hop, hsum, h, smul_comm]

/-- The clock and shift matrices of order four are strings of semions. -/
theorem exists_hasBraidStatistics_semion :
    ∃ X Z : Matrix (Fin 4) (Fin 4) ℂ, Z * X ≠ 0 ∧
      HasBraidStatistics semionBraiding (s := -1) (t := -1) (fun _ => X) (fun _ => Z) := by
  let X : Matrix (Fin 4) (Fin 4) ℂ := of fun i j => if i = j + 1 then 1 else 0
  let Z : Matrix (Fin 4) (Fin 4) ℂ := diagonal fun i => Complex.I ^ (i : ℕ)
  have hZX (i j : Fin 4) : (Z * X) i j = if i = j + 1 then Complex.I ^ (i : ℕ) else 0 := by
    simp [X, Z]
  have hXZ (i j : Fin 4) : (X * Z) i j = if i = j + 1 then Complex.I ^ (j : ℕ) else 0 := by
    simp [X, Z]
  refine ⟨X, Z, fun h => ?_, hasBraidStatistics_semion_iff.2 (Matrix.ext fun i j => ?_)⟩
  · have h1 := (hZX 1 0).symm.trans (congrFun (congrFun h 1) 0)
    simp at h1
  · rw [Matrix.smul_apply, hZX, hXZ, smul_eq_mul, mul_ite, mul_zero]
    refine ite_congr rfl (fun h => ?_) fun _ => rfl
    subst h
    exact (Complex.I_pow_eq_pow_mod (j + 1)).symm.trans (pow_succ' _ _)

/-- Operators that anticommute are not strings of semions. -/
theorem not_hasBraidStatistics_of_anticommute {X Z : A} (h0 : Z * X ≠ 0) (h : Z * X = -(X * Z)) :
    ¬ HasBraidStatistics semionBraiding (s := -1) (t := -1) (fun _ => X) (fun _ => Z) := by
  rw [hasBraidStatistics_semion_iff]
  intro h1
  have h2 : (1 + Complex.I) • (X * Z) = 0 := by
    rw [add_smul, one_smul, ← h1, h, add_neg_cancel]
  have h3 : (1 + Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  exact h0 (by rw [h, (smul_eq_zero_iff_right h3).1 h2, neg_zero])

/-- A string of the label `-1` that acts by the operator `X`, whatever the labels at its ends. -/
def strand (T : FusionTheory ℤˣ) (X : A) (s : ℤˣ) (_ _ : Σ x y, T.V s x y) : A :=
  if s = -1 then X else 1

/-- Where there is at most one way to join the strings, the fusion statistics say that two strings
along one path are a multiple of a single one. -/
theorem hasFusionStatistics_iff {T : FusionTheory ℤˣ} [∀ a b c, Subsingleton (T.V a b c)]
    (v : ∀ {a b c}, a * b = c → T.V a b c) (hT : ∀ {a b c}, T.V a b c → a * b = c)
    {W : (s : ℤˣ) → (Σ x y, T.V s x y) → (Σ x y, T.V s x y) → A} :
    HasFusionStatistics W ↔ ∀ t s x x',
        T.F t s x (t * s * x) ⟨t * s, v rfl, v rfl⟩ ⟨s * x, v (mul_assoc t s x).symm, v rfl⟩ •
          (W t ⟨s * x', t * s * x', v (mul_assoc t s x').symm⟩
            ⟨s * x, t * s * x, v (mul_assoc t s x).symm⟩ *
            W s ⟨x', s * x', v rfl⟩ ⟨x, s * x, v rfl⟩) =
        T.F t s x' (t * s * x') ⟨t * s, v rfl, v rfl⟩ ⟨s * x', v (mul_assoc t s x').symm, v rfl⟩ •
          W (t * s) ⟨x', t * s * x', v rfl⟩ ⟨x, t * s * x, v rfl⟩ := by
  refine ⟨fun h t s x x' => ?_, fun h => ?_⟩
  · have h1 := h (v (a := t) (b := s) rfl) (v (b := x) rfl) (v (mul_assoc t s x').symm) (v rfl)
    rwa [joinedOp_eq_smul hT _ _ _ _ (v (mul_assoc t s x).symm) (v rfl),
      Fintype.sum_eq_single (v rfl) fun _ hne => absurd (Subsingleton.elim _ _) hne] at h1
  · intro t s p x u ν χ x' y' u' k j
    obtain rfl := hT ν
    obtain rfl := hT χ
    obtain rfl := hT j
    obtain rfl : t * s * x' = u' := (mul_assoc t s x').trans (hT k)
    rw [joinedOp_eq_smul hT _ _ _ _ (v (mul_assoc t s x).symm) (v rfl),
      Fintype.sum_eq_single (v rfl) fun _ hne => absurd (Subsingleton.elim _ _) hne,
      Subsingleton.elim ν (v rfl), Subsingleton.elim χ (v rfl), Subsingleton.elim j (v rfl),
      Subsingleton.elim k (v (mul_assoc t s x').symm)]
    exact h t s x x'

/-- **The boson of order two**: strings that act by the operator `X` have the fusion statistics of
the pointed theory exactly when two of them along one path cancel. -/
theorem hasFusionStatistics_strand_iff {X : A} :
    HasFusionStatistics (strand (pointed ℤˣ) X) ↔ X * X = 1 := by
  have hF (t s x u l r) : (pointed ℤˣ).F t s x u l r = 1 := rfl
  rw [hasFusionStatistics_iff pointedVertex mul_eq.2]
  simp only [hF, one_smul]
  refine ⟨fun h => by simpa +decide [strand] using h (-1) (-1) 1 1, fun h t s x x' => ?_⟩
  rcases Int.units_eq_one_or t with rfl | rfl <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
    simp +decide [strand, h]

/-- Strings that act by one operator, whatever the labels at their ends, do not have the fusion
statistics of the semions, whose signs depend on these labels. -/
theorem not_hasFusionStatistics_strand_semion [Nontrivial A] (X : A) :
    ¬ HasFusionStatistics (strand semion X) := by
  have hF {t s p x y u : ℤˣ} (ν : semion.V t s p) (χ : semion.V p x u) (i : semion.V t y u)
      (j : semion.V s x y) : semion.F t s x u ⟨p, ν, χ⟩ ⟨y, i, j⟩ = semionCocycle t s x := rfl
  rw [hasFusionStatistics_iff vertex mul_eq.1]
  intro h
  have h1 : X * X = 1 := by simpa +decide [hF, strand, semionCocycle] using h (-1) (-1) 1 1
  have h2 : X * X = -1 := by simpa +decide [hF, strand, semionCocycle] using h (-1) (-1) 1 (-1)
  have h3 : (2 : ℂ) • (1 : A) = 0 := by
    rw [two_smul]
    nth_rw 1 [← h1]
    rw [h2, neg_add_cancel]
  exact one_ne_zero ((smul_eq_zero_iff_right two_ne_zero).1 h3)

/-- Strings that see the labels at their ends: they act by the signs of the semion cocycle. -/
def signedStrand (T : FusionTheory ℤˣ) (s : ℤˣ) (κ ι : Σ x y, T.V s x y) : ℂ :=
  semionCocycle s ι.1 (ι.1 * κ.1)

/-- These strings have the fusion statistics of the semions, not those of the pointed theory. -/
theorem hasFusionStatistics_signedStrand :
    HasFusionStatistics (signedStrand semion) ∧
      ¬ HasFusionStatistics (signedStrand (pointed ℤˣ)) := by
  constructor
  · have hF {t s p x y u : ℤˣ} (ν : semion.V t s p) (χ : semion.V p x u) (i : semion.V t y u)
        (j : semion.V s x y) : semion.F t s x u ⟨p, ν, χ⟩ ⟨y, i, j⟩ = semionCocycle t s x := rfl
    refine (hasFusionStatistics_iff vertex mul_eq.1).2 fun t s x x' => ?_
    rcases Int.units_eq_one_or t with rfl | rfl <;>
      rcases Int.units_eq_one_or s with rfl | rfl <;>
        rcases Int.units_eq_one_or x with rfl | rfl <;>
          rcases Int.units_eq_one_or x' with rfl | rfl <;>
            simp +decide [hF, signedStrand, semionCocycle]
  · intro h
    have h1 := (hasFusionStatistics_iff pointedVertex mul_eq.2).1 h (-1) (-1) 1 (-1)
    have hF (t s x u l r) : (pointed ℤˣ).F t s x u l r = 1 := rfl
    norm_num +decide [hF, signedStrand, semionCocycle] at h1

end Semion

section Pointed

variable {G A : Type*} [CommGroup G] [Fintype G] [DecidableEq G] [Ring A] [Algebra ℂ A]

/-- The pointed theory of a group has no fusion multiplicities. -/
local instance subsingleton_group (a b c : G) : Subsingleton ((pointed G).V a b c) :=
  inferInstanceAs (Subsingleton (PLift _))

/-- **Abelian anyons**: two strings with the labels `s` and `t` that act by the operators `X` and
`Z` have the statistics of the braiding that exchanges two elements of a commutative group with the
phase `r`, exactly when the two orders of the operators differ by the phase `r t s`. -/
theorem hasBraidStatistics_pointed_iff {r : G → G → ℂ} {hunit hright hleft} {s t : G} {X Z : A} :
    HasBraidStatistics (pointedBraiding r hunit hright hleft) (s := s) (t := t) (fun _ => X)
      (fun _ => Z) ↔ Z * X = r t s • (X * Z) := by
  have hop {s t p x u : G} (X Z : A) (ν : (pointed G).V t s p) (χ : (pointed G).V p x u) :
      joinedOp (fun _ => Z) (fun _ => X) ν χ = Z * X := by
    have h : t * (s * x) = u := by rw [← mul_assoc, ν.down, χ.down]
    exact (joinedOp_eq_smul PLift.down _ _ ν χ (y := s * x) ⟨h⟩ ⟨rfl⟩).trans (one_smul ℂ _)
  have hsum {p x u : G} (ν : (pointed G).V t s p) (χ : (pointed G).V p x u) :
      ∑ ν' : (pointed G).V s t p, (pointedBraiding r hunit hright hleft).R t s p ν ν' •
        joinedOp (fun _ => X) (fun _ => Z) ν' χ = r t s • (X * Z) :=
    (Fintype.sum_eq_single ⟨(mul_comm s t).trans ν.down⟩ fun i hi =>
      absurd (Subsingleton.elim _ _) hi).trans (congrArg (r t s • ·) (hop Z X _ χ))
  refine ⟨fun h => ?_, fun h p x u ν χ => ?_⟩
  · exact (hop X Z ⟨rfl⟩ ⟨mul_one _⟩).symm.trans ((h ⟨rfl⟩ ⟨mul_one _⟩).trans (hsum _ _))
  · rw [hop, hsum, h]

end Pointed

section Three

/-- The fusion theory of the group of order three has no fusion multiplicities. -/
local instance subsingleton_zmodThree (a b c : ZMod 3) : Subsingleton (zmodThree.V a b c) :=
  inferInstanceAs (Subsingleton (PLift _))

/-- The basis vector of an allowed vertex of this theory. -/
def threeVertex {a b c : ZMod 3} (h : a + b = c) : zmodThree.V a b c := ⟨h⟩

/-- Strings that act by the phases `w s x' x`, where `x` and `x'` are the labels at the start and at
the end. -/
def phaseStrand (w : ZMod 3 → ZMod 3 → ZMod 3 → ℂ) (s : ZMod 3) (κ ι : Σ x y, zmodThree.V s x y) :
    ℂ :=
  w s κ.1 ι.1

/-- These strings have the fusion statistics of the group of order three exactly when two of them
differ from a single one by the quotient of the F-symbols at the two ends. -/
theorem hasFusionStatistics_phaseStrand_iff {w : ZMod 3 → ZMod 3 → ZMod 3 → ℂ} :
    HasFusionStatistics (phaseStrand w) ↔ ∀ t s x x',
      zmodThreeCocycle t s x * (w t (s + x') (s + x) * w s x' x) =
        zmodThreeCocycle t s x' * w (t + s) x' x := by
  have h1 (t s x x' : ZMod 3) (χ : zmodThree.V (t + s) x (t + s + x))
      (k : zmodThree.V t (s + x') (t + s + x')) (j : zmodThree.V s x' (s + x')) :
      joinedOp (phaseStrand w t ⟨s + x', t + s + x', k⟩) (phaseStrand w s ⟨x', s + x', j⟩)
        (threeVertex rfl) χ = zmodThreeCocycle t s x * (w t (s + x') (s + x) * w s x' x) := by
    refine Fintype.sum_eq_single (⟨s + x, threeVertex (add_assoc t s x).symm, threeVertex rfl⟩ :
      Σ y, zmodThree.V t y (t + s + x) × zmodThree.V s x y) fun r hr => absurd ?_ hr
    obtain ⟨y, ⟨i⟩, ⟨j⟩⟩ := r
    obtain rfl : s + x = y := j
    rfl
  have h2 (t s x x' : ZMod 3) (χ : zmodThree.V (t + s) x (t + s + x))
      (k : zmodThree.V t (s + x') (t + s + x')) (j : zmodThree.V s x' (s + x')) :
      ∑ χ' : zmodThree.V (t + s) x' (t + s + x'), zmodThree.F t s x' (t + s + x')
        ⟨t + s, threeVertex rfl, χ'⟩ ⟨s + x', k, j⟩ • phaseStrand w (t + s) ⟨x', t + s + x', χ'⟩
          ⟨x, t + s + x, χ⟩ = zmodThreeCocycle t s x' * w (t + s) x' x :=
    Fintype.sum_eq_single (threeVertex rfl) fun i hi => absurd (Subsingleton.elim _ _) hi
  refine ⟨fun h t s x x' => ?_, fun h => ?_⟩
  · exact (h1 t s x x' (threeVertex rfl) (threeVertex (add_assoc t s x').symm)
      (threeVertex rfl)).symm.trans ((h _ _ _ _).trans (h2 t s x x' _ _ _))
  · intro t s p x u ν χ x' y' u' k j
    obtain rfl : t + s = p := ν.down
    obtain rfl : t + s + x = u := χ.down
    obtain rfl : s + x' = y' := j.down
    obtain rfl : t + s + x' = u' := (add_assoc t s x').trans k.down
    exact (h1 t s x x' χ k j).trans ((h t s x x').trans (h2 t s x x' χ k j).symm)

/-- **The anyons of order three**, whose F-symbols are complex: the phases of the cocycle give
strings with their fusion statistics, and the conjugate phases do not. -/
theorem hasFusionStatistics_phaseStrand :
    HasFusionStatistics (phaseStrand fun s x' x => zmodThreeCocycle s x (x' - x)) ∧
      ¬ HasFusionStatistics (phaseStrand fun s x' x => star (zmodThreeCocycle s x (x' - x))) := by
  constructor
  · refine hasFusionStatistics_phaseStrand_iff.2 fun t s x x' => ?_
    have h := congrArg (ZMod.stdAddChar (N := 3)) (zmodThreeExp_cocycle t s x (x' - x))
    simp only [AddChar.map_add_eq_mul, add_sub_cancel] at h
    rw [add_sub_add_left_eq_sub]
    simp only [zmodThreeCocycle]
    linear_combination -h
  · intro h
    have h1 := hasFusionStatistics_phaseStrand_iff.1 h 2 2 0 1
    simp only [zmodThreeCocycle, Complex.star_def, ← AddChar.map_neg_eq_conj,
      ← AddChar.map_add_eq_mul] at h1
    exact absurd (ZMod.injective_stdAddChar h1) (by decide)

end Three

end FurtherTheorems.WalkerWang.StatisticsSanity
