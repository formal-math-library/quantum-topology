import Canon.FusionTheory.Basic
import Canon.Anyon.Invariants
import Canon.Anyon.Witnesses.Semion
import Canon.Lemmas.Anyon.MultiplicityFree
import Canon.Lemmas.Anyon.Pointed
import Canon.Lemmas.FusionTheory.Tetrahedral
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber

/-!
# Tests for fusion theories

The tests derive consequences of the laws of a fusion theory (the vacuum is its own antiparticle
and has quantum dimension one, fusion with the vacuum has multiplicity one, the matrices of the
F-moves are square with entries of modulus at most one, quantum dimensions are at least one, and one
only for the labels that fuse with their antiparticle to the vacuum alone),
prove Kitaev's Lemmas E.2 and E.3 (the F-moves with the vacuum on either side are identity
matrices; the vacuum splits into `a` and `b` exactly when `b` is the antiparticle of `a`, and then
with multiplicity one, so that the antiparticle, the pair creation vectors and the quantum
dimension are determined by the rest of the data; a label `c` splits into `a b` in as many ways
as the antiparticle of `a` splits into `b` and the antiparticle of `c`; the zigzag amplitudes of
a label and of its antiparticle are complex conjugates, so that the two have the same quantum
dimension),
build fusion theories from fusion data without multiplicities (the semions, and the Ising anyons
with quantum dimension `√2` for the vortex), and one with multiplicities from the representations of
the tetrahedral group, compare the quantum dimension with the one of the multiplicity-free
formalism, show that F-symbols violating the pentagon equation do not form a fusion theory, and find
the fusion theories with the fusion rules of a finite group: they are its normalised 3-cocycles.
-/

namespace FusionTheory

namespace BasicTest

section General

variable {M : Type*} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-- The vacuum is its own antiparticle. -/
theorem dual_one : T.dual T.one = T.one :=
  T.vacuum_left _ _ (T.cup T.one)

/-- The two unit vectors of the vacuum agree. -/
theorem unitR_one : T.unitR T.one = T.unitL T.one :=
  T.unitL_unique _ _

/-- A label and the vacuum fuse to the label itself, with multiplicity one, and to nothing
else. -/
theorem card_V_vacuum_right (a b : M) :
    Fintype.card (T.V a T.one b) = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Fintype.card_eq_one_iff.mpr ⟨T.unitL a, T.unitL_unique a⟩
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun x => h (T.vacuum_right a b x)⟩

/-- The vacuum and a label fuse to the label itself, with multiplicity one, and to nothing
else. -/
theorem card_V_vacuum_left (a b : M) :
    Fintype.card (T.V T.one a b) = if a = b then 1 else 0 := by
  split_ifs with h
  · subst h
    exact Fintype.card_eq_one_iff.mpr ⟨T.unitR a, T.unitR_unique a⟩
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun x => h (T.vacuum_left a b x)⟩

/-- A label and its antiparticle can fuse to the vacuum, in both orders. -/
theorem nonempty_V_dual (a : M) :
    Nonempty (T.V a (T.dual a) T.one) ∧ Nonempty (T.V (T.dual a) a T.one) :=
  ⟨⟨T.cup a⟩, ⟨T.cupRev a⟩⟩

/-- The rows of the matrix of an F-move have norm one. -/
theorem sum_norm_sq_F (a b c u : M) (l : Σ e, T.V a b e × T.V e c u) :
    ∑ r, ‖T.F a b c u l r‖ ^ 2 = 1 := by
  have h := T.F_mul_star a b c u l l
  rw [if_pos rfl] at h
  have h2 : ∀ r, T.F a b c u l r * star (T.F a b c u l r) =
      ((‖T.F a b c u l r‖ ^ 2 : ℝ) : ℂ) := fun r => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h2] at h
  exact_mod_cast h

/-- The entries of the matrix of an F-move have modulus at most one. -/
theorem norm_F_le_one (a b c u : M) (l : Σ e, T.V a b e × T.V e c u)
    (r : Σ f, T.V a f u × T.V b c f) : ‖T.F a b c u l r‖ ≤ 1 := by
  have h1 : ‖T.F a b c u l r‖ ^ 2 ≤ 1 := by
    rw [← sum_norm_sq_F T a b c u l]
    exact Finset.single_le_sum (f := fun r => ‖T.F a b c u l r‖ ^ 2) (fun i _ => sq_nonneg _)
      (Finset.mem_univ r)
  nlinarith [norm_nonneg (T.F a b c u l r)]

/-- The matrix of an F-move is square: a label splits into three given labels in as many ways
through the left trees as through the right trees. -/
theorem card_leftTrees_eq_card_rightTrees (a b c u : M) :
    Fintype.card (Σ e, T.V a b e × T.V e c u) = Fintype.card (Σ f, T.V a f u × T.V b c f) := by
  refine Matrix.square_of_invertible (Matrix.of (T.F a b c u))
    (Matrix.of fun r l => star (T.F a b c u l r)) ?_ ?_
  · ext l l'
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    exact T.F_mul_star a b c u l l'
  · ext r r'
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    exact T.star_F_mul a b c u r r'

/-- The F-move with the vacuum in the middle is the identity matrix: it carries the tree of
`unitL x` and `ψ` to the tree of `ψ` and `unitR w`, with no other component. -/
theorem F_vacuum_middle (x w u : M) (ψ φ : T.V x w u) :
    T.F x T.one w u ⟨x, T.unitL x, ψ⟩ ⟨w, φ, T.unitR w⟩ = if ψ = φ then 1 else 0 := by
  split_ifs with h
  · subst h
    exact T.triangle x w u ψ
  · have h1 := sum_norm_sq_F T x T.one w u ⟨x, T.unitL x, ψ⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨w, ψ, T.unitR w⟩ :
      Σ f, T.V x f u × T.V T.one w f)), T.triangle x w u ψ] at h1
    have h2 : ∑ r ∈ Finset.univ.erase (⟨w, ψ, T.unitR w⟩ : Σ f, T.V x f u × T.V T.one w f),
        ‖T.F x T.one w u ⟨x, T.unitL x, ψ⟩ r‖ ^ 2 = 0 := by
      simpa using h1
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h2
      ⟨w, φ, T.unitR w⟩ (Finset.mem_erase.mpr ⟨fun e => h (by
        have := (Sigma.mk.inj_iff.mp e).2
        simpa using (Prod.ext_iff.mp (eq_of_heq this)).1.symm), Finset.mem_univ _⟩)
    simpa using h3

/-- Quantum dimensions are at least one. -/
theorem one_le_qdim (a : M) : 1 ≤ T.qdim a :=
  one_le_inv_iff₀.mpr ⟨norm_pos_iff.mpr (T.duality a), norm_F_le_one T _ _ _ _ _ _⟩

/-- The vacuum has quantum dimension one. -/
theorem qdim_one : T.qdim T.one = 1 := by
  have key : ∀ (d : M) (_ : d = T.one) (x : T.V T.one d T.one) (y : T.V d T.one T.one),
      T.F T.one d T.one T.one ⟨T.one, x, T.unitR T.one⟩ ⟨T.one, T.unitL T.one, y⟩ = 1 := by
    intro d h x y
    subst h
    have hx : x = T.unitL T.one := T.unitL_unique _ x
    have hy : y = T.unitL T.one := T.unitL_unique _ y
    subst hx hy
    have h3 := T.triangle T.one T.one T.one (T.unitL T.one)
    rw [unitR_one] at h3 ⊢
    exact h3
  unfold qdim
  rw [key (T.dual T.one) (dual_one T)]
  simp

/-- A sum over the right trees of `F a b one u` is a sum over the splittings of `u` into `a b`. -/
theorem sum_rightTree_vacuum (a b u : M) (G : (Σ f, T.V a f u × T.V b T.one f) → ℂ) :
    ∑ r, G r = ∑ ψ : T.V a b u, G ⟨b, ψ, T.unitL b⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single b]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [Finset.sum_eq_single (T.unitL b)]
    · intro x _ hx
      exact absurd (T.unitL_unique b x) hx
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro f _ hf
    have : IsEmpty (T.V a f u × T.V b T.one f) := ⟨fun x => hf (T.vacuum_right b f x.2).symm⟩
    exact Fintype.sum_empty _
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A sum over the left trees of `F one a b u` is a sum over the splittings of `u` into `a b`. -/
theorem sum_leftTree_vacuum (a b u : M) (G : (Σ e, T.V T.one a e × T.V e b u) → ℂ) :
    ∑ l, G l = ∑ ψ : T.V a b u, G ⟨a, T.unitR a, ψ⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single a]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (T.unitR a)]
    · intro x _ hx
      exact absurd (T.unitR_unique a x) hx
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro e _ he
    have : IsEmpty (T.V T.one a e × T.V e b u) := ⟨fun x => he (T.vacuum_left a e x.1).symm⟩
    exact Fintype.sum_empty _
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Removing a vacuum line on the right commutes with the F-move (Kitaev, Lemma E.2, the third
triangle equation): the matrix `F a b one u` carries the left tree of `ψ` and `unitL u` to the
right tree of `ψ` and `unitL b`. -/
theorem F_vacuum_right (a b u : M) (ψ ψ' : T.V a b u) :
    T.F a b T.one u ⟨u, ψ, T.unitL u⟩ ⟨b, ψ', T.unitL b⟩ = if ψ = ψ' then 1 else 0 := by
  classical
  let X : Matrix (T.V a b u) (T.V a b u) ℂ := fun ψ ψ' =>
    T.F a b T.one u ⟨u, ψ, T.unitL u⟩ ⟨b, ψ', T.unitL b⟩
  have hXX : X * X = X := by
    ext ψ ψ'
    have h := T.pentagon a b T.one T.one u u u b T.one ψ (T.unitL u) (T.unitL u) ψ'
      (T.unitL b) (T.unitL T.one)
    rw [Finset.sum_eq_single (T.unitL u) (fun x _ hx => absurd (T.unitL_unique u x) hx)
      (fun h => absurd (Finset.mem_univ _) h)] at h
    have ht := T.triangle u T.one u (T.unitL u)
    rw [unitR_one] at ht
    rw [ht, one_mul] at h
    rw [Finset.sum_eq_single b] at h
    · rw [Matrix.mul_apply]
      show _ = T.F a b T.one u ⟨u, ψ, T.unitL u⟩ ⟨b, ψ', T.unitL b⟩
      rw [h]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [Finset.sum_eq_single (T.unitL b) (fun x _ hx => absurd (T.unitL_unique b x) hx)
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single (T.unitL b) (fun x _ hx => absurd (T.unitL_unique b x) hx)
        (fun h => absurd (Finset.mem_univ _) h)]
      have ht' := T.triangle b T.one b (T.unitL b)
      rw [unitR_one] at ht'
      rw [ht', mul_one]
    · intro r _ hr
      have : IsEmpty (T.V b T.one r) := ⟨fun x => hr (T.vacuum_right b r x).symm⟩
      exact Finset.sum_eq_zero fun χ _ => Fintype.sum_empty _
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hU : X * X.conjTranspose = 1 := by
    ext ψ ψ'
    have h := T.F_mul_star a b T.one u ⟨u, ψ, T.unitL u⟩ ⟨u, ψ', T.unitL u⟩
    rw [sum_rightTree_vacuum] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    rw [show (∑ χ, X ψ χ * star (X ψ' χ)) = _ from h]
    by_cases hψ : ψ = ψ'
    · simp [hψ]
    · simp [hψ]
  have hX : X = 1 := by
    calc X = X * (X * X.conjTranspose) := by rw [hU, mul_one]
      _ = X * X * X.conjTranspose := by rw [mul_assoc]
      _ = 1 := by rw [hXX, hU]
  have := congrFun (congrFun hX ψ) ψ'
  rw [Matrix.one_apply] at this
  exact this

/-- A sum over the right trees of `F one a b u` is a sum over the splittings of `u` into
`a b`. -/
theorem sum_rightTree_vacuum_left (a b u : M) (G : (Σ f, T.V T.one f u × T.V a b f) → ℂ) :
    ∑ r, G r = ∑ ψ : T.V a b u, G ⟨u, T.unitR u, ψ⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single (T.unitR u)]
    · intro x _ hx
      exact absurd (T.unitR_unique u x) hx
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro f _ hf
    have : IsEmpty (T.V T.one f u × T.V a b f) := ⟨fun x => hf (T.vacuum_left f u x.1)⟩
    exact Fintype.sum_empty _
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Removing a vacuum line on the left commutes with the F-move (Kitaev, Lemma E.2, the second
triangle equation): the matrix `F one a b u` carries the left tree of `unitR a` and `ψ` to the
right tree of `unitR u` and `ψ`. -/
theorem F_vacuum_left (a b u : M) (ψ ψ' : T.V a b u) :
    T.F T.one a b u ⟨a, T.unitR a, ψ⟩ ⟨u, T.unitR u, ψ'⟩ = if ψ = ψ' then 1 else 0 := by
  classical
  let Y : Matrix (T.V a b u) (T.V a b u) ℂ := fun ψ ψ' =>
    T.F T.one a b u ⟨a, T.unitR a, ψ⟩ ⟨u, T.unitR u, ψ'⟩
  have hYY : Y * Y = Y := by
    ext ψ ψ'
    have h := T.pentagon T.one T.one a b u T.one a u u (T.unitL T.one) (T.unitR a) ψ (T.unitR u)
      (T.unitR u) ψ'
    rw [Finset.sum_eq_single (T.unitR u) (fun x _ hx => absurd (T.unitR_unique u x) hx)
      (fun h => absurd (Finset.mem_univ _) h)] at h
    rw [T.triangle T.one u u (T.unitR u), mul_one] at h
    rw [Finset.sum_eq_single a] at h
    · rw [Matrix.mul_apply]
      show _ = T.F T.one a b u ⟨a, T.unitR a, ψ⟩ ⟨u, T.unitR u, ψ'⟩
      rw [h]
      rw [Finset.sum_eq_single (T.unitR a) (fun x _ hx => absurd (T.unitR_unique a x) hx)
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [Finset.sum_eq_single (T.unitR a) (fun x _ hx => absurd (T.unitR_unique a x) hx)
        (fun h => absurd (Finset.mem_univ _) h)]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [T.triangle T.one a a (T.unitR a), one_mul]
    · intro r _ hr
      have : IsEmpty (T.V T.one r a) := ⟨fun x => hr (T.vacuum_left r a x)⟩
      exact Fintype.sum_empty _
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hU : Y * Y.conjTranspose = 1 := by
    ext ψ ψ'
    have h := T.F_mul_star T.one a b u ⟨a, T.unitR a, ψ⟩ ⟨a, T.unitR a, ψ'⟩
    rw [sum_rightTree_vacuum_left] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    rw [show (∑ χ, Y ψ χ * star (Y ψ' χ)) = _ from h]
    by_cases hψ : ψ = ψ'
    · simp [hψ]
    · simp [hψ]
  have hY : Y = 1 := by
    calc Y = Y * (Y * Y.conjTranspose) := by rw [hU, mul_one]
      _ = Y * Y * Y.conjTranspose := by rw [mul_assoc]
      _ = 1 := by rw [hYY, hU]
  have := congrFun (congrFun hY ψ) ψ'
  rw [Matrix.one_apply] at this
  exact this

/-- The identity behind Kitaev's Lemma E.3: for a splitting `ψ` of the vacuum into `a b`, the
pentagon equation for `a`, `dual a`, `a`, `b`, contracted with the column of `cupRev a`, gives
back the amplitude of the duality axiom. -/
theorem pair_amplitude (a b : M) (ψ : T.V a b T.one) :
    ∑ r' : (Σ t, T.V (T.dual a) t b × T.V a b t),
      (∑ g : T.V T.one r'.1 T.one, T.F T.one a b T.one ⟨a, T.unitR a, ψ⟩ ⟨r'.1, g, r'.2.2⟩ *
          T.F a (T.dual a) r'.1 T.one ⟨T.one, T.cup a, g⟩ ⟨b, ψ, r'.2.1⟩) *
        star (T.F (T.dual a) a b b ⟨T.one, T.cupRev a, T.unitR b⟩ r') =
      T.F a (T.dual a) a a ⟨T.one, T.cup a, T.unitR a⟩ ⟨T.one, T.unitL a, T.cupRev a⟩ := by
  classical
  have hpent : ∀ r' : (Σ t, T.V (T.dual a) t b × T.V a b t),
      (∑ g : T.V T.one r'.1 T.one, T.F T.one a b T.one ⟨a, T.unitR a, ψ⟩ ⟨r'.1, g, r'.2.2⟩ *
          T.F a (T.dual a) r'.1 T.one ⟨T.one, T.cup a, g⟩ ⟨b, ψ, r'.2.1⟩) =
        ∑ r, ∑ h : T.V a r a, ∑ i : T.V (T.dual a) a r, ∑ j : T.V r b b,
          T.F a (T.dual a) a a ⟨T.one, T.cup a, T.unitR a⟩ ⟨r, h, i⟩ *
            T.F a r b T.one ⟨a, h, ψ⟩ ⟨b, ψ, j⟩ * T.F (T.dual a) a b b ⟨r, i, j⟩ r' := by
    rintro ⟨t, b', c'⟩
    exact T.pentagon a (T.dual a) a b T.one T.one a b t (T.cup a) (T.unitR a) ψ ψ b' c'
  simp only [hpent, Finset.sum_mul]
  -- bring the sum over the right trees inside and use the unitarity of `F (dual a) a b b`
  have hswap : (∑ r' : (Σ t, T.V (T.dual a) t b × T.V a b t), ∑ r, ∑ h : T.V a r a,
      ∑ i : T.V (T.dual a) a r, ∑ j : T.V r b b,
        T.F a (T.dual a) a a ⟨T.one, T.cup a, T.unitR a⟩ ⟨r, h, i⟩ *
            T.F a r b T.one ⟨a, h, ψ⟩ ⟨b, ψ, j⟩ * T.F (T.dual a) a b b ⟨r, i, j⟩ r' *
          star (T.F (T.dual a) a b b ⟨T.one, T.cupRev a, T.unitR b⟩ r')) =
      ∑ r, ∑ h : T.V a r a, ∑ i : T.V (T.dual a) a r, ∑ j : T.V r b b,
        T.F a (T.dual a) a a ⟨T.one, T.cup a, T.unitR a⟩ ⟨r, h, i⟩ *
            T.F a r b T.one ⟨a, h, ψ⟩ ⟨b, ψ, j⟩ *
          if (⟨r, i, j⟩ : Σ e, T.V (T.dual a) a e × T.V e b b) =
            ⟨T.one, T.cupRev a, T.unitR b⟩ then 1 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, T.F_mul_star]
  rw [hswap, Finset.sum_eq_single T.one]
  · rw [Finset.sum_eq_single (T.unitL a) (fun x _ hx => absurd (T.unitL_unique a x) hx)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (T.cupRev a)]
    · rw [Finset.sum_eq_single (T.unitR b) (fun x _ hx => absurd (T.unitR_unique b x) hx)
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [if_pos rfl, mul_one, T.triangle a b T.one ψ, mul_one]
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg, mul_zero]
      intro h
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
      exact hi h.1
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg, mul_zero]
    intro h
    exact hr (congrArg Sigma.fst h)
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Kitaev's Lemma E.3: the vacuum splits into `a` and `b` only if `b` is the dual of `a`. -/
theorem eq_dual_of_V_one {a b : M} (ψ : T.V a b T.one) : b = T.dual a := by
  by_contra hb
  apply T.duality a
  rw [← pair_amplitude T a b ψ]
  refine Finset.sum_eq_zero fun r' _ => ?_
  obtain ⟨t, b', c'⟩ := r'
  by_cases ht : t = T.one
  · subst ht
    exact absurd (T.vacuum_right _ _ b').symm hb
  · have : IsEmpty (T.V T.one t T.one) := ⟨fun g => ht (T.vacuum_left _ _ g)⟩
    rw [Fintype.sum_empty, zero_mul]

/-- Kitaev's Lemma E.3: `cup a` is the only basis vector of the splittings of the vacuum into `a`
and its dual. -/
theorem eq_cup (a : M) (ψ : T.V a (T.dual a) T.one) : ψ = T.cup a := by
  by_contra hψ
  apply T.duality a
  rw [← pair_amplitude T a (T.dual a) ψ]
  refine Finset.sum_eq_zero fun r' _ => ?_
  obtain ⟨t, b', c'⟩ := r'
  by_cases ht : t = T.one
  · subst ht
    rw [Finset.sum_eq_zero, zero_mul]
    intro g _
    rw [T.unitL_unique _ g, T.unitL_unique _ b', F_vacuum_right, if_neg (fun h => hψ h.symm),
      mul_zero]
  · have : IsEmpty (T.V T.one t T.one) := ⟨fun g => ht (T.vacuum_left _ _ g)⟩
    rw [Fintype.sum_empty, zero_mul]

/-- The mirror image of `pair_amplitude`, for a splitting `ψ` of the vacuum into `b a`: the
pentagon equation for `b`, `a`, `dual a`, `a`, contracted with the row of `cup a`. -/
theorem pair_amplitude_left (a b : M) (ψ : T.V b a T.one) :
    ∑ l : (Σ p, T.V b a p × T.V p (T.dual a) b),
      star (T.F b a (T.dual a) b l ⟨T.one, T.unitL b, T.cup a⟩) *
        (∑ g : T.V l.1 T.one T.one, T.F l.1 (T.dual a) a T.one ⟨b, l.2.2, ψ⟩ ⟨T.one, g, T.cupRev a⟩ *
          T.F b a T.one T.one ⟨l.1, l.2.1, g⟩ ⟨a, ψ, T.unitL a⟩) =
      T.F a (T.dual a) a a ⟨T.one, T.cup a, T.unitR a⟩ ⟨T.one, T.unitL a, T.cupRev a⟩ := by
  classical
  have hpent : ∀ l : (Σ p, T.V b a p × T.V p (T.dual a) b),
      (∑ g : T.V l.1 T.one T.one, T.F l.1 (T.dual a) a T.one ⟨b, l.2.2, ψ⟩ ⟨T.one, g, T.cupRev a⟩ *
          T.F b a T.one T.one ⟨l.1, l.2.1, g⟩ ⟨a, ψ, T.unitL a⟩) =
        ∑ r, ∑ h : T.V b r b, ∑ i : T.V a (T.dual a) r, ∑ j : T.V r a a,
          T.F b a (T.dual a) b l ⟨r, h, i⟩ * T.F b r a T.one ⟨b, h, ψ⟩ ⟨a, ψ, j⟩ *
            T.F a (T.dual a) a a ⟨r, i, j⟩ ⟨T.one, T.unitL a, T.cupRev a⟩ := by
    rintro ⟨p, a₁, b₁⟩
    exact T.pentagon b a (T.dual a) a T.one p b a T.one a₁ b₁ ψ ψ (T.unitL a) (T.cupRev a)
  simp only [hpent, Finset.mul_sum]
  have hswap : (∑ l : (Σ p, T.V b a p × T.V p (T.dual a) b), ∑ r, ∑ h : T.V b r b,
      ∑ i : T.V a (T.dual a) r, ∑ j : T.V r a a,
        star (T.F b a (T.dual a) b l ⟨T.one, T.unitL b, T.cup a⟩) *
          (T.F b a (T.dual a) b l ⟨r, h, i⟩ * T.F b r a T.one ⟨b, h, ψ⟩ ⟨a, ψ, j⟩ *
            T.F a (T.dual a) a a ⟨r, i, j⟩ ⟨T.one, T.unitL a, T.cupRev a⟩)) =
      ∑ r, ∑ h : T.V b r b, ∑ i : T.V a (T.dual a) r, ∑ j : T.V r a a,
        (if (⟨T.one, T.unitL b, T.cup a⟩ : Σ f, T.V b f b × T.V a (T.dual a) f) = ⟨r, h, i⟩
          then 1 else 0) * (T.F b r a T.one ⟨b, h, ψ⟩ ⟨a, ψ, j⟩ *
            T.F a (T.dual a) a a ⟨r, i, j⟩ ⟨T.one, T.unitL a, T.cupRev a⟩) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← T.star_F_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hswap, Finset.sum_eq_single T.one]
  · rw [Finset.sum_eq_single (T.unitL b) (fun x _ hx => absurd (T.unitL_unique b x) hx)
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single (T.cup a)]
    · rw [Finset.sum_eq_single (T.unitR a) (fun x _ hx => absurd (T.unitR_unique a x) hx)
        (fun h => absurd (Finset.mem_univ _) h)]
      rw [if_pos rfl, one_mul, T.triangle b a T.one ψ, one_mul]
    · intro i _ hi
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [if_neg, zero_mul]
      intro h
      simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at h
      exact hi h.symm
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro r _ hr
    refine Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun i _ =>
      Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg, zero_mul]
    intro h
    exact hr (congrArg Sigma.fst h).symm
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Kitaev's Lemma E.3, on the other side: the vacuum splits into `b` and `a` only if `b` is the
dual of `a`. -/
theorem eq_dual_of_V_one_left {a b : M} (ψ : T.V b a T.one) : b = T.dual a := by
  by_contra hb
  apply T.duality a
  rw [← pair_amplitude_left T a b ψ]
  refine Finset.sum_eq_zero fun l _ => ?_
  obtain ⟨p, a₁, b₁⟩ := l
  by_cases hp : p = T.one
  · subst hp
    exact absurd (T.vacuum_left _ _ b₁).symm hb
  · have : IsEmpty (T.V p T.one T.one) := ⟨fun g => hp (T.vacuum_right _ _ g)⟩
    rw [Fintype.sum_empty, mul_zero]

/-- Kitaev's Lemma E.3, on the other side: `cupRev a` is the only basis vector of the splittings
of the vacuum into the dual of `a` and `a`. -/
theorem eq_cupRev (a : M) (ψ : T.V (T.dual a) a T.one) : ψ = T.cupRev a := by
  by_contra hψ
  apply T.duality a
  rw [← pair_amplitude_left T a (T.dual a) ψ]
  refine Finset.sum_eq_zero fun l _ => ?_
  obtain ⟨p, a₁, b₁⟩ := l
  by_cases hp : p = T.one
  · subst hp
    rw [Finset.sum_eq_zero, mul_zero]
    intro g _
    rw [T.unitR_unique _ g, T.unitR_unique _ b₁, F_vacuum_left, if_neg hψ, zero_mul]
  · have : IsEmpty (T.V p T.one T.one) := ⟨fun g => hp (T.vacuum_right _ _ g)⟩
    rw [Fintype.sum_empty, mul_zero]

/-- Kitaev's Lemma E.3 as a count: the multiplicity of the vacuum in `a b` is `1` if `b` is the
dual of `a` and `0` otherwise. -/
theorem card_V_one (a b : M) : Fintype.card (T.V a b T.one) = if b = T.dual a then 1 else 0 := by
  by_cases hb : b = T.dual a
  · subst hb
    rw [if_pos rfl]
    exact Fintype.card_eq_one_iff.2 ⟨T.cup a, fun y => eq_cup T a y⟩
  · rw [if_neg hb]
    exact Fintype.card_eq_zero_iff.2 ⟨fun ψ => hb (eq_dual_of_V_one T ψ)⟩

/-- The same count on the other side: the multiplicity of the vacuum in `b a` is `1` if `b` is
the dual of `a` and `0` otherwise. -/
theorem card_V_one_left (a b : M) :
    Fintype.card (T.V b a T.one) = if b = T.dual a then 1 else 0 := by
  by_cases hb : b = T.dual a
  · subst hb
    rw [if_pos rfl]
    exact Fintype.card_eq_one_iff.2 ⟨T.cupRev a, fun y => eq_cupRev T a y⟩
  · rw [if_neg hb]
    exact Fintype.card_eq_zero_iff.2 ⟨fun ψ => hb (eq_dual_of_V_one_left T ψ)⟩

/-- The dual of the dual of a label is the label (Kitaev, Corollary E.4). -/
theorem dual_dual (a : M) : T.dual (T.dual a) = a :=
  (eq_dual_of_V_one T (T.cupRev a)).symm

/-- Frobenius reciprocity as a count: `c` splits into `a b` in as many ways as the dual of `a`
splits into `b` and the dual of `c`. Both numbers count the ways in which `a`, `b` and the dual
of `c` fuse to the vacuum, through the left trees and through the right trees. -/
theorem card_V_rotate (a b c : M) :
    Fintype.card (T.V a b c) = Fintype.card (T.V b (T.dual c) (T.dual a)) := by
  have h := card_leftTrees_eq_card_rightTrees T a b (T.dual c) T.one
  rw [Fintype.card_sigma, Fintype.card_sigma] at h
  simp only [Fintype.card_prod] at h
  have hl : ∀ e, Fintype.card (T.V a b e) * Fintype.card (T.V e (T.dual c) T.one) =
      if e = c then Fintype.card (T.V a b c) else 0 := by
    intro e
    rw [card_V_one]
    by_cases he : e = c
    · subst he
      simp
    · have hne : T.dual c ≠ T.dual e := fun h' => he (by
        have h'' := congrArg T.dual h'
        rw [dual_dual, dual_dual] at h''
        exact h''.symm)
      simp [he, hne]
  have hr : ∀ f, Fintype.card (T.V a f T.one) * Fintype.card (T.V b (T.dual c) f) =
      if f = T.dual a then Fintype.card (T.V b (T.dual c) (T.dual a)) else 0 := by
    intro f
    rw [card_V_one]
    by_cases hf : f = T.dual a
    · subst hf
      simp
    · simp [hf]
  simp only [hl, hr, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
  exact h

/-- The quantum dimension does not depend on the choice of the two vectors that create a pair:
any basis vectors of the two splitting spaces give the same number. -/
theorem qdim_eq (a : M) (x : T.V a (T.dual a) T.one) (y : T.V (T.dual a) a T.one) :
    T.qdim a = ‖T.F a (T.dual a) a a ⟨T.one, x, T.unitR a⟩ ⟨T.one, T.unitL a, y⟩‖⁻¹ := by
  rw [eq_cup T a x, eq_cupRev T a y]
  rfl

/-- A sum over the left trees of `F (dual a) r a one` is a sum over the splittings of `dual a`
into `dual a` and `r`: the last vertex of such a tree is `cupRev a`. -/
theorem sum_leftTree_pair (a r : M) (G : (Σ e, T.V (T.dual a) r e × T.V e a T.one) → ℂ) :
    ∑ l, G l = ∑ h : T.V (T.dual a) r (T.dual a), G ⟨T.dual a, h, T.cupRev a⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single (T.dual a)]
  · rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_eq_single (T.cupRev a)]
    · intro x _ hx
      exact absurd (eq_cupRev T a x) hx
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro e _ he
    have : IsEmpty (T.V (T.dual a) r e × T.V e a T.one) :=
      ⟨fun x => he (eq_dual_of_V_one_left T x.2)⟩
    exact Fintype.sum_empty _
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The columns of an F-matrix have norm one. -/
theorem sum_normSq_F_right (a b c u : M) (r : Σ f, T.V a f u × T.V b c f) :
    ∑ l, Complex.normSq (T.F a b c u l r) = 1 := by
  have h := T.star_F_mul a b c u r r
  rw [if_pos rfl] at h
  have h2 : ∀ l, star (T.F a b c u l r) * T.F a b c u l r =
      ((Complex.normSq (T.F a b c u l r) : ℝ) : ℂ) := fun l => by
    rw [Complex.star_def, mul_comm, Complex.mul_conj]
  simp only [h2] at h
  exact_mod_cast h

/-- The rows of an F-matrix have norm one. -/
theorem sum_normSq_F_left (a b c u : M) (l : Σ e, T.V a b e × T.V e c u) :
    ∑ r, Complex.normSq (T.F a b c u l r) = 1 := by
  have h := T.F_mul_star a b c u l l
  rw [if_pos rfl] at h
  have h2 : ∀ r, T.F a b c u l r * star (T.F a b c u l r) =
      ((Complex.normSq (T.F a b c u l r) : ℝ) : ℂ) := fun r => by
    rw [Complex.star_def, Complex.mul_conj]
  simp only [h2] at h
  exact_mod_cast h

/-- The two zigzag amplitudes of a label and of its dual are complex conjugates of each other
(Kitaev, Appendix E.2): the entry of `F (dual a) a (dual a) (dual a)` between the left tree of
`cupRev a` and the right tree of `cup a` is the conjugate of the amplitude of the duality axiom
for `a`. The proof combines the pentagon equation for `dual a`, `a`, `dual a`, `a` with the
unitarity of three F-matrices: a sum of squares vanishes. -/
theorem F_zigzag_star (a : M) :
    T.F (T.dual a) a (T.dual a) (T.dual a) ⟨T.one, T.cupRev a, T.unitR (T.dual a)⟩
        ⟨T.one, T.unitL (T.dual a), T.cup a⟩ =
      star (T.F a (T.dual a) a a ⟨T.one, T.cup a, T.unitR a⟩ ⟨T.one, T.unitL a, T.cupRev a⟩) := by
  classical
  let A : ∀ r, T.V (T.dual a) r (T.dual a) → T.V a (T.dual a) r → ℂ := fun r h i =>
    T.F (T.dual a) a (T.dual a) (T.dual a) ⟨T.one, T.cupRev a, T.unitR (T.dual a)⟩ ⟨r, h, i⟩
  let Mm : ∀ r, T.V (T.dual a) r (T.dual a) → T.V r a a → ℂ := fun r h j =>
    T.F (T.dual a) r a T.one ⟨T.dual a, h, T.cupRev a⟩ ⟨a, T.cupRev a, j⟩
  let B : ∀ r, T.V a (T.dual a) r → T.V r a a → ℂ := fun r i j =>
    T.F a (T.dual a) a a ⟨r, i, j⟩ ⟨T.one, T.unitL a, T.cupRev a⟩
  let w : ∀ r, T.V (T.dual a) r (T.dual a) → T.V a (T.dual a) r → ℂ := fun r h i =>
    ∑ j, Mm r h j * B r i j
  -- the pentagon equation
  have hpent : ∑ r, ∑ h, ∑ i, ∑ j, A r h i * Mm r h j * B r i j = 1 := by
    have h := T.pentagon (T.dual a) a (T.dual a) a T.one T.one (T.dual a) a T.one (T.cupRev a)
      (T.unitR (T.dual a)) (T.cupRev a) (T.cupRev a) (T.unitL a) (T.cupRev a)
    rw [← h, Finset.sum_eq_single (T.unitR T.one)]
    · rw [F_vacuum_left, if_pos rfl, unitR_one, F_vacuum_right, if_pos rfl, mul_one]
    · intro g _ hg
      exact absurd (T.unitR_unique _ g) hg
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- unitarity of the three matrices
  have hA : ∑ r, ∑ h, ∑ i, Complex.normSq (A r h i) = 1 := by
    rw [← sum_normSq_F_left T (T.dual a) a (T.dual a) (T.dual a)
      ⟨T.one, T.cupRev a, T.unitR (T.dual a)⟩, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun r _ => by rw [Fintype.sum_prod_type]
  have hB : ∑ r, ∑ i, ∑ j, Complex.normSq (B r i j) = 1 := by
    rw [← sum_normSq_F_right T a (T.dual a) a a ⟨T.one, T.unitL a, T.cupRev a⟩,
      Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun r _ => by rw [Fintype.sum_prod_type]
  have hM : ∀ r (j j' : T.V r a a), ∑ h, star (Mm r h j) * Mm r h j' = if j = j' then 1 else 0 := by
    intro r j j'
    have h := T.star_F_mul (T.dual a) r a T.one ⟨a, T.cupRev a, j⟩ ⟨a, T.cupRev a, j'⟩
    rw [sum_leftTree_pair] at h
    rw [h]
    by_cases hj : j = j'
    · rw [if_pos hj, if_pos (by rw [hj])]
    · rw [if_neg hj, if_neg]
      intro h'
      exact hj (by simpa using h')
  have hw : ∀ r i, ∑ h, Complex.normSq (w r h i) = ∑ j, Complex.normSq (B r i j) := by
    intro r i
    have hc : ∑ h, star (w r h i) * w r h i = ∑ j, star (B r i j) * B r i j := by
      calc ∑ h, star (w r h i) * w r h i
          = ∑ h, ∑ j, ∑ j', star (B r i j) * B r i j' * (star (Mm r h j) * Mm r h j') := by
            refine Finset.sum_congr rfl fun h _ => ?_
            simp only [w, star_sum, star_mul', Finset.sum_mul_sum]
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
            ring
        _ = ∑ j, ∑ j', star (B r i j) * B r i j' * ∑ h, star (Mm r h j) * Mm r h j' := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j' _ => ?_
            rw [Finset.mul_sum]
        _ = ∑ j, star (B r i j) * B r i j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [hM, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h2 : ∀ z : ℂ, star z * z = ((Complex.normSq z : ℝ) : ℂ) := fun z => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp only [h2] at hc
    exact_mod_cast hc
  -- a sum of squares vanishes
  have hsub : ∀ x y : ℂ, Complex.normSq (x - star y) =
      Complex.normSq x + Complex.normSq y - 2 * (x * y).re := fun x y => by
    rw [Complex.normSq_sub, Complex.star_def, Complex.conj_conj, Complex.normSq_conj]
  have hre : (∑ r, ∑ h, ∑ i, A r h i * w r h i).re = 1 := by
    have : ∑ r, ∑ h, ∑ i, A r h i * w r h i = 1 := by
      rw [← hpent]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun h _ =>
        Finset.sum_congr rfl fun i _ => ?_
      simp only [w, Finset.mul_sum, mul_assoc]
    rw [this, Complex.one_re]
  have hww : ∑ r, ∑ h, ∑ i, Complex.normSq (w r h i) = 1 := by
    rw [← hB]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => hw r i
  have hzero : ∑ r, ∑ h, ∑ i, Complex.normSq (A r h i - star (w r h i)) = 0 := by
    simp only [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Complex.re_sum]
    rw [hA, hww, hre]
    norm_num
  have hall : ∀ r h i, A r h i = star (w r h i) := by
    intro r h i
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun r _ =>
      Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _).1 hzero r
      (Finset.mem_univ r)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun h _ =>
      Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _).1 h1 h (Finset.mem_univ h)
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg _).1 h2 i
      (Finset.mem_univ i)
    exact sub_eq_zero.1 (Complex.normSq_eq_zero.1 h3)
  have hfin := hall T.one (T.unitL (T.dual a)) (T.cup a)
  have hw1 : w T.one (T.unitL (T.dual a)) (T.cup a) = B T.one (T.cup a) (T.unitR a) := by
    simp only [w]
    rw [Finset.sum_eq_single (T.unitR a)]
    · simp only [Mm]
      rw [T.triangle, one_mul]
    · intro j _ hj
      exact absurd (T.unitR_unique _ j) hj
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hw1] at hfin
  exact hfin

/-- A label and its dual have the same quantum dimension (Kitaev: `d_ā = d_a`). -/
theorem qdim_dual (a : M) : T.qdim (T.dual a) = T.qdim a := by
  have key : ∀ b (hb : b = a) (x : T.V (T.dual a) b T.one) (y : T.V b (T.dual a) T.one),
      T.F (T.dual a) b (T.dual a) (T.dual a) ⟨T.one, x, T.unitR (T.dual a)⟩
        ⟨T.one, T.unitL (T.dual a), y⟩ =
      star (T.F a (T.dual a) a a ⟨T.one, T.cup a, T.unitR a⟩ ⟨T.one, T.unitL a, T.cupRev a⟩) := by
    intro b hb x y
    subst hb
    rw [eq_cupRev T b x, eq_cup T b y]
    exact F_zigzag_star T b
  unfold qdim
  rw [key (T.dual (T.dual a)) (dual_dual T a), norm_star]

end General

section Examples

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- The fusion theory of fusion data without multiplicities: fusion rules `N`, F-symbols `F` in
the labels, a vacuum and antiparticles. The splitting space of `c` into `a b` has the one basis
vector `PLift.up _` when `N a b c` holds, and no basis vector otherwise. -/
def ofMultiplicityFree (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)]
    (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M) (hunitL : ∀ a, N a one a)
    (hunitR : ∀ a, N one a a) (hcup : ∀ a, N a (dual a) one) (hcupRev : ∀ a, N (dual a) a one)
    (hright : ∀ a b, N a one b → a = b) (hleft : ∀ a b, N one a b → a = b)
    (hrow : ∀ a b c u e e', N a b e → N e c u → N a b e' → N e' c u →
      (∑ f, if N a f u ∧ N b c f then F a b c u e f * star (F a b c u e' f) else 0) =
        if e = e' then 1 else 0)
    (hcol : ∀ a b c u f f', N a f u → N b c f → N a f' u → N b c f' →
      (∑ e, if N a b e ∧ N e c u then star (F a b c u e f) * F a b c u e f' else 0) =
        if f = f' then 1 else 0)
    (htri : ∀ x w u, N x w u → F x one w u x w = 1) (hpent : Anyon.Pentagon N F)
    (hdual : ∀ a, F a (dual a) a a one one ≠ 0) : FusionTheory M where
  V a b c := PLift (N a b c)
  one := one
  dual := dual
  F a b c u l r := F a b c u l.1 r.1
  unitL a := ⟨hunitL a⟩
  unitR a := ⟨hunitR a⟩
  cup a := ⟨hcup a⟩
  cupRev a := ⟨hcupRev a⟩
  unitL_unique _ _ := Subsingleton.elim _ _
  unitR_unique _ _ := Subsingleton.elim _ _
  vacuum_right a b x := hright a b x.down
  vacuum_left a b x := hleft a b x.down
  F_mul_star a b c u l l' := by
    rw [Anyon.F_mul_star_of_labels N F hrow]
    exact if_congr (Anyon.sigma_plift_ext_iff l l').symm rfl rfl
  star_F_mul a b c u r r' := by
    rw [Anyon.star_F_mul_of_labels N F hcol]
    exact if_congr (Anyon.sigma_plift_ext_iff r r').symm rfl rfl
  triangle x w u ψ := htri x w u ψ.down
  pentagon x y z w u p q s t a b c a' b' c' :=
    Anyon.pentagon_of_labels N F hpent x y z w u p q s t a b c a' b' c'
  duality a := hdual a

/-- The quantum dimension of a fusion theory without multiplicities is the quantum dimension
computed from its F-symbols in the labels. -/
theorem qdim_ofMultiplicityFree (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)]
    (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M) (hunitL : ∀ a, N a one a)
    (hunitR : ∀ a, N one a a) (hcup : ∀ a, N a (dual a) one) (hcupRev : ∀ a, N (dual a) a one)
    (hright : ∀ a b, N a one b → a = b) (hleft : ∀ a b, N one a b → a = b)
    (hrow : ∀ a b c u e e', N a b e → N e c u → N a b e' → N e' c u →
      (∑ f, if N a f u ∧ N b c f then F a b c u e f * star (F a b c u e' f) else 0) =
        if e = e' then 1 else 0)
    (hcol : ∀ a b c u f f', N a f u → N b c f → N a f' u → N b c f' →
      (∑ e, if N a b e ∧ N e c u then star (F a b c u e f) * F a b c u e f' else 0) =
        if f = f' then 1 else 0)
    (htri : ∀ x w u, N x w u → F x one w u x w = 1) (hpent : Anyon.Pentagon N F)
    (hdual : ∀ a, F a (dual a) a a one one ≠ 0) (a : M) :
    (ofMultiplicityFree N F one dual hunitL hunitR hcup hcupRev hright hleft hrow hcol htri hpent
      hdual).qdim a = Anyon.quantumDim N F one dual a := by
  rw [Anyon.quantumDim, if_pos ⟨hpent, Anyon.unitary_of_labels hrow hcol,
    ⟨fun x s h => (hleft x s h).symm, fun b => ⟨hcup b, hcupRev b, hunitL b, hunitR b, hdual b⟩⟩,
    fun x s h => (hright x s h).symm⟩]
  rfl

/-- The semion theory: the group of order two with its nontrivial 3-cocycle. -/
noncomputable def semion : FusionTheory ℤˣ :=
  ofMultiplicityFree (fun a b c => a * b = c) Anyon.semionF 1 (fun a => a⁻¹)
    (fun a => mul_one a) (fun a => one_mul a) (fun a => mul_inv_cancel a)
    (fun a => inv_mul_cancel a) (fun a b h => (mul_one a).symm.trans h)
    (fun a b h => (one_mul a).symm.trans h)
    (fun a b c u e e' => Anyon.F_mul_star_group
      (fun a b c => if a = -1 ∧ b = -1 ∧ c = -1 then (-1 : ℂ) else 1)
      (fun a b c => by split_ifs <;> simp) a b c u e e')
    (fun a b c u f f' => Anyon.star_F_mul_group
      (fun a b c => if a = -1 ∧ b = -1 ∧ c = -1 then (-1 : ℂ) else 1)
      (fun a b c => by split_ifs <;> simp) a b c u f f')
    (fun x w u _ => by simp [Anyon.semionF]) Anyon.pentagon_semionF
    (fun a => by unfold Anyon.semionF; split_ifs <;> simp)

/-- The Ising theory: the sectors `1`, `ε`, `σ` with the associativity relations of Kitaev's
gauge for the sign `κ = 1`. -/
noncomputable def ising : FusionTheory Anyon.Ising :=
  ofMultiplicityFree Anyon.Ising.fusion (Anyon.Ising.kitaevF 1) Anyon.Ising.one id
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Anyon.Ising.F_mul_star_kitaevF (one_pow 2)) (Anyon.Ising.star_F_mul_kitaevF (one_pow 2))
    (Anyon.Ising.kitaevF_one_middle 1) (Anyon.Ising.pentagon_kitaevF (one_pow 2))
    (fun a => by cases a <;> simp [Anyon.Ising.kitaevF, Anyon.Ising.fusion])

-- inhabitant: FusionTheory ising

/-- Semions have quantum dimension one. -/
theorem qdim_semion (a : ℤˣ) : semion.qdim a = 1 := by
  change ‖Anyon.semionF a a⁻¹ a a 1 1‖⁻¹ = 1
  unfold Anyon.semionF
  split_ifs <;> simp

/-- The fermion of the Ising theory has quantum dimension one. -/
theorem qdim_ising_ε : ising.qdim Anyon.Ising.ε = 1 := by
  change ‖Anyon.Ising.kitaevF 1 Anyon.Ising.ε Anyon.Ising.ε Anyon.Ising.ε Anyon.Ising.ε
    Anyon.Ising.one Anyon.Ising.one‖⁻¹ = 1
  simp [Anyon.Ising.kitaevF, Anyon.Ising.fusion]

/-- The vortex of the Ising theory has quantum dimension `√2`. -/
theorem qdim_ising_σ : ising.qdim Anyon.Ising.σ = √2 := by
  change ‖Anyon.Ising.kitaevF 1 Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ Anyon.Ising.σ
    Anyon.Ising.one Anyon.Ising.one‖⁻¹ = √2
  simp [Anyon.Ising.kitaevF, Anyon.Ising.fusion]

/-- In the Ising theory two vortices fuse to the vacuum and to the fermion, with multiplicity
one each, but not to a vortex. -/
theorem card_V_ising_σ_σ (c : Anyon.Ising) :
    Fintype.card (ising.V Anyon.Ising.σ Anyon.Ising.σ c) = if c = Anyon.Ising.σ then 0 else 1 := by
  change Fintype.card (PLift (Anyon.Ising.fusion Anyon.Ising.σ Anyon.Ising.σ c)) = _
  cases c <;> simp [Anyon.Ising.fusion]

/-- Example with multiplicities. Among the representations of the tetrahedral group the one of
dimension three is contained twice in its square; its quantum dimension is three. -/
theorem exists_card_V_eq_two : ∃ (T : FusionTheory (Option (ZMod 3))) (a : Option (ZMod 3)),
    Fintype.card (T.V a a a) = 2 ∧ T.qdim a = 3 :=
  ⟨Tetrahedral.family.theory, none, rfl, Tetrahedral.qdim_none⟩

/-- A sum of a constant over the basis of a splitting space without multiplicities. -/
theorem sum_plift_const (p : Prop) [Fintype (PLift p)] [Decidable p] (c : ℂ) :
    ∑ _x : PLift p, c = if p then c else 0 := by
  split_ifs with h
  · have : Unique (PLift p) := ⟨⟨⟨h⟩⟩, fun _ => Subsingleton.elim _ _⟩
    rw [Fintype.sum_unique]
  · have : IsEmpty (PLift p) := ⟨fun x => h x.down⟩
    rw [Fintype.sum_empty]

/-- The function on the group of order two with `f(-1,-1,-1) = i` and the other values `1`
violates the pentagon equation, so it does not give the F-symbols of a fusion theory with the
fusion rules of the group. -/
theorem not_exists_fusionTheory_I :
    ¬ ∃ T : FusionTheory ℤˣ, T.V = (fun a b c => PLift (a * b = c)) ∧
      ∀ (a b c u : ℤˣ) (l : Σ e, T.V a b e × T.V e c u) (r : Σ f, T.V a f u × T.V b c f),
        T.F a b c u l r = if a = -1 ∧ b = -1 ∧ c = -1 then Complex.I else 1 := by
  rintro ⟨⟨V, one, dual, F, unitL, unitR, cup, cupRev, _, _, _, _, _, _, _, hpent, _⟩, hV, hF⟩
  simp only at hV hF
  subst hV
  have e := hpent (-1) (-1) (-1) (-1) 1 1 (-1) (-1) 1 ⟨by decide⟩ ⟨by decide⟩ ⟨by decide⟩
    ⟨by decide⟩ ⟨by decide⟩ ⟨by decide⟩
  simp only [hF, sum_plift_const] at e
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)] at e
  norm_num [Units.ext_iff] at e

end Examples

end BasicTest

end FusionTheory

namespace ComplementaryLemmas

open FusionTheory BasicTest

/-- The fusion theories with the fusion rules of a finite group are the 3-cocycles of the group with
values of modulus one, normalised in the middle argument. -/
theorem exists_fusionTheory_iff_cocycle {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (f : G → G → G → ℂ) :
    (∃ T : FusionTheory G, T.V = (fun a b c => PLift (a * b = c)) ∧
      ∀ (a b c u : G) (l : Σ e, T.V a b e × T.V e c u) (r : Σ e, T.V a e u × T.V b c e),
        T.F a b c u l r = f a b c) ↔
      (∀ a b c, ‖f a b c‖ = 1) ∧ (∀ a b, f a 1 b = 1) ∧
        ∀ x y z w, f (x * y) z w * f x y (z * w) = f x y z * f x (y * z) w * f y z w := by
  constructor
  · rintro ⟨⟨V, one, dual, F, unitL, unitR, cup, cupRev, _, _, _, _, hrow, _, htri, hpent, _⟩,
      hV, hF⟩
    simp only at hV hF
    subst hV
    obtain rfl : one = 1 := mul_eq_left.1 (unitL 1).down
    refine ⟨fun a b c => ?_, fun a b => ?_, fun x y z w => ?_⟩
    · have : Unique (Σ e, PLift (a * e = a * b * c) × PLift (b * c = e)) :=
        ⟨⟨⟨b * c, ⟨(mul_assoc a b c).symm⟩, ⟨rfl⟩⟩⟩,
          fun r => (Anyon.sigma_plift_ext_iff _ _).2 r.2.2.down.symm⟩
      have h := hrow a b c (a * b * c) ⟨a * b, ⟨rfl⟩, ⟨rfl⟩⟩ ⟨a * b, ⟨rfl⟩, ⟨rfl⟩⟩
      rw [Fintype.sum_unique, hF, if_pos rfl, Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by exact_mod_cast h)
    · rw [← hF a 1 b (a * b), htri a b (a * b) ⟨rfl⟩]
    · have h := hpent x y z w (x * y * z * w) (x * y) (x * y * z) (y * (z * w)) (z * w) ⟨rfl⟩ ⟨rfl⟩
        ⟨rfl⟩ ⟨by simp only [mul_assoc]⟩ ⟨rfl⟩ ⟨rfl⟩
      simp only [hF, sum_plift_const] at h
      rw [if_pos (by simp only [mul_assoc]), Finset.sum_eq_single (y * z),
        if_pos (mul_assoc x y z).symm, if_pos rfl, if_pos (mul_assoc y z w)] at h
      · exact h
      · intro r _ hr
        rw [if_neg hr.symm, ite_self]
      · exact fun h => absurd (Finset.mem_univ _) h
  · rintro ⟨hn, h1, hp⟩
    exact ⟨ofMultiplicityFree (fun a b c => a * b = c) (fun a b c _ _ _ => f a b c) 1 (fun a => a⁻¹)
      mul_one one_mul mul_inv_cancel inv_mul_cancel (fun a b h => (mul_one a).symm.trans h)
      (fun a b h => (one_mul a).symm.trans h) (Anyon.F_mul_star_group f hn)
      (Anyon.star_F_mul_group f hn) (fun x w _ _ => h1 x w) ((Anyon.pentagon_group_iff f).2 hp)
      (fun a => norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)), rfl, fun _ _ _ _ _ _ => rfl⟩

/-- A left tree that goes to a right tree with amplitude of modulus one is the only one with this
right tree in its expansion. -/
theorem F_eq_zero_of_norm_eq_one {M : Type*} [Fintype M] [DecidableEq M] (T : FusionTheory M)
    {a b c u : M} {l l' : Σ e, T.V a b e × T.V e c u} {r : Σ f, T.V a f u × T.V b c f}
    (h : ‖T.F a b c u l r‖ = 1) (hl : l' ≠ l) : T.F a b c u l' r = 0 := by
  have h1 := sum_normSq_F_right T a b c u r
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), Complex.normSq_eq_norm_sq, h, one_pow,
    add_eq_left, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _] at h1
  exact Complex.normSq_eq_zero.1 (h1 l' (Finset.mem_erase.2 ⟨hl, Finset.mem_univ _⟩))

/-- The quantum dimension of a label is one exactly when the label is abelian, that is, when it
fuses with its antiparticle to the vacuum alone; otherwise it is greater than one. -/
theorem qdim_eq_one_iff {M : Type*} [Fintype M] [DecidableEq M] (T : FusionTheory M) (a : M) :
    T.qdim a = 1 ↔ ∀ e, Nonempty (T.V a (T.dual a) e) → e = T.one := by
  rw [qdim, inv_eq_one]
  constructor
  · rintro h e ⟨i⟩
    by_contra he
    have h' : ‖T.F (T.dual a) a (T.dual a) (T.dual a) ⟨T.one, T.cupRev a, T.unitR (T.dual a)⟩
        ⟨T.one, T.unitL (T.dual a), T.cup a⟩‖ = 1 := by rw [F_zigzag_star, norm_star, h]
    have h0 (l) : T.F e a (T.dual a) e l ⟨T.one, T.unitL e, T.cup a⟩ = 0 := by
      obtain ⟨q, b, c⟩ := l
      have hp := T.pentagon a (T.dual a) a (T.dual a) e e q (T.dual a) T.one i b c i
        (T.unitL (T.dual a)) (T.cup a)
      rw [Finset.sum_eq_single (T.unitL e) (fun g _ hg => absurd (T.unitL_unique e g) hg)
        (fun h => absurd (Finset.mem_univ _) h), F_vacuum_right, if_pos rfl, mul_one] at hp
      rw [hp]
      refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ =>
        Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hr : r = T.one
      · subst hr
        obtain rfl := T.vacuum_right _ _ k
        rw [T.unitL_unique _ k, eq_cupRev T a m,
          F_eq_zero_of_norm_eq_one T h fun hl => he (congrArg Sigma.fst hl), zero_mul, zero_mul]
      · rw [F_eq_zero_of_norm_eq_one T h' fun hl => hr (congrArg Sigma.fst hl), mul_zero]
    have h1 := sum_normSq_F_right T e a (T.dual a) e ⟨T.one, T.unitL e, T.cup a⟩
    simp [h0] at h1
  · intro h
    have h1 := sum_normSq_F_right T a (T.dual a) a a ⟨T.one, T.unitL a, T.cupRev a⟩
    rw [Finset.sum_eq_single ⟨T.one, T.cup a, T.unitR a⟩ ?_ fun h => absurd (Finset.mem_univ _) h,
      Complex.normSq_eq_norm_sq] at h1
    · exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
    · rintro ⟨e, x, y⟩ _ hl
      obtain rfl := h e ⟨x⟩
      rw [eq_cup T a x, T.unitR_unique a y] at hl
      exact absurd rfl hl

end ComplementaryLemmas
