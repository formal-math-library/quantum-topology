/-
Tests for braidings of fusion theories and their topological spins.
-/
import Canon.FusionTheory.Braiding
import Canon.Anyon.Witnesses.Semion
import Canon.Lemmas.Anyon.Ising.Spin
import Canon.Lemmas.Anyon.Invariants
import Canon.Lemmas.Anyon.UnitaryExchange
import Canon.Lemmas.FusionTheory.Braiding
import Canon.Lemmas.FusionTheory.Pointed
import Canon.Lemmas.FusionTheory.Tetrahedral
import Mathlib.LinearAlgebra.Matrix.InvariantBasisNumber
import Canon.Lemmas.FusionTheory.Spin

/-!
# Tests for braidings and topological spins

The semions, the group of order two with trivial associativity relations, the Ising anyons and
the Fibonacci anyons have braidings, with the topological spins that Kitaev finds for them; all
braidings of the first two are determined. So have the representations of the tetrahedral group,
with multiplicities. The pointed theory of a group that is not commutative has none. In every braided theory the vacuum has spin `1` and the reversed braiding has the
conjugate spins, and the spin does not depend on the orthonormal bases of the spaces in which
the exchange acts. For theories without multiplicities it is the invariant
`Anyon.topologicalSpin` of the symbols.
-/

namespace FusionTheory

open Matrix Complex

namespace BraidingTest

variable {M : Type*} [Fintype M] [DecidableEq M] (T : FusionTheory M)

/-! ### General properties -/

/-- The quantum dimension of the vacuum is one. -/
theorem qdim_vacuum : T.qdim T.one = 1 := by
  have key : ∀ (d : M) (_ : d = T.one) (x : T.V T.one d T.one) (y : T.V d T.one T.one),
      T.F T.one d T.one T.one ⟨T.one, x, T.unitR T.one⟩ ⟨T.one, T.unitL T.one, y⟩ = 1 := by
    intro d h x y
    subst h
    have h3 := T.triangle T.one T.one T.one (T.unitR T.one)
    rw [T.unitR_unique _ x, T.unitR_unique _ (T.unitL T.one), T.unitR_unique _ y] at *
    exact h3
  rw [qdim, key (T.dual T.one) (T.vacuum_left _ _ (T.cup T.one))]
  simp

/-- The exchange of two vacuum lines is trivial, and the vacuum has topological spin one: the
hexagon equation of three vacuum lines says that the scalar of this exchange is its own
square. -/
theorem topologicalSpin_vacuum (B : T.Braiding) :
    (∀ i j, B.R T.one T.one T.one i j = 1) ∧ T.topologicalSpin B T.one = 1 := by
  have : Unique (T.V T.one T.one T.one) := ⟨⟨T.unitR T.one⟩, T.unitR_unique _⟩
  set i₀ : T.V T.one T.one T.one := default
  have hF : T.F T.one T.one T.one T.one ⟨T.one, i₀, i₀⟩ ⟨T.one, i₀, i₀⟩ = 1 := by
    have h := T.triangle T.one T.one T.one i₀
    rwa [Subsingleton.elim (T.unitL T.one) i₀, Subsingleton.elim (T.unitR T.one) i₀] at h
  have hne : B.R T.one T.one T.one i₀ i₀ ≠ 0 := by
    intro h0
    have h := congrFun (congrFun (B.R_mul_conjTranspose T.one T.one T.one) i₀) i₀
    rw [Matrix.mul_apply, Fintype.sum_unique, Subsingleton.elim default i₀, h0, zero_mul,
      Matrix.one_apply_eq] at h
    exact zero_ne_one h
  have hone : B.R T.one T.one T.one i₀ i₀ = 1 := by
    have h := B.hexagon T.one T.one T.one T.one T.one T.one i₀ i₀ i₀ i₀
    rw [Finset.sum_eq_single T.one (fun r _ hr => ?_)
      (fun hh => absurd (Finset.mem_univ _) hh)] at h
    · simp only [Fintype.sum_unique, Subsingleton.elim default i₀, hF, mul_one, one_mul] at h
      exact mul_right_cancel₀ hne (h.trans (one_mul _).symm)
    · have : IsEmpty (T.V T.one r T.one) := ⟨fun g => hr (T.vacuum_left _ _ g)⟩
      exact Fintype.sum_empty _
  refine ⟨fun i j => by rw [Subsingleton.elim i i₀, Subsingleton.elim j i₀, hone], ?_⟩
  rw [topologicalSpin, qdim_vacuum, Finset.sum_eq_single T.one (fun c _ hc => ?_)
    (fun hh => absurd (Finset.mem_univ _) hh)]
  · rw [Matrix.trace, Fintype.sum_unique, Matrix.diag_apply, Subsingleton.elim default i₀, hone,
      qdim_vacuum]
    simp
  · have : IsEmpty (T.V T.one T.one c) := ⟨fun g => hc (T.vacuum_left _ _ g).symm⟩
    rw [Matrix.trace, Fintype.sum_empty, mul_zero]

/-- The clockwise exchanges of a braiding form a braiding, whose topological spins are the
complex conjugates of those of the given one. -/
theorem exists_reverse (B : T.Braiding) :
    ∃ B' : T.Braiding, (∀ a b c, B'.R a b c = (B.R b a c)ᴴ) ∧
      ∀ a, T.topologicalSpin B' a = star (T.topologicalSpin B a) := by
  refine ⟨⟨fun a b c => (B.R b a c)ᴴ, fun a b c => ?_, fun a b c => ?_, fun x y z u p q i j k l =>
    B.hexagon_clockwise x y z u p q i j k l, fun x y z u p q i j k l => ?_⟩,
    fun _ _ _ => rfl, fun a => ?_⟩
  · rw [conjTranspose_conjTranspose, B.conjTranspose_mul_R]
  · rw [conjTranspose_conjTranspose, B.R_mul_conjTranspose]
  · simpa only [conjTranspose_conjTranspose] using B.hexagon x y z u p q i j k l
  · simp only [topologicalSpin, trace_conjTranspose, star_mul', star_inv₀, star_sum,
      Complex.star_def, Complex.conj_ofReal]

/-- The topological spin does not depend on the orthonormal bases: it may be computed from the
exchange of two particles `a` written in any orthonormal bases `U c` of the spaces of splittings
into `a a`. -/
theorem topologicalSpin_eq_rebased (B : T.Braiding) (a : M)
    (U : ∀ c, Matrix (T.V a a c) (T.V a a c) ℂ) (hU : ∀ c, (U c)ᴴ * U c = 1) :
    T.topologicalSpin B a =
      (T.qdim a : ℂ)⁻¹ * ∑ c, (T.qdim c : ℂ) * (U c * B.R a a c * (U c)ᴴ).trace := by
  rw [topologicalSpin]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Matrix.trace_mul_cycle, hU c, Matrix.one_mul]

/-- Where every exchange of two particles `a` acts on its space by a scalar `r c`, each channel
counts with its multiplicity. -/
theorem topologicalSpin_of_scalar (B : T.Braiding) (a : M) (r : M → ℂ)
    (h : ∀ c, B.R a a c = r c • (1 : Matrix (T.V a a c) (T.V a a c) ℂ)) :
    T.topologicalSpin B a =
      (T.qdim a : ℂ)⁻¹ * ∑ c, (T.qdim c : ℂ) * (Fintype.card (T.V a a c) * r c) := by
  rw [topologicalSpin]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [h c, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm (r c)]

/-- In a braided theory two labels fuse in both orders in equally many ways. -/
theorem card_swap (B : T.Braiding) (a b c : M) :
    Fintype.card (T.V a b c) = Fintype.card (T.V b a c) :=
  Matrix.square_of_invertible (B.R a b c) (B.R a b c)ᴴ (B.R_mul_conjTranspose a b c)
    (B.conjTranspose_mul_R a b c)

/-- The exchange with the vacuum is trivial, on either side. -/
theorem R_vacuum (B : T.Braiding) (a : M) :
    B.R a T.one a (T.unitL a) (T.unitR a) = 1 ∧ B.R T.one a a (T.unitR a) (T.unitL a) = 1 := by
  obtain ⟨B', h, -⟩ := exists_reverse T B
  refine ⟨B.R_vacuum_right a, ?_⟩
  have h1 := B'.R_vacuum_right a
  rw [h, conjTranspose_apply] at h1
  simpa using congrArg star h1

/-- The topological spin is a phase, and a label and its antiparticle have the same one. -/
theorem norm_topologicalSpin (B : T.Braiding) (a : M) :
    ‖T.topologicalSpin B a‖ = 1 ∧ T.topologicalSpin B (T.dual a) = T.topologicalSpin B a :=
  ⟨B.norm_topologicalSpin a, B.topologicalSpin_dual a⟩

/-- Moving a particle `b` once around a particle `a` acts on the splittings of `c` into `a` and `b`
as the scalar `θ_c / (θ_a θ_b)`. -/
theorem R_mul_R (B : T.Braiding) (a b c : M) :
    B.R a b c * B.R b a c =
      (T.topologicalSpin B c / (T.topologicalSpin B a * T.topologicalSpin B b)) • 1 :=
  B.R_mul_R a b c

/-! ### Examples -/

/-- The trivial theory has a braiding, in which the vacuum has spin one. -/
theorem exists_braiding_trivial :
    ∃ B : trivial.Braiding, trivial.topologicalSpin B () = 1 := by
  have hc : ∀ a b c (i j : trivial.V a b c), i = j :=
    fun _ _ _ => Subsingleton.elim (α := Unit)
  have hs : ∀ a b c (f : trivial.V a b c → ℂ) (z : ℂ), (∀ i, f i = z) → ∑ i, f i = z := by
    intro a b c f z h
    exact (Finset.sum_eq_single (() : trivial.V a b c)
      (fun i _ hi => absurd (hc a b c i ()) hi)
      (fun hh => absurd (Finset.mem_univ _) hh)).trans (h _)
  refine ⟨⟨fun _ _ _ => Matrix.of fun _ _ => 1, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b c
    ext i j
    rw [Matrix.mul_apply, hs _ _ _ _ 1 (fun k => by simp), Matrix.one_apply, if_pos (hc a b c i j)]
  · intro a b c
    ext i j
    rw [Matrix.mul_apply, hs _ _ _ _ 1 (fun k => by simp), Matrix.one_apply, if_pos (hc b a c i j)]
  · intros
    refine (hs _ _ _ _ 1 fun i' => hs _ _ _ _ 1 fun m => ?_).trans ?_
    · exact (by simp : (1 : ℂ) * 1 * 1 = 1)
    · refine ((Fintype.sum_unique _).trans ?_).symm
      refine hs _ _ _ _ 1 fun g => hs _ _ _ _ 1 fun h => hs _ _ _ _ 1 fun g' => ?_
      exact (by simp : (1 : ℂ) * 1 * 1 = 1)
  · intros
    refine (hs _ _ _ _ 1 fun i' => hs _ _ _ _ 1 fun m => ?_).trans ?_
    · exact (by simp : star (1 : ℂ) * 1 * star 1 = 1)
    · refine ((Fintype.sum_unique _).trans ?_).symm
      refine hs _ _ _ _ 1 fun g => hs _ _ _ _ 1 fun h => hs _ _ _ _ 1 fun g' => ?_
      exact (by simp : (1 : ℂ) * star 1 * 1 = 1)
  · simp only [topologicalSpin, qdim_trivial, Fintype.sum_unique, Matrix.trace]
    rw [hs _ _ _ _ 1 fun i => by simp]
    simp

/-- A group that is not commutative gives a pointed theory without braiding. -/
theorem isEmpty_braiding_pointed {G : Type*} [Group G] [Fintype G] [DecidableEq G] (x y : G)
    (h : x * y ≠ y * x) : IsEmpty (pointed G).Braiding := by
  refine ⟨fun B => ?_⟩
  have hc := card_swap (pointed G) B x y (x * y)
  rw [card_V_pointed, card_V_pointed, if_pos rfl, if_neg (Ne.symm h)] at hc
  exact one_ne_zero hc

/-- The basis vector of an allowed vertex of the semion theory. -/
def semionVertex {a b c : ℤˣ} (h : a * b = c) : semion.V a b c :=
  ⟨h⟩

/-- The basis vector of an allowed vertex of the pointed theory of the group of order two. -/
def pointedVertex {a b c : ℤˣ} (h : a * b = c) : (pointed ℤˣ).V a b c :=
  ⟨h⟩

/-- For each of `s = i` and `s = -i` the semions have a braiding in which two semions are
exchanged with the phase `s`, and this phase is their topological spin. -/
theorem exists_braiding_semion (s : ℂ) (hs : s = I ∨ s = -I) :
    ∃ B : semion.Braiding,
      B.R (-1) (-1) 1 (semionVertex (by decide)) (semionVertex (by decide)) = s ∧
        semion.topologicalSpin B (-1) = s := by
  have hn : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have hsq : s ^ 2 = -1 := by rcases hs with rfl | rfl <;> simp
  have hH := (Anyon.hexagon_semionF_iff s).2 hsq
  refine ⟨Braiding.ofLabels Anyon.pentagon_semionF Anyon.unitary_semionF Anyon.semionF_triangle
    Anyon.semionF_duality (Anyon.semionR_unitary hn) hH, ?_, ?_⟩
  · change Anyon.semionR s (-1) (-1) 1 = s
    simp [Anyon.semionR]
  · refine (topologicalSpin_ofLabels _ _ _ _ _ hH (-1)).trans ?_
    rw [Anyon.topologicalSpin, if_pos ⟨Anyon.pentagon_semionF, Anyon.unitary_semionF,
      Anyon.semionF_triangle, Anyon.semionF_duality, fun x y h => by rw [← h, mul_one],
      Anyon.semionR_unitary hn, hH⟩]
    have hd : ∀ a, Anyon.quantumDim (fun a b c : ℤˣ => a * b = c) Anyon.semionF 1
        (fun a => a⁻¹) a = 1 := fun a => by
      rw [Anyon.quantumDim_eq Anyon.pentagon_semionF Anyon.unitary_semionF Anyon.semionF_duality]
      unfold Anyon.semionF
      split_ifs <;> norm_num
    simp only [hd]
    simp [Anyon.semionR]

/-- The semions have no other exchange: in every braiding of the semion theory two semions are
exchanged with the phase `i` or `-i`, so neither bosons nor fermions occur. -/
theorem exchange_semion (B : semion.Braiding) :
    B.R (-1) (-1) 1 (semionVertex (by decide)) (semionVertex (by decide)) = I ∨
      B.R (-1) (-1) 1 (semionVertex (by decide)) (semionVertex (by decide)) = -I := by
  have hne : B.R (-1) 1 (-1) (semionVertex (by decide)) (semionVertex (by decide)) ≠ 0 := by
    intro h0
    have : Unique (semion.V 1 (-1) (-1)) :=
      ⟨⟨semionVertex (by decide)⟩, fun _ => Subsingleton.elim (α := PLift _) _ _⟩
    have e := congrFun (congrFun (B.R_mul_conjTranspose (-1) 1 (-1)) (semionVertex (by decide)))
      (semionVertex (by decide))
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] at e
    change B.R (-1) 1 (-1) (semionVertex (by decide)) (semionVertex (by decide)) * _ = _ at e
    rw [h0, zero_mul] at e
    exact zero_ne_one e
  have e := B.hexagon (-1) 1 1 (-1) (-1) (-1) (semionVertex (by decide))
    (semionVertex (by decide)) (semionVertex (by decide)) (semionVertex (by decide))
  have f := B.hexagon (-1) (-1) (-1) (-1) 1 1 (semionVertex (by decide))
    (semionVertex (by decide)) (semionVertex (by decide)) (semionVertex (by decide))
  rw [Finset.sum_eq_single (1 : ℤˣ) (fun r _ hr => ?_)
    (fun hh => absurd (Finset.mem_univ _) hh)] at e
  rw [Finset.sum_eq_single (1 : ℤˣ) (fun r _ hr => ?_)
    (fun hh => absurd (Finset.mem_univ _) hh)] at f
  · change ∑ _i : PLift ((1 : ℤˣ) * -1 = -1), ∑ _m : PLift ((-1 : ℤˣ) * 1 = -1),
        B.R (-1) 1 (-1) (semionVertex (by decide)) (semionVertex (by decide)) *
            semionCocycle 1 (-1) 1 *
          B.R (-1) 1 (-1) (semionVertex (by decide)) (semionVertex (by decide)) =
      ∑ _g : PLift ((-1 : ℤˣ) * 1 = -1), ∑ _h : PLift ((1 : ℤˣ) * 1 = 1),
        ∑ _g' : PLift ((1 : ℤˣ) * -1 = -1),
          semionCocycle (-1) 1 1 *
            B.R (-1) 1 (-1) (semionVertex (by decide)) (semionVertex (by decide)) *
            semionCocycle 1 1 (-1) at e
    change ∑ _i : PLift ((-1 : ℤˣ) * -1 = 1), ∑ _m : PLift ((-1 : ℤˣ) * -1 = 1),
        B.R (-1) (-1) 1 (semionVertex (by decide)) (semionVertex (by decide)) *
            semionCocycle (-1) (-1) (-1) *
          B.R (-1) (-1) 1 (semionVertex (by decide)) (semionVertex (by decide)) =
      ∑ _g : PLift ((-1 : ℤˣ) * 1 = -1), ∑ _h : PLift ((-1 : ℤˣ) * -1 = 1),
        ∑ _g' : PLift ((1 : ℤˣ) * -1 = -1),
          semionCocycle (-1) (-1) (-1) *
            B.R (-1) 1 (-1) (semionVertex (by decide)) (semionVertex (by decide)) *
            semionCocycle (-1) (-1) (-1) at f
    rw [sum_plift _ _ fun _ => sum_plift _ _ fun _ => rfl,
      sum_plift _ _ fun _ => sum_plift _ _ fun _ => sum_plift _ _ fun _ => rfl] at e f
    simp +decide only [semionCocycle, if_true, if_false, mul_one, one_mul] at e f
    rw [mul_right_cancel₀ hne (e.trans (one_mul _).symm)] at f
    generalize B.R (-1) (-1) 1 (semionVertex (by decide)) (semionVertex (by decide)) = s at f ⊢
    have h : (s - I) * (s + I) = 0 := by linear_combination -f - Complex.I_sq
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (by linear_combination h)
  · have : IsEmpty (semion.V (-1) r (-1)) := ⟨fun g => hr (mul_eq_left.1 g.down)⟩
    exact Fintype.sum_empty _
  · have : IsEmpty (semion.V (-1) r (-1)) := ⟨fun g => hr (mul_eq_left.1 g.down)⟩
    exact Fintype.sum_empty _

/-- With trivial associativity relations on the group of order two every braiding is trivial
with the vacuum on either side. -/
theorem braiding_pointed_vacuum (B : (pointed ℤˣ).Braiding) :
    B.R 1 (-1) (-1) (pointedVertex (by decide)) (pointedVertex (by decide)) = 1 ∧
      B.R (-1) 1 (-1) (pointedVertex (by decide)) (pointedVertex (by decide)) = 1 := by
  have hU : ∀ {a b c : ℤˣ} (h : a * b = c),
      B.R a b c (pointedVertex h) (pointedVertex ((mul_comm b a).trans h)) ≠ 0 := by
    intro a b c h h0
    have e := congrFun (congrFun (B.R_mul_conjTranspose a b c) (pointedVertex h)) (pointedVertex h)
    have : Unique ((pointed ℤˣ).V b a c) :=
      ⟨⟨pointedVertex ((mul_comm b a).trans h)⟩, fun _ => Subsingleton.elim (α := PLift _) _ _⟩
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.one_apply_eq] at e
    change B.R a b c (pointedVertex h) (pointedVertex _) * _ = _ at e
    rw [h0, zero_mul] at e
    exact zero_ne_one e
  constructor
  · have e := B.hexagon_clockwise (-1) 1 1 (-1) (-1) (-1) (pointedVertex (by decide))
      (pointedVertex (by decide)) (pointedVertex (by decide)) (pointedVertex (by decide))
    have h0 := hU (a := 1) (b := -1) (c := -1) (by decide)
    rw [Finset.sum_eq_single (1 : ℤˣ) (fun r _ hr => ?_)
      (fun hh => absurd (Finset.mem_univ _) hh)] at e
    · change ∑ _i : PLift ((1 : ℤˣ) * -1 = -1), ∑ _m : PLift ((-1 : ℤˣ) * 1 = -1),
          star (B.R 1 (-1) (-1) (pointedVertex (by decide)) (pointedVertex (by decide))) * 1 *
            star (B.R 1 (-1) (-1) (pointedVertex (by decide)) (pointedVertex (by decide))) =
        ∑ _g : PLift ((-1 : ℤˣ) * 1 = -1), ∑ _h : PLift ((1 : ℤˣ) * 1 = 1),
          ∑ _g' : PLift ((1 : ℤˣ) * -1 = -1),
            1 * star (B.R 1 (-1) (-1) (pointedVertex (by decide)) (pointedVertex (by decide))) *
              1 at e
      rw [sum_plift _ _ fun _ => sum_plift _ _ fun _ => rfl,
        sum_plift _ _ fun _ => sum_plift _ _ fun _ => sum_plift _ _ fun _ => rfl] at e
      simp +decide only [if_true, mul_one, one_mul] at e
      have := mul_right_cancel₀ (star_ne_zero.2 h0) (e.trans (one_mul _).symm)
      simpa using congrArg star this
    · have : IsEmpty ((pointed ℤˣ).V (-1) r (-1)) := ⟨fun g => hr (mul_eq_left.1 g.down)⟩
      exact Fintype.sum_empty _
  · have e := B.hexagon (-1) 1 1 (-1) (-1) (-1) (pointedVertex (by decide))
      (pointedVertex (by decide)) (pointedVertex (by decide)) (pointedVertex (by decide))
    have h0 := hU (a := -1) (b := 1) (c := -1) (by decide)
    rw [Finset.sum_eq_single (1 : ℤˣ) (fun r _ hr => ?_)
      (fun hh => absurd (Finset.mem_univ _) hh)] at e
    · change ∑ _i : PLift ((1 : ℤˣ) * -1 = -1), ∑ _m : PLift ((-1 : ℤˣ) * 1 = -1),
          B.R (-1) 1 (-1) (pointedVertex (by decide)) (pointedVertex (by decide)) * 1 *
            B.R (-1) 1 (-1) (pointedVertex (by decide)) (pointedVertex (by decide)) =
        ∑ _g : PLift ((-1 : ℤˣ) * 1 = -1), ∑ _h : PLift ((1 : ℤˣ) * 1 = 1),
          ∑ _g' : PLift ((1 : ℤˣ) * -1 = -1),
            1 * B.R (-1) 1 (-1) (pointedVertex (by decide)) (pointedVertex (by decide)) *
              1 at e
      rw [sum_plift _ _ fun _ => sum_plift _ _ fun _ => rfl,
        sum_plift _ _ fun _ => sum_plift _ _ fun _ => sum_plift _ _ fun _ => rfl] at e
      simp +decide only [if_true, mul_one, one_mul] at e
      exact mul_right_cancel₀ h0 (e.trans (one_mul _).symm)
    · have : IsEmpty ((pointed ℤˣ).V (-1) r (-1)) := ⟨fun g => hr (mul_eq_left.1 g.down)⟩
      exact Fintype.sum_empty _

/-- For the Ising anyons with `κ = 1` there is a braiding with Kitaev's exchanges for each of his
solutions `θ`, `α`, and the spins of the sectors `1`, `ε`, `σ` are `1`, `-1`, `θ`. -/
theorem exists_braiding_ising (θ α : ℂ) (hα : α = 1 ∨ α = -1)
    (hθ : θ ^ 2 = 1 * (1 + I * α) / ((√2 : ℝ) : ℂ)) :
    ∃ B : ising.Braiding, ising.topologicalSpin B Anyon.Ising.one = 1 ∧
      ising.topologicalSpin B Anyon.Ising.ε = -1 ∧ ising.topologicalSpin B Anyon.Ising.σ = θ := by
  have hα2 : α ^ 2 = 1 := by rcases hα with rfl | rfl <;> norm_num
  have h1 : (1 : ℂ) ^ 2 = 1 := one_pow 2
  have hH := (Anyon.Ising.hexagon_kitaevR_iff hα2 h1).2 hθ
  refine ⟨Braiding.ofLabels (Anyon.Ising.pentagon_kitaevF h1) (Anyon.Ising.unitary_kitaevF h1)
    (Anyon.Ising.kitaevF_triangle 1) (Anyon.Ising.kitaevF_duality one_ne_zero)
    (Anyon.Ising.kitaevR_unitary_of_hexagon hα2 h1 hH) hH, ?_, ?_, ?_⟩
  · exact (topologicalSpin_ofLabels _ _ _ _ _ hH _).trans
      (Anyon.Ising.topologicalSpin_one hα2 h1 hH)
  · exact (topologicalSpin_ofLabels _ _ _ _ _ hH _).trans
      (Anyon.Ising.topologicalSpin_ε hα2 h1 hH)
  · exact (topologicalSpin_ofLabels _ _ _ _ _ hH _).trans
      (Anyon.Ising.topologicalSpin_σ hα2 h1 hθ)

/-- The Fibonacci anyons have a braiding, with the exchanges `fibR` (two particles are exchanged
with the phases `e^{-4πi/5}` and `e^{3πi/5}` on their two channels), in which the particle has
spin `e^{4πi/5}`: the sum over the channels is `(e^{-4πi/5} + φ e^{3πi/5})/φ`. -/
theorem exists_braiding_fibonacci :
    ∃ B : fibonacci.Braiding, (∀ a b c i j, B.R a b c i j = Anyon.fibR a b c) ∧
      fibonacci.topologicalSpin B false = 1 ∧
      fibonacci.topologicalSpin B true = cexp (4 * Real.pi * I / 5) := by
  refine ⟨Braiding.ofLabels Anyon.pentagon_fibF Anyon.unitary_fibF Anyon.fibF_triangle
    Anyon.fibF_duality Anyon.fibR_unitary Anyon.hexagon_fibF, fun _ _ _ _ _ => rfl, ?_, ?_⟩
  · exact (topologicalSpin_vacuum fibonacci _).2
  · have hφ := Anyon.fib_goldenRatio_sq
    have h0 := Anyon.fib_goldenRatio_ne_zero
    have hω := Anyon.fib_cexp_sq
    have d1 : Anyon.quantumDim Anyon.fibN Anyon.fibF false id true = Real.goldenRatio := by
      rw [Anyon.quantumDim_eq Anyon.pentagon_fibF Anyon.unitary_fibF Anyon.fibF_duality, id,
        Anyon.fibF_amplitude, norm_inv, inv_inv, Complex.norm_real,
        Real.norm_of_nonneg Real.goldenRatio_pos.le]
    have d0 : Anyon.quantumDim Anyon.fibN Anyon.fibF false id false = 1 := by
      rw [Anyon.quantumDim_eq Anyon.pentagon_fibF Anyon.unitary_fibF Anyon.fibF_duality, id,
        Anyon.fibF, if_pos (by decide), if_neg (by decide), norm_one, inv_one]
    refine (topologicalSpin_ofLabels _ _ _ _ _ Anyon.hexagon_fibF true).trans ?_
    have r1 : Anyon.fibR true true true = cexp (Real.pi * I / 5) ^ 3 := by
      rw [Anyon.fibR, if_pos (by decide), if_pos (by decide), if_neg (by decide),
        Anyon.fib_cexp_three]
    have r0 : Anyon.fibR true true false = -cexp (Real.pi * I / 5) := by
      rw [Anyon.fibR, if_pos (by decide), if_pos (by decide), if_pos rfl, Anyon.fib_cexp_neg_four]
    rw [Anyon.topologicalSpin,
      if_pos ⟨Anyon.pentagon_fibF, Anyon.unitary_fibF, Anyon.fibF_triangle, Anyon.fibF_duality,
        Anyon.right_unit_of_exchange Anyon.fibF_duality Anyon.fibR_unitary, Anyon.fibR_unitary,
        Anyon.hexagon_fibF⟩,
      Fintype.sum_bool, if_pos (by decide), if_pos (by decide), d1, d0, r1, r0,
      Anyon.fib_cexp_four, Complex.ofReal_one]
    generalize cexp (Real.pi * I / 5) = ω at hω
    generalize ((Real.goldenRatio : ℝ) : ℂ) = g at hφ h0 hω
    grind

/-- **Multiplicities.** The irreducible representations of the tetrahedral group, the characters
`some c` and the three-dimensional one `none`, form a braided theory. The product of the latter with
itself contains each character once and the three-dimensional representation twice, and the exchange
of the two factors permutes these two splittings up to phases. So the spin is `(1 + 1 + 1 + 3 · 0)/3`:
the trace of the exchange counts, not its determinant. -/
theorem exists_braiding_tetrahedral :
    ∃ (T : FusionTheory (Option (ZMod 3))) (B : T.Braiding) (e : T.V none none none ≃ Fin 2),
      T.qdim none = 3 ∧ Matrix.reindex e e (B.R none none none) = !![0, -I; I, 0] ∧
        (∀ c, T.qdim (some c) = 1 ∧ Fintype.card (T.V none none (some c)) = 1 ∧
          B.R none none (some c) = 1) ∧ T.topologicalSpin B none = 1 := by
  refine ⟨Tetrahedral.family.theory, Tetrahedral.family.braiding,
    (⟨fun b => if b then 0 else 1, fun i => i = 0, by decide, by decide⟩ : Bool ≃ Fin 2),
    Tetrahedral.qdim_none, ?_, fun c => ⟨Tetrahedral.qdim_some c, rfl, ?_⟩,
    Tetrahedral.topologicalSpin_none⟩
  · ext i j
    fin_cases i <;> fin_cases j
    · exact Tetrahedral.R_self true
    · exact Tetrahedral.R_true_false
    · exact Tetrahedral.R_false_true
    · exact Tetrahedral.R_self false
  · ext ⟨⟩ ⟨⟩
    exact (Tetrahedral.R_some c).trans (Matrix.one_apply_eq _).symm

/-- For symbols without multiplicities the topological spin of the braided fusion theory that
they form is the invariant `Anyon.topologicalSpin` of the symbols. -/
theorem topologicalSpin_multiplicityFree (N : M → M → M → Prop) [∀ a b c, Decidable (N a b c)]
    (F : M → M → M → M → M → M → ℂ) (one : M) (dual : M → M) (R : M → M → M → ℂ)
    (hP : Anyon.Pentagon N F) (hU : Anyon.Unitary N F) (hT : Anyon.Triangle N F one)
    (hD : Anyon.Duality N F one dual)
    (hR : ∀ a b c, N a b c → N b a c ∧ ‖R a b c‖ = 1) (hH : Anyon.Hexagon N F R) :
    ∃ B : (FusionTheory.ofLabels hP hU hT hD).Braiding,
      (∀ a b c i j, B.R a b c i j = R a b c) ∧
        ∀ a, (FusionTheory.ofLabels hP hU hT hD).topologicalSpin B a =
          Anyon.topologicalSpin N F one dual R a :=
  ⟨Braiding.ofLabels hP hU hT hD hR hH, fun _ _ _ _ _ => rfl,
    topologicalSpin_ofLabels hP hU hT hD hR hH⟩

end BraidingTest

end FusionTheory
