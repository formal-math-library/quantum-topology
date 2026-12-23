/-
Tests of Wehrli's category of dotted cobordisms and of the formal bracket over it.
-/
import Canon.BarNatan.DottedShifted
import Canon.BarNatan.OrientedTangle
import Canon.Khovanov.Mutation
import Canon.Khovanov.Mutation.Region.Sanity
import Canon.Lemmas.BarNatan.DottedCircle
import Canon.Lemmas.BarNatan.DottedInvariance
import Canon.Lemmas.Khovanov.MarkedRegion.DiscDegree
import Canon.Lemmas.Khovanov.MarkedRegion.Grading
import Canon.Lemmas.StatementNotions.Mutation.EllGrading
import Canon.Lemmas.StatementNotions.Mutation.EvaluationFunctor
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests of Wehrli's formal bracket

* The three relations hold; the double dot relation follows from them; a sphere with two dots
  is zero, while the powers of the sphere with three dots are linearly independent and the two
  disks bounded by a circle are independent: nothing collapses and `t` is free.
* Setting the three-dotted sphere to zero gives Bar-Natan's category over `𝔽₂`, and sends the
  bracket to his dotted Khovanov complex, with the same shifts.
* A circle is `∅{1} ⊕ ∅{-1}` in degree zero, and the disks have only their own degrees.
* The category is graded by `e - 2d`: a cobordism that is not zero joins `O{m}` to `O'{m'}` only
  if `e - 2d + m' - m` is zero; shifting both ends changes nothing; the curtain over an arc has
  Euler characteristic one and degree zero.
* The shifts of the bracket of a strand, of the two curls and of the two sides of the second
  Reidemeister move, which agree in degree zero.
* Setting the three-dotted sphere to one is consistent: the Lee evaluation.
* The differential of a circle with one curl is not zero.
* On a curtain over an arc two dots are the sphere with three dots beside it and a handle is
  zero; the sphere with three dots lowers the degree by four.
* At a positive crossing the oriented smoothing is in degree zero, at a negative one also.
* The same degree rule holds over every region of the plane.  Over the closed unit disc the category
  of embedded surfaces is equivalent to the one without the embedding.  Over an annulus a circle
  about the hole has only the zero morphism to the empty curve, whatever the shifts.
-/

noncomputable section

namespace KhovanovB.Wehrli.BracketTests

open CategoryTheory BarNatan DottedCobordism

variable {k : ℕ} {O O' : Smoothing k}

/-- A formal combination listed among the local relations is zero. -/
theorem quotient_map_eq_zero {x : Cob3Dot.freeOf (ZMod 2) O ⟶ Cob3Dot.freeOf (ZMod 2) O'}
    (hx : x ∈ localGen O O') : (CobEll.quotient k).map x = 0 := by
  have h : localRel k x 0 := AddSubgroup.subset_closure
    ⟨O, O', 𝟙 _, x, 𝟙 _, hx, by rw [sub_zero, Category.comp_id, Category.id_comp]⟩
  exact (CategoryTheory.Quotient.sound (localRel k) h).trans ((CobEll.quotient k).map_zero _ _)

/-- A sphere without dots kills a cobordism. -/
theorem sphere (C : DottedCobordism O O') (h : (0, 0) ∈ C.closed) : CobEll.homMk C = 0 :=
  quotient_map_eq_zero (Or.inl ⟨C, h, rfl⟩)

/-- A sphere with one dot may be removed. -/
theorem dottedSphere (C : DottedCobordism O O') :
    CobEll.homMk (C.addClosed 0 1) = CobEll.homMk C := by
  have h := quotient_map_eq_zero (Or.inr (Or.inl ⟨C, rfl⟩) : _ ∈ localGen O O')
  rw [Functor.map_sub, sub_eq_zero] at h
  exact h

/-- A tube is the sum of its two cuttings. -/
theorem neckCutting (D : DottedCobordism (O.addLoops 2) O') :
    CobEll.homMk ((neck O).comp D) =
      CobEll.homMk ((caps O ![1, 0]).comp D) + CobEll.homMk ((caps O ![0, 1]).comp D) := by
  have h := quotient_map_eq_zero (Or.inr (Or.inr ⟨D, rfl⟩) : _ ∈ localGen O O')
  rw [Functor.map_sub, Functor.map_add, sub_eq_zero] at h
  exact h

/-- Neck cutting on the tube over a circle. -/
theorem id_circle :
    CobEll.homMk (cap 1) ≫ CobEll.homMk (cup 0) + CobEll.homMk (cap 0) ≫ CobEll.homMk (cup 1) =
      𝟙 (CobEll.of (Smoothing.circles 1)) := by
  have h := neckCutting uTurn
  have h0 : (neck (Smoothing.circles 1)).comp uTurn =
      DottedCobordism.id (Smoothing.circles 1) := by decide
  have h1 : (caps (Smoothing.circles 1) ![1, 0]).comp uTurn = (cap 1).comp (cup 0) := by decide
  have h2 : (caps (Smoothing.circles 1) ![0, 1]).comp uTurn = (cap 0).comp (cup 1) := by decide
  rw [h0, h1, h2, CobEll.homMk_id, ← CobEll.homMk_comp, ← CobEll.homMk_comp] at h
  exact h.symm

/-- A disk below a disk: the values of the spheres with no dot and with one dot. -/
theorem cup_cap :
    CobEll.homMk (cup 0) ≫ CobEll.homMk (cap 0) = 0 ∧
      CobEll.homMk (cup 0) ≫ CobEll.homMk (cap 1) = 𝟙 (CobEll.of (Smoothing.circles 0)) ∧
      CobEll.homMk (cup 1) ≫ CobEll.homMk (cap 0) = 𝟙 (CobEll.of (Smoothing.circles 0)) := by
  have h0 : ((0, 0) : ℕ × ℕ) ∈ ((cup 0).comp (cap 0)).closed := by decide
  have h1 : (cup 0).comp (cap 1) = (DottedCobordism.id (Smoothing.circles 0)).addClosed 0 1 := by
    decide
  have h2 : (cup 1).comp (cap 0) = (DottedCobordism.id (Smoothing.circles 0)).addClosed 0 1 := by
    decide
  rw [CobEll.homMk_comp, CobEll.homMk_comp, CobEll.homMk_comp, h1, h2, dottedSphere,
    CobEll.homMk_id]
  exact ⟨sphere _ h0, rfl, rfl⟩

/-- A morphism plus itself is zero. -/
theorem add_self {X Y : CobEll k} (f : X ⟶ Y) : f + f = 0 := by
  rw [← two_smul (ZMod 2) f, show (2 : ZMod 2) = 0 from by decide, zero_smul]

/-- A sphere with two dots is zero. -/
theorem twoDottedSphere : CobEll.homMk (cup 1) ≫ CobEll.homMk (cap 1) = 0 := by
  calc CobEll.homMk (cup 1) ≫ CobEll.homMk (cap 1)
      = CobEll.homMk (cup 1) ≫ (CobEll.homMk (cap 1) ≫ CobEll.homMk (cup 0) +
          CobEll.homMk (cap 0) ≫ CobEll.homMk (cup 1)) ≫ CobEll.homMk (cap 1) := by
        rw [id_circle, Category.id_comp]
    _ = (CobEll.homMk (cup 1) ≫ CobEll.homMk (cap 1)) ≫
          (CobEll.homMk (cup 0) ≫ CobEll.homMk (cap 1)) +
        (CobEll.homMk (cup 1) ≫ CobEll.homMk (cap 0)) ≫
          (CobEll.homMk (cup 1) ≫ CobEll.homMk (cap 1)) := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    _ = 0 := by rw [cup_cap.2.1, cup_cap.2.2, Category.comp_id, Category.id_comp, add_self]

/-- The sphere with three dots. -/
abbrev t : CobEll.of (Smoothing.circles 0) ⟶ CobEll.of (Smoothing.circles 0) :=
  CobEll.homMk (cup 2) ≫ CobEll.homMk (cap 1)

/-- **The double dot relation** on a disk: two dots are the sphere with three dots beside it. -/
theorem doubleDot : CobEll.homMk (cup 2) = t ≫ CobEll.homMk (cup 0) := by
  have h : (cup 2).comp (cap 0) = (cup 1).comp (cap 1) := by decide
  calc CobEll.homMk (cup 2) = CobEll.homMk (cup 2) ≫ 𝟙 _ := (Category.comp_id _).symm
    _ = _ := by
      rw [← id_circle, Preadditive.comp_add, ← Category.assoc, ← Category.assoc,
        CobEll.homMk_comp (cup 2) (cap 0), h, ← CobEll.homMk_comp, twoDottedSphere,
        Limits.zero_comp, add_zero]

/-! ### The category does not collapse -/

/-- The powers of the three-dotted sphere. -/
def tPow : ℕ → (CobEll.of (Smoothing.circles 0) ⟶ CobEll.of (Smoothing.circles 0))
  | 0 => 𝟙 _
  | n + 1 => tPow n ≫ t

variable {R : Type} [CommRing R] [Algebra (ZMod 2) R] (u : Rˣ)

/-- The empty smoothing has one set of circles. -/
local instance : Subsingleton (Finset (Smoothing.circles 0).Loop) :=
  ⟨fun _ _ => Finset.ext fun x => Fin.elim0 x⟩

/-- The matrices are additive. -/
theorem evalMatrix_add {O O' : Smoothing 0} (f g : CobEll.of O ⟶ CobEll.of O') :
    evalMatrix u O O' (f + g) = evalMatrix u O O' f + evalMatrix u O O' g := by
  have h : f + g = (CobEll.quotient 0).map
      ((CobEll.quotient 0).preimage f + (CobEll.quotient 0).preimage g) :=
    ((CobEll.quotient 0).map_add.trans (congrArg₂ (· + ·) ((CobEll.quotient 0).map_preimage f)
      ((CobEll.quotient 0).map_preimage g))).symm
  rw [h, evalMatrix_map, map_add]
  rfl

/-- The three-dotted sphere evaluates to the square of the unit. -/
theorem evalMatrix_t (S S' : Finset (Smoothing.circles 0).Loop) :
    evalMatrix u _ _ t S S' = (u : R) ^ 2 := by
  have h : (cup 2).comp (cap 1) = (DottedCobordism.id (Smoothing.circles 0)).addClosed 0 3 := by
    decide
  have h3 : (3 : R) = 1 := by linear_combination two_eq_zero_of_algebra (R := R)
  rw [show t = CobEll.homMk ((cup 2).comp (cap 1)) from CobEll.homMk_comp _ _, h,
    evalMatrix_homMk, Matrix.of_apply, dotEntry_addClosed, dotEntry_id,
    if_pos (Subsingleton.elim S S'), mul_one]
  simp only [dotValue, loadValue, Nat.cast_ofNat, pow_zero, one_mul, add_zero, Nat.zero_ne_one,
    if_false, if_true]
  rw [h3, one_mul, pow_succ, mul_assoc, Units.mul_inv, mul_one]

/-- The powers of the three-dotted sphere evaluate to the powers of the square of the unit. -/
theorem evalMatrix_tPow (n : ℕ) (S S' : Finset (Smoothing.circles 0).Loop) :
    evalMatrix u _ _ (tPow n) S S' = (u : R) ^ (2 * n) := by
  induction n generalizing S' with
  | zero =>
    rw [tPow, evalMatrix_id, Subsingleton.elim S S', Matrix.one_apply_eq, mul_zero, pow_zero]
  | succ n ih =>
    rw [tPow, evalMatrix_comp, Matrix.mul_apply, Fintype.sum_subsingleton _ S, ih, evalMatrix_t,
      ← pow_add, Nat.mul_succ]

/-- **The Lee evaluation**: with `u = 1` the three-dotted sphere is one and two dots are none,
as in `𝔽₂[X]/(X² - 1)`. -/
theorem evalMatrix_one :
    evalMatrix (1 : (ZMod 2)ˣ) _ _ t = 1 ∧
      evalMatrix (1 : (ZMod 2)ˣ) _ _ (CobEll.homMk (cup 2)) =
        evalMatrix (1 : (ZMod 2)ˣ) _ _ (CobEll.homMk (cup 0)) := by
  have h : evalMatrix (1 : (ZMod 2)ˣ) _ _ t = 1 := by
    ext S S'
    rw [evalMatrix_t, Subsingleton.elim S S', Matrix.one_apply_eq]
    simp
  exact ⟨h, by rw [doubleDot, evalMatrix_comp, h, Matrix.one_mul]⟩

/-- **The powers of the three-dotted sphere are linearly independent**: no sum of distinct powers
vanishes. -/
theorem sum_tPow_eq_zero_iff (s : Finset ℕ) : ∑ n ∈ s, tPow n = 0 ↔ s = ∅ := by
  refine ⟨fun h => ?_, fun h => by rw [h, Finset.sum_empty]⟩
  let T : (LaurentPolynomial (ZMod 2))ˣ :=
    ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), by rw [← LaurentPolynomial.T_add]; rfl,
      by rw [← LaurentPolynomial.T_add]; rfl⟩
  have hs : ∀ s : Finset ℕ, evalMatrix T _ _ (∑ n ∈ s, tPow n) ∅ ∅ =
      ∑ n ∈ s, LaurentPolynomial.T (2 * n : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, evalMatrix_zero]; rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, evalMatrix_add, Matrix.add_apply, ih,
        evalMatrix_tPow]
      change LaurentPolynomial.T 1 ^ (2 * a) + _ = _
      rw [LaurentPolynomial.T_pow]
      norm_num
  refine Finset.eq_empty_of_forall_notMem fun a ha => ?_
  have h' := hs s
  rw [h, evalMatrix_zero] at h'
  have hc := congrArg (fun p : LaurentPolynomial (ZMod 2) => p.coeff (2 * a : ℤ)) h'
  simp [AddMonoidAlgebra.coeff_sum, Finset.sum_ite_eq', ha] at hc

/-- The two disks bounded by a circle are different and not zero. -/
theorem cup_independent : CobEll.homMk (cup 0) ≠ 0 ∧ CobEll.homMk (cup 1) ≠ 0 ∧
    CobEll.homMk (cup 0) ≠ CobEll.homMk (cup 1) := by
  have h1 : (𝟙 (CobEll.of (Smoothing.circles 0))) ≠ 0 := fun h => by
    have := (sum_tPow_eq_zero_iff {0}).1 (by rw [Finset.sum_singleton]; exact h)
    simp at this
  refine ⟨fun h => h1 ?_, fun h => h1 ?_, fun h => h1 ?_⟩
  · rw [← cup_cap.2.1, h, Limits.zero_comp]
  · rw [← cup_cap.2.2, h, Limits.zero_comp]
  · rw [← cup_cap.2.2, ← h, cup_cap.1]

/-! ### Bar-Natan's category at `t = 0` -/

/-- The local relations hold among Bar-Natan's dotted cobordisms over `𝔽₂`. -/
theorem quotient_map_eq_of_localRel {X Y : Free (ZMod 2) (Cob3Dot k)} {f g : X ⟶ Y}
    (h : localRel k f g) :
    (CategoryTheory.Quotient.functor (dottedRel (ZMod 2) k)).map f =
      (CategoryTheory.Quotient.functor (dottedRel (ZMod 2) k)).map g := by
  refine CategoryTheory.Quotient.sound _
    ((AddSubgroup.closure_le (AddSubgroup.closure _)).2 ?_ h)
  rintro y ⟨O, O', a, x, b, hx, rfl⟩
  refine AddSubgroup.subset_closure ⟨O, O', a, x, b, ?_, rfl⟩
  rcases hx with hx | hx | ⟨D, rfl⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr (Or.inr ⟨D, (sub_sub _ _ _).symm⟩))

/-- Setting the three-dotted sphere to zero: the functor to Bar-Natan's category over `𝔽₂`. -/
def atZero (k : ℕ) : CobEll k ⥤ Cob3Dotl (ZMod 2) k :=
  CategoryTheory.Quotient.lift (localRel k)
    (CategoryTheory.Quotient.functor (dottedRel (ZMod 2) k))
    fun _ _ _ _ h => quotient_map_eq_of_localRel h

/-- At `t = 0` a dotted cobordism stays itself. -/
theorem atZero_homMk (C : DottedCobordism O O') :
    (atZero k).map (CobEll.homMk C) = Cob3Dotl.homMk (ZMod 2) C :=
  rfl

instance atZero_additive (k : ℕ) : (atZero k).Additive :=
  have : (CategoryTheory.Quotient.functor (localRel k) ⋙ atZero k).Additive :=
    { map_add := fun {_ _ f g} =>
        (CategoryTheory.Quotient.functor (dottedRel (ZMod 2) k)).map_add (f := f) (g := g) }
  Functor.additive_of_full_essSurj_comp (CategoryTheory.Quotient.functor (localRel k)) (atZero k)

/-- The three-dotted sphere is zero in Bar-Natan's category, and not in Wehrli's. -/
theorem t_ne_zero : t ≠ 0 ∧ (atZero 0).map t = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have h1 := (sum_tPow_eq_zero_iff {1}).1
      (by rw [Finset.sum_singleton, tPow, tPow, Category.id_comp]; exact h)
    simp at h1
  · exact ((atZero 0).map_comp _ _).trans ((Cob3Dotl.homMk_comp (ZMod 2) (cup 2) (cap 1)).trans
      (Cob3Dotl.homMk_eq_zero_of_two_le_closed (ZMod 2) _ (0, 3) (by decide) (by norm_num)))

/-! ### Degrees -/

/-- A cobordism of degree `m - m'` is a morphism `O{m} ⟶ O'{m'}`. -/
theorem exists_shifted (C : DottedCobordism O O') {m m' : ℤ} (h : C.deg = m - m') :
    ∃ g : (⟨O, m⟩ : ShiftedEll k) ⟶ ⟨O', m'⟩,
      (ShiftedEll.forget k).map g = CobEll.homMk C :=
  ⟨⟨_, Submodule.subset_span ⟨C, h, rfl⟩⟩, rfl⟩

/-- A morphism `O{m} ⟶ O'{m'}` goes at `t = 0` to a morphism of degree `m - m'`. -/
theorem atZero_mem_homogeneous {X Y : ShiftedEll k} (g : X ⟶ Y) :
    (atZero k).map ((ShiftedEll.forget k).map g) ∈
      Cob3Dotl.homogeneous (ZMod 2) X.smoothing Y.smoothing (X.shift - Y.shift) := by
  change (atZero k).map g.1 ∈ _
  obtain ⟨f, hf⟩ := g
  change (atZero k).map f ∈ _
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨C, hC, rfl⟩ := hx
    exact Submodule.subset_span ⟨C, hC, atZero_homMk C⟩
  | zero => rw [Functor.map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [Functor.map_add]; exact add_mem hx hy
  | smul c x _ hx =>
    obtain rfl | rfl : c = 0 ∨ c = 1 := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c
    · rw [zero_smul, Functor.map_zero]
      exact zero_mem _
    · rwa [one_smul]

/-- A disk with `d ≤ 1` dots is a morphism `∅{m} ⟶ ○{m'}` only for `m - m' = 1 - 2d`. -/
theorem cup_degree (m m' : ℤ) :
    ((∃ g : (⟨Smoothing.circles 0, m⟩ : ShiftedEll 0) ⟶ ⟨Smoothing.circles 1, m'⟩,
        (ShiftedEll.forget 0).map g = CobEll.homMk (cup 0)) ↔ m - m' = 1) ∧
      ((∃ g : (⟨Smoothing.circles 0, m⟩ : ShiftedEll 0) ⟶ ⟨Smoothing.circles 1, m'⟩,
        (ShiftedEll.forget 0).map g = CobEll.homMk (cup 1)) ↔ m - m' = -1) := by
  have key : ∀ (C : DottedCobordism (Smoothing.circles 0) (Smoothing.circles 1)) (d : ℤ),
      C.deg = d → Cob3Dotl.homMk (ZMod 2) C ≠ 0 →
      ((∃ g : (⟨Smoothing.circles 0, m⟩ : ShiftedEll 0) ⟶ ⟨Smoothing.circles 1, m'⟩,
        (ShiftedEll.forget 0).map g = CobEll.homMk C) ↔ m - m' = d) := by
    intro C d hd hC
    refine ⟨fun ⟨g, hg⟩ => ?_, fun h => exists_shifted _ (hd.trans h.symm)⟩
    by_contra hne
    have h : Cob3Dotl.homMk (ZMod 2) C ∈ Cob3Dotl.homogeneous (ZMod 2)
        (Smoothing.circles 0) (Smoothing.circles 1) (m - m') := by
      rw [← atZero_homMk (k := 0) C, ← hg]
      exact atZero_mem_homogeneous g
    have h1 := Cob3Dotl.homMk_mem_homogeneous (R := ZMod 2) C
    rw [hd] at h1
    rw [Cob3Dotl.homogeneous_eq_homDeg] at h h1
    exact hC (Submodule.disjoint_def.1
      ((Cob3Dotl.iSupIndep_homDeg (ZMod 2) (Smoothing.circles 0)
        (Smoothing.circles 1)).pairwiseDisjoint hne) _ h h1)
  refine ⟨key _ 1 deg_cup_zero (Cob3Dotl.homMk_cup_ne_zero (ZMod 2)),
    key _ (-1) deg_cup_one fun h => Cob3Dotl.id_ne_zero (ZMod 2) (Smoothing.circles 0) ?_⟩
  have h2 := congrArg (atZero 0).map cup_cap.2.2
  rw [CobEll.homMk_comp, atZero_homMk, ← Cob3Dotl.homMk_comp, h, Limits.zero_comp] at h2
  exact (h2.trans ((atZero 0).map_id _)).symm

/-- **Delooping**: `○{m}` is `∅{m + 1} ⊕ ∅{m - 1}` by morphisms of degree zero. -/
theorem delooping (m : ℤ) :
    ∃ (a : (⟨Smoothing.circles 1, m⟩ : ShiftedEll 0) ⟶ ⟨Smoothing.circles 0, m + 1⟩)
      (b : (⟨Smoothing.circles 1, m⟩ : ShiftedEll 0) ⟶ ⟨Smoothing.circles 0, m - 1⟩)
      (c : (⟨Smoothing.circles 0, m + 1⟩ : ShiftedEll 0) ⟶ ⟨Smoothing.circles 1, m⟩)
      (d : (⟨Smoothing.circles 0, m - 1⟩ : ShiftedEll 0) ⟶ ⟨Smoothing.circles 1, m⟩),
      c ≫ a = 𝟙 _ ∧ d ≫ b = 𝟙 _ ∧ c ≫ b = 0 ∧ d ≫ a = 0 ∧ a ≫ c + b ≫ d = 𝟙 _ := by
  obtain ⟨a, ha⟩ := exists_shifted (cap 1) (m := m) (m' := m + 1) (deg_cap_one.trans (by ring))
  obtain ⟨b, hb⟩ := exists_shifted (cap 0) (m := m) (m' := m - 1) (deg_cap_zero.trans (by ring))
  obtain ⟨c, hc⟩ := exists_shifted (cup 0) (m := m + 1) (m' := m) (deg_cup_zero.trans (by ring))
  obtain ⟨d, hd⟩ := exists_shifted (cup 1) (m := m - 1) (m' := m) (deg_cup_one.trans (by ring))
  refine ⟨a, b, c, d, ?_, ?_, ?_, ?_, ?_⟩ <;> refine (ShiftedEll.forget 0).map_injective ?_
  · exact (congrArg₂ (· ≫ ·) hc ha).trans cup_cap.2.1
  · exact (congrArg₂ (· ≫ ·) hd hb).trans cup_cap.2.2
  · exact (congrArg₂ (· ≫ ·) hc hb).trans cup_cap.1
  · exact (congrArg₂ (· ≫ ·) hd ha).trans twoDottedSphere
  · exact (congrArg₂ (· + ·) (congrArg₂ (· ≫ ·) ha hc) (congrArg₂ (· ≫ ·) hb hd)).trans id_circle

/-- **The degree rule**: a dotted cobordism that is not zero is a morphism `O{m} ⟶ O'{m'}`
exactly when its Euler characteristic, less half the number of ends and twice the number of dots,
plus `m' - m` is zero. -/
theorem exists_shifted_iff (C : DottedCobordism O O') (h : CobEll.homMk C ≠ 0) (m m' : ℤ) :
    (∃ g : (⟨O, m⟩ : ShiftedEll k) ⟶ ⟨O', m'⟩, (ShiftedEll.forget k).map g = CobEll.homMk C) ↔
      C.toCobordism.eulerChar - ((k / 2 : ℕ) : ℤ) - 2 * (C.totalDots : ℤ) + (m' - m) = 0 := by
  constructor
  · rintro ⟨⟨f, hf⟩, rfl : f = _⟩
    rcases (StatementNotions.WehrliGrading.homMk_mem_homogeneous_iff C _).1 hf with h0 | h0
    · exact absurd h0 h
    · change C.deg = m - m' at h0
      unfold DottedCobordism.deg Cobordism.deg at h0
      linarith
  · intro he
    refine exists_shifted C ?_
    unfold DottedCobordism.deg Cobordism.deg
    linarith

/-- Every morphism of the unshifted category is in one way a sum of morphisms of the various
degrees, so the shifted categories between them have all of it. -/
theorem isInternal_homogeneous (O O' : Smoothing k) :
    DirectSum.IsInternal (CobEll.homogeneous O O') :=
  StatementNotions.WehrliGrading.isInternal_homogeneous O O'

/-- **Shifting by `{n}`**: adding one integer to the shifts of both ends does not change the
morphisms, so `{n}` is a fully faithful functor. -/
theorem exists_shifted_add_iff (X Y : ShiftedEll k) (n : ℤ)
    (f : CobEll.of X.smoothing ⟶ CobEll.of Y.smoothing) :
    (∃ g : (⟨X.smoothing, X.shift + n⟩ : ShiftedEll k) ⟶ ⟨Y.smoothing, Y.shift + n⟩,
        (ShiftedEll.forget k).map g = f) ↔
      ∃ g : X ⟶ Y, (ShiftedEll.forget k).map g = f := by
  have h : (X.shift + n) - (Y.shift + n) = X.shift - Y.shift := by ring
  constructor <;> rintro ⟨⟨a, ha⟩, rfl : a = f⟩
  · exact ⟨⟨a, by rwa [← h]⟩, rfl⟩
  · exact ⟨⟨a, by change a ∈ CobEll.homogeneous _ _ ((X.shift + n) - (Y.shift + n)); rwa [h]⟩, rfl⟩

/-! ### Regions of the plane -/

section Region

open Supplements Supplements.MarkedRegion AlgebraicTopology

variable {R : MarkedRegion}

/-- **The degree rule over a region of the plane**: a decorated cobordism that is not zero is a
morphism `O{m} ⟶ O'{m'}` exactly when its Euler characteristic, less half the number of marked
points and twice the number of dots, plus `m' - m` is zero. -/
theorem exists_planar_iff {X Y : ShiftedEll (.inr R)} (S : DecoratedCobordism X.curve Y.curve)
    (h : MarkedRegion.Hom.mk S ≠ 0) : (∃ g : X ⟶ Y, g.1 = .mk S) ↔
      (eulerCharacteristic S.surface : ℚ) - R.marked.card / 2 - 2 * S.dots.ncard +
        (Y.shift - X.shift) = 0 := by
  constructor
  · rintro ⟨⟨f, hf⟩, rfl : f = _⟩
    obtain ⟨P, hP⟩ := MarkedRegion.Hom.exists_homogeneousPart X.curve Y.curve
      (eulerCharacteristic S.surface - 2 * S.dots.ncard)
    by_contra h0
    have key : ∀ f ∈ X.Hom Y, P f = 0 := fun f hf => by
      induction hf using Submodule.span_induction with
      | mem f hf =>
        obtain ⟨T, hT, rfl⟩ := hf
        rw [hP, if_neg]
        intro h1
        have h2 := congrArg (Int.cast (R := ℚ)) h1
        push_cast at h2
        rw [DecoratedCobordism.degree_eq] at hT
        exact h0 (by linarith)
      | zero => exact map_zero P
      | add f g _ _ hf hg => rw [map_add, hf, hg, add_zero]
      | smul c f _ hf => rw [map_smul, hf, smul_zero]
    exact h ((if_pos rfl).symm.trans ((hP S).symm.trans (key _ hf)))
  · intro h0
    refine ⟨⟨_, Submodule.subset_span ⟨S, ?_, rfl⟩⟩, rfl⟩
    rw [DecoratedCobordism.degree_eq]
    linarith

/-- **Over the closed unit disc the embedding may be forgotten**: there is an equivalence from the
category of embedded curves and surfaces to the one of `CobEll`.  It keeps the shifts, and it takes
every decorated cobordism to the one with the same components, with their boundary, genus and dots.
-/
theorem exists_isEquivalence_disc {θ : Fin k → ℝ} (hθ : StrictMono θ)
    (hθ' : ∀ i j, θ i < θ j + 2 * Real.pi) (hR : R.carrier = Metric.closedBall 0 1)
    (hP : (R.marked : Set ℂ) = Set.range fun i => Complex.exp (θ i * Complex.I)) :
    ∃ (F : MarkedRegion.CobEll R ⥤ CobEll k) (G : ShiftedEll (.inr R) ⥤ ShiftedEll k),
      F.IsEquivalence ∧ G.IsEquivalence ∧
        (∃ γ, IsDisc.TakesRecords (fun i => Complex.exp (θ i * Complex.I)) F γ) ∧
        G ⋙ ShiftedEll.forget k = IsDisc.forget R ⋙ F ∧
        ∀ X : ShiftedEll (.inr R), (G.obj X).shift = X.shift := by
  obtain ⟨F, G, -, -, hF, hγ, hG, hs, -, hG'⟩ :=
    IsDisc.exists_isEquivalence_shiftedEll hθ hθ' rfl ⟨hR, hP⟩
  exact ⟨F, G, hF, hG', hγ, hG, hs⟩

/-- **Over an annulus** a circle about the hole has only the zero morphism to the empty curve,
whatever the shifts. -/
theorem eq_zero_of_core {hP} {X Y : ShiftedEll (.inr (MarkedRegion.Sanity.annulus ∅ hP))} {r : ℝ}
    (hr : 0 < r) (hX : X.curve.carrier = Metric.sphere 0 r) (hY : Y.curve.carrier = ∅) (f : X ⟶ Y) :
    f.1 = 0 :=
  MarkedRegion.Sanity.eq_zero_of_core hr hX hY f.1

end Region

/-! ### The bracket -/

variable {s : List Bool}

/-- The entries of the differential: the saddle without dots along an edge of the cube, and
zero elsewhere. -/
theorem formalBracket_d (T : OrientedTangleDiagram s) (r : ℤ) (e : ((formalBracket T).X r).ι)
    (e' : ((formalBracket T).X (r + 1)).ι) :
    (ShiftedEll.forget _).map ((formalBracket T).d r (r + 1) e e') =
      if IsCubeEdge e.1 e'.1 then
        CobEll.homMk (DottedCobordism.ofCobordism (T.cubeCob e.1 e'.1)) else 0 := by
  have h : ((formalBracket T).d r (r + 1) e e').val = edgeMor T e.1 e'.1 := by
    simp [formalBracket, CochainComplex.of.d]
    exact congrArg Subtype.val (congr_fun₂ (Category.comp_id (obj := Mat_ (ShiftedEll s.length)) _)
      e e')
  exact h

/-- **At `t = 0` the bracket is Bar-Natan's dotted Khovanov complex over `𝔽₂`**: the same
smoothings with the same shifts, and the same differential. -/
theorem atZero_formalBracket (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ) (a : Fin (cubeLayer T.Crossing T.numNegative r).card)
    (b : Fin (cubeLayer T.Crossing T.numNegative (r + 1)).card) (e : ((formalBracket T).X r).ι)
    (e' : ((formalBracket T).X (r + 1)).ι) (he : e.1 = cubeVertex so T.numNegative r a)
    (he' : e'.1 = cubeVertex so T.numNegative (r + 1) b) :
    ((formalBracket T).X r).X e =
        ⟨T.smoothing (cubeVertex so T.numNegative r a),
          (((dottedKhovanovComplex (ZMod 2) T lo so).obj.X r).X a).obj.shift⟩ ∧
      HEq ((atZero _).map ((ShiftedEll.forget _).map ((formalBracket T).d r (r + 1) e e')))
        ((ShiftedDotted.forget (ZMod 2) s.length).map
          ((dottedKhovanovComplex (ZMod 2) T lo so).obj.d r (r + 1) a b)) := by
  obtain ⟨x, hx⟩ := e
  obtain ⟨y, hy⟩ := e'
  dsimp only at he he'
  subst he he'
  refine ⟨rfl, heq_of_eq ?_⟩
  refine Eq.trans (congrArg (atZero _).map (formalBracket_d T r _ _)) ?_
  have hd : (khovanovBracket T lo so).obj.d r (r + 1) =
      cubeD T.cubeFreeMap lo so T.numNegative r := CochainComplex.of_d _ _ _
  refine Eq.trans ?_ (ShiftedDotted.shiftComplex_d (ZMod 2) (dottedBracketComplex (ZMod 2) T lo so)
    (fun r => r + T.numPositive - T.numNegative)
    (dottedBracketComplex_d_mem_shiftedHom (ZMod 2) T lo so) r a b).symm
  change _ = (Free.lift ℤ (Cob3.toDotl (ZMod 2) s.length)).map
    ((khovanovBracket T lo so).obj.d r (r + 1) a b)
  rw [hd]
  change _ = (Free.lift ℤ (Cob3.toDotl (ZMod 2) s.length)).map (cubeEdge T.cubeFreeMap lo
    (cubeVertex so T.numNegative r a) (cubeVertex so T.numNegative (r + 1) b))
  unfold cubeEdge cubeSign
  dsimp only
  split_ifs
  · rw [Functor.map_zsmul]
    refine Eq.trans ?_ (congrArg _ (Cob3.lift_toDotl_freeMk (ZMod 2) _).symm)
    exact ((atZero _).map_zsmul.symm.trans
      (congrArg (atZero _).map (CobEll.zsmul_neg_one_pow _ _))).symm
  · exact ((atZero _).map_zero _ _).trans
      ((Free.lift ℤ (Cob3.toDotl (ZMod 2) s.length)).map_zero _ _).symm

/-- The summands in degree `r`: one for each state with `r + n₋` one-smoothings, shifted by
`r + n₊ - n₋`, so none outside `[-n₋, n₊]`. -/
theorem isEmpty_formalBracket_X (T : OrientedTangleDiagram s) (r : ℤ)
    (hr : r < -(T.numNegative : ℤ) ∨ (Fintype.card T.Crossing : ℤ) - T.numNegative < r) :
    IsEmpty ((formalBracket T).X r).ι :=
  ⟨fun ⟨e, he⟩ => by have := cubeHeight_le e; omega⟩

/-- In the lowest degree `-n₋` there is the all-`0` smoothing shifted by `n₊ - 2n₋`, in the
highest the all-`1` smoothing. -/
theorem formalBracket_X_ends (T : OrientedTangleDiagram s) :
    (∀ e, ((formalBracket T).X (-(T.numNegative : ℤ))).X e =
        ⟨T.smoothing fun _ => false, (T.numPositive : ℤ) - 2 * T.numNegative⟩) ∧
      Nonempty ((formalBracket T).X (-(T.numNegative : ℤ))).ι ∧
      ∀ e, ((formalBracket T).X ((Fintype.card T.Crossing : ℤ) - T.numNegative)).X e =
        ⟨T.smoothing fun _ => true,
          (Fintype.card T.Crossing : ℤ) + T.numPositive - 2 * T.numNegative⟩ := by
  refine ⟨fun e => ?_, ⟨⟨fun _ => false, by simp [cubeHeight]⟩⟩, fun e => ?_⟩
  · obtain ⟨x, hx⟩ := e
    have : x = fun _ => false :=
      (eq_of_le_of_cubeHeight_le (s := fun _ => false) (t := x) (by simp)
        (by simp [cubeHeight] at hx ⊢; omega)).symm
    subst this
    exact Prod.ext rfl (by change -(T.numNegative : ℤ) + _ - _ = _; ring)
  · obtain ⟨x, hx⟩ := e
    have : x = fun _ => true :=
      eq_of_le_of_cubeHeight_le (s := x) (t := fun _ => true) (by simp)
        (by have := cubeHeight_le (fun _ : T.Crossing => true); omega)
    subst this
    exact Prod.ext rfl (by change _ - _ + _ - _ = _; ring)

/-- A circle with one curl, as a tangle diagram without ends. -/
def curl : OrientedTangleDiagram [] where
  toTangleDiagram :=
    TangleDiagram.ofTable 0 1 ![3, 2, 1, 0] (fun _ => false) 3 ![1, 0, 2, 0] 1
  start := Sum.elim (fun q => q.elim0) (fun y => ![true, true, false, false] y.2)
  start_pair := by decide +revert
  start_opp := by decide +revert
  start_outer := by decide +revert
  left := Fin.elim0
  left_mem := fun l => l.elim0

/-- Disks without dots bounded by the circles of a smoothing, from the empty smoothing. -/
def disks (O : Smoothing 0) : DottedCobordism (Smoothing.circles 0) O where
  rel := ⊥
  decRel := fun x y => inferInstanceAs (Decidable (x = y))
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := fun _ => 0
  dots_congr := fun _ _ _ => rfl
  closed := 0

/-- One component with one dot bounded by all the circles of a smoothing, to the empty
smoothing. -/
def dottedLid (O : Smoothing 0) : DottedCobordism O (Smoothing.circles 0) where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun i => i.elim0
  rel_pair' := fun i => i.elim0
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := fun _ => 1
  dots_congr := fun _ _ _ => rfl
  closed := 0

/-- **The differential does not vanish**: for the circle with one curl its entry is the saddle,
which a disk and a dotted disk complete to the sphere with one dot, the identity. -/
theorem curl_d_ne_zero (r : ℤ) (e : ((formalBracket curl).X r).ι)
    (e' : ((formalBracket curl).X (r + 1)).ι) :
    (ShiftedEll.forget _).map ((formalBracket curl).d r (r + 1) e e') ≠ 0 := by
  intro h
  have key : ∀ v w : curl.State, cubeHeight w = cubeHeight v + 1 → IsCubeEdge v w ∧
      ((disks _).comp (DottedCobordism.ofCobordism (curl.cubeCob v w))).comp (dottedLid _) =
        (DottedCobordism.id (Smoothing.circles 0)).addClosed 0 1 := by decide +kernel
  obtain ⟨he, hs⟩ := key e.1 e'.1 (by have := e.2; have := e'.2; omega)
  rw [formalBracket_d, if_pos he] at h
  refine cup_independent.2.1 ?_
  rw [← Category.id_comp (CobEll.homMk (cup 1)),
    ← CobEll.homMk_id, ← dottedSphere, ← hs, ← CobEll.homMk_comp, ← CobEll.homMk_comp, h]
  exact (congrArg (fun f => f ≫ _) ((congrArg (· ≫ _) Limits.comp_zero).trans
    Limits.zero_comp)).trans Limits.zero_comp

open OrientedTangleDiagram in
/-- The positive curl has the shifts `1`, `2` in degrees `0`, `1`, the negative curl `-2`, `-1`
in degrees `-1`, `0`, and the strand the shift `0` in degree `0`. -/
theorem shifts_curl (a : Bool) :
    (∀ e, (((formalBracket (kink false a)).X 0).X e).shift = 1) ∧
      (∀ e, (((formalBracket (kink false a)).X 1).X e).shift = 2) ∧
      (∀ e, (((formalBracket (kink true a)).X (-1)).X e).shift = -2) ∧
      (∀ e, (((formalBracket (kink true a)).X 0).X e).shift = -1) ∧
      (∀ e, (((formalBracket (strand a)).X 0).X e).shift = 0) ∧
      Nonempty ((formalBracket (kink true a)).X (-1)).ι := by
  have hp : ∀ c : Bool, (kink false c).numPositive = 1 ∧ (kink false c).numNegative = 0 := by
    decide
  have hn : ∀ c : Bool, (kink true c).numPositive = 0 ∧ (kink true c).numNegative = 1 := by
    decide
  have hs : ∀ c : Bool, (strand c).numPositive = 0 ∧ (strand c).numNegative = 0 := by decide
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_,
    ⟨⟨fun _ => false, by simp [cubeHeight, (hn a).2]⟩⟩⟩ <;>
    change _ + ((_ : ℕ) : ℤ) - _ = _ <;> simp [(hp a).1, (hp a).2, (hn a).1, (hn a).2, (hs a).1,
      (hs a).2]

open OrientedTangleDiagram in
/-- **The second Reidemeister move**: the two sides have the same shift `0` in degree `0`.  A
shift by `r + n₊ - 2n₋` would give `-1` on the side with two crossings. -/
theorem shifts_bigon (a c : Bool) :
    (∀ e, (((formalBracket (bigon a c)).X 0).X e).shift = 0) ∧
      (∀ e, (((formalBracket (parallel a c)).X 0).X e).shift = 0) ∧
      Nonempty ((formalBracket (bigon a c)).X 0).ι := by
  have hb : ∀ a c : Bool, (bigon a c).numPositive = 1 ∧ (bigon a c).numNegative = 1 := by decide
  have hp : ∀ a c : Bool, (parallel a c).numPositive = 0 ∧ (parallel a c).numNegative = 0 := by
    decide
  have hs : ∀ a c : Bool, ∃ e : (bigon a c).State, cubeHeight e = 1 := by decide
  refine ⟨fun e => ?_, fun e => ?_, ?_⟩
  · change _ + ((_ : ℕ) : ℤ) - _ = _
    simp [(hb a c).1, (hb a c).2]
  · change _ + ((_ : ℕ) : ℤ) - _ = _
    simp [(hp a c).1, (hp a c).2]
  · obtain ⟨e, he⟩ := hs a c
    exact ⟨⟨e, by simp [he, (hb a c).2]⟩⟩

/-! ### Curtains, handles and the two resolutions -/

/-- The smoothing made of one arc. -/
abbrev arc : Smoothing 2 :=
  { pair := ![1, 0]
    pair_pair := by decide
    pair_ne := by decide
    noncrossing := by decide
    Loop := Fin 0 }

/-- The curtain over the arc with `g` handles and `d` dots. -/
def curtain (g d : ℕ) : DottedCobordism arc arc where
  rel := ⊤
  decRel := fun _ _ => isTrue trivial
  rel_pair := fun _ => trivial
  rel_pair' := fun _ => trivial
  genus := fun _ => g
  genus_congr := fun _ _ _ => rfl
  dots := fun _ => d
  dots_congr := fun _ _ _ => rfl
  closed := 0

/-- Over the arc with two further loops: a component for each label, `lab` naming those of the
two loops, with `d j` dots on the component `j`, the curtain being named `0`. -/
def piece (lab : Fin 2 → Fin 3) (d : Fin 3 → ℕ) : DottedCobordism (arc.addLoops 2) arc where
  rel := Setoid.ker (Sum.elim (fun _ => 0) (Sum.elim (Sum.elim (fun x => x.elim0) lab) fun _ => 0))
  decRel := fun _ _ => inferInstanceAs (Decidable (_ = _))
  rel_pair := fun _ => rfl
  rel_pair' := fun _ => rfl
  genus := fun _ => 0
  genus_congr := fun _ _ _ => rfl
  dots := fun x =>
    d (Sum.elim (fun _ => 0) (Sum.elim (Sum.elim (fun x => x.elim0) lab) fun _ => 0) x)
  dots_congr := fun _ _ h => congrArg d h
  closed := 0

/-- **The double dot relation on a curtain**, and a handle on a curtain is zero. -/
theorem curtain_doubleDot :
    CobEll.homMk (curtain 0 2) = CobEll.homMk ((curtain 0 0).addClosed 0 3) ∧
      CobEll.homMk (curtain 1 0) = 0 := by
  have h2 : CobEll.homMk ((curtain 0 1).addClosed 0 2) = 0 := by
    have h := neckCutting (piece ![1, 2] ![1, 1, 1])
    have e : (neck arc).comp (piece ![1, 2] ![1, 1, 1]) = (curtain 0 1).addClosed 0 2 ∧
        (caps arc ![1, 0]).comp (piece ![1, 2] ![1, 1, 1]) =
          ((curtain 0 1).addClosed 0 2).addClosed 0 1 ∧
        (caps arc ![0, 1]).comp (piece ![1, 2] ![1, 1, 1]) =
          ((curtain 0 1).addClosed 0 2).addClosed 0 1 := by decide
    rw [e.1, e.2.1, e.2.2, add_self] at h
    exact h
  refine ⟨?_, ?_⟩
  · have h := neckCutting (piece ![0, 1] ![0, 2, 0])
    have e : (neck arc).comp (piece ![0, 1] ![0, 2, 0]) = curtain 0 2 ∧
        (caps arc ![1, 0]).comp (piece ![0, 1] ![0, 2, 0]) = (curtain 0 1).addClosed 0 2 ∧
        (caps arc ![0, 1]).comp (piece ![0, 1] ![0, 2, 0]) = (curtain 0 0).addClosed 0 3 := by
      decide
    rwa [e.1, e.2.1, e.2.2, h2, zero_add] at h
  · have h := neckCutting (piece ![0, 0] 0)
    have e : (neck arc).comp (piece ![0, 0] 0) = curtain 1 0 ∧
        (caps arc ![1, 0]).comp (piece ![0, 0] 0) = curtain 0 1 ∧
        (caps arc ![0, 1]).comp (piece ![0, 0] 0) = curtain 0 1 := by decide
    rwa [e.1, e.2.1, e.2.2, add_self] at h

/-- **Boundary points**: the curtain over an arc is a disk, of Euler characteristic one and Euler
measure zero, so with `d` dots it is a morphism `O{m} ⟶ O{m + 2d}`. -/
theorem arc_degree (m : ℤ) :
    (curtain 0 0).toCobordism.eulerChar = 1 ∧
      (∃ g : (⟨arc, m⟩ : ShiftedEll 2) ⟶ ⟨arc, m⟩,
        (ShiftedEll.forget 2).map g = CobEll.homMk (curtain 0 0)) ∧
      (∃ g : (⟨arc, m⟩ : ShiftedEll 2) ⟶ ⟨arc, m + 2⟩,
        (ShiftedEll.forget 2).map g = CobEll.homMk (curtain 0 1)) :=
  ⟨by decide, exists_shifted _ ((show (curtain 0 0).deg = 0 by decide).trans (by ring)),
    exists_shifted _ ((show (curtain 0 1).deg = -2 by decide).trans (by ring))⟩

/-- The sphere with three dots is a morphism `∅{m} ⟶ ∅{m + 4}`. -/
theorem t_degree (m : ℤ) :
    ∃ g : (⟨Smoothing.circles 0, m⟩ : ShiftedEll 0) ⟶ ⟨Smoothing.circles 0, m + 4⟩,
      (ShiftedEll.forget 0).map g = t := by
  obtain ⟨g, hg⟩ := exists_shifted ((cup 2).comp (cap 1)) (m := m) (m' := m + 4)
    ((show ((cup 2).comp (cap 1)).deg = -4 by decide).trans (by ring))
  exact ⟨g, hg.trans (CobEll.homMk_comp _ _).symm⟩

open OrientedTangleDiagram in
/-- **The two resolutions**: the positive curl has its oriented smoothing, the strand and a
circle, in degree `0` and the strand alone in degree `1`; the negative curl has the strand alone
in degree `-1` and the oriented smoothing in degree `0`. -/
theorem loops_curl (a : Bool) :
    (∀ e, Fintype.card (((formalBracket (kink false a)).X 0).X e).smoothing.Loop = 1) ∧
      (∀ e, Fintype.card (((formalBracket (kink false a)).X 1).X e).smoothing.Loop = 0) ∧
      (∀ e, Fintype.card (((formalBracket (kink true a)).X (-1)).X e).smoothing.Loop = 0) ∧
      ∀ e, Fintype.card (((formalBracket (kink true a)).X 0).X e).smoothing.Loop = 1 := by
  have key : ∀ b c : Bool, ∀ v : (kink b c).State,
      Fintype.card ((kink b c).smoothing v).Loop =
        if cubeHeight v = (kink b c).numNegative then 1 else 0 := by decide
  have hn : ∀ c : Bool, (kink false c).numNegative = 0 ∧ (kink true c).numNegative = 1 := by decide
  refine ⟨fun ⟨v, hv⟩ => ?_, fun ⟨v, hv⟩ => ?_, fun ⟨v, hv⟩ => ?_, fun ⟨v, hv⟩ => ?_⟩ <;>
    refine (key _ a v).trans ?_ <;> simp only [(hn a).1, (hn a).2] at hv ⊢ <;>
    first
      | rw [if_pos (by omega)]
      | rw [if_neg (by omega)]

end KhovanovB.Wehrli.BracketTests

end
