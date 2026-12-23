import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Module.End

/-!
# Filtered modules over a ring with a differential frame, and their graded modules

A filtration of a `D`-module is written with strict bounds, like the order filtration: `level j`
holds the elements of degree `< j`, so `level 0 = ⊥`. The graded module `Filtration.Gr` is a
module over the symbol algebra `R[ξ₁, …, ξₙ]`, a homogeneous symbol acting through any operator
with this symbol.
-/

noncomputable section

open MvPolynomial DirectSum

universe u v w

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ}

/-- An exhaustive filtration of a `D`-module compatible with the order filtration, indexed by
strict bounds on the degree. -/
structure Filtration (Φ : DifferentialFrame R D n) (M : Type w) [AddCommGroup M] [Module D M] where
  /-- The elements of degree `< j`. -/
  level : ℕ → AddSubgroup M
  level_zero : level 0 = ⊥
  mono' : Monotone level
  exhaustive : ∀ m, ∃ j, m ∈ level j
  smul_mem' : ∀ {a j : ℕ} {P : D} {m : M},
    P ∈ Φ.orderLT (a + 1) → m ∈ level j → P • m ∈ level (a + j)

namespace Filtration

variable {Φ : DifferentialFrame R D n} {M : Type w} [AddCommGroup M] [Module D M]
  (G : Φ.Filtration M)

theorem exhaustive_succ (m : M) : ∃ j, m ∈ G.level (j + 1) :=
  (G.exhaustive m).imp fun j hj => G.mono' (Nat.le_succ j) hj

theorem smul_mem_of_lt {a j : ℕ} {P : D} {m : M} (hP : P ∈ Φ.orderLT a)
    (hm : m ∈ G.level (j + 1)) : P • m ∈ G.level (a + j) := by
  rcases a with _ | a
  · rw [Φ.orderLT_zero, AddSubgroup.mem_bot] at hP
    rw [hP, zero_smul]
    exact zero_mem _
  · rw [Nat.add_right_comm]
    exact G.smul_mem' (a := a) (j := j + 1) hP hm

theorem smul_mem_succ {a j : ℕ} {P : D} {m : M} (hP : P ∈ Φ.orderLT (a + 1))
    (hm : m ∈ G.level (j + 1)) : P • m ∈ G.level (a + j + 1) :=
  G.smul_mem' (a := a) (j := j + 1) hP hm

/-- The piece of degree `j` of the graded module. -/
abbrev Piece (j : ℕ) : Type w := G.level (j + 1) ⧸ (G.level j).addSubgroupOf (G.level (j + 1))

/-- The associated graded module. -/
def Gr : Type w := ⨁ j, G.Piece j

instance : AddCommGroup G.Gr := inferInstanceAs (AddCommGroup (⨁ j, G.Piece j))

/-- The class in degree `j` of an element of degree `≤ j`. -/
def cls (j : ℕ) : G.level (j + 1) →+ G.Gr :=
  (DirectSum.of (fun j => G.Piece j) j).comp (QuotientAddGroup.mk' _)

/-- The component of degree `j`. -/
def component (j : ℕ) : G.Gr →+ G.Piece j := DFinsupp.evalAddMonoidHom j

theorem cls_congr {i j : ℕ} (h : i = j) {x : G.level (i + 1)} {y : G.level (j + 1)}
    (hxy : (x : M) = y) : G.cls i x = G.cls j y := by
  subst h
  rw [Subtype.ext hxy]

theorem component_cls_self (j : ℕ) (x : G.level (j + 1)) :
    G.component j (G.cls j x) = QuotientAddGroup.mk x :=
  DirectSum.of_eq_same _ _

theorem component_cls_of_ne {i j : ℕ} (h : i ≠ j) (x : G.level (i + 1)) :
    G.component j (G.cls i x) = 0 :=
  DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)

theorem cls_eq_zero_iff {j : ℕ} (x : G.level (j + 1)) : G.cls j x = 0 ↔ (x : M) ∈ G.level j := by
  constructor
  · intro h
    have := congrArg (G.component j) h
    rw [component_cls_self, map_zero, QuotientAddGroup.eq_zero_iff] at this
    exact AddSubgroup.mem_addSubgroupOf.1 this
  · intro h
    show DirectSum.of (fun j => G.Piece j) j (QuotientAddGroup.mk' _ x) = 0
    rw [(QuotientAddGroup.eq_zero_iff x).2 (AddSubgroup.mem_addSubgroupOf.2 h) |>
      fun h => (show QuotientAddGroup.mk' _ x = 0 from h), map_zero]

theorem cls_eq_cls_iff {j : ℕ} (x y : G.level (j + 1)) :
    G.cls j x = G.cls j y ↔ (x : M) - y ∈ G.level j := by
  rw [← sub_eq_zero, ← map_sub, cls_eq_zero_iff, AddSubgroup.coe_sub]

/-- An additive predicate holds everywhere once it holds on the classes. -/
theorem gr_induction {motive : G.Gr → Prop} (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y)) (cls : ∀ j x, motive (G.cls j x))
    (x : G.Gr) : motive x := by
  induction x using DirectSum.induction_on with
  | zero => exact zero
  | of j q =>
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective _ q
    exact cls j q
  | add x y hx hy => exact add x y hx hy

theorem gr_hom_ext {A : Type*} [AddCommMonoid A] {f g : G.Gr →+ A}
    (h : ∀ j x, f (G.cls j x) = g (G.cls j x)) : f = g :=
  AddMonoidHom.ext fun x =>
    G.gr_induction (motive := fun x => f x = g x) (by rw [map_zero, map_zero])
      (fun x y hx hy => by rw [map_add, map_add, hx, hy]) h x

theorem end_ext {f g : AddMonoid.End G.Gr} (h : ∀ j x, f (G.cls j x) = g (G.cls j x)) : f = g :=
  DFunLike.ext f g fun y => G.gr_induction (motive := fun y => f y = g y)
    (by rw [map_zero, map_zero]) (fun y z hy hz => by rw [map_add, map_add, hy, hz]) h y

/-- An operator of order `≤ a` as a map of degree `a` on the graded module. -/
def shift (a : ℕ) : Φ.orderLT (a + 1) →+ AddMonoid.End G.Gr :=
  AddMonoidHom.mk' (fun P => show AddMonoid.End G.Gr from DirectSum.toAddMonoid fun j =>
      QuotientAddGroup.lift _
        ((G.cls (a + j)).comp (AddMonoidHom.mk' (fun x : G.level (j + 1) =>
          (⟨(P : D) • (x : M), G.smul_mem_succ P.2 x.2⟩ : G.level (a + j + 1)))
          fun x y => Subtype.ext (smul_add _ _ _)))
        fun x hx => (G.cls_eq_zero_iff _).2 (G.smul_mem' P.2 (AddSubgroup.mem_addSubgroupOf.1 hx)))
    fun P Q => G.end_ext fun j x => by
      show DirectSum.toAddMonoid (γ := G.Gr) _ (DirectSum.of (fun j => G.Piece j) j _) =
        DirectSum.toAddMonoid (γ := G.Gr) _ (DirectSum.of (fun j => G.Piece j) j _) +
          DirectSum.toAddMonoid (γ := G.Gr) _ (DirectSum.of (fun j => G.Piece j) j _)
      rw [DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of, DirectSum.toAddMonoid_of]
      show G.cls (a + j) _ = G.cls (a + j) _ + G.cls (a + j) _
      rw [← map_add]
      exact G.cls_congr rfl (add_smul _ _ _)

theorem shift_cls (a : ℕ) (P : Φ.orderLT (a + 1)) (j : ℕ) (x : G.level (j + 1)) :
    G.shift a P (G.cls j x) = G.cls (a + j) ⟨(P : D) • (x : M), G.smul_mem_succ P.2 x.2⟩ :=
  DirectSum.toAddMonoid_of _ _ _

theorem shift_congr {a a' : ℕ} (h : a = a') {P : Φ.orderLT (a + 1)} {P' : Φ.orderLT (a' + 1)}
    (hP : (P : D) = P') : G.shift a P = G.shift a' P' := by
  subst h
  rw [Subtype.ext hP]

theorem shift_eq_of_sub_mem {a : ℕ} {P Q : Φ.orderLT (a + 1)}
    (h : (P : D) - Q ∈ Φ.orderLT a) : G.shift a P = G.shift a Q := by
  refine G.end_ext fun j x => ?_
  rw [shift_cls, shift_cls, cls_eq_cls_iff, ← sub_smul]
  exact G.smul_mem_of_lt h x.2

theorem shift_mul {a b : ℕ} (P : Φ.orderLT (a + 1)) (Q : Φ.orderLT (b + 1)) :
    G.shift a P * G.shift b Q =
      G.shift (a + b) ⟨(P : D) * Q, (add_assoc a b 1).symm ▸ Φ.mul_mem_orderLT P.2 Q.2⟩ := by
  refine G.end_ext fun j x => ?_
  show G.shift a P (G.shift b Q (G.cls j x)) = _
  rw [shift_cls, shift_cls, shift_cls]
  exact G.cls_congr (add_assoc a b j).symm (mul_smul _ _ _).symm

theorem shift_one : G.shift 0 ⟨1, Φ.one_mem_orderLT⟩ = 1 := by
  refine G.end_ext fun j x => ?_
  rw [shift_cls]
  exact G.cls_congr (zero_add j) (one_smul D _)

/-- The operation of functions on the graded module. -/
def coeffAction : R →+* AddMonoid.End G.Gr where
  toFun c := G.shift 0 ⟨Φ.coeff c, Φ.coeff_mem_orderLT c⟩
  map_one' := (G.shift_congr rfl (map_one Φ.coeff)).trans G.shift_one
  map_mul' c d := ((G.shift_mul _ _).trans (G.shift_congr (add_zero 0) (map_mul Φ.coeff c d).symm)).symm
  map_zero' := (G.shift_congr rfl (map_zero Φ.coeff)).trans (map_zero (G.shift 0))
  map_add' c d := G.end_ext fun j x => by
    show _ = G.shift 0 _ (G.cls j x) + G.shift 0 _ (G.cls j x)
    rw [shift_cls, shift_cls, shift_cls, ← map_add]
    exact G.cls_congr rfl (by simp [add_smul])

theorem opMonomial_mem_orderLT (α : Fin n →₀ ℕ) : Φ.opMonomial α ∈ Φ.orderLT (α.degree + 1) := by
  have := Φ.mul_opMonomial_mem Φ.one_mem_orderLT α
  rwa [one_mul, add_comm] at this

/-- The operation of the monomials in the `ξᵢ` on the graded module. -/
def monomialAction : Multiplicative (Fin n →₀ ℕ) →* AddMonoid.End G.Gr where
  toFun α := G.shift _ ⟨Φ.opMonomial α.toAdd, opMonomial_mem_orderLT α.toAdd⟩
  map_one' := (G.shift_congr (map_zero Finsupp.degree) Φ.opMonomial_zero).trans G.shift_one
  map_mul' _ _ := ((G.shift_mul _ _).trans
    (G.shift_congr (map_add Finsupp.degree _ _).symm (Φ.opMonomial_add _ _).symm)).symm

/-- The operation of the symbol algebra on the graded module. -/
def symbolAction : MvPolynomial (Fin n) R →+* AddMonoid.End G.Gr :=
  AddMonoidAlgebra.liftNCRingHom G.coeffAction G.monomialAction fun c α => by
    refine (G.shift_mul _ _).trans (Eq.trans ?_ (G.shift_mul _ _).symm)
    have h1 := Φ.commutator_coeff_mem (opMonomial_mem_orderLT α.toAdd) c
    refine (G.shift_congr (zero_add _) (P' := ⟨_, Φ.coeff_mul_mem_orderLT
      (opMonomial_mem_orderLT α.toAdd) c⟩) rfl).trans ?_
    refine Eq.trans ?_ (G.shift_congr (add_zero _).symm (P := ⟨Φ.opMonomial α.toAdd * Φ.coeff c,
      by have := Φ.mul_mem_orderLT (opMonomial_mem_orderLT α.toAdd) (Φ.coeff_mem_orderLT c)
         exact this⟩) rfl)
    exact G.shift_eq_of_sub_mem (by rw [← neg_mem_iff, neg_sub]; exact h1)

instance : Module (MvPolynomial (Fin n) R) G.Gr :=
  Module.compHom G.Gr G.symbolAction

theorem monomial_smul_cls (α : Fin n →₀ ℕ) (c : R) (j : ℕ) (x : G.level (j + 1)) :
    monomial α c • G.cls j x = G.cls (α.degree + j) ⟨Φ.nf (monomial α c) • (x : M),
      G.smul_mem_succ (Φ.nf_mem_orderLT (monomial_mem_polyLT c (Nat.lt_succ_self _))) x.2⟩ := by
  show G.symbolAction (AddMonoidAlgebra.single α c) (G.cls j x) = _
  refine (DFunLike.congr_fun (show G.symbolAction (AddMonoidAlgebra.single α c) =
    G.coeffAction c * G.monomialAction (.ofAdd α) from
      AddMonoidAlgebra.liftNCRingHom_single _ _ _ _ _) (G.cls j x)).trans ?_
  show G.shift 0 _ (G.shift _ _ (G.cls j x)) = _
  rw [shift_cls, shift_cls]
  refine G.cls_congr (zero_add _) ?_
  simp only [toAdd_ofAdd, nf_monomial, mul_smul]

/-- A homogeneous symbol acts through its normal form. -/
theorem smul_cls {a : ℕ} {s : MvPolynomial (Fin n) R} (hs : s.IsHomogeneous a) (j : ℕ)
    (x : G.level (j + 1)) :
    s • G.cls j x = G.cls (a + j) ⟨Φ.nf s • (x : M),
      G.smul_mem_succ (Φ.nf_mem_orderLT (isHomogeneous_mem_polyLT hs)) x.2⟩ := by
  have h (t : MvPolynomial (Fin n) R) (ht : t ∈ homogeneousSubmodule (Fin n) R a) :
      ∃ hm, t • G.cls j x = G.cls (a + j) ⟨Φ.nf t • (x : M), hm⟩ := by
    rw [t.as_sum]
    refine Finset.sum_induction _ (fun t => ∃ hm, t • G.cls j x =
      G.cls (a + j) ⟨Φ.nf t • (x : M), hm⟩) ?_ ?_ ?_
    · rintro p q ⟨hp, ep⟩ ⟨hq, eq⟩
      refine ⟨by rw [map_add, add_smul]; exact add_mem hp hq, ?_⟩
      rw [add_smul, ep, eq, ← map_add]
      exact G.cls_congr rfl (by simp [add_smul])
    · exact ⟨by simp, by rw [zero_smul, show (⟨_, _⟩ : G.level (a + j + 1)) = 0 from
        Subtype.ext (by simp), map_zero]⟩
    · intro α hα
      have hd : α.degree = a := by
        by_contra hne
        exact mem_support_iff.1 hα (((mem_homogeneousSubmodule _ _).1 ht).coeff_eq_zero hne)
      subst hd
      exact ⟨_, G.monomial_smul_cls α _ j x⟩
  obtain ⟨_, e⟩ := h s hs
  exact e

theorem symbol_smul_cls {a : ℕ} {P : D} (hP : P ∈ Φ.orderLT (a + 1)) (j : ℕ)
    (x : G.level (j + 1)) :
    Φ.symbol a P • G.cls j x = G.cls (a + j) ⟨P • (x : M), G.smul_mem_succ hP x.2⟩ := by
  rw [G.smul_cls (Φ.symbol_isHomogeneous a P), cls_eq_cls_iff, ← sub_smul]
  refine G.smul_mem_of_lt ?_ x.2
  rw [← neg_mem_iff, neg_sub]
  exact Φ.sub_nf_symbol_mem hP

/-! ### Homogeneous components -/

/-- The inclusion of the piece of degree `j`. -/
def ofPiece (j : ℕ) : G.Piece j →+ G.Gr := DirectSum.of (fun j => G.Piece j) j

/-- The homogeneous part of degree `j` of an element. -/
def part (j : ℕ) : G.Gr →+ G.Gr := (G.ofPiece j).comp (G.component j)

theorem part_cls (i j : ℕ) (x : G.level (i + 1)) :
    G.part j (G.cls i x) = if i = j then G.cls i x else 0 := by
  split_ifs with h
  · subst h
    show G.ofPiece i (G.component i (G.cls i x)) = _
    rw [component_cls_self]
    rfl
  · show G.ofPiece j (G.component j (G.cls i x)) = _
    rw [G.component_cls_of_ne h, map_zero]

theorem exists_eq_cls_part (j : ℕ) (y : G.Gr) : ∃ x, G.cls j x = G.part j y := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective _ (G.component j y)
  exact ⟨x, congrArg (G.ofPiece j) hx⟩

theorem eq_zero_of_part_eq_zero {y : G.Gr} (h : ∀ j, G.part j y = 0) : y = 0 :=
  DFinsupp.ext fun j => by
    have h0 := congrArg (G.component j) (h j)
    rw [map_zero] at h0
    exact (DirectSum.of_eq_same (β := fun j => G.Piece j) j _).symm.trans h0

theorem part_smul_cls (s : MvPolynomial (Fin n) R) (i j : ℕ) (x : G.level (i + 1)) :
    G.part j (s • G.cls i x) = if i ≤ j then homogeneousComponent (j - i) s • G.cls i x else 0 := by
  obtain ⟨N, hN, hjN⟩ : ∃ N, s.totalDegree < N ∧ j < N := ⟨s.totalDegree + j + 1, by omega, by omega⟩
  have hsum : ∑ a ∈ Finset.range N, homogeneousComponent a s = s := by
    conv_rhs => rw [← sum_homogeneousComponent s]
    refine (Finset.sum_subset (Finset.range_mono hN) fun a _ ha => ?_).symm
    exact homogeneousComponent_eq_zero _ _ (by simpa [Nat.lt_succ_iff] using ha)
  conv_lhs => rw [← hsum, Finset.sum_smul, map_sum]
  have hterm (a : ℕ) : G.part j (homogeneousComponent a s • G.cls i x) =
      if a + i = j then homogeneousComponent a s • G.cls i x else 0 := by
    rw [G.smul_cls (homogeneousComponent_isHomogeneous a s), part_cls]
  simp only [hterm]
  split_ifs with h
  · rw [Finset.sum_eq_single (j - i)]
    · rw [if_pos (Nat.sub_add_cancel h)]
    · intro a _ ha
      rw [if_neg (by omega)]
    · intro hmem
      simp only [Finset.mem_range, not_lt] at hmem
      omega
  · exact Finset.sum_eq_zero fun a _ => if_neg (by omega)

/-- The annihilator of the graded module is homogeneous. -/
theorem homogeneousComponent_mem_annihilator {s : MvPolynomial (Fin n) R}
    (hs : s ∈ Module.annihilator (MvPolynomial (Fin n) R) G.Gr) (a : ℕ) :
    homogeneousComponent a s ∈ Module.annihilator (MvPolynomial (Fin n) R) G.Gr := by
  rw [Module.mem_annihilator] at hs ⊢
  intro y
  induction y using G.gr_induction with
  | zero => rw [smul_zero]
  | add p q hp hq => rw [smul_add, hp, hq, add_zero]
  | cls i x =>
    have h := G.part_smul_cls s i (a + i) x
    rw [hs, map_zero, if_pos (Nat.le_add_left i a), Nat.add_sub_cancel] at h
    exact h.symm

/-- A homogeneous symbol kills the graded module when the operator lowers every degree. -/
theorem mem_annihilator_iff {a : ℕ} {s : MvPolynomial (Fin n) R} (hs : s.IsHomogeneous a) :
    s ∈ Module.annihilator (MvPolynomial (Fin n) R) G.Gr ↔
      ∀ j, ∀ m ∈ G.level (j + 1), Φ.nf s • m ∈ G.level (a + j) := by
  rw [Module.mem_annihilator]
  constructor
  · intro h j m hm
    have := h (G.cls j ⟨m, hm⟩)
    rwa [G.smul_cls hs, cls_eq_zero_iff] at this
  · intro h y
    induction y using G.gr_induction with
    | zero => rw [smul_zero]
    | add p q hp hq => rw [smul_add, hp, hq, add_zero]
    | cls i x =>
      rw [G.smul_cls hs, cls_eq_zero_iff]
      exact h i x x.2

theorem subsingleton_gr_iff : Subsingleton G.Gr ↔ Subsingleton M := by
  constructor
  · intro h
    refine subsingleton_of_forall_eq 0 fun m => ?_
    obtain ⟨j, hj⟩ := G.exhaustive m
    induction j generalizing m with
    | zero => rwa [G.level_zero, AddSubgroup.mem_bot] at hj
    | succ j ih => exact ih m ((G.cls_eq_zero_iff ⟨m, hj⟩).1 (Subsingleton.elim _ _))
  · intro h
    refine subsingleton_of_forall_eq 0 fun y => ?_
    induction y using G.gr_induction with
    | zero => rfl
    | add p q hp hq => rw [hp, hq, add_zero]
    | cls i x => rw [Subsingleton.elim x 0, map_zero]

end Filtration

end DifferentialFrame
