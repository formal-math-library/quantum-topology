import Canon.Lemmas.FurtherTheory.DGExamples.KoszulAlgebra
import Mathlib.RingTheory.Derivation.Basic

/-!
# The functions and one-forms of a derivation

For a derivation `D` of a commutative algebra `P`, the dual numbers `P[ε]` with `ε` in degree `-1`
and `d p = D p ε`: a commutative dg algebra whose functions are not all cycles. Its homology of
degree zero is the ring of constants of `D`.
-/

noncomputable section

universe u v

open CategoryTheory TrivSqZeroExt FurtherTheory FurtherTheory.KoszulAlgebra

namespace DerivedGeometry.DGExamples

variable {k : Type v} [CommRing k] {P : Type u} [CommRing P] [Algebra k P]

instance gradedMonoidNeg : SetLike.GradedMonoid fun n : ℤ => grading k P (-n) where
  one_mem := SetLike.GradedOne.one_mem (A := grading k P)
  mul_mem i j a b ha hb := by
    simpa only [neg_add] using SetLike.GradedMul.mul_mem (A := grading k P) ha hb

theorem isInternal_gradingNeg : DirectSum.IsInternal fun n : ℤ => grading k P (-n) :=
  have h := isInternal_grading (P := P) k
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (h.submodule_iSupIndep.comp neg_injective)
    (((Equiv.neg ℤ).iSup_comp (g := grading k P)).trans h.submodule_iSup_eq_top)

instance gradedAlgebraNeg : GradedAlgebra fun n : ℤ => grading k P (-n) :=
  { gradedMonoidNeg with
    toDecomposition := isInternal_gradingNeg.chooseDecomposition }

/-- The differential `a + b ε ↦ D a ε`. -/
def formsDifferential (D : Derivation k P P) : DualNumber P →ₗ[k] DualNumber P where
  toFun x := inr (D x.fst)
  map_add' x y := by ext <;> simp
  map_smul' c x := by ext <;> simp

@[simp] theorem fst_formsDifferential (D : Derivation k P P) (x : DualNumber P) :
    (formsDifferential D x).fst = 0 :=
  rfl

@[simp] theorem snd_formsDifferential (D : Derivation k P P) (x : DualNumber P) :
    (formsDifferential D x).snd = D x.fst :=
  rfl

/-- The functions and one-forms of a derivation `D`. -/
def derivationForms (D : Derivation k P P) : CommDGAlgCat.{u} k where
  obj :=
    { carrier := DualNumber P
      deg := fun n => grading k P (-n)
      d := formsDifferential D
      d_mem := fun {n x} hx => by
        rcases cases_of_mem k hx with ⟨hn, h⟩ | ⟨-, h⟩ | rfl
        · obtain rfl : n = 0 := neg_eq_zero.1 hn
          exact (mem_grading_one k).2 rfl
        · rw [show formsDifferential D x = 0 by ext <;> simp [h]]
          exact zero_mem _
        · simp
      d_d := fun x => by ext <;> simp
      d_mul := fun {n x} y hx => by
        rcases cases_of_mem k hx with ⟨hn, h⟩ | ⟨-, h⟩ | rfl
        · obtain rfl : n = 0 := neg_eq_zero.1 hn
          ext
          · simp
          · simp [add_comm, mul_comm]
        · ext <;> simp [h]
        · simp }
  property {m n x y} hx hy := by
    show (show DualNumber P from x) * y = _ • ((show DualNumber P from y) * x)
    rcases cases_of_mem k hx with ⟨hm, h⟩ | ⟨hm, h⟩ | h
    · obtain rfl : m = 0 := neg_eq_zero.1 hm
      simp [mul_comm]
    · rcases cases_of_mem k hy with ⟨hn, h'⟩ | ⟨-, h'⟩ | h'
      · obtain rfl : n = 0 := neg_eq_zero.1 hn
        simp [mul_comm]
      · ext <;> simp [h, h']
      · simp [h']
    · simp [h]

/-- The homology of degree zero is the ring of constants of `D`. -/
theorem exists_zeroHomology_derivationForms (D : Derivation k P P) :
    ∃ e : (derivationForms D).zeroHomology →ₐ[k] P, Function.Injective e ∧
      ∀ p, p ∈ e.range ↔ D p = 0 := by
  let g : CommDGAlgCat.zeroCycles (derivationForms D) →ₐ[k] P :=
    (fstHom k P P).comp (CommDGAlgCat.zeroCycles (derivationForms D)).val
  have hg : ∀ x, g x = 0 → x = 0 := fun x h =>
    Subtype.ext (TrivSqZeroExt.ext h ((mem_grading_zero k).1 x.2.1))
  have hb : ∀ x ∈ CommDGAlgCat.zeroBoundaries (derivationForms D), x = 0 := by
    rintro x ⟨y, hy, e⟩
    have hy' : y = 0 := (Submodule.mem_bot k).1
      ((grading_eq_bot k (P := P) (n := -1) (by decide) (by decide)).le hy)
    exact Subtype.ext (e.symm.trans ((congrArg (formsDifferential D) hy').trans (map_zero _)))
  refine ⟨Ideal.Quotient.liftₐ _ g fun x hx => (congrArg g (hb x hx)).trans (map_zero g),
    (injective_iff_map_eq_zero _).2 fun z hz => ?_, fun p => ⟨?_, fun h => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hg x hz ▸ zero_mem _)
  · rintro ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact congrArg snd (x.2.2 : formsDifferential D x.1 = 0)
  · refine ⟨CommDGAlgCat.toZeroHomology _ ⟨(inl p : DualNumber P),
      (mem_grading_zero k).2 (snd_inl ..), ?_⟩, fst_inl P p⟩
    show formsDifferential D (inl p) = 0
    ext <;> simp [h]

end DerivedGeometry.DGExamples
