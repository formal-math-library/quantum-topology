/-
An augmented resolution without its last term.
-/
import Canon.Lemmas.Homology.AugmentedResolution
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# The tail of an augmented resolution

Without its last term the resolution `⋯ → G (G I) → G I → I` is a complex in degrees `≤ 0`, and
if the augmented resolution is exact the augmentation makes it quasi-isomorphic to `I`.

## Main results

* `AugmentedResolution.tail`, `AugmentedResolution.tailAug`
* `AugmentedResolution.quasiIso_tailAug`
-/

universe v u

open CategoryTheory Limits ZeroObject

noncomputable section

namespace AugmentedResolution

variable {V : Type u} [Category.{v} V] [Abelian V] {G : V ⥤ V} [G.Additive] (I : V)

variable (G) in
/-- `G ^ (k + 1) I` in degree `-k` and zero above. -/
def tailObj : ℤ → V
  | Int.negSucc k => power G I (k + 2)
  | Int.ofNat 0 => power G I 1
  | Int.ofNat (_ + 1) => 0

/-- The differentials of the tail. -/
def tailD (ε : G ⟶ 𝟭 V) : ∀ p, tailObj G I p ⟶ tailObj G I (p + 1)
  | Int.negSucc (k + 1) => diff I ε (k + 2)
  | Int.negSucc 0 => diff I ε 1
  | Int.ofNat _ => 0

theorem tailD_comp (ε : G ⟶ 𝟭 V) (p : ℤ) : tailD I ε p ≫ tailD I ε (p + 1) = 0 := by
  match p with
  | Int.negSucc (k + 2) => exact diff_comp_diff I ε (k + 2)
  | Int.negSucc 1 => exact diff_comp_diff I ε 1
  | Int.negSucc 0 => exact comp_zero
  | Int.ofNat _ => exact zero_comp

/-- The resolution `⋯ → G (G I) → G I` in degrees `≤ 0`. -/
def tail (ε : G ⟶ 𝟭 V) : CochainComplex V ℤ :=
  CochainComplex.of (tailObj G I) (tailD I ε) (tailD_comp I ε)

variable (ε : G ⟶ 𝟭 V)

theorem tail_d_negSucc (k : ℕ) :
    (tail I ε).d (Int.negSucc (k + 1)) (Int.negSucc k) = diff I ε (k + 2) :=
  CochainComplex.of_d _ (tailD I ε) (Int.negSucc (k + 1))

theorem tail_d_zero : (tail I ε).d (Int.negSucc 0) 0 = diff I ε 1 :=
  CochainComplex.of_d _ (tailD I ε) (Int.negSucc 0)

theorem cochain_d_negSucc (Z : V) (k : ℕ) :
    (cochain I Z ε).d (Int.negSucc (k + 1)) (Int.negSucc k) = diff I ε (k + 1) :=
  CochainComplex.of_d _ (cochainD I Z ε) (Int.negSucc (k + 1))

theorem cochain_d_zero (Z : V) : (cochain I Z ε).d (Int.negSucc 0) 0 = diff I ε 0 :=
  CochainComplex.of_d _ (cochainD I Z ε) (Int.negSucc 0)

/-- The augmentation of the tail. -/
def tailAug : tail I ε ⟶ (HomologicalComplex.single V (ComplexShape.up ℤ) 0).obj I :=
  HomologicalComplex.mkHomToSingle (diff I ε 0) fun i hi => by
    obtain rfl : i = Int.negSucc 0 := by simpa [eq_neg_iff_add_eq_zero] using hi
    rw [tail_d_zero]
    exact diff_comp_diff I ε 0

variable {I ε} {Z : V}

/-- Below degree zero the tail is exact if the resolution is. -/
theorem exactAt_tail (h : (cochain I Z ε).Acyclic) (k : ℕ) :
    (tail I ε).ExactAt (Int.negSucc k) := by
  match k with
  | 0 =>
    have h' := (HomologicalComplex.exactAt_iff' _ (Int.negSucc 2) (Int.negSucc 1) (Int.negSucc 0)
      (by simp) (by simp)).1 (h (Int.negSucc 1))
    refine (HomologicalComplex.exactAt_iff' _ (Int.negSucc 1) (Int.negSucc 0) 0
      (by simp) (by simp)).2 ((ShortComplex.exact_iff_of_iso
        (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_)).1 h')
    · exact (Category.id_comp _).trans (((tail_d_negSucc I ε 0).trans
        (cochain_d_negSucc I ε Z 1).symm).trans (Category.comp_id _).symm)
    · exact (Category.id_comp _).trans (((tail_d_zero I ε).trans
        (cochain_d_negSucc I ε Z 0).symm).trans (Category.comp_id _).symm)
  | k + 1 =>
    have h' := (HomologicalComplex.exactAt_iff' _ (Int.negSucc (k + 3)) (Int.negSucc (k + 2))
      (Int.negSucc (k + 1)) (by simp) (by simp; omega)).1 (h (Int.negSucc (k + 2)))
    refine (HomologicalComplex.exactAt_iff' _ (Int.negSucc (k + 2)) (Int.negSucc (k + 1))
      (Int.negSucc k) (by simp) (by simp; omega)).2 ?_
    refine (ShortComplex.exact_iff_of_iso ?_).1 h'
    refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
    · exact (Category.id_comp _).trans (((tail_d_negSucc I ε (k + 1)).trans
        (cochain_d_negSucc I ε Z (k + 2)).symm).trans (Category.comp_id _).symm)
    · exact (Category.id_comp _).trans (((tail_d_negSucc I ε k).trans
        (cochain_d_negSucc I ε Z (k + 1)).symm).trans (Category.comp_id _).symm)

/-- If the augmented resolution is exact, the tail is quasi-isomorphic to the resolved object. -/
theorem quasiIso_tailAug (hZ : IsZero Z) (h : (cochain I Z ε).Acyclic) :
    QuasiIso (tailAug I ε) where
  quasiIsoAt i := by
    match i with
    | Int.negSucc k =>
      exact (quasiIsoAt_iff_exactAt' (tailAug I ε) _
        (HomologicalComplex.exactAt_single_obj _ 0 I _ (by omega))).2 (exactAt_tail h k)
    | Int.ofNat (k + 1) =>
      exact (quasiIsoAt_iff_exactAt' (tailAug I ε) _
        (HomologicalComplex.exactAt_single_obj _ 0 I _ (by simp; omega))).2
          (HomologicalComplex.ExactAt.of_isZero (isZero_zero _))
    | Int.ofNat 0 =>
      show QuasiIsoAt (tailAug I ε) 0
      have h' := (HomologicalComplex.exactAt_iff' _ (Int.negSucc 1) (Int.negSucc 0) 0 (by simp)
        (by simp)).1 (h (Int.negSucc 0))
      have h₀ := (HomologicalComplex.exactAt_iff' _ (Int.negSucc 0) 0 1 (by simp) (by simp)).1
        (h 0)
      have hτ : (tailAug I ε).f 0 =
          diff I ε 0 ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 I).inv := by
        exact HomologicalComplex.mkHomToSingle_f _ _
      rw [quasiIsoAt_iff' (tailAug I ε) (Int.negSucc 0) 0 1 (by simp) (by simp),
        ShortComplex.quasiIso_iff_of_zeros' _ ?_ ?_ ?_]
      · constructor
        · refine (ShortComplex.exact_iff_of_iso ?_).1 h'
          refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 I).symm ?_ ?_
          · exact (Category.id_comp _).trans (((tail_d_zero I ε).trans
              (cochain_d_negSucc I ε Z 0).symm).trans (Category.comp_id _).symm)
          · exact (Category.id_comp _).trans (hτ.trans
              (congrArg (· ≫ _) (cochain_d_zero I ε Z).symm))
        · show Epi ((tailAug I ε).f 0)
          have hepi : Epi ((cochain I Z ε).d (Int.negSucc 0) 0) :=
            (ShortComplex.exact_iff_epi _ (hZ.eq_of_tgt _ _)).1 h₀
          rw [cochain_d_zero] at hepi
          rw [hτ]
          exact epi_comp' hepi (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_inv _))
      · exact (isZero_zero V).eq_of_tgt _ _
      · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 I (Int.negSucc 0) (by simp)).eq_of_src _ _
      · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 I 1 (by simp)).eq_of_tgt _ _

end AugmentedResolution
