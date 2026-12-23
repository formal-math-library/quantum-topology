import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.Embedding.StupidTrunc
import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# The terms of a complex from a degree on

The terms of a cochain complex from a degree on form a subcomplex, the stupid truncation. Under an
additive functor, applied term by term, it keeps the cohomology in the degrees above.

## Main results

* `ComplementaryLemmas.stupidTruncι`
* `ComplementaryLemmas.isIso_homologyMap_stupidTruncι`
-/

universe v v' u u'

open CategoryTheory Limits HomologicalComplex ComplexShape

noncomputable section

namespace ComplementaryLemmas

section General

variable {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'} {C : Type u} [Category.{v} C]
  [HasZeroMorphisms C] [HasZeroObject C] (K : HomologicalComplex C c') (e : c.Embedding c')

/-- The terms of a stupid truncation have the differential of the complex. -/
theorem stupidTruncXIso_hom_comp_d [e.IsRelIff] {i j : ι} {i' j' : ι'} (hi : e.f i = i')
    (hj : e.f j = j') : (K.stupidTruncXIso e hi).hom ≫ K.d i' j' =
      (K.stupidTrunc e).d i' j' ≫ (K.stupidTruncXIso e hj).hom := by
  subst hi hj
  have h := (K.restriction e).extend_d_eq e (rfl : e.f i = _) (rfl : e.f j = _)
  rw [← Category.assoc] at h
  exact (congrArg (· ≫ K.d _ _) (Category.comp_id _)).trans
    (((Iso.eq_comp_inv _).1 h).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _)).symm)

open Classical in
/-- The inclusion of the terms of a complex in a set of degrees closed under the differential. -/
def stupidTruncι [e.IsTruncGE] : K.stupidTrunc e ⟶ K where
  f i' := if h : ∃ i, e.f i = i' then (K.stupidTruncXIso e h.choose_spec).hom else 0
  comm' i' j' h := by
    by_cases hi : ∃ i, e.f i = i'
    · obtain ⟨i, rfl⟩ := hi
      rw [dif_pos ⟨i, rfl⟩, dif_pos (e.mem_next h)]
      exact stupidTruncXIso_hom_comp_d K e _ _
    · exact (K.isZero_stupidTrunc_X e i' (not_exists.mp hi)).eq_of_src _ _

/-- In these degrees the inclusion is invertible. -/
theorem isIso_stupidTruncι_f [e.IsTruncGE] {i : ι} {i' : ι'} (hi : e.f i = i') :
    IsIso ((stupidTruncι K e).f i') := by
  dsimp only [stupidTruncι]
  rw [dif_pos ⟨i, hi⟩]
  infer_instance

end General

variable {A : Type u} [Category.{v} A] [Abelian A] (K : CochainComplex A ℤ) {b n : ℤ}

/-- From degree `b` on the terms are kept. -/
theorem isIso_stupidTruncι_f_of_le (h : b ≤ n) :
    IsIso ((stupidTruncι K (embeddingUpIntGE b)).f n) := by
  obtain ⟨i, rfl⟩ := Int.le.dest h
  exact isIso_stupidTruncι_f K _ (i := i) rfl

/-- The terms from degree `b` on of a complex of injective objects are injective. -/
theorem injective_stupidTrunc (b n : ℤ) (h : ∀ n, Injective (K.X n)) :
    Injective ((K.stupidTrunc (embeddingUpIntGE b)).X n) := by
  by_cases hn : b ≤ n
  · have := isIso_stupidTruncι_f_of_le K hn
    exact Injective.of_iso (asIso ((stupidTruncι K (embeddingUpIntGE b)).f n)).symm (h n)
  · exact (CochainComplex.isZero_of_isStrictlyGE _ b n (by omega)).injective

variable {B : Type u'} [Category.{v'} B] [Abelian B] (F : A ⥤ B) [F.Additive]

/-- The terms from degree `b` on determine the cohomology above `b`. -/
theorem isIso_homologyMap_stupidTruncι (h : b + 1 ≤ n) : IsIso (homologyMap
    ((F.mapHomologicalComplex (up ℤ)).map (stupidTruncι K (embeddingUpIntGE b))) n) := by
  rw [← quasiIsoAt_iff_isIso_homologyMap, quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp)]
  have := isIso_stupidTruncι_f_of_le K (show b ≤ n - 1 by omega)
  have := isIso_stupidTruncι_f_of_le K (show b ≤ n by omega)
  have := isIso_stupidTruncι_f_of_le K (show b ≤ n + 1 by omega)
  exact @ShortComplex.quasiIso_of_epi_of_isIso_of_mono _ _ _ _ _ _ _ _
    (inferInstanceAs (Epi (F.map ((stupidTruncι K (embeddingUpIntGE b)).f (n - 1)))))
    (inferInstanceAs (IsIso (F.map ((stupidTruncι K (embeddingUpIntGE b)).f n))))
    (inferInstanceAs (Mono (F.map ((stupidTruncι K (embeddingUpIntGE b)).f (n + 1)))))

end ComplementaryLemmas
