import Mathlib.Algebra.Homology.HomotopyCategory.Shift
import Mathlib.Algebra.Homology.Additive
import Canon.Lemmas.Checks.Soergel.ComplexEquivalence

/-!
# The grading shifts of complexes of graded bimodules

For a complex `X` of graded bimodules the complex `Q^i T^j X` of the library is the complex that is
traditionally written `X(-i)[-j]`: here `(-i)` shifts the internal degree in every term, and `[-j]`
is the shift of Mathlib on cochain complexes, with its sign
(`Checks.SoergelComplexes.termsShiftIso`).
-/

open CategoryTheory MulOpposite Soergel

noncomputable section

namespace Checks.SoergelComplexes

variable {k : Type} [CommRing k] {n : ℕ}

namespace GradedBimodule

/-- The graded bimodule `M(a)`, whose part of degree `b` is the part of degree `b + a` of `M`. -/
def twistObj (a : ℤ) (M : GradedBimodule k n) : GradedBimodule k n where
  carrier := M.carrier
  piece b := M.piece (b + a)
  isInternal := Internal.isInternal_comp_equiv M.piece M.isInternal (Equiv.addRight a)
  smul_mem {c b f m} hf hm := by
    have h := M.smul_mem hf hm
    rwa [add_right_comm] at h
  op_smul_mem {c b f m} hf hm := by
    have h := M.op_smul_mem hf hm
    rwa [add_right_comm] at h

variable (k n) in
/-- The shift `M ↦ M(a)` of the internal degree as a functor. -/
def twist (a : ℤ) : GradedBimodule k n ⥤ GradedBimodule k n where
  obj := twistObj a
  map f := ⟨f.1, f.2.1, f.2.2.1, fun b m hm => f.2.2.2 (b + a) m hm⟩

instance (a : ℤ) : (twist k n a).Additive where
  map_add := rfl

end GradedBimodule

open GradedBimodule

variable (M : BimoduleComplex k n) (i j : ℤ)

/-- The part of homological degree `b` of `Q^i T^j M` is the part of degree `b - j` of `M`. -/
theorem row_shift (b : ℤ) : row (M.shift i j) b = row M (b + -j) :=
  (Equiv.subRight i).surjective.iSup_comp fun a => M.piece a (b + -j)

/-- The term of homological degree `b` of `Q^i T^j M` is the term of degree `b - j` of `M` with
its internal degrees shifted by `-i`. -/
def termShiftIso (b : ℤ) :
    term (M.shift i j) b ≅ (twist k n (-i)).obj (term M (b + -j)) where
  hom := homMk (M := term (M.shift i j) b) (N := twistObj (-i) (term M (b + -j)))
    (show row (M.shift i j) b →ₗ[k] row M (b + -j) from
      { toFun := fun m => ⟨m.1, (row_shift M i j b).le m.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ hm => hm
  inv := homMk (M := twistObj (-i) (term M (b + -j))) (N := term (M.shift i j) b)
    (show row M (b + -j) →ₗ[k] row (M.shift i j) b from
      { toFun := fun m => ⟨m.1, (row_shift M i j b).ge m.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ hm => hm
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The differential between two consecutive terms of a complex is the differential of the
complex. -/
theorem terms_d_apply {b b' : ℤ} (h : b + 1 = b') (m : (term M b).carrier) :
    (((terms M).d b b').1 m : (term M b').carrier).1 = M.d m.1 := by
  subst h
  exact congrArg (fun f : term M b ⟶ term M (b + 1) => (f.1 m : row M (b + 1)).1)
    (CochainComplex.of_d (term M) (termMap M) b)

/-- A sign times a map of graded bimodules takes the sign times its values. -/
theorem units_smul_apply {M N : GradedBimodule k n} (u : ℤˣ) (f : M ⟶ N) (m : M.carrier) :
    (u • f).1 m = (u : ℤ) • f.1 m := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul, Units.val_one, one_smul]
  · rw [Units.neg_smul, one_smul, Units.val_neg, Units.val_one, neg_smul, one_smul]
    rfl

/-- **`Q^i T^j X` is `X(-i)[-j]`**: the internal degrees of all terms are shifted by `-i`, and the
complex is shifted by `-j` in the sense of Mathlib. -/
def termsShiftIso :
    terms (M.shift i j) ≅
      (((twist k n (-i)).mapHomologicalComplex (ComplexShape.up ℤ)).obj (terms M))⟦-j⟧ :=
  HomologicalComplex.Hom.isoOfComponents (termShiftIso M i j) fun b b' h => by
    obtain rfl : b + 1 = b' := h
    rw [CochainComplex.shiftFunctor_obj_d']
    refine Subtype.ext (AddMonoidHom.ext fun m => Subtype.ext ?_)
    refine (congrArg Subtype.val (units_smul_apply (-j).negOnePow
      ((twist k n (-i)).map ((terms M).d (b + -j) (b + 1 + -j)))
        (⟨m.1, (row_shift M i j b).le m.2⟩ : row M (b + -j)))).trans ?_
    refine Eq.trans ?_ (terms_d_apply (M.shift i j) rfl m).symm
    have h := terms_d_apply M (add_right_comm b (-j) 1) ⟨m.1, (row_shift M i j b).le m.2⟩
    rw [Int.negOnePow_neg]
    change (j.negOnePow : ℤ) • _ = ((j.negOnePow : ℤ) : k) • M.d m.1
    rw [Int.cast_smul_eq_zsmul]
    exact congrArg _ h

end Checks.SoergelComplexes
