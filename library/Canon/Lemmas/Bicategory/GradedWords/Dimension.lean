import Canon.Lemmas.Bicategory.GradedWords.Lines
import Canon.Lemmas.Bicategory.GradedWords.Trace
import Canon.Lemmas.Bicategory.SimpleClassCount
import Canon.Lemmas.CategoryTheory.Bicategory.SameComponent
import Canon.Lemmas.CategoryTheory.Bicategory.SquaredNorm

/-!
# Squared norms and dimensions in the 2-category of words of graded finite sets

A word with only scalar endomorphisms has at most one multi-index, and its squared norm is the
square of the number of its multi-indices.  So the simple words have squared norm `1`, the
category of 1-morphisms of the 2-category of words over a finite group `G` has dimension `|G|`,
and the only component of the 2-category contains one class of simple objects.

## Main results

* `GradedWords.squaredNorm_deloop`: the squared norm of a word with only scalar endomorphisms.
* `GradedWords.homDim_deloop`: the dimension of the category of 1-morphisms.
* `GradedWords.numSimpleClassesInComponent_deloop`: the number of classes of simple objects.
* `GradedWords.dim_deloop`: the dimension of the 2-category of words.
-/

universe u v

open CategoryTheory Bicategory MonoidalCategory

namespace GradedWords

attribute [local instance] MonoidalSingleObj.preadditiveHom MonoidalSingleObj.linearHom

variable {G : Type u} [DecidableEq G] [AddCommGroup G] {k : Type v} [Field k]

/-- The endomorphisms of a word with one multi-index are the scalars. -/
theorem exists_eq_smul_id_of_Ix_eq_singleton {S : Word G k} {x : List (G × ℕ)}
    (hS : Ix S.letters = {x}) (φ : S ⟶ S) : ∃ c : k, φ = c • 𝟙 S :=
  ⟨φ.toFun x x, hom_ext_of_Ix_eq_singleton hS hS (by
    rw [smul_toFun, id_toFun, if_pos ⟨rfl, hS ▸ Finset.mem_singleton_self x⟩, mul_one])⟩

/-- The loop of a word `l` formed with the coevaluation of `l` and the evaluation of its dual is
the number of multi-indices of `l`. -/
theorem cup_comp_cap_dual (l : Word G k) (h : l = l.dual.dual) :
    cup l ≫ eqToHom h ▷ l.dual ≫ cap l.dual = ((Ix l.letters).card : k) • 𝟙 Word.nil := by
  rw [eq_trace_smul_id (cup l ≫ eqToHom h ▷ l.dual ≫ cap l.dual), trace_nil]
  congr 1
  have h' := cup_comp_whiskerRight_comp_cap_dual l (𝟙 l) (congrArg (fun m => m.append l.dual) h)
  rw [whiskerRight_eq, tensorHom_id_id, Category.id_comp, trace_id] at h'
  rw [← h', whiskerRight_eq, ← eqToHom_refl l.dual rfl, tensorHom_eqToHom]

/-- The loop of a word `l` formed with the coevaluation of its dual and the evaluation of `l`
is the number of multi-indices of `l`. -/
theorem cup_dual_comp_cap (l : Word G k) (h : l.dual.dual = l) :
    cup l.dual ≫ l.dual ◁ eqToHom h ≫ cap l = ((Ix l.letters).card : k) • 𝟙 Word.nil := by
  rw [eq_trace_smul_id (cup l.dual ≫ l.dual ◁ eqToHom h ≫ cap l), trace_nil]
  congr 1
  have h' := cup_dual_comp_whiskerLeft_comp_cap l (𝟙 l) (congrArg l.dual.append h)
  rw [whiskerLeft_eq, tensorHom_id_id, Category.id_comp, trace_id] at h'
  rw [← h', whiskerLeft_eq, ← eqToHom_refl l.dual rfl, tensorHom_eqToHom]

/-- The squared norm of a word with only scalar endomorphisms is the square of the number of
its multi-indices. -/
theorem squaredNorm_deloop {A X : Deloop G k} (f : A ⟶ X)
    (hf : ∀ φ : f ⟶ f, ∃ c : k, φ = c • 𝟙 f) :
    squaredNorm k f = ((Ix (f : Word G k).letters).card : k) ^ 2 := by
  have h0 : 𝟙 (𝟙 A) ≠ 0 :=
    haveI := simple_nil (G := G) (k := k)
    id_nonzero (Word.nil : Word G k)
  refine (squaredNorm_eq_squaredNormWith (C := Deloop G k) k
    (fun p _ _ t η => MonoidalLinear.whiskerLeft_smul (C := Word G k) p t η)
    (fun t η r => MonoidalLinear.smul_whiskerRight (C := Word G k) t η r)
    (MonoidalSingleObj.adjunctionOfExactPairing (C := Word G k) f (Word.dual f))
    (MonoidalSingleObj.adjunctionOfExactPairing (C := Word G k) (Word.dual f)
      (Word.dual (Word.dual f)))
    (eqToIso (Word.dual_dual f).symm) hf).trans ?_
  have h1 := cup_comp_cap_dual (f : Word G k) (Word.dual_dual f).symm
  have h2 := cup_dual_comp_cap (f : Word G k) (Word.dual_dual f)
  rw [squaredNormWith]
  erw [h1, h2, endScalar_smul_id k h0]
  rw [pow_two]

/-- The squared norm of a word with one multi-index is `1`. -/
theorem squaredNorm_of_Ix_eq_singleton {A X : Deloop G k} (f : A ⟶ X) {x : List (G × ℕ)}
    (hf : Ix (f : Word G k).letters = {x}) : squaredNorm k f = 1 := by
  rw [squaredNorm_deloop f (exists_eq_smul_id_of_Ix_eq_singleton hf), hf,
    Finset.card_singleton, Nat.cast_one, one_pow]

/-- The category of 1-morphisms of the 2-category of words of finite sets graded by a finite
group `G` has dimension `|G|`: the lines are its simple objects, and each has squared
norm `1`. -/
theorem homDim_deloop [Fintype G] (A X : Deloop G k) :
    homDim k A X = (Fintype.card G : k) := by
  rw [homDim_eq_sum (C := Deloop G k) k
    (fun p _ _ t η => MonoidalLinear.whiskerLeft_smul (C := Word G k) p t η)
    (fun t η r => MonoidalLinear.smul_whiskerRight (C := Word G k) t η r)
    (A := A) (B := X) (ι := G) (fun g => (line g : Word G k)) simple_line
    (fun _ _ ⟨e⟩ => eq_of_line_iso_line e)
    (fun f hf => by
      obtain ⟨g, ⟨e⟩⟩ := exists_line_iso_of_simple (f : Word G k)
      exact ⟨g, ⟨e.symm⟩⟩)
    (fun g φ => exists_eq_smul_id_of_Ix_eq_singleton (Ix_line g) φ)]
  rw [Finset.sum_congr rfl fun g _ => squaredNorm_of_Ix_eq_singleton _ (Ix_line g),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

/-- The only component of the 2-category of words contains one class of simple objects. -/
theorem numSimpleClassesInComponent_deloop (A : {X : Deloop G k // IsSimple X}) :
    numSimpleClassesInComponent A = 1 :=
  numSimpleClassesInComponent_eq_one A fun _ _ => ⟨Bicategory.Equivalence.id A.1⟩

/-- The 2-category of words of finite sets graded by a finite group `G` has dimension `1 / |G|`:
it has one component, and the category of 1-endomorphisms of its object has dimension `|G|`. -/
theorem dim_deloop [Fintype G] : Bicategory.dim (Deloop G k) k = (Fintype.card G : k)⁻¹ := by
  letI := locallyLinear_deloop G k
  rw [dim_eq_sum (C := Deloop G k) (isPresemisimple_deloop (G := G) (k := k))
    (fun _ : Unit => (⟨MonoidalSingleObj.star _, isSimple_deloop _⟩ :
      {X : Deloop G k // IsSimple X}))
    (fun _ _ _ => rfl) (fun X => ⟨(), SameComponent.refl X⟩)
    (fun X Y _ => by rw [homDim_deloop, homDim_deloop])]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_unit, one_smul, homDim_deloop]

end GradedWords
