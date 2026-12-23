import Canon.Lemmas.ComplementaryLemmas.GradedTwoVect.KapranovVoevodsky

/-!
# Graded 2-vector spaces and the 2-vector spaces of Kapranov and Voevodsky

A graded 2-vector space in coordinates is a 2-vector space of Kapranov and Voevodsky with a degree
for each simple summand: the 1-morphisms are the linear functors that preserve degrees, and the
2-morphisms are all natural transformations.

## Main results

* `ComplementaryLemmas.GradedTwoVect.toKV X Y`: the functor from the 1-morphisms of graded 2-vector spaces
  to the linear functors;
* `ComplementaryLemmas.GradedTwoVect.nonempty_toKV_comp`: composites go to composites;
* `ComplementaryLemmas.GradedTwoVect.exists_toKV_iso_iff`: the linear functors that occur;
* `ComplementaryLemmas.GradedTwoVect.isEquivalence_toKV`: all of them occur if there is one degree.
-/

universe u v

open CategoryTheory HigherFusion HigherFusion.GradedTwoVect
open scoped Classical

noncomputable section

namespace ComplementaryLemmas.GradedTwoVect

variable {k : Type u} [Field k]

section Iso

variable {A B C : KV2Vect k}

/-- The entries of the matrices of isomorphic 1-morphisms have the same dimensions. -/
theorem finrank_matrix_congr {F G : A ⟶ B} (e : F ≅ G) (i : Fin A.rank) (j : Fin B.rank) :
    Module.finrank k (F.matrix i j) = Module.finrank k (G.matrix i j) :=
  (FGModuleCat.isoToLinearEquiv
    (Pi.isoApp (Pi.isoApp ((kvMatrixFunctor A B).mapIso e) i) j)).finrank_eq

/-- 1-morphisms whose matrices have the same dimensions are isomorphic. -/
theorem nonempty_iso_of_finrank {F G : A ⟶ B}
    (h : ∀ i j, Module.finrank k (F.matrix i j) = Module.finrank k (G.matrix i j)) :
    Nonempty (F ≅ G) :=
  ⟨(kvMatrixFunctor A B).preimageIso (Pi.isoMk fun i => Pi.isoMk fun j =>
    isoOfFinrankEq _ _ (h i j))⟩

/-- Composition multiplies matrices. -/
theorem finrank_matrix_comp (F : A ⟶ B) (G : B ⟶ C) (i : Fin A.rank) (j : Fin C.rank) :
    Module.finrank k (KV2Vect.Hom.matrix (F ≫ G) i j) =
      ∑ l, Module.finrank k (F.matrix i l) * Module.finrank k (G.matrix l j) := by
  obtain ⟨e⟩ := KV2Vect.nonempty_iso_ofMatrix F
  obtain ⟨e'⟩ := KV2Vect.nonempty_iso_ofMatrix G
  rw [finrank_matrix_congr (Bicategory.whiskerRightIso e G ≪≫ Bicategory.whiskerLeftIso _ e')]
  exact KV2Vect.finrank_matrix_comp_ofMatrix _ _ i j

end Iso

variable {G : Type v} {X Y Z : HigherFusion.GradedTwoVect k G}

/-- The 2-vector space with as many coordinates as there are simple summands. -/
abbrev underlying (X : HigherFusion.GradedTwoVect k G) : KV2Vect k := ⟨Fintype.card X.ι⟩

/-- A numbering of the simple summands. -/
def numbering (X : HigherFusion.GradedTwoVect k G) : X.ι ≃ Fin (underlying X).rank :=
  Fintype.equivFin X.ι

/-- Matrices by summands as matrices by numbers. -/
def renumber (X Y : HigherFusion.GradedTwoVect k G) : (X.ι → Y.ι → FGModuleCat.{u} k) ⥤
    (Fin (underlying X).rank → Fin (underlying Y).rank → FGModuleCat.{u} k) :=
  (Pi.equivalenceOfEquiv (fun _ => Y.ι → FGModuleCat.{u} k) (numbering X).symm).inverse ⋙
    Functor.pi fun _ =>
      (Pi.equivalenceOfEquiv (fun _ => FGModuleCat.{u} k) (numbering Y).symm).inverse

instance isEquivalence_renumber : (renumber X Y).IsEquivalence :=
  inferInstanceAs (_ ⋙ Functor.pi _).IsEquivalence

/-- The linear functor of a 1-morphism of graded 2-vector spaces, and the natural transformation of
a 2-morphism. -/
def toKV (X Y : HigherFusion.GradedTwoVect k G) : (X ⟶ Y) ⥤ (underlying X ⟶ underlying Y) :=
  have := isEquivalence_kvMatrixFunctor (A := underlying X) (B := underlying Y)
  matrixFunctor X Y ⋙ renumber X Y ⋙ (kvMatrixFunctor (underlying X) (underlying Y)).inv

instance faithful_toKV : (toKV X Y).Faithful :=
  have := isEquivalence_kvMatrixFunctor (A := underlying X) (B := underlying Y)
  inferInstanceAs (matrixFunctor X Y ⋙ renumber X Y ⋙ (kvMatrixFunctor _ _).inv).Faithful

instance full_toKV : (toKV X Y).Full :=
  have := isEquivalence_kvMatrixFunctor (A := underlying X) (B := underlying Y)
  inferInstanceAs (matrixFunctor X Y ⋙ renumber X Y ⋙ (kvMatrixFunctor _ _).inv).Full

/-- The matrix of the linear functor is that of the 1-morphism. -/
def matrixToKV (f : X ⟶ Y) :
    (kvMatrixFunctor (underlying X) (underlying Y)).obj ((toKV X Y).obj f) ≅
      (renumber X Y).obj ((matrixFunctor X Y).obj f) :=
  have := isEquivalence_kvMatrixFunctor (A := underlying X) (B := underlying Y)
  (kvMatrixFunctor (underlying X) (underlying Y)).asEquivalence.counitIso.app _

/-- The dimensions of the entries are the numbers of basis vectors. -/
theorem finrank_matrix_toKV (f : X ⟶ Y) (x : X.ι) (y : Y.ι) :
    Module.finrank k (((toKV X Y).obj f).matrix (numbering X x) (numbering Y y)) =
      Fintype.card (Entry f x y) := by
  refine (FGModuleCat.isoToLinearEquiv (Pi.isoApp (Pi.isoApp (matrixToKV f) (numbering X x))
    (numbering Y y))).finrank_eq.trans ?_
  change Module.finrank k ((matrixFunctor X Y).obj f ((numbering X).symm (numbering X x))
    ((numbering Y).symm (numbering Y y))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, finrank_matrixFunctor]

/-- The identity goes to the identity. -/
theorem nonempty_toKV_id (X : HigherFusion.GradedTwoVect k G) :
    Nonempty ((toKV X X).obj (𝟙 X) ≅ 𝟙 (underlying X)) := by
  refine nonempty_iso_of_finrank fun i j => ?_
  obtain ⟨x, rfl⟩ := (numbering X).surjective i
  obtain ⟨y, rfl⟩ := (numbering X).surjective j
  rw [finrank_matrix_toKV, card_entry_id]
  refine Eq.trans ?_ (KV2Vect.finrank_matrix_id (underlying X) _ _).symm
  simp

/-- **Composites go to composites.** -/
theorem nonempty_toKV_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    Nonempty ((toKV X Z).obj (f ≫ g) ≅ (toKV X Y).obj f ≫ (toKV Y Z).obj g) := by
  refine nonempty_iso_of_finrank fun i j => ?_
  obtain ⟨x, rfl⟩ := (numbering X).surjective i
  obtain ⟨z, rfl⟩ := (numbering Z).surjective j
  rw [finrank_matrix_toKV, card_entry_comp, finrank_matrix_comp, ← (numbering Y).sum_comp]
  exact Finset.sum_congr rfl fun y _ =>
    (congrArg₂ (· * ·) (finrank_matrix_toKV f x y) (finrank_matrix_toKV g y z)).symm

/-- **The linear functors that occur** are those that preserve degrees. -/
theorem exists_toKV_iso_iff (H : underlying X ⟶ underlying Y) :
    (∃ f, Nonempty ((toKV X Y).obj f ≅ H)) ↔
      ∀ x y, Module.finrank k (H.matrix (numbering X x) (numbering Y y)) ≠ 0 →
        Y.deg y = X.deg x := by
  rw [← exists_iso_matrix_iff fun x y => H.matrix (numbering X x) (numbering Y y)]
  refine exists_congr fun f => ⟨fun ⟨e⟩ => ⟨Pi.isoMk fun x => Pi.isoMk fun y =>
    isoOfFinrankEq _ _ ?_⟩, fun ⟨e⟩ => nonempty_iso_of_finrank fun i j => ?_⟩
  · rw [finrank_matrixFunctor, ← finrank_matrix_toKV, finrank_matrix_congr e]
  · obtain ⟨x, rfl⟩ := (numbering X).surjective i
    obtain ⟨y, rfl⟩ := (numbering Y).surjective j
    rw [finrank_matrix_toKV, ← finrank_matrixFunctor]
    exact (FGModuleCat.isoToLinearEquiv (Pi.isoApp (Pi.isoApp e x) y)).finrank_eq

/-- **One degree**: without degrees the 1-morphisms and 2-morphisms are all linear functors and
natural transformations. -/
theorem isEquivalence_toKV [Subsingleton G] : (toKV X Y).IsEquivalence where
  essSurj := ⟨fun H => (exists_toKV_iso_iff H).2 fun _ _ _ => Subsingleton.elim _ _⟩

end ComplementaryLemmas.GradedTwoVect

end
