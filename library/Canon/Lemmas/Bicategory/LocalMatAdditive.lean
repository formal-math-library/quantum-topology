/-
Direct sums and translations in the additive completion of a graded bicategory.
-/
import Canon.Bicategory.GradedAdditive
import Canon.Lemmas.Bicategory.DegreeZero
import Canon.Lemmas.Bicategory.LocalMatGraded

/-!
# Direct sums and translations in the additive completion of a graded bicategory

* `Mat_.sum M N`: the formal direct sum of two finite families of objects of a preadditive
  category, the family over the disjoint union of the two index types, with its injections
  `Mat_.sumInl`, `Mat_.sumInr` and projections `Mat_.sumFst`, `Mat_.sumSnd`: matrices whose
  blocks are identity matrices and zero. They make it a direct sum (`Mat_.sumBicone`,
  `Mat_.sumFst_sumInl_add`).
* `LocalMat.isAdditive`: the additive completion of a graded bicategory is graded additive, the
  injections and projections of a formal direct sum having degree zero.
* `LocalMat.exists_translation`: the additive completion admits translation when the
  bicategory does, a formal direct sum being translated summand by summand.
* `LocalMat.isAdditiveWithTranslation_translated`: the formal direct sums of the shifted
  1-morphisms of a graded bicategory form a graded additive bicategory with translation.
* `DegreeZero.localMat_sumBicone`, `DegreeZero.localMat_hasFiniteBiproducts`: the categories
  of 1-morphisms of the part of degree zero of the additive completion have finite direct
  sums, the formal ones.
-/

namespace CategoryTheory

open Limits

namespace Mat_

variable {C : Type*} [Category C] [Preadditive C]

/-- The formal direct sum of two finite families of objects: the family over the disjoint
union of the two index types. -/
abbrev sum (M N : Mat_ C) : Mat_ C :=
  ⟨M.ι ⊕ N.ι, Sum.elim M.X N.X⟩

/-- The identity matrix of the sum of two families has the identity matrix of the first
family as its block on the first summand. -/
theorem id_sum_inl_inl (M N : Mat_ C) (i i' : M.ι) :
    (𝟙 (sum M N) : Mat_.Hom (sum M N) (sum M N)) (Sum.inl i) (Sum.inl i') =
      (𝟙 M : Mat_.Hom M M) i i' := by
  classical
  by_cases h : i = i'
  · subst h
    rw [id_apply_self, id_apply_self]
    rfl
  · rw [id_apply_of_ne _ _ _ h, id_apply_of_ne _ _ _ (fun h' => h (Sum.inl.inj h'))]
    rfl

/-- The identity matrix of the sum of two families has the identity matrix of the second
family as its block on the second summand. -/
theorem id_sum_inr_inr (M N : Mat_ C) (j j' : N.ι) :
    (𝟙 (sum M N) : Mat_.Hom (sum M N) (sum M N)) (Sum.inr j) (Sum.inr j') =
      (𝟙 N : Mat_.Hom N N) j j' := by
  classical
  by_cases h : j = j'
  · subst h
    rw [id_apply_self, id_apply_self]
    rfl
  · rw [id_apply_of_ne _ _ _ h, id_apply_of_ne _ _ _ (fun h' => h (Sum.inr.inj h'))]
    rfl

/-- The injection of the first family into the sum: the identity matrix of the first family
and zero to the second family. -/
noncomputable def sumInl (M N : Mat_ C) : M ⟶ sum M N :=
  fun i x => Sum.casesOn (motive := fun x => (M.X i ⟶ (sum M N).X x)) x
    (fun i' => (𝟙 M : Mat_.Hom M M) i i') (fun _ => 0)

/-- The injection of the second family into the sum: zero to the first family and the identity
matrix of the second family. -/
noncomputable def sumInr (M N : Mat_ C) : N ⟶ sum M N :=
  fun j x => Sum.casesOn (motive := fun x => (N.X j ⟶ (sum M N).X x)) x
    (fun _ => 0) (fun j' => (𝟙 N : Mat_.Hom N N) j j')

/-- The projection of the sum to the first family: the identity matrix of the first family
and zero from the second family. -/
noncomputable def sumFst (M N : Mat_ C) : sum M N ⟶ M :=
  fun x i => Sum.casesOn (motive := fun x => ((sum M N).X x ⟶ M.X i)) x
    (fun i' => (𝟙 M : Mat_.Hom M M) i' i) (fun _ => 0)

/-- The projection of the sum to the second family: zero from the first family and the
identity matrix of the second family. -/
noncomputable def sumSnd (M N : Mat_ C) : sum M N ⟶ N :=
  fun x j => Sum.casesOn (motive := fun x => ((sum M N).X x ⟶ N.X j)) x
    (fun _ => 0) (fun j' => (𝟙 N : Mat_.Hom N N) j' j)

/-- The first injection followed by the first projection is the identity. -/
theorem sumInl_sumFst (M N : Mat_ C) : sumInl M N ≫ sumFst M N = 𝟙 M := by
  ext i i'
  rw [comp_apply, Fintype.sum_sum_type]
  exact (congrArg₂ (· + ·) (sum_id_comp M i fun j => (𝟙 M : Mat_.Hom M M) j i')
    (Finset.sum_eq_zero fun a _ => zero_comp)).trans (add_zero _)

/-- The first injection followed by the second projection is zero. -/
theorem sumInl_sumSnd (M N : Mat_ C) : sumInl M N ≫ sumSnd M N = 0 := by
  ext i j
  rw [comp_apply, Fintype.sum_sum_type]
  exact (congrArg₂ (· + ·) (Finset.sum_eq_zero fun a _ => comp_zero)
    (Finset.sum_eq_zero fun a _ => zero_comp)).trans (add_zero 0)

/-- The second injection followed by the first projection is zero. -/
theorem sumInr_sumFst (M N : Mat_ C) : sumInr M N ≫ sumFst M N = 0 := by
  ext j i
  rw [comp_apply, Fintype.sum_sum_type]
  exact (congrArg₂ (· + ·) (Finset.sum_eq_zero fun a _ => zero_comp)
    (Finset.sum_eq_zero fun a _ => comp_zero)).trans (add_zero 0)

/-- The second injection followed by the second projection is the identity. -/
theorem sumInr_sumSnd (M N : Mat_ C) : sumInr M N ≫ sumSnd M N = 𝟙 N := by
  ext j j'
  rw [comp_apply, Fintype.sum_sum_type]
  exact (congrArg₂ (· + ·) (Finset.sum_eq_zero fun a _ => zero_comp)
    (sum_id_comp N j fun a => (𝟙 N : Mat_.Hom N N) a j')).trans (zero_add _)

/-- The two projections followed by the injections add up to the identity of the sum. -/
theorem sumFst_sumInl_add (M N : Mat_ C) :
    sumFst M N ≫ sumInl M N + sumSnd M N ≫ sumInr M N = 𝟙 (sum M N) := by
  ext x y
  rw [add_apply, comp_apply, comp_apply]
  rcases x with i | j <;> rcases y with i' | j'
  · exact (congrArg₂ (fun a b : M.X i ⟶ M.X i' => a + b)
      (sum_id_comp M i fun a => (𝟙 M : Mat_.Hom M M) a i')
      (Finset.sum_eq_zero fun a _ => zero_comp)).trans
        ((add_zero _).trans (id_sum_inl_inl M N i i').symm)
  · exact (congrArg₂ (· + ·) (Finset.sum_eq_zero fun a _ => comp_zero)
      (Finset.sum_eq_zero fun a _ => zero_comp)).trans
        ((add_zero 0).trans (id_apply_of_ne _ _ _ Sum.inl_ne_inr).symm)
  · exact (congrArg₂ (· + ·) (Finset.sum_eq_zero fun a _ => zero_comp)
      (Finset.sum_eq_zero fun a _ => comp_zero)).trans
        ((add_zero 0).trans (id_apply_of_ne _ _ _ Sum.inr_ne_inl).symm)
  · exact (congrArg₂ (fun a b : N.X j ⟶ N.X j' => a + b)
      (Finset.sum_eq_zero fun a _ => zero_comp)
      (sum_id_comp N j fun a => (𝟙 N : Mat_.Hom N N) a j')).trans
        ((zero_add _).trans (id_sum_inr_inr M N j j').symm)

/-- The formal direct sum of two families with its injections and projections. -/
noncomputable def sumBicone (M N : Mat_ C) : BinaryBicone M N where
  pt := sum M N
  fst := sumFst M N
  snd := sumSnd M N
  inl := sumInl M N
  inr := sumInr M N
  inl_fst := sumInl_sumFst M N
  inl_snd := sumInl_sumSnd M N
  inr_fst := sumInr_sumFst M N
  inr_snd := sumInr_sumSnd M N

end Mat_

namespace Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [G : Grading B]

namespace LocalMat

variable {a b : B}

/-- The first injection of a formal direct sum has degree zero. -/
theorem sumInl_mem (M N : Mat_ (a ⟶ b)) : Mat_.sumInl M N ∈ degMat M (Mat_.sum M N) 0 := by
  rintro i (i' | j)
  · exact id_apply_mem M i i'
  · exact zero_mem _

/-- The second injection of a formal direct sum has degree zero. -/
theorem sumInr_mem (M N : Mat_ (a ⟶ b)) : Mat_.sumInr M N ∈ degMat N (Mat_.sum M N) 0 := by
  rintro j (i | j')
  · exact zero_mem _
  · exact id_apply_mem N j j'

/-- The first projection of a formal direct sum has degree zero. -/
theorem sumFst_mem (M N : Mat_ (a ⟶ b)) : Mat_.sumFst M N ∈ degMat (Mat_.sum M N) M 0 := by
  rintro (i' | j) i
  · exact id_apply_mem M i' i
  · exact zero_mem _

/-- The second projection of a formal direct sum has degree zero. -/
theorem sumSnd_mem (M N : Mat_ (a ⟶ b)) : Mat_.sumSnd M N ∈ degMat (Mat_.sum M N) N 0 := by
  rintro (i | j') j
  · exact zero_mem _
  · exact id_apply_mem N j' j

/-- The additive completion of a graded bicategory is graded additive: its categories of
1-morphisms have a zero object, the empty formal direct sum, and direct sums, the formal ones,
whose injections and projections have degree zero. -/
theorem isAdditive : (grading (B := B)).IsAdditive where
  hasZeroObject a b := hasZeroObject_of_hasFiniteBiproducts (a ⟶ b)
  exists_bicone M N :=
    ⟨Mat_.sumBicone M N, ⟨isBinaryBilimitOfTotal _ (Mat_.sumFst_sumInl_add M N)⟩,
      ⟨0, sumInl_mem M N⟩, ⟨0, sumInr_mem M N⟩, ⟨0, sumFst_mem M N⟩, ⟨0, sumSnd_mem M N⟩⟩

/-- The additive completion of a graded bicategory admits translation when the bicategory
does: a formal direct sum is translated summand by summand. -/
theorem exists_translation
    (h : ∀ {a b : B} (f : a ⟶ b) (m : ℤ), ∃ (g : a ⟶ b) (e : f ≅ g), e.hom ∈ G.deg f g m)
    {a b : LocalMatObj B} (M : a ⟶ b) (m : ℤ) :
    ∃ (N : a ⟶ b) (e : M ≅ N), e.hom ∈ (grading (B := B)).deg M N m := by
  classical
  choose g e he using fun i => h (M.X i) m
  refine ⟨(⟨M.ι, g⟩ : Mat_ (as a ⟶ as b)),
    ⟨fun i j => (𝟙 M : Mat_.Hom M M) i j ≫ (e j).hom,
      fun i j => (e i).inv ≫ (𝟙 M : Mat_.Hom M M) i j, ?_, ?_⟩, ?_⟩
  · funext i k
    refine (Mat_.comp_apply _ _ i k).trans ?_
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact Mat_.sum_id_comp M i fun j => (𝟙 M : Mat_.Hom M M) j k
  · funext i k
    refine (Mat_.comp_apply _ _ i k).trans ?_
    have h1 : ∀ j, ((e i).inv ≫ (𝟙 M : Mat_.Hom M M) i j) ≫ (𝟙 M : Mat_.Hom M M) j k ≫ (e k).hom =
        (e i).inv ≫ ((𝟙 M : Mat_.Hom M M) i j ≫ (𝟙 M : Mat_.Hom M M) j k) ≫ (e k).hom := by
      intro j
      simp only [Category.assoc]
    simp only [h1, ← Preadditive.comp_sum, ← Preadditive.sum_comp]
    rw [Mat_.sum_id_comp M i fun j => (𝟙 M : Mat_.Hom M M) j k]
    by_cases hik : i = k
    · subst hik
      calc (e i).inv ≫ (𝟙 M : Mat_.Hom M M) i i ≫ (e i).hom
          = (e i).inv ≫ 𝟙 (M.X i) ≫ (e i).hom := by rw [Mat_.id_apply_self]
        _ = 𝟙 (g i) := by rw [Category.id_comp, Iso.inv_hom_id]
        _ = _ := (Mat_.id_apply_self _ i).symm
    · calc (e i).inv ≫ (𝟙 M : Mat_.Hom M M) i k ≫ (e k).hom
          = (e i).inv ≫ 0 ≫ (e k).hom := by rw [Mat_.id_apply_of_ne M i k hik]
        _ = 0 := by rw [zero_comp, comp_zero]
        _ = _ := (Mat_.id_apply_of_ne _ i k hik).symm
  · intro i j
    exact Grading.mem_of_eq (zero_add m) (G.comp_mem (id_apply_mem M i j) (he j))

/-- The formal direct sums of the shifted 1-morphisms of a graded bicategory form a graded
additive bicategory with translation: the additive completion of the translation closure, in
which the translate of a formal direct sum of the `f{t}` by `m` is that of the `f{t + m}`. -/
theorem isAdditiveWithTranslation_translated :
    (grading (G := Translated.grading (B := B))).IsAdditiveWithTranslation where
  toIsAdditive := isAdditive (G := Translated.grading (B := B))
  exists_translation M m :=
    exists_translation (G := Translated.grading (B := B))
      (fun f m => ⟨(f.1, f.2 + m), Translated.shiftIso f.1 f.2 (f.2 + m),
        Grading.mem_of_eq (show (0 : ℤ) = m + f.2 - (f.2 + m) by ring) (G.id_mem f.1)⟩) M m

end LocalMat

namespace DegreeZero

/-- In the part of degree zero of the additive completion of a graded bicategory, the formal
direct sum of two 1-morphisms with its injections and projections, which have degree zero. -/
noncomputable def localMat_sumBicone {a b : DegreeZero (LocalMat.grading (B := B))}
    (M N : a ⟶ b) : BinaryBicone M N where
  pt := Hom.mk (Mat_.sum M.hom N.hom)
  fst := ⟨Mat_.sumFst M.hom N.hom, LocalMat.sumFst_mem M.hom N.hom⟩
  snd := ⟨Mat_.sumSnd M.hom N.hom, LocalMat.sumSnd_mem M.hom N.hom⟩
  inl := ⟨Mat_.sumInl M.hom N.hom, LocalMat.sumInl_mem M.hom N.hom⟩
  inr := ⟨Mat_.sumInr M.hom N.hom, LocalMat.sumInr_mem M.hom N.hom⟩
  inl_fst := Subtype.ext (Mat_.sumInl_sumFst M.hom N.hom)
  inl_snd := Subtype.ext (Mat_.sumInl_sumSnd M.hom N.hom)
  inr_fst := Subtype.ext (Mat_.sumInr_sumFst M.hom N.hom)
  inr_snd := Subtype.ext (Mat_.sumInr_sumSnd M.hom N.hom)

/-- In the part of degree zero of the additive completion of a graded bicategory, the formal
direct sum of two 1-morphisms is their direct sum. -/
noncomputable def localMat_sumBiconeIsBilimit {a b : DegreeZero (LocalMat.grading (B := B))}
    (M N : a ⟶ b) : (localMat_sumBicone M N).IsBilimit :=
  isBinaryBilimitOfTotal _ (Subtype.ext (Mat_.sumFst_sumInl_add M.hom N.hom))

/-- In the part of degree zero of the additive completion of a graded bicategory, the empty
formal direct sum is a zero object of each category of 1-morphisms. -/
theorem localMat_isZero_empty (a b : DegreeZero (LocalMat.grading (B := B))) :
    IsZero (C := a ⟶ b)
      (Hom.mk (⟨PEmpty, PEmpty.elim⟩ : Mat_ (LocalMat.as a.as ⟶ LocalMat.as b.as))) :=
  (IsZero.iff_id_eq_zero _).2 (Subtype.ext (funext fun i => i.elim))

/-- The categories of 1-morphisms of the part of degree zero of the additive completion of a
graded bicategory have finite direct sums. -/
theorem localMat_hasFiniteBiproducts (a b : DegreeZero (LocalMat.grading (B := B))) :
    HasFiniteBiproducts (a ⟶ b) := by
  have : HasZeroObject (a ⟶ b) := ⟨⟨_, localMat_isZero_empty a b⟩⟩
  have : HasBinaryBiproducts (a ⟶ b) :=
    ⟨fun M N => ⟨⟨⟨localMat_sumBicone M N, localMat_sumBiconeIsBilimit M N⟩⟩⟩⟩
  have : HasFiniteProducts (a ⟶ b) := hasFiniteProducts_of_has_binary_and_terminal
  exact HasFiniteBiproducts.of_hasFiniteProducts

end DegreeZero

end Bicategory

end CategoryTheory
