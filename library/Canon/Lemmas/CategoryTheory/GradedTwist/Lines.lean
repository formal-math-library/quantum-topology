import Canon.Lemmas.CategoryTheory.GradedModuleObject

/-!
# Lines among graded vector spaces

A graded vector space that is a line in one degree and zero in the others is determined by its
degree, its endomorphisms are the scalars, and the degrees of two such spaces add in their tensor
product.

## Main statements

* `CategoryTheory.GradedTwist.IsLineAt.tensor`: the tensor product of two lines is a line.
* `CategoryTheory.GradedTwist.IsLineAt.exists_smul`: the endomorphisms of a line are the scalars.
-/

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.GradedTwist

variable {k I : Type} [Field k]

/-- A graded space that is a line in the degree `a` and zero in the other degrees. -/
structure IsLineAt (P : GradedObject I (ModuleCat.{0} k)) (a : I) : Prop where
  isZero : ∀ n ≠ a, IsZero (P n)
  nonempty_iso : Nonempty (P a ≅ 𝟙_ (ModuleCat.{0} k))

variable {P Q : GradedObject I (ModuleCat.{0} k)} {a b : I}

/-- A space isomorphic to a line of degree `a` is one. -/
theorem IsLineAt.of_iso (h : IsLineAt P a) (e : P ≅ Q) : IsLineAt Q a :=
  ⟨fun n hn => (h.isZero n hn).of_iso ((GradedObject.eval n).mapIso e.symm),
    h.nonempty_iso.map fun i => (GradedObject.eval a).mapIso e.symm ≪≫ i⟩

/-- The ground field in the degree `a` is a line. -/
theorem isLineAt_single [DecidableEq I] (a : I) :
    IsLineAt ((GradedObject.single a).obj (𝟙_ (ModuleCat.{0} k))) a :=
  ⟨fun n hn => (GradedObject.isInitialSingleObjApply a _ n hn).isZero,
    ⟨GradedObject.singleObjApplyIso a _⟩⟩

/-- Two lines of the same degree are isomorphic. -/
theorem IsLineAt.iso (hP : IsLineAt P a) (hQ : IsLineAt Q a) : Nonempty (P ≅ Q) := by
  classical
  obtain ⟨e⟩ := hP.nonempty_iso
  obtain ⟨e'⟩ := hQ.nonempty_iso
  exact ⟨GradedObject.isoMk _ _ fun n =>
    if h : n = a then eqToIso (by rw [h]) ≪≫ e ≪≫ e'.symm ≪≫ eqToIso (by rw [h])
    else (hP.isZero n h).iso (hQ.isZero n h)⟩

/-- A tensor product of two vector spaces one of which is zero is zero. -/
theorem isZero_tensor_of_or {V W : ModuleCat.{0} k} (h : IsZero V ∨ IsZero W) :
    IsZero (V ⊗ W) := by
  rw [IsZero.iff_id_eq_zero]
  rcases h with h | h
  · rw [← id_whiskerRight, h.eq_of_src (𝟙 V) 0, MonoidalPreadditive.zero_whiskerRight]
  · rw [← whiskerLeft_id, h.eq_of_src (𝟙 W) 0, MonoidalPreadditive.whiskerLeft_zero]

/-- **The tensor product of two lines is a line, in the sum of their degrees.** -/
theorem IsLineAt.tensor [AddCommMonoid I] [DecidableEq I] (hP : IsLineAt P a)
    (hQ : IsLineAt Q b) : IsLineAt (P ⊗ Q) (a + b) := by
  have h0 : ∀ i j, ¬ (i = a ∧ j = b) → IsZero (P i ⊗ Q j) := fun i j h =>
    isZero_tensor_of_or (by
      by_cases hi : i = a
      · exact Or.inr (hQ.isZero j fun hj => h ⟨hi, hj⟩)
      · exact Or.inl (hP.isZero i hi))
  constructor
  · intro n hn
    rw [IsZero.iff_id_eq_zero]
    refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j hij => (h0 i j ?_).eq_of_src _ _
    rintro ⟨rfl, rfl⟩
    exact hn hij.symm
  · obtain ⟨e⟩ := hP.nonempty_iso
    obtain ⟨e'⟩ := hQ.nonempty_iso
    refine ⟨Iso.trans
      { hom := GradedObject.Monoidal.tensorObjDesc fun i j _ =>
          if h : i = a ∧ j = b then eqToHom (by rw [h.1, h.2]) else 0
        inv := GradedObject.Monoidal.ιTensorObj P Q a b (a + b) rfl
        hom_inv_id := ?_
        inv_hom_id := ?_ } ((e ⊗ᵢ e') ≪≫ λ_ _)⟩
    · refine GradedObject.Monoidal.tensorObj_ext _ _ fun i j hij => ?_
      by_cases h : i = a ∧ j = b
      · obtain ⟨rfl, rfl⟩ := h
        rw [GradedObject.Monoidal.ι_tensorObjDesc_assoc, dif_pos ⟨rfl, rfl⟩, eqToHom_refl,
          Category.id_comp]
        exact (Category.comp_id _).symm
      · exact (h0 i j h).eq_of_src _ _
    · rw [GradedObject.Monoidal.ι_tensorObjDesc, dif_pos ⟨rfl, rfl⟩, eqToHom_refl]

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive
  PrTensorLemmas.gradedObjectLinear

/-- The endomorphisms of a line are the scalars. -/
theorem IsLineAt.exists_smul (hP : IsLineAt P a) (f : P ⟶ P) : ∃ s : k, f = s • 𝟙 P := by
  obtain ⟨e⟩ := hP.nonempty_iso
  obtain ⟨s, hs⟩ : ∃ s : k, e.inv ≫ f a ≫ e.hom = s • 𝟙 (𝟙_ (ModuleCat.{0} k)) :=
    ⟨(e.inv ≫ f a ≫ e.hom).hom (1 : k), ModuleCat.hom_ext (LinearMap.ext_ring
      (mul_one ((e.inv ≫ f a ≫ e.hom).hom (1 : k))).symm)⟩
  refine ⟨s, funext fun n => ?_⟩
  by_cases h : n = a
  · subst h
    change f n = s • 𝟙 (P n)
    simpa using congrArg (fun g => e.hom ≫ g ≫ e.inv) hs
  · exact (hP.isZero n h).eq_of_src _ _

/-- A line is not zero. -/
theorem IsLineAt.id_ne_zero (hP : IsLineAt P a) : 𝟙 P ≠ 0 := by
  intro h
  obtain ⟨e⟩ := hP.nonempty_iso
  have h1 : IsZero (P a) := (IsZero.iff_id_eq_zero _).2 (congrFun h a)
  have h2 : Subsingleton k := ModuleCat.isZero_iff_subsingleton.mp (h1.of_iso e.symm)
  exact zero_ne_one (Subsingleton.elim (0 : k) 1)

end CategoryTheory.GradedTwist
