import Canon.Lemmas.TensorCat.Shimizu.DeligneSimples
import Canon.Lemmas.TensorCat.SimpleClass

/-!
# Pairs of simple objects in a Deligne tensor product

In a Deligne tensor product of finite linear abelian categories over an algebraically closed field
two objects `T (X, Y)` with simple factors are isomorphic exactly when the factors are.
-/

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v

namespace Export

variable {k : Type w} [Field k] [IsAlgClosed k]
  {M : Type (v + 1)} [Category.{v} M] [Preadditive M] [Linear k M] [IsFiniteAbelian k M]
  {N : Type (v + 1)} [Category.{v} N] [Preadditive N] [Linear k N] [IsFiniteAbelian k N]
  {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P]

omit [IsAlgClosed k] in
/-- In a finite linear abelian category a nonzero morphism between simple objects is invertible. -/
theorem nonempty_iso_of_simple_hom_ne_zero {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [IsFiniteAbelian k C] {X Y : C} [Simple X] [Simple Y] {f : X ⟶ Y} (hf : f ≠ 0) :
    Nonempty (X ≅ Y) := by
  obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst ha
  have := isIso_of_hom_simple hf
  exact ⟨asIso f⟩

/-- Objects of pairs of simple objects are isomorphic exactly when the factors are. -/
theorem nonempty_obj_iso_iff {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T)
    {X X' : M} {Y Y' : N} [Simple X] [Simple X'] [Simple Y] [Simple Y'] :
    Nonempty ((T.obj X).obj Y ≅ (T.obj X').obj Y') ↔ Nonempty (X ≅ X') ∧ Nonempty (Y ≅ Y') := by
  constructor
  · rintro ⟨i⟩
    obtain ⟨e, -⟩ := hT.exists_linearEquiv_hom X X' Y Y'
    have := hT.simple_obj_obj X Y
    have hi : i.hom ≠ 0 := fun h => id_nonzero ((T.obj X).obj Y)
      (by rw [← i.hom_inv_id, h, zero_comp])
    have ht : e.symm i.hom ≠ 0 := fun h => hi (e.symm.map_eq_zero_iff.1 h)
    refine ⟨?_, ?_⟩
    · by_cases h : ∀ f : X ⟶ X', f = 0
      · refine absurd ?_ ht
        induction e.symm i.hom using TensorProduct.induction_on with
        | zero => rfl
        | tmul f g => rw [h f, TensorProduct.zero_tmul]
        | add a b ha hb => rw [ha, hb, add_zero]
      · obtain ⟨f, hf⟩ := not_forall.1 h
        exact nonempty_iso_of_simple_hom_ne_zero (k := k) hf
    · by_cases h : ∀ g : Y ⟶ Y', g = 0
      · refine absurd ?_ ht
        induction e.symm i.hom using TensorProduct.induction_on with
        | zero => rfl
        | tmul f g => rw [h g, TensorProduct.tmul_zero]
        | add a b ha hb => rw [ha, hb, add_zero]
      · obtain ⟨g, hg⟩ := not_forall.1 h
        exact nonempty_iso_of_simple_hom_ne_zero (k := k) hg
  · rintro ⟨⟨a⟩, ⟨b⟩⟩
    exact ⟨(T.mapIso a).app Y ≪≫ (T.obj X').mapIso b⟩

/-- The classes of simple objects of a Deligne tensor product are the pairs of classes of simple
objects of the factors, by the universal functor of two variables. -/
theorem exists_equiv_simpleClass_prod {T : M ⥤ N ⥤ P} (hT : IsDeligneTensorProduct k T) :
    ∃ e : SimpleClass M × SimpleClass N ≃ SimpleClass P,
      ∀ (X : M) (Y : N) [Simple X] [Simple Y], ∃ _ : Simple ((T.obj X).obj Y),
        e (SimpleClass.mk X, SimpleClass.mk Y) = SimpleClass.mk ((T.obj X).obj Y) := by
  let φ : SimpleClass M × SimpleClass N → SimpleClass P := fun p =>
    @SimpleClass.mk P _ _ ((T.obj p.1.out).obj p.2.out) (hT.simple_obj_obj _ _)
  refine ⟨Equiv.ofBijective φ ⟨fun p q h => ?_, fun a => ?_⟩, fun X Y _ _ => ?_⟩
  · have := hT.simple_obj_obj p.1.out p.2.out
    have := hT.simple_obj_obj q.1.out q.2.out
    obtain ⟨h₁, h₂⟩ := (nonempty_obj_iso_iff hT).1 ((SimpleClass.mk_eq_mk_iff _ _).1 h)
    exact Prod.ext (SimpleClass.eq_of_nonempty_out_iso h₁) (SimpleClass.eq_of_nonempty_out_iso h₂)
  · obtain ⟨S, S', hS, hS', ⟨i⟩⟩ := hT.exists_simple_iso a.out
    obtain ⟨u⟩ := SimpleClass.nonempty_out_mk_iso S
    obtain ⟨v⟩ := SimpleClass.nonempty_out_mk_iso S'
    obtain ⟨j⟩ := (nonempty_obj_iso_iff hT).2 ⟨⟨u⟩, ⟨v⟩⟩
    refine ⟨(SimpleClass.mk S, SimpleClass.mk S'), ?_⟩
    have := hT.simple_obj_obj (SimpleClass.mk S).out (SimpleClass.mk S').out
    exact ((SimpleClass.mk_eq_mk_iff _ _).2 ⟨j ≪≫ i⟩).trans (SimpleClass.mk_out a)
  · have := hT.simple_obj_obj (SimpleClass.mk X).out (SimpleClass.mk Y).out
    have hXY := hT.simple_obj_obj X Y
    refine ⟨hXY, ?_⟩
    exact (SimpleClass.mk_eq_mk_iff _ _).2
      ((nonempty_obj_iso_iff hT).2
        ⟨SimpleClass.nonempty_out_mk_iso X, SimpleClass.nonempty_out_mk_iso Y⟩)

end Export
