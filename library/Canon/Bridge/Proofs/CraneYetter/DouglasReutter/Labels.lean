import Canon.Bridge.Proofs.CraneYetter.DouglasReutter.Transfer
import Canon.CategoryTheory.Bicategory.Semistrict.Prefusion
import Canon.DouglasReutter.State

/-!
# The states of a delooping as labellings of the triangles

In a prefusion 2-category with one object whose 1-endomorphisms are equivalent to a category `C`,
a simplicial skeleton chooses one 1-morphism for each class of simple objects of `C`.  So the
states of a complex with values in the skeleton are the labellings of its triangles with these
classes.

## Main results

* `DouglasReutter.Delooping.exists_labels`: the 1-morphisms of the classes and the bijection.
-/

universe w' w v u v₁ u₁ i u₂

namespace DouglasReutter.Delooping

open CategoryTheory Bicategory SemistrictMonoidal MonoidalOpposite PreAbstractSimplicialComplex

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [Subsingleton B]
  {M : SemistrictMonoidal B}

/-- Every 1-endomorphism of the unit object is a 1-morphism between any two objects. -/
theorem exists_heq_of_endUnit (A X : B) (Y : EndUnit M) :
    ∃ f : A ⟶ X, HEq f (Y.unmop : M.tensorUnit ⟶ M.tensorUnit) := by
  obtain rfl := Subsingleton.elim A M.tensorUnit
  obtain rfl := Subsingleton.elim X M.tensorUnit
  exact ⟨Y.unmop, HEq.rfl⟩

/-- Isomorphisms of 1-morphisms are those of the 1-endomorphisms that they agree with. -/
theorem nonempty_iso_iff {A X : B} {f g : A ⟶ X} {Y Z : EndUnit M}
    (hf : HEq f (Y.unmop : M.tensorUnit ⟶ M.tensorUnit))
    (hg : HEq g (Z.unmop : M.tensorUnit ⟶ M.tensorUnit)) :
    Nonempty (f ≅ g) ↔ Nonempty (Y ≅ Z) := by
  obtain rfl := Subsingleton.elim A M.tensorUnit
  obtain rfl := Subsingleton.elim X M.tensorUnit
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact ⟨fun ⟨i⟩ => ⟨i.mop⟩, fun ⟨i⟩ => ⟨i.unmop⟩⟩

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] (h : M.IsPrefusion k) (Ω : Skeleton M)
  {C : Type u₁} [Category.{v₁} C] [Preadditive C] (F : C ⥤ EndUnit M) [F.IsEquivalence]
  {ι : Type i} {J : ι → C}

include h in
/-- The skeleton chooses a 1-morphism isomorphic to the image of each member of a family of
representatives of the simple objects, and the states with values in the skeleton are the
labellings of the triangles with the members. -/
theorem exists_labels (hs : ∀ a, Simple (J a)) (hinj : ∀ a b, Nonempty (J a ≅ J b) → a = b)
    (hsurj : ∀ W : C, Simple W → ∃ a, Nonempty (W ≅ J a)) {V : Type u₂} [LinearOrder V]
    (K : PreAbstractSimplicialComplex V) :
    ∃ (Y : ι → EndUnit M) (Φ : (K.OrdTriangle → ι) → {Γ : State M K // Γ.IsIn Ω}),
      (∀ a, Nonempty (F.obj (J a) ≅ Y a)) ∧ Function.Bijective Φ ∧
        ∀ f t, HEq ((Φ f).1.hom t) ((Y (f t)).unmop : M.tensorUnit ⟶ M.tensorUnit) := by
  have hI : M.tensorUnit ∈ Ω.obj := by
    obtain ⟨A, ⟨hA, -⟩, -⟩ := Ω.existsUnique_obj M.tensorUnit h.isSimple_tensorUnit
    exact Subsingleton.elim A M.tensorUnit ▸ hA
  choose f₀ hf₀ using fun a =>
    exists_heq_of_endUnit (M.tensorObj M.tensorUnit M.tensorUnit) M.tensorUnit (F.obj (J a))
  have hu := fun a => Ω.existsUnique_hom (f₀ a) hI hI hI
    ((simple_iff_simple_of_iso F (Iso.refl (F.obj (J a))) (hf₀ a)).2 (hs a))
  choose g hg using fun a => (hu a).exists
  choose Y hY using fun a => exists_heq_unmop (M := M) (g a)
  have hi : ∀ a, Nonempty (F.obj (J a) ≅ Y a) := fun a =>
    (nonempty_iso_iff (hf₀ a) (hY a)).1 (hg a).2
  have key : ∀ {A X Z : B} (f : M.tensorObj A X ⟶ Z), f ∈ Ω.hom A X Z → ∃ a, HEq f (g a) := by
    intro A X Z f hf
    obtain rfl := Subsingleton.elim A M.tensorUnit
    obtain rfl := Subsingleton.elim X M.tensorUnit
    obtain rfl := Subsingleton.elim Z M.tensorUnit
    obtain ⟨W, U, hU, ⟨e⟩⟩ := exists_iso_obj F f
    obtain ⟨a, ⟨j⟩⟩ := hsurj W ((simple_iff_simple_of_iso F e hU).1 (Ω.simple_of_mem hf))
    exact ⟨a, heq_of_eq ((hu a).unique
      ⟨hf, (nonempty_iso_iff (hf₀ a) hU).2 ⟨(F.mapIso j).symm ≪≫ e⟩⟩ (hg a))⟩
  refine ⟨Y, fun f => ⟨⟨fun _ => M.tensorUnit, fun t => g (f t), fun _ => h.isSimple_tensorUnit,
      fun t => Ω.simple_of_mem (hg (f t)).1⟩, fun _ => hI, fun t => (hg (f t)).1⟩, hi,
    ⟨fun f f' hff => funext fun t => ?_, ?_⟩, fun f t => hY (f t)⟩
  · have hh := congr_arg_heq (fun Γ : {Γ : State M K // Γ.IsIn Ω} => Γ.1.hom t) hff
    have hYY : Y (f t) = Y (f' t) :=
      congrArg mop (eq_of_heq ((hY (f t)).symm.trans (hh.trans (hY (f' t)))))
    exact hinj _ _ ⟨F.preimageIso ((hi (f t)).some ≪≫ eqToIso hYY ≪≫ (hi (f' t)).some.symm)⟩
  · rintro ⟨⟨obj, hom, h₁, h₂⟩, hobj, hhom⟩
    obtain rfl : obj = fun _ => M.tensorUnit := funext fun _ => Subsingleton.elim _ _
    choose a ha using fun t => key (hom t) (hhom t)
    obtain rfl : hom = fun t => g (a t) := funext fun t => eq_of_heq (ha t)
    exact ⟨a, rfl⟩

end DouglasReutter.Delooping
