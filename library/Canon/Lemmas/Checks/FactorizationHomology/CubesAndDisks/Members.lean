/-
Endomorphisms of the members of a family.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveCells

/-!
# Endomorphisms of the members of a family

A morphism of families can be composed with endomorphisms of the members of its source or target.
The morphisms that it uses are continuous functions of it.

## Main definitions and results

* `Checks.CubesAndDisks.onMembers`: endomorphisms of all members of a family.
* `Checks.CubesAndDisks.memberValue`: a function of the morphism used for a member.
-/

universe u

open CategoryTheory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace Checks.CubesAndDisks

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}
  {X Y : Fam U hC}

/-- An endomorphism of every member of a family. -/
def onMembers (f : ∀ i, X.2 i ⟶ X.2 i) (hf : ∀ i, Function.Injective (U.map (f i))) : X ⟶ X :=
  Fam.Hom.ofIndexed id f hf fun _ _ h _ _ => Fam.sigma_mk_ne_of_fst h.ne _ _

/-- The endomorphism of the family depends continuously on those of the members. -/
theorem continuous_onMembers {T : Type*} [TopologicalSpace T] {f : T → ∀ i, X.2 i ⟶ X.2 i}
    (hf : ∀ t i, Function.Injective (U.map (f t i))) (h : ∀ i, Continuous fun t => f t i) :
    Continuous fun t => onMembers (f t) (hf t) :=
  Fam.Hom.continuous_ofIndexed _ _ _ _ h

/-- Identities of the members give the identity of the family. -/
theorem onMembers_id {f : ∀ i, X.2 i ⟶ X.2 i} (hf) (h : ∀ i, f i = 𝟙 _) :
    onMembers f hf = 𝟙 X := by
  obtain rfl : f = fun _ => 𝟙 _ := funext h
  rfl

/-- The morphisms of a composite with endomorphisms of the members of the source. -/
theorem onMembers_comp_apply_inr {f : ∀ i, X.2 i ⟶ X.2 i} {hf} {F : X ⟶ Y} {i : Fin X.1}
    {j : Fin Y.1} {h : X.2 i ⟶ Y.2 j} (hi : (onMembers f hf ≫ F).1 i = Sum.inr ⟨j, h⟩) :
    ∃ g, F.1 i = Sum.inr ⟨j, g⟩ ∧ f i ≫ g = h := by
  obtain ⟨i', d, g, hd, hg, rfl⟩ := (Fam.compComponent_eq_inr_iff (X := X) (Y := X)
    (Sum.inr ⟨i, f i⟩) F.1 j h).1 hi
  obtain ⟨rfl, hd'⟩ := Sigma.mk.inj (Sum.inr.inj hd)
  exact ⟨g, hg, congrArg (· ≫ g) (eq_of_heq hd')⟩

/-- The index of the member into which a member is sent. -/
theorem index_eq_some_iff {F : X ⟶ Y} {i : Fin X.1} {j : Fin Y.1} :
    Fam.Hom.index F i = some j ↔ ∃ f, F.1 i = Sum.inr ⟨j, f⟩ := by
  change Sum.elim (fun _ => none) (fun p => some p.1) (F.1 i) = some j ↔ _
  rcases F.1 i with c | ⟨j', f⟩
  · simp
  · constructor
    · intro h
      obtain rfl : j' = j := Option.some.inj h
      exact ⟨f, rfl⟩
    · rintro ⟨g, hg⟩
      exact congrArg some (Sigma.mk.inj (Sum.inr.inj hg)).1

/-- The morphisms of a composite with endomorphisms of the members of the target. -/
theorem comp_onMembers_apply_inr {f : ∀ j, Y.2 j ⟶ Y.2 j} {hf} {F : X ⟶ Y} {i : Fin X.1}
    {j : Fin Y.1} {h : X.2 i ⟶ Y.2 j} (hi : (F ≫ onMembers f hf).1 i = Sum.inr ⟨j, h⟩) :
    ∃ g, F.1 i = Sum.inr ⟨j, g⟩ ∧ g ≫ f j = h := by
  obtain ⟨j', g, d, hg, hd, rfl⟩ := (Fam.compComponent_eq_inr_iff (X := X) (Y := Y)
    (F.1 i) (onMembers f hf).1 j h).1 hi
  obtain ⟨rfl, hd'⟩ := Sigma.mk.inj (Sum.inr.inj hd)
  exact ⟨g, hg, congrArg (g ≫ ·) (eq_of_heq hd')⟩

/-- A function of the morphism that a morphism of families uses for a member, with a given value for
a discarded member. -/
def memberValue {T : Type*} (t : T) (i : Fin X.1) (φ : ∀ j, (X.2 i ⟶ Y.2 j) → T) (F : X ⟶ Y) : T :=
  Sum.elim (fun _ => t) (fun p => φ p.1 p.2) (F.1 i)

/-- A continuous function of the morphism used for a member is a continuous function of the morphism
of families. -/
theorem continuous_memberValue {T : Type*} [TopologicalSpace T] (t : T) (i : Fin X.1)
    {φ : ∀ j, (X.2 i ⟶ Y.2 j) → T} (h : ∀ j, Continuous (φ j)) : Continuous (memberValue t i φ) :=
  (Continuous.sumElim continuous_const (continuous_sigma h)).comp
    ((continuous_apply i).comp continuous_subtype_val)

/-- The value for a member that is kept. -/
theorem memberValue_eq {T : Type*} (t : T) {i : Fin X.1} (φ : ∀ j, (X.2 i ⟶ Y.2 j) → T) {F : X ⟶ Y}
    {j : Fin Y.1} {f : X.2 i ⟶ Y.2 j} (h : F.1 i = Sum.inr ⟨j, f⟩) :
    memberValue t i φ F = φ j f := by
  rw [memberValue, h]
  rfl

/-- The value for a member that is discarded. -/
theorem memberValue_of_inl {T : Type*} (t : T) {i : Fin X.1} (φ : ∀ j, (X.2 i ⟶ Y.2 j) → T)
    {F : X ⟶ Y} {u : PUnit} (h : F.1 i = Sum.inl u) : memberValue t i φ F = t := by
  rw [memberValue, h]
  rfl

end Checks.CubesAndDisks
