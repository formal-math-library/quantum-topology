/-
The morphisms of families of basic intervals that only enlarge the intervals.
-/
import Canon.FactorizationHomology.IntervalAlgebra.ModulePairs
import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic

/-!
# Isotopies of families of basic intervals

An isotopy is a morphism of families of basic intervals that goes to an identity in the category of
operators of `AssocRL`: it keeps the numbering and the colours and enlarges every interval.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.forgetColours`: from the operators of `AssocRL` to the associative
  ones.
* `ComparisonTheorems.IntervalAlgebra.isotopies`: the isotopies.
-/

universe u w

open CategoryTheory Set
open FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra

open AssocRL

/-- The functor from the category of operators of `AssocRL` to that of the associative operad that
forgets the colours. -/
def forgetColours : Operators.{w} ⥤ Assoc where
  obj X := X.card
  map f := ⟨FinPointed.ofPartial (Operators.Hom.map f), Operators.Hom.fibre f,
    Operators.Hom.nodup_fibre f, fun _ _ => Operators.Hom.mem_fibre f⟩
  map_id X := Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
    cases o <;> rfl))) rfl
  map_comp f g := Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => by
    cases o <;> rfl))) rfl

/-- Morphisms between objects with the same colours are equal when their maps and orders are. -/
theorem hom_heq {m n : ℕ} {σ σ' : Fin m → Colour} {ρ ρ' : Fin n → Colour} (hσ : σ = σ')
    (hρ : ρ = ρ') {f : Operators.of.{w} σ ⟶ .of ρ} {g : Operators.of.{w} σ' ⟶ .of ρ'}
    (h : Operators.Hom.map f = Operators.Hom.map g)
    (h' : Operators.Hom.fibre f = Operators.Hom.fibre g) : HEq f g := by
  subst hσ hρ
  exact heq_of_eq (Operators.Hom.ext h h')

/-- A morphism between objects with the same colours. -/
def recolour {k l : ℕ} {σ σ' : Fin k → Colour} {ρ ρ' : Fin l → Colour} (hσ : σ' = σ) (hρ : ρ' = ρ)
    (f : Operators.Hom.{w} (.of σ) (.of ρ)) : Operators.Hom.{w} (.of σ') (.of ρ') :=
  ⟨f.1, by
    subst hσ hρ
    exact f.2⟩

/-- Replacing the colours by equal ones does not change a morphism as a one-simplex. -/
theorem mk₁_recolour {k l : ℕ} {σ σ' : Fin k → Colour} {ρ ρ' : Fin l → Colour} (hσ : σ' = σ)
    (hρ : ρ' = ρ) (f : Operators.of.{w} σ ⟶ .of ρ) :
    ComposableArrows.mk₁ (show Operators.of.{w} σ' ⟶ .of ρ' from recolour hσ hρ f) =
      ComposableArrows.mk₁ f := by
  subst hσ hρ
  rfl

/-- A morphism that keeps the numbering has one-element fibres. -/
theorem fibre_eq_of_map_eq_some {n : ℕ} {σ σ' : Fin n → Colour}
    {f : Operators.of.{w} σ ⟶ .of σ'} (h : Operators.Hom.map f = some) :
    Operators.Hom.fibre f = fun j => [j] := by
  refine funext fun j => ?_
  have hj : ∀ i, i ∈ Operators.Hom.fibre f j ↔ i = j := fun i =>
    (Operators.Hom.mem_fibre f).trans (by rw [h]; exact Option.some_inj)
  exact List.perm_singleton.1 ((List.perm_ext_iff_of_nodup (Operators.Hom.nodup_fibre f j)
    (List.nodup_singleton j)).2 fun i => (hj i).trans List.mem_singleton.symm)

/-- A morphism is an identity when it keeps the numbering and the colours. -/
theorem exists_eq_eqToHom_iff {n : ℕ} {σ σ' : Fin n → Colour} {f : Operators.of.{w} σ ⟶ .of σ'} :
    (∃ e, f = eqToHom e) ↔ σ = σ' ∧ Operators.Hom.map f = some := by
  constructor
  · rintro ⟨e, rfl⟩
    obtain rfl : σ = σ' := eq_of_heq (Sigma.mk.inj (ULift.up_injective e)).2
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, Operators.Hom.ext h (fibre_eq_of_map_eq_some h)⟩

/-- The *isotopies* of families of basic intervals: the morphisms that keep the numbering and the
colours. -/
def isotopies (J : Set ℝ) : MorphismProperty (IntervalFam.{u} J) :=
  fun X Y f => ∃ e : X.colours = Y.colours, f.1 = eqToHom e

variable {J : Set ℝ}

/-- The family with given members. -/
abbrev IntervalFam.of {k : ℕ} (I : Fin k → {I : Set ℝ // IsBasic J I}) : IntervalFam.{u} J :=
  ULift.up ⟨k, I⟩

/-- The isotopy that enlarges every interval of a family. -/
def isotopy {k : ℕ} {I I' : Fin k → {I : Set ℝ // IsBasic J I}}
    (hc : ∀ a, IntervalFam.colour J (I a).1 = IntervalFam.colour J (I' a).1)
    (h : ∀ a, (I a).1 ⊆ (I' a).1) : IntervalFam.of.{u} I ⟶ .of I' :=
  ⟨eqToHom (congrArg Operators.of (funext hc)), fun i j hij => by
    rw [(exists_eq_eqToHom_iff.1 ⟨_, rfl⟩).2] at hij
    exact Option.some_inj.1 hij ▸ h i, fun j => by
    rw [fibre_eq_of_map_eq_some (exists_eq_eqToHom_iff.1 ⟨_, rfl⟩).2]
    exact List.pairwise_singleton _ _⟩

/-- Enlarging the intervals of a family without a change of colours is an isotopy. -/
theorem isotopies_isotopy {k : ℕ} {I I' : Fin k → {I : Set ℝ // IsBasic J I}}
    (hc : ∀ a, IntervalFam.colour J (I a).1 = IntervalFam.colour J (I' a).1)
    (h : ∀ a, (I a).1 ⊆ (I' a).1) : isotopies J (isotopy.{u} hc h) :=
  ⟨congrArg Operators.of (funext hc), rfl⟩

/-- What holds for the morphisms that enlarge the intervals of a family and keep their colours holds
for all isotopies. -/
theorem isotopies.induction {P : ∀ {X Y : IntervalFam.{u} J}, (X ⟶ Y) → Prop}
    (hP : ∀ {k : ℕ} {I I' : Fin k → {I : Set ℝ // IsBasic J I}}
      (hc : ∀ a, IntervalFam.colour J (I a).1 = IntervalFam.colour J (I' a).1)
      (h : ∀ a, (I a).1 ⊆ (I' a).1), P (isotopy hc h)) {X Y : IntervalFam.{u} J} {f : X ⟶ Y}
    (hf : isotopies J f) : P f := by
  obtain ⟨⟨k, I⟩⟩ := X
  obtain ⟨⟨k', I'⟩⟩ := Y
  obtain ⟨e, he⟩ := hf
  obtain rfl : k = k' := (Sigma.mk.inj (ULift.up_injective e)).1
  obtain ⟨hc, hmap⟩ := exists_eq_eqToHom_iff.1 ⟨e, he⟩
  have h : ∀ a, (I a).1 ⊆ (I' a).1 := fun a => f.2.1 a a (congrFun hmap a)
  obtain rfl : f = isotopy (congrFun hc) h := Subtype.ext he
  exact hP _ h

end ComparisonTheorems.IntervalAlgebra

end
