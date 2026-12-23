/-
Finite linear categories by chains of subobjects.
-/
import Canon.Lemmas.TensorCat.FiniteLength
import Canon.TensorCat.Basic

/-!
# Finite linear categories by chains of subobjects

`TensorCat.IsFiniteAbelian` asks that every object have a Jordan–Hölder series. Some authors ask
only that strictly decreasing chains of subobjects stop. In a `k`-linear abelian category with
finite-dimensional morphism spaces, enough projectives and finitely many simple objects the two
conditions agree.

For projective objects `P i` that map onto the simple objects, the total dimension of the spaces
`P i ⟶ X` drops when a simple subobject of `X` is divided out. So the process that takes out
simple subobjects, which exist by the condition on chains, ends.

## Main results

* `Checks.FiniteLinearCategory.isFiniteAbelian_iff`: the two conditions agree.
-/

namespace Checks.FiniteLinearCategory

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]

/-- An epimorphism `q : X ⟶ Z` does not raise the dimension of the space of morphisms out of a
projective object. -/
theorem finrank_hom_le {P X Z : C} [Projective P] (q : X ⟶ Z) [Epi q]
    [Module.Finite k (P ⟶ X)] :
    Module.finrank k (P ⟶ Z) ≤ Module.finrank k (P ⟶ X) :=
  LinearMap.finrank_le_finrank_of_surjective (f := Linear.rightComp k P q)
    fun g => ⟨Projective.factorThru g q, Projective.factorThru_comp g q⟩

/-- An epimorphism `q : X ⟶ Z` lowers the dimension of the space of morphisms out of a projective
object, as soon as it kills a nonzero one. -/
theorem finrank_hom_lt {P X Z : C} [Projective P] (q : X ⟶ Z) [Epi q]
    [Module.Finite k (P ⟶ X)] {g : P ⟶ X} (hg : g ≠ 0) (hgq : g ≫ q = 0) :
    Module.finrank k (P ⟶ Z) < Module.finrank k (P ⟶ X) := by
  have hsurj : Function.Surjective (Linear.rightComp k P q) :=
    fun g => ⟨Projective.factorThru g q, Projective.factorThru_comp g q⟩
  have h := (Linear.rightComp k P q).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h
  have hker : Nontrivial (LinearMap.ker (Linear.rightComp k P q)) :=
    ⟨⟨⟨g, hgq⟩, 0, fun e => hg (congrArg Subtype.val e)⟩⟩
  have := Module.finrank_pos (R := k) (M := LinearMap.ker (Linear.rightComp k P q))
  omega

/-- In a linear category with finite-dimensional morphism spaces, enough projectives and finitely
many simple objects, all objects have finite length as soon as all of them satisfy the descending
chain condition on subobjects. -/
theorem hasFiniteLength_of_isArtinianObject [EnoughProjectives C]
    (hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y))
    (hsimple : ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i))
    (hart : ∀ X : C, IsArtinianObject X) (X : C) : HasFiniteLength X := by
  obtain ⟨n, S, hS, hall⟩ := hsimple
  induction hd : ∑ i, Module.finrank k (Projective.over (S i) ⟶ X) using Nat.strong_induction_on
    generalizing X with
  | _ d ih =>
    by_cases hX : IsZero X
    · exact .zero X hX
    obtain ⟨Y, hY⟩ := exists_simple_subobject hX
    obtain ⟨i, ⟨e⟩⟩ := hall _ hY
    have hlt : ∑ j, Module.finrank k (Projective.over (S j) ⟶ cokernel Y.arrow) < d := by
      rw [← hd]
      refine Finset.sum_lt_sum (fun j _ => finrank_hom_le k (cokernel.π Y.arrow))
        ⟨i, Finset.mem_univ i, finrank_hom_lt k (cokernel.π Y.arrow)
          (g := Projective.π (S i) ≫ e.inv ≫ Y.arrow) (fun h => ?_) (by simp)⟩
      have h0 : e.inv ≫ Y.arrow = 0 := by rwa [← cancel_epi (Projective.π (S i)), comp_zero]
      have h1 : e.inv = 0 := by rwa [← cancel_mono Y.arrow, zero_comp]
      exact id_nonzero (S i) (by rw [← e.inv_hom_id, h1, zero_comp])
    exact (hasFiniteLength_iff_of_shortExact
      (S := ShortComplex.mk Y.arrow (cokernel.π Y.arrow) (cokernel.condition _))
      { exact := ShortComplex.exact_cokernel _ }).2
      ⟨.of_simple (Y : C), ih _ hlt _ rfl⟩

/-- **Finite linear categories.** A linear abelian category is finite exactly when its morphism
spaces have finite dimension, every strictly decreasing chain of subobjects of an object stops,
every object is a quotient of a projective one, and the simple objects form finitely many
isomorphism classes. -/
theorem isFiniteAbelian_iff :
    IsFiniteAbelian k C ↔ (∀ X Y : C, Module.Finite k (X ⟶ Y)) ∧
      (∀ (X : C) (f : ℕ → Subobject X), ¬ StrictAnti f) ∧ EnoughProjectives C ∧
      ∃ (n : ℕ) (S : Fin n → C),
        (∀ i, Simple (S i)) ∧ ∀ X : C, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  refine ⟨fun h => ⟨h.finite_hom, fun X => ?_, h.enoughProjectives, h.finite_simples⟩,
    fun ⟨hfin, hart, hproj, hsimple⟩ =>
      { abelian := ⟨inferInstance, rfl⟩
        finite_hom := hfin
        hasFiniteLength := hasFiniteLength_of_isArtinianObject k hfin hsimple fun X =>
          (isArtinianObject_iff_not_strictAnti X).2 (hart X)
        enoughProjectives := hproj
        finite_simples := hsimple }⟩
  exact (isArtinianObject_iff_not_strictAnti X).1
    ((hasFiniteLength_iff_isArtinianObject_and_isNoetherianObject X).1 (h.hasFiniteLength X)).1

end Checks.FiniteLinearCategory
