import Canon.Lemmas.Checks.SemisimpleObject
import Canon.Lemmas.TensorCat.SemisimpleCofan

/-!
# Semisimple objects and infinite direct sums

Etingof, Gelaki, Nikshych and Ostrik, Definition 1.5.1, call an object of an abelian category
semisimple when it is a direct sum of simple objects. If it has finite length, then the direct sum
is finite. So in the abelian categories whose objects have finite length the semisimple objects are
the direct sums of finitely many simple objects.

## Main statements

* `Checks.SemisimpleObject.isSemisimpleObject_iff_exists_cofan`
* `Checks.SemisimpleObject.isSemisimple_iff_forall_exists_cofan`
-/

open CategoryTheory CategoryTheory.Limits TensorCat

universe w v u

namespace Checks.SemisimpleObject

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An object of finite length has only finitely many independent simple summands. -/
theorem finite_of_hasFiniteLength {X : C} (hX : HasFiniteLength X) {ι : Type w} (S : ι → C)
    (hS : ∀ i, Simple (S i)) (a : ∀ i, S i ⟶ X) (b : ∀ i, X ⟶ S i)
    (h : ∀ i, a i ≫ b i = 𝟙 (S i)) (h' : ∀ i j, i ≠ j → a i ≫ b j = 0) : Finite ι := by
  induction hX generalizing ι with
  | zero X hX =>
    have : IsEmpty ι := ⟨fun i => Simple.not_isZero (S i) ((IsZero.iff_id_eq_zero _).2 (by
      rw [← h i, hX.eq_of_tgt (a i) 0, zero_comp]))⟩
    infer_instance
  | @step X Y Z i p w hi hp hX hZ ih =>
    -- a morphism that `p` kills factors through `i`
    have lift {W : C} (f : W ⟶ Y) (hf : f ≫ p = 0) : ∃ g : W ⟶ X, g ≫ i = f :=
      ⟨_, (KernelFork.IsLimit.lift' (Abelian.monoIsKernelOfCokernel _ hp.some) f hf).2⟩
    by_cases h₀ : ∀ j, a j ≫ p = 0
    · choose g hg using fun j => lift (a j) (h₀ j)
      exact ih S hS g (fun j => i ≫ b j) (fun j => by rw [← Category.assoc, hg, h])
        fun j k hjk => by rw [← Category.assoc, hg, h' j k hjk]
    · obtain ⟨o, ho⟩ := not_forall.1 h₀
      have := hS o
      have : IsIso (a o ≫ p) := isIso_of_hom_simple ho
      have hl (j : ι) : (a j - (a j ≫ p) ≫ inv (a o ≫ p) ≫ a o) ≫ p = 0 := by
        simp [Preadditive.sub_comp]
      choose g hg using fun j => lift _ (hl j)
      have hf : Finite {j // j ≠ o} := ih (fun j => S j.1) (fun j => hS j.1) (fun j => g j.1)
        (fun j => i ≫ b j.1)
        (fun j => by simp [reassoc_of% hg, Preadditive.sub_comp, h, h' o j.1 j.2.symm])
        fun j k hjk => by
          simp [reassoc_of% hg, Preadditive.sub_comp, h' o k.1 k.2.symm,
            h' j.1 k.1 fun e => hjk (Subtype.ext e)]
      have hf' : {j | j ≠ o}.Finite := hf
      exact Set.finite_univ_iff.1 ((hf'.insert o).subset fun j _ => eq_or_ne j o)

/-- **In an abelian category the direct sums of finitely many simple objects are the objects of
finite length that are direct sums of simple objects.** -/
theorem isSemisimpleObject_iff_exists_cofan {X : C} : IsSemisimpleObject X ↔ HasFiniteLength X ∧
    ∃ (ι : Type v) (S : ι → C) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) := by
  refine ⟨fun h => ⟨h.hasFiniteLength, h.exists_cofan⟩, ?_⟩
  rintro ⟨hX, ι, S, c, hS, ⟨hc⟩, ⟨e⟩⟩
  let b := Bicone.ofColimitCocone hc
  have := finite_of_hasFiniteLength (hX.of_iso e) S hS b.ι b.π (bicone_ι_π_self b)
    fun i j hij => bicone_ι_π_ne b hij
  have := Fintype.ofFinite ι
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨n, _, b.whisker f.symm, fun i => hS _,
    ⟨(b.whiskerIsBilimitIff f.symm).symm (biconeIsBilimitOfColimitCoconeOfIsColimit hc)⟩, ⟨e⟩⟩

/-- **An abelian category is semisimple exactly if its objects have finite length and are direct
sums of simple objects.** -/
theorem isSemisimple_iff_forall_exists_cofan : IsSemisimple C ↔ (∀ X : C, HasFiniteLength X) ∧
    ∀ X : C, ∃ (ι : Type v) (S : ι → C) (c : Cofan S),
      (∀ i, Simple (S i)) ∧ Nonempty (IsColimit c) ∧ Nonempty (X ≅ c.pt) := by
  rw [← forall_and]
  exact ⟨fun h X => isSemisimpleObject_iff_exists_cofan.1 (h.isSemisimpleObject X),
    fun h => ⟨fun X => isSemisimpleObject_iff_exists_cofan.2 (h X)⟩⟩

end Checks.SemisimpleObject
