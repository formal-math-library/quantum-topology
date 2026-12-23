/-
Composites of bimodule categories with a factor that has only zero objects.
-/
import Canon.Lemmas.BraidedDualizability.ZeroBraided

/-!
# Zero composites

* `BraidedDualizability.compositeOfIsZero`: a bimodule category with only zero objects as a
  composite whose first factor has only zero objects.
-/

namespace BraidedDualizability

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k]

variable {A B C : TensCat k} {M : BimodCatB A B} {N : BimodCatB B C}

/-- A bimodule category with only zero objects is a composite of two bimodule categories the
first of which has only zero objects. -/
noncomputable def compositeOfIsZero {Q : BimodCatB A C} (z : Q.carrier)
    (hQ : ∀ q : Q.carrier, IsZero q) (h : ∀ m : M.carrier, IsZero m) :
    BimodCatB.Composite M N Q :=
  have _ := Q.isLocallyPresentable
  let hs : ∀ x y : Q.carrier, Subsingleton (x ⟶ y) :=
    fun x _ => ⟨fun f g => (hQ x).eq_of_src f g⟩
  { functor := PrTensorLemmas.constBalancedFunctor hs z
    bimoduleStructure :=
      ⟨(fun _ => TensorCat.leftLinearOfLineator _ (fun _ _ => (hQ _).iso (hQ _))
          (fun _ _ => (hQ _).eq_of_src _ _) (fun _ _ _ _ => (hQ _).eq_of_src _ _)
          (fun _ _ _ => (hQ _).eq_of_src _ _) (fun _ => (hQ _).eq_of_src _ _),
        fun _ => TensorCat.rightLinearOfLineator _ (fun _ _ => (hQ _).iso (hQ _))
          (fun _ {_ _} _ => (hQ _).eq_of_src _ _) (fun _ _ => (hQ _).eq_of_src _ _)
          (fun _ _ _ => (hQ _).eq_of_src _ _) (fun _ => (hQ _).eq_of_src _ _)),
        fun _ _ _ _ _ => (hQ _).eq_of_src _ _, fun _ _ _ => (hQ _).eq_of_src _ _,
        fun _ _ _ _ => (hQ _).eq_of_src _ _, fun _ _ _ _ => (hQ _).eq_of_src _ _,
        fun _ _ _ _ => (hQ _).eq_of_src _ _⟩
    isRelativeDeligneKellyProduct :=
      isRelativeDeligneKellyProduct_of_isZero _ hQ (Or.inl h) }

end BraidedDualizability
