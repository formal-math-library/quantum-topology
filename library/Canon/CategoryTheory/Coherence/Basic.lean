import Canon.GroupTheory.Coxeter.SymmetricGroup.Presentation
import Canon.Lemmas.Coxeter.SymmetricGroup
import Mathlib.CategoryTheory.PUnit

universe v u

namespace CategoryTheory

def IsContractible (C : Type u) [Category.{v} C] : Prop :=
  (Functor.star C : C ⥤ Discrete PUnit.{1}).IsEquivalence

end CategoryTheory

namespace Equiv.Perm

/-- The homomorphism of the Coxeter presentation, from the group with generators `σ i`,
`i : Fin n`, and the relations of the presentation to the symmetric group on `n + 1` letters, is
a bijection.  It is injective because the transpositions of consecutive letters satisfy no
further relations: the generators of the presented group satisfy the relations of the Coxeter
group of type `A n`, so there is a homomorphism back from the symmetric group
(`Equiv.Perm.exists_lift_of_coxeter_relations`), and it is a left inverse. -/
theorem bijective_ofCoxeterPresentation (n : ℕ) :
    Function.Bijective (ofCoxeterPresentation n) := by
  have hrel : ∀ {r : FreeGroup (Fin n)}, r ∈ coxeterRelators n →
      PresentedGroup.mk (coxeterRelators n) r = 1 := fun hr => PresentedGroup.one_of_mem hr
  have hof : ∀ i : Fin n, ofCoxeterPresentation n (PresentedGroup.of i) =
      swap i.castSucc i.succ := fun i => PresentedGroup.toGroup.of _
  constructor
  · obtain ⟨ψ, hψ⟩ := exists_lift_of_coxeter_relations
      (fun i : Fin n => (PresentedGroup.of i : PresentedGroup (coxeterRelators n)))
      (fun i => hrel (Or.inl ⟨i, rfl⟩))
      (fun i j hij => by
        have h := hrel (Or.inr (Or.inl ⟨i, j, fun h => by simp [h] at hij, by omega, by omega,
          rfl⟩))
        rw [map_mul, map_inv, mul_inv_eq_one] at h
        exact h)
      (fun i j hij => by
        have h := hrel (Or.inr (Or.inr ⟨i, j, hij.symm, rfl⟩))
        rw [map_mul, map_inv, mul_inv_eq_one] at h
        exact h)
    have hid : ψ.comp (ofCoxeterPresentation n) = MonoidHom.id _ :=
      PresentedGroup.ext fun i => by
        rw [MonoidHom.comp_apply, hof, hψ, MonoidHom.id_apply]
    exact Function.LeftInverse.injective fun x => DFunLike.congr_fun hid x
  · rw [← MonoidHom.mrange_eq_top, eq_top_iff, ← mclosure_swap_castSucc_succ n,
      Submonoid.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨PresentedGroup.of i, hof i⟩

/-- The isomorphism of the Coxeter presentation of the symmetric group on `n + 1` letters: the
homomorphism `Equiv.Perm.ofCoxeterPresentation n` from the group with generators `σ i`,
`i : Fin n`, and the relations of the presentation, with the facts that it is a bijection and
that it sends `σ i` to the transposition exchanging the letters `i` and `i + 1`. -/
def coxeterPresentationIso (n : ℕ) :
    {f : PresentedGroup (coxeterRelators n) →* Perm (Fin (n + 1)) //
      Function.Bijective f ∧ ∀ i : Fin n, f (PresentedGroup.of i) = swap i.castSucc i.succ} :=
  ⟨ofCoxeterPresentation n, bijective_ofCoxeterPresentation n, fun _ => PresentedGroup.toGroup.of _⟩

/-- The generators `σ i` of the standard presentation of the symmetric group on `n + 1` letters,
as permutations: `coxeterGen n i` is the image of the `i`-th generator under the isomorphism
from the group with generators `σ i`, `i : Fin n`, and the relations `σ i * σ i = 1`,
`σ i * σ j = σ j * σ i` for `j` different from `i`, `i + 1` and `i - 1`, and
`σ i * σ j * σ i = σ j * σ i * σ j` for `j = i + 1`, to the symmetric group
(`Equiv.Perm.coxeterPresentationIso`).  It is the transposition exchanging the letters `i` and
`i + 1` (`Equiv.Perm.coxeterGen_eq_swap`).

See more: schommer-pries-thesis-2d-extended-tqft p.146
Convention: the index `n` counts the generators, so the group is the symmetric group on `n + 1` letters, and generators and letters are numbered from `0`. -/
def coxeterGen (n : ℕ) (i : Fin n) : Perm (Fin (n + 1)) :=
  (coxeterPresentationIso n).1 (PresentedGroup.of i)

/-- The generator `σ i` of the standard presentation is the transposition exchanging the letters
`i` and `i + 1`. -/
theorem coxeterGen_eq_swap (n : ℕ) (i : Fin n) : coxeterGen n i = swap i.castSucc i.succ :=
  rfl

attribute [eqns coxeterGen_eq_swap] coxeterGen

end Equiv.Perm

namespace Function

def IsArrowBetween {X Y : Type*} (s t : X → Y) (f : X) (A B : Y) : Prop :=
  s f = A ∧ t f = B

end Function
