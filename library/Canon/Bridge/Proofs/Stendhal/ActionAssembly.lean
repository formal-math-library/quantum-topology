/-
Assembly of the representation of Theorem B from a graded lift of an action.
-/
import Canon.Bridge.Proofs.KacMoody.GradedLinearRepresentation
import Canon.Crystal.WeightLattice
import Canon.GradedModule.Restriction
import Canon.KLR.ParameterPolynomials
import Canon.KLR.TensorProductAction
import Canon.KLR.TensorProductK0

/-!
# The representation of Theorem B from a graded lift of an action

An action of the generators on modules that lifts to graded modules, kills the relations of `U`
and whose categories of weights are those of the finite-dimensional graded modules of the blocks,
with the letters going to induction and shifted restriction, gives the representation that
Theorem B asserts.

## Main statements

* `KLR.TensorProductAlgebra.exists_representation_of_gradedLift`: the first part of Theorem B.
-/

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Bicategory
open scoped ModuleCat.Algebra

namespace KLR

namespace TensorProductAlgebra

open QuantumGroup KacMoody PresentedBicategory RouquierBridge
open KacMoody.ActionBridge (model Kills IsNaturalOn)

variable {I : Type u} {X : Type w} [AddCommGroup X] {C : CartanDatum I}
  {W : WeightLattice C X} {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [hQ : Fact (IsParameterPolynomials C Q)] {c : X → I → kˣ} {l : ℕ} {lam : Fin l → X}
  {B : Type (max u v)} [Ring B] [Algebra k B]
  {A : Canon.TwoKacMoody.Action k (ModuleCat.{max u v} B) I}
  {S : (model A W.coroot).GradedLift (act W.root) (Gen.reg (invReg W.coroot))
    (Gen.deg C W.coroot (invDeg C W.coroot))}

variable [Fact (IsBubbleCompatible W.root W.coroot Q c)]

/-- The first part of Theorem B, from an action of the generators with a graded lift whose
categories are those of the blocks. -/
theorem exists_representation_of_gradedLift (hkill : Kills S Q c) (hnat : IsNaturalOn S) :
    let α := W.root
    let h := W.coroot
    letI := U.grading k α h Q c C W.coroot_root hQ.out.diag
      fun i j _ => hQ.out.isWeightedHomogeneous_pairing i j
    let n := fun (m : Fin l) (i : I) => (h i (lam m)).toNat
    let 𝒜 := fun ν : Multiset I => grading C.pairing (fun i => (C.d i : ℤ)) Q n ν
    let F := fun (ν : Multiset I) (i : I) => induction C.pairing (fun i => (C.d i : ℤ)) Q n ν i
    let E := fun (ν : Multiset I) (i : I) => restriction C.pairing (fun i => (C.d i : ℤ)) Q n ν i
    let ι := fun ν : Multiset I => (GradedModuleCatB.isFiniteDimensional k (𝒜 ν)).ι
    let O := fun μ : X =>
      (⟨U.obj k α h Q c μ⟩ : Shifted (KacMoody.U k α h Q c))
    let wt := fun ν : Multiset I => ∑ m, lam m - (ν.map α).sum
    ∀ (e : ∀ ν : Multiset I,
      S.Modules (wt ν) ≌ (GradedModuleCatB.isFiniteDimensional k (𝒜 ν)).FullSubcategory),
    (∀ ν, ∃ _ : (e ν).functor.Additive, (e ν).functor.Linear k) →
    (∀ μ : X, (∀ ν : Multiset I, wt ν ≠ μ) → Nonempty (S.Modules μ ≌ Discrete PUnit.{1})) →
    (∀ (i : I) (ν : Multiset I) (hu : wordAct (act α) [((-1 : ℤˣ), i)] (wt ν) =
        wt (ν + ({i} : Multiset I))),
      Nonempty ((e ν).inverse ⋙ S.wordFunctor [((-1 : ℤˣ), i)] hu 0 ⋙
        (e (ν + ({i} : Multiset I))).functor ⋙ ι (ν + ({i} : Multiset I)) ≅ ι ν ⋙ F ν i)) →
    (∀ (i : I) (ν : Multiset I) (hu : wordAct (act α) [((1 : ℤˣ), i)]
        (wt (ν + ({i} : Multiset I))) = wt ν),
      Nonempty ((e (ν + ({i} : Multiset I))).inverse ⋙ S.wordFunctor [((1 : ℤˣ), i)] hu 0 ⋙
        (e ν).functor ⋙ ι ν ≅ ι (ν + ({i} : Multiset I)) ⋙ E ν i)) →
    (∀ (a : ℤ) (ν : Multiset I),
      Nonempty ((e ν).inverse ⋙ S.wordFunctor [] (wordAct_nil _) a ⋙ (e ν).functor ⋙ ι ν ≅
        ι ν ⋙ shiftFunctor (GradedModuleCatB (𝒜 ν)) a)) →
    ∃ Φ : Bicategory.LinearRepresentation.{_, _, _, max u v, max u v + 1} k
        (Shifted (KacMoody.U k α h Q c)),
      let V := fun μ : X => Φ.obj (O μ)
      ∃ e : ∀ (μ : X) (ν : Multiset I), wt ν = μ →
        (V μ ≌ (GradedModuleCatB.isFiniteDimensional k (𝒜 ν)).FullSubcategory),
      let R := fun (μ μ' : X) (f : O μ ⟶ O μ') (ν ν' : Multiset I) (hν : wt ν = μ)
          (hν' : wt ν' = μ') =>
        (e μ ν hν).inverse ⋙ (Φ.map f).toFunctor ⋙ (e μ' ν' hν').functor ⋙ ι ν'
      (∀ μ : X, (∀ ν : Multiset I, wt ν ≠ μ) → Nonempty (V μ ≌ Discrete PUnit.{1})) ∧
      (∀ (μ μ' : X) (i : I) (hμ : μ - α i = μ') (ν : Multiset I) (hν : wt ν = μ)
          (hν' : wt (ν + ({i} : Multiset I)) = μ'),
        Nonempty (R μ μ' (Shifted.shift (U.F k α h Q c i μ μ' hμ) 0) ν _ hν hν' ≅
          ι ν ⋙ F ν i)) ∧
      (∀ (μ μ' : X) (i : I) (hμ : μ + α i = μ') (ν : Multiset I)
          (hν : wt (ν + ({i} : Multiset I)) = μ) (hν' : wt ν = μ'),
        Nonempty (R μ μ' (Shifted.shift (U.E k α h Q c i μ μ' hμ) 0) _ ν hν hν' ≅
          ι (ν + ({i} : Multiset I)) ⋙ E ν i)) ∧
      (∀ (μ : X) (a : ℤ) (ν : Multiset I) (hν : wt ν = μ),
        Nonempty (R μ μ (Shifted.shift (𝟙 (U.obj k α h Q c μ)) a) ν ν hν hν ≅
          ι ν ⋙ shiftFunctor (GradedModuleCatB (𝒜 ν)) a)) ∧
      ∀ (μ : X) (ν : Multiset I) (hν : wt ν = μ),
        ∃ _ : (e μ ν hν).functor.Additive, (e μ ν hν).functor.Linear k := by
  intro α h n 𝒜 F E ι O wt e hlin hempty hF hE hshift
  refine ⟨ActionBridge.gradedRepresentation hkill hnat W.coroot_root hQ.out.diag
      (fun i j _ => hQ.out.isWeightedHomogeneous_pairing i j), fun μ ν hν => hν ▸ e ν,
    fun μ hμ => hempty μ hμ, ?_, ?_, ?_, ?_⟩
  · intro μ μ' i hμ ν hν hν'
    subst hν hν'
    exact hF i ν (U.F k α h Q c i _ _ hμ).2
  · intro μ μ' i hμ ν hν hν'
    subst hν hν'
    exact hE i ν (U.E k α h Q c i _ _ hμ).2
  · intro μ a ν hν
    subst hν
    exact hshift a ν
  · intro μ ν hν
    subst hν
    exact hlin ν

end TensorProductAlgebra

end KLR

end
