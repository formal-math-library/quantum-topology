/-
Every homogeneous map between the images of the lowest weight module is a value.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.LowerFull
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Sorted

/-!
# Fullness at a lowest weight module

At a module free on the lowest idempotent with a red strand appended, the values of the
2-morphisms of `U` of degree `n` are all maps of degree `n` between the images of any two words.

* `Canon.Stendhal.Components.exists_evalHom_eq_lowest`: fullness.
-/

noncomputable section

open CategoryTheory PresentedBicategory
open scoped ModuleCat.Algebra TensorProduct

namespace Canon.Stendhal.Components

open TensorProductAlgebra (appendRed)
open KacMoody (Letter act)
open KacMoody.ActionBridge (model Kills weightLift evalHom)
open Canon.TwoKacMoody.Tower.Grading (IsHomogeneous)

universe u v w

open scoped Classical

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  {X : Type w} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ} {Λ : X}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : _root_.KLR.IsParameterPolynomials C Q)
  {μ : Fin 2 → I → ℕ} {ν₀ : I →₀ ℕ} {c : X → I → kˣ}
  [Fact (KacMoody.IsBubbleCompatible α h Q c)]

/-- **Fullness at a lowest weight module**: every homogeneous map between the images under two
words is the value of a 2-morphism of the same degree. -/
theorem exists_evalHom_eq_lowest (hw : IsHighestWeight C μ α h Λ)
    (hkill : Kills (gradedLift (P := hQ.toOther) hw) Q c)
    (hkill' : Kills (weightLift (D := C)
      (isRepresentationOn_action (P := hQ.toOther) (lam := μ) hw).isWeighted) Q c)
    (hQ0 : ∀ i, Q i i = 0)
    (hQh : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t))
    {ε : TensorProductAlgebra hQ.toOther (Fin.init μ) ν₀} (hε : IsIdempotentElem ε)
    (hd : ε ∈ TensorProductAlgebra.degreePiece hQ.toOther (Fin.init μ) ν₀ 0)
    (hend : ∀ a, ε * a * ε = a → ∃ r : k, a = r • ε)
    (hvan : ∀ (β : I →₀ ℕ) (w : Triple (ν₀ + β) 2) (u : List I) (z : List (Option I)),
      w.1 = none :: (u.map some ++ none :: z) → ¬ ((u : Multiset I) ≤ Finsupp.toMultiset ν₀) →
        TensorProductAlgebra.e hQ.toOther μ w = 0)
    {a : X} (M : (gradedLift (P := hQ.toOther) hw).Modules a) (m₀ : M.module)
    (hfree : IsFreeOn (toWeightObj M) (Pi.single ν₀ (appendRed hQ.toOther ν₀ μ ε)) m₀)
    {b : X} (f g : KacMoody.U.obj k α h Q c a ⟶ KacMoody.U.obj k α h Q c b) (n : ℤ)
    (φ : wordObj (model (action hQ.toOther μ) h).map f.1 M.module ⟶
      wordObj (model (action hQ.toOther μ) h).map g.1 M.module)
    (hφ : IsHomogeneous ((gradedLift (P := hQ.toOther) hw).pieces f.1 a M.grade)
      ((gradedLift (P := hQ.toOther) hw).pieces g.1 a M.grade) n φ) :
    ∃ x ∈ KacMoody.U.degreeSubmodule C hw.coroot_root hQ0 hQh f g n,
      evalHom hkill M f.1 g.1 x = φ := by
  refine KacMoody.ActionBridge.exists_evalHom_eq_of_lowering hw.coroot_root hQ0 hQh hkill
    (isNaturalOn_gradedLift hw) M (fun {b'} f' g' m hf' hg' ψ hψ => ?_) f g n φ hφ
  obtain ⟨u, hu⟩ := KacMoody.Spanning.exists_eq_Fword hf'
  obtain ⟨v, hv⟩ := KacMoody.Spanning.exists_eq_Fword hg'
  exact exists_mem_degreeSubmodule_evalHom_eq (a := KacMoody.U.obj k α h Q c a)
    (b := KacMoody.U.obj k α h Q c b') hQ hw hkill hkill' hQ0 hQh hQs hε hd hend hvan M m₀
    hfree f' g' hu hv ψ hψ

end Canon.Stendhal.Components

end
