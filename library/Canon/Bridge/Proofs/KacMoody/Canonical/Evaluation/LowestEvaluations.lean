/-
Families of lowest modules that evaluate the 2-morphisms from a weight.
-/
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Bubbles
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.Evaluations
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.LowerFaithful
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.LowestFamily
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.LowestFull
import Canon.Bridge.Proofs.KacMoody.Canonical.Evaluation.LowestModule
import Canon.Bridge.Proofs.KacMoody.Canonical.Lowest.AppendRedCorner

/-!
# Lowest modules from a weight

In finite type every weight carries a family of graded modules over algebras `T^(μ₁, μ₂)` with
growing labels, projective among the modules of that weight, on which the 2-morphisms from the
weight act fully and, eventually, with only the bubbles of positive degree in the kernel.

* `Canon.Stendhal.Components.exists_lowestModules`: the family.
-/

noncomputable section

open CategoryTheory PresentedBicategory Filter
open scoped ModuleCat.Algebra

namespace Canon.Stendhal.Components

open TensorProductAlgebra (appendRed)
open KacMoody (U)
open KacMoody.ActionBridge (Kills IsProjectiveOfWeight weightLift evalHom)
open TwoKacMoody.Tower.Grading (IsHomogeneous)

universe u v w

open scoped Classical

variable {I : Type u} [Fintype I] {C : _root_.QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  {X : Type w} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : _root_.KLR.IsParameterPolynomials C Q)
  {c : X → I → kˣ} [Fact (KacMoody.IsBubbleCompatible α h Q c)]

/-- **Modules that evaluate the 2-morphisms from a weight**: for every bound a pair of labels, a
graded module of the weight that is projective among the modules of the weight, with full values,
and eventually faithful ones up to bubbles of positive degree. -/
theorem exists_lowestModules (hC : C.IsFiniteType) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hQ0 : ∀ i, Q i i = 0)
    (hQd : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
      (Q i j) (-(2 * C.pairing i j)))
    (hQs : ∀ s t, Q t s = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q s t)) (a : X) :
    ∃ (μ : ℕ → Fin 2 → I → ℕ) (Λ : ℕ → X) (hw : ∀ m, IsHighestWeight C (μ m) α h (Λ m))
      (M : ∀ m, (gradedLift (P := hQ.toOther) (hw m)).Modules a)
      (hkill : ∀ m, Kills (gradedLift (P := hQ.toOther) (hw m)) Q c),
      (∀ m, Kills (weightLift (D := C)
        (isRepresentationOn_action (P := hQ.toOther) (hw m)).isWeighted) Q c) ∧
      (∀ m, IsProjectiveOfWeight (InWeight hQ.toOther (μ m) α (Λ m)) (M m).module a) ∧
      (∀ m (b : X) (f g : U.obj k α h Q c a ⟶ U.obj k α h Q c b) (n : ℤ)
        (φ : (wordImage (b := b) (M m) f.1 f.2).module ⟶ (wordImage (b := b) (M m) g.1 g.2).module),
        IsHomogeneous (wordImage (b := b) (M m) f.1 f.2).grade
            (wordImage (b := b) (M m) g.1 g.2).grade n φ →
          ∃ x ∈ U.degreeSubmodule C hα hQ0 hQd f g n,
            evalHom (hkill m) (M m) f.1 g.1 x = φ) ∧
      (letI := U.grading k α h Q c C hα hQ0 hQd
      ∀ (b : X) (f g : U.obj k α h Q c a ⟶ U.obj k α h Q c b) (n : ℤ), ∀ᶠ m in atTop,
        ∀ x ∈ U.degreeSubmodule C hα hQ0 hQd f g n,
          evalHom (hkill m) (M m) f.1 g.1 x = 0 →
            x ∈ Bicategory.Grading.divisible f g 1 n) := by
  have hroot := linearIndependent_root hC hα
  choose μ ν₀ Λ hN hw hx hvan ε hεi hεd _ hend hne using
    fun N => exists_lowestData hQ.toOther hC hα a N
  have he : ∀ N, IsIdempotentElem (appendRed hQ.toOther (ν₀ N) (μ N) (ε N)) := fun N =>
    (hεi N).map _
  have hd : ∀ N, appendRed hQ.toOther (ν₀ N) (μ N) (ε N) ∈
      TensorProductAlgebra.degreePiece hQ.toOther (μ N) (ν₀ N) 0 := fun N =>
    TensorProductAlgebra.appendRed_mem_degreePiece hQ.toOther _ _ (hεd N)
  let M : ∀ N, (gradedLift (P := hQ.toOther) (hw N)).Modules a := fun N =>
    ⟨idealModule (appendRed hQ.toOther (ν₀ N) (μ N) (ε N)), idealPiece _,
      isWeightGraded_idealModule (he N) (hd N) (hx N)⟩
  have hkill : ∀ N, Kills (gradedLift (P := hQ.toOther) (hw N)) Q c := fun N =>
    kills_gradedLift_of_isBubbleCompatible hQ Fact.out (hw N)
  have hkill' : ∀ N, Kills (weightLift (D := C)
      (isRepresentationOn_action (P := hQ.toOther) (hw N)).isWeighted) Q c := fun N =>
    kills_weightLift_of_isBubbleCompatible hQ Fact.out (hw N)
  have hfree := fun N => isFreeOn_idealModule (hw := hw N) hroot (he N) (hd N) (hx N)
  refine ⟨μ, Λ, hw, M, hkill, hkill',
    fun N => isProjectiveOfWeight_idealModule hroot (he N) (hx N),
    fun N b f g n φ hφ => exists_evalHom_eq_lowest hQ (hw N) (hkill N) (hkill' N) hQ0 hQd hQs
      (hεi N) (hεd N) (hend N) (hvan N) (M N) _ (hfree N) f g n φ hφ,
    fun b f g n => KacMoody.ActionBridge.eventually_mem_divisible_evalHom_of_lowering hα hQ0 hQd
      hkill (fun N => isNaturalOn_gradedLift (hw N)) M (fun {b'} f' g' m hf hg =>
        eventually_mem_divisible_of_evalHom_eq_zero hQ hkill hkill' hα hQ0 hQd hQs
          (fun B => (eventually_ge_atTop B).mono fun N hBN i => hBN.trans (hN N 1 i)) hx ε hεi hne
          M _ hfree (fun N n hn φ hφ => eq_zero_of_isHomogeneous_idealModule (he N)
            (fun y hy => TensorProductAlgebra.exists_eq_smul_appendRed hQ.toOther (μ N) (hεi N)
              (hend N) hy) (hd N) hn φ hφ) f' g' m hf hg) f g n⟩

end Canon.Stendhal.Components

end
