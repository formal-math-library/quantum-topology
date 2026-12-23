/-
The homology of a link in the sphere has finite dimension, all bidegrees together.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.BarNatan.CodeHomology
import Canon.Lemmas.Khovanov.ChainHomology
import Canon.Lemmas.Khovanov.DegreeVanishing
import Canon.Lemmas.Khovanov.FieldRank
import Canon.Lemmas.Lasagna.CableBraid.Model.Transfer
import Canon.Lemmas.Lasagna.ShellLaw
import Canon.Lemmas.Lasagna.Twist.ToRecord

/-!
# The homology of a link has finite dimension

In a lasagna algebra of `KhR₂` the homology of a link is the Khovanov homology of a diagram, which
has finite rank in each bidegree and vanishes where no enhanced state of the diagram lies.

## Main results

* `Lasagna.Theory.IsKhRTwo.finiteDimensional_space`: the dimension is finite.
-/

open scoped Manifold ContDiff DirectSum TensorProduct
open Metric Module

noncomputable section

namespace Lasagna

/-- A direct sum of finite modules, all but finitely many zero, is finite. -/
theorem finite_directSum_of_subsingleton {R ι : Type*} [Semiring R] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Module.Finite R (M i)] (s : Finset ι)
    (h : ∀ i ∉ s, Subsingleton (M i)) : Module.Finite R (⨁ i, M i) := by
  refine Module.Finite.of_surjective
    (DirectSum.toModule R s (⨁ i, M i) fun i => DirectSum.lof R ι M i) fun x => ?_
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of i x =>
    by_cases hi : i ∈ s
    · exact ⟨DirectSum.lof R s (fun i => M i) ⟨i, hi⟩ x, DirectSum.toModule_lof _ _ _⟩
    · have := h i hi
      exact ⟨0, by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
  | add x y hx hy =>
    obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    exact ⟨x + y, map_add _ _ _⟩

variable {F : Type} [Field F] [CharZero F] {A : Theory.{0} F 2}

/-- **The homology of a link has finite dimension**, all bidegrees together. -/
theorem Theory.IsKhRTwo.finiteDimensional_space (hA : A.IsKhRTwo) (K : SphereLink) :
    FiniteDimensional F (⨁ d, A.space K d) := by
  classical
  obtain ⟨g, D, F₁, K₁, hg, hD, hv, hmap⟩ := exists_isotopic_verticalMirror K
  let so : StateOrders := fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)
  obtain ⟨f, -⟩ := hA.shellLaw so
  have key : ∀ d : ℤ × ℤ, FiniteDimensional F (A.space K d) ∧
      (Subsingleton (KhovanovB.homology ℤ D.toCode.1 D.toCode.2 d.1
        (-d.2 - ((D.numNegative : ℤ) - D.numPositive))) → Subsingleton (A.space K d)) := fun d => by
    let E : A.space K d ≃ₗ[F] (khRTwoPart so D d).baseChange F :=
      A.transport g (preserves_of_isotopicRefl hg) _ K₁ hmap d ≪≫ₗ f D F₁ hD K₁ hv d
    obtain ⟨e₁⟩ := D.nonempty_khovanovHomologyPart_linearEquiv (so D) d.1
      (-d.2 - ((D.numNegative : ℤ) - D.numPositive))
    have := KhovanovB.finite_homology_int D.toCode.1 D.toCode.2 d.1
      (-d.2 - ((D.numNegative : ℤ) - D.numPositive))
    have : Module.Finite ℤ (khRTwoPart so D d) := Module.Finite.equiv e₁.symm
    obtain ⟨hfin, hrank⟩ :=
      Submodule.finiteDimensional_baseChange_and_finrank_eq F (khRTwoPart so D d)
    have : FiniteDimensional F (A.space K d) := Module.Finite.equiv E.symm
    refine ⟨this, fun h => (Module.finrank_zero_iff (R := F)).1 ?_⟩
    rw [E.finrank_eq, hrank]
    exact e₁.finrank_eq.trans finrank_zero_of_subsingleton
  have := fun d => (key d).1
  let n : ℤ → ℤ := fun ε => (Finset.univ.filter fun c : Fin D.toCode.1.numCrossings =>
    D.toCode.1.sign D.toCode.2 c = ε).card
  refine finite_directSum_of_subsingleton (Finset.univ.image
    fun x : KhovanovB.EnhancedState D.toCode.1 => (x.height - n (-1),
      -(x.qDegree + n 1 - 2 * n (-1)) - ((D.numNegative : ℤ) - D.numPositive))) fun d hd =>
    (key d).2 (KhovanovB.subsingleton_bracketHomology_of_degrees _ _ _ _ fun x hx => hd ?_)
  exact Finset.mem_image.2 ⟨x, Finset.mem_univ x, Prod.ext
    (by rw [hx.1]; exact add_sub_cancel_right _ _) (by rw [hx.2]; simp only [n]; ring)⟩

end Lasagna

end
