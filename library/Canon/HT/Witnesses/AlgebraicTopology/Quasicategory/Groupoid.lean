import Canon.AlgebraicTopology.Quasicategory.Groupoid
import Canon.AlgebraicTopology.Quasicategory.Groupoid.Sanity

open CategoryTheory

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Groupoid

open FinBasedSet FinSetOver

theorem zero_mem_support_twoPt : (0 : Fin 2) ∈ twoPt.support := Option.some_ne_none _

theorem one_mem_support_twoPt : (1 : Fin 2) ∈ twoPt.support := Option.some_ne_none _

/-- The transposition of the two-element set `{0, 1}` over `1₊`, a label-preserving bijection:
the generator of `Aut({0, 1}) = Σ₂` in the groupoid of finite sets and bijections (Gepner–Groth–
Nikolaus, §8, prose before Theorem 8.8; Lurie, Elliptic Cohomology I, Remark 3.6.3). -/
def swapTwoPt : FinSetOver.Hom twoPt twoPt where
  equiv := Equiv.swap ⟨(0 : Fin 2), zero_mem_support_twoPt⟩ ⟨(1 : Fin 2), one_mem_support_twoPt⟩
  label_equiv _ := rfl

/-- The transposition is not the identity: it sends `0` to `1`. -/
theorem swapTwoPt_ne_id : swapTwoPt ≠ 𝟙 twoPt := by
  intro h
  have := congrArg (fun φ : twoPt ⟶ twoPt => (φ.equiv ⟨(0 : Fin 2), zero_mem_support_twoPt⟩).1) h
  simp only [swapTwoPt] at this
  exact (by decide : (1 : Fin 2) ≠ 0) this

end HT.Witnesses.AlgebraicTopology.Quasicategory.Groupoid

