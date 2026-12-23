import Canon.Bridge.Proofs.HigherCat.Morita.UpleSegal
import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.Morita.Existence.BinaryComposite
import Canon.Lemmas.InfinityCat.TrivialDelta

/-!
# Algebras are composite over the terminal shape

Across a span of trivial fibrations to a relative nerve, an algebra with `n` compatible
multiplications is composite as an algebra of the shape `([0], …, [0])`: the sections over such
a shape are composite, as every morphism into it factors trivially.

## Main results

* `InfinityCat.isComposite_overProj_zero_comp`
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat.Bridge (diagramBase)

namespace InfinityCat

variable {n : ℕ} {C E : SSet.{u}} {F : (Canon.MultiSimplex n)ᵒᵖ ⥤ SSet.{u}}
  [hF : ∀ c, SSet.Quasicategory (F.obj c)] [IsDeltaMonoidal n (diagramBase F)]
  {p : C ⟶ NDelta.{u} n} [SSet.InnerFibration p]
  {φ : E ⟶ C} {ψ : E ⟶ Canon.relativeNerve F}

/-- An algebra is composite over the terminal shape. -/
theorem isComposite_overProj_zero_comp (hbase : φ ≫ p = ψ ≫ diagramBase F)
    (tφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
    (tψ : (MorphismProperty.monomorphisms SSet.{u}).rlp ψ)
    (hgood : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsUnderlyingMonoidal (diagramBase F) k r → HasGoodRelativeTensorProducts r)
    {A : NDelta.{u} n ⟶ C} (hA : IsDeltaAlg (𝟙 (NDelta.{u} n)) p A) :
    DeltaAlg.IsComposite p (fun _ => ⦋0⦌) (NDelta.overProj.{u} (fun _ => ⦋0⦌) ≫ A) := by
  have hA' := (isDeltaAlg_overProj_zero_comp_iff p A).2 hA
  obtain ⟨M, hM⟩ := HigherCat.Bridge.exists_lift_over tφ (NDelta.overProj.{u} (fun _ => ⦋0⦌) ≫ A)
  have : SSet.InnerFibration (φ ≫ p) :=
    (innerFibration_comp_iff_of_rlp tφ p).2 inferInstance
  have : SSet.InnerFibration (diagramBase F) :=
    HigherCat.Bridge.innerFibration_diagramBase hF
  rw [← hM, ← isDeltaAlg_comp_iff_of_rlp tφ, hbase, isDeltaAlg_comp_iff_of_rlp tψ] at hA'
  rw [← hM, ← DeltaAlg.isComposite_comp_iff_of_rlp tφ, hbase,
    DeltaAlg.isComposite_comp_iff_of_rlp tψ]
  obtain ⟨s, hs⟩ := HigherCat.Bridge.exists_section_of_over (M ≫ ψ) hA'.1
  rw [← hs] at hA' ⊢
  exact (DeltaAlg.isComposite_sectionAlg_iff s hgood).2
    ⟨(isDeltaAlg_sectionAlg_iff s).1 hA',
      Canon.isCompositeAlgebra_of_le_one (fun _ => Nat.zero_le 1) s⟩

end InfinityCat
