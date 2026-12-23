import Canon.Bridge.Proofs.FactorizationHomology.Agree.Cospan
import Canon.Bridge.Proofs.FactorizationHomology.Agree.OpenColimit
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Tuples
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.ChoicesOfGood
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.EquivalenceTrans

/-!
# Topological chiral homology is unique

In a good target the sections over discs and opens of a framed manifold in `ℝ^N × ℝ^n` which are
topological chiral homology of one algebra are all equivalent. Each receives a path from a common
section together with the restriction of the universal extension.

## Main results

* `Canon.DiscAlgebra.IsChiralHomologyExtension.isEquivalentTo`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CartesianMonoidalCategory (fst)

universe u

namespace Canon.DiscsAndOpens

open RelativeExtension NerveSection

variable {n N : ℕ} {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))}

/-- A vertex which is no family of discs is a tuple of open subsets. -/
theorem exists_eq_tupleVertex (x : (nerve M) _⦋0⦌) (h : ¬ IsDiscVertex.{u} M ⟨x⟩) :
    ∃ U, x = tupleVertex U := by
  obtain ⟨X, hX⟩ | ⟨U, hU⟩ : (∃ X, (coherentNerve.point x).obj = .inl X) ∨
      ∃ U, (coherentNerve.point x).obj = .inr U := by
    rcases (coherentNerve.point x).obj with X | U
    exacts [Or.inl ⟨X, rfl⟩, Or.inr ⟨U, rfl⟩]
  · refine (h ?_).elim
    show (familiesObj (coherentNerve.point x).obj).isLeft = true
    rw [hX]
    rfl
  · exact ⟨U, coherentNerve.vertex_ext (congrArg (fun o ↦ ForgetEnrichment.of SSet.{0}
      (DiscsAndOpens.of o : DiscsAndOpens M)) hU)⟩

variable {S : SymmetricMonoidalQuasicategory.{u + 1}} {A : DiscAlgebra n S}

/-- Topological chiral homology is equivalent to the restriction of the universal extension. -/
theorem isEquivalentTo_restrictSection
    {Φ : PartialSection (upMap.{u + 1} (DiscsAndFamilies.toGamma n).toNerve) S.diagram
      fun {_} _ ↦ True}
    (hr : ∀ {m : SimplexCategoryᵒᵖ} (σ : (LittleDiscs.nerve n).obj m),
      Φ.toNerveSection.app ((DiscsAndFamilies.inclDiscs n).app m σ) = A.toSection.app σ)
    (hc : ∀ (T : FamilyTuple n) (c : SegalGamma)
      (h : vertexObj (upMap.{u + 1} (DiscsAndFamilies.toGamma n).toNerve)
        (DiscsAndFamilies.tuplePoint T) ⟶ c),
      SSet.IsColimitCylinder
        (sliceCocone (upMap.{u + 1} (DiscsAndFamilies.toGamma n).toNerve)
          (P := DiscsAndFamilies.IsDiscVertex) Φ (DiscsAndFamilies.tuplePoint T) h)
        (vertexValue (upMap.{u + 1} (DiscsAndFamilies.toGamma n).toNerve) Φ
          (DiscsAndFamilies.tuplePoint T) h))
    {H : NerveSection (toGamma M).toNerve S.diagram} (hH : A.IsChiralHomologyExtension M H) :
    H.IsEquivalentTo (restrictSection Φ.toNerveSection M).app := by
  let T := restrictSection Φ.toNerveSection M
  have hT : A.IsChiralHomologyExtension M T :=
    DiscsAndFamilies.isChiralHomologyExtension_of_isColimitCylinder hr hc M
  have hF := S.isQuasicategory
  obtain ⟨Es, Et, hst, hs, ht, hEt, hEs⟩ :=
    exists_commonSource (P₀ := IsDiscVertex M) (PartialSection.ofSection H)
      (PartialSection.ofSection T) (ofSection_val_eq_of_restrict hH.restrict hT.restrict)
      fun x hx c h ↦ isColimitCylinder_sliceCocone_restrictSection M hc x hx c h
  replace hs : ∀ {m : SimplexCategoryᵒᵖ} (x : (nerve M).obj m),
      Es.app (m := m) (x, SSet.stdSimplex.const 1 1 m) = H.app x := fun x ↦
    (hs x).trans (congrArg (fun s : NerveSection (toGamma M).toNerve S.diagram ↦ s.app x)
      (PartialSection.ofSection_toNerveSection H))
  replace ht : ∀ {m : SimplexCategoryᵒᵖ} (x : (nerve M).obj m),
      Et.app (m := m) (x, SSet.stdSimplex.const 1 1 m) = T.app x := fun x ↦
    (ht x).trans (congrArg (fun s : NerveSection (toGamma M).toNerve S.diagram ↦ s.app x)
      (PartialSection.ofSection_toNerveSection T))
  have hσ : ∀ {E : NerveSection (fst (nerve M) (Δ[1] : SSet.{0}) ≫ (toGamma M).toNerve)
      S.diagram} {x : (nerve M) _⦋0⦌}, SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (E.app (m := op ⦋1⦌)
        ((nerve M).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x, wholeInterval))) ↔
        InvertsPair E ((nerve M).σ 0 x) wholeInterval := fun {E x} ↦
    ⟨InvertsPair.congr (t := E) (σ_eq_map_const x).symm rfl,
      InvertsPair.congr (t := E) (σ_eq_map_const x) rfl⟩
  have hopen : ∀ V, InvertsPair Es ((nerve M).σ 0 (openVertex M V)) wholeInterval := fun V ↦
    hσ.1 (hEs _ fun _ ↦ hH.isColimitCylinder_sliceCocone V)
  have hEs' : ∀ x : (nerve M) _⦋0⦌, InvertsPair Es ((nerve M).σ 0 x) wholeInterval := fun x ↦ by
    by_cases hx : IsDiscVertex.{u + 1} M ⟨x⟩
    · exact hσ.1 (hEs x fun h ↦ absurd hx h)
    · obtain ⟨U, rfl⟩ := exists_eq_tupleVertex x hx
      exact isEquivalenceEdge_tuple_of_commonSource (fun e ↦ hst e) (fun e ↦ hs e)
        (fun e ↦ ht e) hH.inert hT.inert (fun y ↦ hσ.1 (hEt y)) U fun i ↦ hopen _
  let ψ := Es.atParam (SSet.stdSimplex.obj₀Equiv.symm 0)
  have h₁ : ψ.IsEquivalentTo H.app := ⟨Es, fun _ ↦ rfl, hs, fun x ↦ hσ.2 (hEs' x)⟩
  have h₂ : ψ.IsEquivalentTo T.app := ⟨Et, fun x ↦ (hst x).symm, ht, hEt⟩
  exact (h₁.symm hF).trans hF h₂

end Canon.DiscsAndOpens

namespace Canon.DiscAlgebra

variable {n N : ℕ} {S : SymmetricMonoidalQuasicategory.{u + 1}} {A : DiscAlgebra n S}
  {M : FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))}
  {H H' : NerveSection (DiscsAndOpens.toGamma M).toNerve S.diagram}

/-- In a good target any two topological chiral homologies of an algebra are equivalent. -/
theorem IsChiralHomologyExtension.isEquivalentTo (hS : S.IsGood)
    (hH : A.IsChiralHomologyExtension M H) (hH' : A.IsChiralHomologyExtension M H') :
    H.IsEquivalentTo fun x ↦ H'.app x := by
  obtain ⟨Φ, hr, hc⟩ := DiscsAndFamilies.exists_universalExtension hS A
  exact (DiscsAndOpens.isEquivalentTo_restrictSection hr hc hH).trans S.isQuasicategory
    ((DiscsAndOpens.isEquivalentTo_restrictSection hr hc hH').symm S.isQuasicategory)

end Canon.DiscAlgebra
