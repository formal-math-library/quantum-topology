/-
Pairs of modules over an E₁-algebra are algebras over AssocRL: proof.
-/
import Canon.Bridge.Proofs.InfinityCat.LocalizationOverNerve
import Canon.Lemmas.FactorizationHomology.AssocRL.DiscsRestriction
import Canon.Lemmas.FactorizationHomology.AssocRL.Models.ModulePair
import Canon.Lemmas.FurtherTheory.SetCentres.TwoCentres
import Canon.Lemmas.InfinityCat.UnitVertexMap
import Canon.FurtherNotions.ModulePairs.Statements

/-!
# Pairs of modules and algebras over `AssocRL`: proof

Algebras over `AssocRL` and locally constant algebras on `[-1, 1]` restrict to maps out of the
families of basic intervals of `[-1, 1]` that send inert morphisms to coCartesian edges.  Both
restrictions are equivalences of ∞-categories.

## Main results

* `ComparisonTheorems.IntervalAlgebra.exists_isEquivalence_toOperators`
* `ComparisonTheorems.IntervalAlgebra.exists_isEquivalence_locallyConstantAlgebras`
* `ComparisonTheorems.IntervalAlgebra.exists_equivalence_assocRL_algebras_proved`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite Set
open InfinityCat FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

attribute [local instance 1100] CategoryStruct.toQuiver

namespace ComparisonTheorems.IntervalAlgebra

open AssocRL.Operators

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}

/-- The maps that send inert morphisms to coCartesian edges invert the isotopies. -/
theorem SendsInert.isInvertibleEdge (hq : IsCoCartesianFibration q) {J : Set ℝ}
    {g : nerve (IntervalFam.{u} J) ⟶ V} (hg' : SendsInert q g)
    (hg : g ≫ q = nerveMap (IntervalFam.toOperators J) ≫ assocRL.2)
    {e : (nerve (IntervalFam.{u} J)) _⦋1⦌} (he : nerveEdges (isotopies J) e) :
    V.IsInvertibleEdge (g.app _ e) := by
  have hin := hq.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨h, hf⟩ : isotopies J f := he
  have : IsIso f.1 := hf ▸ inferInstance
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hin (Edge.mk' _)
    (hg' f (hf ▸ isInert_eqToHom h)) ?_
  refine (congrArg NFin.{u + 1}.IsInvertibleEdge
    ((congrArg (fun φ : _ ⟶ NFin.{u + 1} => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) hg).trans
      (nerveMap_app_mk₁ (IntervalFam.toOperators J ⋙ forget) f))).mpr ?_
  exact isInvertibleEdge_nerve_mk₁ (forget.map f.1)

variable (q) [hq : IsSymmetricMonoidal q]

/-- **Restriction to the families of basic intervals of `[-1, 1]`** is an equivalence from the
algebras over `AssocRL`. -/
theorem exists_isEquivalence_toOperators :
    ∃ i : (InfinityCat.operadAlgebras assocRL.2 q : SSet.{u + 1}) ⟶
        (intervalMaps (Icc (-1) 1) q : SSet.{u + 1}),
      i ≫ (intervalMaps (Icc (-1) 1) q).ι = (InfinityCat.operadAlgebras assocRL.2 q).ι ≫
        (MonoidalClosed.pre (nerveMap (IntervalFam.toOperators (Icc (-1) 1)))).app V ∧
      IsEquivalence i := by
  have hq' := hq.isCoCartesianFibration
  have := hq'.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  exact exists_isEquivalence_restriction_over (C := FinPtd.{u + 1}) (L := assocRL.1) hq'
    isLocalizationAt_toOperators assocRL.2
    {x | IsOperadMap assocRL.2 q ((homVertexEquiv _ V).symm x)}
    {x | SendsInert q ((homVertexEquiv _ V).symm x)}
    (fun g hg (h : SendsInert q ((homVertexEquiv _ V).symm _)) _ he => by
      rw [Equiv.symm_apply_apply] at h
      exact h.isInvertibleEdge hq' hg he)
    (fun S _ (hS : IsOperadMap _ q ((homVertexEquiv _ V).symm _)) => by
      rw [Equiv.symm_apply_apply] at hS
      refine (congrArg (SendsInert q) (Equiv.symm_apply_apply _ _)).mpr fun f hf => ?_
      exact isCoCartesianEdge_toOperators hS hf)
    (fun S g hS (hg : SendsInert q ((homVertexEquiv _ V).symm _)) e => by
      rw [Equiv.symm_apply_apply] at hg
      refine (congrArg (IsOperadMap _ q) (Equiv.symm_apply_apply _ S)).mpr ?_
      exact isOperadMap_of_isCoCartesianEdge_toOperators hS fun f hf =>
        (CatTransfer.isCoCartesianEdge_app_iff hq' e _).2 (hg f hf))

/-- **The algebras over `AssocRL` are equivalent to the locally constant algebras on `[-1, 1]`.** -/
theorem exists_isEquivalence_locallyConstantAlgebras :
    ∃ E : (InfinityCat.operadAlgebras assocRL.2 q : SSet.{u + 1}) ⟶
        locallyConstantAlgebras (Icc (-1 : ℝ) 1) q,
      IsEquivalence E ∧ ∀ S, IsAlgebraOf (Icc (-1) 1) q ((homVertexEquiv _ V).symm S.1)
        ((homVertexEquiv _ V).symm (E.app _ S).1) := by
  have := hq.isCoCartesianFibration.1
  obtain ⟨r, hr, hr'⟩ := exists_isEquivalence_toOperators q
  obtain ⟨d, hd, hX, hA, G, h₁, h₂⟩ := exists_isEquivalence_discs (Icc (-1) 1) q
  refine ⟨r ≫ G, hr'.comp ⟨hA, hX, d, h₂.symm, h₁.symm⟩, fun S => ?_⟩
  obtain ⟨K, K₀, K₁, hK⟩ := (h₂.comp_left r).symm
  have key := FurtherTheory.SetCentres.areNaturallyEquivalentOver_of_isInvertibleEdge (q := q)
    (intervalMaps (Icc (-1) 1) q).ι _ ((congrArg (Subcomplex.homOfLE inf_le_left ≫ ·)
      (fibre_ι_comp _ _)).trans (comp_const _ _)) (hK S)
  rw [δ_one_component, δ_zero_component, K₀, K₁] at key
  have h := ((r ≫ G).app _ S).2
  refine ⟨(vertex_mem_fullSubcomplex_iff _).1 S.2.2, (vertex_mem_fullSubcomplex_iff _).1 h.1.2,
    (vertex_mem_fullSubcomplex_iff _).1 h.2, ?_⟩
  exact (congrArg₂ (fun x y => AreNaturallyEquivalentOver q ((homVertexEquiv _ V).symm x)
    ((homVertexEquiv _ V).symm y)) (congrArg (fun f => f.app (op ⦋0⦌) S) hr)
      (congrArg (fun f => f.app (op ⦋0⦌) ((r ≫ G).app _ S)) hd)).mp key

/-- **Pairs of modules over an `E₁`-algebra are algebras over `AssocRL`.**

Route: follows Corollary 3.24 of the primer of Ayala and Francis, which rests on Lemma 3.20 and
Observation 3.22 there.  Both say that a family of disks amounts to its components with their kinds
and their order.  For families of basic intervals this is `isLocalizationAt_toOperators`, and that
the values on the components determine an algebra on disks is `exists_isEquivalence_discs`.
Departures: the source has spaces of embeddings of disks, here the disks form an ordinary operad
whose isotopies are inverted; the equivalence is made of two restrictions
(`exists_isEquivalence_toOperators`, `exists_isEquivalence_discs`) and not of factorization
homology; and the algebra on the line, which the source leaves out, comes from
`IsAlgebraOf.reparam_comp`. -/
theorem exists_equivalence_assocRL_algebras_proved {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1})
    [IsSymmetricMonoidal q] :
    (∃ E : (InfinityCat.operadAlgebras assocRL.2 q : SSet.{u + 1}) ⟶
        locallyConstantAlgebras (Set.Icc (-1 : ℝ) 1) q,
      IsEquivalence E ∧ ∀ S : (InfinityCat.operadAlgebras assocRL.2 q : SSet.{u + 1}) _⦋0⦌,
        IsAlgebraOf (Set.Icc (-1) 1) q ((SimplicialCategory.homEquiv' _ V).symm S.1)
          ((SimplicialCategory.homEquiv' _ V).symm (E.app _ S).1)) ∧
    (∀ S T, IsAlgebraOf (Set.Icc (-1) 1) q S T →
      (∀ x, IsUnitVertex (IntervalOp (Set.Icc (-1) 1)).2 x → IsUnitVertex q (T.app _ x)) ∧
        (∃ B, IsModulePair q B T) ∧ ∀ B, IsModulePair q B T ↔ IsAlgebraOf Set.univ q S B) ∧
    (∀ B T, IsModulePair q B T → ∃ S, IsAlgebraOf (Set.Icc (-1) 1) q S T) ∧
    ∀ S S' B B' T T', IsAlgebraOf (Set.Icc (-1) 1) q S T → IsAlgebraOf (Set.Icc (-1) 1) q S' T' →
      IsModulePair q B T → IsModulePair q B' T' → (AreNaturallyEquivalentOver q S S' ↔
        AreNaturallyEquivalentOver q B B' ∧ AreNaturallyEquivalentOver q T T') := by
  refine ⟨exists_isEquivalence_locallyConstantAlgebras q, fun S T h => ⟨fun x hx => hx.map h.2.1,
    ⟨_, h.isModulePair_reparam_comp (orderIsoIooNegOneOne ℝ)⟩, fun B => h.isModulePair_iff⟩,
    fun B T h => exists_isAlgebraOf h.2.1.2.1 h.2.1.2.2, fun S S' B B' T T' h h' hB hB' =>
      ⟨fun e => ⟨?_, h.areNaturallyEquivalentOver h' e⟩,
        fun e => h.equivalent_of_equivalent h' e.2⟩⟩
  exact (h.isModulePair_iff.1 hB).areNaturallyEquivalentOver (h'.isModulePair_iff.1 hB') e

end ComparisonTheorems.IntervalAlgebra

end
