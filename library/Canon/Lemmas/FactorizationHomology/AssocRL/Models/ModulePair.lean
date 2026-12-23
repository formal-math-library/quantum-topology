/-
Pairs of modules over an E₁-algebra and algebras over AssocRL.
-/
import Canon.Lemmas.FactorizationHomology.AssocRL.ComponentValues
import Canon.Lemmas.FactorizationHomology.AssocRL.Models.Localization
import Canon.Lemmas.FactorizationHomology.AssocRL.Reparam
import Canon.Lemmas.InfinityCat.CoCartesianEdgesEquivalentOver
import Canon.Lemmas.InfinityCat.RelativeLocalization.FibreLift

/-!
# Pairs of modules and algebras over `AssocRL`

Every locally constant algebra on `[-1, 1]` comes from an algebra over `AssocRL`, and the latter
gives the algebra on the line of which the former is a pair of modules.

## Main results

* `ComparisonTheorems.IntervalAlgebra.exists_isAlgebraOf`
* `ComparisonTheorems.IntervalAlgebra.IsAlgebraOf.isModulePair_reparam_comp`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Set
open InfinityCat FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra

open AssocRL.Operators

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {J : Set ℝ}

/-- An identity of operators is inert. -/
theorem isInert_eqToHom {X Y : AssocRL.Operators.{u}} (e : X = Y) : IsInert (eqToHom e) := by
  subst e
  exact ⟨fun j => ⟨j, rfl, fun _ h => Option.some_injective _ h⟩,
    fun i j h => congrArg X.colour (Option.some_injective _ h)⟩

/-- A locally constant algebra inverts the isotopies of families of basic intervals. -/
theorem isInvertibleEdge_discs (hq : IsSymmetricMonoidal q) {T : (IntervalOp.{u} J).1 ⟶ V}
    (hT : IsSymMonFunctor (IntervalOp J).2 q T) (hT' : IsLocallyConstant J T)
    {e : (nerve (IntervalFam.{u} J)) _⦋1⦌} (he : nerveEdges (isotopies J) e) :
    V.IsInvertibleEdge ((IntervalFam.discs J ≫ T).app _ e) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨h, hf⟩ : isotopies J f := he
  have hb : q.app _ ((IntervalFam.discs J ≫ T).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ (forget.map f.1) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hT.1 (op ⦋1⦌)) _).trans
      (nerveMap_app_mk₁ (IntervalFam.toOperators J ⋙ forget) f)
  have : IsIso f.1 := hf ▸ inferInstance
  refine IsCoCartesianEdge.isInvertibleEdge_of_base hq.isCoCartesianFibration.1 (Edge.mk' _)
    (isCoCartesianEdge_discs hq hT hT' (hf ▸ isInert_eqToHom h)) ?_
  exact (congrArg NFin.{u + 1}.IsInvertibleEdge hb).mpr (isInvertibleEdge_nerve_mk₁ _)

/-- Every map is equivalent to itself over the base of a coCartesian fibration. -/
theorem areNaturallyEquivalentOver_refl (hq : IsCoCartesianFibration q) {X : SSet.{u + 1}}
    (F : X ⟶ V) : AreNaturallyEquivalentOver q F F :=
  (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).2
    ⟨_, CatTransfer.isVerticalHomotopy_const hq F, ι₀_fst_assoc _ _, ι₁_fst_assoc _ _⟩

variable [IsSymmetricMonoidal q]

/-- **Every locally constant algebra on `[-1, 1]` comes from an algebra over `AssocRL`.** -/
theorem exists_isAlgebraOf {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}
    (hT : IsSymMonFunctor (IntervalOp (Icc (-1 : ℝ) 1)).2 q T)
    (hT' : IsLocallyConstant (Icc (-1 : ℝ) 1) T) : ∃ S, IsAlgebraOf (Icc (-1) 1) q S T := by
  have hq : IsSymmetricMonoidal q := inferInstance
  have : Quasicategory assocRL.{u + 1}.1 :=
    inferInstanceAs (Quasicategory (nerve AssocRL.Operators.{u + 1}))
  obtain ⟨S, hS, h⟩ := exists_extension_over_of_isLocalizationAt (I := FinPtd.{u + 1})
    (q := assocRL.2) hq.isCoCartesianFibration isLocalizationAt_toOperators
      (fun _ he => isInvertibleEdge_discs hq hT hT' he)
        (congrArg (IntervalFam.discs _ ≫ ·) hT.1).symm
  refine ⟨S, isOperadMap_of_isCoCartesianEdge_toOperators hS fun f hf => ?_, hT, hT', h⟩
  exact (h.isCoCartesianEdge_app_iff hq.isCoCartesianFibration _).2
    (isCoCartesianEdge_discs hq hT hT' hf)

variable {S S' : assocRL.{u + 1}.1 ⟶ V} {T T' : (IntervalOp.{u} J).1 ⟶ V}

/-- **The locally constant algebra that `S` gives is unique** up to equivalence, and equivalent
algebras over `AssocRL` give equivalent ones. -/
theorem IsAlgebraOf.areNaturallyEquivalentOver (h : IsAlgebraOf J q S T)
    (h' : IsAlgebraOf J q S' T') (e : AreNaturallyEquivalentOver q S S') :
    AreNaturallyEquivalentOver q T T' := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  exact areNaturallyEquivalentOver_of_discs hq h.2.1 h'.2.1
    (CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_symm hq h.2.2.2)
      (CatTransfer.areNaturallyEquivalentOver_trans hq
        (CatTransfer.areNaturallyEquivalentOver_comp_left
          (nerveMap (IntervalFam.toOperators J)) e) h'.2.2.2))

/-- A locally constant algebra that is equivalent to the one that `S` gives is one that `S`
gives. -/
theorem IsAlgebraOf.of_equivalent (h : IsAlgebraOf J q S T)
    (hT : IsSymMonFunctor (IntervalOp J).2 q T') (hT' : IsLocallyConstant J T')
    (e : AreNaturallyEquivalentOver q T T') : IsAlgebraOf J q S T' :=
  ⟨h.1, hT, hT', CatTransfer.areNaturallyEquivalentOver_trans
    (IsSymmetricMonoidal.isCoCartesianFibration (p := q)) h.2.2.2
      (CatTransfer.areNaturallyEquivalentOver_comp_left _ e)⟩

/-- The algebra on `[-1, 1]` that `S` gives is a pair of modules over its restriction to the
line. -/
theorem IsAlgebraOf.isModulePair_reparam_comp {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}
    (h : IsAlgebraOf (Icc (-1) 1) q S T) (φ : ℝ ≃o Ioo (-1 : ℝ) 1) :
    IsModulePair q (reparam φ ≫ T) T := by
  have hq : IsSymmetricMonoidal q := inferInstance
  have hB := h.reparam_comp φ
  exact ⟨⟨hq, hB.2.1, hB.2.2.1⟩, ⟨hq, h.2.1, h.2.2.1⟩, φ,
    areNaturallyEquivalentOver_refl hq.isCoCartesianFibration _⟩

/-- **The `E₁`-algebras over which the algebra on `[-1, 1]` that `S` gives is a pair of modules**
are the algebras on the line that `S` gives. -/
theorem IsAlgebraOf.isModulePair_iff {T : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}
    (h : IsAlgebraOf (Icc (-1) 1) q S T) {B : (IntervalOp.{u} univ).1 ⟶ V} :
    IsModulePair q B T ↔ IsAlgebraOf univ q S B := by
  have hq : IsSymmetricMonoidal q := inferInstance
  constructor
  · rintro ⟨hB, -, φ, e⟩
    exact (h.reparam_comp φ).of_equivalent hB.2.1 hB.2.2
      (CatTransfer.areNaturallyEquivalentOver_symm hq.isCoCartesianFibration e)
  · intro hB
    let φ := orderIsoIooNegOneOne ℝ
    exact ⟨⟨hq, hB.2.1, hB.2.2.1⟩, ⟨hq, h.2.1, h.2.2.1⟩, φ,
      hB.areNaturallyEquivalentOver (h.reparam_comp φ)
        (areNaturallyEquivalentOver_refl hq.isCoCartesianFibration S)⟩

/-- **Algebras over `AssocRL` are equivalent** when the algebras on `[-1, 1]` that they give are. -/
theorem IsAlgebraOf.equivalent_of_equivalent {T T' : (IntervalOp.{u} (Icc (-1 : ℝ) 1)).1 ⟶ V}
    (h : IsAlgebraOf (Icc (-1) 1) q S T) (h' : IsAlgebraOf (Icc (-1) 1) q S' T')
    (e : AreNaturallyEquivalentOver q T T') : AreNaturallyEquivalentOver q S S' := by
  have hq := IsSymmetricMonoidal.isCoCartesianFibration (p := q)
  exact areNaturallyEquivalentOver_of_toOperators (h.1.1.trans h'.1.1.symm)
    (CatTransfer.areNaturallyEquivalentOver_trans hq h.2.2.2
      (CatTransfer.areNaturallyEquivalentOver_trans hq
        (CatTransfer.areNaturallyEquivalentOver_comp_left _ e)
          (CatTransfer.areNaturallyEquivalentOver_symm hq h'.2.2.2)))

end ComparisonTheorems.IntervalAlgebra

end
