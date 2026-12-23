/-
Restriction of locally constant algebras to families of basic intervals.
-/
import Canon.FactorizationHomology.IntervalAlgebra.LocallyConstantAlgebras
import Canon.Lemmas.FactorizationHomology.AssocRL.ComponentValues
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Free.PairTransport

/-!
# Restriction of locally constant algebras to families of basic intervals

Restriction is an equivalence from the ∞-category of locally constant algebras on `J` to that of the
maps on families of basic intervals of `J` that send inert morphisms to coCartesian edges.

## Main definitions and results

* `ComparisonTheorems.IntervalAlgebra.intervalMaps J q`: the ∞-category of these maps.
* `ComparisonTheorems.IntervalAlgebra.exists_isEquivalence_discs`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra

variable (J : Set ℝ) {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1})

/-- The ∞-category of the maps over pointed finite sets, from families of basic intervals of `J`,
that send inert morphisms to coCartesian edges. -/
abbrev intervalMaps : ((ihom (nerve (IntervalFam.{u} J))).obj V).Subcomplex :=
  fullSections q (IntervalFam.discs J ≫ (IntervalOp J).2)
    {x | SendsInert q ((homVertexEquiv _ V).symm x)}

variable [hq : IsSymmetricMonoidal q]

/-- The locally constant algebras are the maps over pointed finite sets with two properties. -/
theorem locallyConstantAlgebras_eq :
    locallyConstantAlgebras J q = fullSections q (IntervalOp J).2
      {x | IsSymMonFunctor (IntervalOp J).2 q ((homVertexEquiv _ V).symm x) ∧
        IsLocallyConstant J ((homVertexEquiv _ V).symm x)} := by
  rw [locallyConstantAlgebras, FunTensor, inf_assoc]
  refine congrArg _ (Subfunctor.ext (funext fun Δ => Set.ext fun x => ?_))
  exact ⟨fun h v => ⟨h.1 v, h.2 v⟩, fun h => ⟨fun v => (h v).1, fun v => (h v).2⟩⟩

/-- **Restriction to the families of basic intervals is an equivalence** from the locally constant
algebras on `J`. -/
theorem exists_isEquivalence_discs :
    ∃ i : (locallyConstantAlgebras J q : SSet.{u + 1}) ⟶ (intervalMaps J q : SSet.{u + 1}),
      i ≫ (intervalMaps J q).ι = (locallyConstantAlgebras J q).ι ≫
          (MonoidalClosed.pre (IntervalFam.discs J)).app V ∧ IsEquivalence i := by
  have hN : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have hin := hq.isCoCartesianFibration.1
  have : Mono (IntervalFam.discs.{u} J) :=
    (SplitMono.mk (componentsMap J) (discs_comp_componentsMap J)).mono
  rw [locallyConstantAlgebras_eq]
  refine FieldTheoryResults.DefectTriple.exists_fullSections_transport hq.isCoCartesianFibration
    (IntervalOp J).2 (fun T => IsSymMonFunctor (IntervalOp J).2 q T ∧ IsLocallyConstant J T)
    (j := IntervalFam.discs J) (σ := componentsMap J) (H := nerveHomotopy (counit J))
    (H₁ := fst _ _)
    (ι₀_nerveHomotopy (counit J)) (ι₁_nerveHomotopy (counit J))
    (discs_whiskerRight_nerveHomotopy_counit J).symm (SendsInert q)
    (fun T _ hT _ _ _ => isCoCartesianEdge_discs hq hT.1 hT.2)
    (fun T _ hT => isCoCartesianEdge_component_counit hT.1) (fun F _ _ x => ?_)
    fun F L _ hF hL₀ hLq hL => ⟨isSymMonFunctor_end hq.isCoCartesianFibration hF hL₀ hLq hL,
      isLocallyConstant_end hq.isCoCartesianFibration hF hL₀ hLq hL⟩
  exact (congrArg (IsCoCartesianEdge q) (component_fst_comp F x)).mpr (isCoCartesianEdge_σ hin _)

end ComparisonTheorems.IntervalAlgebra

end
