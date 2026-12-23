/-
The algebras of one collar-gluing are equivalent.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Conical.CollarConstancyEdge
import Canon.Bridge.Proofs.FactorizationHomology.Conical.Theories.AlgebraExists
import Canon.Lemmas.Checks.CollarAlgebra.Proofs.Cocones

/-!
# The algebras of one collar-gluing are equivalent

The algebra of a collar-gluing is unique up to equivalence, and so is the cone of its inclusions.
So a functor satisfies excision when it takes one algebra of each collar-gluing to a relative tensor
product.

## Main results

* `Checks.CollarAlgebra.areNaturallyEquivalentOver_of_isCollarAlgebra`
* `Checks.CollarAlgebra.isExcisive_iff_exists`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial SSet Topology
  InfinityCat Set BManifold
open FactorizationHomology.IntervalOp (Fam Disc)

noncomputable section

namespace Checks.CollarAlgebra

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  {M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌} {f : C(Points M, ℝ)}
  {T T' : (FactorizationHomology.IntervalOp.{0} (Icc (-1 : ℝ) 1)).1 ⟶ mfldTensor B P}
  {d d' : nerve (Disc.{0} (Icc (-1 : ℝ) 1)) ⟶ altSliceOver (SSet.yonedaEquiv.symm M)}

/-- The algebra of a collar-gluing is given by preimages. -/
theorem isPreimages_of_isCollarAlgebra (hd : IsCollarAlgebra M f T d) :
    IsPreimages (fun x => f (memberPoint M x)) T d where
  exists_isMembers := by
    obtain ⟨G, hG⟩ := exists_functor_of_isByEmbeddings hd.2.2.2.2.1
    obtain ⟨a, rfl⟩ := exists_memberDiagram G (comp_indexFunctor_eq hd.2.1 hG)
    exact ⟨a, MemberDiagram.exists_members hG⟩
  comp_forget := hd.2.2.1
  exists_models := by
    obtain ⟨W, hW, h⟩ := exists_models_of_isByEmbeddings (downDiscs (Icc (-1 : ℝ) 1) ≫ d) (by
      obtain ⟨s, hs⟩ := hd.2.2.2.2.2.2
      exact ⟨downDiscs (Icc (-1 : ℝ) 1) ▷ Δ[1] ≫ s,
        congrArg (downDiscs (Icc (-1 : ℝ) 1) ▷ Δ[1] ≫ ·) hs⟩)
    refine ⟨W, fun U x => (hW U x).symm.trans ?_, ?_⟩
    · exact iff_of_eq (congrArg (memberPoint M x ∈ ·) (hd.2.2.2.1
        ((downDiscs (Icc (-1 : ℝ) 1)).app _ (nerveEquiv.symm U))))
    · exact congrArg (upDiscs (Icc (-1 : ℝ) 1) ▷ Δ[1] ≫ ·) h

variable [IsManifoldProperty P]

/-- **The algebra of a collar-gluing is unique up to equivalence.** -/
theorem areNaturallyEquivalentOver_of_isCollarAlgebra (hd : IsCollarAlgebra M f T d)
    (hd' : IsCollarAlgebra M f T' d') : AreNaturallyEquivalentOver (mfldTensor.proj B P) T T' :=
  (isPreimages_of_isCollarAlgebra hd).areNaturallyEquivalentOver
    (isPreimages_of_isCollarAlgebra hd')

variable {V : SSet.{1}} {q : V ⟶ NFin.{1}} [IsSymmetricMonoidal q] {F : mfldTensor B P ⟶ V}

/-- **Excision can be asked of one algebra of each collar-gluing.** -/
theorem isExcisive_iff_exists : IsExcisive B q F ↔ IsSymMonFunctor (mfldTensor.proj B P) q F ∧
    ∀ (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌) (f : C(Points M, ℝ)),
      IsCollarGluing M f → ∃ T d, IsCollarAlgebra M f T d ∧
        ∃ E : (FactorizationHomology.IntervalOp.{0} Set.univ).1 ⟶ V,
          FactorizationHomology.IsRelativeTensorProduct q E (T ≫ F)
            ((d ▷ Δ[1]) ≫ altSliceOver.cocone M ≫ (underlying (mfldTensor.proj B P)).ι ≫ F) := by
  refine and_congr_right fun hF => forall₃_congr fun M f hM => ⟨fun h => ?_, ?_⟩
  · obtain ⟨T, d, hd⟩ := exists_isCollarAlgebra M f hM
    exact ⟨T, d, hd, h T d hd⟩
  · rintro ⟨T, d, hd, E, hE⟩ T' d' hd'
    obtain ⟨-, j, X₀, φ, ψ, -⟩ := id hM
    exact ⟨_, (isPreimages_of_isCollarAlgebra hd).isRelativeTensorProduct hF
      (isPreimages_of_isCollarAlgebra hd') hE
        (isModulePair_collarAlgebra_comp hF hd' (isInvertibleEdge_map_inclEdge hM hd') ψ)⟩

end Checks.CollarAlgebra
