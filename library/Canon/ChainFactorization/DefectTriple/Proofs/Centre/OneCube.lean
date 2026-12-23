/-
Final pointed actions on the slice over a single cube.
-/
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.CubeCurrying
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.OneCubeLinear
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.SlicedComparisonFinal
import Canon.ChainFactorization.DefectTriple.Proofs.Centre.StandardTransport
import Canon.InfinityCat.TensorPresentable
import Canon.Lemmas.FactorizationHomology.CubeFamiliesMonoidal
import Canon.Lemmas.InfinityCat.AltSliceQuasicategory
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ComparisonSlices
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.PartFromComparisons
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.StandardExtension
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.UnitAction

/-!
# Final pointed actions on a single cube

Actions on a colour over one point are diagrams of a comma category of tensoring with it, under
the action of the unit.  When that category has final objects under each object, so have the
actions on standard families; for the power along the slice over one cube this gives a final
pointed action (Lurie, *Higher algebra*, 5.3.1.14 and 5.3.1.15).

## Main results

* `FieldTheoryResults.DefectTriple.exists_isStronglyFinal_standardActions_of_tensor`
* `FieldTheoryResults.DefectTriple.exists_isHomTerminal_pointedActions_singleCube`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat ChainFactorization FactorizationHomology

noncomputable section

namespace FieldTheoryResults.DefectTriple

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}} {Alg : Set (V _⦋0⦌)} {b : V _⦋0⦌}

/-- **Final actions on standard families from a linear tensor.**  If the pairs with an algebra
colour are presentable, the colours over one point have small fillers and tensoring with `b`
keeps contractible colimits, the actions on `b` on standard families have a final one. -/
theorem exists_isStronglyFinal_standardActions_of_tensor (hq : IsSymmetricMonoidal q)
    (hAlg : IsPushforwardClosed q Alg) (h0 : ∀ x, q.app _ x = NFin.pt 0 → x ∈ Alg)
    (hb : q.app _ b = NFin.pt 1)
    [Quasicategory (actionPairs q Alg b : SSet.{u})]
    (hP : InfinityCat.IsPresentable.{w} (actionPairs q Alg b : SSet.{u}))
    (hD : HasSmallFillers.{w} (InfinityCat.fibre q (NFin.pt 1) : SSet.{u}))
    (hG : ∀ K : SSet.{u}, (∀ n, Small.{w} (K.obj n)) → Canon.IsWeakEquivalence (toPt_o K) →
      PreservesColimitsOfShape K (actionPairs.tensor q Alg b)) :
    ∃ z : (standardActions q Alg b : SSet.{u}) _⦋0⦌, IsStronglyFinal z := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory (InfinityCat.fibre q (NFin.pt 1) : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨F₀, hF₀⟩ := exists_isUnitAction hc hb
  exact exists_isStronglyFinal_standardActions hq hAlg h0
    (exists_isStronglyFinal_partActions_of_comparisons hc hF₀
      (exists_isStronglyFinal_comparisons hc hAlg h0 hb hF₀
        (exists_isStronglyFinal_altSlice_overObjects hP hD _ hG _)))

section SingleCube

variable {O V' : SSet.{u}} {q' : V' ⟶ NFin.{u}} {β : O ⊗ NFin.{u} ⟶ NFin.{u}}

/-- A diagram over no points sends all edges to coCartesian edges. -/
theorem mem_markedVertices_of_pt_zero (hq : IsSymmetricMonoidal q') (M : Set (O _⦋1⦌))
    (hβ : ∀ o, β.app (op ⦋0⦌) (o, NFin.pt 0) = NFin.pt 0) (x : (powers q' β) _⦋0⦌)
    (hx : (powers.proj q' β).app _ x = NFin.pt 0) : x ∈ markedVertices q' β M := fun e _ => by
  refine hq.isCoCartesianEdge_of_target_zero ?_
  refine (congrArg (q'.app _) (δ_naturality_apply (powers.eval q' β) 0 _).symm).trans ?_
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (powers.eval_comp q' β) _) _).trans ?_
  refine Eq.trans ?_ (hβ (O.δ 0 e))
  refine congrArg (β.app (op ⦋0⦌)) (Prod.ext rfl ?_)
  exact (congrArg ((powers.proj q' β).app _) (δ_comp_σ_self_apply (i := 0) x)).trans hx

end SingleCube

/-- The smash product with no points has no points. -/
theorem smashPairing_pt_zero {O : SSet.{u}} (p : O ⟶ NFin.{u}) (o : O _⦋0⦌) :
    (smashPairing p).app (op ⦋0⦌) (o, NFin.pt 0) = NFin.pt 0 :=
  ComposableArrows.ext₀ (ULift.ext _ _ (Nat.zero_mul _))

/-- **Pointed actions on the slice over one cube have a final one.** -/
theorem exists_isHomTerminal_pointedActions_singleCube (d : ℕ) {κ : Cardinal.{0}}
    {C : SymmetricMonoidalInfinityCategory.{1}} (hC : C.IsTensorPresentable κ)
    {B : (cubeFamilies.{1} d : SSet.{1}) ⟶ C.total}
    (hB : IsSymMonFunctor (cubeFamilies.proj.{1} d) C.proj B)
    (s : (Δ[0] : SSet.{1}) ⟶ (singleCubes.{1} d : SSet.{1}))
    (hs : ∀ x, (cubeFamilies.proj.{1} d).app _ (s.app _ x).1 = NFin.pt 1) :
    ∃ z, IsHomTerminal (pointedActions (cubeFamilies.proj.{1} d) C.proj
      (altSlice.forget s ≫ (singleCubes.{1} d).ι)
      (inertOver (cubeFamilies.proj.{1} d) (altSlice.forget s ≫ (singleCubes.{1} d).ι))
      Set.univ B : SSet.{1}) z := by
  let p := cubeFamilies.proj.{1} d
  let t : altSlice s ⟶ (cubeFamilies.{1} d : SSet.{1}) :=
    altSlice.forget s ≫ (singleCubes.{1} d).ι
  have := quasicategory_cubeFamilies.{1} d
  have : Quasicategory (singleCubes.{1} d : SSet.{1}) := quasicategory_fullSubcomplex _
  let β := smashPairing (t ≫ p)
  let N := inertOver p t
  let q' := markedPowers.proj C.proj β N
  let Alg : Set ((markedPowers C.proj β N : SSet.{1}) _⦋0⦌) :=
    {x | x.1 ∈ markedVertices C.proj β Set.univ}
  have hq : IsSymmetricMonoidal C.proj := C.isSymmetricMonoidal
  have hc := hq.isCoCartesianFibration
  have hq' : IsSymmetricMonoidal q' :=
    isSymmetricMonoidal_markedPowers hq (isPartitionFamily_braiding_smashProj _)
  obtain ⟨b, hb, hbB⟩ := exists_markedPowers_vertex (q := C.proj) (β := β) (M := N)
    (NFin.pt 1) (t ≫ B)
    (by rw [Category.assoc, hB.1, lift_const_smashPairing]) fun e he => hB.2 _ he
  have hAlg : IsPushforwardClosed q' Alg := isPushforwardClosed_markedPowers_univ hc
  have h0 : ∀ x, q'.app _ x = NFin.pt 0 → x ∈ Alg := fun x hx =>
    mem_markedVertices_of_pt_zero hq _ (smashPairing_pt_zero _) x.1 hx
  have : Quasicategory (actionPairs q' Alg b : SSet.{1}) :=
    have := hq'.isCoCartesianFibration.1
    have : Quasicategory NFin.{1} := inferInstanceAs (Quasicategory (nerve FinPtd.{1}))
    quasicategory_relativeSections
  obtain ⟨hP, hD, hG⟩ := exists_linear_actionPairs d hC s hs t rfl b hb
  exact exists_isHomTerminal_pointedActions_of_standardActions hq
    (isCoCartesianFibration_cubeFamilies.{1} d).1 Set.univ b hb hbB
    (exists_isStronglyFinal_standardActions_of_tensor hq' hAlg h0 hb hP hD hG)

end FieldTheoryResults.DefectTriple

end
