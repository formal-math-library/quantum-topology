import Canon.Bridge.Proofs.Stendhal.ActionClasses
import Canon.Bridge.Proofs.Stendhal.ActionHypotheses
import Canon.Bridge.Proofs.Stendhal.GeneralLift
import Canon.Bridge.Proofs.Stendhal.GeneralStepIso
import Canon.KLR.TensorProductAction.Statements

/-!
# Webster's tensor product algebras categorify tensor products: proof

The representation is assembled in `exists_representation_of_restriction_step` from the lift
`Canon.Stendhal.Components.gradedLift` of the generators of the 2-category to the graded modules
of weight `μ` over the towers of algebras; the classes in the Grothendieck groups are those of
`exists_bijective_k0_induction_restriction`.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory

open scoped TensorProduct

namespace KLR

namespace TensorProductAlgebra

open QuantumGroup QuantumGroup.IntegrableModule KacMoody

/-- Webster, Theorem B: the finite-dimensional graded modules over the tensor product algebras
carry an action of the categorified quantum group, and their Grothendieck group is the integral
form of the tensor product.

Route: in place of double Stendhal diagrams and their Morita equivalence with `T^λ` (Lemma 4.29,
Theorems 4.30 and 4.31), restriction and coinduction along an added black strand act on the
modules over all contents and satisfy Rouquier's conditions colour set by colour set
(`Canon.Stendhal.Components.action`), so by Brundan's theorem the relations of `U` vanish there
(`Canon.Stendhal.Components.kills_gradedLift`), which gives the representation; the description
of the generators as induction and shifted restriction (Figure 1) is
`KacMoody.exists_normalised_identification` with
`Canon.Stendhal.Components.weightStepIso`. The Grothendieck group is Theorem 4.38,
`Canon.exists_tensorProductDecategorification_proved`, read for these modules, with the classes
of induced and restricted ones, in
`KLR.TensorProductAlgebra.exists_bijective_k0_induction_restriction`; there an inverse over `ℚ(q)`
takes the place of the count of indecomposable modules by crystals (Lauda–Vazirani). -/
theorem exists_strictPseudofunctor_and_bijective_k0_proved {I : Type u} [DecidableEq I] {X : Type w}
    [AddCommGroup X] (C : CartanDatum I) (W : WeightLattice C X)
    {k : Type v} [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
    [hQ : Fact (IsParameterPolynomials C Q)] (t : I → I → kˣ) (c : X → I → kˣ) {l : ℕ}
    (lam : Fin l → X) (hW : LinearIndependent ℤ W.root)
    (ht : ∀ i j, i ≠ j →
      MvPolynomial.coeff (Finsupp.single (0 : Fin 2) (-C.cartan i j).toNat) (Q i j) = (t i j : k))
    (ht₁ : ∀ i, t i i = 1) (hc : ∀ μ i j, c (μ + W.root j) i = t i j * c μ i)
    (hlam : ∀ m, W.IsDominant (lam m)) :
    let α := W.root
    let h := W.coroot
    haveI : Fact (IsBubbleCompatible α h Q c) :=
      ⟨isBubbleCompatible_of_scalars W.coroot_root ht ht₁ hc⟩
    letI := U.grading k α h Q c C W.coroot_root hQ.out.diag
      fun i j _ => hQ.out.isWeightedHomogeneous_pairing i j
    let n := fun (m : Fin l) (i : I) => (h i (lam m)).toNat
    let 𝒜 := fun ν : Multiset I => grading C.pairing (fun i => (C.d i : ℤ)) Q n ν
    let F := fun (ν : Multiset I) (i : I) => induction C.pairing (fun i => (C.d i : ℤ)) Q n ν i
    let E := fun (ν : Multiset I) (i : I) => restriction C.pairing (fun i => (C.d i : ℤ)) Q n ν i
    let ι := fun ν : Multiset I => (GradedModuleCatB.isFiniteDimensional k (𝒜 ν)).ι
    let O := fun μ : X =>
      (⟨U.obj k α h Q c μ⟩ : Shifted (KacMoody.U k α h Q c))
    let wt := fun ν : Multiset I => ∑ m, lam m - (ν.map α).sum
    let _ : ∀ a b : Shifted (KacMoody.U k α h Q c), Linear k (a ⟶ b) := fun _ _ =>
      { homModule := fun f g =>
          letI : SMul k (f ⟶ g) := ⟨fun r x => ⟨r • x.1, U.smul_mem_deg r x.2⟩⟩
          Function.Injective.module k (AddSubgroup.subtype _) Subtype.val_injective fun _ _ => rfl
        smul_comp := fun _ _ _ r x y => Subtype.ext (Linear.smul_comp _ _ _ r x.1 y.1)
        comp_smul := fun _ _ _ x r y => Subtype.ext (Linear.comp_smul _ _ _ x.1 r y.1) }
    (∃ Φ : Bicategory.LinearRepresentation.{_, _, _, max u v, max u v + 1} k
        (Shifted (KacMoody.U k α h Q c)),
      let V := fun μ : X => Φ.obj (O μ)
      ∃ e : ∀ (μ : X) (ν : Multiset I), wt ν = μ →
        (V μ ≌ (GradedModuleCatB.isFiniteDimensional k (𝒜 ν)).FullSubcategory),
      let R := fun (μ μ' : X) (f : O μ ⟶ O μ') (ν ν' : Multiset I) (hν : wt ν = μ)
          (hν' : wt ν' = μ') =>
        (e μ ν hν).inverse ⋙ (Φ.map f).toFunctor ⋙ (e μ' ν' hν').functor ⋙ ι ν'
      (∀ μ : X, (∀ ν : Multiset I, wt ν ≠ μ) → Nonempty (V μ ≌ Discrete PUnit.{1})) ∧
      (∀ (μ μ' : X) (i : I) (hμ : μ - α i = μ') (ν : Multiset I) (hν : wt ν = μ)
          (hν' : wt (ν + ({i} : Multiset I)) = μ'),
        Nonempty (R μ μ' (Shifted.shift (U.F k α h Q c i μ μ' hμ) 0) ν _ hν hν' ≅
          ι ν ⋙ F ν i)) ∧
      (∀ (μ μ' : X) (i : I) (hμ : μ + α i = μ') (ν : Multiset I)
          (hν : wt (ν + ({i} : Multiset I)) = μ) (hν' : wt ν = μ'),
        Nonempty (R μ μ' (Shifted.shift (U.E k α h Q c i μ μ' hμ) 0) _ ν hν hν' ≅
          ι (ν + ({i} : Multiset I)) ⋙ E ν i)) ∧
      (∀ (μ : X) (a : ℤ) (ν : Multiset I) (hν : wt ν = μ),
        Nonempty (R μ μ (Shifted.shift (𝟙 (U.obj k α h Q c μ)) a) ν ν hν hν ≅
          ι ν ⋙ shiftFunctor (GradedModuleCatB (𝒜 ν)) a)) ∧
      ∀ (μ : X) (ν : Multiset I) (hν : wt ν = μ),
        ∃ _ : (e μ ν hν).functor.Additive, (e μ ν hν).functor.Linear k) ∧
    ∃ η : ∀ ν, KTheory.GradedK0 (𝒜 ν) →+ piTensorIntegralForm W lam hlam,
      Function.Bijective (DirectSum.toAddMonoid η) ∧
      (∀ ν x, (η ν ((LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • x) :
          ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
        (RatFunc.X : RatFunc ℚ) • (η ν x : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m))) ∧
      (∀ (ν : Multiset I) (i : I) (P : GradedModuleCatB (𝒜 ν))
          (hP : GradedModuleCatB.isFGProjective (𝒜 ν) P),
        ∃ hP' : GradedModuleCatB.isFGProjective (𝒜 (ν + ({i} : Multiset I))) ((F ν i).obj P),
          (η (ν + ({i} : Multiset I)) (KTheory.GradedK0.of _ hP') :
            ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
          piTensorF W lam hlam i (η ν (KTheory.GradedK0.of P hP))) ∧
      (∀ (ν : Multiset I) (i : I) (P : GradedModuleCatB (𝒜 (ν + ({i} : Multiset I))))
          (hP : GradedModuleCatB.isFGProjective (𝒜 (ν + ({i} : Multiset I))) P),
        ∃ hP' : GradedModuleCatB.isFGProjective (𝒜 ν) ((E ν i).obj P),
          (η ν (KTheory.GradedK0.of _ hP') : ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
          piTensorE W lam hlam i (η (ν + ({i} : Multiset I)) (KTheory.GradedK0.of P hP))) ∧
      (∀ (ν : Multiset I) (i : I) (x : KTheory.GradedK0 (𝒜 ν)), i ∉ ν →
        piTensorE W lam hlam i (η ν x) = 0) ∧
      ∀ s : StendhalTriple n (0 : Multiset I),
        (η 0 (KTheory.SplitK0.of (projModule C.pairing (fun i => (C.d i : ℤ)) Q n s)) :
          ⨂[RatFunc ℚ] m, IntegrableModule W (lam m) (hlam m)) =
        PiTensorProduct.tprod (RatFunc ℚ) fun m => vector W (lam m) (hlam m) := by
  have : Fact (IsBubbleCompatible W.root W.coroot Q c) :=
    ⟨isBubbleCompatible_of_scalars W.coroot_root ht ht₁ hc⟩
  intro α h n 𝒜 F E ι O wt _
  refine ⟨?_, exists_bijective_k0_induction_restriction (C := C) W Q lam hlam⟩
  have hw : Canon.Stendhal.Components.IsHighestWeight C n α h (∑ m, lam m) :=
    ⟨W.coroot_root, fun i => by
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ => (Int.toNat_of_nonneg (hlam m i)).symm⟩
  refine exists_representation_of_restriction_step
    (Canon.Stendhal.Components.kills_gradedLift (P := hQ.out.toOther) hw hQ.out.diag
      (fun i j => (hQ.out.symm i j).symm)
      (fun i j _ => hQ.out.isWeightedHomogeneous_pairing i j) t ht ht₁ c hc)
    (Canon.Stendhal.Components.isNaturalOn_gradedLift hw) hW hlam
    (Canon.Stendhal.Components.gradedLift_isGraded_iff hw)
    (fun μ hμ => Canon.Stendhal.Components.nonempty_equivalence_discretePUnit_of_forall_ne
      (Canon.Stendhal.Components.gradedLift_isGraded_iff hw) hμ)
    (fun i ν _ _ hx hx' hu s => ⟨Canon.Stendhal.Components.weightStepIso
      (Canon.Stendhal.Components.gradedLift_isGraded_iff hw) hW (fun _ _ _ _ _ _ => Iff.rfl)
      hx hx' hu s⟩)

end TensorProductAlgebra

end KLR
