/-
Duals of finite conformal nets by defects, and by defects with all maps injective.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.AdjunctionWitnesses
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.Duality
import Canon.Lemmas.FieldTheoryResults.ConformalNets.Isotony.Summands
import Canon.Lemmas.FieldTheoryResults.ConformalNets.SmallExamples
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFiniteNet
import Canon.FieldTheoryResults.ConformalNets.Units

/-!
# Duals of finite conformal nets by defects

The isotony axiom makes the maps of a defect injective on genuinely bicoloured intervals. On white
and on black intervals they may have kernels, and they have to: every finite conformal net has a
dual by defects, but one by defects with all maps injective only if it is irreducible.

## Main results

* `FieldTheoryResults.ConformalNets.Defect.exists_dual_and_not_isFullyIsotonic`: every finite net has a dual
  by defects, and some nonzero one has none by defects with all maps injective.
* `FieldTheoryResults.ConformalNets.Defect.exists_isFullyIsotonic_dual_iff`: the nets that have one.
-/

open VonNeumannAlgebra VonNeumannAlgebra.Plane ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- An algebra on a nonzero space is not zero. -/
theorem nontrivial_elements (M : VonNeumannAlgCat.{0}) [Nontrivial M.space] :
    Nontrivial M.Elements :=
  ⟨1, 0, fun h => one_ne_zero (α := M.space →L[ℂ] M.space) (congrArg Subtype.val h)⟩

/-- **The evaluation and the coevaluation of a nonzero irreducible net have all maps injective.** -/
theorem isFullyIsotonic_of_isEvaluation {A T : Net} (h : A.IsIrreducible)
    (hA : ∀ I, Nontrivial (A.alg I).space) {τ : Net.TensorProduct A A.reverse T}
    {r : BicolouredNet T Net.trivial} {s : BicolouredNet Net.trivial T}
    (hr : Net.IsEvaluation τ r) (hs : Net.IsCoevaluation τ.swap s) :
    r.IsFullyIsotonic ∧ s.IsFullyIsotonic := by
  have hirr := isIrreducible_of_tensorProduct τ h h.reverse
  have htriv := SmallExamples.trivial_summand.2.1
  let I := BiInterval.standard
  have hK : Nontrivial (Net.trivial.alg I.oriented).Elements :=
    have : Nontrivial (Net.trivial.alg I.oriented).space := inferInstanceAs (Nontrivial ℂ)
    nontrivial_elements _
  constructor
  · obtain ⟨e, -⟩ := hr
    have : Nontrivial ((BicolouredNet.identity A).alg I.mirrorWhite).space := hA _
    have := Net.nontrivial_of_hom (e I)
    exact (BicolouredNet.isFullyIsotonic_iff_nontrivial hirr htriv (.inr hK) I).2
      (nontrivial_elements _)
  · obtain ⟨e, -⟩ := hs
    have : Nontrivial ((BicolouredNet.identity A).alg I.mirrorBlack).space := hA _
    have := Net.nontrivial_of_hom (e I)
    exact (BicolouredNet.isFullyIsotonic_iff_nontrivial htriv hirr (.inl hK) I).2
      (nontrivial_elements _)

/-- **Every finite conformal net has a dual by defects.** If it is irreducible and not zero, these
defects have all maps injective. -/
theorem FiniteNet.exists_isDuality (A : FiniteNet) :
    ∃ (B T : FiniteNet) (τ : Net.TensorProduct A.net B.net T.net)
      (σ : Net.TensorProduct B.net A.net T.net) (r : Defect T FiniteNet.trivial)
      (s : Defect FiniteNet.trivial T), Net.IsDuality τ σ r.net s.net ∧
        (A.net.IsIrreducible → (∀ I, Nontrivial (A.net.alg I).space) →
          r.net.IsFullyIsotonic ∧ s.net.IsFullyIsotonic) := by
  obtain ⟨T, τ, r, s, -, -, -, -, -, -, -, -, ⟨hr, hs, hT⟩, ⟨hr', hs', -⟩, -⟩ :=
    exists_separable_adjunctions A.isConformal A.isFinite
  exact ⟨⟨A.net.reverse, A.isConformal.reverse, A.isFinite.reverse⟩,
    ⟨T, hT, isFinite_tensorProduct τ A.isConformal A.isFinite A.isConformal.reverse
      A.isFinite.reverse⟩, τ, τ.swap, ⟨r, hr'.1, hr'.2⟩, ⟨s, hs'.1, hs'.2⟩,
    A.isConformal.isDuality hr hs, fun h hA => isFullyIsotonic_of_isEvaluation h hA hr hs⟩

/-- **Of the nonzero finite conformal nets exactly the irreducible ones have a dual by defects with
all maps injective**, also those of white and of black intervals. -/
theorem Defect.exists_isFullyIsotonic_dual_iff (A : FiniteNet)
    (hA : ∀ I, Nontrivial (A.net.alg I).space) :
    (∃ (B T T' : FiniteNet) (τ : Net.TensorProduct A.net B.net T.net)
      (σ : Net.TensorProduct B.net A.net T'.net) (r : Defect T FiniteNet.trivial)
      (s : Defect FiniteNet.trivial T'), Net.IsDuality τ σ r.net s.net ∧
        r.net.IsFullyIsotonic ∧ s.net.IsFullyIsotonic) ↔ A.net.IsIrreducible := by
  constructor
  · rintro ⟨B, T, T', τ, σ, r, s, h, hr, hs⟩
    exact h.1.isIrreducible A.isConformal A.isFinite T.isConformal hr hs
  · intro h
    obtain ⟨B, T, τ, σ, r, s, hd, hi⟩ := A.exists_isDuality
    exact ⟨B, T, T, τ, σ, r, s, hd, hi h hA⟩

/-- **Duals need defects that are not injective on white and on black intervals.** Every finite
conformal net has a dual by defects. This would fail if the maps of white and of black intervals had
to be injective too: some nonzero finite conformal net has no dual by such defects. -/
theorem Defect.exists_dual_and_not_isFullyIsotonic :
    (∀ A : FiniteNet, ∃ (B T T' : FiniteNet) (τ : Net.TensorProduct A.net B.net T.net)
      (σ : Net.TensorProduct B.net A.net T'.net) (r : Defect T FiniteNet.trivial)
      (s : Defect FiniteNet.trivial T'), Net.IsDuality τ σ r.net s.net) ∧
    ∃ A : FiniteNet, (∀ I, Nontrivial (A.net.alg I).space) ∧
      ∀ (B T T' : FiniteNet) (τ : Net.TensorProduct A.net B.net T.net)
        (σ : Net.TensorProduct B.net A.net T'.net) (r : Defect T FiniteNet.trivial)
        (s : Defect FiniteNet.trivial T'), Net.IsDuality τ σ r.net s.net →
          ¬(r.net.IsFullyIsotonic ∧ s.net.IsFullyIsotonic) := by
  refine ⟨fun A => ?_, ⟨SmallNets.twoPointNet, SmallExamples.isConformal_twoPointNet,
    SmallExamples.isFinite_twoPointNet⟩, fun _ => inferInstanceAs (Nontrivial Space),
    fun B T T' τ σ r s h hi => ?_⟩
  · obtain ⟨B, T, τ, σ, r, s, hd, -⟩ := A.exists_isDuality
    exact ⟨B, T, T, τ, σ, r, s, hd⟩
  · -- the projection onto the first coordinate is central, but no scalar
    have hA := h.1.isIrreducible SmallExamples.isConformal_twoPointNet
      SmallExamples.isFinite_twoPointNet T.isConformal hi.1 hi.2
    obtain ⟨c, hc⟩ := (Set.ext_iff.1 (hA ⟨0, 1, one_pos⟩).inter_commutant first).1
      ⟨first_mem_diag, mem_commutant_iff.2 fun g hg =>
        congrArg Subtype.val (diag_mul_comm ⟨g, hg⟩ ⟨first, first_mem_diag⟩)⟩
    exact first_mul_lift_ne (hc ▸ Algebra.commutes c lift)

end FieldTheoryResults.ConformalNets

end
