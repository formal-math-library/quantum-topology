/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.ImageTransfer
import Canon.Lemmas.HQFT.StateSum.PatternIdentities

/-!
# State sums of the representatives in a finite model

A state sum with a functional of the values at the middles sees labels of the degrees of the
edges and states below the ranks only.  So for the representatives it is the sum of the finite
label model over any set of degrees that holds those of the edges.

## Main results

* `FieldTheoryResults.RimSystem.assignSum_map_values`: assignments of values from a smaller set.
* `FieldTheoryResults.RimSystem.systemSumWith_incl`: the sum in the finite model.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT DefectTQFT.TetraSystem
  DefectTQFT.SurgeryHQFT StateSum Set Function
open HQFT.StateSum (Reps)
open scoped Classical

universe w w' v u

noncomputable section

namespace FieldTheoryResults.RimSystem

/-- **Values from a smaller set**, off the set as well as on it. -/
theorem assignSum_map_values {W : Type} {J J' M : Type*} [AddCommMonoid M] (e : J' ↪ J)
    {E : Finset W}
    {col : W → Finset J} {col' : W → Finset J'} (hcol : ∀ x ∈ E, col x = (col' x).map e)
    (b : W → J') (F : (W → J) → M) :
    assignSum col E (fun x => e (b x)) F = assignSum col' E b fun χ => F fun x => e (χ x) := by
  unfold assignSum
  refine (Finset.sum_bij (fun f _ x hx => e (f x hx)) (fun f hf => ?_) (fun f _ f' _ h => ?_)
    (fun f hf => ?_) fun f _ => ?_).symm
  · exact Finset.mem_pi.2 fun x hx =>
      hcol x hx ▸ Finset.mem_map_of_mem e (Finset.mem_pi.1 hf x hx)
  · exact funext₂ fun x hx => e.injective (congrFun₂ h x hx)
  · choose g hg hg' using fun x hx => Finset.mem_map.1 (hcol x hx ▸ Finset.mem_pi.1 hf x hx)
    exact ⟨g, Finset.mem_pi.2 hg, funext₂ hg'⟩
  · exact congrArg F (funext fun x => apply_dite e _ _ _)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}

/-- **A state sum sees the labels of the degrees of its edges only**, for a functional of the
values at the middles. -/
theorem systemSumWith_incl (R : Reps k γ) {F : Finset G} [Nonempty (R.FinLabel F)] {N : ℕ}
    [Nonempty (Fin N)] [Nonempty R.Label]
    (hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N)
    {W : Type} [TopologicalSpace W] {B : Set W} (ρ : PathDegree W G) (T : TetraSystem W B)
    (hF : ∀ p ∈ T.edgeCentres, colourDeg ρ T p ∈ F) (q : k)
    (Φ : (W → R.Label) → (W → ℕ) → k)
    (hΦ : ∀ ⦃χ χ' s s'⦄, EqOn χ χ' ↑T.edgeCentres → EqOn s s' ↑T.faceCentres →
      Φ χ s = Φ χ' s') :
    systemSumWith ρ T R.gp R.gn R.labelsOfDegree (fun a b c => Finset.range (R.rank a b c))
        R.weight q Φ =
      systemSumWith ρ T (R.model hN).gp (R.model hN).gn
        (fun g => Finset.univ.filter fun l : R.FinLabel F =>
          _root_.StateSum.Graded.labelDeg F l = g)
        (fun a b c => Finset.univ.filter fun i : Fin N =>
          (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F c))
        (fun j => _root_.StateSum.scalarTraceForm k (_root_.StateSum.Graded.label R.S F j) (𝟙 _)) q
        fun χ s => Φ (R.incl F ∘ χ) fun p => (s p : ℕ) := by
  refine congrArg (_ * ·) ?_
  refine (assignSum_congr_of_eqOn (A := T.edgeCentres)
    (b' := fun _ => R.incl F (Classical.arbitrary _)) (fun χ χ' he => ?_)
    fun x hx hx' => absurd hx hx').trans ?_
  · refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p hp => congrArg R.weight (he hp)) ?_
    refine (assignSum_congr_col (fun x hx => stateSet_congr_edgeCentres _ he hx) _ _).trans
      (assignSum_congr fun s _ _ => congrArg₂ (· * ·) (hΦ he fun _ _ => rfl)
        (prod_cellWeight_congr_centres R.gp R.gn he fun _ _ => rfl))
  refine (assignSum_map_values ⟨R.incl F, R.incl_injective F⟩ (fun p hp => ?_)
    (fun _ => Classical.arbitrary _) _).trans (assignSum_congr fun μ _ _ => ?_)
  · ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine Iff.trans R.mem_labelsOfDegree ⟨fun hy => ?_, fun ⟨y', h, e⟩ => e ▸ h⟩
    obtain ⟨y', rfl⟩ := R.exists_incl_eq F (j := y) (hy ▸ hF _ hp)
    exact ⟨y', hy, rfl⟩
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p _ => R.weight_eq_scalarTraceForm _) ?_
  refine (assignSum_congr_of_eqOn (A := T.faceCentres)
    (b' := fun _ => Fin.valEmbedding (Classical.arbitrary (Fin N)))
    (fun s s' hs => congrArg₂ (· * ·) (hΦ (fun _ _ => rfl) hs)
      (prod_cellWeight_congr_centres R.gp R.gn (fun _ _ => rfl) hs))
    fun x hx hx' => absurd hx hx').trans ?_
  refine (assignSum_map_values Fin.valEmbedding (fun p hp => ?_) _ _).trans
    (assignSum_congr fun r _ _ => ?_)
  · obtain ⟨t, j, rfl⟩ := T.mem_faceCentres.1 hp
    rw [stateSet_faceCentre, stateSet_faceCentre]
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun hi => ⟨⟨i, hi.trans_le (hN _ _ _)⟩, hi, rfl⟩, fun ⟨i', h, e⟩ => e ▸ h⟩
  · refine congrArg₂ (· * ·) rfl (Finset.prod_congr rfl fun t _ => ?_)
    unfold cellWeight
    cases T.positive t
    · exact (R.model_gn hN _ _ _ _ _ _ _ _ _ _).symm
    · exact (R.model_gp hN _ _ _ _ _ _ _ _ _ _).symm

end FieldTheoryResults.RimSystem

end
