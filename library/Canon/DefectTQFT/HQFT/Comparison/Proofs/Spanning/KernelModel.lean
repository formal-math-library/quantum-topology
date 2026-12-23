/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.LensSum
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.WeightDegrees
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.RepsSum
import Canon.Lemmas.HQFT.StateSum.PatternIdentities

/-!
# The kernel of a collar in a finite model

The sums at a collar see labels of finitely many degrees and states below a bound only.  So the
kernel for the representatives is that of the finite label model, and so is the weight of a
coupon.

## Main results

* `FieldTheoryResults.RimSystem.collarKernel_reps_eq_model`: the kernel.
* `FieldTheoryResults.CouponRows.segPairing_states`: the weight of a coupon with renamed states.
-/

open Set Function CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat TensorNetwork
  StateSum DefectTQFT DefectTQFT.TetraSystem DefectTQFT.SurgeryHQFT TensorCat.Grading.GCentre
  CenterInduction

universe u u₁ v₁ w w'

noncomputable section

namespace FieldTheoryResults.RimSystem

open HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {F : Finset G} {N : ℕ}
  (hN : ∀ a b c : R.FinLabel F, R.rank (R.incl F a) (R.incl F b) (R.incl F c) ≤ N)
  {V : Type} [TopologicalSpace V] {B : Set V}

open scoped Classical in
/-- **The kernel of a collar for the representatives is that of a finite model.** -/
theorem collarKernel_reps_eq_model (T : TetraSystem V B) (inner : Set V) (ρ : PathDegree V G)
    (hF : ∀ v ∈ T.edgeCentres, colourDeg ρ T v ∈ F) (q : k)
    (f : (V → R.Label) → (V → ℕ) → k) (κ₀ : V → R.FinLabel F) (τ₀ : V → Fin N) :
    collarKernel T inner ρ R.gp R.gn R.labelsOfDegree
        (fun a b e => Finset.range (R.rank a b e)) R.weight q f (fun v => R.incl F (κ₀ v))
        (fun v => (τ₀ v : ℕ)) =
      collarKernel T inner ρ (R.model hN).gp (R.model hN).gn
        (fun a => Finset.univ.filter fun j => _root_.StateSum.Graded.labelDeg F j = a)
        (fun a b c => Finset.univ.filter fun i : Fin N =>
          (i : ℕ) < R.rank (R.incl F a) (R.incl F b) (R.incl F c))
        (fun j => scalarTraceForm k (_root_.StateSum.Graded.label R.S F j) (𝟙 _)) q
        (fun μ r => f (fun v => R.incl F (μ v)) fun v => (r v : ℕ)) κ₀ τ₀ := by
  refine congrArg (_ * ·) ((assignSum_map_values ⟨R.incl F, R.incl_injective F⟩
    (fun p hp => ?_) κ₀ _).trans (assignSum_congr fun μ _ _ => ?_))
  · ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine Iff.trans R.mem_labelsOfDegree ⟨fun hy => ?_, fun ⟨y', h, e⟩ => e ▸ h⟩
    obtain ⟨y', rfl⟩ := R.exists_incl_eq F (j := y) (hy ▸ hF _ (Finset.mem_filter.1 hp).1)
    exact ⟨y', hy, rfl⟩
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun p _ => R.weight_eq_scalarTraceForm _)
    ((assignSum_map_values Fin.valEmbedding (fun p hp => ?_) τ₀ _).trans
      (assignSum_congr fun r _ _ => ?_))
  · obtain ⟨t, j, rfl⟩ := T.mem_faceCentres.1 (Finset.mem_filter.1 hp).1
    rw [stateSet_faceCentre, stateSet_faceCentre]
    ext i
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    exact ⟨fun hi => ⟨⟨i, hi.trans_le (hN _ _ _)⟩, hi, rfl⟩, fun ⟨i', h, e⟩ => e ▸ h⟩
  · refine congrArg (_ * ·) (Finset.prod_congr rfl fun t _ => ?_)
    unfold cellWeight
    cases T.positive t
    · exact (R.model_gn hN _ _ _ _ _ _ _ _ _ _).symm
    · exact (R.model_gp hN _ _ _ _ _ _ _ _ _ _).symm

end FieldTheoryResults.RimSystem

namespace FieldTheoryResults.CouponRows

open FieldTheoryResults.SurgeryHQFT

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {J : Type*} [Fintype J]
  [DecidableEq J] (S S' : J → C) (D : ∀ j, TraceDual tr (S j) (S' j)) {I₀ I₁ : Type*}
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {G : Type w} [Group G] [DecidableEq G] {γ : Grading G C} {n : G → ℕ} {R : ∀ g, Fin (n g) → C}
  (hR : ∀ g, γ.IsRepresentativeSimples k g (R g))
  [∀ g V, HasBiproduct (summand (R g) (duals (R g)) V)] {deg : J → G}
  (hS : ∀ j, γ.component (deg j) (S j))
  {ι : Type} (hi lo : ι → J) {M : ℕ} (inputs outputs : Fin M → List (G × ι)) (shift : Fin M → G)
  (mc : ∀ c, slotsObj S S' R (dualRow hi lo ((outputs c).map (moveLabel (shift c)))) (𝟙_ C) ⟶
    slotsObj S S' R (dualRow hi lo ((inputs c).map (moveLabel (shift c)))) (𝟙_ C))

/-- A cell with its states renamed. -/
def Cell.mapState (e : I₁ → I₀) (y : Cell J I₁) : Cell J I₀ :=
  ⟨y.upLeft, y.downLeft, y.upRight, y.cut, y.side, fun m => e (y.state m)⟩

omit [Fintype J] [DecidableEq J] [MonoidalPreadditive C] [MonoidalLinear k C]
  [PivotalCategoryB C] in
/-- The vectors of cells with renamed states. -/
theorem cellsVector_states (e : I₁ → I₀) : ∀ (ts : List (G × J × J)) (v : J)
    (l : List (Cell J I₁)) {X : C} (f : ∀ j, S j ⟶ X),
    cellsVector S S' D (fun a b c i => B a b c (e i)) (fun a b c i => B' a b c (e i)) hR hS ts v
        l f =
      cellsVector S S' D B B' hR hS ts v (l.map (Cell.mapState e)) f
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, _ => rfl
  | _ :: _, _, [], _, _ => rfl
  | _ :: ts, _, y :: l, _, f =>
    congrArg (fun g => _ ≫ g ▷ _) (cellsVector_states e ts y.side l f)

omit [DecidableEq J] [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- The covectors of cells with renamed states. -/
theorem cellsCovector_states (e : I₁ → I₀) : ∀ (ts : List (G × J × J)) (v : J)
    (l : List (Cell J I₁)) {X : C} (f : ∀ j, X ⟶ S j),
    cellsCovector S S' D (fun a b c i => B a b c (e i)) (fun a b c i => B' a b c (e i)) hR hS ts v
        l f =
      cellsCovector S S' D B B' hR hS ts v (l.map (Cell.mapState e)) f
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, _ => rfl
  | _ :: _, _, [], _, _ => rfl
  | _ :: ts, _, y :: l, _, f =>
    congrArg (fun g => g ▷ _ ≫ _) (cellsCovector_states e ts y.side l f)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] in
/-- **The weight of a coupon with renamed states.** -/
theorem segPairing_states (e : I₁ → I₀) (c : Fin M) (v t' : J) (l l' : List (Cell J I₁)) :
    segPairing S S' D (fun a b c i => B a b c (e i)) (fun a b c i => B' a b c (e i)) hR hS hi lo
        inputs outputs shift mc c v t' l l' =
      segPairing S S' D B B' hR hS hi lo inputs outputs shift mc c v t'
        (l.map (Cell.mapState e)) (l'.map (Cell.mapState e)) := by
  rw [segPairing, segPairing, cellsVector_states, cellsCovector_states]

end FieldTheoryResults.CouponRows

end
