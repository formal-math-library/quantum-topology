/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookValue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Presentation.Exists
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Theory
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.PillowBallExists

/-!
# The surgery HQFT from the balls of moves and the pictures of open books

The pillows have their balls, every closed connected cobordism with a map has a presentation, and
a filling has the value of a presentation when the picture of its open book has the surgery
formula with the factor of the flips and the rim.

## Main results

* `DefectTQFT.SurgeryHQFT.exists_surgeryHQFT_of_pictures`: the theory.
-/

open CategoryTheory MonoidalCategory TensorCat AlgebraicTopology HQFT HQFT.StateSum DGGPR
open DefectTQFT.GModular
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open scoped Manifold ContDiff

universe w' v' v

noncomputable section

namespace DefectTQFT.SurgeryHQFT

open TetraSystem OpenBook OpenBook.Cell
open OpenBook.Stages (bookLayering bookFlips bookSchedule)

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]

/-- **The surgery HQFT from the balls of the three patterns of moves and the pictures of open
books.** -/
theorem exists_surgeryHQFT_of_pictures {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X]
    {x : X} (φ : FundamentalGroup.Concat X x ≃* G) (S : BraidedGCrossed k G C) (hS : S.IsGModular)
    (D : k) (hD : IsNeutralRank S D)
    (hball :
      letI := neutralBraided S
      letI := S.grading.componentRigid
      letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
      ∀ (c : ∀ g, (S.grading.component g).FullSubcategory),
        (∀ g, colourDim (k := k) c g ≠ 0) → ∀ P ∈ [({0, 1} : Finset (Fin 5)), {1, 4}, {3, 4}],
          ∀ (σ : Bool) (g : Fin 5 → Fin 5 → G) hg,
            HasMoveBall k c (NeutralBraiding.ofCrossed S) (fun h => h) (isModular_neutral hS)
              σ P g hg)
    (hpicture :
      letI := neutralBraided S
      letI := S.grading.componentRigid
      letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
      ∀ [Fintype (TensorCat.SimpleClass (S.grading.component 1).FullSubcategory)]
        (c : ∀ g, (S.grading.component g).FullSubcategory), (∀ g, colourDim (k := k) c g ≠ 0) →
      ∀ (W : WeightedXCobordism X x) (n : ℕ) (w : List (Fin (n - 1) × Bool)) (t : Fin n → G)
        (d : ReshetikhinTuraev.Component w → G)
        (P : Presentation φ w t d (cobordismBordism W.toXCobordism).orientation
          W.toXCobordism.charMap)
        (ht : wordRow d w (slotRow w t) = slotRow w t)
        (hB : (𝓡∂ (2 + 1)).boundary (cobordismBordism W.toXCobordism).carrier = ∅),
      ∀ ρ : PathDegree (cobordismBordism W.toXCobordism).carrier G, P.IsRowLabelled ρ t d →
        ∃ (Str : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
          (δ : Fin (bookFlips w).length → ℝ)
          (_ : ∀ j, IsStraightening (slope ((bookSchedule w).ratios j)) (δ j) (Str j)),
        ∀ (Cs : Fin (bookLayering w).flips → Set (page n)) (h : ℕ → page n → ℝ)
          (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs h)
          (e : (cobordismBordism W.toXCobordism).carrier ≃ₜ
            (cobordismBordism W.toXCobordism).carrier)
          (he : e '' (𝓡∂ (2 + 1)).boundary (cobordismBordism W.toXCobordism).carrier =
            (𝓡∂ (2 + 1)).boundary (cobordismBordism W.toXCobordism).carrier)
          (τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ)
          (r : Fin (bookFlips w).length × Fin 4 → ℝ),
        ((bookLayering w).withHeights hh).IsTimed P.isBookMap_bookMap Str e τ r →
        (∀ j, r j < δ j.1) →
        ∃ (T' : RibbonGraphB.InManifold (S.grading.component 1).FullSubcategory
            W.toXCobordism.orientation.toOrientation)
          (m : ℕ) (ec : Fin m ≃ ReshetikhinTuraev.Component w)
          (tr : (Fin m → TensorCat.SimpleClass (S.grading.component 1).FullSubcategory) → k),
          T'.figure = ((ρ.labelling ((P.system hh hB).map e he)).data c
            (NeutralBraiding.ofCrossed S) fun h => h).innerFigure ∧
          ReshetikhinTuraev.IsGraphInvariant k (pivotalTwist
              (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality) D T' 0
            (ReshetikhinTuraev.surgeryFactor k (pivotalTwist
                (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality) D
                (ReshetikhinTuraev.braidClosureValue.signature w) m *
              ∑ col, (∏ j, TensorCat.ribbonScalarDim k (pivotalTwist
                (S.grading.component 1).FullSubcategory pivotalIso pivotalIso_naturality)
                  (col j).out) * tr col) ∧
          ∀ col, tr col = P.bookFactor hh ρ (colourDim (k := k) c) *
            colouredBraidTrace S w t d
              (BookPage.leftObj S c d fun i => (col (ec.symm i)).out.obj)
              (BookPage.leftObj_mem S c d _ fun i => (col (ec.symm i)).out.property) ht) :
    ∃ E : ExtendedHQFT X x k, E.HasSurgeryInvariants S D φ ∧
      (∀ (W : WeightedXCobordism X x) (h₀ : IsEmpty W.toXCobordism.xBase₀.M)
        (h₁ : IsEmpty W.toXCobordism.xBase₁.M),
        Nonempty (W.toXCobordism.W ≃ₘ⟮𝓡∂ 3, 𝓡 3⟯
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        W.weight = 0 → (∀ p, W.toXCobordism.charMap p = x) →
        E.value W h₀ h₁ = D⁻¹) ∧
      ((∀ (N : ℕ) (I : Fin N → C) (hI : S.grading.IsRepresentativeSimples k 1 I),
          neutralGaussSum S I hI.mem true = D ∧ neutralGaussSum S I hI.mem false = D) →
        ∃ H : HQFT.{0} X x 2 k, (ExtendedHQFT.ofHQFT H).IsIsomorphic E) := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  obtain ⟨-, hfin, -⟩ := isModular_neutral hS
  let _ : Fintype (TensorCat.SimpleClass (S.grading.component 1).FullSubcategory) :=
    Fintype.ofFinite _
  refine exists_surgeryHQFT_of_balls φ S hS D hD
    (fun c hdim σ g hg => hasPillowBall _ _ _ hS c) hball
    (fun Z c hdim W h₀ h₁ hW a b F v hv N R hR n w t d h => ?_)
    fun W h₀ h₁ hW => exists_isXBraidSurgery φ W h₀ h₁ hW
  obtain ⟨P⟩ := nonempty_presentation φ w t d _ _ h
  have hB : (𝓡∂ (2 + 1)).boundary (cobordismBordism W.toXCobordism).carrier = ∅ := by
    have : IsEmpty W.toXCobordism.base₀.M := h₀
    have : IsEmpty W.toXCobordism.base₁.M := h₁
    show (𝓡∂ (2 + 1)).boundary W.toXCobordism.W = ∅
    rw [← W.toXCobordism.range_union, Set.range_eq_empty, Set.range_eq_empty, Set.union_empty]
  exact markUnit_eq_of_bookPicture φ S hS D hD Z c hdim (fun σ g hg => hasPillowBall _ _ _ hS c)
    (hball c hdim) W h₀ h₁ a b F v hv n w t d P h.1 hB
    (hpicture c hdim W n w t d P h.1 hB) N R hR

end DefectTQFT.SurgeryHQFT

end
