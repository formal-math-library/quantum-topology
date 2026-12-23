/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BookPictureValue
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.Value
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.BookInvariant
import Canon.Lemmas.TensorCat.SimpleClassDual

/-!
# The picture of an open book

When for every colouring of the components the dual graph of the labelled open book is, moved in
space, the closure of a diagram with the value of the picture of the book, its surgery invariant
is the surgery sum with the factor of the book times the coloured traces of the word.  The braid
runs down the screen, so that the page carries the duals of the colours of the components; the sum
is renumbered by the dual classes, which have the same dimensions.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.exists_bookPicture`: the picture.
-/

open Set CategoryTheory MonoidalCategory TensorCat RibbonGraphB DGGPR
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)
open scoped Manifold ContDiff Real

universe w' v' v

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open BookPage Stages GModular TetraSystem
open Cell (IsStraightening slope straightFigure)
open Coordinates (bookSpot)
open Model (centres)
open ReshetikhinTuraev (Component)

variable {k : Type v} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {C : Type (v + 1)}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {B₀ B₁ : BordismB.ClosedOrientedManifold 2} {V : BordismB B₀ B₁} {g : C(V.carrier, X)}
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → G} {d : Component w → G}
  (P : Presentation φ w t d V.orientation g) {ρ : PathDegree V.carrier G}

/-- **The picture of an open book**, from closures of diagrams with the value of its picture. -/
theorem exists_bookPicture (S : BraidedGCrossed k G C) (hS : S.IsGModular) (D : k)
    (hD : IsNeutralRank S D) (c : ∀ g, (S.grading.component g).FullSubcategory)
    (hdim : ∀ g, colourDim (k := k) c g ≠ 0) (ht : wordRow d w (slotRow w t) = slotRow w t)
    (hB : (𝓡∂ (2 + 1)).boundary V.carrier = ∅) (hρ : P.IsRowLabelled ρ t d)
    {Str : Fin (bookFlips w).length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {δ : Fin (bookFlips w).length → ℝ}
    (hStr : ∀ j, IsStraightening (slope ((bookSchedule w).ratios j)) (δ j) (Str j))
    {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
    (hh : IsHeights (fun j => (bookLayering w).quad j '' innerSquare) Cs h)
    {e : V.carrier ≃ₜ V.carrier}
    {he : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    {τ : Fin (bookFlips w).length × Fin 4 → ℝ × ℝ × ℝ → ℝ}
    {r : Fin (bookFlips w).length × Fin 4 → ℝ}
    (hT : ((bookLayering w).withHeights hh).IsTimed P.isBookMap_bookMap Str e τ r)
    (hr : ∀ a, r a < δ a.1) :
    letI := neutralBraided S
    letI := S.grading.componentRigid
    letI := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
    ∀ [Fintype (TensorCat.SimpleClass (S.grading.component 1).FullSubcategory)]
      (ec : Fin P.m ≃ Component w) {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
      (_ : Manifold.IsSupportedFamily univ Φ)
      (_ : ∃ ε > 0, ∀ i s, ∀ u ∈ Icc (0 : ℝ) ε,
        Φ 1 (linkStrand P.link i s + (0, 0, u)) = Φ 1 (linkStrand P.link i s) + (0, 0, u))
      {R b μ : ℝ} {box : ℝ → ℝ} (_ : IsBox R b μ box)
      (A : (Fin P.m → TensorCat.SimpleClass (S.grading.component 1).FullSubcategory) →
        Boundary (S.grading.component 1).FullSubcategory)
      (hA : ∀ col, (A col).IsCentred) (Dg : ∀ col, Diagram (A col) (A col))
      (_ : ∀ col, ((Dg col).figure ⊔ (A col).cylinder.map (stretchHeight 1 3)).map
          (boxMap R b μ box) =
        (linkFigure P.link (fun j => (col j).out) ⊔
          (straightFigure (centres (bookWord w) ∘ (bookSchedule w).time) (rowTable n) (bookFlips w)
            Str
            (fun m j => (((ρ.labelling ((P.system hh hB).map e he)).data c
              (NeutralBraiding.ofCrossed S) fun h => h)).obj (m, j))
            (fun m => Arrow.mk ((((ρ.labelling ((P.system hh hB).map e he)).data c
              (NeutralBraiding.ofCrossed S) fun h => h)).coupon m))
            (((bookLayering w).withHeights hh).colour fun a =>
              (((ρ.labelling ((P.system hh hB).map e he)).data c
                (NeutralBraiding.ofCrossed S) fun h => h)).obj a)).map
              (bookSpot (Stages.allLetters n) w (bookSchedule w).time)).map (Φ 1))
      (_ : ∀ col,
        let obj : Component w → C := fun i => ((col (ec.symm i)).out.objᘁ : C)
        let hobj : ∀ i, S.grading.component 1 (obj i) := fun i =>
          S.grading.rightDual_mem (col (ec.symm i)).out.property
        ∃ eA : (A col).evalObj ≅ pictureObj S c d obj hobj (rimOf (P.rowEdge hh ρ))
            (P.stageRow hh ρ 0) (P.isRow_stageRow hh hρ 0),
          (Dg col).presentedVal (isModular_neutral hS).1.2 (hA col) (hA col) =
            eA.hom ≫ (eqToHom (pictureObj_congr S c d obj hobj _
                (P.stageRow_returns hh hρ).2.symm (P.isRow_stageRow hh hρ 0)
                (P.isRow_stageRow hh hρ _)) ≫
              bookPicture S c d obj hobj _
                ((excursion (allLetters n)).map letterCode ++ w.map letterCode) (P.stageRow hh ρ)
                (P.isRow_stageRow hh hρ) (P.isCrossing_excursion_append hh hρ)) ≫ eA.inv),
    ∃ (T' : RibbonGraphB.InManifold (S.grading.component 1).FullSubcategory V.orientation)
      (m : ℕ) (ec : Fin m ≃ Component w)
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
        colouredBraidTrace S w t d (leftObj S c d fun i => (col (ec.symm i)).out.obj)
          (leftObj_mem S c d _ fun i => (col (ec.symm i)).out.property) ht := by
  let _ := neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  intro _ ec Φ hΦ hvert R b μ box hbox A hA Dg hDg hval
  have : Nonempty V.carrier :=
    ⟨P.surgery ⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hl : 0 < (bookFlips w).length := by
    rw [bookFlips, List.length_append]
    refine Nat.add_pos_left (List.length_pos_iff.2 ?_) _
    rcases n with _ | _ | n <;> simp [staticFlips, staticWalks]
  obtain ⟨T', hT', hinv⟩ := P.exists_isGraphInvariant_book (isModular_neutral hS)
    (premodularDim_neutral hS hD) hB hStr hh (he := he) hT hr hl _ hΦ hvert hbox A hA Dg hDg
  let N := S.grading.component 1
  have hfus : IsFusion k N.FullSubcategory := hS.1.isFusion_component_one
  have hsph : IsSpherical C := hS.2.1
  have : IsSpherical N.FullSubcategory :=
    N.isSpherical_fullSubcategory fun _ h => S.grading.rightDual_mem h
  let σ : TensorCat.SimpleClass N.FullSubcategory ≃ TensorCat.SimpleClass N.FullSubcategory :=
    Function.Involutive.toPerm _ (TensorCat.SimpleClass.dual_involutive k)
  refine ⟨T', P.m, ec, fun col => P.bookFactor hh ρ (colourDim (k := k) c) *
    colouredBraidTrace S w t d (leftObj S c d fun i => (col (ec.symm i)).out.obj)
      (leftObj_mem S c d _ fun i => (col (ec.symm i)).out.property) ht, hT', ?_, fun _ => rfl⟩
  convert hinv using 2
  refine (Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin P.m)) σ) _ _ fun col => ?_).symm
  obtain ⟨eA, heA⟩ := hval col
  rw [heA, P.endScalar_bookPicture hh S c hρ hS hdim _
    (fun i => S.grading.rightDual_mem (col (ec.symm i)).out.property) ht eA]
  have hdual := fun a : TensorCat.SimpleClass N.FullSubcategory =>
    (TensorCat.SimpleClass.nonempty_exactPairing_out_dual k a).some
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun j _ => ?_) (congrArg (HMul.hMul _)
    (colouredBraidTrace_congr S ht _ _ fun i => ?_))
  swap
  · let a := col (ec.symm i)
    exact whiskerRightIso ((N.ι.mapIso (rightDualIso (Y₂ := (a.outᘁ : N.FullSubcategory))
      (hdual a) inferInstance)).symm : (a.out.objᘁ : C) ≅ (σ a).out.obj) _
  let _ : ExactPairing (col j).out (σ (col j)).out := hdual (col j)
  rw [ribbonScalarDim_pivotalTwist, ribbonScalarDim_pivotalTwist]
  exact (PivotalCategoryB.scalarDim_eq_of_exactPairing k hfus.unit_end (col j).out
    (σ (col j)).out).symm

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end
