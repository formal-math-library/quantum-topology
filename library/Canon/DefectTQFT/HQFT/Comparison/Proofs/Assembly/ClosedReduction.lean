/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.RimFactors
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.OuterSides
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.ClosedFaces
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.Glued
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Collar.InnerMatch
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Cut.OrientedExteriorBook
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.ClosedGauge
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.Transport
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.CollarsSum
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Assembly.ClosedInvariance

/-!
# The vector of a closed filling on the cut book of a presentation

The book of a presentation cut along the coupons is the exterior, moved so that collars of the
coupons end on the rim.  So the vector of an exterior system without a surface is a sum over the
squeezed book, of whatever the collars make of the factors of the coupons.

## Main results

* `FurtherProofs.HQFTComparison.exists_vector_eq_cutSum`: the vector as a sum over the cut book.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat
open DefectTQFT DefectTQFT.TetraSystem HQFT HQFT.StateSum
open FieldTheoryResults.RimSystem FieldTheoryResults.SurgeryHQFT HQFTExterior FieldTheoryResults.CutExterior
open DefectTQFT.SurgeryHQFT (PathDegree colourDeg cellWeight stateSet)
open DefectTQFT.SurgeryHQFT.OpenBook (CutBook page punctured pageFront pageBack IsRowLabelledAt
  cutQuot cutQuot_surjective toPage toPage_of_mem)
open scoped Manifold Classical
attribute [local instance] FieldTheoryResults.CutExterior.Layout.t2Space_openBook
  FieldTheoryResults.CutExterior.Layout.t2Space_rectsBook

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction

/-- The book cut along parts of the page is connected. -/
theorem connectedSpace_cutBook {n : ℕ} (w : List (Fin (n - 1) × Bool)) (R : Set (page n)) :
    ConnectedSpace (CutBook w R) := by
  have hp : IsPathConnected (punctured n) := by
    have h := (finite_range
      fun k : Fin n => ((k : ℕ) : ℂ)).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
    convert h using 1
    ext p
    simp [punctured, eq_comm]
  have : PathConnectedSpace (punctured n) := isPathConnected_iff_pathConnectedSpace.1 hp
  have : ConnectedSpace (page n) := Function.Surjective.connectedSpace
    (f := toPage n) (fun p => ⟨⟨p.1, DefectTQFT.SurgeryHQFT.OpenBook.page_subset_punctured p.2⟩,
      Subtype.ext (toPage_of_mem p.2)⟩) (toPage n).continuous
  have : ConnectedSpace (Icc (0 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc zero_le_one)
  exact (cutQuot_surjective w R).connectedSpace (cutQuot w R).continuous

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C] {γ : Grading G C}
  {hγ : γ.IsGFusion k} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {dec : ∀ (a : G) (A : γ.GCentre),
    (Crossing.structure' hγ.anchor cr).grading.component a A → ColourSplit R a A}
  [Nonempty R.Label]
  {P : Filling (Crossing.structure' hγ.anchor cr) φ}

set_option maxHeartbeats 800000 in
/-- **The vector of a closed filling as a sum over the squeezed book**, for what the collars make
of functions with the values of the factors of the coupons. -/
theorem exists_vector_eq_cutSum (E : ExteriorSystem (graphRim hγ R dec P))
    (hM : IsEmpty P.surface.M) (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (Q : SurgeryPresentation P) (c₀ : E.mark.Col φ R) :
    ∃ ρ : PathDegree (CutBook Q.word Q.layout.rects) G,
      IsRowLabelledAt Q.word (ρ.comap (pageFront Q.word Q.layout.rects))
          (fun i => (Q.topAt i).1) Q.slotDegree ∧
        IsRowLabelledAt Q.word (ρ.comap (pageBack Q.word Q.layout.rects))
          (fun i => (Q.bottomAt i).1)
            (fun j => Q.slotDegree ((Braid.strandPerm Q.word).symm j)) ∧
        (∀ c, colourDeg (ρ.comap (couponCollar Q c)) (Q.layout.collarOf c)
            ((Q.layout.segment c).edgePoint Q.word (.inl false)) = Q.shift c ∧
          colourDeg (ρ.comap (couponCollar Q c)) (Q.layout.collarOf c)
            ((Q.layout.segment c).edgePoint Q.word
              (.inr (.inr ((Q.layout.segment c).gapSideOf
                (⟨0, (Q.layout.segment c).size_pos⟩, false, true), true)))) = 1) ∧
        ∀ g : Choices hγ R dec P → (Q.layout.squeezedSet → R.Label) →
          (Q.layout.squeezedSet → ℕ) → Fin P.graph.coupons → k,
      (∀ (κ : Choices hγ R dec P) (c : Fin P.graph.coupons)
        (f : (((Q.layout.segment c).doublePattern Q.word).Space → R.Label) →
          (((Q.layout.segment c).doublePattern Q.word).Space → ℕ) → k),
        (∀ χ s, (∀ i i', couponCollar Q c (outerSide Q c i) = couponCollar Q c (outerSide Q c i') →
            χ (outerSide Q c i) = χ (outerSide Q c i')) →
          (∀ i i', couponCollar Q c (outerMiddle Q c i) = couponCollar Q c (outerMiddle Q c i') →
            s (outerMiddle Q c i) = s (outerMiddle Q c i')) →
          ∃ (χ' : P.bare.W → R.Label) (s' : P.bare.W → ℕ),
            (∀ b i m l, χ' (cellSide P.graph c b i m (l.succAbove 0) (l.succAbove 1)) =
              χ (outerSide Q c (b, i, m, l))) ∧
            (∀ b i m, s' (cellMiddle P.graph c b i m) = s (outerMiddle Q c (b, i, m))) ∧
            f χ s = partFactor hγ R dec P κ χ' s' c) →
        ∀ χ s, (∀ p ∈ Q.layout.cutPart.edgeCentres,
            χ p ∈ R.labelsOfDegree (colourDeg (ρ.comap Q.layout.cutIncl) Q.layout.cutPart p)) →
          (∀ p ∈ Q.layout.cutPart.faceCentres, s p ∈ stateSet Q.layout.cutPart
            (fun a b e => Finset.range (R.rank a b e)) χ p) →
          ∀ (κ₀ : ((Q.layout.segment c).doublePattern Q.word).Space → R.Label)
            (τ₀ : ((Q.layout.segment c).doublePattern Q.word).Space → ℕ),
            (∀ p ∈ Q.layout.cutPart.edgeCentres, ∀ v ∈ (Q.layout.collarOf c).edgeCentres,
              Q.layout.collar c v = Q.layout.cutIncl p → κ₀ v = χ p) →
            (∀ p ∈ Q.layout.cutPart.faceCentres, ∀ v ∈ (Q.layout.collarOf c).faceCentres,
              Q.layout.collar c v = Q.layout.cutIncl p → τ₀ v = s p) →
            (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^ 2 *
              _root_.StateSum.assignSum (fun p => R.labelsOfDegree
                  (colourDeg (ρ.comap (couponCollar Q c)) (Q.layout.collarOf c) p))
                ((Q.layout.collarOf c).edgeCentres.filter fun v => v ∉ Q.layout.collarInner c) κ₀
                (fun μ => (∏ p ∈ (Q.layout.collarOf c).edgeCentres.filter
                    fun v => v ∉ Q.layout.collarInner c, R.weight (μ p)) *
                  _root_.StateSum.assignSum (stateSet (Q.layout.collarOf c)
                      (fun a b e => Finset.range (R.rank a b e)) μ)
                    ((Q.layout.collarOf c).faceCentres.filter fun v => v ∉ Q.layout.collarInner c)
                    τ₀ fun r => f μ r * ∏ t, cellWeight (Q.layout.collarOf c) R.gp R.gn t μ r) =
              g κ χ s c) →
        E.vector c₀ = systemSumWith (ρ.comap Q.layout.cutIncl) Q.layout.cutPart R.gp R.gn
          R.labelsOfDegree (fun a b e => Finset.range (R.rank a b e)) R.weight
          (PivotalCategoryB.categoryDim k (R.S 1)) fun χ s => ∑ κ, ∏ c, g κ χ s c := by
  classical
  set D := E.exterior
  obtain ⟨h, hh, F, hF, hfix, htrack, hcorner⟩ := exists_rimHomeomorph Q D
  let e := (exteriorBook Q D).trans h
  have he : ∀ (i : RimIndex P.graph) q,
      D.place (e (couponCollar Q i.1 (outerTriangle Q i q))) = rimFace P.graph i q :=
    place_outerTriangle Q D h hcorner
  have heB := image_outerEnds Q D e he hM
  have hbook : exteriorBook Q D '' Q.layout.outerEnds = (𝓡∂ (2 + 1)).boundary D.cob.W := by
    refine h.injective.image_injective ?_
    rw [hh, ← heB, image_image]
    rfl
  have := connectedSpace_cutBook Q.word Q.layout.rects
  have : ConnectedSpace D.cob.W :=
    (exteriorBook Q D).surjective.connectedSpace (exteriorBook Q D).continuous
  obtain ⟨U, eU, hU, h₁, h₂, -, hfree⟩ := Q.layout.exists_glued_bookCollarSystem
  have hfree' : ∀ f : stdSimplex ℝ (Fin 3) → CutBook Q.word Q.layout.rects,
      f ∈ FieldTheoryResults.Orbifold.freeFaces U ↔ ∃ i, ∀ q, D.place (e (f q)) = rimFace P.graph i q := by
    intro f
    rw [hfree]
    exact mem_outerFaces_iff Q D e he f
  have hor := FieldTheoryResults.CutOrientation.isOriented_map_exteriorBook Q D
    Q.layout.segmentDepth_mem Q.layout.segmentDepth_eq_zero_iff h₁ hbook h F hF heB
  have hpath : ∀ (i : RimIndex P.graph) (l : Fin 3) (p : ↥(supportFree P D.place)),
      D.place p = rimFace P.graph i (stdSimplex.vertex l) →
        (E.path p).Homotopic ((E.homotopy.toHomotopy.evalAt p).trans
          (rimPath P ⟨D.place p, p.2⟩)) := fun i l p hp => by
    obtain ⟨t, ht⟩ := exists_graphRim_face_eq hγ R dec P i
    exact E.path_rim t l p (hp.trans (DFunLike.congr_fun ht _).symm)
  obtain ⟨m, hfront, hback, hm, hdeg⟩ := exists_gauge_closed Q D D.cob.charMap E.path
    E.homotopy.toHomotopy hpath h F hfix htrack e (fun _ => rfl) he
  set ρ : PathDegree (CutBook Q.word Q.layout.rects) G :=
    (holonomyDegree φ (D.cob.charMap.comp (e : C(CutBook Q.word Q.layout.rects, D.cob.W)))
      fun p => E.path (e p)).gauge m
  refine ⟨ρ, hfront, hback, hdeg, fun g hg => ?_⟩
  have hm' : ∀ f ∈ FieldTheoryResults.Orbifold.freeFaces U, ∀ v, m (f (stdSimplex.vertex v)) = 1 := by
    intro f hf v
    obtain ⟨i, hi⟩ := (hfree' f).1 hf
    refine (congrArg m ?_).trans (hm i v)
    exact e.injective (D.isClosedEmbedding.injective ((hi _).trans (he i _).symm))
  refine (vector_graphRim_eq_systemSumWith E hM hc U hU e heB hor hfree' m hm' c₀).trans ?_
  -- the weight of the rim by coupons
  have hgi : Injective (D.place ∘ e) := D.isClosedEmbedding.injective.comp e.injective
  obtain ⟨f, hfcongr, hfval, hfsum⟩ := exists_rimFactors hγ R dec P hgi
    (fun c => couponCollar Q c) (fun c => outerSide Q c) (fun c => outerMiddle Q c)
    (fun c b i j l => he ⟨c, b, i, j⟩ _) (fun c b i j => he ⟨c, b, i, j⟩ _)
    fun _ => Classical.arbitrary R.Label
  have hsum : (fun (χ : CutBook Q.word Q.layout.rects → R.Label)
      (s : CutBook Q.word Q.layout.rects → ℕ) => rimWeight hγ R dec P
        (extend (D.place ∘ e) χ fun _ => Classical.arbitrary R.Label)
        (extend (D.place ∘ e) s fun _ => 0)) =
      fun χ s => ∑ κ, ∏ c, f κ c (χ ∘ Q.layout.collar c) (s ∘ Q.layout.collar c) :=
    funext fun χ => funext fun s => hfsum χ s _ _
  rw [hsum]
  refine systemSumWith_union_collars Q.layout.collarOf Q.layout.collar
    Q.layout.isAlone_collar R.gp R.gn R.labelsOfDegree
    (fun a b e => Finset.range (R.rank a b e)) R.weight
    (PivotalCategoryB.categoryDim k (R.S 1))
    (ρ := ρ) (ρ₁ := ρ.comap Q.layout.cutIncl) (ρc := fun c => ρ.comap (Q.layout.collar c))
    (fun c => ((Q.layout.segment c).doublePattern Q.word).isGlued_collarSystem id) hU eU
    (fun _ => rfl) (fun _ => rfl) h₁ h₂ (fun _ => rfl) (fun _ {_ _} _ => rfl) hc ?_
    Q.layout.collarInner ?_ ?_ ?_ ?_ f ?_ g ?_
  · intro a l _
    rw [Reps.weight, Reps.obj, _root_.StateSum.sphericalTrace_id]
    exact scalarDim_reps_ne_zero hγ R l.1 l.2
  · exact fun c v c' v' hv h => Q.layout.sigma_eq_of_notMem_collarInner hv h
  · intro c v hv
    convert Q.layout.mem_cutVertices_iff c hv using 3
  · intro c v hv
    convert Q.layout.mem_cutEdgeCentres_iff c hv using 3
  · intro c v hv
    convert Q.layout.mem_cutFaceCentres_iff c hv using 3
  · intro κ c χ χ' s s' hχ hs
    exact hfcongr κ c (fun i => hχ (outerSide_mem_edgeCentres Q c i))
      fun i => hs (outerMiddle_mem_faceCentres Q c i)
  · intro κ χ s hχ hs c κ₀ τ₀ hκ₀ hτ₀
    rw [Q.layout.card_vertexPoints_filter_collarInner c]
    refine hg κ c (f κ c) ?_ χ s hχ hs κ₀ τ₀ hκ₀ hτ₀
    exact hfval κ c

end FurtherProofs.HQFTComparison

end
