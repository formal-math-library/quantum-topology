/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Exists
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.NaturalWeight
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.SlitSides
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.SplitTotal
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.Genus
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.KernelWeight
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.LoopCollar
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.LoopsLens
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.RimDegrees
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Spanning.RimSurjective
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.UnionAbsorb
import Canon.Lemmas.HQFT.StateSum.Degree

/-!
# Related vectors of split colours span on connected surfaces

Handlebodies with loops coloured by the sums of all colours of slits fill the surfaces of positive
genus.  Their exterior systems with all morphisms at the coupon give every vector of a rim
functional, and those span.

## Main results

* `FurtherProofs.HQFTComparison.exists_dec_span_rimRelated`: the spanning input of the
  comparison.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction DefectTQFT
open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.RimSystem FieldTheoryResults.CutExterior HQFTExterior
open DefectTQFT.SurgeryHQFT SkeinStructure.GraphBasis
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherProofs.HQFTComparison

/-- The middle of the side opposite a corner of a triangle. -/
theorem map_succAbove_barycenter_eq_edgeMiddle (l : Fin 3) (a b : Fin 3)
    (h : l.succAbove 0 = a ∧ l.succAbove 1 = b) :
    stdSimplex.map l.succAbove stdSimplex.barycenter = TetraSystem.edgeMiddle a b := by
  rw [TetraSystem.edgeMiddle, ← h.1, ← h.2]
  exact congrArg (stdSimplex.map · stdSimplex.barycenter) (funext fun i => by fin_cases i <;> rfl)

section Loops

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C] {γ : Grading G C}
  {hγ : γ.IsGFusion k} {n : G → ℕ} {S : ∀ a, Fin (n a) → C}
  {hS : ∀ a, γ.IsRepresentativeSimples k a (S a)}
  [∀ (g : G) (V : C), HasBiproduct
    (summand ((Reps.ofFamily hγ n S hS).S g) (duals ((Reps.ofFamily hγ n S hS).S g)) V)]
  [Nonempty (Reps.ofFamily hγ n S hS).Label]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {dec : ∀ (a : G) (A : γ.GCentre), (Crossing.structure' hγ.anchor cr).grading.component a A →
    ColourSplit (Reps.ofFamily hγ n S hS) a A}
  (L : TransportLaws.{0} φ (Reps.ofFamily hγ n S hS))
  (U : UnionLaws.{0} φ (Reps.ofFamily hγ n S hS))
  {P : Filling (Crossing.structure' hγ.anchor cr) φ}

omit [IsAdditiveSpherical k C] in
/-- The paths of the rim do not see the morphisms. -/
theorem rimPath_withHom (P : Filling (Crossing.structure' hγ.anchor cr) φ)
    (h : ∀ c, rowObj (Crossing.structure' hγ.anchor cr) P.colouring.colour
        (P.colouring.inputs c) ⟶
      rowObj (Crossing.structure' hγ.anchor cr) P.colouring.colour (P.colouring.outputs c)) (q) :
    rimPath { P with colouring := { P.colouring with hom := h } } q = rimPath P q := by
  have hc : cornerPath { P with colouring := { P.colouring with hom := h } } = cornerPath P :=
    funext fun v => by rcases v with p | p <;> rfl
  unfold rimPath
  rw [hc]

/-- **An exterior system is one of the filling with other morphisms at the coupons.** -/
theorem ExteriorSystem.rimRelated_withHom (E : ExteriorSystem (graphRim hγ _ dec P))
    (h : ∀ c, rowObj (Crossing.structure' hγ.anchor cr) P.colouring.colour
        (P.colouring.inputs c) ⟶
      rowObj (Crossing.structure' hγ.anchor cr) P.colouring.colour (P.colouring.outputs c)) :
    RimRelated (graphRim hγ _ dec) L U { P with colouring := { P.colouring with hom := h } }
      ((L.kernel U).theory.act E.exterior.toSurface ((L.kernel U).markProj E.mark fun m =>
        systemSumWith (holonomyDegree φ E.exterior.cob.charMap E.path) E.system
          (Reps.ofFamily hγ n S hS).gp (Reps.ofFamily hγ n S hS).gn
          (Reps.ofFamily hγ n S hS).labelsOfDegree
          (fun a b e => Finset.range ((Reps.ofFamily hγ n S hS).rank a b e))
          (Reps.ofFamily hγ n S hS).weight
          (PivotalCategoryB.categoryDim k ((Reps.ofFamily hγ n S hS).S 1)) fun χ ν =>
            rimWeight hγ _ dec { P with colouring := { P.colouring with hom := h } }
                (Function.extend E.exterior.place χ fun _ => Classical.arbitrary _)
                (Function.extend E.exterior.place ν fun _ => 0) *
              E.markIndicator m χ ν)) := by
  let D : ExteriorData { P with colouring := { P.colouring with hom := h } } :=
    { cob := E.exterior.cob
      toSurface := E.exterior.toSurface
      place := E.exterior.place
      isClosedEmbedding := E.exterior.isClosedEmbedding
      range_eq := E.exterior.range_eq
      apply_incl₁ := E.exterior.apply_incl₁
      image_incl₀ := E.exterior.image_incl₀
      orientation_eq := E.exterior.orientation_eq
      charMap_homotopic := E.exterior.charMap_homotopic }
  have hrim : ∀ (t : RimIndex P.graph) (l : Fin 3)
      (q : ↥(supportFree P E.exterior.place)),
      E.exterior.place q = rimFace P.graph t (stdSimplex.vertex l) → (E.path q).Homotopic
        ((E.homotopy.toHomotopy.evalAt q).trans (rimPath P ⟨E.exterior.place q, q.2⟩)) := by
    intro t l q hq
    obtain ⟨i, hi⟩ := exists_graphRim_face_eq hγ _ dec P t
    exact E.path_rim i l q (hq.trans (DFunLike.congr_fun hi _).symm)
  let E₁ : ExteriorSystem
      (graphRim hγ _ dec { P with colouring := { P.colouring with hom := h } }) :=
    { exterior := D
      mark := E.mark
      system := E.system
      isGlued := E.isGlued
      isOriented := E.isOriented
      freeFaces_eq := E.freeFaces_eq
      homotopy := E.homotopy
      path := E.path
      path_rim := fun i l q hq => by
        refine (hrim ((Fintype.equivFin (RimIndex P.graph)).symm i) l q hq).trans ?_
        exact Path.Homotopic.hcomp (Path.Homotopic.refl _)
          (rimPath_withHom P h ⟨E.exterior.place q, q.2⟩ ▸ Path.Homotopic.refl _)
      path_mark := E.path_mark }
  exact ⟨E₁, rfl⟩

open scoped Classical in
/-- **With a product and sums of all colours of slits the morphisms at one coupon span.** -/
theorem ExteriorSystem.span_withHom_eq_top
    (hc0 : PivotalCategoryB.categoryDim k ((Reps.ofFamily hγ n S hS).S 1) ≠ 0)
    (htot : ∀ a,
      (∀ hi lo : (Reps.ofFamily hγ n S hS).Label, hi.1 = (P.colouring.degree a)⁻¹ → lo.1 = 1 →
        ∃! l, (arcSplit hγ _ dec P a).hi l = hi ∧ (arcSplit hγ _ dec P a).lo l = lo) ∧
      (∀ l, (arcSplit hγ _ dec P a).q l ≫ (arcSplit hγ _ dec P a).p l = 𝟙 _) ∧
      ∀ l l', l ≠ l' → (arcSplit hγ _ dec P a).q l ≫ (arcSplit hγ _ dec P a).p l' = 0)
    (E : ExteriorSystem (graphRim hγ _ dec P)) (c : Fin P.graph.coupons)
    [Subsingleton (Fin P.graph.coupons)] [ConnectedSpace E.exterior.cob.W]
    [ConnectedSpace E.exterior.cob.xBase₁.M]
    (h : E.exterior.cob.xBase₁.M × I ≃ₜ E.exterior.cob.W)
    (h₁ : ∀ m, h (m, 0) = E.exterior.cob.incl₁ m)
    (h₀ : ∀ m (s : I), h (m, s) ∈ range E.exterior.cob.incl₀ ↔ (s : ℝ) = 1) :
    Submodule.span k (range fun h : ∀ c,
        rowObj (Crossing.structure' hγ.anchor cr) P.colouring.colour (P.colouring.inputs c) ⟶
          rowObj (Crossing.structure' hγ.anchor cr) P.colouring.colour (P.colouring.outputs c) =>
      (L.kernel U).markProj E.mark fun m =>
        systemSumWith (holonomyDegree φ E.exterior.cob.charMap E.path) E.system
          (Reps.ofFamily hγ n S hS).gp (Reps.ofFamily hγ n S hS).gn
          (Reps.ofFamily hγ n S hS).labelsOfDegree
          (fun a b e => Finset.range ((Reps.ofFamily hγ n S hS).rank a b e))
          (Reps.ofFamily hγ n S hS).weight
          (PivotalCategoryB.categoryDim k ((Reps.ofFamily hγ n S hS).S 1)) fun χ ν =>
            rimWeight hγ _ dec { P with colouring := { P.colouring with hom := h } }
                (Function.extend E.exterior.place χ fun _ => Classical.arbitrary _)
                (Function.extend E.exterior.place ν fun _ => 0) *
              E.markIndicator m χ ν) = ⊤ := by
  let R := Reps.ofFamily hγ n S hS
  obtain ⟨V, η, ρ, hV, hVo, hVf, hη, hone, hside, hmid, hsum⟩ := E.exists_lens_rim c
  have hplace := E.exterior.isClosedEmbedding.injective
  let E' : ExteriorSystem (graphRim hγ R dec P) :=
    { exterior := E.exterior
      mark := E.mark
      system := V
      isGlued := hV
      isOriented := hVo
      freeFaces_eq := hVf.trans E.freeFaces_eq
      homotopy := E.homotopy
      path := η
      path_rim := fun i l q hq => by
        refine (hη _ (Or.inl ?_)).trans (E.path_rim i l q hq)
        obtain ⟨z, hz, hzq⟩ := E.exterior.image_incl₀.ge
          (hq ▸ (graphRim hγ R dec P).face_mem i (stdSimplex.vertex l) :
            E.exterior.place q ∈ _)
        exact hplace hzq ▸ hz
      path_mark := fun v => (hη _ (Or.inr ⟨_, rfl⟩)).trans (E.path_mark v) }
  have htop := span_markProj_rimFunctional_eq_top hγ hS hc0 L U E' h h₁ h₀
  refine eq_top_iff.2 (le_of_eq_of_le htop.symm (Submodule.span_mono ?_))
  rintro _ ⟨Φ, hΦ, rfl⟩
  -- the morphism at the coupon for the functional
  let s := wholeSegment (P.graph.size_pos c)
  let at₀ : s.DoublePoint → P.bare.W := fun y => rimDouble P.graph c y
  have hat : ∀ (j : Fin (P.graph.size c)) (m : Fin 4) (e : Bool) (l : Fin 3),
      at₀ (s.innerSide [] (cellPlace (P.graph.size_pos c) j m, e) l).1.1 =
        rimSheet P.graph c (!e) (stdFace (P.graph.size_pos c) (cellTriangle j m)
          (stdSimplex.map l.succAbove stdSimplex.barycenter)) := fun j m e l =>
    rimDouble_doubleTri P.graph c j m e _
  have hcut : ∀ e j, colourDeg ρ ((s.doublePattern []).collarSystem id)
      (s.innerSide [] ((j, .inr true), e) 2) =
      (bif e then P.colouring.inElem c j else P.colouring.outElem c j)⁻¹ := fun e j => by
    obtain ⟨q, -, hq, hρ⟩ := hside ((j, .inr true), e) 2
    have hat' := hq.trans (hat j 3 e 2)
    rw [hρ, (E.colourDeg_cutSide c (!e) j (hat'.trans ?_)).2]
    · cases e <;> rfl
    · exact (congrArg (fun z => rimSheet P.graph c (!e) (stdFace _ _ z))
        (map_succAbove_barycenter_eq_edgeMiddle _ _ _ (by decide)))
  have hslit : ∀ e j b, colourDeg ρ ((s.doublePattern []).collarSystem id)
      (s.innerSide [] ((j, .inl b), e) (bif b then 2 else 0)) =
      bif b then (P.colouring.degree (sideArc P.graph c (!e) j))⁻¹ else 1 := fun e j b => by
    obtain ⟨q, -, hq, hρ⟩ := hside ((j, .inl b), e) (bif b then 2 else 0)
    rw [hρ]
    have hdeg : ∀ a, E.exterior.place q = slitSide P.graph a b →
        colourDeg (holonomyDegree φ E.exterior.cob.charMap E.path) E.system q =
          bif b then (P.colouring.degree a)⁻¹ else 1 := fun a h => (E.colourDeg_slitSide a b h).2
    refine hdeg _ (hq.trans ?_)
    obtain ⟨h₁, h₂⟩ := cellSide_slit_perm P.graph c j
    cases b <;> cases e
    · exact ((hat j 2 false 0).trans (congrArg (fun z => rimSheet P.graph c true (stdFace _ _ z))
        (map_succAbove_barycenter_eq_edgeMiddle _ _ _ (by decide)))).trans h₂
    · exact (hat j 2 true 0).trans (congrArg (fun z => rimSheet P.graph c false (stdFace _ _ z))
        (map_succAbove_barycenter_eq_edgeMiddle _ _ _ (by decide)))
    · exact ((hat j 1 false 2).trans (congrArg (fun z => rimSheet P.graph c true (stdFace _ _ z))
        (map_succAbove_barycenter_eq_edgeMiddle _ _ _ (by decide)))).trans h₁
    · exact (hat j 1 true 2).trans (congrArg (fun z => rimSheet P.graph c false (stdFace _ _ z))
        (map_succAbove_barycenter_eq_edgeMiddle _ _ _ (by decide)))
  obtain ⟨hom, hhom⟩ := exists_hom_collarKernel_eq_rimWeight hγ R dec P hc0
    htot c ρ hone hcut hslit fun a b =>
      Φ (Function.extend at₀ a fun _ => Classical.arbitrary R.Label)
        (Function.extend at₀ b fun _ => 0)
  refine ⟨hom, congrArg _ (funext fun m => (Eq.symm ?_))⟩
  refine (hsum Φ hΦ hc0 m).trans ?_
  refine systemSumWith_congr E.system (ρ₁ := holonomyDegree φ E.exterior.cob.charMap E.path)
    _ _ _ _ _ _ fun χ ν hχ hν => ?_
  refine congrArg (· * _) (hhom _ _ (fun d l => ?_) fun d => ?_)
  · obtain ⟨q, hqe, hq, hρ⟩ := hside d l
    rw [hρ, ← hq, hplace.extend_apply]
    exact R.mem_labelsOfDegree.1 (hχ q hqe)
  · obtain ⟨q, hqf, hq, hst⟩ := hmid d
    rw [← hq, hplace.extend_apply, ← Finset.mem_range]
    refine hst (fun a b e => Finset.range (R.rank a b e)) _ ▸ ?_
    have hχ' : Function.extend E.exterior.place χ (fun _ => Classical.arbitrary R.Label) ∘
        E.exterior.place = χ := funext fun z => hplace.extend_apply _ _ z
    rw [hχ']
    exact hν q hqf

end Loops

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {X : Type v'}
  [TopologicalSpace X] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C] [HasFiniteBiproducts C]

/-- **Related vectors span for some splittings of the colours.** -/
theorem exists_dec_span_rimRelated (x : X) (T : PointedEilenbergMacLaneOne G X x)
    (γ : Grading G C) (hγ : γ.IsGFusion k) (n : G → ℕ) (S : ∀ a, Fin (n a) → C)
    (hS : ∀ a, γ.IsRepresentativeSimples k a (S a))
    (hdim : ∑ i, StateSum.sphericalTrace k (S 1 i) (𝟙 _) ^ 2 ≠ 0)
    [PathConnectedSpace X] [Nonempty (Reps.ofFamily hγ n S hS).Label] :
    ∃ dec : ∀ (a : G) (A : γ.GCentre),
        (Crossing.structure' hγ.anchor fun g A =>
            Crossing.ofAnchor (hγ.anchor g) A).grading.component a A →
          ColourSplit (Reps.ofFamily hγ n S hS) a A,
      ∀ (L : TransportLaws.{0} T.fundamentalGroupEquiv (Reps.ofFamily hγ n S hS))
        (U : UnionLaws.{0} T.fundamentalGroupEquiv (Reps.ofFamily hγ n S hS))
        (M : XManifold.{0} X x 2), ConnectedSpace M.M → Submodule.span k
        {y | ∃ (P : Filling (Crossing.structure' hγ.anchor fun g A =>
            Crossing.ofAnchor (hγ.anchor g) A) T.fundamentalGroupEquiv)
          (z : (L.kernel U).theory.space P.surface) (e : P.surface.XHomeomorph M),
          RimRelated (graphRim hγ (Reps.ofFamily hγ n S hS) dec) L U P z ∧
            y = (L.kernel U).theory.act e z} = ⊤ := by
  classical
  set R := Reps.ofFamily hγ n S hS with hR
  let φ := T.fundamentalGroupEquiv
  have hc0 : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0 := by
    rw [R.categoryDim_eq_sum 1]
    exact hdim
  obtain ⟨A, dec₀, hA, hdec⟩ := exists_colourSplit_total R hγ hc0
  let dec : ∀ (a : G) (B : γ.GCentre),
      (Crossing.structure' hγ.anchor fun g A =>
          Crossing.ofAnchor (hγ.anchor g) A).grading.component a B → ColourSplit R a B :=
    fun a B h => dec₀ a B h
  refine ⟨dec, fun L U M _ => ?_⟩
  refine span_rimRelated_of_forall_pos hγ hS hc0 L U (isNaturalRim_graphRim hγ R dec)
    T.isEilenbergMacLaneOne M fun g e hg he p hp hB => ?_
  -- the filling by coloured loops
  let f := modelCharMap M e
  have hf : f (e p) = x := modelCharMap_basepoint M e hp
  obtain ⟨aT, cT⟩ := (nonempty_loopTracks hg (e p) f hf).some
  let u := colouringOfTracks φ (loopsMap hg (e p) f) aT cT
    (Crossing.structure' hγ.anchor fun g A => Crossing.ofAnchor (hγ.anchor g) A)
    (fun a => A (trackDegree φ (loopsMap hg (e p) f) aT a)) (fun a => hA _) fun _ => 0
  let P := loopsFilling hg (e p) f hf u
  obtain ⟨xe⟩ := nonempty_loopsFilling_surface_xHomeomorph M hg e he hp hB u
  obtain ⟨E⟩ := nonempty_exteriorSystem_graphRim hγ R dec P
  obtain ⟨h, h₁, h₀⟩ := exists_loopsExterior_homeomorph hg (e p) f hf u E.exterior
  have : ConnectedSpace E.exterior.cob.W := h.surjective.connectedSpace h.continuous
  have : ConnectedSpace P.surface.M := inferInstanceAs (ConnectedSpace (Model.surface g).carrier)
  let d := E.exterior.toSurface.toDiffeomorph.toHomeomorph
  have : ConnectedSpace E.exterior.cob.xBase₁.M :=
    d.symm.surjective.connectedSpace d.symm.continuous
  have : Subsingleton (Fin P.graph.coupons) := inferInstanceAs (Subsingleton (Fin 1))
  let act : (L.kernel U).theory.space E.exterior.cob.xBase₁ ≃ₗ[k] (L.kernel U).theory.space M :=
    ((L.kernel U).theory.act E.exterior.toSurface).trans ((L.kernel U).theory.act xe)
  have htop := E.span_withHom_eq_top L U hc0 (fun a => hdec _ _) (0 : Fin 1)
    ((d.prodCongr (Homeomorph.refl I)).trans h) h₁ fun m s => h₀ _ s
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨y, rfl⟩ := act.surjective y
  refine Submodule.mem_comap.1
    (show y ∈ Submodule.comap act.toLinearMap (Submodule.span k _) from ?_)
  refine htop.ge.trans ?_ (Submodule.mem_top (x := y))
  refine Submodule.span_le.2 ?_
  rintro _ ⟨hom, rfl⟩
  exact Submodule.subset_span ⟨loopsFilling hg (e p) f hf { u with hom := hom }, _, xe,
    E.rimRelated_withHom L U hom, rfl⟩

end FurtherProofs.HQFTComparison

end
