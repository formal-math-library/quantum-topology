import Canon.Bridge.Proofs.CGP.Exists.Cut
import Canon.Bridge.Proofs.CGP.Exists.FromStep
import Canon.Bridge.Proofs.CGP.Exists.Lift
import Canon.Bridge.Proofs.CGP.Graph.Isotopy
import Canon.Bridge.Proofs.CGP.Picture.OneWord.Blend
import Canon.Bridge.Proofs.CGP.PresentationReading
import Canon.Bridge.Proofs.CGP.SlicedWord
import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.RibbonGraph.Deformation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Invariance

/-!
# Values of computable presentations exist

Suppose that the drawing of the expression of a word of slices is drawn, up to isotopy, by the
word. Then a
closed diagram with a projective colour is deformable into the drawing of the closure of an
expression at a projective colour, so computable presentations have values for all Kirby colours.

## Main definitions

* `CGP.WordsAreDrawn`: the hypothesis.

## Main results

* `CGP.exists_isRenormalizedValue_of_projective`
* `CGP.exists_isRenormalizedValue`
-/

open CategoryTheory MonoidalCategory Set Function AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open QuantumGroup UnrolledSl2
open RibbonGraphB (isEmbeddingOn_ofCoords3)
open RibbonDiagramB.OtherBridge (BracketedColour rowsReading rowsExpression forgetWord
  bracketWord)
open Canon.SlicedTangle (DiagramCategory)

universe u

attribute [local instance] Bridge.weightRibbon

variable {r : ℕ} [NeZero r] [r.AtLeastTwo]

/-- The graph in space of a drawing of the expression of a word is isotopic to one drawn by the
word. -/
def WordsAreDrawn (r : ℕ) [NeZero r] [r.AtLeastTwo] : Prop :=
  ∀ (d : Canon.SlicedTangle (WeightModuleB r) (BracketedColour (WeightModuleB r)) [] [])
    (D : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty) (R : D.Realisation),
    D.figure = (rowsExpression d.slices d.isPath).figure →
      ∃ G : Canon.SpaceRibbonGraph r,
        Canon.ClosedEmbeddedRibbonGraph.IsIsotopic (R.embedded (weightLabelling D.colouring)
          isEmbeddingOn_ofCoords3 (subset_univ _) D.not_isFree_empty) G ∧
        Canon.Skein.IsDrawing (Canon.Skein.RibbonPicture.ofGraph G.1)
          ((Bridge.transfer r).mapDiagram (forgetWord d))

/-- A linear identification of space with Euclidean space. -/
def spaceEquiv : (ℝ × ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearEquiv.ofBijective Skein.ofCoords3.toLinearMap
    (by
      have hi : Function.Injective Skein.ofCoords3.toLinearMap :=
        injOn_univ.1 isEmbeddingOn_ofCoords3.injOn
      exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [Module.finrank_prod])).1 hi⟩)).toContinuousLinearEquiv

open RibbonDiagramB.OtherBridge in
/-- **A closed diagram with a projective colour has a value.** -/
theorem exists_isRenormalizedValue_of_projective (hA : WordsAreDrawn r)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t)
    (Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
      RibbonGraphB.Boundary.empty)
    (hp : ∃ ρ, Projective (Λ.colouring.ribbon ρ)) :
    ∃ (E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
      (D : RibbonGraphB.Diagram
        (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
        RibbonGraphB.Boundary.empty) (x : ℂ),
      D.figure = E.figure ∧ D.IsDeformableTo Λ ∧
        RibbonDiagramB.IsRenormalizedValue (WeightModuleB.twist r) (isProjective (WeightModuleB r))
          t E x := by
  obtain ⟨RΛ⟩ := Λ.exists_realisation
  set G : Canon.SpaceRibbonGraph r := RΛ.embedded (weightLabelling Λ.colouring)
    isEmbeddingOn_ofCoords3 (subset_univ _) Λ.not_isFree_empty with hG
  have hobj : Function.Bijective (Bridge.toOtherModule r).obj := (Bridge.moduleEquiv r).bijective
  -- a drawing of an isotopic graph, lifted to the weight modules
  obtain ⟨G', d', hiso, hdraw⟩ := Canon.Skein.RibbonLevel.exists_isIsotopic_isDrawing G
  obtain ⟨d, rfl⟩ := (Bridge.transfer r).exists_mapDiagram_eq hobj (s := []) (t := []) d'
  -- the word has a projective colour
  have hedge : Canon.HasEdgeColouredIn d (isProjective (WeightModuleB r)) := by
    obtain ⟨ρ, hρ⟩ := hp
    obtain ⟨e, he⟩ := (RΛ.strandEquiv (weightLabelling Λ.colouring) isEmbeddingOn_ofCoords3
      (subset_univ _) Λ.not_isFree_empty).surjective ρ
    have hproj : G.HasProjectiveStrand := by
      refine ⟨e, ?_⟩
      show Projective ((RΛ.embedded (weightLabelling Λ.colouring) isEmbeddingOn_ofCoords3
        (subset_univ _) Λ.not_isFree_empty).1.strandColour e)
      rw [RΛ.strandColour_embedded, ← RΛ.strandEquiv_apply, he]
      exact (Bridge.projective_toOtherObj_iff _).2 hρ
    obtain ⟨e', he'⟩ :=
      (Canon.SpaceRibbonGraph.hasProjectiveStrand_iff_of_isIsotopic hiso).1 hproj
    obtain ⟨y, hy, a, ha, hac⟩ := Canon.Skein.RibbonLevel.exists_end_of_isDrawing hdraw e'
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    rw [Canon.SlicedTangle.Slice.src_mapColours, Canon.SlicedTangle.Slice.tgt_mapColours,
      ← List.map_append] at ha
    obtain ⟨a, ha', rfl⟩ := List.mem_map.1 ha
    refine ⟨x, hx, a, ha', (Bridge.projective_toOtherObj_iff _).1 ?_⟩
    rw [← hac] at he'
    exact he'
  -- the cut expression and its drawing
  obtain ⟨V, hV, T, hT⟩ := exists_cutExpression d hedge
  obtain ⟨D, hD⟩ := RibbonDiagramB.isDrawn (RibbonDiagramB.closure T)
  obtain ⟨RD⟩ := D.exists_realisation
  obtain ⟨D', hD'⟩ := RibbonDiagramB.isDrawn
    (rowsExpression (bracketWord d).slices (bracketWord d).isPath)
  obtain ⟨RD'⟩ := RibbonGraphB.Diagram.exists_realisation D'
  have hrows : rowsReading.value (RibbonDiagramB.closure T) =
      rowsReading.value (rowsExpression (bracketWord d).slices (bracketWord d).isPath) :=
    hT.trans ((rowsValue_rowsExpression (bracketWord d)).trans
      ((Category.id_comp _).trans (Category.comp_id _))).symm
  have hdef : D.IsDeformableTo D' :=
    (isomorphic_of_rowsValue_eq hrows hD hD').isDeformableTo
      RibbonGraphB.Boundary.isCentred_empty RibbonGraphB.Boundary.isCentred_empty
  have hisoD := hdef.isIsotopic (Lab := fun K => weightLabelling K) (F := Bridge.toOtherObj)
    isEmbeddingOn_ofCoords3 (fun p => RibbonGraphB.preserves_ofCoords3 p) (fun _ _ => rfl)
    (fun K K' _ _ he ha => (Bridge.transfer r).labelling_lab_eq K K' he ha) RD RD'
  obtain ⟨G'', hiso', hdraw'⟩ := hA _ D' RD' hD'
  have hfg : forgetWord (bracketWord d) = d :=
    Canon.SlicedTangle.ext (slices_forget_bracketWord d)
  rw [hfg] at hdraw'
  have hiso'' : Canon.ClosedEmbeddedRibbonGraph.IsIsotopic
      (RD.embedded (weightLabelling D.colouring) isEmbeddingOn_ofCoords3 (subset_univ _)
        D.not_isFree_empty) G :=
    (.trans _ _ _ hisoD (.trans _ _ _ hiso' (.trans _ _ _ (Canon.Skein.OneWord.isIsotopic_of_isDrawing hdraw' hdraw) (.symm _ _ hiso))))
  refine ⟨_, D, _, hD, ?_, ⟨ht.1, V, hV, T, .refl _, rfl⟩⟩
  exact RibbonGraphB.Exists.isDeformableTo_of_isIsotopic RD RΛ (weightLabelling D.colouring)
    (weightLabelling Λ.colouring) (fun _ _ h => (Bridge.moduleEquiv r).injective h)
    (fun c c' h => (Bridge.transfer r).arrow_eq_of_labelling_lab_eq hobj Λ.colouring D.colouring h)
    spaceEquiv hiso''

omit [NeZero r] in
/-- The modules in a Kirby colour at a parameter that is no integer are projective. -/
theorem projective_of_mem_kirbyColor {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) {U : WeightModuleB r}
    (hU : U ∈ (kirbyColor r α).support) : Projective U := by
  classical
  refine (Bridge.projective_toOtherObj_iff U).1
    (Canon.projective_of_isKirbyColour
      (Bridge.isKirbyColour_mapDomain hα) ?_)
  rw [Finsupp.mapDomain_support_of_injective
    (show Function.Injective (Bridge.toOtherObj (r := r)) from (Bridge.moduleEquiv r).injective)]
  exact Finset.mem_image_of_mem _ hU

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T : RibbonGraphB.InManifold (WeightModuleB r) o}
  {w : singularCohomologyB ℤ ↥(T.support)ᶜ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}
  {n : ℕ} {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram
    (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons}
  {g : Fin Λ.graph.ribbons → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- **A computable presentation has a value for all Kirby colours of the prescribed degrees.** -/
theorem exists_isRenormalizedValue (hA : WordsAreDrawn r)
    (hr : 2 ≤ r) (h : IsComputablePresentation T w Tb φ Λ κ g) (α : Fin n → ℂ)
    (hα : ∀ i, ((α i : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) = g (κ i)) :
    ∃ v : ℂ, IsKirbyColouredValue r Λ κ α v := by
  classical
  obtain ⟨t, ht⟩ := exists_isModifiedTrace r
  have hpres := h.1.1
  have key : ∀ V ∈ Fintype.piFinset fun i => (kirbyColor r (α i)).support,
      ∃ x : ℂ, ∃ (Λ' : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty :
          RibbonGraphB.Boundary (WeightModuleB r)) RibbonGraphB.Boundary.empty)
        (E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit),
        Λ.IsRecolouring κ V Λ' ∧
          (∃ D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty :
              RibbonGraphB.Boundary (WeightModuleB r)) RibbonGraphB.Boundary.empty,
            D.figure = E.figure ∧ D.IsDeformableTo Λ') ∧
          RibbonDiagramB.IsRenormalizedValue (WeightModuleB.twist r)
            (isProjective (WeightModuleB r)) t E x := by
    intro V hV
    obtain ⟨Λ', hΛ'⟩ :=
      Λ.exists_isRecolouring_of_annular κ hpres.2.1 (fun i => (hpres.2.2.1 i).1) V
    have hproj : ∃ ρ, Projective (Λ'.colouring.ribbon ρ) := by
      obtain ⟨ρ, X, hX, hP⟩ : ∃ ρ X, ((∀ i, ∀ s ∈ Icc (0 : ℝ) 1,
          Λ.strand ρ 0 ≠ Λ.strand (κ i) s) ∧ X = Λ.colouring.ribbon ρ ∨
          ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, Λ.strand ρ 0 = Λ.strand (κ i) s ∧ X = V i) ∧
            Projective X := by
        rcases h.2 with ⟨hn, hg⟩ | ⟨hn, ρ, hρ⟩
        · let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
          refine ⟨κ i, V i, Or.inr ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl, rfl⟩,
            projective_of_mem_kirbyColor (fun k hk => hg i k ?_) (Fintype.mem_piFinset.1 hV i)⟩
          rw [← hα i, hk]
        · refine ⟨ρ, _, Or.inl ⟨fun i => ?_, rfl⟩, hρ⟩
          exact (hn ▸ i : Fin 0).elim0
      have hz : (Λ.strand ρ 0,
          ((1 : ℝ) * RibbonGraphB.outward (Λ.graph.dir ρ)) • deriv (Λ.strand ρ) 0,
          (1 : ℝ) • Λ.framing ρ 0 + (0 : ℝ) • deriv (Λ.strand ρ) 0, X) ∈ Λ'.figure.1 := by
        rw [hΛ'.2]
        exact ⟨_, ⟨ρ, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩, hX⟩
      obtain ⟨ρ', s', -, a', -, b', -, c', e⟩ := hz
      obtain ⟨-, -, -, rfl⟩ : _ ∧ _ ∧ _ ∧ X = Λ'.colouring.ribbon ρ' := by
        simpa only [Prod.mk.injEq] using e
      exact ⟨ρ', hP⟩
    obtain ⟨E, D, x, hDE, hdef, hx⟩ :=
      exists_isRenormalizedValue_of_projective hA ht Λ' hproj
    exact ⟨x, Λ', E, hΛ', ⟨D, hDE, hdef⟩, hx⟩
  choose v hv using key
  refine ⟨_, hr, fun V => if hV : V ∈ Fintype.piFinset fun i => (kirbyColor r (α i)).support
    then v V hV else 0, fun V hV => ?_, rfl⟩
  obtain ⟨Λ', E, hrec, hD, hval⟩ := hv V hV
  simp only [dif_pos hV]
  exact ⟨Λ', hrec, hr, t, ht, E, hD, hval⟩

end CGP

end
