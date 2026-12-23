/-
Values of the invariant at r = 2 of a closed manifold as values in the other part of the library.
-/
import Canon.Bridge.Proofs.CGP.Colours
import Canon.Bridge.Proofs.CGP.Exists.Value
import Canon.Bridge.Proofs.CGP.SurgeryValue
import Canon.Bridge.Proofs.CGP.Torsion.ValueExists
import Canon.CGP.ReducedInvariant
import Canon.Lemmas.RibbonGraph.InManifold
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Drawn

/-!
# The invariant at `r = 2` of a closed manifold in the other part of the library

For the empty graph, every value of the invariant at `r = 2` is one of the other part of the library on a
copy of the manifold, and a non-zero class has a value.

## Main results

* `CGP.exists_isRenormalizedTwo_of_isReducedValue`
* `CGP.exists_isReducedValue`
-/

open CategoryTheory MonoidalCategory Set Function
open scoped Manifold ContDiff

noncomputable section

namespace CGP

open AlgebraicTopology QuantumGroup UnrolledSl2 Metric

universe u

attribute [local instance] Bridge.weightRibbon

/-- At `r = 2` the module `V_{α + 1}` is projective unless `α` is an even integer. -/
theorem projective_typicalModule_two_add_one {α : ℂ}
    (hα : ((α : ℂ) : ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) ≠ 0) :
    Projective (typicalModule 2 (α + 1)) :=
  (Bridge.projective_toOtherObj_iff _).1 <| (Bridge.toOtherObj_typicalModule (r := 2) _).symm ▸
    Canon.UnrolledWeightModule.projective_highestWeightModule_two hα

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M]
  {o : Manifold.Orientation (𝓡 3) M}
  {T : RibbonGraphB.InManifold (WeightModuleB 2) o}
  {w : singularCohomologyB ℤ M (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1}

omit [T2Space M] in
/-- A presentation of the empty graph has no rest. -/
theorem IsSurgeryPresentation.rest_support_eq_empty {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : RibbonGraphB.Diagram
      (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB 2))
      RibbonGraphB.Boundary.empty}
    {κ : Fin n → Fin Λ.graph.ribbons} (h : IsSurgeryPresentation Tb φ Λ κ T)
    (hT : T.support = ∅) : h.rest.support = ∅ := by
  rw [← h.drawing_graph, RibbonGraphB.InManifold.Drawing.support_graph] at hT
  exact image_eq_empty.1 hT

omit [T2Space M] in
/-- **A value on a closed manifold is a value in the other part of the library** on every copy of it, if
figures have values. -/
theorem exists_isRenormalizedTwo_of_isReducedValue (hval : FiguresHaveValues 2)
    {X₀ : Canon.ClosedOrientedManifold 3} {e : X₀.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (he : Canon.IsOrientationPreserving X₀.orientation o.toOther e)
    {c : Canon.singularHomology 1 X₀.carrier →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    (hc : ∀ γ : C(Circle, X₀.carrier), c (Canon.loopHomologyClass γ) =
      singularCohomologyB.evalLoop ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
        (FundamentalGroup.circleLoop (ContinuousMap.comp ⟨e, e.continuous⟩ γ)) w)
    (hT : T.support = ∅) {z : ℂ}
    (hz : IsReducedValue T
      (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        ⟨Subtype.val, continuous_subtype_val⟩ w) z) :
    ∃ (D : Canon.SurgeryRibbonDiagram 2)
      (g : Fin D.numSurgery → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) (L : Canon.SpatialFramedLink),
      (Canon.ColouredTriple.ofClosed X₀ c).IsRenormalizedTwo D g L z := by
  obtain ⟨-, n, L, Tb, φ, Λ, κ, g, α, v, hcol, hcase, hα, hv, rfl⟩ := hz
  have h := hcol.1
  obtain ⟨R⟩ := Λ.exists_realisation
  let R₀ : h.rest.Realisation := R.withoutAnnuli h.annular_of_mem
  set G := h.readingGraph R₀ with hG₀
  have hrest := h.rest_support_eq_empty hT
  obtain ⟨hn, hg⟩ : n ≠ 0 ∧ ∀ j, g (κ j) ≠ 0 := by
    refine hcase.resolve_right fun ⟨hn, ρ, _⟩ => ?_
    subst hn
    refine eq_empty_iff_forall_notMem.1 hrest (Λ.strand ρ 0) ?_
    rw [IsSurgeryPresentation.rest, RibbonGraphB.Diagram.support_withoutAnnuli]
    exact Or.inl (mem_iUnion₂.2 ⟨ρ, by simp, 0, left_mem_Icc.2 zero_le_one, rfl⟩)
  have hGimg : G.1.image = ∅ := by rw [hG₀, h.image_readingGraph, hrest, image_empty]
  set Y := Canon.ColouredTriple.ofClosed (r := 2) X₀ c
  have hY : Y.graph.image = ∅ := eq_empty_iff_forall_notMem.2 fun y hy => by
    simp only [Canon.EmbeddedRibbonGraph.image, mem_union, mem_iUnion] at hy
    rcases hy with ⟨e | e, -⟩ | ⟨k, -⟩
    exacts [e.elim0, e.elim0, k.elim0]
  -- the empty graph is read
  have hread : IsReadingGraph (Y := Y) h e G := by
    refine ⟨by rw [hGimg]; exact disjoint_empty _, ?_, ?_⟩
    · rw [hG₀, h.image_readingGraph]
      exact h.image_union_rest
    have hL : IsEmpty (Fin G.1.numLoops) := ⟨fun i => eq_empty_iff_forall_notMem.1 hGimg
      (G.1.curve (.inl i) 0) (Or.inl (mem_iUnion.2 ⟨.inl i, 0, mem_univ _, rfl⟩))⟩
    have hE : IsEmpty (Fin G.1.numEdges) := ⟨fun i => eq_empty_iff_forall_notMem.1 hGimg
      (G.1.curve (.inr i) 0)
      (Or.inl (mem_iUnion.2 ⟨.inr i, 0, left_mem_Icc.2 zero_le_one, rfl⟩))⟩
    have hC : IsEmpty (Fin G.1.numCoupons) := ⟨fun i => eq_empty_iff_forall_notMem.1 hGimg
      (G.1.coupon i (0, 0)) (Or.inr (mem_iUnion.2 ⟨i, (0, 0), left_mem_Icc.2 zero_le_one, rfl⟩))⟩
    have : IsEmpty (Fin Y.graph.numLoops) := inferInstanceAs (IsEmpty (Fin 0))
    have : IsEmpty (Fin Y.graph.numEdges) := inferInstanceAs (IsEmpty (Fin 0))
    have : IsEmpty (Fin Y.graph.numCoupons) := inferInstanceAs (IsEmpty (Fin 0))
    exact ⟨Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _, Equiv.equivOfIsEmpty _ _,
      isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have hR := hread.isReadBy (h := hcol) (by rw [hY, image_empty, hT]) fun γ γ' hγ => by
    rw [singularCohomologyB.evalLoop_map]
    refine Eq.trans (congrArg c (Canon.singularHomologyMap_loopHomologyClass _ _)) ?_
    refine (hc _).trans ?_
    exact singularCohomologyB.evalLoop_congr _ _ (fun s => (hγ _).symm) w
  obtain ⟨τ, σ, hτ, hgl⟩ := h.exists_gluing_copy he
  set F := Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1
  obtain ⟨D, num, hD⟩ := Canon.SurgeryRibbonDiagram.exists_depicts F G hR.disjoint
  have hP := Canon.SurgeryRibbonDiagram.presents_of_isReadBy hτ hgl hR hD
  have hproj : ∀ i, Projective (Canon.UnrolledWeightModule.highestWeightModule 2 (α i + 1)) :=
    fun i => Canon.UnrolledWeightModule.projective_highestWeightModule_two
      ((hα i).trans_ne (hg i))
  -- the value of the diagram
  let col : Fin D.numSurgery → Canon.UnrolledWeightModule 2 :=
    fun j => Canon.UnrolledWeightModule.highestWeightModule 2 (α (num.symm j) + 1)
  obtain ⟨x, hx⟩ : ∃ x, Canon.UnrolledWeightModule.IsProjectiveRenormalizedValue 2
      (D.colour col) x := by
    refine Canon.exists_isProjectiveRenormalizedValue _ ?_
    exact hD.hasEdgeColouredIn_colour col (k := .inl ⟨0, Nat.pos_of_ne_zero hn⟩)
      (show Projective (col (num ⟨0, Nat.pos_of_ne_zero hn⟩)) from by
        rw [show col (num ⟨0, Nat.pos_of_ne_zero hn⟩) =
          Canon.UnrolledWeightModule.highestWeightModule 2 (α ⟨0, Nat.pos_of_ne_zero hn⟩ + 1)
          from congrArg (fun j => Canon.UnrolledWeightModule.highestWeightModule 2 (α j + 1))
            (num.symm_apply_apply _)]
        exact hproj _)
  refine ⟨D, _, F, Canon.ColouredTriple.isCompatible_ofClosed X₀ c, hP,
    Or.inl ⟨(Fin.equiv_iff_eq.1 ⟨num⟩) ▸ hn, fun j => hg _⟩, fun j => α (num.symm j), x,
    fun j => hα _, hx, ?_⟩
  have hd : Disjoint F.toFramedLink.image G.1.image := by
    rw [hGimg]; exact disjoint_empty _
  let c₀ : Fin F.numComponents → Canon.UnrolledWeightModule 2 :=
    fun i => Canon.UnrolledWeightModule.highestWeightModule 2 (α i + 1)
  have hx' : (G.withLoops F.toFramedLink c₀ hd).value = x :=
    (hD.hasValue_withLoops c₀ hx hd).value_eq
  have hv' : v = (∏ i, CGP.modifiedDim 2 (α i + 1) / 2) * x := by
    rw [eq_valueWithLoops_of_isColouredValue hval h R _ hv,
      Canon.SpaceRibbonGraph.valueWithLoops, dif_pos hd]
    simp only [reducedKirbyColor, Finsupp.mapDomain_single, Bridge.toOtherObj_typicalModule]
    refine (Finset.sum_subset (s₂ := {c₀}) (fun V hV => ?_) fun V hV hV' => ?_).trans ?_
    · refine Finset.mem_singleton.2 (funext fun i => ?_)
      exact Finset.mem_singleton.1 (Finsupp.support_single_subset (Fintype.mem_piFinset.1 hV i))
    · obtain ⟨i, hi⟩ := not_forall.1 fun h' => hV' (Fintype.mem_piFinset.2 h')
      exact mul_eq_zero_of_left
        (Finset.prod_eq_zero (Finset.mem_univ i) (by exact Finsupp.notMem_support_iff.1 hi)) _
    · rw [Finset.sum_singleton, hx']
      simp only [c₀, Finsupp.single_eq_same]
      rfl
  rw [hv', IsReducedValue.normalization, Matrix.signature, h.inertia_eq.1, h.inertia_eq.2,
    neg_sub, ← mul_assoc]
  congr 2
  refine Fintype.prod_equiv num _ _ fun i => ?_
  simp only [num.symm_apply_apply, Bridge.modifiedDim_eq]

variable [CompactSpace M] [ConnectedSpace M]

/-- **A non-zero class has a value** on the empty graph, if words are drawn by
graphs. -/
theorem exists_isReducedValue (hA : WordsAreDrawn 2) (hw : w ≠ 0)
    (hT : T.support = ∅) :
    ∃ z, IsReducedValue T
      (singularCohomologyB.map ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1
        ⟨Subtype.val, continuous_subtype_val⟩ w) z := by
  classical
  obtain ⟨n, L, Tb, φ, Λ, κ, g, hcol, hn, hsurj, hg⟩ :=
    exists_isPresentationColouring_of_ne_zero hw T hT (typicalModule 2 0)
  choose α hα using fun j => QuotientAddGroup.mk_surjective (g (κ j))
  obtain ⟨t, ht⟩ := exists_isModifiedTrace 2
  have h := hcol.1
  let V₀ : Fin n → WeightModuleB 2 := fun i => typicalModule 2 (α i + 1)
  obtain ⟨Λ', hΛ'⟩ :=
    Λ.exists_isRecolouring_of_annular κ h.2.1 (fun i => (h.2.2.1 i).1) V₀
  have hproj : ∃ ρ, Projective (Λ'.colouring.ribbon ρ) := by
    let i : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hz : (Λ.strand (κ i) 0,
        ((1 : ℝ) * RibbonGraphB.outward (Λ.graph.dir (κ i))) • deriv (Λ.strand (κ i)) 0,
        (1 : ℝ) • Λ.framing (κ i) 0 + (0 : ℝ) • deriv (Λ.strand (κ i)) 0, V₀ i) ∈
          Λ'.figure.1 := by
      rw [hΛ'.2]
      exact ⟨_, ⟨κ i, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, 1, one_pos, 0, rfl⟩,
        Or.inr ⟨i, 0, left_mem_Icc.2 zero_le_one, rfl, rfl⟩⟩
    obtain ⟨ρ', s', -, a', -, b', -, c', e⟩ := hz
    obtain ⟨-, -, -, e'⟩ : _ ∧ _ ∧ _ ∧ V₀ i = Λ'.colouring.ribbon ρ' := by
      simpa only [Prod.mk.injEq] using e
    exact ⟨ρ', e' ▸ projective_typicalModule_two_add_one ((hα i).trans_ne (hg i))⟩
  obtain ⟨E, D, x, hDE, hdef, hx⟩ :=
    exists_isRenormalizedValue_of_projective hA ht Λ' hproj
  refine ⟨_, fun E' X hE => ?_, n, L, Tb, φ, Λ, κ, g, α, _, hcol, Or.inl ⟨hn, hg⟩, hα,
    ⟨le_rfl, fun _ => x, fun V hV => ⟨Λ', ?_, le_rfl, t, ht, E, ⟨D, hDE, hdef⟩, hx⟩, rfl⟩, rfl⟩
  · obtain ⟨P, ρ, hP, -, -⟩ := hE
    have h0 : P.chart (P.diagram.strand ρ 0) ∈ T.support := by
      rw [← hP, RibbonGraphB.InManifold.Drawing.support_graph]
      exact mem_image_of_mem _ (Or.inl (mem_iUnion.2 ⟨ρ, mem_image_of_mem _ (left_mem_Icc.2
        zero_le_one)⟩))
    rw [hT] at h0
    exact h0.elim
  · convert hΛ' using 1
    exact funext fun i => Finset.mem_singleton.1
      (Finsupp.support_single_subset (Fintype.mem_piFinset.1 hV i))

end CGP
