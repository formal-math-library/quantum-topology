/-
The coloured value of a presentation of the empty graph at r = 2 by an Alexander–Conway function.
-/
import Canon.Bridge.Proofs.CGP.FigureValue
import Canon.Bridge.Proofs.CGP.Picture.WordsDrawn
import Canon.Bridge.Proofs.CGP.Torsion.Value
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.RTwoClosedFormula

/-!
# The value of a presentation of the empty graph at `r = 2`

On a surgery presentation of the empty graph by a link with a component, the value of the
renormalised invariant with reduced Kirby colours is the product of the halved modified
dimensions times the formula of the older part of the library in an Alexander–Conway function of the link of
the annuli.

## Main results

* `Export.exists_conwayFunction_of_isColouredValue`
-/

open CategoryTheory Set
open scoped Manifold ContDiff

noncomputable section

namespace Export

open CGP QuantumGroup UnrolledSl2 Metric

attribute [local instance] CGP.Bridge.weightRibbon

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T : RibbonGraphB.InManifold (WeightModuleB 2) o} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {Λ : RibbonGraphB.Diagram
    (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB 2))
    RibbonGraphB.Boundary.empty}
  {κ : Fin n → Fin Λ.graph.ribbons}

/-- The linking matrix of a presentation is that of the link of its annuli, entry by entry. -/
theorem linkingMatrix_eq_annuliLink (h : IsSurgeryPresentation Tb φ Λ κ T) (i j : Fin n) :
    L.linkingMatrix (fun i => (Tb.corePair i).sphereLinkingNumber 0 1) i j =
      (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).linkingMatrix i j := by
  obtain ⟨-, -, -, -, -, hfn⟩ := h.exists_tubeFraming
  have hf : (fun i => (Tb.corePair i).sphereLinkingNumber 0 1) = fun i =>
      (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).framingNumber i :=
    funext fun i => (hfn i).symm
  have hm := congrFun (congrFun (Knot.IntFramedLink.linkingMatrix_toSphere_ofPeriodOne
    (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1) (Equiv.refl (Fin n))) i) j
  rw [hf]
  exact (congrFun (congrFun (congrArg
    (fun L' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n =>
      L'.linkingMatrix fun i => (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).framingNumber i)
    h.link_eq) i) j).trans hm

/-- **The coloured value of a presentation of the empty graph at `r = 2`**: at reduced Kirby
colours of lifts that are no even integers it is the formula in an Alexander–Conway function of
the link of the annuli, with the linking matrix of the presentation. -/
theorem exists_conwayFunction_of_isColouredValue (h : IsSurgeryPresentation Tb φ Λ κ T)
    (hT : T.support = ∅) (hn : n ≠ 0) {α : Fin n → ℂ} (hα : ∀ i, ∀ j : ℤ, α i ≠ 2 * j) {v : ℂ}
    (hv : IsColouredValue 2 Λ κ (fun j => reducedKirbyColor (α j)) v) :
    ∃ f : (Fin n → ℂ) → ℂ,
      (Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1).toLink.IsAlexanderConwayFunction f ∧
      v = (∏ j, CGP.modifiedDim 2 (α j + 1) / 2) *
        (-2 * Complex.I * f (fun j => Real.pi * Complex.I / 2 * (1 - (α j + 1))) *
          Complex.exp (Real.pi * Complex.I / 2 * ∑ i, ∑ j,
            ((α i + 1) * (α j + 1) - 1) / 2 *
              (L.linkingMatrix (fun i => (Tb.corePair i).sphereLinkingNumber 0 1) i j : ℂ))) := by
  obtain ⟨R⟩ := Λ.exists_realisation
  let R₀ : h.rest.Realisation := R.withoutAnnuli h.annular_of_mem
  set G := h.readingGraph R₀ with hG₀
  have hGimg : G.1.image = ∅ := by
    rw [hG₀, h.image_readingGraph, h.rest_support_eq_empty hT, image_empty]
  have hpieces : G.1.numLoops = 0 ∧ G.1.numEdges = 0 ∧ G.1.numCoupons = 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> refine not_ne_iff.1 fun hne => ?_
    · exact eq_empty_iff_forall_notMem.1 hGimg
        (G.1.curve (.inl ⟨0, Nat.pos_of_ne_zero hne⟩) 0)
        (Or.inl (mem_iUnion.2 ⟨.inl ⟨0, Nat.pos_of_ne_zero hne⟩, 0, mem_univ _, rfl⟩))
    · exact eq_empty_iff_forall_notMem.1 hGimg
        (G.1.curve (.inr ⟨0, Nat.pos_of_ne_zero hne⟩) 0)
        (Or.inl (mem_iUnion.2 ⟨.inr ⟨0, Nat.pos_of_ne_zero hne⟩, 0,
          left_mem_Icc.2 zero_le_one, rfl⟩))
    · exact eq_empty_iff_forall_notMem.1 hGimg
        (G.1.coupon ⟨0, Nat.pos_of_ne_zero hne⟩ (0, 0))
        (Or.inr (mem_iUnion.2 ⟨⟨0, Nat.pos_of_ne_zero hne⟩, (0, 0),
          left_mem_Icc.2 zero_le_one, rfl⟩))
  set F := Λ.annuliLink h.2.1 fun j => (h.2.2.1 j).1
  obtain ⟨D, num, hD⟩ := Canon.SurgeryRibbonDiagram.exists_depicts F G
    (by rw [hGimg]; exact disjoint_empty _)
  obtain ⟨f, hf, -, hval⟩ := hD.exists_isAlexanderConwayFunction hpieces hn
  refine ⟨f, hf, ?_⟩
  -- the value of the diagram
  let col : Fin D.numSurgery → Canon.UnrolledWeightModule 2 :=
    fun j => Canon.UnrolledWeightModule.highestWeightModule 2 (α (num.symm j) + 1)
  have hproj : ∀ i, Projective (Canon.UnrolledWeightModule.highestWeightModule 2 (α i + 1)) :=
    fun i => Canon.UnrolledWeightModule.projective_highestWeightModule_two fun h0 => by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq_zero_iff _).1 h0)
      exact hα i k (by rw [← hk, zsmul_eq_mul, mul_comm])
  obtain ⟨x, hx⟩ : ∃ x, Canon.UnrolledWeightModule.IsProjectiveRenormalizedValue 2
      (D.colour col) x := by
    refine Canon.exists_isProjectiveRenormalizedValue _ ?_
    refine hD.hasEdgeColouredIn_colour col (k := .inl ⟨0, Nat.pos_of_ne_zero hn⟩) ?_
    show Projective (col (num ⟨0, Nat.pos_of_ne_zero hn⟩))
    simp only [col, Equiv.symm_apply_apply]
    exact hproj _
  have hd : Disjoint F.toFramedLink.image G.1.image := by
    rw [hGimg]; exact disjoint_empty _
  let c₀ : Fin n → Canon.UnrolledWeightModule 2 :=
    fun i => Canon.UnrolledWeightModule.highestWeightModule 2 (α i + 1)
  have hx' : (G.withLoops F.toFramedLink c₀ hd).value = x :=
    (hD.hasValue_withLoops c₀ hx hd).value_eq
  have hv' : v = (∏ i, CGP.modifiedDim 2 (α i + 1) / 2) * x := by
    rw [eq_valueWithLoops_of_isColouredValue
        (figuresHaveValues_of_wordsAreDrawn (wordsAreDrawn 2)) h R _ hv,
      Canon.SpaceRibbonGraph.valueWithLoops, dif_pos hd]
    simp only [reducedKirbyColor, Finsupp.mapDomain_single, CGP.Bridge.toOtherObj_typicalModule]
    refine (Finset.sum_subset (s₂ := {c₀}) (fun V hV => ?_) fun V hV hV' => ?_).trans ?_
    · refine Finset.mem_singleton.2 (funext fun i => ?_)
      exact Finset.mem_singleton.1 (Finsupp.support_single_subset (Fintype.mem_piFinset.1 hV i))
    · obtain ⟨i, hi⟩ := not_forall.1 fun h' => hV' (Fintype.mem_piFinset.2 h')
      exact mul_eq_zero_of_left
        (Finset.prod_eq_zero (Finset.mem_univ i) (by exact Finsupp.notMem_support_iff.1 hi)) _
    · rw [Finset.sum_singleton, hx']
      simp only [c₀, Finsupp.single_eq_same]
      rfl
  rw [hv']
  refine congrArg ((∏ i, CGP.modifiedDim 2 (α i + 1) / 2) * ·) ?_
  refine (hval α hα x hx).trans ?_
  simp only [linkingMatrix_eq_annuliLink h]
  rfl

end Export

end
