import Canon.CobordismGeneral.Slices.Proofs.Evaluation
import Canon.CobordismLow.DimensionTwo.Proofs
import Canon.CobordismProgram.Wall.Proofs.Planar.Restriction
import Canon.CobordismProgram.Wall.Proofs.Planar.TiltedCrossing
import Canon.CobordismProgram.Wall.Proofs.Planar.TimeStep

/-!
# Evaluation at the crossing in dimension two

Theories on the framed surfaces with a wall are those on the sheets with rising walls, so maps out
of chains, so values at the walk downwards across one level.  The mirrored crossing is connected
by tilting to a sheet which reads as this walk, so evaluation at the crossing is a weak
equivalence once the two comparisons with chains are.

## Main results

* `CobordismProgram.Walls.Planar.isWeakEquivalence_evalCrossing_two`
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow (Opens.fieldBord Local.Index)
open CobordismLow.DimensionOne.Lists
open CobordismProgram.Excision (sideSub)
open CobordismProgram.Chains (Chain chainsDiagram multiIndex)

noncomputable section

namespace CobordismProgram.Walls.Planar

open CobordismLow

/-- The index of the 1-morphisms in dimension two. -/
theorem crossingIndex_one :
    (consFunctor 1).obj (⦋1⦌, zeroIndex 1) = multiIndex 1 0 :=
  funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

variable {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- Maps out of chains are determined by their values at a chain with the crossings of the walk
downwards, when they are by their values at that walk. -/
theorem isWeakEquivalence_precomp_elementMap_fall
    (hchains : Canon.IsWeakEquivalence
      (mapSpace.precomp (Chains.toFallClass ≫ Chains.fallClass.sub.ι) (Local.model C)))
    {q : Fin 2 → SimplexCategory} (hq : q = multiIndex 1 0) (c : Chain (op q))
    (h₀ : (c.obj 0).top = false) (h₁ : Chains.total c = [((0, false), ())]) :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (CobordismLow.Slices.elementMap (F := chainsDiagram) (d := Local.Index.mk 1 q)
        (show Chains.Element (Local.Index.mk 1 q) from some ((⟨0, Nat.one_pos⟩ : Fin 1), c)))
      (Local.model C)) := by
  subst hq
  have hc : c = Chains.fallChain := by
    refine Chains.Chain.ext_of_val h₀ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · have e : ∀ z : Chain (op (multiIndex 1 0)),
          (z.map (homOfLE (Fin.zero_le 0))).1 = [] := fun z ↦ by
        rw [show homOfLE (Fin.zero_le (0 : Fin (((op (multiIndex 1 0)).unop 0).len + 1))) = 𝟙 _
          from Subsingleton.elim _ _, z.map_id]
        rfl
      exact (e c).trans (e Chains.fallChain).symm
    · exact h₁.trans rfl
  subst hc
  convert hchains using 2
  ext e L u
  rfl

/-- **The tilted crossing reads as the walk downwards.** -/
theorem sheetElement_tiltedCrossing {c : C(TopologicalSimplex (⦋0⦌ : SimplexCategory).len, ℝ)}
    (hc : ∀ s, c s ∈ Icc (0 : ℝ) (1 / 4)) (hpos : ∀ s, 0 < c s) :
    ∃ z : Chain (Wall.crossingIndex 1).2,
      sheetElement (q := (Wall.crossingIndex 1).2) (tiltedCrossing c).bordism = some (0, z) ∧
      (z.obj 0).top = false ∧ Chains.total z = [((0, false), ())] := by
  set s : TopologicalSimplex (⦋0⦌ : SimplexCategory).len := stdSimplex.vertex 0
  have h := isSheetHeight_tiltHeight hc hpos
  refine ⟨readHeight h s, sheetElement_bordism _ h (fun z _ _ ↦
    show (if (0 : ℕ) = 0 then tiltHeight c z else 0) = _ from if_pos rfl) s, ?_, ?_⟩
  all_goals
    have hv : ∀ (t : ℝ) (j : Fin (((Wall.crossingIndex 1).2.unop 1).len + 1)),
        levelValues (q := (Wall.crossingIndex 1).2) (crossingGrid ⦋0⦌) (tiltHeight c) (t, s) j =
          t - 1 / 2 := fun t j ↦ by
      show t - 1 / 2 + c s * ((0 + 1) / 2 - 1 / 2) = _
      norm_num
  · show decide _ = false
    rw [decide_eq_false_iff_not, not_lt, hv]
    show ((0 : ℝ) + 1 / 4) / 2 - 1 / 2 ≤ 0
    norm_num
  · set k := slabAt (levelValues (q := (Wall.crossingIndex 1).2) (crossingGrid ⦋0⦌)
      (tiltHeight c)) s
    have hk : ∀ t, k t = if 0 < t - 1 / 2 then 1 else 0 := fun t ↦ by
      simp only [k, slabAt, positiveCount, hv]
      by_cases ht : 0 < t - 1 / 2
      · rw [if_pos ht, Finset.filter_true_of_mem fun _ _ ↦ ht]
        rfl
      · rw [if_neg ht, Finset.filter_false_of_mem fun _ _ ↦ ht]
        rfl
    have hmono : Monotone k := fun t t' htt ↦ by
      rw [hk, hk]
      split_ifs <;> norm_num
      linarith
    show readBetween _ k ((0 + 1 / 4) / 2) ((3 / 4 + 1) / 2) = _
    refine (readBetween_eq (slabAt_le _ s) (P := [((3 : ℝ) / 4 + 1) / 2, ((0 : ℝ) + 1 / 4) / 2])
      ⟨by norm_num, Or.inl (hmono.monotoneOn _), trivial⟩ rfl rfl).trans ?_
    change expand _ (List.map k _) = _
    simp only [List.map_cons, List.map_nil, hk]
    norm_num
    rfl

/-- The tilts from none to a quarter. -/
def tiltPath : C(TopologicalSimplex (⦋1⦌ : SimplexCategory).len, ℝ) :=
  ⟨fun s ↦ s 1 / 4, ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val).div_const 4⟩

/-- They are between none and a quarter. -/
theorem tiltPath_mem (s : TopologicalSimplex (⦋1⦌ : SimplexCategory).len) :
    tiltPath s ∈ Icc (0 : ℝ) (1 / 4) :=
  ⟨div_nonneg (s.2.1 1) (by norm_num), div_le_div_of_nonneg_right
    (stdSimplex.le_one s 1) (by norm_num)⟩

/-- The crossing without tilt and the one tilted by a quarter lie in one component of the framed
surfaces with a wall. -/
theorem π₀_mk_tiltedCrossing :
    ∃ (x₀ x₁ : ((sideSub planeWallSide).toDiagram.obj (Wall.crossingIndex 1)) _⦋0⦌),
      x₀.1 = ((tiltedCrossing (a := ⦋0⦌) 0).bordism :) ∧
      x₁.1 = ((tiltedCrossing (a := ⦋0⦌) (ContinuousMap.const _ (1 / 4))).bordism :) ∧
      SSet.π₀.mk x₀ = SSet.π₀.mk x₁ := by
  let y : ((sideSub planeWallSide).toDiagram.obj (Wall.crossingIndex 1)) _⦋1⦌ :=
    ⟨(tiltedCrossing tiltPath).bordism,
      sideSub_planarSide_le _ (sideSub_planarRegionSide_le _
        (isAdmissible_tiltedCrossing tiltPath_mem))⟩
  have hface : ∀ (i : Fin 2) (s : TopologicalSimplex (⦋0⦌ : SimplexCategory).len),
      tiltPath (TopologicalSimplex.map (SimplexCategory.δ i) s) =
        if i.succAbove (0 : Fin 1) = 1 then 1 / 4 else 0 := fun i s ↦ by
    have hs : s = stdSimplex.vertex 0 := Subtype.ext (funext fun i ↦ by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      simpa using s.2.2.trans (stdSimplex.vertex (S := ℝ) (0 : Fin 1)).2.2.symm)
    subst hs
    show stdSimplex.map (S := ℝ) i.succAbove (stdSimplex.vertex (0 : Fin 1)) (1 : Fin 2) / 4 = _
    rw [stdSimplex.map_vertex]
    fin_cases i <;> simp
  refine ⟨_, _, ?_, ?_, SSet.π₀.sound (SSet.Edge.mk' y)⟩ <;>
    refine (tiltedCrossing_reindex _ _).trans (congrArg (fun c ↦ (tiltedCrossing c).bordism)
      (ContinuousMap.ext fun s ↦ ?_))
  exacts [(hface 1 s).trans rfl, (hface 0 s).trans rfl]

/-- **The cobordism hypothesis for framed surfaces with a wall, from the comparisons with
chains.** Evaluation at the crossing is a weak equivalence when reading the sheets with rising
walls as chains is one and the chains are determined by the walk downwards. -/
theorem isWeakEquivalence_evalCrossing_two (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C)
    (hsheets : Canon.IsWeakEquivalence (mapSpace.precomp sheetsToChains (Local.model C)))
    (hchains : Canon.IsWeakEquivalence
      (mapSpace.precomp (Chains.toFallClass ≫ Chains.fallClass.sub.ι) (Local.model C))) :
    HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing 1 C) := by
  have hT := Local.isTarget_of_isSymmetricMonoidalComplete hC
  obtain ⟨E, hE, hEeval⟩ := Powers.exists_coreToCoherentNat (Wall.toWallSide 1) C
    (Wall.isWeakEquivalence_toWallSide_app 1) hC
  refine (hE.comp ?_).of_homotopyClass_eq (hEeval _ (PBordFrWallGamma.crossing 1)).symm
  change HigherCat.IsWeakEquivalence (coherentNat.evalAt (F := (sideSub planeWallSide).toDiagram)
    (G := Functor.uncurry.obj C) (Wall.crossingIndex 1) (Wall.sideCrossing 1))
  obtain ⟨x₀, x₁, h₀, h₁, hπ⟩ := π₀_mk_tiltedCrossing
  have hmirror : (mirror.app (Wall.crossingIndex 1)).app (op ⦋0⦌) (Wall.sideCrossing 1) = x₀ :=
    Subtype.ext (mirror_sideCrossing.trans h₀.symm)
  have hinv : (mirror.app (Wall.crossingIndex 1)).app (op ⦋0⦌) x₀ = Wall.sideCrossing 1 := by
    rw [← hmirror]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (NatTrans.congr_app mirror_mirror (Wall.crossingIndex 1)) (op ⦋0⦌)) (Wall.sideCrossing 1)
  have hiso : IsIso mirror := ⟨mirror, mirror_mirror, mirror_mirror⟩
  rw [← hinv, ← coherentNat.precomp_evalAt]
  refine ((CobordismGeneral.Slices.isWeakEquivalence_coherentNat_precomp_iff mirror C).2
    ((Local.isLocal_of_isIso mirror).isWeakEquivalence hT)).comp
      (IsWeakEquivalence.of_homotopyClass_eq ?_
        (DimensionOne.evalAt_eq_of_π₀_mk_eq (Wall.crossingIndex 1) hπ).symm)
  -- the tilted crossing is a sheet with a rising wall
  let c : C(TopologicalSimplex (⦋0⦌ : SimplexCategory).len, ℝ) := ContinuousMap.const _ (1 / 4)
  have hc : ∀ s, c s ∈ Icc (0 : ℝ) (1 / 4) := fun _ ↦ ⟨by norm_num [c], le_rfl⟩
  have hpos : ∀ s, 0 < c s := fun _ ↦ by norm_num [c]
  let x : (risingSheets.toDiagram.obj (Wall.crossingIndex 1)) _⦋0⦌ :=
    ⟨(tiltedCrossing c).bordism, mem_risingSheets_tiltedCrossing hc hpos⟩
  let φ : risingSheets.toDiagram ⟶ (sideSub planeWallSide).toDiagram :=
    Local.Sub.homOfLE risingSheets_le ≫ Local.Sub.homOfLE sideSub_planarRegionSide_le ≫
      Local.Sub.homOfLE sideSub_planarSide_le
  have hφx : (φ.app (Wall.crossingIndex 1)).app (op ⦋0⦌) x = x₁ := Subtype.ext h₁.symm
  rw [← hφx, ← coherentNat.precomp_evalAt]
  refine IsWeakEquivalence.comp
    ((CobordismGeneral.Slices.isWeakEquivalence_coherentNat_precomp_iff φ C).2 ?_) ?_
  · rw [mapSpace.precomp_comp, mapSpace.precomp_comp]
    exact ((isLocal_planarSide.isWeakEquivalence hT).comp
      (isWeakEquivalence_precomp_planarRegionSide hC
        ((cobordism_hypothesis_framed_dimension_two_proved C hC).2 hD).2)).comp
      (isLocal_risingSheets_planar.isWeakEquivalence hT)
  · refine (CobordismGeneral.Slices.isWeakEquivalence_evalAt_iff_precomp x).2
      ((CobordismGeneral.Slices.isWeakEquivalence_coherentNat_precomp_iff _ C).2 ?_)
    obtain ⟨z, hz, hz₀, hz₁⟩ := sheetElement_tiltedCrossing hc hpos
    have h := isWeakEquivalence_precomp_elementMap_fall hchains crossingIndex_one z hz₀ hz₁
    rw [show CobordismLow.Slices.elementMap (F := chainsDiagram)
          (d := Local.Index.mk 1 _) (show Chains.Element (Local.Index.mk 1 _) from
            some ((⟨0, Nat.one_pos⟩ : Fin 1), z)) =
        CobordismLow.Slices.elementMap x ≫ sheetsToChains from
      ((CobordismGeneral.Slices.elementMap_comp x sheetsToChains).trans (congrArg _ hz)).symm,
      mapSpace.precomp_comp] at h
    exact (Canon.IsWeakEquivalence.comp_iff_right hsheets).1 h

end CobordismProgram.Walls.Planar
