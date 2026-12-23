/-
The intervals of a grid as families of intervals.
-/
import Canon.ChainFactorization.DeligneCentre
import Canon.Lemmas.ChainFactorization.GridOrder
import Canon.Lemmas.InfinityCat.ModuleUnit.ActionEnds
import Canon.Lemmas.FieldTheoryResults.DefectTriple.ModuleIntervals

/-!
# The intervals of a grid

A morphism of grids puts each interval inside another; this gives families of intervals whose
classes are those of the operations of the intervals as algebra colours.  So the two ways to read
grids as families of intervals are naturally equivalent over pointed finite sets.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.HalfIntervals.gridFamilies`: grids as families of intervals.
* `FieldTheoryResults.DefectTriple.HalfIntervals.areNaturallyEquivalentOver_gridFamilies`: it agrees with
  any lift of the classes of the operations.
-/

open CategoryTheory Simplicial Opposite Topology FactorizationHomology InfinityCat
open ChainFactorization SSet

noncomputable section

namespace FieldTheoryResults.DefectTriple.HalfIntervals

variable {g g' g'' : CubeGrid.{1} 1}

/-- The left end of the place of one interval in another. -/
theorem lo_gridRel (γ : g ⟶ g') {i : Fin (DeltaN.numCells g.shape)}
    {j : Fin (DeltaN.numCells g'.shape)} (h : Grid.cells.map γ i = some j) :
    lo (gridRel g g' i j) =
      (2 * g.cellLo i 0 - g'.cellLo j 0 - g'.cellHi j 0) / (g'.cellHi j 0 - g'.cellLo j 0) := by
  show (gridRel g g' i j).shift 0 - (gridRel g g' i j).scale 0 = _
  rw [gridRel, RectMap.rel_shift (CubeGrid.rel_cond γ h),
    RectMap.rel_scale (CubeGrid.rel_cond γ h), ← sub_div]
  ring_nf

/-- The right end of the place of one interval in another. -/
theorem hi_gridRel (γ : g ⟶ g') {i : Fin (DeltaN.numCells g.shape)}
    {j : Fin (DeltaN.numCells g'.shape)} (h : Grid.cells.map γ i = some j) :
    hi (gridRel g g' i j) =
      (2 * g.cellHi i 0 - g'.cellLo j 0 - g'.cellHi j 0) / (g'.cellHi j 0 - g'.cellLo j 0) := by
  show (gridRel g g' i j).shift 0 + (gridRel g g' i j).scale 0 = _
  rw [gridRel, RectMap.rel_shift (CubeGrid.rel_cond γ h),
    RectMap.rel_scale (CubeGrid.rel_cond γ h), ← add_div]
  ring_nf

/-- Intervals of one fibre lie from left to right. -/
theorem hi_gridRel_le_lo_gridRel (γ : g ⟶ g') {i i' : Fin (DeltaN.numCells g.shape)}
    {j : Fin (DeltaN.numCells g'.shape)} (h : Grid.cells.map γ i = some j)
    (h' : Grid.cells.map γ i' = some j) (hlt : i < i') :
    hi (gridRel g g' i j) ≤ lo (gridRel g g' i' j) := by
  rw [hi_gridRel γ h, lo_gridRel γ h']
  refine div_le_div_of_nonneg_right ?_ (by linarith [g'.cellLo_lt_cellHi j 0])
  linarith [cellHi_lt_cellLo g hlt]

/-- The place of the interval of a point in the interval to which it goes. -/
def gridCoeff (γ : g ⟶ g') (p : Pts (intervals (gridModulesFunctor.obj g))) : RectMap 1 :=
  match Grid.cells.map γ p.1 with
  | none => RectMap.one
  | some j => gridRel g g' p.1 j

/-- A kept interval of a grid, read in the grid. -/
theorem cells_of_pointTarget (γ : g ⟶ g') {p : Pts (intervals (gridModulesFunctor.obj g))}
    {r : Pts (intervals (gridModulesFunctor.obj g'))}
    (h : pointTarget (slots (gridModulesFunctor.map γ)) p = some r) :
    Grid.cells.map γ p.1 = some r.1 := by
  have h₁ := (represents_slots (gridModulesFunctor.map γ)).2.1 p
  rw [h, Option.map_some] at h₁
  have h₂ : Grid.cells.map γ (ptsEquiv (gridModulesFunctor.obj g) p) =
      some (ptsEquiv (gridModulesFunctor.obj g') r) := h₁.symm
  have e : ptsEquiv (gridModulesFunctor.obj g) p = p.1 := index_ptsEquiv p
  have e' : ptsEquiv (gridModulesFunctor.obj g') r = r.1 := index_ptsEquiv r
  rw [e, e'] at h₂
  exact h₂

/-- The place of a kept interval. -/
theorem gridCoeff_eq (γ : g ⟶ g') {p : Pts (intervals (gridModulesFunctor.obj g))}
    {j : Fin (DeltaN.numCells g'.shape)} (h : Grid.cells.map γ p.1 = some j) :
    gridCoeff γ p = gridRel g g' p.1 j := by
  simp [gridCoeff, h]

/-- An interval of a grid is determined by its number. -/
theorem pts_grid_ext {p q : Pts (intervals (gridModulesFunctor.obj g))} (h : p.1 = q.1) : p = q :=
  (ptsEquiv (gridModulesFunctor.obj g)).injective
    ((index_ptsEquiv p).trans (h.trans (index_ptsEquiv q).symm))

/-- The places of a grid make a morphism of families. -/
theorem fits_gridCoeff (γ : g ⟶ g') :
    Fits (slots (gridModulesFunctor.map γ)) (gridCoeff γ) := by
  refine ⟨fun p r _ hm => absurd ((marked_iff p).1 hm) (Set.notMem_empty _),
    fun p q r hne hp hq => ?_⟩
  have hp' := cells_of_pointTarget γ hp
  have hq' := cells_of_pointTarget γ hq
  rw [gridCoeff_eq γ hp', gridCoeff_eq γ hq']
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact Or.inl (hi_gridRel_le_lo_gridRel γ hp' hq' h)
  · exact absurd (pts_grid_ext h) hne
  · exact Or.inr (hi_gridRel_le_lo_gridRel γ hq' hp' h)

/-- A morphism of grids as a morphism of families of intervals. -/
def gridHom (γ : g ⟶ g') :
    intervals (gridModulesFunctor.obj g) ⟶ intervals (gridModulesFunctor.obj g') :=
  reshape (slots (gridModulesFunctor.map γ)) (gridCoeff γ) (fits_gridCoeff γ)

/-- The morphism of a morphism of grids represents its operations. -/
theorem represents_gridHom (γ : g ⟶ g') :
    Represents (gridModulesFunctor.map γ) (gridHom γ) := by
  have hs := represents_slots (gridModulesFunctor.map γ)
  refine ⟨(index_reshape _ _ _).trans hs.1, fun p => ?_, fun q => ?_⟩
  · rw [gridHom, pointTarget_reshape]
    exact hs.2.1 p
  · refine ((pairwise_cellsFibre γ q).imp_of_mem fun {a b} ha hb hab => ?_)
    have h₁ := pointTarget_eq_of_mem hs (q := q) ha
    have h₂ := pointTarget_eq_of_mem hs (q := q) hb
    rw [gridHom, pointPart_reshape _ _ _ h₁, pointPart_reshape _ _ _ h₂,
      gridCoeff_eq γ (cells_of_pointTarget γ h₁), gridCoeff_eq γ (cells_of_pointTarget γ h₂)]
    refine (lo_lt_hi _).trans_le (hi_gridRel_le_lo_gridRel γ (cells_of_pointTarget γ h₁)
      (cells_of_pointTarget γ h₂) ?_)
    rw [fst_ptsEquiv_symm, fst_ptsEquiv_symm]
    exact hab

/-- The part of a kept interval under the morphism of a morphism of grids. -/
theorem pointPart_gridHom (γ : g ⟶ g') {p : Pts (intervals (gridModulesFunctor.obj g))}
    {r : Pts (intervals (gridModulesFunctor.obj g'))} (h : pointTarget (gridHom γ) p = some r) :
    pointPart (gridHom γ) p = gridRel g g' p.1 r.1 := by
  have h' : pointTarget (slots (gridModulesFunctor.map γ)) p = some r :=
    pointTarget_reshape _ _ (fits_gridCoeff γ) ▸ h
  exact (pointPart_reshape _ _ (fits_gridCoeff γ) h').trans
    (gridCoeff_eq γ (cells_of_pointTarget γ h'))

/-- The targets under the morphism of a morphism of grids, in the grid. -/
theorem cells_of_pointTarget_gridHom (γ : g ⟶ g')
    {p : Pts (intervals (gridModulesFunctor.obj g))}
    {r : Pts (intervals (gridModulesFunctor.obj g'))} (h : pointTarget (gridHom γ) p = some r) :
    Grid.cells.map γ p.1 = some r.1 :=
  cells_of_pointTarget γ (pointTarget_reshape _ _ (fits_gridCoeff γ) ▸ h)

/-- Morphisms that represent one operation have the same indices and targets. -/
theorem Represents.index_pointTarget_eq {X Y : ModuleFamily.{1}} {f : X ⟶ Y}
    {F G : intervals X ⟶ intervals Y} (hF : Represents f F) (hG : Represents f G) :
    OperadicNerve.Fam.Hom.index F = OperadicNerve.Fam.Hom.index G ∧
      pointTarget F = pointTarget G :=
  ⟨(hF.sameOrder hG).1, (hF.sameOrder hG).2.1⟩

/-- **Grids as families of intervals.** -/
def gridFamilies : CubeGrid.{1} 1 ⥤ Families where
  obj g := intervals (gridModulesFunctor.obj g)
  map γ := gridHom γ
  map_id g := by
    have hr := represents_gridHom (𝟙 g)
    rw [gridModulesFunctor.map_id] at hr
    obtain ⟨h₁, h₂⟩ := hr.index_pointTarget_eq (represents_id _)
    refine hom_ext h₁ h₂ fun p r hp => ?_
    rw [pointPart_gridHom (𝟙 g) hp]
    have hc := cells_of_pointTarget_gridHom (𝟙 g) hp
    rw [Grid.cells.map_id] at hc
    have e : p.1 = r.1 := Option.some.inj hc
    rw [← e]
    exact (RectMap.rel_self (g.cellLo_lt_cellHi _)).trans (HalfCubes.part_id _ _).symm
  map_comp {g g' g''} γ γ' := by
    have hr := represents_gridHom (γ ≫ γ')
    rw [gridModulesFunctor.map_comp] at hr
    obtain ⟨h₁, h₂⟩ :=
      hr.index_pointTarget_eq ((represents_gridHom γ).comp (represents_gridHom γ'))
    refine hom_ext h₁ h₂ fun p r hp => ?_
    have hp' := (congrFun h₂ p).symm.trans hp
    rw [pointTarget_comp] at hp'
    obtain ⟨s, hs, hsr⟩ := Option.bind_eq_some_iff.1 hp'
    rw [pointPart_gridHom (γ ≫ γ') hp, pointPart_comp _ _ hs hsr, pointPart_gridHom γ hs,
      pointPart_gridHom γ' hsr]
    exact RectMap.rel_comp (CubeGrid.rel_cond γ (cells_of_pointTarget_gridHom γ hs))
      (CubeGrid.rel_cond γ' (cells_of_pointTarget_gridHom γ' hsr))

/-- The classes of the intervals of grids are those of their operations. -/
theorem gridFamilies_classOf : gridFamilies ⋙ classOf = gridModulesFunctor ⋙ intervalClasses :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ γ => heq_of_eq
    ((classOf_map_eq_iff _ _).2 ((represents_gridHom γ).sameOrder (represents_slots _)))

/-- The nerve of grids in the operadic nerve of intervals. -/
def gridFamiliesNerve :
    nerve (CubeGrid.{1} 1) ⟶
      OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0)) :=
  nerveMap gridFamilies ≫ CoherentNerve.ofNerve Families

/-- The classes on the nerve of the category of families. -/
theorem ofNerve_toClasses :
    CoherentNerve.ofNerve Families ≫ toClasses = nerveMap classOf := by
  ext d x
  exact CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_classOf _ x

/-- **The intervals of grids agree with every lift of the classes of their operations**, up to
natural equivalence over pointed finite sets. -/
theorem areNaturallyEquivalentOver_gridFamilies
    {Λ : nerve ModuleFamily.{1} ⟶
      OperadicNerve (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0))}
    (hΛ : Λ ≫ toClasses = nerveMap intervalClasses) :
    AreNaturallyEquivalentOver (OperadicNerve.proj (HalfCubes.points 0)
      (HalfCubes.continuous_comp (d := 0))) (gridModules ≫ Λ) gridFamiliesNerve := by
  have : InnerFibration (OperadicNerve.proj (HalfCubes.points 0)
      (HalfCubes.continuous_comp (d := 0))) := innerFibration_of_quasicategory_nerve _
  have h : (gridModules ≫ Λ) ≫ toClasses = gridFamiliesNerve ≫ toClasses := by
    refine ((Category.assoc _ _ _).trans (congrArg (gridModules ≫ ·) hΛ)).trans (Eq.trans ?_
      ((Category.assoc _ _ _).trans
        (congrArg (nerveMap gridFamilies ≫ ·) ofNerve_toClasses)).symm)
    exact congrArg (fun F : CubeGrid.{1} 1 ⥤ Classes => nerveMap F) gridFamilies_classOf.symm
  have e := InfinityCat.areNaturallyEquivalentOver_of_rlp rlp_monomorphisms_toClasses h
  simpa using e.comp_of_comm (q := OperadicNerve.proj (HalfCubes.points 0)
    (HalfCubes.continuous_comp (d := 0))) (𝟙 _) (nerveMap classIndex)
    ((Category.id_comp _).trans toClasses_classIndex.symm)

end FieldTheoryResults.DefectTriple.HalfIntervals

end
