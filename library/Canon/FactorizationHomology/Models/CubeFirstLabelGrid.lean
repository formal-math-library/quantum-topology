import Canon.FactorizationHomology.IteratedAlgebra
import Canon.FactorizationHomology.Models.CubeFirstLabel
import Canon.FactorizationHomology.Models.CubeMonoidGrid

/-!
# The first label on grids of intervals

The monoid of first labels gives two algebras with one multiplication: the first reads the
cells of a shape from left to right, the second, its opposite, from right to left.  On grids of
intervals only the first agrees with the algebra of the first label over the little intervals.

## Main definitions and results

* `FactorizationHomology.FirstLabel.deltaAlg s`: the monoid read in the direction of the sign of
  the number `s`.
* `FactorizationHomology.FirstLabel.exists_gridIso`: read from left to right it agrees with the
  algebra over the little intervals.
* `FactorizationHomology.FirstLabel.not_exists_gridIso`: read from right to left it does not.
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat

namespace FactorizationHomology

namespace FirstLabel

noncomputable section

open scoped Classical

/-- The place of a cell of a shape in one direction, scaled by `s`. -/
def cellPos (s : ℝ) (I : Fin 1 → SimplexCategory) (i : Fin (DeltaN.numCells I)) : ℝ :=
  s * (((DeltaN.cellEquiv I).symm i 0 : ℕ) : ℝ)

theorem cellPos_injective {s : ℝ} (hs : s ≠ 0) (I : Fin 1 → SimplexCategory) :
    Function.Injective (cellPos s I) := fun i i' h => by
  refine (DeltaN.cellEquiv I).symm.injective (funext fun d => ?_)
  rw [Subsingleton.elim d 0]
  exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ hs h))

theorem isSeparated_cellPos {s : ℝ} (hs : s ≠ 0) (I : Fin 1 → SimplexCategory)
    (x : Fin (DeltaN.numCells I) → Option Bool) : IsSeparated (cellPos s I) x :=
  fun _ _ _ _ h => congrArg x (cellPos_injective hs I h)

/-- The covering cells are in the order of the covered ones. -/
theorem cell_le {X Y : (DeltaN.{1} 1)ᵒᵖ} (f : X ⟶ Y) {i i' : Fin (DeltaN.numCells X.unop.shape)}
    {j j' : Fin (DeltaN.numCells Y.unop.shape)} (hi : (DeltaN.cut 1).map f i = some j)
    (hi' : (DeltaN.cut 1).map f i' = some j')
    (h : (DeltaN.cellEquiv X.unop.shape).symm i 0 ≤ (DeltaN.cellEquiv X.unop.shape).symm i' 0) :
    (DeltaN.cellEquiv Y.unop.shape).symm j 0 ≤ (DeltaN.cellEquiv Y.unop.shape).symm j' 0 := by
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv X.unop.shape).surjective i
  obtain ⟨c', rfl⟩ := (DeltaN.cellEquiv X.unop.shape).surjective i'
  obtain ⟨d, rfl⟩ := (DeltaN.cellEquiv Y.unop.shape).surjective j
  obtain ⟨d', rfl⟩ := (DeltaN.cellEquiv Y.unop.shape).surjective j'
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h ⊢
  have h1 := ((DeltaN.cut_map_eq_some_iff f.unop c d).1 hi 0).1
  have h2 := ((DeltaN.cut_map_eq_some_iff f.unop c' d').1 hi' 0).2
  by_contra hn
  have h3 : (d' 0).succ ≤ (d 0).castSucc := by
    simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc]
    omega
  have h4 := h2.trans (((f.unop 0).toOrderHom.monotone h3).trans h1)
  simp only [Fin.le_def, Fin.val_succ, Fin.val_castSucc] at h4 h
  omega

theorem cellPos_mono {s : ℝ} (hs : s ≠ 0) {X Y : (DeltaN.{1} 1)ᵒᵖ} (f : X ⟶ Y)
    {i i' : Fin (DeltaN.numCells X.unop.shape)}
    {j j' : Fin (DeltaN.numCells Y.unop.shape)} (hi : (DeltaN.cut 1).map f i = some j)
    (hi' : (DeltaN.cut 1).map f i' = some j')
    (h : cellPos s X.unop.shape i ≤ cellPos s X.unop.shape i') :
    cellPos s Y.unop.shape j ≤ cellPos s Y.unop.shape j' := by
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · refine (mul_le_mul_left_of_neg hneg).2 (Nat.cast_le.2 (cell_le f hi' hi ?_))
    exact Nat.cast_le.1 ((mul_le_mul_left_of_neg hneg).1 h)
  · refine (mul_le_mul_iff_right₀ hpos).2 (Nat.cast_le.2 (cell_le f hi hi' ?_))
    exact Nat.cast_le.1 ((mul_le_mul_iff_right₀ hpos).1 h)

/-- The monoid of first labels as a functor on shapes, read in the direction of the sign of
`s`. -/
def deltaFunctor (s : ℝ) (hs : s ≠ 0) : (DeltaN.{1} 1)ᵒᵖ ⥤ TypeProd where
  obj X := ⟨DeltaN.numCells X.unop.shape, fun _ => Option Bool⟩
  map {X _} f := ⟨(DeltaN.cut 1).map f, fun j x => firstLabel (cellPos s X.unop.shape) fun i =>
    if h : (DeltaN.cut 1).map f i = some j then x i h else none⟩
  map_id X := by
    have hid : ∀ i, (DeltaN.cut 1).map (𝟙 X) i = some i := fun i =>
      congrFun ((DeltaN.cut 1).map_id X) i
    refine TypeProd.hom_ext ((DeltaN.cut 1).map_id X) fun j x => ?_
    refine (firstLabel_single (p := j) fun i hi => dif_neg fun h => hi ?_).trans ?_
    · exact Option.some.inj ((hid i).symm.trans h)
    · exact dif_pos (hid j)
  map_comp {X Y Z} f g := by
    refine TypeProd.hom_ext ((DeltaN.cut 1).map_comp f g) fun j x => ?_
    have hc : ∀ i, (DeltaN.cut 1).map (f ≫ g) i =
        ((DeltaN.cut 1).map f i).bind ((DeltaN.cut 1).map g) :=
      congrFun ((DeltaN.cut 1).map_comp f g)
    refine (firstLabel_bind (pos₁ := cellPos s X.unop.shape) ((DeltaN.cut 1).map f)
      (fun k => ?_) (fun i hi => ?_) (fun _ _ _ _ _ _ _ h => h)
      (fun _ _ _ _ _ _ hb hb' h => cellPos_mono hs f hb hb' h)
      (fun _ => isSeparated_cellPos hs _ _) (isSeparated_cellPos hs _ _)
      (isSeparated_cellPos hs _ _)).symm
    · by_cases hk : (DeltaN.cut 1).map g k = some j
      · refine (dif_pos hk).trans (congrArg (firstLabel _) (funext fun i => ?_))
        by_cases hi : (DeltaN.cut 1).map f i = some k
        · exact (dif_pos hi).trans ((dif_pos ((hc i).trans (by rw [hi]; exact hk))).symm.trans
            (if_pos hi).symm)
        · exact (dif_neg hi).trans (if_neg hi).symm
      · refine (dif_neg hk).trans (firstLabel_eq_none fun i => ?_).symm
        by_cases hi : (DeltaN.cut 1).map f i = some k
        · exact (if_pos hi).trans (dif_neg fun h => hk
            ((congrArg (fun o : Option _ => o.bind ((DeltaN.cut 1).map g)) hi).symm.trans
              ((hc i).symm.trans h)))
        · exact if_neg hi
    · by_cases h : (DeltaN.cut 1).map (f ≫ g) i = some j
      · obtain ⟨k, hk, -⟩ := Option.bind_eq_some_iff.1 ((hc i).symm.trans h)
        exact ⟨k, hk⟩
      · exact absurd (dif_neg h) hi

/-- The monoid of first labels as an algebra with one multiplication, read in the direction of
the sign of `s`. -/
def deltaAlg (s : ℝ) (hs : s ≠ 0) :
    NDelta.{1} 1 ⟶ pullback TypeProd.proj (NDelta.cut.{1} 1) :=
  pullback.lift (nerveMap (deltaFunctor s hs)) (𝟙 _) rfl

theorem deltaAlg_fst (s : ℝ) (hs : s ≠ 0) :
    deltaAlg s hs ≫ pullback.fst _ _ = nerveMap (deltaFunctor s hs) :=
  pullback.lift_fst _ _ _

/-- The monoid of first labels, read in either direction, is an algebra with one
multiplication. -/
theorem isDeltaAlg_deltaAlg (s : ℝ) (hs : s ≠ 0) :
    IsDeltaAlg (𝟙 (NDelta.{1} 1)) (pullback.snd TypeProd.proj (NDelta.cut.{1} 1))
      (deltaAlg s hs) := by
  refine ⟨pullback.lift_snd _ _ _, fun e _ hin => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  apply IsCoCartesianEdge.of_isPullback
    (IsPullback.of_hasPullback TypeProd.proj (NDelta.cut.{1} 1))
  have h1 : (pullback.fst TypeProd.proj (NDelta.cut.{1} 1)).app _
      ((deltaAlg s hs).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ ((deltaFunctor s hs).map f) :=
    (congrArg (fun φ : NDelta.{1} 1 ⟶ nerve TypeProd => φ.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
      (deltaAlg_fst s hs)).trans (nerveMap_app_mk₁ _ f)
  rw [h1]
  refine TypeProd.isCoCartesianEdge_of_bijective _ fun j => ?_
  obtain ⟨i, hi, hu⟩ := DeltaN.existsUnique_cut_map_eq_some_of_isInert hin j
  have key : ∀ x : ∀ i, (DeltaN.cut 1).map f i = some j → Option Bool,
      ((deltaFunctor s hs).map f).map j x = x i hi := fun x => by
    refine (firstLabel_single (p := i) fun i' hi' => dif_neg fun h => hi' (hu i' h)).trans ?_
    exact dif_pos hi
  refine ⟨fun x y h => funext fun i' => funext fun hi' => ?_, fun v => ⟨fun _ _ => v, key _⟩⟩
  obtain rfl := hu i' hi'
  exact (key x).symm.trans (h.trans (key y))

/-- The grids of intervals as families of unions of intervals. -/
def gridRect : CubeGrid.{1} 1 ⥤ RectFam.{1} 1 where
  obj g := ⟨CubeGrid.cubes g, fun _ => IsRectPair.id 1⟩
  map f := ⟨(CubeGrid.toCubes 1).map f, CubeGrid.isRectilinear_cubesMap f⟩
  map_id g := Subtype.ext ((CubeGrid.toCubes 1).map_id g)
  map_comp f g := Subtype.ext ((CubeGrid.toCubes 1).map_comp f g)

/-- On grids of intervals the algebra of the first label is the nerve of a functor. -/
theorem toCubeFamilies_comp_algebra :
    CubeGrid.toCubeFamilies.{1} 1 ≫ algebra = nerveMap (gridRect ⋙ cubesFunctor) := by
  have h : CubeGrid.toCubeFamilies.{1} 1 =
      nerveMap gridRect ≫ CoherentNerve.ofNerve (RectFam.{1} 1) ≫ RectFam.nerveIso.hom := by
    ext d x
    refine Subtype.ext (Eq.symm (EnrichedFunctor.ext _ (fun _ => rfl) fun i j =>
      (Category.comp_id _).trans ?_))
    ext d' σ
    rfl
  rw [h, Category.assoc, Category.assoc, nerveIso_hom_comp_algebra]
  ext d x
  exact CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_cubesFunctor _ _

/-- The middle of the box of a covered cell, in the coordinate of the covering box. -/
theorem centre_gridRect {g g' : CubeGrid.{1} 1} (f : g ⟶ g')
    {i : Fin (DeltaN.numCells g.shape)} {j : Fin (DeltaN.numCells g'.shape)}
    (h : Grid.cells.map f i = some j) (c : Fin 1) :
    target (gridRect.map f).1 ⟨i, c⟩ = some ⟨j, c⟩ ∧
      centre (gridRect.map f).1 ⟨i, c⟩ =
        (g.cellLo i 0 + g.cellHi i 0 - g'.cellLo j 0 - g'.cellHi j 0) /
          (g'.cellHi j 0 - g'.cellLo j 0) := by
  have hv : (gridRect.map f).1.1 i = Sum.inr ⟨j, CubeGrid.boxEmb g g' i j⟩ := by
    change FrFam.Slot.ofOption (Y := CubeGrid.cubes g') (Grid.cells.map f i) _ = _
    rw [h]
    exact FrFam.Slot.ofOption_some_of_eq_some (Y := CubeGrid.cubes g') rfl
  have hl := landing_of_inr (p := (⟨i, c⟩ : Intervals (CubeGrid.cubes g))) hv
  refine ⟨(congrArg (Option.map Prod.fst) hl).trans ?_,
    (congrArg (fun o => (o.map Prod.snd).getD (0 : ℝ)) hl).trans ?_⟩
  · rfl
  · refine Eq.trans ?_ (RectMap.rel_shift (CubeGrid.rel_cond f h) 0)
    change (RectMap.rel _ _ _ _).scale 0 * (0 : ℝ) + (RectMap.rel _ _ _ _).shift 0 = _
    rw [mul_zero, zero_add]

/-- On grids, the algebra of the first label reads the cells from left to right. -/
theorem map_gridRect {g g' : CubeGrid.{1} 1} (f : g ⟶ g') (j : Fin (DeltaN.numCells g'.shape))
    (x : ∀ i, ((gridRect ⋙ cubesFunctor).map f).index i = some j → Fin 1 → Option Bool)
    (y : Fin (DeltaN.numCells g.shape) → Option Bool)
    (hy : ∀ i h, y i = x i h (0 : Fin 1))
    (hy₀ : ∀ i, Grid.cells.map f i ≠ some j → y i = none) :
    ((gridRect ⋙ cubesFunctor).map f).map j x (0 : Fin 1) =
      firstLabel (cellPos 1 g.shape) y := by
  have hiff : ∀ i c, target (gridRect.map f).1 ⟨i, c⟩ = some ⟨j, (0 : Fin 1)⟩ ↔
      Grid.cells.map f i = some j := fun i c => by
    refine ⟨fun ht => ?_, fun h => ?_⟩
    · rcases hc : Grid.cells.map f i with _ | j'
      · refine absurd ((congrArg (Option.map Prod.fst)
          (landing_of_inl (p := (⟨i, c⟩ : Intervals (CubeGrid.cubes g)))
            (u := PUnit.unit) ?_)).symm.trans ht) nofun
        change FrFam.Slot.ofOption (Y := CubeGrid.cubes g') (Grid.cells.map f i) _ = _
        rw [hc]
        rfl
      · exact congrArg some (congrArg Sigma.fst
          (Option.some.inj ((centre_gridRect f hc c).1.symm.trans ht)))
    · rw [Subsingleton.elim (α := Fin 1) c (0 : Fin 1)]
      exact (centre_gridRect f h (0 : Fin 1)).1
  refine firstLabel_congr (fun i => (⟨i, (0 : Fin 1)⟩ : Intervals (CubeGrid.cubes g))) (fun i => ?_)
    (fun p _ => ⟨p.1, Sigma.ext rfl (heq_of_eq (Subsingleton.elim (α := Fin 1) _ _))⟩)
    (fun i i' hi hi' => ?_) (isSeparated_cellPos one_ne_zero _ _)
  · by_cases h : Grid.cells.map f i = some j
    · exact (labels_of_target ((hiff i (0 : Fin 1)).2 h)).trans (hy i _).symm
    · exact (labels_of_target_ne fun ht => h ((hiff i (0 : Fin 1)).1 ht)).trans (hy₀ i h).symm
  · have h : Grid.cells.map f i = some j := by_contra fun hn => hi (hy₀ i hn)
    have h' : Grid.cells.map f i' = some j := by_contra fun hn => hi' (hy₀ i' hn)
    have hpos : 0 < g'.cellHi j 0 - g'.cellLo j 0 := sub_pos.2 (g'.cellLo_lt_cellHi j 0)
    refine Iff.trans ?_ (iff_of_eq (congrArg₂ (· ≤ ·) (centre_gridRect f h (0 : Fin 1)).2
      (centre_gridRect f h' (0 : Fin 1)).2)).symm
    rw [div_le_div_iff_of_pos_right hpos]
    simp only [cellPos, one_mul, Nat.cast_le]
    rcases lt_trichotomy ((DeltaN.cellEquiv g.shape).symm i 0)
      ((DeltaN.cellEquiv g.shape).symm i' 0) with hlt | heq | hgt
    · refine iff_of_true hlt.le ?_
      have := g.hi_lt_lo 0 hlt
      have := g.cellLo_lt_cellHi i 0
      have := g.cellLo_lt_cellHi i' 0
      simp only [Grid.cellLo, Grid.cellHi] at *
      linarith
    · simp only [Grid.cellLo, Grid.cellHi, heq, le_refl]
    · refine iff_of_false (not_le.2 hgt) (not_le.2 ?_)
      have := g.hi_lt_lo 0 hgt
      have := g.cellLo_lt_cellHi i 0
      have := g.cellLo_lt_cellHi i' 0
      simp only [Grid.cellLo, Grid.cellHi] at *
      linarith

/-- The monoid of first labels on grids, read in the direction of the sign of `s`. -/
abbrev gridLabels (s : ℝ) (hs : s ≠ 0) : CubeGrid.{1} 1 ⥤ TypeProd :=
  ((Grid.toOver : CubeGrid.{1} 1 ⥤ _) ⋙ (Over.forget _).op) ⋙ deltaFunctor s hs

/-- The index map of the algebra of the first label on grids. -/
theorem index_gridRect {g g' : CubeGrid.{1} 1} (f : g ⟶ g') :
    ((gridRect ⋙ cubesFunctor).map f).index = Grid.cells.map f :=
  funext fun _ => FrFam.Slot.index_ofOption (Y := CubeGrid.cubes g') _ _
    fun _ _ => Option.some_ne_none _

/-- Read from left to right, the monoid of first labels agrees on grids with its algebra over the
little intervals. -/
theorem exists_gridIso :
    ∃ e : gridLabels 1 one_ne_zero ≅ gridRect ⋙ cubesFunctor,
      ∀ g, (e.hom.app g).index = some := by
  refine ⟨NatIso.ofComponents (fun g =>
    { hom := ⟨some, fun j x _ => x j rfl⟩
      inv := ⟨some, fun j x => x j rfl (0 : Fin 1)⟩
      hom_inv_id := TypeProd.hom_ext rfl fun j x => rfl
      inv_hom_id := TypeProd.hom_ext rfl fun j x => funext fun c =>
        congrArg (x j rfl) (Subsingleton.elim (α := Fin 1) _ _) })
    fun {g g'} f => ?_, fun _ => rfl⟩
  refine TypeProd.hom_ext (funext fun i => ?_) fun j x => funext fun c => ?_
  · exact (Option.bind_fun_some _).trans (congrFun (index_gridRect f).symm i)
  · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    refine Eq.trans ?_ (map_gridRect f j _
      (fun i => if h : Grid.cells.map f i = some j then x i ((Option.bind_fun_some _).trans h)
        else none) (fun i h => ?_) (fun i hn => ?_)).symm
    · rfl
    · exact dif_pos ((congrFun (index_gridRect f) i).symm.trans h)
    · exact dif_neg hn

/-- Read from right to left, the monoid of first labels does not agree on grids with the algebra
over the little intervals: two labelled intervals side by side keep the left label. -/
theorem not_exists_gridIso {s : ℝ} (hs : s < 0) :
    ¬ ∃ e : gridLabels s hs.ne ≅ gridRect ⋙ cubesFunctor,
      ∀ g, (e.hom.app g).index = some := by
  rintro ⟨e, he⟩
  let o := CubeGrid.mainBox 1
  let j := CubeGrid.mainCell 1
  let ψ : ∀ g : CubeGrid.{1} 1, Fin (DeltaN.numCells g.shape) → Option Bool → Option Bool :=
    fun g i v => (e.hom.app g).map i (fun _ _ => v) (0 : Fin 1)
  have happ : ∀ (g : CubeGrid.{1} 1) i (y : ∀ i', (e.hom.app g).index i' = some i → Option Bool),
      (e.hom.app g).map i y (0 : Fin 1) = ψ g i (y i (congrFun (he g) i)) := fun g i y => by
    refine congrArg (fun z => (e.hom.app g).map i z (0 : Fin 1))
      (funext fun i' => funext fun hi' => ?_)
    obtain rfl : i' = i := Option.some.inj ((congrFun (he g) i').symm.trans hi')
    rfl
  -- naturality at the one cell of the box
  have key : ∀ {g : CubeGrid.{1} 1} (f : g ⟶ o), (∀ i, Grid.cells.map f i = some j) →
      ∀ x : Fin (DeltaN.numCells g.shape) → Option Bool,
        ψ o j (firstLabel (cellPos s g.shape) x) =
          firstLabel (cellPos 1 g.shape) fun i => ψ g i (x i) := by
    intro g f hf x
    have h1 := congrFun (TypeProd.map_eq_of_eq (e.hom.naturality f) j fun i _ => x i) (0 : Fin 1)
    refine Eq.trans ?_ (h1.trans (map_gridRect f j _ (fun i => ψ g i (x i))
      (fun i _ => (happ g i fun i' _ => x i').symm) (fun i hn => absurd (hf i) hn)))
    refine Eq.trans ?_ (happ o j _).symm
    refine congrArg (ψ o j) (congrArg (firstLabel _) (funext fun i => ?_))
    exact (dite_cond_eq_true (t := fun _ => x i) (e := fun _ => none) (eq_true (show
      (DeltaN.cut 1).map (((Grid.toOver : CubeGrid.{1} 1 ⥤ _) ⋙ (Over.forget _).op).map f) i =
        some j from hf i))).symm
  have hN : IsEmpty (Fin (DeltaN.numCells (CubeGrid.noBoxes 1).shape)) := by
    rw [CubeGrid.numCells_noBoxes one_pos]
    infer_instance
  have h0 : ψ o j none = none := by
    have := key (CubeGrid.noBoxesHom 1) (fun i => hN.elim i) fun _ => none
    rwa [firstLabel_eq_none fun _ => rfl, firstLabel_eq_none fun i => hN.elim i] at this
  have hlen : ((CubeGrid.twoBoxes 1).shape 0).len = 2 := by
    change (CubeGrid.twoShape 1 0).len = 2
    simp [CubeGrid.twoShape]
  let l : Fin (DeltaN.numCells (CubeGrid.twoBoxes 1).shape) :=
    DeltaN.cellEquiv _ fun d => ⟨0, by rw [Subsingleton.elim d 0, hlen]; norm_num⟩
  let r : Fin (DeltaN.numCells (CubeGrid.twoBoxes 1).shape) :=
    DeltaN.cellEquiv _ fun d => ⟨1, by rw [Subsingleton.elim d 0, hlen]; norm_num⟩
  have hlr : ∀ t : ℝ, cellPos t _ l = 0 ∧ cellPos t _ r = t := fun t =>
    ⟨by simp only [cellPos, l, Equiv.symm_apply_apply, Nat.cast_zero, mul_zero],
      by simp only [cellPos, r, Equiv.symm_apply_apply, Nat.cast_one, mul_one]⟩
  have hcases : ∀ i, i = l ∨ i = r := fun i => by
    obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv (CubeGrid.twoBoxes 1).shape).surjective i
    have hc := (c 0).isLt.trans_eq hlen
    rcases (show (c 0 : ℕ) = 0 ∨ (c 0 : ℕ) = 1 by omega) with h | h
    · refine Or.inl (congrArg _ (funext fun d => Fin.ext ?_))
      rw [Subsingleton.elim d 0]
      exact h
    · refine Or.inr (congrArg _ (funext fun d => Fin.ext ?_))
      rw [Subsingleton.elim d 0]
      exact h
  have hne : l ≠ r := fun h => by
    have h1 := congrArg (cellPos 1 _) h
    rw [(hlr 1).1, (hlr 1).2] at h1
    exact zero_ne_one h1
  have first : ∀ (t : ℝ) (_ : t ≠ 0) (y : Fin (DeltaN.numCells (CubeGrid.twoBoxes 1).shape) →
      Option Bool), firstLabel (cellPos t _) y =
        if 0 < t then (y l).or (y r) else (y r).or (y l) := by
    intro t ht y
    have hsep := isSeparated_cellPos ht _ y
    rcases hl : y l with _ | a <;> rcases hr : y r with _ | b
    · rw [firstLabel_eq_none fun i => (hcases i).elim (fun h => h ▸ hl) (fun h => h ▸ hr)]
      simp
    · rw [firstLabel_eq (p := r) ⟨by simp [hr], fun i hi => ?_⟩ hsep, hr]
      · simp
      · rcases hcases i with rfl | rfl
        · exact absurd hl hi
        · exact le_rfl
    · rw [firstLabel_eq (p := l) ⟨by simp [hl], fun i hi => ?_⟩ hsep, hl]
      · simp
      · rcases hcases i with rfl | rfl
        · exact le_rfl
        · exact absurd hr hi
    · by_cases h : 0 < t
      · rw [firstLabel_eq (p := l) ⟨by simp [hl], fun i _ => ?_⟩ hsep, hl, if_pos h]
        · rfl
        · rcases hcases i with rfl | rfl
          · exact le_rfl
          · rw [(hlr t).1, (hlr t).2]
            exact h.le
      · rw [firstLabel_eq (p := r) ⟨by simp [hr], fun i _ => ?_⟩ hsep, hr, if_neg h]
        · rfl
        · rcases hcases i with rfl | rfl
          · rw [(hlr t).1, (hlr t).2]
            exact not_lt.1 h
          · exact le_rfl
  have k2 : ∀ a b, ψ o j (b.or a) = (ψ _ l a).or (ψ _ r b) := fun a b => by
    have h := key (CubeGrid.twoBoxesHom 1) CubeGrid.cells_map_twoBoxesHom
      fun i => if i = l then a else b
    rw [first s hs.ne, first 1 one_ne_zero, if_neg (not_lt.2 hs.le), if_pos zero_lt_one,
      if_pos rfl, if_neg hne.symm] at h
    exact h
  have hl0 : ψ _ l none = none := by
    have h := k2 none none
    rw [Option.none_or, h0] at h
    rcases hx : ψ _ l none with _ | x
    · rfl
    · rw [hx] at h
      cases h
  have hr0 : ψ _ r none = none := by
    have h := k2 none none
    rw [Option.none_or, h0, hl0, Option.none_or] at h
    exact h.symm
  have hl : ∀ a, ψ o j a = ψ _ l a := fun a => by
    have h := k2 a none
    rwa [Option.none_or, hr0, Option.or_none] at h
  have hr : ∀ b, ψ o j b = ψ _ r b := fun b => by
    have h := k2 none b
    rwa [Option.or_none, hl0, Option.none_or] at h
  have hinj : Function.Injective (ψ o j) := by
    intro a b h
    have hb := (TypeProd.bijective_map_of_isIso (e.hom.app o) j).1
      (a₁ := fun _ _ => a) (a₂ := fun _ _ => b) (funext fun c => by
        rw [Subsingleton.elim (α := Fin 1) c 0]
        exact h)
    exact congrFun (congrFun hb j) (congrFun (he o) j)
  have h := k2 (some true) (some false)
  rw [← hl, ← hr, Option.some_or] at h
  rcases ht : ψ o j (some true) with _ | x
  · exact absurd (hinj (ht.trans h0.symm)) nofun
  · rw [ht, Option.some_or] at h
    exact absurd (hinj (h.trans ht.symm)) nofun

end

end FirstLabel

end FactorizationHomology
