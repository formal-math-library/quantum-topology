import Canon.HigherFusion.GappedBoundary.Proofs.Sheets.Turn
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalCellAdjoints

/-!
# Sheets have adjoints

A normal sheet at level `j + 1` gives maps from planar grids to sheets which take the steep steps
to the sheet up to a path, so in an injectively fibrant space the images of all sheets at cells of
the dimensions strictly between zero and the number of times have both adjoints.

## Main definitions

* `HigherFusion.Sheets.planarSheet`: planar grids mapped to sheets by a normal sheet.

## Main results

* `HigherFusion.Sheets.hasAdjointsAt_map_sheet`: sheets have adjoints.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism MultiSimplicialSpace
attribute [local instance] Canon.TopologicalSimplex.uniqueZero

noncomputable section

namespace HigherFusion.Sheets

variable {j r : ℕ} {a b : SimplexCategory} {k₀ k k' : Fin (r + 2 + j) → ℕ} {ε : ℝ}
  {S : Sheet k₀ (⦋0⦌ : SimplexCategory).len}

namespace IsNormalSheet

variable (hσ : IsNormalSheet (j + 1) S) (hk₀ : k₀ (planarSnd j r) = 0) (hε : ε * ε = 1)

/-- The sheet turned by the turn of a planar grid. -/
def planarVertex (a : SimplexCategory) (P : PlanarGrid j r k a.len) : SheetFamily k a :=
  (hσ.turned hk₀ (P.turn ε) P.grid (P.isTurnOn_turn hε)).member

/-- The sheet at a restricted grid is the restriction of the sheet at the grid. -/
theorem planarVertex_reindex (P : PlanarGrid j r k b.len)
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (u : a ⟶ b) :
    hσ.planarVertex hk₀ hε a (P.reindex g u) = (hσ.planarVertex hk₀ hε b P).reindex g u := by
  refine Subtype.ext (Eq.trans ?_ (hσ.turned_reindex hk₀ (P.isTurnOn_turn hε) g u))
  refine hσ.turned_congr hk₀ ((P.reindex g u).isTurnOn_turn hε)
    ((P.isTurnOn_turn hε).comap g u) (fun x hx ↦ ?_) fun x hx _ ↦ ?_
  · refine ⟨fun i ↦ ⟨PlanarTurn.timeMap_mem_Ioo i, PlanarTurn.timeMap_mem_Ioo i⟩, fun i hi ↦ ?_⟩
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hlt | heq
    · left
      rw [PlanarTurn.timeMap_of_lt hlt, PlanarTurn.timeMap_of_lt hlt]
    by_cases h : MeetsBothBands (P.reindex g u).grid
    · left
      obtain rfl : i = planarFst j r := Fin.ext heq
      rw [PlanarTurn.timeMap_planarFst, PlanarTurn.timeMap_planarFst]
      simp only [PlanarTurn.comap, PlanarGrid.turn, dif_pos h,
        dif_pos (MeetsBands.of_reindex P.banded le_rfl h)]
      rfl
    · obtain ⟨m, hm, hm'⟩ :=
        PlanarGrid.exists_le_quarter_of_not_meetsBands (P.reindex g u).banded le_rfl h x hx
      refine Or.inr ⟨m, Fin.le_def.2 (by omega), ?_⟩
      rw [PlanarTurn.timeMap_of_lt hm, PlanarTurn.timeMap_of_lt hm]
      rcases hm' with h' | h'
      · exact Or.inl ⟨bandClamp_le (by linarith), bandClamp_le (by linarith)⟩
      · exact Or.inr ⟨le_bandClamp (by linarith), le_bandClamp (by linarith)⟩
  · by_cases h : MeetsBothBands (P.reindex g u).grid
    · simp only [PlanarGrid.turn, dif_pos h, dif_pos (MeetsBands.of_reindex P.banded le_rfl h),
        PlanarTurn.comap]
      rfl
    · obtain ⟨m, hm, hm'⟩ :=
        PlanarGrid.exists_le_quarter_of_not_meetsBands (P.reindex g u).banded le_rfl h x hx
      have ha : ((P.turn ε).comap u).angle x = 0 ∧ ((P.turn ε).comap u).weight x = 0 := by
        have h0 := lowerWeight_eq_zero (x := (x.1, TopologicalSimplex.map u x.2)) hm hm'
        by_cases h' : MeetsBothBands P.grid
        · simp [PlanarTurn.comap, PlanarGrid.turn, dif_pos h', PlanarProfile.turn, h0]
        · simp [PlanarTurn.comap, PlanarGrid.turn, dif_neg h', PlanarTurn.product]
      have hb : ((P.reindex g u).turn ε).angle x = 0 ∧ ((P.reindex g u).turn ε).weight x = 0 := by
        simp [PlanarGrid.turn, dif_neg h, PlanarTurn.product]
      simp [PlanarTurn.unturn, PlanarTurn.det, PlanarTurn.entryFst, PlanarTurn.entrySnd, ha, hb]

/-- The map from planar grids to sheets given by a normal sheet and an orientation. -/
def planarSheet : planarGrids j r ⟶ sheetSpace (r + 2 + j) where
  app _ :=
    { app := fun L ↦ ↾fun P ↦ hσ.planarVertex hk₀ hε L.unop P
      naturality := fun _ _ f ↦ ConcreteCategory.hom_ext _ _ fun P ↦
        hσ.planarVertex_reindex hk₀ hε P (fun _ ↦ OrderHom.id) f.unop }
  naturality _ _ u := NatTrans.ext (funext fun L ↦ ConcreteCategory.hom_ext _ _ fun P ↦
    hσ.planarVertex_reindex hk₀ hε P (fun i ↦ (u.unop i).toOrderHom) (𝟙 L.unop))

end IsNormalSheet

variable {v : MultiSimplex (r + 2 + j)}
  {S : Sheet (fun i ↦ (v i).len) (⦋0⦌ : SimplexCategory).len}
  (hσ : IsNormalSheet (j + 1) S) (hk₀ : (fun i ↦ (v i).len) (planarSnd j r) = 0)

/-- At a crossing profile on the grid of bands the map of a normal sheet gives the sheet, up to a
path. -/
theorem π₀_mk_planarSheet_of_isCrossing (hε : ε * ε = 1)
    (hk : ∀ i : Fin (r + 2 + j), (i : ℕ) ≤ j → (v i).len ≠ 0)
    (q : PlanarProfile (bandIntervals (v (planarFst j r)).len 0)
      (bandIntervals (v (planarSnd j r)).len 0)) (hq : q.IsCrossing ε) :
    SSet.π₀.mk (X := (sheetSpace (r + 2 + j)).obj (op v))
        (((hσ.planarSheet hk₀ hε).app (op v)).app (op ⦋0⦌)
          (PlanarGrid.ofBandProfile (k := fun i ↦ (v i).len) (fun i hi ↦ hk i hi.le) q)) =
      SSet.π₀.mk S.point := by
  let Q := PlanarGrid.ofBandProfile (k := fun i ↦ (v i).len) (fun i hi ↦ hk i hi.le) q
  let c : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ := SimplexCategory.const _ ⦋0⦌ 0
  let φ : C(TopologicalSimplex (⦋1⦌ : SimplexCategory).len, unitInterval) :=
    ⟨fun s ↦ ⟨s.1 1, s.2.1 1, stdSimplex.le_one s 1⟩,
      ((continuous_apply 1).comp continuous_subtype_val).subtype_mk _⟩
  let q₁ : PlanarProfile (bandIntervals (v (planarFst j r)).len 1)
      (bandIntervals (v (planarSnd j r)).len 1) := q.reindex OrderHom.id OrderHom.id c
  have hq₁ : q₁.IsCrossing ε := hq.reindex _ _ c
  have hT := q₁.isTurnOn_blend (j := j) (r := r) (k := fun i ↦ (v i).len) hε hq₁ φ hk
  have hv : ∀ (i : Fin 2) (s : TopologicalSimplex 0),
      (φ (TopologicalSimplex.map (SimplexCategory.δ i : ⦋0⦌ ⟶ ⦋1⦌) s) : ℝ) =
        if i = 0 then 1 else 0 := map_δ_apply_one
  refine π₀_mk_endAt (hσ.turned hk₀ (q₁.blend ε φ j r) (bandGrid _ 1) hT)
    (S := hσ.turned hk₀ (Q.turn ε) Q.grid (Q.isTurnOn_turn hε)) ?_ ?_
  · rw [Sheet.family_reindex, ← hσ.turned_reindex hk₀ hT (fun _ ↦ OrderHom.id)
      (SimplexCategory.δ 1)]
    have hturn : (q₁.blend ε φ j r).comap (SimplexCategory.δ (1 : Fin 2)) = Q.turn ε := by
      have hpt : ∀ s : TopologicalSimplex 0,
          TopologicalSimplex.map c (TopologicalSimplex.map (SimplexCategory.δ (1 : Fin 2)) s) = s :=
        fun s ↦ Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) _ _
      rw [PlanarGrid.turn, dif_pos (show MeetsBothBands Q.grid from
        meetsBothBands_bandGrid (fun i hi ↦ hk i hi.le) 0)]
      ext y <;>
        simp [PlanarTurn.comap, PlanarProfile.blend, PlanarProfile.blendTime, PlanarProfile.turn,
          PlanarProfile.time, PlanarProfile.across, q₁, PlanarProfile.reindex, lowerWeight, hv, hpt,
          Q, PlanarGrid.ofBandProfile, planarPair]
    refine hσ.turned_congr hk₀ (hT.comap _ _) (Q.isTurnOn_turn hε) (fun x _ ↦ ?_)
      fun x _ v ↦ by rw [hturn]
    rw [hturn]
    exact ⟨fun i ↦ ⟨PlanarTurn.timeMap_mem_Ioo i, PlanarTurn.timeMap_mem_Ioo i⟩,
      fun i _ ↦ Or.inl rfl⟩
  · rw [Sheet.family_reindex, ← hσ.turned_reindex hk₀ hT (fun _ ↦ OrderHom.id)
      (SimplexCategory.δ 0)]
    refine hσ.turned_eq_self hk₀ (T := (q₁.blend ε φ j r).comap (SimplexCategory.δ (0 : Fin 2)))
      (hT.comap (fun _ ↦ OrderHom.id) _) (fun x hx ↦ ?_) fun x hx w ↦ ?_
    · refine ⟨fun i ↦ ⟨PlanarTurn.timeMap_mem_Ioo i, mem_box_bandGrid_iff.1 hx i⟩, fun i hi ↦ ?_⟩
      have e : ((q₁.blend ε φ j r).comap (SimplexCategory.δ (0 : Fin 2))).timeMap x i =
          bandClamp (x.1 i) := by
        rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hlt | heq
        · exact PlanarTurn.timeMap_of_lt hlt
        · obtain rfl : i = planarFst j r := Fin.ext heq
          rw [PlanarTurn.timeMap_planarFst]
          simp [PlanarTurn.comap, PlanarProfile.blend, PlanarProfile.blendTime, hv, planarPair]
      by_cases hm : x.1 i ∈ Ioo (1 / 3 : ℝ) (2 / 3)
      · exact Or.inl (e.trans (bandClamp_of_mem (by linarith [hm.1]) (by linarith [hm.2])))
      · rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hm
        refine Or.inr ⟨i, le_rfl, ?_⟩
        rw [e]
        exact hm.imp (fun h ↦ ⟨bandClamp_le h, h⟩) fun h ↦ ⟨le_bandClamp h, h⟩
    · set T := (q₁.blend ε φ j r).comap (SimplexCategory.δ (0 : Fin 2))
      set y := (x.1, TopologicalSimplex.map (SimplexCategory.δ (0 : Fin 2)) x.2)
      have hu : (φ y.2 : ℝ) = 1 := by simp [y, hv]
      have hang : T.angle x = 0 := by
        show (1 - (φ y.2 : ℝ)) * _ = 0
        simp [hu]
      have hs : T.slopeFst x = deriv bandClamp (x.1 (planarFst j r)) ∧ T.slopeSnd x = 0 := by
        obtain ⟨h₁, h₂⟩ := q₁.slopes_blend ε φ (j := j) (r := r) y
        exact ⟨(show T.slopeFst x = (q₁.blend ε φ j r).slopeFst y from rfl).trans
            (h₁.trans (by simp [hu, y])),
          (show T.slopeSnd x = (q₁.blend ε φ j r).slopeSnd y from rfl).trans
            (h₂.trans (by simp [hu]))⟩
      have hw : T.weight x * deriv bandClamp (x.1 (planarFst j r)) = T.weight x := by
        rcases eq_or_ne (T.weight x) 0 with h0 | h0
        · simp [h0]
        · have h1 : middleWeight (q₁.blendTime ε φ (planarPair y)) ≠ 0 := left_ne_zero_of_mul h0
          have h2 := mem_Ioo_of_middleWeight_ne_zero h1
          rw [PlanarProfile.blendTime] at h2
          simp only [planarPair, hu, sub_self, zero_mul, one_mul, zero_add] at h2
          obtain ⟨h₃, h₄⟩ := mem_middle_of_bandClamp_mem h2
          rw [deriv_bandClamp_of_mem h₃ h₄, mul_one]
      refine Prod.ext rfl (funext fun i ↦ ?_)
      simp [PlanarTurn.unturn, PlanarTurn.det, PlanarTurn.entryFst, PlanarTurn.entrySnd, hang,
        hs.1, hs.2, hw]
      split_ifs with h₁ h₂ <;> simp_all

/-- The map of a normal sheet sends the step falling in the sense of its orientation to the sheet,
up to a path. -/
theorem π₀_mk_planarSheet_bandStep (hk : ∀ i : Fin (r + 2 + j), (i : ℕ) ≤ j → (v i).len ≠ 0)
    {e : ℝ} (he : e = 1 ∨ e = -1) (hε : -e * -e = 1) :
    SSet.π₀.mk (X := (sheetSpace (r + 2 + j)).obj (op v))
        (((hσ.planarSheet hk₀ hε).app (op v)).app (op ⦋0⦌)
          (bandStep j r (k := fun i ↦ (v i).len) hk e he)) =
      SSet.π₀.mk S.point := by
  let q := (bandStep j r (k := fun i ↦ (v i).len) hk e he).profile
    (meetsBothBands_bandGrid (fun i hi ↦ hk i hi.le) 0)
  refine Eq.trans ?_ (π₀_mk_planarSheet_of_isCrossing hσ hk₀ hε hk q ⟨fun s t _ ↦ ?_,
    fun s ↦ ?_, fun s ↦ ?_⟩)
  · exact congrArg (fun P ↦ SSet.π₀.mk (X := (sheetSpace (r + 2 + j)).obj (op v))
      (((hσ.planarSheet hk₀ hε).app (op v)).app (op ⦋0⦌) P))
      (PlanarGrid.ext rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl)
  · show -e * deriv (steepLine e) t ≤ 0
    rw [deriv_steepLine]
    nlinarith [mul_self_nonneg e]
  · show 0 < -e * (steepLine e 0 - 1 / 2)
    rcases he with rfl | rfl <;> norm_num [steepLine]
  · show -e * (steepLine e 1 - 1 / 2) < 0
    rcases he with rfl | rfl <;> norm_num [steepLine]

omit hσ hk₀ in
/-- In an injectively fibrant space the image of every sheet at a cell of dimension `k`, with
`1 ≤ k < n`, has both adjoints. -/
theorem hasAdjointsAt_map_sheet {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    {R : MultiSimplicialSpace.{0} n} (hR : IsInjectivelyFibrant R) (Φ : sheetSpace n ⟶ R)
    (c : ((sheetSpace n).obj (op (MultiSimplex.cell k n))) _⦋0⦌) :
    HasAdjointsAt k R ((Φ.app (op (MultiSimplex.cell k n))).app _ c) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 2 + j := ⟨n - 2 - j, by omega⟩
  obtain ⟨S₀, hS₀⟩ := c.2
  let w := MultiSimplex.cell (j + 1) (r + 2 + j)
  obtain ⟨S, hσ, e⟩ := exists_isNormalSheet (v := w) S₀ (L := j + 1)
    (fun i ↦ by simp [w, MultiSimplex.cell_len]; split_ifs <;> omega)
    (fun i hi ↦ by simp [w, MultiSimplex.cell_len, not_lt.2 hi])
  have hc : S₀.point = c := Subtype.ext hS₀
  rw [hc] at e
  have hk₀ : (fun i ↦ (w i).len) (planarSnd j r) = 0 := by
    simp [w, MultiSimplex.cell_len, planarSnd]
  have hk' : ∀ i : Fin (r + 2 + j), (i : ℕ) ≤ j → (w i).len ≠ 0 :=
    fun i hi ↦ by simp [w, MultiSimplex.cell_len, Nat.lt_succ_of_le hi]
  have key : ∀ {P : ∀ {m : ℕ} {X : MultiSimplicialSpace.{0} (m + 2)} {x y : X.Object},
      (Hom x y).Object → Prop}, IsPairStable P → ∀ {e : ℝ} (he : e = 1 ∨ e = -1),
      HoldsAt P (j + 1) (planarTypes j r) (stepCell j r e he) →
      HoldsAt P (j + 1) R ((Φ.app (op w)).app _ c) := by
    intro P hP e' he h
    have hε : -e' * -e' = 1 := by rcases he with rfl | rfl <;> norm_num
    refine HoldsAt.congr ?_ (HoldsAt.of_rectification hP (isHomotopyDiscrete_planarGrids j r) hR
      (hσ.planarSheet hk₀ hε ≫ Φ) (w := bandStep j r hk' e' he) h)
    refine Eq.trans ?_ ((congrArg (SSet.mapπ₀ (Φ.app _))
      ((π₀_mk_planarSheet_bandStep hσ hk₀ hk' he hε).trans e.symm)).trans
        (SSet.mapπ₀_mk (Φ.app (op w)) c))
    exact (SSet.mapπ₀_mk (Φ.app _) _).symm
  exact ⟨key isPairStable_right (Or.inr rfl) (hasRightAdjointAt_stepCell j r),
    key isPairStable_left (Or.inl rfl) (hasLeftAdjointAt_stepCell j r)⟩

end HigherFusion.Sheets
