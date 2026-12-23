/-
The filling moved by the twist about a meridian, shown in a column at the left foot of the loop.
-/
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.DGGPR.StateSpace.Proofs.Twists.FootTransport
import Canon.DGGPR.StateSpace.Proofs.Twists.GapColumn
import Canon.DGGPR.StateSpace.Proofs.Twists.TurnsLeft

/-!
# Moved fillings with a turn at a foot

The twist about a meridian extends over the handlebody by the turn above the hole.  Followed by a
turn about the loop, it is along the graph the turn about the line through the left foot of the
loop, up to the direction of the loops, so it moves the fillings to ones which show in a column
the coupon followed by a turn of that foot.

## Main results

* `FieldTheoryResults.DGGPR.exists_footColumn`: the bracketing and the column at a foot.
* `FieldTheoryResults.DGGPR.exists_footTurned`: the extension and the moved fillings.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Function DGGPR
open DGGPR.StateSpace DGGPR.Spanning
open DefectTQFT.RT (IsRestingAngle)
open DefectTQFT.HandlebodyModel (HandlebodyDiffeo footAbscissa
  footAbscissa_two_mul footAbscissa_two_mul_add_one footLabel topTurn
  IsTurnNearGraph differentiableAt_of_isTurnNearGraph topTurn_graphPoints layer cubeToSpace
  hasFDerivAt_cubeToSpace contDiff_cubeToSpace mdifferentiableAt_ofSpace)
open Canon.StandardSurface (arcCurve)

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

variable {C : Type u} {g : ℕ} {s : Shrink}

/-- An end of a filling is at the left foot of the loop `j` or at least `1/10` away. -/
theorem abs_fillingLeg_sub_foot {row : List (C × Bool)} {X : Fin (g + 1) → C} (j : Fin (g + 1))
    {a : ℝ × C × Bool} (ha : a ∈ fillingLegs g s row X) :
    a.1 = footAbscissa (2 * (j : ℕ)) ∨ 1 / 10 ≤ |a.1 - footAbscissa (2 * (j : ℕ))| := by
  rw [footAbscissa_two_mul]
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h
    refine Or.inr (le_abs.2 (Or.inr ?_))
    dsimp only
    linarith [(abs_le.1 (abs_rowSpot_le (s := s) row.length i)).2,
      Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  · obtain ⟨n, -, rfl⟩ := List.mem_map.1 h
    dsimp only
    obtain ⟨i, rfl | rfl⟩ : ∃ i, n = 2 * i ∨ n = 2 * i + 1 := ⟨n / 2, by omega⟩
    · rw [footAbscissa_two_mul]
      rcases lt_trichotomy i (j : ℕ) with h' | rfl | h'
      · have : (i : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h'
        exact Or.inr (le_abs.2 (Or.inr (by linarith)))
      · exact Or.inl rfl
      · have : ((j : ℕ) : ℝ) + 1 ≤ i := by exact_mod_cast h'
        exact Or.inr (le_abs.2 (Or.inl (by linarith)))
    · rw [footAbscissa_two_mul_add_one]
      rcases lt_or_ge i (j : ℕ) with h' | h'
      · have : (i : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h'
        exact Or.inr (le_abs.2 (Or.inr (by linarith)))
      · have : ((j : ℕ) : ℝ) ≤ i := by exact_mod_cast h'
        exact Or.inr (le_abs.2 (Or.inl (by linarith)))

/-- **The bracketing and the column at a foot**: the left foot of the loop in the middle. -/
theorem exists_footColumn (row : List (C × Bool)) (X : Fin (g + 1) → C) (j : Fin (g + 1)) :
    ∃ (L P R : FreeMonoidalCategory (C × Bool)) (A h : ℝ → ℝ),
      RibbonDiagramB.ends (L.tensor (P.tensor R)) = row ++ (List.range (2 * (g + 1))).map
          (footLabel X) ∧
      (RibbonDiagramB.ends L).length = row.length + 2 * (j : ℕ) ∧
      (RibbonDiagramB.ends P).length = 1 ∧
      (∀ b ∈ rowSpots P, b.1 ∈ Icc (1 / 5 : ℝ) (4 / 5)) ∧ IsColumn g A h ∧
      (∀ y ∈ Icc (11 / 20 : ℝ) (7 / 10),
        A y = footAbscissa (2 * (j : ℕ)) + 4 / 5 * (y - 5 / 8)) ∧
      (rowSpots (L.tensor (P.tensor R))).map (fun b => (A b.1, b.2)) =
        fillingLegs g s row X := by
  have hj := j.2
  have hjg : ((j : ℕ) : ℝ) ≤ g := by exact_mod_cast Nat.lt_succ_iff.1 hj
  let P : FreeMonoidalCategory (C × Bool) := .of (footLabel X (2 * (j : ℕ)))
  have hPs : rowSpots P = [(1 / 2, footLabel X (2 * (j : ℕ)))] := by
    simp [P, rowSpots, RibbonDiagramB.places, RibbonDiagramB.ends]
  have hPb : ∀ c ∈ rowSpots P, c.1 ∈ Icc (1 / 5 : ℝ) (4 / 5) := by
    rw [hPs]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
    norm_num
  have hmv := footAbscissa_two_mul (j : ℕ)
  obtain ⟨L, R, A, h, hends, hL, hc, haff, hlegs⟩ := exists_feetColumn (s := s) row X
    (n₀ := 2 * (j : ℕ)) (len := 1) (by omega) P (footAbscissa (2 * (j : ℕ)))
    (by simp [hPs]) hPb
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)], by linarith⟩
    (fun n hn => by
      obtain ⟨i, hi⟩ : ∃ i, (j : ℕ) = i + 1 := ⟨(j : ℕ) - 1, by omega⟩
      have hle := footAbscissa_le (show n ≤ 2 * i + 1 by omega)
      rw [footAbscissa_two_mul_add_one] at hle
      have : ((j : ℕ) : ℝ) = i + 1 := by exact_mod_cast hi
      linarith)
    (fun n hn => by
      have hle := footAbscissa_le hn
      rw [footAbscissa_two_mul_add_one] at hle
      linarith)
  exact ⟨L, P, R, A, h, hends, hL, rfl, hPb, hc, haff, hlegs⟩

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {row : List (C × Bool)} {X : Fin (g + 1) → C} {φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)}

/-- Two maps of space which agree near the ribbons to the row and on the coupon, and along the
loops up to multiples of their directions, carry the filling to one figure. -/
theorem map_rowFigure_congr {T S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hrow : ∀ q : ℝ × ℝ × ℝ, q.1 < 1 → T =ᶠ[𝓝 q] S)
    (hloop : ∀ i : Fin (g + 1), ∀ t ∈ Icc (0 : ℝ) 1, T (pathPoint g i t) = S (pathPoint g i t) ∧
      fderiv ℝ T (pathPoint g i t) (deriv (pathPoint g i) t) =
        fderiv ℝ S (pathPoint g i t) (deriv (pathPoint g i) t) ∧
      ∃ c : ℝ, fderiv ℝ T (pathPoint g i t) (0, 0, 1) = fderiv ℝ S (pathPoint g i t) (0, 0, 1) +
        c • fderiv ℝ S (pathPoint g i t) (deriv (pathPoint g i) t))
    (hco : ∀ q, T (rowMap g s (Handlebody.handleSquare g (q : unitSquare))) =
      S (rowMap g s (Handlebody.handleSquare g q))) :
    ((rowCubeFigure g row X φ).map (rowMap g s)).map T =
      ((rowCubeFigure g row X φ).map (rowMap g s)).map S := by
  have sub : ∀ {T S : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}, (∀ q : ℝ × ℝ × ℝ, q.1 < 1 → T =ᶠ[𝓝 q] S) →
      (∀ i : Fin (g + 1), ∀ t ∈ Icc (0 : ℝ) 1, T (pathPoint g i t) = S (pathPoint g i t) ∧
        fderiv ℝ T (pathPoint g i t) (deriv (pathPoint g i) t) =
          fderiv ℝ S (pathPoint g i t) (deriv (pathPoint g i) t) ∧
        ∃ c : ℝ, fderiv ℝ T (pathPoint g i t) (0, 0, 1) =
          fderiv ℝ S (pathPoint g i t) (0, 0, 1) +
            c • fderiv ℝ S (pathPoint g i t) (deriv (pathPoint g i) t)) →
      (((rowCubeFigure g row X φ).map (rowMap g s)).map T).1 ⊆
        (((rowCubeFigure g row X φ).map (rowMap g s)).map S).1 := by
    rintro T S hrow hloop _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rcases mem_rowCubeFigure.1 hz with ⟨i, t, -, a, -, b, -, c, rfl⟩ |
      ⟨i, t, ht, a, ha, b, hb, c, rfl⟩
    · refine ⟨_, ⟨_, hz, rfl⟩, ?_⟩
      have e := hrow _ (rowMap_rowStrand_fst (g := g) (s := s) row.length i t)
      dsimp only
      rw [e.eq_of_nhds, e.fderiv_eq]
    · obtain ⟨h0, h1, c₀, h2⟩ := hloop i t ht
      refine ⟨_, ⟨_, mem_rowCubeFigure.2 (Or.inr
        ⟨i, t, ht, a, ha, b, hb, c + b * layer * c₀, rfl⟩), rfl⟩, ?_⟩
      have ev := rowMap_loopStrand (s := s) (g := g) i t
      have hp : cubeToSpace g (Handlebody.loopStrand g i t) = pathPoint g i t :=
        (pathPoint_eq_cubeToSpace t).symm
      have hd : fderiv ℝ (cubeToSpace g) (Handlebody.loopStrand g i t)
          (deriv (Handlebody.loopStrand g i) t) = deriv (pathPoint g i) t := by
        rw [show pathPoint g i = cubeToSpace g ∘ Handlebody.loopStrand g i from
          funext pathPoint_eq_cubeToSpace, fderiv_comp_deriv t
            ((contDiff_cubeToSpace g).differentiable (by simp) _)
            ((Handlebody.contDiff_loopStrand g i).differentiable (by simp) _)]
      have hn : fderiv ℝ (cubeToSpace g) (Handlebody.loopStrand g i t) (0, -1, 0) =
          layer • ((0, 0, 1) : ℝ × ℝ × ℝ) := by
        rw [(hasFDerivAt_cubeToSpace g _).fderiv]; simp
      simp only [ev.eq_of_nhds, ev.fderiv_eq, hp, map_add, map_smul, hn, hd, h0, h1, h2]
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      module
  refine Prod.ext (subset_antisymm (sub hrow hloop) (sub (fun q hq => (hrow q hq).symm)
    fun i t ht => ?_)) (image_congr fun w hw => ?_)
  · obtain ⟨h0, h1, c, h2⟩ := hloop i t ht
    refine ⟨h0.symm, h1.symm, -c, ?_⟩
    rw [h2, h1]
    simp
  · obtain ⟨w₀, ⟨c, rfl⟩, rfl⟩ := hw
    exact Prod.ext (funext fun q => hco q) rfl

/-- The coupon of a filling lies low. -/
theorem rowMap_handleSquare_le (q : unitSquare) :
    (rowMap g s (Handlebody.handleSquare g q)).2.1 ≤ -2 := by
  have hq := q.2.2
  rw [rowMap_of_le g s (p := Handlebody.handleSquare g q) rfl
    (by simp only [Handlebody.handleSquare]; linarith [hq.2])]
  simp only [Handlebody.handleSquare]
  linarith [hq.1, hq.2]

/-- **The turn at a foot shows in a column.** -/
theorem exists_image_map_footSlab (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)) (j : Fin (g + 1))
    (hd : ∀ i : Fin (g + 1), ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (footSlab (footAbscissa (2 * (j : ℕ)))) (pathPoint g i t)) :
    ∃ (L P R : FreeMonoidalCategory (C × Bool))
      (hY : RibbonDiagramB.ends (L.tensor (P.tensor R)) = fillingRow g row X)
      (A h : ℝ → ℝ) (ang : ℝ → ℝ),
      (RibbonDiagramB.ends L).length = row.length + 2 * (j : ℕ) ∧
      (RibbonDiagramB.ends P).length = 1 ∧ IsColumn g A h ∧
      (rowSpots (L.tensor (P.tensor R))).map (fun b => (A b.1, b.2)) = fillingLegs g s row X ∧
      IsRestingAngle ang ∧ ang 0 = 0 ∧ ang 1 = 2 * Real.pi ∧
      Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g)
          (((rowCubeFigure g row X φ).map (rowMap g s)).map
            (footSlab (footAbscissa (2 * (j : ℕ))))) =
        Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g) (columnRest g s row X φ A h) ⊔
          Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g)
            ((turnedColumn L P R (φ ≫ (rowObjIso _ hY).hom) ang).map (couponColumn A h)) := by
  obtain ⟨L, P, R, A, h, hends, hL, hPl, hP, hc, haff, hA⟩ :=
    exists_footColumn (s := s) row X j
  set m := footAbscissa (2 * (j : ℕ)) with hm
  have hmv : m = 3 * (((j : ℕ) : ℝ) + 1) - 29 / 20 := footAbscissa_two_mul _
  obtain ⟨hang, ha0, ha1⟩ := layerAngle_resting hc
  have hY := hends.trans fillingRow_eq_map.symm
  refine ⟨L, P, R, hY, A, h, _, hL, hPl, hc, hA, hang, ha0, ha1,
    (image_map_rowFigure_eq_turnedColumn hc L P R hY hA hP hang (T := footSlab m)
      ?_ ?_ ?_ ?_).2⟩
  · exact fun q hq => footSlab_eventuallyEq
      (Or.inr (hq.imp (fun h => h.trans_lt (by norm_num)) fun h => lt_of_lt_of_le (by norm_num) h))
  · rintro z ⟨⟨z₀, hz₀, rfl⟩, hnot⟩
    rcases mem_rowCubeFigure.1 hz₀ with ⟨i, t, -, a, -, b, -, c, rfl⟩ |
      ⟨i, t, ht, a, -, b, -, c, rfl⟩
    · exact footSlab_eventuallyEq (Or.inl (lt_abs.2 (Or.inr (by
        linarith [rowMap_rowStrand_fst (g := g) (s := s) row.length i t,
          Nat.cast_nonneg (α := ℝ) (j : ℕ)]))))
    have e := (rowMap_loopStrand (s := s) (g := g) i t).eq_of_nhds
    dsimp only at hnot ⊢
    rw [e, ← pathPoint_eq_cubeToSpace] at hnot ⊢
    set q := pathPoint g i t
    by_cases h1 : q.2.1 < -(17 / 10)
    · exact footSlab_eventuallyEq (Or.inr (Or.inl h1))
    by_cases h2 : -(13 / 10) < q.2.1
    · exact footSlab_eventuallyEq (Or.inr (Or.inr h2))
    push Not at h1 h2
    obtain ⟨l1, l2⟩ := Handlebody.loopPlace_mem g i t
    have hig : ((i : ℕ) : ℝ) ≤ g := by exact_mod_cast Nat.lt_succ_iff.1 i.2
    exact absurd (hc.mem_image_slab (x := Handlebody.loopPlace g i t)
      ⟨by linarith [Nat.cast_nonneg (α := ℝ) (i : ℕ)], by linarith⟩
      (o := q.2.1) ⟨by linarith, by linarith⟩) hnot
  · intro b hb t ht
    have hcd : ContinuousAt (couponColumn A h) (1 / 2, b.1, t) :=
      (contDiff_couponColumn hc.contDiff_abscissa hc.contDiff_level).continuous.continuousAt
    have hx : (couponColumn A h (1 / 2, b.1, t)).1 = A b.1 := by
      show A (shearPlace ((1 / 2 : ℝ), b.1, t)) = _
      rw [shearPlace_of_ge (p := ((1 / 2 : ℝ), b.1, t)) (by dsimp only; linarith [ht.1])]
    have hleg : (A b.1, b.2) ∈ fillingLegs g s row X := hA ▸ List.mem_map.2 ⟨b, hb, rfl⟩
    have h58 : A (5 / 8) = m := by
      rw [haff _ ⟨by norm_num, by norm_num⟩]; ring
    rcases abs_rowSpot_sub hP hb with h' | h'
    · -- the foot
      obtain ⟨k1, k2⟩ := abs_le.1 h'
      have hAb := haff _ (show b.1 ∈ Icc (11 / 20 : ℝ) (7 / 10) from ⟨by linarith, by linarith⟩)
      have hb5 : b.1 = 5 / 8 := by
        rcases abs_fillingLeg_sub_foot j hleg with h'' | h''
        · exact hc.strictMono_abscissa.injective (h''.trans h58.symm)
        · rw [← hm, hAb, add_sub_cancel_left, abs_mul] at h''
          norm_num at h''
          linarith
      have hlt : |(couponColumn A h (1 / 2, b.1, t)).1 - m| < 1 / 20 := by
        rw [hx, hb5, h58]
        norm_num
      exact ((footSlab_eventuallyEq_of_lt hlt).comp_tendsto hcd).trans
        (slabTurn_couponColumn_eventuallyEq hc haff (Or.inl (by rw [hb5]; norm_num))
          (by linarith [ht.1]))
    · -- another end
      have hfar : 1 / 20 < |(couponColumn A h (1 / 2, b.1, t)).1 - m| := by
        rcases abs_fillingLeg_sub_foot j hleg with h'' | h''
        · rw [hc.strictMono_abscissa.injective (h''.trans h58.symm)] at h'
          norm_num at h'
        · rw [hx]
          exact lt_of_lt_of_le (by norm_num) h''
      filter_upwards [hcd.eventually (footSlab_eventuallyEq (Or.inl hfar)),
        columnSpin_eventuallyEq_of_far (ang := layerAngle h) (p := (1 / 2, b.1, t)) h']
        with q hq hq'
      exact hq.trans (congrArg (couponColumn A h) hq').symm
  · rintro _ ⟨z₀, hz₀, rfl⟩
    rcases mem_rowCubeFigure.1 hz₀ with ⟨i, t, -, a, -, b, -, c, rfl⟩ |
      ⟨i, t, ht, a, -, b, -, c, rfl⟩
    · exact differentiableAt_id.congr_of_eventuallyEq (footSlab_eventuallyEq (Or.inl (lt_abs.2
        (Or.inr (by linarith [rowMap_rowStrand_fst (g := g) (s := s) row.length i t,
          Nat.cast_nonneg (α := ℝ) (j : ℕ)])))))
    · dsimp only
      rw [(rowMap_loopStrand (s := s) (g := g) i t).eq_of_nhds, ← pathPoint_eq_cubeToSpace]
      exact hd i t ht

variable (C s) in
/-- **The twist about a meridian moves the fillings to ones with a turned foot.** -/
theorem exists_footTurned (j : Fin (g + 1)) :
    ∃ (ψ : HandlebodyDiffeo g)
      (f : (Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (Handlebody.surface g).carrier)
      (hψ : (Handlebody.bordism g).orientation.Preserves (Handlebody.bordism g).orientation ψ)
      (hfix : ∀ w, (Handlebody.toSpace g w).1 < 3 / 2 → ψ w = w),
      (∀ y, ψ ((Handlebody.bordism g).outEnd y) = (Handlebody.bordism g).outEnd (f y)) ∧
      (∀ t : Surface.Mod (Handlebody.surface g).orientation
          (∅ : Set (Handlebody.surface g).carrier),
        Surface.IsDehnTwist (Handlebody.surface g).orientation ∅
            (arcCurve (g + 1) true j.2).range t →
        ∃ F : Surface.diffeoGroup (Handlebody.surface g).orientation
            (∅ : Set (Handlebody.surface g).carrier),
          QuotientGroup.mk F = t ∧ (F : _ ≃ₜ _) = f.toHomeomorph) ∧
      ∀ (row : List (C × Bool)) (X : Fin (g + 1) → C)
        (φ : 𝟙_ C ⟶ rowObj (fillingRow g row X)),
        ∃ (L P R : FreeMonoidalCategory (C × Bool))
          (hY : RibbonDiagramB.ends (L.tensor (P.tensor R)) = fillingRow g row X)
          (A h : ℝ → ℝ) (ang : ℝ → ℝ),
          (RibbonDiagramB.ends L).length = row.length + 2 * (j : ℕ) ∧
          (RibbonDiagramB.ends P).length = 1 ∧ IsColumn g A h ∧
          (rowSpots (L.tensor (P.tensor R))).map (fun b => (A b.1, b.2)) =
            fillingLegs g s row X ∧
          IsRestingAngle ang ∧ ang 0 = 0 ∧ ang 1 = 2 * Real.pi ∧
          (movedFilling g s row X φ ψ hψ hfix).graph.figure =
            Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g) (columnRest g s row X φ A h) ⊔
              Figure.image (𝓡∂ (2 + 1)) (Handlebody.ofSpace g)
                ((turnedColumn L P R (φ ≫ (rowObjIso _ hY).hom) ang).map (couponColumn A h)) := by
  obtain ⟨Φ, f, hΦ, hbd, hT, hfixΦ, hcls⟩ := exists_topTurnDiffeo_left j
  obtain ⟨P, K, hK, hKsub, hPK, hdet, hloops⟩ := exists_footTurn j
  have hinj : InjOn (Handlebody.ofSpace g) (Handlebody.openSolid g) := fun p hp q hq e => by
    rw [← Handlebody.toSpace_ofSpace g (Handlebody.openSolid_subset_solid g hp), e,
      Handlebody.toSpace_ofSpace g (Handlebody.openSolid_subset_solid g hq)]
  obtain ⟨H, ⟨hH, -, ε, hε, hcol⟩, hHP, -, hout⟩ := exists_chartDiffeo
    (B := Handlebody.bordism g) (Handlebody.isOpen_openSolid g)
    (Handlebody.contMDiffOn_ofSpace g) hinj (fun p hp => Handlebody.preservesAt_ofSpace g hp)
    P hdet hK (fun p hp => (hKsub hp).1) hPK
  have hm : (3 / 2 : ℝ) ≤ footAbscissa (2 * (j : ℕ)) - 1 / 20 := by
    rw [footAbscissa_two_mul]
    linarith [Nat.cast_nonneg (α := ℝ) (j : ℕ)]
  have hfixH : ∀ w, (Handlebody.toSpace g w).1 < 3 / 2 → H w = w := fun w hw => hout w (by
    rintro ⟨p, hp, rfl⟩
    rw [Handlebody.toSpace_ofSpace g (Handlebody.openSolid_subset_solid g (hKsub hp).1)] at hw
    linarith [(hKsub hp).2.2.1])
  refine ⟨Φ.trans H, f, fun w => (hH _).comp (hΦ w) (H.mdifferentiable (by simp) _)
      (Φ.mdifferentiable (by simp) _),
    fun w hw => (congrArg H (hfixΦ w hw)).trans (hfixH w hw),
    fun y => (congrArg H (hbd y)).trans (hcol (Manifold.halfLineMk 0, f y) (by
      simpa [Manifold.halfLineMk] using hε)), hcls, fun row X φ => ?_⟩
  set m := footAbscissa (2 * (j : ℕ))
  have htd : ∀ i : Fin (g + 1), ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableAt ℝ (topTurn j) (pathPoint g i t) := fun i t ht =>
    differentiableAt_of_isTurnNearGraph hT (pathPoint_mem i ht).1 (pathPoint_mem i ht).2
  obtain ⟨L, P', R, hY, A, h, ang, hL, hPl, hc, hA, hang, h0, h2π, hfig⟩ :=
    exists_image_map_footSlab (s := s) φ j fun i t ht => (hloops i t ht (htd i t ht)).2.2.1
  refine ⟨L, P', R, hY, A, h, ang, hL, hPl, hc, hA, hang, h0, h2π, ?_⟩
  have hleft : ∀ q : ℝ × ℝ × ℝ, q.1 < 1 → topTurn j =ᶠ[𝓝 q] id ∧ footSlab m =ᶠ[𝓝 q] id ∧
      (P ∘ topTurn j : ℝ × ℝ × ℝ → _) =ᶠ[𝓝 q] id := fun q hq => by
    have hn : q ∉ footRegion g j := fun h => by linarith [show m - 1 / 20 < q.1 from h.2.1]
    obtain ⟨e1, e2⟩ := eventuallyEq_of_notMem_footRegion hn (fun e => by
      change q.1 = m - 1 / 20 at e; linarith)
    refine ⟨e1, e2, ?_⟩
    filter_upwards [e1, (isOpen_lt continuous_fst continuous_const).mem_nhds hq] with p hp hp'
    show P (topTurn j p) = p
    rw [hp]
    exact hPK _ fun h => by linarith [show m - 1 / 20 < p.1 from (hKsub h).2.2.1,
      show p.1 < 1 from hp']
  have hcoT : ∀ q : unitSquare, topTurn j (rowMap g s (Handlebody.handleSquare g q)) =
      rowMap g s (Handlebody.handleSquare g q) ∧
      P (rowMap g s (Handlebody.handleSquare g q)) = rowMap g s (Handlebody.handleSquare g q) :=
    fun q => ⟨topTurn_graphPoints j (rowMap_handleSquare_mem_graphPoints q),
      hPK _ fun h => by linarith [show (-2 : ℝ) < _ from (hKsub h).2.1,
        rowMap_handleSquare_le (g := g) (s := s) q]⟩
  obtain ⟨V, hV, hsub, hTV⟩ := id hT
  refine (figure_movedFilling_space (T := P ∘ topTurn j) ?_ ?_).trans
    ((congrArg _ (map_rowFigure_congr (S := footSlab m)
      (fun q hq => (hleft q hq).2.2.trans (hleft q hq).2.1.symm)
      (fun i t ht => by
        obtain ⟨h0, h1, -, h3, h4⟩ := hloops i t ht (htd i t ht)
        exact ⟨h0.trans h1.symm, h3, h4⟩)
      fun q => ?_)).trans hfig)
  rotate_left 2
  · rw [comp_apply, (hcoT q).1, (hcoT q).2]
    refine ((footSlab_eventuallyEq (Or.inr (Or.inl ?_))).eq_of_nhds).symm
    exact lt_of_le_of_lt (rowMap_handleSquare_le q) (by norm_num)
  · rintro _ ⟨z₀, hz₀, rfl⟩
    have hs := ((mem_rowNhd_of_mem_rowCubeFigure s).1 z₀ hz₀).2
    rcases mem_rowCubeFigure.1 hz₀ with ⟨i, t, -, a, -, b, -, c, rfl⟩ |
      ⟨i, t, ht, a, -, b, -, c, rfl⟩
    · have hl := rowMap_rowStrand_fst (g := g) (s := s) row.length i t
      have e := (hleft _ hl).2.2
      refine ⟨differentiableAt_id.congr_of_eventuallyEq e, ?_, ?_⟩
      · dsimp only
        rwa [e.eq_of_nhds]
      · filter_upwards [e, (Handlebody.isOpen_openSolid g).mem_nhds hs,
          (isOpen_lt continuous_fst continuous_const).mem_nhds (show _ < (3 / 2 : ℝ) from
            hl.trans (by norm_num))] with q hq hq' hq''
        show H (Φ (Handlebody.ofSpace g q)) = Handlebody.ofSpace g ((P ∘ topTurn j) q)
        have hlt : (Handlebody.toSpace g (Handlebody.ofSpace g q)).1 < 3 / 2 := by
          rwa [Handlebody.toSpace_ofSpace g (Handlebody.openSolid_subset_solid g hq')]
        rw [hfixΦ _ hlt, hfixH _ hlt, hq]
        rfl
    · have e := (rowMap_loopStrand (s := s) (g := g) i t).eq_of_nhds
      dsimp only at hs ⊢
      rw [mem_preimage, e, ← pathPoint_eq_cubeToSpace] at hs
      rw [e, ← pathPoint_eq_cubeToSpace]
      refine ⟨((P.contMDiff.contDiff.differentiable (by simp)) _).comp _ (htd i t ht), ?_, ?_⟩
      · rwa [(hloops i t ht (htd i t ht)).1]
      have hmem := (pathPoint_mem i ht).1
      have htp := topTurn_graphPoints j hmem
      filter_upwards [(Handlebody.isOpen_openSolid g).mem_nhds hs, hV.mem_nhds (hsub hmem),
        (htd i t ht).continuousAt.preimage_mem_nhds
          ((Handlebody.isOpen_openSolid g).mem_nhds (by rwa [htp]))] with q hq hq' hq''
      show H (Φ (Handlebody.ofSpace g q)) = Handlebody.ofSpace g (P (topTurn j q))
      rw [apply_ofSpace_of_turn hq (hTV _ (by
        rwa [Handlebody.toSpace_ofSpace g (Handlebody.openSolid_subset_solid g hq)])), hHP _ hq'']
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ q
    have hmem := rowMap_handleSquare_mem_graphPoints (g := g) (s := s) q
    have hs : rowMap g s (Handlebody.handleSquare g q) ∈ Handlebody.openSolid g :=
      ((mem_rowNhd_of_mem_rowCubeFigure s (φ := φ)).2 _ ⟨c, rfl⟩ q).2
    show H (Φ (Handlebody.ofSpace g (rowMap g s (Handlebody.handleSquare g q)))) = _
    rw [apply_ofSpace_of_turn hs (hTV _ (by
      rw [Handlebody.toSpace_ofSpace g (Handlebody.openSolid_subset_solid g hs)]
      exact hsub hmem)), (hcoT q).1, hHP _ hs]
    show _ = Handlebody.ofSpace g (P (topTurn j (rowMap g s (Handlebody.handleSquare g q))))
    rw [(hcoT q).1]

end FieldTheoryResults.DGGPR

end
