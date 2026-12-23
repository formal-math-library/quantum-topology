/-
The graph of a wall made of vertices and edges with the same map.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.SiteData
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.DualSubstitution.SiteFigures
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.UnmarkedGraph
import Canon.Lemmas.RibbonGraph.InManifold

/-!
# Filling the triangles of a dual drawing

The graph of a wall is the thickened flat graph of the squares of multiplications and
comultiplications in the sites of its triangles.  Each square may become its fragment of vertices
and edges without a change of the map, so the graph with all squares filled has the same map.

## Main results

* `FieldTheoryResults.RTDefect.exists_filling`: fillings with prescribed data.
* `FieldTheoryResults.RTDefect.exists_filledDrawing`: the filled graph has the map of the wall graph.
-/

open Set Filter Topology CategoryTheory MonoidalCategory MonObj ComonObj DefectTQFT
  DefectTQFT.RTDefect DGGPR
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsDualGraphDrawing IsWallGraph)
open RibbonGraphB (level unitSquare IsSameCoupon)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

/-- A height changed near its end to another end value. -/
theorem exists_clock {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hH' : ∀ s, 0 < deriv H s) {w τ : ℝ}
    {b : Bool} (hτ : τ ∈ Ioo (0 : ℝ) 1) (hw : H w = if b then -(3 / 2) else 5 / 2)
    (hl : H (level b) = if b then 1 / 3 else 2 / 3) :
    ∃ K : ℝ → ℝ, ContDiff ℝ ∞ K ∧ (∀ s, 0 < deriv K s) ∧ K (level b) = τ ∧
      ∀ s ∈ uIcc w (level b),
        (if b then H s ≤ -(1 / 4) else 5 / 4 ≤ H s) → K s = H s := by
  have hm := strictMono_of_deriv_pos hH'
  have hc : ∀ d : ℝ, ContDiff ℝ ∞ fun s => H s + d := fun d => hH.add contDiff_const
  have hc' : ∀ d s : ℝ, 0 < deriv (fun s => H s + d) s := fun d s => by
    rw [deriv_add_const]
    exact hH' s
  cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true] at hw hl ⊢
  · have hw0 : 0 < w := hm.lt_iff_lt.1 (by rw [hw, hl]; norm_num)
    obtain ⟨s₀, hs₀, he⟩ := intermediate_value_Ioo hw0.le hH.continuous.continuousOn
      (show (5 / 4 : ℝ) ∈ Ioo (H 0) (H w) by rw [hw, hl]; constructor <;> norm_num)
    obtain ⟨K, hK, hK', hK0, hK1⟩ := Real.exists_increasing_join (f := fun s => H s + (τ - 2 / 3))
      (g := H) (p := -1) (q := 1 + w) (p' := -1) (q' := 1 + w) (a₀ := 0) (a := 0) (b := s₀)
      (b₀ := w) (hc _).contDiffOn (fun t _ => hc' _ t) hH.contDiffOn (fun t _ => hH' t)
      (by norm_num) le_rfl (by linarith) hs₀.1 (by linarith [hs₀.1]) hs₀.2.le (by linarith)
      (by rw [he, hl]; linarith [hτ.2])
    refine ⟨K, hK, hK', by rw [hK0 0 ⟨le_rfl, le_rfl⟩, hl]; ring, fun s hs hge => hK1 s ⟨?_, ?_⟩⟩
    · rw [← he] at hge
      exact hm.le_iff_le.1 hge
    · exact (uIcc_of_ge hw0.le ▸ hs).2
  · have hw1 : w < 1 := hm.lt_iff_lt.1 (by rw [hw, hl]; norm_num)
    obtain ⟨s₀, hs₀, he⟩ := intermediate_value_Ioo hw1.le hH.continuous.continuousOn
      (show (-(1 / 4) : ℝ) ∈ Ioo (H w) (H 1) by rw [hw, hl]; constructor <;> norm_num)
    obtain ⟨K, hK, hK', hK0, hK1⟩ := Real.exists_increasing_join (f := H)
      (g := fun s => H s + (τ - 1 / 3)) (p := w - 1) (q := 2) (p' := w - 1) (q' := 2) (a₀ := w)
      (a := s₀) (b := 1) (b₀ := 1) hH.contDiffOn (fun t _ => hH' t) (hc _).contDiffOn
      (fun t _ => hc' _ t) (by linarith) hs₀.1.le (by linarith [hs₀.2]) hs₀.2 (by linarith) le_rfl
      (by norm_num) (by rw [he, hl]; linarith [hτ.1])
    refine ⟨K, hK, hK', by rw [hK1 1 ⟨le_rfl, le_rfl⟩, hl]; ring, fun s hs hle => hK0 s ⟨?_, ?_⟩⟩
    · exact (uIcc_of_le hw1.le ▸ hs).1
    · rw [← he] at hle
      exact hm.le_iff_le.1 hle

variable {F : BordismB.ClosedOrientedManifold 2} {T : TriangulationB F.carrier}
  {L : LegSystem F (OrderedEdge T) (OrderedTriangle T)} {pos : OrderedTriangle T → Bool}
  {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- **Fillings of the triangles**, each filled or not. -/
theorem exists_filling (A : C) [FrobeniusObj A]
    (hrole : ∀ t i, L.siteOf (sideEdge t i) (sideEnd (pos t) i) = t ∧
      L.place (sideEdge t i) (sideEnd (pos t) i) = sidePlace (pos t) i)
    (hends : ∀ e b, ∃ i, sideEdge (L.siteOf e b) i = e ∧ sideEnd (pos (L.siteOf e b)) i = b)
    (full : OrderedTriangle T → Bool) :
    ∃ R : L.Filling A, (∀ t, R.data t = siteData A (full t) (pos t)) ∧
      ∀ t i, HEq (R.line (sideEdge t i) (sideEnd (pos t) i)) (siteLine A (full t) (pos t) i) := by
  choose idx hidx using hends
  have hlev : ∀ e (b : Bool), if b then
        ((siteData A (full (L.siteOf e b)) (pos (L.siteOf e b))).levels
          (siteLine A _ _ (idx e b))).1 = -2 ∧
        ((siteData A (full (L.siteOf e b)) (pos (L.siteOf e b))).levels
          (siteLine A _ _ (idx e b))).2 ∈ Ioo (0 : ℝ) 1
      else
        ((siteData A (full (L.siteOf e b)) (pos (L.siteOf e b))).levels
          (siteLine A _ _ (idx e b))).1 ∈ Ioo (0 : ℝ) 1 ∧
        ((siteData A (full (L.siteOf e b)) (pos (L.siteOf e b))).levels
          (siteLine A _ _ (idx e b))).2 = 3 := fun e b => by
    have h := levels_siteLine A (full (L.siteOf e b)) (pos (L.siteOf e b)) (idx e b)
    rwa [(hidx e b).2] at h
  have hclock : ∀ e b, ∃ K : ℝ → ℝ, ContDiff ℝ ∞ K ∧ (∀ s, 0 < deriv K s) ∧
      K (level b) = (if b then
        ((siteData A (full (L.siteOf e b)) (pos (L.siteOf e b))).levels
          (siteLine A _ _ (idx e b))).2
      else ((siteData A (full (L.siteOf e b)) (pos (L.siteOf e b))).levels
          (siteLine A _ _ (idx e b))).1) ∧
      ∀ s ∈ uIcc (L.window e b) (level b),
        (if b then L.height e b s ≤ -(1 / 4) else 5 / 4 ≤ L.height e b s) →
          K s = L.height e b s := fun e b => by
    refine exists_clock (L.height_smooth e b) (L.height_deriv e b) ?_ (L.height_window e b)
      (L.height_level e b)
    have h := hlev e b
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h ⊢
    exacts [h.1, h.2]
  choose K hK hK' hKl hKa using hclock
  have hline : ∀ (t : OrderedTriangle T) (i : Fin 3),
      (⟨L.siteOf (sideEdge t i) (sideEnd (pos t) i),
        siteLine A _ _ (idx (sideEdge t i) (sideEnd (pos t) i))⟩ :
          Σ t, (siteData A (full t) (pos t)).Ribbon) = ⟨t, siteLine A _ _ i⟩ := fun t i => by
    obtain ⟨he, -⟩ := hidx (sideEdge t i) (sideEnd (pos t) i)
    revert he
    generalize idx (sideEdge t i) (sideEnd (pos t) i) = j
    rw [(hrole t i).1]
    intro he
    rw [sideEdge_injective t he]
  refine ⟨{
    data := fun t => siteData A (full t) (pos t)
    line := fun e b => siteLine A _ _ (idx e b)
    clock := K
    line_injective := ?_
    place_line := fun e b => by
      have h := (hrole (L.siteOf e b) (idx e b)).2
      rw [(hidx e b).1, (hidx e b).2] at h
      rw [place_siteLine, h]
    levels_line := fun e b => by
      have h := hlev e b
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at h ⊢
      exacts [⟨h.1, by rw [h.2]; norm_num⟩, ⟨by rw [h.1]; norm_num, h.2⟩]
    levels_inner := fun p hp => levels_of_notMem A _ _ p.2 fun i hi =>
      hp (sideEdge p.1 i) (sideEnd (pos p.1) i) ((hline p.1 i).trans (by rw [hi]))
    attached_start := fun t r h => attached_start_siteData A _ _ r h
    attached_finish := fun t r h => attached_finish_siteData A _ _ r h
    rect_mem := fun t c => rect_mem_siteData A _ _ c
    clock_smooth := hK
    clock_deriv := hK'
    clock_agree := hKa
    clock_level := hKl }, fun t => rfl, fun t i => (Sigma.mk.inj_iff.1 (hline t i)).2⟩
  rintro ⟨e, b⟩ ⟨e', b'⟩ h
  have key : ∀ {t t' : OrderedTriangle T} {i i' : Fin 3},
      (⟨t, siteLine A (full t) (pos t) i⟩ : Σ t, (siteData A (full t) (pos t)).Ribbon) =
        ⟨t', siteLine A (full t') (pos t') i'⟩ →
      (sideEdge t i, sideEnd (pos t) i) = (sideEdge t' i', sideEnd (pos t') i') :=
    fun {t t' i i'} h => by
    obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
    rw [siteLine_injective A _ _ (eq_of_heq h')]
  have h' := key h
  rwa [(hidx e b).1, (hidx e b).2, (hidx e' b').1, (hidx e' b').2] at h'

/-- A square has its lines only. -/
theorem siteLine_square_surjective (A : C) [FrobeniusObj A] (pos : Bool)
    (r : (siteData A false pos).Ribbon) : ∃ i, siteLine A false pos i = r := by
  cases pos <;> cases r <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

/-- The heights of the lines of a square. -/
theorem levels_siteLine_square (A : C) [FrobeniusObj A] (pos : Bool) (i : Fin 3) :
    (siteData A false pos).levels (siteLine A false pos i) =
      if sideEnd pos i then (-2, 1 / 3) else (2 / 3, 3) := by
  cases pos <;> fin_cases i <;> simp [siteData, siteLine, sideEnd]

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (2 + 1)) X]
  {Φ : F.carrier × ℝ → X}

omit [Category.{v} C] [MonoidalCategory C] in
/-- The coloured points see a curve on an interval only. -/
theorem curveClass_congr_Icc (hΦ : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ Φ)
    {φ φ' : ℝ → F.carrier} (hφ : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ φ) (hφ' : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ φ')
    {a b s : ℝ} (hab : a < b) (h : EqOn φ φ' (Icc a b)) (hs : s ∈ Icc a b) (Y : C) :
    curveClass Φ φ s Y = curveClass Φ φ' s Y := by
  have hu := (uniqueDiffOn_Icc hab s hs).uniqueMDiffWithinAt
  have e : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (φ u, 0)) s (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (φ' u, 0)) s (1 : ℝ) := by
    have hw : ∀ {ψ : ℝ → F.carrier}, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ ψ →
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (ψ u, 0)) (Icc a b) s =
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (ψ u, 0)) s := fun hψ =>
      mfderivWithin_eq_mfderiv hu
        ((hΦ.comp (hψ.prodMk contMDiff_const)).mdifferentiableAt (by simp))
    have hc : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (φ u, 0)) (Icc a b) s =
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun u => Φ (φ' u, 0)) (Icc a b) s :=
      mfderivWithin_congr (fun u hu' => congrArg (fun y => Φ (y, (0 : ℝ))) (h hu'))
        (congrArg (fun y => Φ (y, (0 : ℝ))) (h hs))
    exact (DFunLike.congr_fun (hw hφ) (1 : ℝ)).symm.trans ((DFunLike.congr_fun hc (1 : ℝ)).trans
      (DFunLike.congr_fun (hw hφ') (1 : ℝ)))
  have gen : ∀ (x x' : X) (v v' w w' : EuclideanSpace ℝ (Fin (2 + 1))), x = x' → v = v' → w = w' →
      {z : Σ x : X, TangentSpace (𝓡∂ (2 + 1)) x × TangentSpace (𝓡∂ (2 + 1)) x × C |
        ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = ⟨x, a • v, b • w + c • v, Y⟩} =
      {z | ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ, z = ⟨x', a • v', b • w' + c • v', Y⟩} := by
    rintro _ _ _ _ _ _ rfl rfl rfl
    rfl
  exact gen _ _ _ _ _ _ (congrArg (fun y => Φ (y, (0 : ℝ))) (h hs)) e
    (congrArg (fun y => (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t => Φ (y, t)) 0 1 :
      EuclideanSpace ℝ (Fin (2 + 1)))) (h hs))

section Unfilled

variable [RightRigidCategory C] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) X}
  {square : Fin T.numVertices → Fin T.numVertices → Fin T.numVertices → ℝ × ℝ → F.carrier}
  {core : Fin T.numVertices → Fin T.numVertices → ℝ → F.carrier} {A : C} [FrobeniusObj A]

/-- **The squares alone show the graph of the drawing.** -/
theorem thickenedFigure_unfilled (hT : T.IsOfClass (𝓡 2) 1) (hΦ : IsThickening o Φ)
    (hcore : ∀ e, L.core e = core e.1.1 e.1.2)
    (hsign : ∀ t, HasTriangleSign T t.1.1 t.1.2.1 t.1.2.2 (if pos t then 1 else -1))
    (hrole : ∀ t i, L.siteOf (sideEdge t i) (sideEnd (pos t) i) = t ∧
      L.place (sideEdge t i) (sideEnd (pos t) i) = sidePlace (pos t) i)
    (hends : ∀ e b, ∃ i, sideEdge (L.siteOf e b) i = e ∧ sideEnd (pos (L.siteOf e b)) i = b)
    (hcoupon : ∀ t, IsSameCoupon (unitSquare.domRestrict (square t.1.1 t.1.2.1 t.1.2.2))
      (fun q : unitSquare => L.site t ((rectSides (pos t)).1 +
        ((rectSides (pos t)).2 - (rectSides (pos t)).1) * (q : ℝ × ℝ).1,
        1 / 3 + (2 / 3 - 1 / 3) * (q : ℝ × ℝ).2)))
    {R : L.Filling A} (hdata : ∀ t, R.data t = siteData A false (pos t)) :
    R.flatGraph.thickenedFigure Φ =
      ({z | ∃ i j, i < j ∧ ({i, j} : Finset (Fin T.numVertices)) ∈ T.faces ∧
        ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
          z = ⟨Φ (core i j s, 0),
            a • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Φ (core i j r, 0)) s 1,
            b • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Φ (core i j s, r)) 0 1 +
              c • mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun r => Φ (core i j r, 0)) s 1, A⟩},
      {w | ∃ i j l σ, HasTriangleSign T i j l σ ∧
        IsSameCoupon (fun q : unitSquare => Φ (square i j l q, 0)) w.1 ∧
          w.2 = if σ = 1 then Arrow.mk Δ[A] else Arrow.mk μ[A]}) := by
  have hcls : ∀ z, (∃ i j, i < j ∧ ({i, j} : Finset (Fin T.numVertices)) ∈ T.faces ∧
      ∃ s ∈ Icc (0 : ℝ) 1, z ∈ curveClass Φ (core i j) s A) ↔
        ∃ e, ∃ s ∈ Icc (0 : ℝ) 1, z ∈ curveClass Φ (L.core e) s A := fun z => by
    constructor
    · rintro ⟨i, j, hij, hf, s, hs, hz⟩
      exact ⟨⟨(i, j), hij, hf⟩, s, hs, (hcore ⟨(i, j), hij, hf⟩).symm ▸ hz⟩
    · rintro ⟨e, s, hs, hz⟩
      rw [hcore] at hz
      exact ⟨_, _, e.2.1, e.2.2, s, hs, hz⟩
  -- the straight ends
  have hwin : ∀ e b (s : ℝ), s ∈ uIcc (L.window e b) (level b) →
      curveClass Φ (L.core e) s A =
        curveClass Φ (fun v => L.site (L.siteOf e b) (L.place e b, v)) (L.height e b s) A := by
    intro e b s hs
    have hline : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ fun v => L.site (L.siteOf e b) (L.place e b, v) :=
      (L.site_smooth _).comp (contDiff_const.prodMk contDiff_id).contMDiff
    have hd := (L.height_smooth e b).differentiable (by simp) s
    refine (curveClass_congr_Icc hΦ.1 (L.core_smooth e)
      (hline.comp (L.height_smooth e b).contMDiff) ?_ (fun u hu => L.straight e b u hu) hs A).trans
      (curveClass_comp hΦ.1 hline hd.hasDerivAt (L.height_deriv e b s) A)
    have := L.window_mem e b
    cases b <;> simp [level] <;> linarith [this.1, this.2]
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · refine (R.mem_thickenedFigure hΦ).trans (Iff.trans ?_ (hcls z).symm)
    constructor
    · rintro (⟨e, s, hs, hz⟩ | ⟨t, ht⟩)
      · exact ⟨e, s, ⟨(L.window_mem e false).1.le.trans hs.1,
          hs.2.trans (L.window_mem e true).2.le⟩, hz⟩
      · rw [hdata] at ht
        obtain ⟨r, u, hu, hu', hz⟩ := ht
        obtain ⟨i, rfl⟩ := siteLine_square_surjective A (pos t) r
        obtain ⟨hsite, hpl⟩ := hrole t i
        rw [place_siteLine, ← hpl] at hz
        rw [levels_siteLine_square] at hu
        set e := sideEdge t i
        generalize hb : sideEnd (pos t) i = b at hu hz hsite
        have hw := L.window_mem e b
        obtain ⟨s, hs, hsu⟩ : u ∈ L.height e b '' uIcc (L.window e b) (level b) := by
          refine intermediate_value_uIcc (L.height_smooth e b).continuous.continuousOn ?_
          rw [L.height_window, L.height_level]
          cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hu ⊢
          · exact Icc_subset_uIcc' ⟨hu.1, hu'.2.le⟩
          · exact Icc_subset_uIcc ⟨hu'.1.le, hu.2⟩
        refine ⟨e, s, ?_, ?_⟩
        · cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true] at hs
          · rw [uIcc_of_ge hw.1.le] at hs
            exact ⟨hs.1, hs.2.trans hw.2.le⟩
          · rw [uIcc_of_le hw.2.le] at hs
            exact ⟨hw.1.le.trans hs.1, hs.2⟩
        · rw [hwin e b s hs, hsu, hsite]
          exact hz
    · rintro ⟨e, s, hs, hz⟩
      by_cases hm : s ∈ Icc (L.window e false) (L.window e true)
      · exact Or.inl ⟨e, s, hm, hz⟩
      obtain ⟨b, hb, hne⟩ : ∃ b, s ∈ uIcc (L.window e b) (level b) ∧ s ≠ L.window e b := by
        rcases not_and_or.1 hm with h | h
        · exact ⟨false, Icc_subset_uIcc' ⟨hs.1, (not_le.1 h).le⟩, (not_le.1 h).ne⟩
        · exact ⟨true, Icc_subset_uIcc ⟨(not_le.1 h).le, hs.2⟩, (not_le.1 h).ne'⟩
      obtain ⟨i, hi, hib⟩ := hends e b
      set t := L.siteOf e b with ht
      rw [hwin e b s hb] at hz
      refine Or.inr ⟨t, ?_⟩
      rw [hdata]
      refine ⟨siteLine A false (pos t) i, L.height e b s, ?_, ?_, ?_⟩
      · have hmono := (L.strictMono_height e b).monotone
        rw [levels_siteLine_square, hib]
        have hw := L.window_mem e b
        have h1 := L.height_window e b
        have h2 := L.height_level e b
        cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true] at hb h1 h2 ⊢
        · rw [uIcc_of_ge hw.1.le] at hb
          exact ⟨h2 ▸ hmono hb.1, (hmono hb.2).trans (h1.trans_le (by norm_num))⟩
        · rw [uIcc_of_le hw.2.le] at hb
          exact ⟨le_trans (by norm_num) (h1.symm.trans_le (hmono hb.1)), h2 ▸ hmono hb.2⟩
      · have hmono := L.strictMono_height e b
        have hw := L.window_mem e b
        have h1 := L.height_window e b
        have h2 := L.height_level e b
        cases b <;> simp only [level, Bool.false_eq_true, if_false, if_true] at hb h1 h2
        · rw [uIcc_of_ge hw.1.le] at hb
          exact ⟨by linarith [hmono.monotone hb.1], h1 ▸ hmono (lt_of_le_of_ne hb.2 hne)⟩
        · rw [uIcc_of_le hw.2.le] at hb
          exact ⟨h1 ▸ hmono (lt_of_le_of_ne hb.1 hne.symm), by linarith [hmono.monotone hb.2]⟩
      · have hpl := (hrole t i).2
        rw [hi, hib] at hpl
        rwa [place_siteLine, ← hpl]
  · refine R.mem_coupons_thickenedFigure.trans ?_
    constructor
    · rintro ⟨t, ht⟩
      rw [hdata] at ht
      obtain ⟨d, hd, hsame⟩ := ht
      obtain ⟨hrect, hcol⟩ := rect_siteData_square A (pos t) d
      rw [hrect] at hsame
      refine ⟨_, _, _, _, hsign t, ((hcoupon t).comp_left fun y => Φ (y, 0)).trans hsame, ?_⟩
      rw [hd, hcol]
      cases pos t <;> simp
    · rintro ⟨i, j, l, σ, hs, hsame, hw⟩
      let t : OrderedTriangle T := ⟨(i, j, l), isTriangle_of_hasTriangleSign hs, hs.1, hs.2.1⟩
      have hσ : σ = if pos t then 1 else -1 := hasSimplexSign_inj hT t.2.1 hs.2.2 (hsign t).2.2
      refine ⟨t, ?_⟩
      rw [hdata]
      obtain ⟨d⟩ : Nonempty (siteData A false (pos t)).Coupon := by
        cases pos t <;> exact ⟨()⟩
      obtain ⟨hrect, hcol⟩ := rect_siteData_square A (pos t) d
      refine ⟨d, ?_, ?_⟩
      · rw [hw, hcol, hσ]
        cases pos t <;> simp
      · rw [hrect]
        exact (((hcoupon t).comp_left fun y => Φ (y, 0)).symm).trans hsame

end Unfilled

section Map

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k} (Z : RTTheory k θ D)
  (hθ : TensorCat.IsModular k θ) (hD : D ^ 2 = TensorCat.premodularDim k θ)
  {S₁ S₂ : DecoratedSurface C} {V : BordismB S₁.surface S₂.surface} {A : C} [FrobeniusObj A]
  {Φ : F.carrier × ℝ → V.carrier}

include hθ hD in
/-- **The filled drawing has the map of the graph of the wall.** -/
theorem exists_filledDrawing (hS : S₁.marks = ∅) (hS' : S₂.marks = ∅)
    (hT : T.IsOfClass (𝓡 2) 1) (hinj : Function.Injective Φ)
    (hpos : ∀ p, (F.orientation.prod (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ) lineOrientation)
      ).PreservesAt V.orientation Φ p)
    {G : CobordismGraph V} (hG : IsWallGraph A V.orientation Φ T G.figure) :
    ∃ square core, IsDualGraphDrawing T square core ∧
      ∃ (L : LegSystem F (OrderedEdge T) (OrderedTriangle T)) (pos : OrderedTriangle T → Bool),
        (∀ e, L.core e = core e.1.1 e.1.2) ∧
        (∀ t, HasTriangleSign T t.1.1 t.1.2.1 t.1.2.2 (if pos t then 1 else -1)) ∧
        (∀ t i, L.siteOf (sideEdge t i) (sideEnd (pos t) i) = t ∧
          L.place (sideEdge t i) (sideEnd (pos t) i) = sidePlace (pos t) i) ∧
        (∀ e b, ∃ i, sideEdge (L.siteOf e b) i = e ∧ sideEnd (pos (L.siteOf e b)) i = b) ∧
        (∀ t q, L.site t q ∈ openFace T t.vertices) ∧
        ∃ (R : L.Filling A) (H : CobordismGraph V),
          (∀ t, R.data t = siteData A true (pos t)) ∧
          (∀ t i, HEq (R.line (sideEdge t i) (sideEnd (pos t) i)) (siteLine A true (pos t) i)) ∧
          H.figure = R.flatGraph.thickenedFigure Φ ∧
          ∀ n : ℤ, Z.map (S := S₁) (T := S₂) ⟨V, H, n⟩ = Z.map (S := S₁) (T := S₂) ⟨V, G, n⟩ := by
  classical
  obtain ⟨hΦ, square, core, hdr, hG1, hG2⟩ := hG
  obtain ⟨L, pos, hcore, hsign, hrole, hends, hface, hcoupon⟩ := exists_legSystem hT hdr
  have key : ∀ (P : Finset (OrderedTriangle T)) (R : L.Filling A),
      (∀ t, R.data t = siteData A (decide (t ∈ P)) (pos t)) →
      ∀ H : CobordismGraph V, H.figure = R.flatGraph.thickenedFigure Φ →
        ∀ n : ℤ, Z.map (S := S₁) (T := S₂) ⟨V, H, n⟩ = Z.map (S := S₁) (T := S₂) ⟨V, G, n⟩ := by
    intro P
    induction P using Finset.induction_on with
    | empty =>
      intro R hR H hH n
      refine map_eq_of_figure_eq Z.isGraphTQFT.1 (hH.trans ((thickenedFigure_unfilled hT hΦ hcore
        hsign hrole hends hcoupon fun t => by simpa using hR t).trans ?_)) n
      exact Prod.ext hG1.symm hG2.symm
    | @insert t₀ P ht₀ ih =>
      intro R hR H hH n
      obtain ⟨R₀, hR₀, -⟩ := exists_filling A hrole hends fun t => decide (t ∈ P)
      obtain ⟨H₀, hH₀⟩ := R₀.flatGraph.exists_thickenedGraph hS hS' hΦ
      refine Eq.trans (LegSystem.Filling.map_eq_of_isSubstitute Z hθ hD hΦ hinj hpos
        (R := R₀) (R' := R) (t₀ := t₀) (fun t ht => ?_) ?_ hH₀ hH n).symm (ih R₀ hR₀ H₀ hH₀ n)
      · rw [hR, hR₀]
        simp [ht]
      · rw [hR, hR₀, decide_eq_false ht₀, decide_eq_true (Finset.mem_insert_self _ _)]
        exact isSubstitute_siteData hθ.1.2 A (pos t₀)
  obtain ⟨R, hR, hline⟩ := exists_filling A hrole hends fun _ => true
  obtain ⟨H, hH⟩ := R.flatGraph.exists_thickenedGraph hS hS' hΦ
  have := Fintype.ofFinite (OrderedTriangle T)
  refine ⟨square, core, hdr, L, pos, hcore, hsign, hrole, hends, hface, R, H, hR, hline, hH,
    key Finset.univ R (fun t => ?_) H hH⟩
  rw [hR]
  simp

end Map

end FieldTheoryResults.RTDefect

end
