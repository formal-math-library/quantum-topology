/-
A loop in the zone of a model fragment from one in a wide ring.
-/
import Canon.DefectTQFT.Proofs.FRS.Mark.Exit
import Canon.DefectTQFT.Proofs.FRS.Mark.LineBand
import Canon.DefectTQFT.Proofs.FRS.Mark.Ring
import Canon.DefectTQFT.Proofs.FRS.Mark.Slide
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Bulk.Fragment.SettledDiscs
import Canon.DefectTQFT.Proofs.FRS.NormalForm.NormalModel
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Mark.Dilate

/-!
# Loops in the zones of model fragments

A network with the model fragment in the zone is stretched along the radii of the disc of the
insertion, so that a thin ring inside the zone becomes wide.  A loop added there is brought back by
the opposite slide.

## Main definitions

* `DefectTQFT.FRS.HasWideLoops Z h₀ b`: loops can be added in the wide ring.

## Main results

* `DefectTQFT.FRS.exists_loop_in_zone`: a loop in a thin ring of the zone, at some angle.
-/

open CategoryTheory MonoidalCategory Set Filter Metric DGGPR
open RibbonGraphB (unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

open _root_.DefectTQFT.Net (polar)

/-- A change of the radius which takes `29 / 10` to `r'` and `47 / 10` to `29 / 10`, resting near
`57 / 20` and `24 / 5`. -/
theorem exists_radialChange {r' : ℝ} (hr' : r' ∈ Ioo (57 / 20 : ℝ) (29 / 10)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ ρ, -1 < deriv g ρ) ∧ (StrictMono fun ρ => ρ + g ρ) ∧
      (∀ ρ ∉ Icc ((57 / 20 + r') / 2) (19 / 4), g ρ = 0) ∧
      29 / 10 + g (29 / 10) = r' ∧ 47 / 10 + g (47 / 10) = 29 / 10 := by
  set l := (57 / 20 + r') / 2 with hl
  obtain ⟨g₁, hg₁, hd₁, hm₁, ⟨S₁, -, hS₁, hout₁⟩, he₁⟩ :=
    exists_movePointLine (a := l) (b := 19 / 4) (x₀ := 47 / 10) (x₁ := 29 / 10)
      ⟨by linarith [hr'.2], by norm_num⟩ ⟨by linarith [hr'.2], by norm_num⟩
  set v := 29 / 10 + g₁ (29 / 10) with hv
  have hz₁ : ∀ ρ ∉ Ioo l (19 / 4), g₁ ρ = 0 := fun ρ hρ => hout₁ ρ fun h => hρ (hS₁ h)
  have hvI : v ∈ Ioo l (29 / 10) := by
    refine ⟨?_, he₁ ▸ hm₁ (by norm_num)⟩
    have := hm₁ (show l < 29 / 10 by linarith [hr'.2])
    simpa [hz₁ l fun h => lt_irrefl _ h.1] using this
  obtain ⟨g₂, hg₂, hd₂, hm₂, ⟨S₂, -, hS₂, hout₂⟩, he₂⟩ :=
    exists_movePointLine (a := l) (b := 29 / 10) (x₀ := v) (x₁ := r') hvI
      ⟨by linarith [hr'.1], hr'.2⟩
  have hz₂ : ∀ ρ ∉ Ioo l (29 / 10), g₂ ρ = 0 := fun ρ hρ => hout₂ ρ fun h => hρ (hS₂ h)
  refine ⟨fun ρ => g₁ ρ + g₂ (ρ + g₁ ρ), hg₁.add (hg₂.comp (contDiff_id.add hg₁)), fun ρ => ?_,
    fun x y hxy => ?_, fun ρ hρ => ?_, ?_, ?_⟩ <;> beta_reduce
  · have h1 := ((hg₁.differentiable (by simp)) ρ).hasDerivAt
    have h2 := ((hg₂.differentiable (by simp)) (ρ + g₁ ρ)).hasDerivAt
    have h3 : HasDerivAt (fun ρ => g₁ ρ + g₂ (ρ + g₁ ρ)) _ ρ :=
      h1.fun_add (h2.comp ρ ((hasDerivAt_id' ρ).fun_add h1))
    rw [h3.deriv]
    nlinarith [mul_pos (show 0 < 1 + deriv g₁ ρ by linarith [hd₁ ρ])
      (show 0 < 1 + deriv g₂ (ρ + g₁ ρ) by linarith [hd₂ (ρ + g₁ ρ)])]
  · have h := hm₂ (hm₁ hxy)
    simp only at h ⊢
    linarith
  · have h1 : g₁ ρ = 0 := hz₁ ρ fun h => hρ ⟨h.1.le, h.2.le⟩
    rw [h1, add_zero, zero_add]
    exact hz₂ ρ fun h => hρ ⟨h.1.le, by linarith [h.2]⟩
  · rw [← hv]
    linarith
  · rw [he₁, hz₂ _ fun h => lt_irrefl _ h.2]
    linarith

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} {A : C} [FrobeniusObj A]
  {X : WorldSheet k A} {D : Double X} {F : ∀ b, BulkFrame X b} {m κ : X.Bulk → ℝ}

/-- Loops can be added in the wide ring: a network with the model fragment in the zone, which shows
the line in the ring up to the radius `47 / 10`, has the vectors of one with a loop there of either
sense, across some radius off the line. -/
def HasWideLoops (Z : RTTheory k θ d) (h₀ : IsColumnData D F m κ) (b : X.Bulk) : Prop :=
  ∀ N : Network X, N.IsInRegion D →
    Network.AgreeOn D.height N (fragmentModel isBend_slitBend h₀)
      ((F b).insertionDisc.shrink (29 / 10) (F b).insertionRadius_bound.1
        (F b).insertionRadius_bound.2.le).openPart →
    {z ∈ N.strandFigure D.height | z.1.1 ∈ (F b).insertionDisc.openRing (287 / 100) (47 / 10)} =
      (F b).lineFigure (287 / 100) (47 / 10) →
    (∀ c, Disjoint (N.plaque c '' unitSquare)
      ((F b).insertionDisc.openRing (287 / 100) (47 / 10))) →
    N.IsPlanarIn ((F b).insertionDisc.openRing (29 / 10) (47 / 10)) →
    ∀ σ ∈ ({1, -1} : Set ℝ), ∃ (α : ℝ) (K : Network X), HaveEqualVectors Z.map Z.unit D N K ∧
      IsLooped D N K ((F b).insertionDisc.shrink (47 / 10) (by norm_num)
        (by rw [(F b).insertionDisc_spec.2.1]; norm_num)) α σ (291 / 100) (47 / 10) ∧
      ∀ ρ ∈ Ioo (291 / 100 : ℝ) (47 / 10),
        (F b).insertionDisc.coord.symm (polar (F b).insertionDisc.centre ρ α) ∉ N.trace

/-- **A loop in a thin ring of the zone**, for a network with the model fragment there which is in
the slice around the zone, at some angle off the fragment. -/
theorem exists_loop_in_zone (Z : RTTheory k θ d) (h₀ : IsColumnData D F m κ) {b : X.Bulk}
    (hwide : HasWideLoops Z h₀ b) {N : Network X} (hN : N.IsInRegion D)
    (hag : Network.AgreeOn D.height N (fragmentModel isBend_slitBend h₀)
      ((F b).insertionDisc.shrink (29 / 10) (F b).insertionRadius_bound.1
        (F b).insertionRadius_bound.2.le).openPart)
    {r' : ℝ} (hr' : r' ∈ Ioo (57 / 20 : ℝ) (29 / 10))
    (hpl : N.IsPlanarIn ((F b).insertionDisc.openRing r' (29 / 10)))
    (hout : ∀ z ∈ N.strandFigure D.height, z.1.1 ∈ (F b).insertionDisc.carrier →
      29 / 10 ≤ dist ((F b).insertionDisc.coord z.1.1) (F b).insertionDisc.centre → z.1.2 = 0)
    {σ : ℝ} (hσ : σ ∈ ({1, -1} : Set ℝ)) :
    ∃ (α : ℝ) (K : Network X), Net.dir α ≠ Net.dir (Real.pi / 2) ∧
      HaveEqualVectors Z.map Z.unit D N K ∧
      IsLooped D N K ((F b).insertionDisc.shrink (29 / 10) (F b).insertionRadius_bound.1
        (F b).insertionRadius_bound.2.le) α σ r' (29 / 10) := by
  classical
  set W := (F b).insertionDisc with hWdef
  set z₀ := W.shrink (29 / 10) (F b).insertionRadius_bound.1 (F b).insertionRadius_bound.2.le
  obtain ⟨hcen, hR, -, hWi, -⟩ := (F b).insertionDisc_spec
  have hoff : W.radius < W.centre 0 := by rw [hR, hcen]; norm_num [discCentre]
  set c := W.centre
  have hpt : ∀ {ρ}, ρ ∈ Icc 0 (24 / 5 : ℝ) → ∀ t,
      W.coord.symm (polar c ρ t) ∈ W.chart.source ∧
        dist (W.coord (W.coord.symm (polar c ρ t))) c = ρ := fun hρ t => by
    obtain ⟨h1, h2⟩ := Net.Disc.polar_point hoff (hR ▸ hρ) t
    exact ⟨h1.1, by rw [h2, Net.dist_polar, abs_of_nonneg hρ.1]⟩
  have hmem : ∀ {x : X.carrier} {u₁ u₂ : ℝ},
      x ∈ W.openRing u₁ u₂ ↔ x ∈ W.chart.source ∧ u₁ < dist (W.coord x) c ∧
        dist (W.coord x) c < u₂ := Iff.rfl
  have hcar : ∀ {u₁ u₂ : ℝ}, u₂ ≤ 24 / 5 → W.openRing u₁ u₂ ⊆ W.carrier := fun h =>
    W.openRing_subset_carrier (h.trans hR.ge)
  have hpos : ∀ x ∈ W.carrier, 0 < D.height x := fun x hx => height_pos_of_interior D (hWi hx)
  have hzone : W.openRing (57 / 20) (29 / 10) ⊆ z₀.openPart := fun x hx =>
    ⟨hx.1, mem_ball.2 hx.2.2⟩
  -- the fragment of `N` in the ring of the zone
  obtain ⟨hMc, hMfig⟩ := fragmentModel_exit h₀ b
  have hNc : ∀ e, Disjoint (N.plaque e '' unitSquare) (W.openRing (57 / 20) (29 / 10)) := fun e =>
    disjoint_left.2 fun x ⟨q, hq, hqx⟩ hx => by
      obtain ⟨e', he'⟩ := hag.exists_plaque hq (hqx ▸ hzone hx)
      exact disjoint_left.1 (hMc e') (he' (mem_image_of_mem _ hq)) (hqx ▸ hx)
  have hNfig : {z ∈ N.strandFigure D.height | z.1.1 ∈ W.openRing (57 / 20) (29 / 10)} =
      (F b).lineFigure (57 / 20) (29 / 10) := (hag.mono hzone).1.trans hMfig
  have hlev := hN.isLevelIn_of_line (fun x hx => hpos x (hcar (by norm_num) hx)) hNfig
  -- the slide along the radii
  obtain ⟨g, hg, hgd, hgm, hg0, hgr, hgR⟩ := exists_radialChange hr'
  set l := (57 / 20 + r') / 2 with hl
  have hl' : l ∈ Ioo (57 / 20) r' := ⟨by linarith [hr'.1], by linarith [hr'.1]⟩
  obtain ⟨ψ, hψs, hψ⟩ := W.exists_dilate_of hoff hg hgd hgm (show (0 : ℝ) < l by linarith [hl'.1])
    (show (19 / 4 : ℝ) < W.radius by rw [hR]; norm_num) hg0
  set s : ℝ → ℝ := fun ρ => ρ + g ρ with hs
  have hs0 : s 0 = 0 := by simp [hs, hg0 0 fun h => by linarith [h.1, hl'.1]]
  have hsl : ∀ ρ ≤ l, s ρ = ρ := fun ρ hρ => by
    rcases hρ.lt_or_eq with h | heq
    · simp [hs, hg0 ρ fun h' => h'.1.not_gt h]
    · have hgl : g ρ = 0 := by
        rw [heq]
        refine Set.EqOn.closure (s := Iio l) (g := fun _ => (0 : ℝ))
          (fun x hx => hg0 x fun h' => h'.1.not_gt hx) hg.continuous continuous_const ?_
        rw [closure_Iio]
        exact mem_Iic.2 le_rfl
      simp [hs, hgl]
  have hs57 : s (57 / 20) = 57 / 20 := hsl _ hl'.1.le
  have hψV : ψ.support ⊆ W.openRing (57 / 20) (24 / 5) := fun x hx => by
    rw [hψs] at hx
    obtain ⟨h1, h2⟩ := (Net.Disc.mem_closedRing_iff hoff (by rw [hR]; norm_num)).1 hx
    exact hmem.2 ⟨h1, hl'.1.trans_le h2.1, h2.2.trans_lt (by norm_num)⟩
  have hflat : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, (N.strand r u).1 ∈ W.openRing (57 / 20) (24 / 5) →
      (N.strand r u).2 = 0 := hN.slice_of_figure (W.isOpen_openRing _ _) fun z hz hx => by
    rcases lt_or_ge (dist (W.coord z.1.1) c) (29 / 10) with h | h
    · obtain ⟨y, -, -, e⟩ := exists_of_mem_lineFigure
        (hNfig.subset ⟨hz, hmem.2 ⟨hx.1, hx.2.1, h⟩⟩)
      rw [e]
    · exact hout z hz (hcar le_rfl hx) h
  have hb₀ : ∀ x ∈ ψ.support, m b ^ 2 < D.height x := fun x hx => by
    obtain ⟨q, -, hq, -, rfl, -⟩ := (F b).exists_of_mem_insertionDisc (hcar le_rfl (hψV hx))
    exact h₀.below b q hq
  have ha₀ : 0 < m b / 2 := half_pos (h₀.pos b)
  have hab₀ : m b / 2 < m b := half_lt_self (h₀.pos b)
  -- the stretched network
  set M := (N.slabMotion ψ.symm ha₀ hab₀).moved with hMdef
  set Φ := slabLift ψ (heightCutoff (m b / 2) (m b)) (contDiff_heightCutoff _ _) 1
  have hMreg : M.IsInRegion D := Network.isInRegion_slabMotion hN ψ.symm ha₀ hab₀ hb₀
  have hMstr : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1,
      M.strand r u = (ψ.invFun 1 (N.strand r u).1, (N.strand r u).2) := fun r u hu =>
    N.slabMotion_strand_of_slice ψ.symm ha₀ hab₀ (fun r u hu hx => hflat r u hu (hψV hx)) r hu
  have hVinv : ∀ x, ψ.toFun 1 x ∈ W.openRing (57 / 20) (24 / 5) ↔
      x ∈ W.openRing (57 / 20) (24 / 5) := fun x => ψ.toFun_mem_iff (Or.inl hψV) 1 x
  have hMflat : ∀ r, ∀ u ∈ Icc (0 : ℝ) 1, (M.strand r u).1 ∈ W.openRing (57 / 20) (24 / 5) →
      (M.strand r u).2 = 0 := fun r u hu hx => by
    rw [hMstr r u hu] at hx ⊢
    rw [← hVinv, ψ.right_inv] at hx
    exact hflat r u hu hx
  have hback := N.strandFigure_eq_slabMotion ψ ha₀ hab₀ (D := D) hb₀
  have hmove : ∀ x ∈ W.chart.source, dist (W.coord x) c < 24 / 5 →
      ψ.toFun 1 x ∈ W.chart.source ∧
        dist (W.coord (ψ.toFun 1 x)) c = s (dist (W.coord x) c) := fun x hx hd => by
    obtain ⟨t, ht⟩ := Net.exists_polar_eq c (W.coord x)
    have e := hψ _ ⟨dist_nonneg, hd.trans_eq hR.symm⟩ t
    rw [ht, W.coord.left_inv (by rwa [W.coord_source])] at e
    rw [e]
    exact hpt ⟨hs0.symm.le.trans (hgm.monotone dist_nonneg), by
      refine (hgm.monotone hd.le).trans_eq ?_
      simp [hs, hg0 (24 / 5) fun h => by linarith [h.2]]⟩ t
  -- rings go to rings
  have hringiff : ∀ {u₁ u₂ : ℝ}, 57 / 20 ≤ u₁ → u₂ ≤ 24 / 5 → ∀ x,
      (ψ.toFun 1 x ∈ W.openRing (s u₁) (s u₂) ↔ x ∈ W.openRing u₁ u₂) := by
    intro u₁ u₂ h₁ h₂ x
    constructor
    · intro hx
      have h57 : (57 / 20 : ℝ) ≤ s u₁ := hs57.symm.le.trans (hgm.monotone h₁)
      have h24 : s u₂ ≤ 24 / 5 := (hgm.monotone h₂).trans_eq
        (by simp [hs, hg0 (24 / 5) fun h => by linarith [h.2]])
      have hxV := (hVinv x).1 (hmem.2 ⟨hx.1, h57.trans_lt hx.2.1, hx.2.2.trans_le h24⟩)
      obtain ⟨-, h3⟩ := hmove x hxV.1 hxV.2.2
      have hx' := (hmem.1 hx).2
      rw [h3, hgm.lt_iff_lt, hgm.lt_iff_lt] at hx'
      exact hmem.2 ⟨hxV.1, hx'⟩
    · intro hx
      obtain ⟨h1, h2⟩ := hmove x hx.1 (hx.2.2.trans_le h₂)
      refine hmem.2 ⟨h1, ?_⟩
      rw [h2, hgm.lt_iff_lt, hgm.lt_iff_lt]
      exact (hmem.1 hx).2
  have hbig : ∀ x, ψ.toFun 1 x ∈ W.openRing (57 / 20) (29 / 10) ↔
      x ∈ W.openRing (57 / 20) (47 / 10) := fun x => by
    have := hringiff (u₁ := 57 / 20) (u₂ := 47 / 10) le_rfl (by norm_num) x
    rwa [hs57, show s (47 / 10) = 29 / 10 from hgR] at this
  have hbase : ∀ w ∈ M.strandFigure D.height, (Φ w.1).1 = ψ.toFun 1 w.1.1 := by
    rintro w ⟨i, u, hu, -, _, -, _, -, _, rfl⟩
    show ψ.toFun (1 * heightCutoff _ _ _) _ = _
    by_cases hm : (M.strand i u).1 ∈ ψ.support
    · rw [hMflat i u hu (hψV hm), heightCutoff_of_abs_le ha₀.le hab₀ (by simpa using ha₀.le),
        _root_.one_mul]
    · rw [ψ.fixed _ _ hm, ψ.fixed _ _ hm]
  have hline : ∀ {y : ℝ}, y ∈ Ioo (57 / 20 : ℝ) (47 / 10) →
      movePoint Φ '' (F b).planarClass ((2, y), 0) = (F b).planarClass ((2, s y), 0) := by
    intro y hy
    have hfr : ∀ {t : ℝ}, t ∈ Icc (1 / 2 : ℝ) (24 / 5) → ((2, t) : ℝ × ℝ) ∈ (F b).dom :=
      fun {t} ht => (F b).rect_subset (mem_frameRect_of_discSq (by
        rw [discSq_middle ht.1]; nlinarith [ht.1, ht.2]))
    have hsy : s y ∈ Icc (1 / 2 : ℝ) (24 / 5) := by
      have h1 := hgm hy.1
      have h2 := hgm hy.2
      rw [show s (47 / 10) = 29 / 10 from hgR] at h2
      rw [hs57] at h1
      exact ⟨by linarith, by linarith⟩
    refine (F b).image_planarClass_line ψ ha₀ hab₀ ((differentiableAt_id.add
      (hg.differentiable (by simp) y))) ?_ (hfr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
      (hfr hsy) ?_
    · rw [show deriv s y = 1 + deriv g y from ((hasDerivAt_id' y).fun_add
        ((hg.differentiable (by simp)) y).hasDerivAt).deriv]
      linarith [hgd y]
    · filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht
      have hst : s t ∈ Icc (1 / 2 : ℝ) (24 / 5) := by
        have h1 := hgm ht.1
        have h2 := hgm ht.2
        rw [show s (47 / 10) = 29 / 10 from hgR] at h2
        rw [hs57] at h1
        exact ⟨by linarith, by linarith⟩
      have e : ∀ {t : ℝ}, t ∈ Icc (1 / 2 : ℝ) (24 / 5) →
          F b (2, t) = W.coord.symm (polar c t (Real.pi / 2)) := fun {t} ht => by
        rw [show c = discCentre from hcen, ← insertionPoint_middle ht.1,
          (F b).coord_symm_insertionDisc (by rw [discSq_middle ht.1]; nlinarith [ht.1, ht.2])]
      rw [e ⟨by linarith [ht.1], by linarith [ht.2]⟩, e hst]
      exact hψ t ⟨by linarith [ht.1], by rw [hR]; linarith [ht.2]⟩ _
  have hinj : Function.Injective (movePoint Φ :
      (Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) → _) :=
    Function.LeftInverse.injective (movePoint_slabLift_symm ψ _ _)
  have hMfig' : {z ∈ M.strandFigure D.height | z.1.1 ∈ W.openRing (57 / 20) (47 / 10)} =
      (F b).lineFigure (57 / 20) (47 / 10) := by
    refine hinj.image_injective ?_
    have e1 : movePoint Φ '' {z ∈ M.strandFigure D.height |
        z.1.1 ∈ W.openRing (57 / 20) (47 / 10)} =
        {z ∈ N.strandFigure D.height | z.1.1 ∈ W.openRing (57 / 20) (29 / 10)} := by
      rw [hback.1]
      ext z
      constructor
      · rintro ⟨w, ⟨hw, hx⟩, rfl⟩
        refine ⟨mem_image_of_mem _ hw, ?_⟩
        show (Φ w.1).1 ∈ _
        rw [hbase w hw, hbig]
        exact hx
      · rintro ⟨⟨w, hw, rfl⟩, hx⟩
        refine mem_image_of_mem _ ⟨hw, (hbig _).1 ?_⟩
        rw [← hbase w hw]
        exact hx
    rw [e1, hNfig, BulkFrame.lineFigure, BulkFrame.lineFigure, image_iUnion₂]
    ext z
    simp only [mem_iUnion, exists_prop]
    constructor
    · rintro ⟨y', hy', hz⟩
      obtain ⟨y, hy, rfl⟩ := intermediate_value_Ioo (show (57 / 20 : ℝ) ≤ 47 / 10 by norm_num)
        ((continuous_id.add hg.continuous).continuousOn)
        (show y' ∈ Ioo (s (57 / 20)) (s (47 / 10)) by
          rw [hs57, show s (47 / 10) = 29 / 10 from hgR]; exact hy')
      exact ⟨y, hy, (hline hy).symm ▸ hz⟩
    · rintro ⟨y, hy, hz⟩
      refine ⟨s y, ⟨?_, ?_⟩, hline hy ▸ hz⟩
      · exact hs57.symm.trans_lt (hgm hy.1)
      · exact (hgm hy.2).trans_eq hgR
  have hMc' : ∀ e, Disjoint (M.plaque e '' unitSquare) (W.openRing (57 / 20) (47 / 10)) :=
    fun e => disjoint_left.2 fun x ⟨q, hq, hqx⟩ hx => by
      have h1 : ψ.toFun 1 x = N.plaque e q := by
        rw [← hqx]
        exact ψ.right_inv 1 _
      exact disjoint_left.1 (hNc e) (mem_image_of_mem _ hq) (h1 ▸ (hbig x).2 hx)
  -- agreement with the model in the zone
  have hS₀ : Network.AgreeOn D.height M N (W.shrink l (by linarith [hl'.1])
      (by rw [hR]; linarith [hl'.2, hr'.2])).openPart := by
    refine N.agreeOn_slabMotion ψ.symm ha₀ hab₀ hb₀ ?_ fun e q hq hx => ?_
    · rw [Clasper.SupportedIsotopy.symm_support, hψs]
      refine disjoint_left.2 fun x hx hx' => ?_
      exact (mem_ball.1 hx'.2).not_ge
        ((Net.Disc.mem_closedRing_iff hoff (by rw [hR]; norm_num)).1 hx).2.1
    · rw [Clasper.SupportedIsotopy.symm_support, hψs]
      set u := W.shrink l (by linarith [hl'.1]) (by rw [hR]; linarith [hl'.2, hr'.2])
      have hsub : N.plaque e '' unitSquare ⊆ u.openPart := by
        refine ((((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).isPreconnected).image _
          (N.plaque_contMDiffOn e).continuousOn).subset_left_of_subset_union u.isOpen_openPart
          u.isClosed_carrier.isOpen_compl (disjoint_compl_right.mono_left u.openPart_subset_carrier)
          (fun y hy => ?_) ⟨N.plaque e q, mem_image_of_mem _ hq, hx⟩
        by_cases hyc : y ∈ u.carrier
        · refine Or.inl ⟨hyc.1, mem_ball.2 ((mem_closedBall.1 hyc.2).lt_of_ne fun he => ?_)⟩
          exact disjoint_left.1 (hNc e) hy (hmem.2 ⟨hyc.1, hl'.1.trans_eq he.symm,
            he.trans_lt (hl'.2.trans hr'.2)⟩)
        · exact Or.inr hyc
      refine disjoint_left.2 fun y hy hy' => ?_
      exact (mem_ball.1 (hsub hy).2).not_ge
        ((Net.Disc.mem_closedRing_iff hoff (by rw [hR]; norm_num)).1 hy').2.1
  have hMag : Network.AgreeOn D.height M (fragmentModel isBend_slitBend h₀) z₀.openPart := by
    refine ((hS₀.trans (hag.mono fun x hx => ⟨hx.1, mem_ball.2 ((mem_ball.1 hx.2).trans
      (hl'.2.trans hr'.2))⟩)).union (agreeOn_of_line
        (fun e => (hMc' e).mono_right (W.openRing_mono le_rfl (by norm_num)))
        hMc (lineFigure_mono (by norm_num) (by norm_num) le_rfl (by norm_num) hMfig') hMfig)).mono
      fun x hx => ?_
    rcases lt_or_ge (dist (W.coord x) c) l with h | h
    · exact Or.inl ⟨hx.1, mem_ball.2 h⟩
    · exact Or.inr ⟨hx.1, hl'.1.trans_le h, mem_ball.1 hx.2⟩
  have hMpl : M.IsPlanarIn (W.openRing (29 / 10) (47 / 10)) := by
    refine hpl.slabMotion ψ.symm ha₀ hab₀ (fun x => ?_) fun r u hu hx => ?_
    · have := hringiff (u₁ := 29 / 10) (u₂ := 47 / 10) (by norm_num) (by norm_num)
        (ψ.invFun 1 x)
      rw [ψ.right_inv, show s (29 / 10) = r' from hgr, show s (47 / 10) = 29 / 10 from hgR] at this
      exact this.symm
    · exact hMflat r u hu (W.openRing_mono (by norm_num) (by norm_num) hx)
  -- the wide loop
  obtain ⟨α, K, hv, hK, hmiss⟩ := hwide M hMreg hMag
    (lineFigure_mono (by norm_num) (by norm_num) (by norm_num) le_rfl hMfig')
    (fun e => (hMc' e).mono_right (W.openRing_mono (by norm_num) le_rfl)) hMpl σ hσ
  have hMpos : ∀ x ∈ W.openRing (57 / 20) (47 / 10), 0 < D.height x := fun x hx =>
    hpos x (hcar (by norm_num) hx)
  have hMpts : ∀ ρ ∈ Ioo (57 / 20 : ℝ) (47 / 10), ∀ φ,
      W.coord.symm (polar c ρ φ) ∈ M.trace ↔ Net.dir φ = Net.dir (Real.pi / 2) := fun ρ hρ φ =>
    line_points (by norm_num) (by norm_num) (hMreg.isLevelIn_of_line hMpos hMfig').slice hMpos hMc'
      hMfig' hρ φ
  have hdir : Net.dir α ≠ Net.dir (Real.pi / 2) := fun h =>
    hmiss 3 ⟨by norm_num, by norm_num⟩ ((hMpts 3 ⟨by norm_num, by norm_num⟩ α).2 h)
  set Zb := W.shrink (47 / 10) (by norm_num) (by rw [hR]; norm_num)
  have hoffb : Zb.radius < Zb.centre 0 :=
    lt_of_le_of_lt (show (47 / 10 : ℝ) ≤ W.radius by rw [hR]; norm_num) hoff
  have hK' := hK.widen hoffb (r := 29 / 10) (β := Real.pi / 2) (by norm_num) (by norm_num) le_rfl
    hMpl (fun x hx => hpos x (hcar (by norm_num) hx)) hdir
    fun ρ hρ φ => hMpts ρ ⟨by linarith [hρ.1], hρ.2⟩ φ
  obtain ⟨a, a₂, ha, haa, ha₂, hagK⟩ := hK'.agree
  refine ⟨α + 0, (K.slabMotion ψ ha₀ hab₀).moved, by rwa [add_zero],
    (N.haveEqualVectors_slabMotion Z ψ.symm ha₀ hab₀ hb₀).trans
      (hv.trans (Network.haveEqualVectors_slabMotion Z K ψ ha₀ hab₀ hb₀)), ?_⟩
  refine hK'.slide (Z' := z₀) hoffb rfl rfl
    (show (29 / 10 : ℝ) < c 0 by linarith [show W.radius < c 0 from hoff, hR.le, hR.ge])
    (by norm_num) le_rfl le_rfl (fun x hx => hpos x (hcar (by norm_num) hx)) hMpl ψ ha₀ hab₀ hb₀
    (W.isOpen_openRing _ _) hψV hMflat (contDiff_id.add hg) hgm hs0 hgr hgR (g := fun _ => 0)
    (fun ρ hρ t => ?_) hagK ha (show a - 1 < a by linarith) (show a₂ < a₂ + 1 by linarith) ha₂
    (fun _ _ => rfl) (a' := s a) (b' := s a₂) (hgr.symm.trans_lt (hgm ha)) (hgm haa)
    ((hgm ha₂).trans_eq hgR) le_rfl le_rfl ?_ (fun U hU ρ hρ _ hUN => ?_)
    (fun ρ hρ h => hdir ((hMpts ρ ⟨by linarith [hρ.1], hρ.2⟩ α).1 h))
    (fun ρ hρ h => hdir (by simpa using (hMpts ρ ⟨by linarith [hρ.1], hρ.2⟩ _).1 h))
  · rw [add_zero]
    exact hψ ρ ⟨hρ.1, by rw [hR]; linarith [hρ.2]⟩ t
  · exact ⟨by rw [M.strandFigure_slabMotion ψ ha₀ hab₀ hb₀, ← hback.1],
      by rw [(M.slabMotion ψ ha₀ hab₀).couponFigure_moved, hback.2]; rfl⟩
  · refine hUN.slabMotion ψ.symm ha₀ hab₀ (fun x => ?_) fun r u hu hx => ?_
    · show ψ.toFun 1 (ψ.invFun 1 x) ∈ U ↔ x ∈ U
      rw [ψ.right_inv]
    · have e := N.slabMotion_strand_of_slice ψ.symm ha₀ hab₀
        (fun r u hu hx => hflat r u hu (hψV hx)) r hu
      rw [e] at hx ⊢
      rw [mem_preimage, Clasper.SupportedIsotopy.symm_toFun, ψ.right_inv] at hx
      exact hUN.slice r u hu hx

end DefectTQFT.FRS

end
