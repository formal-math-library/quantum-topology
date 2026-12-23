import Canon.Bridge.Proofs.Skein.Ribbon.SliceMove.TurningData

/-!
# The plan of a move of a cup or a cap

Everything that is chosen for the move of a slice that turns towards a face: the changes of height,
the graphs of the strands over the heights away from the turning point and the graphs over the
horizontal coordinate near it.

## Main definitions

* `RibbonSkein.OtherBridge.TurnPlan`: the choices for the move of a slice with a turning point.

## Main results

* `RibbonSkein.OtherBridge.SliceTarget.nonempty_turnPlan`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph SlicedTangle)
open Canon.Skein (RibbonPicture RibbonPoint SpacePicture columnBox coord)
open SliceIndex

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The coordinates of a point over the horizontal coordinate. -/
theorem turnPath_apply (H Z : ℝ → ℝ) (t : ℝ) :
    turnPath H Z t 0 = t ∧ turnPath H Z t 1 = H t := by
  simp [turnPath_eq]

/-- The heights of the strands of a slice that turns towards the face `f`, those of the middle ones
beginning at the values `u`. -/
def armRange {x : SlicedTangle.Slice κ Coupon} (a b f : ℝ) (u : Fin 2 → ℝ)
    (i : SliceIndex x 2) : Set ℝ :=
  Icc (bound a (fun j => min (u j) f) i) (bound b (fun j => max (u j) f) i)

/-- The height on the two arms at the horizontal distance `t` from the turning point. -/
def armHeight (H : ℝ → ℝ) (x₀ t : ℝ) (j : Fin 2) : ℝ :=
  H (x₀ + armSign j * t)

variable (φ : EuclideanSpace ℝ (Fin 3) → M) (T : ClosedEmbeddedRibbonGraph κ Coupon I M)
  (x : SlicedTangle.Slice κ Coupon) (a b η : ℝ) (Q : SpacePicture κ Coupon)

/-- The choices for moving a slice with a turning point onto its target. -/
structure TurnPlan where
  /-- The direction from the turning point to the face. -/
  σ : ℝ
  /-- The face. -/
  f : ℝ
  /-- The turning value in the graph. -/
  m : ℝ
  /-- The turning value in the target. -/
  m' : ℝ
  /-- The ends of the middle strands. -/
  e : Fin 2 → TangleEnd κ
  /-- The curves of the graph. -/
  γ : SliceIndex x 2 → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The curves of the target. -/
  δ : SliceIndex x 2 → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The change of height outside the band at the turning value. -/
  g : ℝ → ℝ
  /-- The changes of height of the graphs on the arms. -/
  g₀ : Fin 2 → ℝ → ℝ
  /-- The maps of the heights of the arms. -/
  G₀ : Fin 2 → ℝ → ℝ
  /-- The half width of the band at the turning value. -/
  bandWidth : ℝ
  /-- The reach of the graphs over the horizontal coordinate. -/
  reach : ℝ
  /-- The turning point of the graph. -/
  x₀ : ℝ
  /-- The turning point of the target. -/
  xs : ℝ
  /-- The height over the horizontal coordinate in the graph. -/
  Hp : ℝ → ℝ
  /-- The depth over the horizontal coordinate in the graph. -/
  Zp : ℝ → ℝ
  /-- The height over the horizontal coordinate in the target. -/
  Hq : ℝ → ℝ
  /-- The depth over the horizontal coordinate in the target. -/
  Zq : ℝ → ℝ
  /-- The cut-off at the faces. -/
  ψ : ℝ → ℝ
  /-- The graphs of the strands in the graph. -/
  P : SliceIndex x 2 → ℝ → EuclideanSpace ℝ (Fin 3)
  /-- The graphs of the strands in the target. -/
  R : SliceIndex x 2 → ℝ → EuclideanSpace ℝ (Fin 3)
  target : SliceTarget φ T x a b η Q
  face : σ = 1 ∧ f = b ∨ σ = -1 ∧ f = a
  width_pos : 0 < bandWidth
  below : a + η < m - bandWidth ∧ a + η < m'
  above : m + bandWidth < b - η ∧ m' < b - η
  curves : IsSliceCurves (slabPicture φ T a b) x a b (fun _ => min m f) (fun _ => max m f) e γ
  ordered : ∀ y ∈ uIcc m f, y ≠ m → γ (midIndex 0) y 0 < γ (midIndex 1) y 0
  no_coupons : (slabPicture φ T a b).coupons = ∅
  curves' : IsSliceCurves Q x a b (fun _ => min m' f) (fun _ => max m' f) e δ
  meet' : δ (midIndex 0) m' = δ (midIndex 1) m'
  ordered' : ∀ y ∈ uIcc m' f, y ≠ m' → δ (midIndex 0) y 0 < δ (midIndex 1) y 0
  no_coupons' : Q.coupons = ∅
  low : EqOn g id (Iic (a + η))
  high : EqOn g id (Ici (b - η))
  maps : IsStrandMap a b f m m' bandWidth g (strandMaps (x := x) g G₀)
  smooth_change : ContDiff ℝ ∞ g ∧ ∀ t, 0 < deriv g t
  smooth_arm : ∀ j, ContDiff ℝ ∞ (g₀ j) ∧ ∀ t, 0 < deriv (g₀ j) t
  arm_far : ∀ j u, bandWidth ≤ σ * (u - m) → g₀ j u = g u
  arm_eq : ∀ j u, σ * armHeight Hp x₀ (reach / 8) j ≤ σ * u → G₀ j u = g₀ j u
  turn : IsTurn (fun j => γ (midIndex j)) σ m x₀ reach Hp Zp
  turn' : IsTurn (fun j => δ (midIndex j)) σ m' xs reach Hq Zq
  tangent : ∀ d ∈ (slabPicture φ T a b).ribbons, ∀ t ∈ Icc (x₀ - reach) (x₀ + reach),
    d.framed.proj = turnPath Hp Zp t →
      ∃ r : ℝ, r ≠ 0 ∧ (d.direction.2 : EuclideanSpace ℝ (Fin 3)) = r •
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          deriv Hp t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          deriv Zp t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  tangent' : ∀ d ∈ Q.ribbons, ∀ t ∈ Icc (xs - reach) (xs + reach),
    d.framed.proj = turnPath Hq Zq t →
      ∃ r : ℝ, r ≠ 0 ∧ (d.direction.2 : EuclideanSpace ℝ (Fin 3)) = r •
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          deriv Hq t • EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
          deriv Zq t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
  zone : ∀ j, ∀ t ∈ Icc 0 reach, armHeight Hp x₀ t j ∈ uIcc m f ∧
    |armHeight Hp x₀ t j - m| < bandWidth ∧ G₀ j (armHeight Hp x₀ t j) = armHeight Hq xs t j
  apart : ∀ {i j : SliceIndex x 2} {u v : ℝ}, u ∈ turnRange a b f m i →
    v ∈ turnRange a b f m j → γ i u ≠ γ j v → ∃ l : Fin 3, 0 < (γ i u l - γ j v l) *
      (δ i (strandMaps g G₀ i u) l - δ j (strandMaps g G₀ j v) l)
  cutoff : ContDiff ℝ ∞ ψ ∧ (∀ u ∈ Icc (a + η) (b - η), ψ u = 1) ∧
    (∀ u, u ≤ a + η / 2 → ψ u = 0) ∧ ∀ u, b - η / 2 ≤ u → ψ u = 0
  graphs : ∀ i, IsGraphPair φ T a b Q (γ i) (δ i) (strandMaps g g₀ i)
    (bound a (fun j => min (armHeight Hp x₀ (reach / 8) j) f) i)
    (bound b (fun j => max (armHeight Hp x₀ (reach / 8) j) f) i) (P i) (R i)

variable {φ T x a b η Q}

omit [FiniteDimensional ℝ E] in
/-- The turn stays one on a shorter reach. -/
theorem IsTurn.mono {γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)} {σ m x₀ ε ε' : ℝ} {Hp Zp : ℝ → ℝ}
    (h : IsTurn γ σ m x₀ ε Hp Zp) (hε : 0 < ε') (hle : ε' ≤ ε) :
    IsTurn γ σ m x₀ ε' Hp Zp where
  smooth_height := h.smooth_height
  smooth_depth := h.smooth_depth
  pos := hε
  height_top := h.height_top
  slope t ht := h.slope t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  graph j t ht := h.graph j t ⟨ht.1, ht.2.trans hle⟩

omit [FiniteDimensional ℝ E] in
/-- The heights of a strand of a slice with a turning point lie in the slab. -/
theorem mem_slab_of_mem_turnRange {σ f m u : ℝ} {i : SliceIndex x 2}
    (hσ : σ = 1 ∧ f = b ∨ σ = -1 ∧ f = a) (hm : m ∈ Icc a b) (hu : u ∈ turnRange a b f m i) :
    u ∈ Icc a b := by
  rcases i with i | j | i
  · exact hu
  · rcases hσ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact uIcc_subset_Icc hm ⟨hm.1.trans hm.2, le_rfl⟩ hu
    · exact uIcc_subset_Icc hm ⟨le_rfl, hm.1.trans hm.2⟩ hu
  · exact hu

omit [FiniteDimensional ℝ E] in
/-- An end of the heights of a strand is a face or, for a middle strand, the turning value. -/
theorem bound_eq_or {σ f m y : ℝ} {i : SliceIndex x 2} (hσ : σ = 1 ∧ f = b ∨ σ = -1 ∧ f = a)
    (hy : y = bound a (fun _ => min m f) i ∨ y = bound b (fun _ => max m f) i) :
    (∃ j, i = midIndex j ∧ y = m) ∨ y = a ∨ y = b := by
  rcases i with i | j | i
  · exact Or.inr hy
  · have hy' : y = m ∨ y = f := by
      rcases hy with hy | hy
      · exact (min_choice m f).imp hy.trans hy.trans
      · exact (max_choice m f).imp hy.trans hy.trans
    refine hy'.imp (fun h => ⟨j, rfl, h⟩) fun h => ?_
    rcases hσ with ⟨-, rfl⟩ | ⟨-, rfl⟩
    exacts [Or.inr h, Or.inl h]
  · exact Or.inr hy

/-- **Plans exist.** A straight slice that turns towards a face and a target that turns towards it
have a plan of a move. -/
theorem SliceTarget.nonempty_turnPlan [T2Space M] (S : SliceTarget φ T x a b η Q)
    {σ f m m' : ℝ} {e : Fin 2 → TangleEnd κ} {γ δ : SliceIndex x 2 → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : σ = 1 ∧ f = b ∨ σ = -1 ∧ f = a) (hm : m ∈ Ioo a b) (hm' : m' ∈ Ioo a b)
    (hγ : IsSliceCurves (slabPicture φ T a b) x a b (fun _ => min m f) (fun _ => max m f) e γ)
    (hmeet : γ (midIndex 0) m = γ (midIndex 1) m)
    (hlt : ∀ y ∈ uIcc m f, y ≠ m → γ (midIndex 0) y 0 < γ (midIndex 1) y 0)
    (hC : (slabPicture φ T a b).coupons = ∅)
    (hδ : IsSliceCurves Q x a b (fun _ => min m' f) (fun _ => max m' f) e δ)
    (hmeet' : δ (midIndex 0) m' = δ (midIndex 1) m')
    (hlt' : ∀ y ∈ uIcc m' f, y ≠ m' → δ (midIndex 0) y 0 < δ (midIndex 1) y 0)
    (hC' : Q.coupons = ∅) :
    ∃ η₁, Nonempty (TurnPlan φ T x a b η₁ Q) := by
  classical
  obtain ⟨g, η₀, -, hg, hg', hη₀, -, hgl₀, hgr₀, -, hgm, -⟩ :=
    exists_height hm.1 le_rfl hm.2 hm'.1 le_rfl hm'.2 (iff_of_true rfl rfl)
  obtain ⟨η₁, hη₁, hle, hle₀, hma, hmb, hma', hmb'⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ η ∧ t ≤ η₀ ∧
      a + t < m ∧ m < b - t ∧ a + t < m' ∧ m' < b - t :=
    (eventually_mem_nhdsWithin.and
      (((eventually_le_nhds S.eta_pos).filter_mono nhdsWithin_le_nhds).and
      (((eventually_le_nhds hη₀).filter_mono nhdsWithin_le_nhds).and
      ((eventually_lt_at_zero (f := fun t => a + t) (g := fun _ => m) (by fun_prop) (by fun_prop)
        (by simpa using hm.1)).and
      ((eventually_lt_at_zero (f := fun _ => m) (g := fun t => b - t) (by fun_prop) (by fun_prop)
        (by simpa using hm.2)).and
      ((eventually_lt_at_zero (f := fun t => a + t) (g := fun _ => m') (by fun_prop) (by fun_prop)
        (by simpa using hm'.1)).and
      (eventually_lt_at_zero (f := fun _ => m') (g := fun t => b - t) (by fun_prop) (by fun_prop)
        (by simpa using hm'.2)))))))).exists
  have hgl : EqOn g id (Iic (a + η₁)) := fun t ht =>
    hgl₀ (show t ≤ a + η₀ by linarith [mem_Iic.1 ht])
  have hgr : EqOn g id (Ici (b - η₁)) := fun t ht =>
    hgr₀ (show b - η₀ ≤ t by linarith [mem_Ici.1 ht])
  -- the turning points
  have hγW : IsSliceCurves ((flatten (spacePicture φ T)).restrict (columnBox a b)) x a b
      (fun _ => min m f) (fun _ => max m f) e γ := by
    rw [← slabPicture_eq_restrict]; exact hγ
  obtain ⟨x₀, ε, Hp, Zp, hP, -, hPdir⟩ := hγW.exists_isTurn S.arcs_graph
    (fun z hz => by
      rw [← slabPicture_eq_restrict] at hz
      exact (fun h => ⟨h.1, h.2.1⟩) (S.shown.inside z (Or.inl hz)))
    hσ hm hmeet hlt
  have hδW : IsSliceCurves (Q.restrict (columnBox a b)) x a b
      (fun _ => min m' f) (fun _ => max m' f) e δ := by
    rw [S.restrict_target]; exact hδ
  obtain ⟨xs, ε', Hq, Zq, hQ, -, hQdir⟩ := hδW.exists_isTurn S.arcs
    (fun z hz => by
      rw [S.restrict_target] at hz
      exact (fun h => ⟨h.1, h.2.1⟩) (S.inside z (Or.inl hz)))
    hσ hm' hmeet' hlt'
  rw [S.restrict_target] at hQdir
  rw [← slabPicture_eq_restrict] at hPdir
  obtain ⟨r, hr, hbandP⟩ := hγ.exists_band m
  obtain ⟨r', hr', hbandQ⟩ := hδ.exists_band m'
  obtain ⟨ηb, ε₁, g₀, G₀, hε₁, hεP, hεQ, ⟨hηb, hηr, hηa, hηb'⟩, hwr, hG, hparP, hparQ, hg₀,
      hzone⟩ :=
    exists_turn_maps x hσ hη₁ ⟨hma, hmb⟩ hP hQ hg hg' hgl hgr hgm hr hr'
  have hmI : m ∈ Icc a b := Ioo_subset_Icc_self hm
  have hm'I : m' ∈ Icc a b := Ioo_subset_Icc_self hm'
  have harm : ∀ {γ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)} {m x₀ ε : ℝ} {Hp Zp : ℝ → ℝ},
      IsTurn γ σ m x₀ ε Hp Zp → ∀ (j : Fin 2) (u : ℝ),
      (∃ t ∈ Icc 0 ε, Hp (x₀ + armSign j * t) = u) →
      0 ≤ armSign j * (γ j u 0 - x₀) ∧ (γ j u 0 = x₀ → u = m) := by
    rintro γ m x₀ ε Hp Zp hT j _ ⟨t, ht, rfl⟩
    rw [hT.graph j t ht, (turnPath_apply _ _ _).1]
    refine ⟨by fin_cases j <;> simp [armSign, ht.1], fun h => ?_⟩
    obtain rfl : t = 0 := by fin_cases j <;> simpa [armSign] using h
    simp [hT.height_top]
  -- the graphs over the heights
  have hσf : σ * m < σ * f := by
    rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith [hm.1, hm.2]
  set uE := armHeight Hp x₀ (ε₁ / 8)
  have hI8 : ε₁ / 8 ∈ Icc 0 ε := ⟨by linarith, by linarith⟩
  have hord : ∀ j, σ * m < σ * uE j ∧ σ * uE j < σ * f := fun j => by
    have h1 := hP.strictMonoOn j (left_mem_Icc.2 hP.pos.le) hI8 (by linarith)
    simp only [mul_zero, add_zero, hP.height_top] at h1
    refine ⟨h1, ?_⟩
    obtain ⟨h2, h3⟩ := abs_lt.1 (hzone j (ε₁ / 8) ⟨by linarith, by linarith⟩).2.1
    simp only [uE, armHeight]
    rcases hσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
  set gs : SliceIndex x 2 → ℝ → ℝ := strandMaps g g₀
  have hgs : ∀ i, Continuous (gs i) ∧ StrictMono (gs i) := by
    rintro (i | j | i)
    exacts [⟨hg.continuous, hG.strictMono⟩,
      ⟨(hg₀ j).1.continuous, strictMono_of_deriv_pos (hg₀ j).2.1⟩, ⟨hg.continuous, hG.strictMono⟩]
  have hmidE : ∀ j u, u ∈ armRange (x := x) a b f uE (midIndex j) ↔
      σ * uE j ≤ σ * u ∧ σ * u ≤ σ * f := fun j u =>
    mem_uIcc_iff_of_sign (hσ.imp And.left And.left) (hord j).2
  have hEsub : ∀ i : SliceIndex x 2, armRange a b f uE i ⊆ turnRange a b f m i := by
    rintro (i | j | i) u hu
    · exact hu
    · obtain ⟨h1, h2⟩ := (hmidE j u).1 hu
      exact (mem_uIcc_iff_of_sign (hσ.imp And.left And.left) hσf).2 ⟨(hord j).1.le.trans h1, h2⟩
    · exact hu
  have hEG : ∀ i : SliceIndex x 2, ∀ u ∈ armRange a b f uE i, strandMaps g G₀ i u = gs i u := by
    rintro (i | j | i) u hu
    exacts [rfl, (hg₀ j).2.2.2 u ((hmidE j u).1 hu).1, rfl]
  have hEm : ∀ j, ∀ u ∈ armRange (x := x) a b f uE (midIndex j), u ≠ m := fun j u hu h => by
    have := ((hmidE j u).1 hu).1
    rw [h] at this
    linarith [(hord j).1]
  have hgraph : ∀ i : SliceIndex x 2, ∃ P R, IsGraphPair φ T a b Q (γ i) (δ i) (gs i)
      (bound a (fun j => min (uE j) f) i) (bound b (fun j => max (uE j) f) i) P R := by
    intro i
    have hltE : bound a (fun j => min (uE j) f) i < bound b (fun j => max (uE j) f) i := by
      rcases i with i | j | i
      · exact hm.1.trans hm.2
      · exact min_lt_max.2 fun h => (hord j).2.ne (congrArg (σ * ·) h)
      · exact hm.1.trans hm.2
    have hl := hEsub i (left_mem_Icc.2 hltE.le)
    have hh := hEsub i (right_mem_Icc.2 hltE.le)
    refine S.exists_graphPair hγ hδ i hltE hl.1 hh.2 ((hgs i).2 hltE)
      (hEG i _ (left_mem_Icc.2 hltE.le) ▸ (hG.mapsTo i hl).1)
      (hEG i _ (right_mem_Icc.2 hltE.le) ▸ (hG.mapsTo i hh).2)
      (fun y hy hy' d hd he => ?_) fun y hy hy' d hd he => ?_
    · refine S.coord_ne_zero_of_face (Or.inl hd) ?_
      rw [show d.framed.proj 1 = y from he ▸ hγ.height i y (hEsub i hy)]
      refine (bound_eq_or hσ hy').resolve_left ?_
      rintro ⟨j, rfl, rfl⟩
      exact hEm j y hy rfl
    · obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hltE.le (hgs i).1.continuousOn hy
      rw [← hEG i u hu] at hue
      have hu' := hEsub i hu
      refine S.coord_ne_zero_of_face (Or.inr hd) ?_
      rw [show d.framed.proj 1 = y from he ▸ hδ.height i y (hue ▸ hG.mapsTo i hu')]
      refine (bound_eq_or hσ hy').resolve_left ?_
      rintro ⟨j, rfl, rfl⟩
      exact hEm j u hu ((hG.strictMonoOn (midIndex j)).injOn hu' left_mem_uIcc
        (hue.trans (hG.top j).symm))
  choose P R hPR using hgraph
  obtain ⟨ψ, hψ⟩ := exists_slab_cutoff a b hη₁
  exact ⟨η₁, ⟨
    { σ := σ, f := f, m := m, m' := m', e := e, γ := γ, δ := δ, g := g, g₀ := g₀, G₀ := G₀,
      bandWidth := ηb, reach := ε₁, x₀ := x₀, xs := xs, Hp := Hp, Zp := Zp, Hq := Hq, Zq := Zq,
      ψ := ψ, P := P, R := R
      target := S.mono hη₁ hle
      face := hσ
      width_pos := hηb
      below := ⟨hηa, hma'⟩
      above := ⟨hηb', hmb'⟩
      curves := hγ
      ordered := hlt
      no_coupons := hC
      curves' := hδ
      meet' := hmeet'
      ordered' := hlt'
      no_coupons' := hC'
      low := hgl
      high := hgr
      maps := hG
      smooth_change := ⟨hg, hg'⟩
      smooth_arm := fun j => ⟨(hg₀ j).1, (hg₀ j).2.1⟩
      arm_far := fun j => (hg₀ j).2.2.1
      arm_eq := fun j => (hg₀ j).2.2.2
      turn := hP.mono hε₁ hεP
      turn' := hQ.mono hε₁ hεQ
      tangent := fun d hd t ht => hPdir d hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      tangent' := fun d hd t ht => hQdir d hd t ⟨by linarith [ht.1], by linarith [ht.2]⟩
      zone := hzone
      apart := fun hu hv hne => hG.exists_apart hmI hγ hδ hmeet hlt hlt'
        (fun i j hB u hu v hv h1 h2 => hbandP i j hB (mem_turnRange hmI i) (mem_turnRange hmI j)
          u hu v hv (h1.le.trans hηr) (h2.le.trans hηr))
        (fun i j hB u hu v hv h1 h2 => hbandQ i j hB (mem_turnRange hm'I i) (mem_turnRange hm'I j)
          u hu v hv (hwr u h1) (hwr v h2))
        (fun j u hu hn => harm hP j u (hparP j u hu hn))
        (fun j u hu hn => harm hQ j u (hparQ j u hu hn)) hu hv hne
      cutoff := hψ
      graphs := hPR }⟩⟩

end RibbonSkein.OtherBridge
