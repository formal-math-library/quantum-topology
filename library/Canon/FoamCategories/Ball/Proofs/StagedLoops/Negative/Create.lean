/-
The move that makes or removes a fold.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Bigon
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.SmallDisc
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.States

/-!
# Making and removing a fold

At a fold the bent difference has a double zero, and a small bump there has no zero below it and
two above.  So in a small disc about the point of the fold the two standing runs are the arcs of a
second move, while the moving run and all else stay outside.

## Main results

* `FloerLinks.Sweep.IsBendFrame.exists_create`: **the arcs of a fold.**
-/

noncomputable section

open Knot Set Filter Metric
open Diagram (PlaneDiagram vertProj)
open Diagram.PlaneDiagram (onArc_of_mem inArc_of_mem)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

open MoveStep (IsMoveArcs OnArcs InArcs)

/-- The plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

variable {n : ℕ} {d φ : ℝ → ℝ} {f e b w δ : ℝ} {g : ℝ → Fin 5 → ℝ}

/-- The shadow from the box point. -/
private theorem vertProj_eq_boxPoint (T : Plane ≃L[ℝ] ℝ × ℝ) (o : Plane)
    (p : EuclideanSpace ℝ (Fin 3)) : vertProj p = o + T.symm (crossCoord T o p) := by
  simp [crossCoord]

/-- Points of one shadow and one height are one. -/
private theorem eq_of_vertProj {p q : EuclideanSpace ℝ (Fin 3)} (h : vertProj p = vertProj q)
    (h₂ : p 2 = q 2) : p = q := by
  have h₀ := congrArg (fun v : Plane => v 0) h
  have h₁ := congrArg (fun v : Plane => v 1) h
  simp [vertProj] at h₀ h₁
  ext k
  fin_cases k
  exacts [h₀, h₁, h₂]

/-- Where the bump is not seen, the positions of a fold are the double zero. -/
private theorem bentGap_flat (hside : (f = -1 ∧ e = -3 / 2 ∧ g = fun b => ![1, 0, -2, b, 0]) ∨
    (f = 1 ∧ e = -7 / 2 ∧ g = fun b => ![1, 0, 2, 0, -b])) (hb : |b| ≤ 11) {x : ℝ}
    (hx : b = 0 ∨ φ (-f * x) = 0) : bentGap d φ (g b) x = bentGap d 0 (g 0) x := by
  obtain ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ := hside <;> rcases hx with rfl | hx <;>
    (simp at *) <;>
    simp [bentGap, rawGap, saturate_of_abs_le, *]

/-- **Near a fold** the bent difference is the bent cubic, turned to it. -/
private theorem bentGap_eq_bentCubic
    (hside : (f = -1 ∧ e = -3 / 2 ∧ g = fun b => ![1, 0, -2, b, 0]) ∨
      (f = 1 ∧ e = -7 / 2 ∧ g = fun b => ![1, 0, 2, 0, -b])) (hb : |b| ≤ 11) {x : ℝ}
    (hx : |x| ≤ 6) : bentGap d φ (g b) x = -f * bentCubic φ (-2) b (-f * x) := by
  obtain ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ := hside
  · rw [bentGap_of_abs_le d φ (fun i => by fin_cases i <;> norm_num [hb]) hx]
    simp [rawGap, bentCubic, foldCubic]
  · rw [bentGap_of_abs_le d φ (fun i => by fin_cases i <;> norm_num [hb]) hx]
    simp [rawGap, bentCubic, foldCubic]
    ring

/-- Below zero the bumped fold has no zero near it, above it has two. -/
private theorem zeros_of_fold
    (hside : (f = -1 ∧ e = -3 / 2 ∧ g = fun b => ![1, 0, -2, b, 0]) ∨
      (f = 1 ∧ e = -7 / 2 ∧ g = fun b => ![1, 0, 2, 0, -b])) (hφ : IsFoldBump φ w δ)
    (hw : w ≤ 1 / 8) (hb : |b| ≤ δ) :
    (b < 0 → ∀ x, |x - f| < 1 / 2 → bentGap d φ (g b) x ≠ 0) ∧
      (0 < b → ∃ x₁ x₂, x₁ ≠ x₂ ∧
        ∀ x, |x - f| < 1 / 2 ∧ bentGap d φ (g b) x = 0 ↔ x = x₁ ∨ x = x₂) := by
  have hf : f = 1 ∨ f = -1 := hside.elim (fun h => .inr h.1) fun h => .inl h.1
  have hb11 : |b| ≤ 11 := hb.trans (hφ.height_le.trans (by norm_num))
  have hb' : b ∈ Icc (-(2 * δ)) (2 * δ) :=
    ⟨by linarith [(abs_le.1 hb).1, hφ.height_pos], by linarith [(abs_le.1 hb).2, hφ.height_pos]⟩
  have hmem : ∀ x, |x - f| < 1 / 2 ↔ -f * x ∈ Ioo (-3 / 2 : ℝ) (-1 / 2) := fun x => by
    rw [abs_lt, mem_Ioo]
    rcases hf with rfl | rfl <;> constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  have hzero : ∀ x, |x - f| < 1 / 2 →
      (bentGap d φ (g b) x = 0 ↔ bentCubic φ (-2) b (-f * x) = 0) := fun x hx => by
    obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
    rw [bentGap_eq_bentCubic hside hb11 (abs_le.2
      (by rcases hf with rfl | rfl <;> constructor <;> linarith))]
    rcases hf with rfl | rfl <;> simp
  refine ⟨fun hneg x hx => ?_, fun hpos => ?_⟩
  · rw [Ne, hzero x hx]
    have := hφ.le_apply_left (c := -2) hb' (show -f * x ≤ 1 by linarith [((hmem x).1 hx).2])
    exact (this.trans_lt (by linarith)).ne
  have hcont : Continuous (bentCubic φ (-2) b) :=
    continuous_iff_continuousAt.2 fun x => (hφ.hasDerivAt (-2) b x).continuousAt
  have hend : ∀ y, y = -3 / 2 ∨ y = -1 / 2 → bentCubic φ (-2) b y < 0 := fun y hy => by
    have hz : φ y = 0 := hφ.zero y (by
      rcases hy with rfl | rfl <;> norm_num <;> linarith)
    rw [bentCubic, hz, foldCubic]
    rcases hy with rfl | rfl <;> norm_num
  have htop : 0 < bentCubic φ (-2) b (-1) := by rw [hφ.apply_left]; linarith
  obtain ⟨y₁, hy₁, e₁⟩ := intermediate_value_Ioo (show (-3 / 2 : ℝ) ≤ -1 by norm_num)
    hcont.continuousOn ⟨hend _ (.inl rfl), htop⟩
  obtain ⟨y₂, hy₂, e₂⟩ := intermediate_value_Ioo' (show (-1 : ℝ) ≤ -1 / 2 by norm_num)
    hcont.continuousOn ⟨hend _ (.inr rfl), htop⟩
  have hinv : ∀ x y : ℝ, -f * x = y ↔ x = -f * y := fun x y => by
    rcases hf with rfl | rfl <;> constructor <;> intro h <;> linarith
  refine ⟨-f * y₁, -f * y₂, fun h => (hy₁.2.trans hy₂.1).ne ?_, fun x => ⟨?_, ?_⟩⟩
  · rcases hf with rfl | rfl <;> linarith
  · rintro ⟨hx, h0⟩
    rw [hzero x hx] at h0
    obtain ⟨hy, hy'⟩ := (hmem x).1 hx
    rw [← hinv, ← hinv]
    rcases le_total (-f * x) (-1) with hle | hle
    · exact .inl ((hφ.strictMonoOn_left hb').injOn hle hy₁.2.le (h0.trans e₁.symm))
    · exact .inr ((hφ.strictAntiOn_middle hb').injOn ⟨hle, by linarith⟩
        ⟨hy₂.1.le, by linarith [hy₂.2]⟩ (h0.trans e₂.symm))
  · intro hx
    rw [← hinv, ← hinv] at hx
    have hxI : |x - f| < 1 / 2 := (hmem x).2 (by
      rcases hx with hx | hx <;> rw [hx] <;>
        constructor <;> linarith [hy₁.1, hy₁.2, hy₂.1, hy₂.2])
    refine ⟨hxI, (hzero x hxI).2 ?_⟩
    rcases hx with hx | hx <;> rw [hx] <;> assumption

namespace IsBendFrame

variable {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} {pos : Fin 3 → ℝ → ℝ}
  {β ψ₀ : ℝ → ℝ} {Y s : ℝ} (h : IsBendFrame I lo hi pos β d ψ₀ Y s)
  {ctr : Plane} {R : ℝ} {T : Plane ≃L[ℝ] ℝ × ℝ} {o : Plane}
  {Q₀ : (Fin 5 → ℝ) × ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {φ₀ χ₀ : ℝ → ℝ}
  (h₀ : IsBentFamily Q₀ I lo hi pos ctr R T o β d ψ₀ φ₀ χ₀ s)

include h h₀

/-- **The arcs of a fold**: the bump makes or removes two crossings of the standing runs in a
small disc about the fold, and changes nothing outside it. -/
theorem exists_create {f e : ℝ} {g : ℝ → Fin 5 → ℝ}
    (hside : (f = -1 ∧ e = -3 / 2 ∧ g = fun b => ![1, 0, -2, b, 0]) ∨
      (f = 1 ∧ e = -7 / 2 ∧ g = fun b => ![1, 0, 2, 0, -b])) :
    ∃ η > 0, ∀ {φ : ℝ → ℝ} {w δ : ℝ}, IsFoldBump φ w δ → w ≤ η → δ ≤ η →
      ∀ {χ : ℝ → ℝ} {Q : (Fin 5 → ℝ) × ℝ × ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n},
      IsBentFamily Q I lo hi pos ctr R T o β d ψ₀ φ χ s →
      ∃ (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ), 0 < r ∧ closedBall c r ⊆ ball ctr R ∧
        (∀ z ∈ closedBall c r, |(T (z - o)).1 - f| < 1 / 2) ∧
        (∀ x ∈ Icc (-6 : ℝ) 6, x ≠ -(2 * f) → bentGap d φ (g δ) x = 0 →
          o + T.symm (x, β x) ∈ ball c r) ∧
        ∀ b₀ b₁, (b₀ = -δ ∧ b₁ = δ) ∨ (b₀ = δ ∧ b₁ = -δ) →
          (∀ b ∈ uIcc b₀ b₁, ∀ l θ, (vertProj (Q (g b, e, 0) l θ) ∉ closedBall c r ∨
              vertProj (Q (g b₀, e, 0) l θ) ∉ closedBall c r) →
            Q (g b, e, 0) l θ = Q (g b₀, e, 0) l θ) ∧
          ∀ P : Fin 2 → PlaneDiagram n, (P 0).IsProjectionOf (Q (g b₀, e, 0)) →
            (P 1).IsProjectionOf (Q (g b₁, e, 0)) →
            ∃ lo' hi', IsMoveArcs P c r ![I 0, I 1] lo' hi' := by
  classical
  have hf : f = 1 ∨ f = -1 := hside.elim (fun h => .inr h.1) fun h => .inl h.1
  have hf1 : |f| = 1 := by rcases hf with rfl | rfl <;> norm_num
  have he : |e| ≤ 11 ∧ 5 / 2 + e ≠ f := by
    rcases hside with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> norm_num [abs_le]
  have hcube : ∀ x, |x| ≤ 6 → bentGap d 0 (g 0) x = (x - f) ^ 2 * (x + 2 * f) := fun x hx => by
    rw [bentGap_eq_bentCubic hside (by norm_num) hx]
    rcases hf with rfl | rfl <;> simp [bentCubic, foldCubic] <;> ring
  -- the curves at the double zero
  set Γ : Fin 3 → ℝ → Plane := fun q x =>
    o + T.symm (x, β x + if q = 0 then bentGap d 0 (g 0) x else 0)
  set c := o + T.symm (f, β f)
  have hfzero : bentGap d 0 (g 0) f = 0 := by rw [hcube f (by linarith)]; simp
  have hΓf : ∀ q, Γ q f = c := fun q => by simp [Γ, c, hfzero]
  have hG : ContDiff ℝ ∞ (bentGap d 0 (g 0)) :=
    (contDiff_bentGap h.smooth_gap (contDiff_const (c := (0 : ℝ)))).comp
      (contDiff_const.prodMk contDiff_id)
  have hΓ : ∀ q, ContDiff ℝ ∞ (Γ q) := fun q => by
    refine contDiff_const.add (T.symm.contDiff.comp (contDiff_id.prodMk (h.smooth_base.add ?_)))
    split_ifs
    exacts [hG, contDiff_const]
  have hfst : ∀ q x, (T (Γ q x - o)).1 = x := fun q x => by simp [Γ]
  have hmono : ∀ q, q ≠ 2 → StrictMonoOn (pos q) (Icc (lo q) (hi q)) := fun q hq =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (h.smooth_pos q).continuous.continuousOn
      fun u hu => h.rise q hq u (interior_subset hu)
  have hθ : ∀ q, q ≠ 2 → ∀ x ∈ Icc (-7 : ℝ) 7, ∃ u ∈ Ioo (lo q) (hi q), pos q u = x :=
    fun q hq x hx => by
    obtain ⟨h₁, h₂⟩ := h.cover q hq
    exact intermediate_value_Ioo (h.lt q).le (h.smooth_pos q).continuous.continuousOn
      ⟨h₁.trans_le hx.1, hx.2.trans_lt h₂⟩
  have hf7 : f ∈ Icc (-7 : ℝ) 7 := by rcases hf with rfl | rfl <;> norm_num
  have hsub : ∀ q, q ≠ 2 → ∃ θ ∈ Ioo (lo q) (hi q), pos q θ = f ∧ ∃ ρ > 0, ∀ r ∈ Ioo 0 ρ,
      ∃ l u, lo q < l ∧ l < θ ∧ θ < u ∧ u < hi q ∧ ∀ t ∈ Icc (lo q) (hi q),
        (dist (Γ q (pos q t)) c ≤ r ↔ t ∈ Icc l u) ∧
          (dist (Γ q (pos q t)) c < r ↔ t ∈ Ioo l u) := fun q hq => by
    obtain ⟨θ, hθI, hθf⟩ := hθ q hq f hf7
    have hinj : InjOn (Γ q ∘ pos q) (Icc (lo q) (hi q)) := fun u hu v hv e =>
      (hmono q hq).injOn hu hv
        ((hfst q _).symm.trans ((congrArg (fun z => (T (z - o)).1) e).trans (hfst q _)))
    have hd : deriv (Γ q ∘ pos q) θ ≠ 0 := fun h0 => by
      have hγ := (((hΓ q).comp (h.smooth_pos q)).differentiable (by simp) θ).hasDerivAt
      have hp := (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        T.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt θ (hγ.sub_const o))
      rw [h0, map_zero] at hp
      have hpos : HasDerivAt (pos q) 0 θ := hp.congr_of_eventuallyEq
        (Eventually.of_forall fun u => (hfst q (pos q u)).symm)
      exact (h.rise q hq θ (Ioo_subset_Icc_self hθI)).ne' hpos.deriv
    obtain ⟨ρ, hρ, hr⟩ :=
      exists_radius_subarc ((hΓ q).comp (h.smooth_pos q)) hθI hd hinj
    refine ⟨θ, hθI, hθf, ρ, hρ, fun r hr' => ?_⟩
    have := hr r hr'
    simpa [Function.comp_def, hθf, hΓf] using this
  obtain ⟨θA, hθA, hθAf, ρA, hρA, hA⟩ := hsub 0 (by decide)
  obtain ⟨θB, hθB, hθBf, ρB, hρB, hB⟩ := hsub 1 (by decide)
  -- the centre is inside, and the moving run is away from it
  have hin : dist c ctr < R := by
    have hpt : vertProj (Q₀ (g 0, e, 0) (I 1) θB) = c := by
      rw [vertProj_eq_boxPoint T o, ← hΓf 1]
      have hI := Ioo_subset_Icc_self hθB
      simp [Γ, Prod.ext_iff, h₀.abscissa _ 1 (by decide) θB hI, h₀.box.lower _ θB hI, hθBf]
    rw [← hpt, h₀.box.open_iff]
    exact ⟨1, inArc_of_mem hθB⟩
  obtain ⟨r₂, hr₂, hmove⟩ : ∃ r₂ > 0, ∀ u ∈ Icc (lo 2) (hi 2),
      r₂ ≤ dist (o + T.symm (5 / 2 + e * ψ₀ (pos 2 u), pos 2 u)) c := by
    have hc : Continuous fun u => dist (o + T.symm (5 / 2 + e * ψ₀ (pos 2 u), pos 2 u)) c := by
      have := h.smooth_band.continuous
      have := (h.smooth_pos 2).continuous
      fun_prop
    obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (h.lt 2).le)
      hc.continuousOn
    refine ⟨_, dist_pos.2 fun e' => ?_, fun v hv => hmin hv⟩
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 (T.symm.injective (add_left_cancel e'))
    have hY := (h.bound 0 (fun _ => by simp) 0 f
      ⟨by linarith [hf7.1], by linarith [hf7.2]⟩).1
    simp only at e₁ e₂
    rw [e₂, h.band_one _ hY, mul_one] at e₁
    exact he.2 e₁
  obtain ⟨r₃, hr₃, hnear⟩ : ∃ r₃ > 0, ∀ z, dist z c < r₃ → |(T (z - o)).1 - f| < 1 / 2 := by
    have hc : Continuous fun z => |(T (z - o)).1 - f| := by fun_prop
    obtain ⟨r₃, hr₃, hb⟩ := Metric.eventually_nhds_iff.1
      ((hc.tendsto c).eventually_lt_const (show |(T (c - o)).1 - f| < 1 / 2 by simp [c]))
    exact ⟨r₃, hr₃, fun z hz => hb hz⟩
  set r := min (min ρA ρB) (min (min r₂ r₃) (R - dist c ctr)) / 2
  have hm : 0 < min (min ρA ρB) (min (min r₂ r₃) (R - dist c ctr)) :=
    lt_min (lt_min hρA hρB) (lt_min (lt_min hr₂ hr₃) (by linarith))
  have hr : 0 < r := half_pos hm
  have hrlt : r < ρA ∧ r < ρB ∧ r < r₂ ∧ r < r₃ ∧ r < R - dist c ctr := by
    have hlt : r < min (min ρA ρB) (min (min r₂ r₃) (R - dist c ctr)) := half_lt_self hm
    simp only [lt_min_iff] at hlt
    exact ⟨hlt.1.1, hlt.1.2, hlt.2.1.1, hlt.2.1.2, hlt.2.2⟩
  obtain ⟨lA, uA, hlA, hlA', huA', huA, hsA⟩ := hA r ⟨hr, hrlt.1⟩
  obtain ⟨lB, uB, hlB, hlB', huB', huB, hsB⟩ := hB r ⟨hr, hrlt.2.1⟩
  -- the bumped zone is well inside
  set C := ‖T.symm (0, 1)‖ + 1
  obtain ⟨η, hη, hη', hηC, hηΓ⟩ : ∃ η > 0, η ≤ 1 / 8 ∧ η * C ≤ r / 2 ∧
      ∀ q, ∀ x, |x - f| ≤ 2 * η → dist (Γ q x) c < r / 2 := by
    have hev : ∀ᶠ x in 𝓝 f, ∀ q, dist (Γ q x) c < r / 2 := eventually_all.2 fun q =>
      (((hΓ q).continuous.dist continuous_const).tendsto f).eventually_lt_const
        (by simp [hΓf, hr])
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨min (ε / 4) (min (1 / 8) (r / 2 / C)), by positivity,
      (min_le_right _ _).trans (min_le_left _ _),
      (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _)),
      fun q x hx => hball ?_ q⟩
    rw [Real.dist_eq]
    linarith [min_le_left (ε / 4) (min (1 / 8) (r / 2 / C))]
  refine ⟨η, hη, fun {φ w δ} hφ hw hδ {χ Q} hQ => ?_⟩
  have hδ11 : ∀ {b : ℝ}, |b| ≤ δ → |b| ≤ 11 := fun hb => by linarith
  set G : ℝ → ℝ → ℝ := fun b => bentGap d φ (g b)
  have hflat : ∀ {b x : ℝ}, |b| ≤ δ → 2 * w ≤ |x - f| → G b x = bentGap d 0 (g 0) x :=
    fun {b x} hb hx => bentGap_flat hside (hδ11 hb) (.inr (hφ.zero _ (hx.trans_eq (by
      rcases hf with rfl | rfl
      · rw [← abs_neg]; ring_nf
      · ring_nf))))
  -- the shadows of the runs
  set Γ' : ℝ → Fin 3 → ℝ → Plane := fun b q x =>
    o + T.symm (x, β x + if q = 0 then G b x else 0)
  have hshadow : ∀ b q, q ≠ 2 → ∀ u ∈ Icc (lo q) (hi q),
      vertProj (Q (g b, e, 0) (I q) u) = Γ' b q (pos q u) := fun b q hq u hu => by
    have hx := hQ.abscissa (g b, e, 0) q hq u hu
    rw [vertProj_eq_boxPoint T o]
    simp only [Γ']
    congr 2
    refine Prod.ext hx ?_
    obtain rfl | rfl : q = 0 ∨ q = 1 := by revert hq; fin_cases q <;> decide
    · rw [hQ.box.upper (g b, e, 0) u hu, hx]
      simp [G]
    · rw [hQ.box.lower (g b, e, 0) u hu, hx]
      simp
  have hthird : ∀ b, ∀ u ∈ Icc (lo 2) (hi 2), vertProj (Q (g b, e, 0) (I 2) u) =
      o + T.symm (5 / 2 + e * ψ₀ (pos 2 u), pos 2 u) := fun b u hu => by
    rw [vertProj_eq_boxPoint T o]
    have hy := hQ.ordinate (g b, e, 0) u hu
    congr 2
    refine Prod.ext ?_ hy
    rw [hQ.box.third (g b, e, 0) u hu, hy]
    simp [movingGraph, saturate_of_abs_le he.1, saturate_of_abs_le (t := 0)]
  -- the bumped zone is in the disc, beside it nothing changes
  have hzone : ∀ {b : ℝ}, |b| ≤ δ → ∀ q x,
      (|x - f| < 2 * w → dist (Γ q x) c < r ∧ dist (Γ' b q x) c < r) ∧
        (2 * w ≤ |x - f| → Γ' b q x = Γ q x) := fun {b} hb q x => by
    refine ⟨fun hx => ?_, fun hx => by simp [Γ', Γ, hflat hb hx]⟩
    have hx' := hηΓ q x (by linarith)
    refine ⟨by linarith, (dist_triangle _ (Γ q x) _).trans_lt ?_⟩
    have h6 : |x| ≤ 6 := by
      have := abs_sub_abs_le_abs_sub x f
      linarith
    have hdiff : |G b x - bentGap d 0 (g 0) x| ≤ η := by
      simp only [G]
      rw [bentGap_eq_bentCubic hside (hδ11 hb) h6, bentGap_eq_bentCubic hside (by norm_num) h6,
        ← mul_sub, abs_mul, abs_neg, hf1, one_mul]
      simp only [bentCubic, Pi.zero_apply, mul_zero, add_zero, add_sub_cancel_left, abs_mul]
      obtain ⟨h₁, h₂⟩ := hφ.mem_Icc (-f * x)
      rw [abs_of_nonneg h₁]
      exact (mul_le_of_le_one_right (abs_nonneg b) h₂).trans (hb.trans hδ)
    have hshift : dist (Γ' b q x) (Γ q x) ≤ η * C := by
      have hvec : Γ' b q x - Γ q x =
          (if q = 0 then G b x - bentGap d 0 (g 0) x else 0) • T.symm (0, 1) := by
        simp only [Γ', Γ, ← map_smul, add_sub_add_left_eq_sub, ← map_sub]
        split_ifs <;> simp
      rw [dist_eq_norm, hvec, norm_smul, Real.norm_eq_abs]
      refine mul_le_mul ?_ (by simp [C]) (norm_nonneg _) hη.le
      split_ifs
      · exact hdiff
      · simpa using hη.le
    linarith
  -- the two arcs
  set J : Fin 2 → Fin n := ![I 0, I 1]
  set lo' : Fin 2 → ℝ := ![lA, lB]
  set hi' : Fin 2 → ℝ := ![uA, uB]
  have hcast : ∀ q : Fin 2, q.castSucc ≠ (2 : Fin 3) ∧ J q = I q.castSucc :=
    Fin.forall_fin_two.2 ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩⟩
  have hsub' : ∀ q : Fin 2, lo q.castSucc < lo' q ∧ lo' q < hi' q ∧ hi' q < hi q.castSucc :=
    Fin.forall_fin_two.2 ⟨⟨hlA, hlA'.trans huA', huA⟩, ⟨hlB, hlB'.trans huB', huB⟩⟩
  have hcut : ∀ (q : Fin 2), ∀ t ∈ Icc (lo q.castSucc) (hi q.castSucc),
      (dist (Γ q.castSucc (pos q.castSucc t)) c ≤ r ↔ t ∈ Icc (lo' q) (hi' q)) ∧
        (dist (Γ q.castSucc (pos q.castSucc t)) c < r ↔ t ∈ Ioo (lo' q) (hi' q)) :=
    Fin.forall_fin_two.2 ⟨hsA, hsB⟩
  have hwin : ∀ {b : ℝ}, |b| ≤ δ → ∀ q : Fin 2, ∀ t ∈ Icc (lo q.castSucc) (hi q.castSucc),
      (dist (vertProj (Q (g b, e, 0) (I q.castSucc) t)) c ≤ r ↔ t ∈ Icc (lo' q) (hi' q)) ∧
        (dist (vertProj (Q (g b, e, 0) (I q.castSucc) t)) c < r ↔ t ∈ Ioo (lo' q) (hi' q)) := by
    intro b hb q t ht
    rw [hshadow b _ (hcast q).1 t ht]
    by_cases hx : |pos q.castSucc t - f| < 2 * w
    · obtain ⟨h₁, h₂⟩ := (hzone hb q.castSucc _).1 hx
      exact ⟨iff_of_true h₂.le ((hcut q t ht).1.1 h₁.le), iff_of_true h₂ ((hcut q t ht).2.1 h₁)⟩
    · rw [(hzone hb q.castSucc _).2 (not_lt.1 hx)]
      exact hcut q t ht
  have hdiscR : ∀ z, dist z c ≤ r → dist z ctr < R := fun z hz =>
    (dist_triangle z c ctr).trans_lt (by linarith)
  have hrep : ∀ {b : ℝ} {l : Fin n} {θ : ℝ}, dist (vertProj (Q (g b, e, 0) l θ)) c ≤ r →
      ∃ q : Fin 2, l = J q ∧ ∃ m : ℤ,
        θ + m * (2 * Real.pi) ∈ Icc (lo q.castSucc) (hi q.castSucc) ∧
        Q (g b, e, 0) l θ = Q (g b, e, 0) (I q.castSucc) (θ + m * (2 * Real.pi)) := by
    intro b l θ hd
    obtain ⟨q, rfl, m, hm⟩ := (hQ.box.open_iff _ l θ).1 (hdiscR _ hd)
    obtain ⟨p, rfl⟩ : ∃ p : Fin 2, p.castSucc = q := by
      refine Fin.exists_castSucc_eq.2 fun h2 => ?_
      subst h2
      rw [← ((Q _).periodic _).int_mul m θ] at hd
      rw [show (Fin.last 2) = (2 : Fin 3) from rfl] at hd hm
      rw [hthird b _ (Ioo_subset_Icc_self hm)] at hd
      linarith [hmove _ (Ioo_subset_Icc_self hm), hrlt.2.2.1]
    exact ⟨p, (hcast p).2.symm, m, Ioo_subset_Icc_self hm,
      (((Q _).periodic _).int_mul m θ).symm⟩
  have hclosed : ∀ {b : ℝ}, |b| ≤ δ → ∀ l θ,
      (dist (vertProj (Q (g b, e, 0) l θ)) c ≤ r ↔ OnArcs J lo' hi' l θ) ∧
        (dist (vertProj (Q (g b, e, 0) l θ)) c < r ↔ InArcs J lo' hi' l θ) := by
    intro b hb l θ
    have hback : ∀ q : Fin 2, ∀ m : ℤ, θ + m * (2 * Real.pi) ∈ Icc (lo' q) (hi' q) →
        θ + m * (2 * Real.pi) ∈ Icc (lo q.castSucc) (hi q.castSucc) := fun q m hm =>
      Icc_subset_Icc (hsub' q).1.le (hsub' q).2.2.le hm
    refine ⟨⟨fun hd => ?_, ?_⟩, ⟨fun hd => ?_, ?_⟩⟩
    · obtain ⟨q, hq, m, hm, heq⟩ := hrep hd
      exact ⟨q, hq, m, (hwin hb q _ hm).1.1 (heq ▸ hd)⟩
    · rintro ⟨q, rfl, m, hm⟩
      rw [← ((Q _).periodic _).int_mul m θ, (hcast q).2]
      exact (hwin hb q _ (hback q m hm)).1.2 hm
    · obtain ⟨q, hq, m, hm, heq⟩ := hrep hd.le
      exact ⟨q, hq, m, (hwin hb q _ hm).2.1 (heq ▸ hd)⟩
    · rintro ⟨q, rfl, m, hm⟩
      rw [← ((Q _).periodic _).int_mul m θ, (hcast q).2]
      exact (hwin hb q _ (hback q m (Ioo_subset_Icc_self hm))).2.2 hm
  have hrest : ∀ {b b' : ℝ}, |b| ≤ δ → |b'| ≤ δ → ∀ l θ,
      ¬ InArcs J lo' hi' l θ → Q (g b, e, 0) l θ = Q (g b', e, 0) l θ := by
    intro b b' hb hb' l θ hout
    by_cases hl : InArcs I lo hi l θ
    swap
    · exact (hQ.box.static_eq hl _ _).1
    obtain ⟨q, rfl, m, hm⟩ := hl
    have hI := Ioo_subset_Icc_self hm
    rw [← ((Q (g b, e, 0)).periodic _).int_mul m θ, ← ((Q (g b', e, 0)).periodic _).int_mul m θ]
    refine eq_of_vertProj ?_ (hQ.level _ _ q _ hI)
    by_cases hq : q = 2
    · subst hq
      rw [hthird b _ hI, hthird b' _ hI]
    rw [hshadow b q hq _ hI, hshadow b' q hq _ hI]
    by_cases hx : |pos q (θ + m * (2 * Real.pi)) - f| < 2 * w
    · refine absurd (((hclosed hb _ θ).2).1 ?_) hout
      rw [← ((Q (g b, e, 0)).periodic _).int_mul m θ, hshadow b q hq _ hI]
      exact ((hzone hb q _).1 hx).2
    · rw [(hzone hb q _).2 (not_lt.1 hx), (hzone hb' q _).2 (not_lt.1 hx)]
  refine ⟨c, r, hr, fun z hz => ?_, fun z hz => ?_, fun x hx hne h0 => ?_, fun b₀ b₁ hb => ?_⟩
  · exact mem_ball.2 (hdiscR z (mem_closedBall.1 hz))
  · exact hnear z (lt_of_le_of_lt (mem_closedBall.1 hz) hrlt.2.2.2.1)
  · have hb : |δ| ≤ δ := (abs_of_pos hφ.height_pos).le
    by_cases hxw : |x - f| < 2 * w
    · simpa [Γ', mem_ball] using ((hzone hb 1 x).1 hxw).2
    · exfalso
      have h0' : G δ x = 0 := h0
      rw [hflat hb (not_lt.1 hxw), hcube x (abs_le.2 hx)] at h0'
      rcases mul_eq_zero.1 h0' with h' | h'
      · rw [pow_eq_zero_iff (by norm_num), sub_eq_zero] at h'
        subst h'
        simp at hxw
        linarith [hφ.width_pos]
      · exact hne (by linarith)
  have hδ0 := hφ.height_pos
  have hb₀ : |b₀| ≤ δ ∧ |b₁| ≤ δ := by
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [abs_of_pos hδ0]
  have hseg : ∀ b ∈ uIcc b₀ b₁, |b| ≤ δ := fun b hb' =>
    abs_le.2 (uIcc_subset_Icc (abs_le.1 hb₀.1) (abs_le.1 hb₀.2) hb')
  refine ⟨fun b hb' l θ hout => hrest (hseg b hb') hb₀.1 l θ fun hin' => ?_,
    fun P hP₀ hP₁ => ⟨lo', hi', ?_⟩⟩
  · simp only [mem_closedBall, not_le] at hout
    rcases hout with ho | ho
    · exact ho.not_ge (((hclosed (hseg b hb') l θ).2).2 hin').le
    · exact ho.not_ge (((hclosed hb₀.1 l θ).2).2 hin').le
  set bs : Fin 2 → ℝ := ![b₀, b₁]
  have hbs : ∀ e, |bs e| ≤ δ := Fin.forall_fin_two.2 hb₀
  set Qs : Fin 2 → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n := fun i => Q (g (bs i), e, 0)
  have hP : ∀ i, (P i).IsProjectionOf (Qs i) := Fin.forall_fin_two.2 ⟨hP₀, hP₁⟩
  -- where the arcs meet
  set Z : Fin 2 → Set ℝ := fun i => {u ∈ Icc lA uA | G (bs i) (pos 0 u) = 0}
  have hA0 : ∀ u ∈ Icc lA uA, u ∈ Icc (lo 0) (hi 0) := fun u hu =>
    Icc_subset_Icc hlA.le huA.le hu
  have hB0 : ∀ u ∈ Icc lB uB, u ∈ Icc (lo 1) (hi 1) := fun u hu =>
    Icc_subset_Icc hlB.le huB.le hu
  have hclose : ∀ u ∈ Icc lA uA, |pos 0 u - f| < 1 / 2 := fun u hu => by
    have := hnear _ (((hsA u (hA0 u hu)).1.2 hu).trans_lt hrlt.2.2.2.1)
    rwa [hfst] at this
  have hwide : ∀ {b x : ℝ}, |b| ≤ δ → |x - f| < 1 / 2 → G b x = 0 → |x - f| < 2 * w := by
    intro b x hb hx h0
    by_contra hxw
    have h6 : |x| ≤ 6 := by
      have := abs_sub_abs_le_abs_sub x f
      linarith
    rw [hflat hb (not_lt.1 hxw), hcube x h6] at h0
    rcases mul_eq_zero.1 h0 with h' | h'
    · rw [pow_eq_zero_iff (by norm_num), sub_eq_zero] at h'
      subst h'
      simp at hxw
      linarith [hφ.width_pos]
    · obtain ⟨h₁, h₂⟩ := abs_lt.1 hx
      rcases hf with rfl | rfl <;> linarith
  refine isMoveArcs_of_meets hP hr (fun q => (hsub' q).2.1) (fun q => ?_)
    (fun i l θ => ?_) (fun i l θ => ?_) (fun l θ hl => hrest (hbs 0) (hbs 1) l θ hl)
    (fun u hu v hv => ?_) (fun i q u hu v hv huv => ?_) (top := False) (fun i u hu v hv _ => ?_)
    (Z := Z) (fun i u hu => ?_) (fun i u hu => ⟨fun hz => ?_, ?_⟩) ?_
  · linarith [hQ.box.short q.castSucc, (hsub' q).1, (hsub' q).2.2]
  · rw [mem_closedBall, (hP i).1]
    exact (hclosed (hbs i) l θ).1
  · rw [mem_ball, (hP i).1]
    exact (hclosed (hbs i) l θ).2
  · rintro ⟨hJ, m, hm⟩
    have h₁ : Diagram.PlaneDiagram.OnArc (I 0) (lo 0) (hi 0) (I 0) u :=
      onArc_of_mem (hA0 u hu)
    have h₂ : Diagram.PlaneDiagram.OnArc (I 1) (lo 1) (hi 1) (I 0) u :=
      ⟨hJ, -m, by
        have := hB0 v hv
        push_cast
        convert this using 1
        linarith⟩
    exact absurd (hQ.box.disjoint 0 1 _ _ h₁ h₂) (by decide)
  · have h' := congrArg (fun z => (T (z - o)).1) huv
    have hu' := Icc_subset_Icc (hsub' q).1.le (hsub' q).2.2.le hu
    have hv' := Icc_subset_Icc (hsub' q).1.le (hsub' q).2.2.le hv
    simp only [(hP i).1, Qs, (hcast q).2, hshadow _ _ (hcast q).1 _ hu',
      hshadow _ _ (hcast q).1 _ hv', Γ', add_sub_cancel_left,
      ContinuousLinearEquiv.apply_symm_apply] at h'
    exact (hmono _ (hcast q).1).injOn hu' hv' h'
  · exact ⟨False.elim, fun hlt => (hQ.box.height _ u (hA0 u hu) v (hB0 v hv)).asymm hlt⟩
  · refine ((hsA u (hA0 u hu.1)).2).1 ?_
    exact ((hzone (hbs i) 0 _).1 (hwide (hbs i) (hclose u hu.1) hu.2)).1
  · obtain ⟨t, ht, htx⟩ := hθ 1 (by decide) (pos 0 u) (by
      have := abs_lt.1 (hclose u hu)
      rcases hf with rfl | rfl <;> constructor <;> linarith)
    have htI : t ∈ Icc lB uB := ((hsB t (Ioo_subset_Icc_self ht)).1).1 (by
      rw [htx]
      exact ((hzone (hbs i) 1 _).1 (hwide (hbs i) (hclose u hu) hz.2)).1.le)
    refine ⟨t, htI, ?_⟩
    show P i (I 0) u = P i (I 1) t
    rw [(hP i).1, (hP i).1, hshadow _ 0 (by decide) u (hA0 u hu),
      hshadow _ 1 (by decide) t (Ioo_subset_Icc_self ht), htx]
    simp [Γ', hz.2]
  · rintro ⟨t, ht, hmeet⟩
    refine ⟨hu, ?_⟩
    have hmeet' : P i (I 0) u = P i (I 1) t := hmeet
    rw [(hP i).1, (hP i).1, hshadow _ 0 (by decide) u (hA0 u hu),
      hshadow _ 1 (by decide) t (hB0 t ht)] at hmeet'
    have := T.symm.injective (add_left_cancel hmeet')
    simp only [Prod.mk.injEq] at this
    obtain ⟨e₁, e₂⟩ := this
    rw [← e₁] at e₂
    simpa using e₂
  · have hnone : ∀ i, bs i < 0 → Z i = ∅ := fun i hneg =>
      eq_empty_of_forall_notMem fun u hu =>
        (zeros_of_fold hside hφ (hw.trans hη') (hbs i)).1 hneg _ (hclose u hu.1) hu.2
    have htwo : ∀ i, 0 < bs i → ∃ z₁ z₂, z₁ ≠ z₂ ∧ Z i = {z₁, z₂} := fun i hpos => by
      obtain ⟨x₁, x₂, hne, hx⟩ :=
        (zeros_of_fold (d := d) hside hφ (hw.trans hη') (hbs i)).2 hpos
      have hlift : ∀ x, x = x₁ ∨ x = x₂ → ∃ u ∈ Z i, pos 0 u = x := fun x hxx => by
        obtain ⟨hxf, h0⟩ := (hx x).2 hxx
        have hxw := hwide (hbs i) hxf h0
        obtain ⟨u, hu, rfl⟩ := hθ 0 (by decide) x (by
          have := abs_lt.1 hxf
          rcases hf with rfl | rfl <;> constructor <;> linarith)
        exact ⟨u, ⟨((hsA u (Ioo_subset_Icc_self hu)).1).1
          ((hzone (hbs i) 0 _).1 hxw).1.le, h0⟩, rfl⟩
      obtain ⟨u₁, hu₁, e₁⟩ := hlift x₁ (.inl rfl)
      obtain ⟨u₂, hu₂, e₂⟩ := hlift x₂ (.inr rfl)
      refine ⟨u₁, u₂, fun h' => hne (e₁ ▸ e₂ ▸ h' ▸ rfl), Subset.antisymm (fun u hu => ?_)
        (insert_subset hu₁ (singleton_subset_iff.2 hu₂))⟩
      rcases (hx _).1 ⟨hclose u hu.1, hu.2⟩ with h' | h'
      · exact .inl ((hmono 0 (by decide)).injOn (hA0 u hu.1) (hA0 u₁ hu₁.1) (h'.trans e₁.symm))
      · exact .inr ((hmono 0 (by decide)).injOn (hA0 u hu.1) (hA0 u₂ hu₂.1) (h'.trans e₂.symm))
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl ⟨hnone 0 (by simp [bs, hδ0]), htwo 1 (by simp [bs, hδ0])⟩
    · exact .inr ⟨hnone 1 (by simp [bs, hδ0]), htwo 0 (by simp [bs, hδ0])⟩

end IsBendFrame

end FloerLinks.Sweep

end
