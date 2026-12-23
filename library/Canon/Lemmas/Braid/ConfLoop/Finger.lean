import Canon.Lemmas.Braid.ConfLoop.Visible

/-!
# The finger lemma for loops of configurations

A loop of configurations of points of a half-plane has a holonomy, a braid that is well defined
up to conjugacy along homotopies of loops. This file prepares the comparison of the holonomies
of two loops that differ by a finger: one strand of the smaller loop is replaced by two strands,
the second of which continues the first after a full turn, and the new piece of strand can be
seen from a point of the axis.

* `Braid.InTriangle`, `Braid.exists_pos_forall_not_inTriangle`: points that stay outside a
  moving triangle of the half-plane.
* `Braid.FingerSlices`: what the half-planes through the axis see of a finger: the two strands,
  the strand they replace, the tether between them and the points seen from the axis.

The comparison itself (`Braid.lStabEquiv_of_pushed`,
`Braid.FingerSlices.lStabEquiv_of_after`) is proved in
`Canon/Lemmas/Braid/ConfLoop/LabelledFinger.lean`, for loops whose points carry labels; this
file holds the geometry of the slices that it uses.
-/

namespace Braid

open Set

variable {m : ℕ}

/-! ### Triangles in the half-plane -/

/-- The point `(x, y)` of the plane lies in the triangle with the vertices `(x₁, y₁)`,
`(x₂, y₂)` and `(x₃, y₃)`, which may be degenerate. -/
def InTriangle (x₁ y₁ x₂ y₂ x₃ y₃ x y : ℝ) : Prop :=
  ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ x = x₁ + u * (x₂ - x₁) + v * (x₃ - x₁) ∧
    y = y₁ + u * (y₂ - y₁) + v * (y₃ - y₁)

/-- For a point and a triangle that depend continuously on a parameter, the parameters at which
the point lies in the triangle form a closed set. -/
theorem isClosed_setOf_inTriangle {T : Type*} [TopologicalSpace T]
    {x₁ y₁ x₂ y₂ x₃ y₃ x y : T → ℝ} (h₁ : Continuous x₁) (h₁' : Continuous y₁)
    (h₂ : Continuous x₂) (h₂' : Continuous y₂) (h₃ : Continuous x₃) (h₃' : Continuous y₃)
    (hx : Continuous x) (hy : Continuous y) :
    IsClosed {t | InTriangle (x₁ t) (y₁ t) (x₂ t) (y₂ t) (x₃ t) (y₃ t) (x t) (y t)} := by
  have hC : IsClosed ({p : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × T | (p.1.1 : ℝ) + p.1.2 ≤ 1} ∩
      ({p : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × T |
          x p.2 = x₁ p.2 + p.1.1 * (x₂ p.2 - x₁ p.2) + p.1.2 * (x₃ p.2 - x₁ p.2)} ∩
        {p : (Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) × T |
          y p.2 = y₁ p.2 + p.1.1 * (y₂ p.2 - y₁ p.2) + p.1.2 * (y₃ p.2 - y₁ p.2)})) := by
    refine (isClosed_le (by fun_prop) continuous_const).inter
      ((isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_eq (by fun_prop) (by fun_prop)))
  have hS := (isClosedMap_snd_of_compactSpace (X := Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1) (Y := T)) _ hC
  convert hS using 1
  ext t
  constructor
  · rintro ⟨u, v, hu, hv, huv, hx, hy⟩
    exact ⟨(⟨⟨u, hu, by linarith⟩, ⟨v, hv, by linarith⟩⟩, t), ⟨huv, hx, hy⟩, rfl⟩
  · rintro ⟨⟨⟨u, v⟩, t'⟩, ⟨huv, hx, hy⟩, rfl⟩
    exact ⟨u, v, u.2.1, v.2.1, huv, hx, hy⟩

/-- If finitely many points that depend continuously on a real parameter are outside a triangle
that depends continuously on the parameter, at one parameter, then they are outside it at all
nearby parameters. -/
theorem exists_pos_forall_not_inTriangle {ι : Type*} [Finite ι]
    {x₁ y₁ x₂ y₂ x₃ y₃ : ℝ → ℝ} {x y : ι → ℝ → ℝ} (h₁ : Continuous x₁) (h₁' : Continuous y₁)
    (h₂ : Continuous x₂) (h₂' : Continuous y₂) (h₃ : Continuous x₃) (h₃' : Continuous y₃)
    (hx : ∀ b, Continuous (x b)) (hy : ∀ b, Continuous (y b)) (P : ι → Prop) {t₀ : ℝ}
    (h : ∀ b, P b →
      ¬ InTriangle (x₁ t₀) (y₁ t₀) (x₂ t₀) (y₂ t₀) (x₃ t₀) (y₃ t₀) (x b t₀) (y b t₀)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t, |t - t₀| < δ → ∀ b, P b →
      ¬ InTriangle (x₁ t) (y₁ t) (x₂ t) (y₂ t) (x₃ t) (y₃ t) (x b t) (y b t) := by
  have hC : IsClosed (⋃ b ∈ {b | P b},
      {t | InTriangle (x₁ t) (y₁ t) (x₂ t) (y₂ t) (x₃ t) (y₃ t) (x b t) (y b t)}) :=
    (Set.toFinite _).isClosed_biUnion fun b _ =>
      isClosed_setOf_inTriangle h₁ h₁' h₂ h₂' h₃ h₃' (hx b) (hy b)
  have h0 : t₀ ∈ (⋃ b ∈ {b | P b},
      {t | InTriangle (x₁ t) (y₁ t) (x₂ t) (y₂ t) (x₃ t) (y₃ t) (x b t) (y b t)})ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun b hb => h b hb
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hC.isOpen_compl t₀ h0
  refine ⟨δ, hδ, fun t ht b hPb hin => ?_⟩
  have : t ∈ Metric.ball t₀ δ := by rwa [Metric.mem_ball, Real.dist_eq]
  exact hb this (mem_biUnion (show b ∈ {b | P b} from hPb) hin)

/-! ### The slices of a finger -/

/-- A positive number below three given positive numbers. -/
theorem exists_pos_lt₃ {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ x : ℝ, 0 < x ∧ x < a ∧ x < b ∧ x < c := by
  have h1 : 0 < min a (min b c) := lt_min ha (lt_min hb hc)
  have h2 : min a (min b c) ≤ a := min_le_left _ _
  have h3 : min a (min b c) ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : min a (min b c) ≤ c := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨min a (min b c) / 2, by linarith, by linarith, by linarith, by linarith⟩

/-- A point of a segment between two points of positive radius has a positive radius. -/
theorem convex_pos {a x y : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1 - a) * x + a * y := by
  rcases eq_or_lt_of_le ha0 with rfl | ha
  · simpa using hx
  · have h1 := mul_pos ha hy
    have h2 := mul_nonneg (sub_nonneg.2 ha1) hx.le
    linarith

/-- The end of the tether of a finger: a continuous function of the angle that follows `f` from
`θA` to `θB` and `ρ` from `θB` to `θC`, where `f θB = ρ θB`. -/
noncomputable def tetherEnd (f ρ : ℝ → ℝ) (θA θB θC θ : ℝ) : ℝ :=
  f (max θA (min θ θB)) + ρ (max θB (min θ θC)) - ρ θB

/-- The end of the tether depends continuously on the angle. -/
theorem continuous_tetherEnd {f ρ : ℝ → ℝ} {θA θB θC : ℝ} (hf : Continuous f)
    (hρ : ContinuousOn ρ (Icc θB θC)) (hBC : θB ≤ θC) :
    Continuous (tetherEnd f ρ θA θB θC) := by
  unfold tetherEnd
  exact ((hf.comp (continuous_const.max (continuous_id.min continuous_const))).add
    (hρ.comp_continuous (continuous_const.max (continuous_id.min continuous_const))
      fun θ => ⟨le_max_left _ _, max_le hBC (min_le_right _ _)⟩)).sub continuous_const

/-- Between `θA` and `θB` the end of the tether follows `f`. -/
theorem tetherEnd_of_mem_left {f ρ : ℝ → ℝ} {θA θB θC θ : ℝ} (h : θ ∈ Icc θA θB)
    (hBC : θB ≤ θC) : tetherEnd f ρ θA θB θC θ = f θ := by
  unfold tetherEnd
  rw [min_eq_left h.2, max_eq_right h.1, min_eq_left (h.2.trans hBC), max_eq_left h.2]
  ring

/-- Between `θB` and `θC` the end of the tether follows `ρ`. -/
theorem tetherEnd_of_mem_right {f ρ : ℝ → ℝ} {θA θB θC θ : ℝ} (h : θ ∈ Icc θB θC)
    (hAB : θA ≤ θB) (hf : f θB = ρ θB) : tetherEnd f ρ θA θB θC θ = ρ θ := by
  unfold tetherEnd
  rw [min_eq_right h.1, max_eq_right hAB, min_eq_left h.2, max_eq_right h.1, hf]
  ring

/-- The direction of the tether of a finger: the difference between the end of the tether and
the strand `x` from `θA` to `θC`, frozen outside. -/
noncomputable def tetherDir (x f ρ : ℝ → ℝ) (θA θB θC θ : ℝ) : ℝ :=
  tetherEnd f ρ θA θB θC (max θA (min θ θC)) - x (max θA (min θ θC))

/-- The direction of the tether depends continuously on the angle. -/
theorem continuous_tetherDir {x f ρ : ℝ → ℝ} {θA θB θC : ℝ} (hx : Continuous x)
    (hf : Continuous f) (hρ : ContinuousOn ρ (Icc θB θC)) (hBC : θB ≤ θC) :
    Continuous (tetherDir x f ρ θA θB θC) := by
  unfold tetherDir
  exact ((continuous_tetherEnd hf hρ hBC).comp
    (continuous_const.max (continuous_id.min continuous_const))).sub
      (hx.comp (continuous_const.max (continuous_id.min continuous_const)))

/-- Between `θA` and `θC` the direction of the tether points from `x` to the end of the
tether. -/
theorem tetherDir_of_mem {x f ρ : ℝ → ℝ} {θA θB θC θ : ℝ} (h : θ ∈ Icc θA θC) :
    tetherDir x f ρ θA θB θC θ = tetherEnd f ρ θA θB θC θ - x θ := by
  unfold tetherDir
  rw [min_eq_left h.2, max_eq_right h.1]

/-- Before `θA` the direction of the tether is frozen at its value at `θA`. -/
theorem tetherDir_of_le {x f ρ : ℝ → ℝ} {θA θB θC θ : ℝ} (hAC : θA ≤ θC) (h : θ ≤ θA) :
    tetherDir x f ρ θA θB θC θ = tetherEnd f ρ θA θB θC θA - x θA := by
  unfold tetherDir
  rw [min_eq_left (h.trans hAC), max_eq_left h]

/-- After `θC` the direction of the tether is frozen at its value at `θC`. -/
theorem tetherDir_of_ge {x f ρ : ℝ → ℝ} {θA θB θC θ : ℝ} (hAC : θA ≤ θC) (h : θC ≤ θ) :
    tetherDir x f ρ θA θB θC θ = tetherEnd f ρ θA θB θC θC - x θC := by
  unfold tetherDir
  rw [min_eq_right h, max_eq_right hAC]

/-- `FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ` collects what the half-planes through the
axis see of a finger. The loop `r`, `z` on `m + 2` strands and the loop `r'`, `z'` on `m + 1`
strands have the same strands (matched by `e`), except that the strand `k` of the smaller loop
is replaced by the strands `X` and `Y` of the larger one: `k` is `X` up to the angle `θA` and
`Y` from the angle `θB` on, and `Y` continues `X` after a full turn. From `θC` to the end of the
turn the strand `X`, and from its beginning to `θB` the strand `Y`, are seen from the point
`(0, q)` of the axis; so is the base point `(ρ, ζ)`, which runs from `Y` at `θB` to `X` at
`θC`. The segments from `X` to `k` between `θA` and `θB`, and from `X` to the base point between
`θB` and `θC` (the tether), contain no other point of the larger loop, except that `Y` sits at
their end at `θB`. -/
structure FingerSlices (r z : Fin (m + 2) → ℝ → ℝ) (r' z' : Fin (m + 1) → ℝ → ℝ)
    (e : Fin (m + 1) → Fin (m + 2)) (k : Fin (m + 1)) (X Y : Fin (m + 2))
    (q θA θB θC : ℝ) (ρ ζ : ℝ → ℝ) : Prop where
  continuous_radius : ∀ a, Continuous (r a)
  continuous_height : ∀ a, Continuous (z a)
  radius_pos : ∀ a, ∀ θ ∈ Icc 0 (2 * Real.pi), 0 < r a θ
  loop : ∀ a, ∃ b, r a (2 * Real.pi) = r b 0 ∧ z a (2 * Real.pi) = z b 0
  loop_finger : r X (2 * Real.pi) = r Y 0 ∧ z X (2 * Real.pi) = z Y 0
  continuous_radius' : ∀ j, Continuous (r' j)
  continuous_height' : ∀ j, Continuous (z' j)
  loop' : ∀ j, ∃ i, r' j (2 * Real.pi) = r' i 0 ∧ z' j (2 * Real.pi) = z' i 0
  injective : Function.Injective e
  map_eq : e k = X
  map_ne : ∀ j, e j ≠ Y
  pos_A : 0 < θA
  lt_AB : θA < θB
  lt_BC : θB < θC
  lt_C : θC < 2 * Real.pi
  other : ∀ j, j ≠ k → ∀ θ ∈ Icc 0 (2 * Real.pi), r' j θ = r (e j) θ ∧ z' j θ = z (e j) θ
  before_A : ∀ θ ∈ Icc 0 θA, r' k θ = r X θ ∧ z' k θ = z X θ
  after_B : ∀ θ ∈ Icc θB (2 * Real.pi), r' k θ = r Y θ ∧ z' k θ = z Y θ
  continuousOn_base_radius : ContinuousOn ρ (Icc θB θC)
  continuousOn_base_height : ContinuousOn ζ (Icc θB θC)
  base_pos : ∀ θ ∈ Icc θB θC, 0 < ρ θ
  base_B : ρ θB = r Y θB ∧ ζ θB = z Y θB
  base_C : ρ θC = r X θC ∧ ζ θC = z X θC
  visible_Y : ∀ θ ∈ Icc 0 θB, ∀ b, b ≠ Y → ∀ c, 0 < c → c < 1 →
    r b θ = c * r Y θ → z b θ - q = c * (z Y θ - q) → False
  visible_X : ∀ θ ∈ Icc θC (2 * Real.pi), ∀ b, b ≠ X → ∀ c, 0 < c → c < 1 →
    r b θ = c * r X θ → z b θ - q = c * (z X θ - q) → False
  visible_base : ∀ θ ∈ Icc θB θC, ∀ b, ∀ c, 0 < c → c < 1 →
    r b θ = c * ρ θ → z b θ - q = c * (ζ θ - q) → False
  tether_AB : ∀ θ ∈ Icc θA θB, ∀ b, b ≠ X → ∀ c, 0 ≤ c → c ≤ 1 →
    r b θ = (1 - c) * r X θ + c * r' k θ → z b θ = (1 - c) * z X θ + c * z' k θ →
    b = Y ∧ θ = θB
  tether_BC : ∀ θ ∈ Icc θB θC, ∀ b, b ≠ X → ∀ c, 0 ≤ c → c ≤ 1 →
    r b θ = (1 - c) * r X θ + c * ρ θ → z b θ = (1 - c) * z X θ + c * ζ θ →
    b = Y ∧ θ = θB

namespace FingerSlices

variable {r z : Fin (m + 2) → ℝ → ℝ} {r' z' : Fin (m + 1) → ℝ → ℝ}
  {e : Fin (m + 1) → Fin (m + 2)} {k : Fin (m + 1)} {X Y : Fin (m + 2)}
  {q θA θB θC : ℝ} {ρ ζ : ℝ → ℝ}

/-- The two strands of a finger are distinct. -/
theorem ne_finger (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) : X ≠ Y :=
  fun hXY => h.map_ne k (h.map_eq.trans hXY)

/-- The angle `θB` lies in the turn. -/
theorem mem_B (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) :
    θB ∈ Icc 0 (2 * Real.pi) :=
  ⟨(h.pos_A.trans h.lt_AB).le, (h.lt_BC.trans h.lt_C).le⟩

/-- At the angle `θB` the merged strand is at the point of the strand `Y`. -/
theorem merged_B (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) :
    r' k θB = r Y θB ∧ z' k θB = z Y θB :=
  h.after_B θB ⟨le_rfl, (h.lt_BC.trans h.lt_C).le⟩

/-- Between `θA` and `θB` the tether ends at the merged strand. -/
theorem tetherEnd_left (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {θ : ℝ}
    (hθ : θ ∈ Icc θA θB) : tetherEnd (r' k) ρ θA θB θC θ = r' k θ ∧
      tetherEnd (z' k) ζ θA θB θC θ = z' k θ :=
  ⟨tetherEnd_of_mem_left hθ h.lt_BC.le, tetherEnd_of_mem_left hθ h.lt_BC.le⟩

/-- Between `θB` and `θC` the tether ends at the base point. -/
theorem tetherEnd_right (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {θ : ℝ}
    (hθ : θ ∈ Icc θB θC) : tetherEnd (r' k) ρ θA θB θC θ = ρ θ ∧
      tetherEnd (z' k) ζ θA θB θC θ = ζ θ :=
  ⟨tetherEnd_of_mem_right hθ h.lt_AB.le (h.merged_B.1.trans h.base_B.1.symm),
    tetherEnd_of_mem_right hθ h.lt_AB.le (h.merged_B.2.trans h.base_B.2.symm)⟩

/-- Between `θA` and `θB` the tether points from the strand `X` to the merged strand. -/
theorem tetherDir_left (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {θ : ℝ}
    (hθ : θ ∈ Icc θA θB) : tetherDir (r X) (r' k) ρ θA θB θC θ = r' k θ - r X θ ∧
      tetherDir (z X) (z' k) ζ θA θB θC θ = z' k θ - z X θ := by
  have hθ' : θ ∈ Icc θA θC := ⟨hθ.1, hθ.2.trans h.lt_BC.le⟩
  rw [tetherDir_of_mem hθ', tetherDir_of_mem hθ', (h.tetherEnd_left hθ).1,
    (h.tetherEnd_left hθ).2]
  exact ⟨rfl, rfl⟩

/-- Between `θB` and `θC` the tether points from the strand `X` to the base point. -/
theorem tetherDir_right (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {θ : ℝ}
    (hθ : θ ∈ Icc θB θC) : tetherDir (r X) (r' k) ρ θA θB θC θ = ρ θ - r X θ ∧
      tetherDir (z X) (z' k) ζ θA θB θC θ = ζ θ - z X θ := by
  have hθ' : θ ∈ Icc θA θC := ⟨h.lt_AB.le.trans hθ.1, hθ.2⟩
  rw [tetherDir_of_mem hθ', tetherDir_of_mem hθ', (h.tetherEnd_right hθ).1,
    (h.tetherEnd_right hθ).2]
  exact ⟨rfl, rfl⟩

/-- Before `θA` the tether has length zero. -/
theorem tetherDir_before (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {θ : ℝ}
    (hθ : θ ≤ θA) : tetherDir (r X) (r' k) ρ θA θB θC θ = 0 ∧
      tetherDir (z X) (z' k) ζ θA θB θC θ = 0 := by
  have hAC : θA ≤ θC := h.lt_AB.le.trans h.lt_BC.le
  have hA : θA ∈ Icc θA θB := ⟨le_rfl, h.lt_AB.le⟩
  obtain ⟨e1, e2⟩ := h.before_A θA ⟨h.pos_A.le, le_rfl⟩
  rw [tetherDir_of_le hAC hθ, tetherDir_of_le hAC hθ, (h.tetherEnd_left hA).1,
    (h.tetherEnd_left hA).2, e1, e2]
  exact ⟨sub_self _, sub_self _⟩

/-- After `θC` the tether has length zero. -/
theorem tetherDir_after (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ) {θ : ℝ}
    (hθ : θC ≤ θ) : tetherDir (r X) (r' k) ρ θA θB θC θ = 0 ∧
      tetherDir (z X) (z' k) ζ θA θB θC θ = 0 := by
  have hAC : θA ≤ θC := h.lt_AB.le.trans h.lt_BC.le
  have hC : θC ∈ Icc θB θC := ⟨h.lt_BC.le, le_rfl⟩
  rw [tetherDir_of_ge hAC hθ, tetherDir_of_ge hAC hθ, (h.tetherEnd_right hC).1,
    (h.tetherEnd_right hC).2, h.base_C.1, h.base_C.2]
  exact ⟨sub_self _, sub_self _⟩

/-- No point of the larger loop other than `X` lies on the tether, except that `Y` is at its
end at the angle `θB`. -/
theorem tether_free (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ)
    (hne : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a b, a ≠ b → r a θ = r b θ → z a θ = z b θ → False)
    {θ : ℝ} (hθ : θ ∈ Icc 0 (2 * Real.pi)) {b : Fin (m + 2)} (hb : b ≠ X) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : r b θ = r X θ + c * tetherDir (r X) (r' k) ρ θA θB θC θ)
    (h2 : z b θ = z X θ + c * tetherDir (z X) (z' k) ζ θA θB θC θ) : b = Y ∧ θ = θB := by
  rcases le_total θ θA with hA | hA
  · obtain ⟨e1, e2⟩ := h.tetherDir_before hA
    rw [e1, mul_zero, add_zero] at h1
    rw [e2, mul_zero, add_zero] at h2
    exact (hne θ hθ b X hb h1 h2).elim
  · rcases le_total θ θB with hB | hB
    · obtain ⟨e1, e2⟩ := h.tetherDir_left ⟨hA, hB⟩
      rw [e1] at h1
      rw [e2] at h2
      exact h.tether_AB θ ⟨hA, hB⟩ b hb c hc0 hc1 (by rw [h1]; ring) (by rw [h2]; ring)
    · rcases le_total θ θC with hC | hC
      · obtain ⟨e1, e2⟩ := h.tetherDir_right ⟨hB, hC⟩
        rw [e1] at h1
        rw [e2] at h2
        exact h.tether_BC θ ⟨hB, hC⟩ b hb c hc0 hc1 (by rw [h1]; ring) (by rw [h2]; ring)
      · obtain ⟨e1, e2⟩ := h.tetherDir_after hC
        rw [e1, mul_zero, add_zero] at h1
        rw [e2, mul_zero, add_zero] at h2
        exact (hne θ hθ b X hb h1 h2).elim

/-- Up to the angle `θB`, the segment from the point of the axis to the strand `Y` contains no
other point of the larger loop. -/
theorem axis_free (h : FingerSlices r z r' z' e k X Y q θA θB θC ρ ζ)
    (hne : ∀ θ ∈ Icc 0 (2 * Real.pi), ∀ a b, a ≠ b → r a θ = r b θ → z a θ = z b θ → False)
    {θ : ℝ} (hθ : θ ∈ Icc 0 θB) {b : Fin (m + 2)} (hb : b ≠ Y) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (h1 : r b θ = c * r Y θ) (h2 : z b θ - q = c * (z Y θ - q)) :
    False := by
  have hθ' : θ ∈ Icc 0 (2 * Real.pi) := ⟨hθ.1, hθ.2.trans h.mem_B.2⟩
  rcases eq_or_lt_of_le hc0 with rfl | hc
  · have := h.radius_pos b θ hθ'
    rw [h1, zero_mul] at this
    exact lt_irrefl _ this
  · rcases eq_or_lt_of_le hc1 with rfl | hc'
    · exact hne θ hθ' b Y hb (by rw [h1, one_mul]) (by linarith)
    · exact h.visible_Y θ hθ b hb c hc hc' h1 h2

end FingerSlices

end Braid
