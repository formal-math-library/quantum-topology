/-
Squares along the boundary of a combinatorial surface.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Band.Fan
import Canon.Lemmas.Combinatorics.FinePattern.Band.Polygon
import Canon.Lemmas.Combinatorics.FinePattern.Drawing.Weights
import Mathlib.Data.Set.Function
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Order.IntermediateValue

/-!
# The band along the boundary

In a combinatorial surface with induced boundary the weights that are at least half on the
boundary form a band.  Choose in each fan one inner vertex.  Then each boundary edge has a square
of the band over it: its bottom is the edge, its sides run straight from the ends to the middles
towards the chosen vertices, and its top runs between them through the middles of the edges that
leave the boundary there.  The level of a point of a square is twice its weight off the boundary,
and the squares are natural for symmetries that keep the choice.

## Main definitions and results

* `FinePattern.Collar`: fans with a chosen inner vertex each.
* `FinePattern.Collar.square`: the square over an edge, on the unit square.
* `FinePattern.Collar.continuousOn_square`, `FinePattern.Collar.square_mem_body`.
* `FinePattern.Collar.square_eq_iff`: squares meet in their common sides only.
-/

universe u w

noncomputable section

open Set

namespace FinePattern

/-- A choice of an inner vertex in each fan of a surface with induced boundary. -/
structure Collar {V : Type u} [DecidableEq V] (G : SimpleGraph V) {X : Type w} (b : X → V)
    (σ : Equiv.Perm X) where
  /-- The boundary is induced. -/
  induced : IsInducedBoundary G b σ
  /-- The triangles make a surface. -/
  surface : IsSurfaceComplex (cliques G) b σ
  /-- The fans. -/
  fan : ∀ x, Fan G b σ x
  /-- The chosen step in a fan. -/
  start : X → ℕ
  /-- It is inner. -/
  start_mem : ∀ x, 0 < start x ∧ start x < (fan x).len

namespace Collar

variable {V : Type u} [DecidableEq V] {G : SimpleGraph V} {X : Type w} {b : X → V}
  {σ : Equiv.Perm X} (B : Collar G b σ) (x : X)

/-- The chosen vertex. -/
def chosen : V := (B.fan x).vertex (B.start x)

/-- The steps from the chosen vertex to the one over the edge. -/
def turnStep : ℕ := (B.fan x).len - 1 - B.start x

/-- The steps of the top. -/
def topSteps : ℕ := B.turnStep x + (B.start (σ x) - 1)

/-- The vertices of the top. -/
def topVertex (i : ℕ) : V :=
  if i ≤ B.turnStep x then (B.fan x).vertex (B.start x + i)
  else (B.fan (σ x)).vertex (1 + (i - B.turnStep x))

/-- The time spent on the edge. -/
def turn (u : ℝ) : ℝ := max 0 (min 1 (u - B.turnStep x))

/-- The point of the band at a time and a level. -/
def cellPoint (a : ℝ × ℝ) : V → ℝ :=
  (1 - a.2 / 2) • ((1 - B.turn x a.1) • Pi.single (b x) 1 +
      B.turn x a.1 • Pi.single (b (σ x)) 1) +
    (a.2 / 2) • polygon (B.topVertex x) (B.topSteps x) (a.1 - B.turn x a.1)

/-- The times and levels. -/
def domain : Set (ℝ × ℝ) := Icc (0 : ℝ) (B.topSteps x + 1) ×ˢ Icc (0 : ℝ) 1

/-- The coordinates in the square. -/
def coord (a : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - a.2) * B.turn x a.1 + a.2 * (a.1 / (B.topSteps x + 1)), a.2)

/-- **The square over a boundary edge.** -/
def square (z : ℝ × ℝ) : V → ℝ := B.cellPoint x (Function.invFunOn (B.coord x) (B.domain x) z)

theorem turn_mem (u : ℝ) : B.turn x u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem turn_mono : Monotone (B.turn x) := fun _ _ h =>
  max_le_max_left _ (min_le_min_left _ (sub_le_sub_right h _))

theorem turn_of_le {u : ℝ} (h : u ≤ B.turnStep x) : B.turn x u = 0 :=
  max_eq_left (min_le_of_right_le (sub_nonpos.2 h))

theorem turn_of_ge {u : ℝ} (h : B.turnStep x + 1 ≤ u) : B.turn x u = 1 := by
  rw [turn, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem turn_of_mem {u : ℝ} (h₁ : (B.turnStep x : ℝ) ≤ u) (h₂ : u ≤ B.turnStep x + 1) :
    B.turn x u = u - B.turnStep x := by
  rw [turn, min_eq_right (by linarith), max_eq_right (by linarith)]

theorem turnStep_le_topSteps : B.turnStep x ≤ B.topSteps x := Nat.le_add_right _ _

/-- The time of the top at a time of the domain. -/
theorem sub_turn_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (B.topSteps x + 1)) :
    u - B.turn x u ∈ Icc (0 : ℝ) (B.topSteps x) := by
  have h : (B.turnStep x : ℝ) ≤ B.topSteps x := by exact_mod_cast B.turnStep_le_topSteps x
  rcases le_total u (B.turnStep x : ℝ) with h₁ | h₁
  · rw [B.turn_of_le x h₁, sub_zero]
    exact ⟨hu.1, h₁.trans h⟩
  rcases le_total u (B.turnStep x + 1 : ℝ) with h₂ | h₂
  · rw [B.turn_of_mem x h₁ h₂, sub_sub_cancel]
    exact ⟨Nat.cast_nonneg _, h⟩
  · rw [B.turn_of_ge x h₂]
    exact ⟨by linarith [Nat.cast_nonneg (α := ℝ) (B.turnStep x)], by linarith [hu.2]⟩

/-- An inner member of a fan is off the boundary. -/
theorem notMem_range_topVertex {i : ℕ} (hi : i ≤ B.topSteps x) :
    B.topVertex x i ∉ range b := by
  obtain ⟨h₀, h₁⟩ := B.start_mem x
  obtain ⟨h₂, h₃⟩ := B.start_mem (σ x)
  simp only [topSteps, turnStep] at hi
  unfold topVertex turnStep
  split_ifs with h
  · exact (B.fan x).notMem_range B.induced (by omega) (by omega)
  · exact (B.fan (σ x)).notMem_range B.induced (by omega) (by omega)

/-- The last inner member of a fan and the first of the next one are the vertex over the edge. -/
theorem fan_apex : (B.fan x).vertex ((B.fan x).len - 1) = (B.fan (σ x)).vertex 1 := by
  obtain ⟨h₀, h₁⟩ := B.start_mem x
  obtain ⟨h₂, h₃⟩ := B.start_mem (σ x)
  have hsub := encard_le_one_iff_subsingleton.1
    (encard_common_boundary B.induced B.surface x).le
  have ha := (B.fan x).adj ((B.fan x).len - 1) (by omega)
  rw [show (B.fan x).len - 1 + 1 = (B.fan x).len by omega, (B.fan x).last] at ha
  have hc := (B.fan (σ x)).adj 0 (by omega)
  rw [(B.fan (σ x)).first, σ.symm_apply_apply] at hc
  exact hsub ⟨(B.fan x).adj_center (by omega), ha.symm⟩
    ⟨hc, (B.fan (σ x)).adj_center (by omega)⟩

/-- Past the edge the top runs through the next fan. -/
theorem topVertex_of_ge {i : ℕ} (h : B.turnStep x ≤ i) :
    B.topVertex x i = (B.fan (σ x)).vertex (1 + (i - B.turnStep x)) := by
  obtain ⟨h₀, h₁⟩ := B.start_mem x
  rcases h.eq_or_lt with rfl | h
  · rw [topVertex, if_pos le_rfl, Nat.sub_self, add_zero, ← B.fan_apex]
    congr 1
    simp only [turnStep]
    omega
  · rw [topVertex, if_neg (not_le.2 h)]

/-- Before the turn the top is the fan of the first vertex. -/
theorem top_eq_left {u : ℝ} (h₀ : 0 ≤ u) (h : u ≤ B.turnStep x) :
    polygon (B.topVertex x) (B.topSteps x) u =
      polygon (B.fan x).vertex (B.fan x).len (u + B.start x) := by
  obtain ⟨hs, hs'⟩ := B.start_mem x
  have e := polygon_shift (ν := B.topVertex x) (ν' := B.topVertex x) (n := B.turnStep x)
    (n' := B.topSteps x) 0 (by simpa using B.turnStep_le_topSteps x) (fun _ _ => rfl) h₀ h
  rw [Nat.cast_zero, add_zero] at e
  rw [← e, polygon_shift (ν' := (B.fan x).vertex) (n' := (B.fan x).len) (B.start x)
      (by simp only [turnStep]; omega) (fun i hi => ?_) h₀ h]
  rw [topVertex, if_pos hi, add_comm]

/-- After the turn the top is the fan of the second vertex. -/
theorem top_eq_right {t : ℝ} (h₀ : 0 ≤ t) (h : t ≤ (B.start (σ x) - 1 : ℕ)) :
    polygon (B.topVertex x) (B.topSteps x) (t + B.turnStep x) =
      polygon (B.fan (σ x)).vertex (B.fan (σ x)).len (t + 1) := by
  obtain ⟨hs, hs'⟩ := B.start_mem (σ x)
  rw [← polygon_shift (ν := fun i => B.topVertex x (i + B.turnStep x)) (ν' := B.topVertex x)
      (n := B.start (σ x) - 1) (n' := B.topSteps x) (B.turnStep x)
      (by simp [topSteps]) (fun _ _ => rfl) h₀ h,
    polygon_shift (ν' := (B.fan (σ x)).vertex) (n' := (B.fan (σ x)).len) 1 (by omega)
      (fun i _ => ?_) h₀ h, Nat.cast_one]
  rw [B.topVertex_of_ge x (Nat.le_add_left _ _), Nat.add_sub_cancel, add_comm]

open scoped Classical in
/-- On the boundary a point of the band is its part on the edge. -/
theorem cellPoint_boundary (a : ℝ × ℝ) (y : X) :
    B.cellPoint x a (b y) = (1 - a.2 / 2) * ((1 - B.turn x a.1) * (if y = x then 1 else 0) +
      B.turn x a.1 * (if y = σ x then 1 else 0)) := by
  have h : ∀ i ≤ B.topSteps x, B.topVertex x i ≠ b y := fun i hi e =>
    B.notMem_range_topVertex x hi ⟨y, e.symm⟩
  simp only [cellPoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, polygon_apply_of_forall_ne h,
    mul_zero, add_zero, Pi.single_apply, B.induced.injective.eq_iff]

theorem continuous_turn : Continuous (B.turn x) := by
  unfold turn
  fun_prop

theorem continuous_coord : Continuous (B.coord x) := by
  have := B.continuous_turn x
  unfold coord
  fun_prop

theorem continuous_cellPoint : Continuous (B.cellPoint x) := by
  have h₁ := B.continuous_turn x
  have h₂ := continuous_polygon (B.topVertex x) (B.topSteps x)
  unfold cellPoint
  fun_prop

theorem coord_mapsTo : MapsTo (B.coord x) (B.domain x) (Icc 0 1 ×ˢ Icc 0 1) := by
  rintro ⟨u, s⟩ ⟨hu, hs⟩
  obtain ⟨h₀, h₁⟩ := B.turn_mem x u
  have hw : (0 : ℝ) < B.topSteps x + 1 := by positivity
  have hu₁ : u / (B.topSteps x + 1) ≤ 1 := (div_le_one hw).2 hu.2
  have hu₀ : 0 ≤ u / (B.topSteps x + 1) := div_nonneg hu.1 hw.le
  refine ⟨⟨?_, ?_⟩, hs⟩ <;> simp only [coord] <;> nlinarith [hs.1, hs.2]

theorem coord_surjOn : SurjOn (B.coord x) (B.domain x) (Icc 0 1 ×ˢ Icc 0 1) := by
  rintro ⟨r, s⟩ ⟨hr, hs⟩
  have hw : (0 : ℝ) ≤ B.topSteps x + 1 := by positivity
  have h0 : (B.coord x (0, s)).1 = 0 := by
    simp [coord, B.turn_of_le x (Nat.cast_nonneg (α := ℝ) _)]
  have h1 : (B.coord x (B.topSteps x + 1, s)).1 = 1 := by
    have : B.turn x (B.topSteps x + 1) = 1 := B.turn_of_ge x (by
      have : (B.turnStep x : ℝ) ≤ B.topSteps x := by exact_mod_cast B.turnStep_le_topSteps x
      linarith)
    simp only [coord, this]
    rw [div_self (by positivity)]
    ring
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc hw
    (continuous_fst.comp ((B.continuous_coord x).comp (continuous_id.prodMk continuous_const))
      ).continuousOn (show r ∈ Icc ((B.coord x (0, s)).1) ((B.coord x (B.topSteps x + 1, s)).1) by
      rwa [h0, h1])
  exact ⟨(u, s), ⟨hu, hs⟩, Prod.ext he rfl⟩

/-- Over one edge the points of the band are those of the square. -/
theorem cellPoint_eq_iff {a a' : ℝ × ℝ} (ha : a ∈ B.domain x) (ha' : a' ∈ B.domain x) :
    B.cellPoint x a = B.cellPoint x a' ↔ B.coord x a = B.coord x a' := by
  obtain ⟨u, s⟩ := a
  obtain ⟨u', s'⟩ := a'
  obtain ⟨hu, hs⟩ := ha
  obtain ⟨hu', hs'⟩ := ha'
  have hne : σ x ≠ x := B.induced.apply_ne x
  constructor
  · intro h
    have e₁ := congrFun h (b x)
    have e₂ := congrFun h (b (σ x))
    simp only [B.cellPoint_boundary, if_true, if_neg hne, if_neg hne.symm, mul_zero, mul_one,
      add_zero, zero_add] at e₁ e₂
    have es : s = s' := by linarith
    subst es
    have hpos : 0 < 1 - s / 2 := by linarith [hs.2]
    have et : B.turn x u = B.turn x u' := mul_left_cancel₀ hpos.ne' e₂
    simp only [coord, et, Prod.mk.injEq, and_true]
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp
    have htop : polygon (B.topVertex x) (B.topSteps x) (u - B.turn x u) =
        polygon (B.topVertex x) (B.topSteps x) (u' - B.turn x u') := by
      simp only [cellPoint, ← et] at h
      refine smul_right_injective (V → ℝ) (half_pos hs0).ne' ?_
      simpa [← et] using h
    suffices u = u' by rw [this]
    have hk : (B.turnStep x : ℝ) ≤ B.topSteps x := by exact_mod_cast B.turnStep_le_topSteps x
    obtain ⟨hs₀, hs₁⟩ := B.start_mem x
    obtain ⟨hs₂, hs₃⟩ := B.start_mem (σ x)
    rcases le_or_gt u (B.turnStep x : ℝ) with h₁ | h₁
    · rw [B.turn_of_le x h₁] at et
      have h₁' : u' ≤ B.turnStep x := by
        by_contra hlt
        rcases le_total u' (B.turnStep x + 1 : ℝ) with h₂ | h₂
        · rw [B.turn_of_mem x (not_le.1 hlt).le h₂] at et; linarith
        · rw [B.turn_of_ge x h₂] at et; linarith
      rw [← et, B.turn_of_le x h₁, sub_zero, sub_zero, B.top_eq_left x hu.1 h₁,
        B.top_eq_left x hu'.1 h₁'] at htop
      have hkl : (B.turnStep x : ℝ) + B.start x ≤ (B.fan x).len := by
        exact_mod_cast (show B.turnStep x + B.start x ≤ (B.fan x).len by
          simp only [turnStep]; omega)
      have := polygon_injOn (B.fan x).injOn (add_nonneg hu.1 (Nat.cast_nonneg _))
        (by linarith) (by linarith) htop
      linarith
    rcases le_or_gt (B.turnStep x + 1 : ℝ) u with h₂ | h₂
    · rw [B.turn_of_ge x h₂] at et
      have h₂' : B.turnStep x + 1 ≤ u' := by
        by_contra hlt
        rcases le_total u' (B.turnStep x : ℝ) with h₃ | h₃
        · rw [B.turn_of_le x h₃] at et; linarith
        · rw [B.turn_of_mem x h₃ (not_le.1 hlt).le] at et; linarith
      have hN : (B.topSteps x : ℝ) = B.turnStep x + (B.start (σ x) - 1 : ℕ) := by
        rw [topSteps, Nat.cast_add]
      rw [← et, B.turn_of_ge x h₂, show u - 1 = (u - 1 - B.turnStep x) + B.turnStep x by ring,
        show u' - 1 = (u' - 1 - B.turnStep x) + B.turnStep x by ring,
        B.top_eq_right x (by linarith) (by linarith [hu.2]),
        B.top_eq_right x (by linarith) (by linarith [hu'.2])] at htop
      have hkl : ((B.start (σ x) - 1 : ℕ) : ℝ) + 1 ≤ (B.fan (σ x)).len := by
        exact_mod_cast (show B.start (σ x) - 1 + 1 ≤ (B.fan (σ x)).len by omega)
      have := polygon_injOn (B.fan (σ x)).injOn (by linarith)
        (by linarith [hu.2]) (by linarith [hu'.2]) htop
      linarith
    · rw [B.turn_of_mem x h₁.le h₂.le] at et
      rcases le_or_gt u' (B.turnStep x : ℝ) with h₃ | h₃
      · rw [B.turn_of_le x h₃] at et; linarith
      rcases le_or_gt (B.turnStep x + 1 : ℝ) u' with h₄ | h₄
      · rw [B.turn_of_ge x h₄] at et; linarith
      rw [B.turn_of_mem x h₃.le h₄.le] at et
      linarith
  · intro h
    simp only [coord, Prod.mk.injEq] at h
    obtain ⟨h, rfl⟩ := h
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · simp only [cellPoint] at h ⊢
      simp only [sub_zero, one_mul, zero_mul, add_zero] at h
      simp [h]
    have : StrictMono fun v : ℝ =>
        (1 - s) * B.turn x v + s * (v / (B.topSteps x + 1)) := fun v v' hv => by
      have h₁ : (1 - s) * B.turn x v ≤ (1 - s) * B.turn x v' :=
        mul_le_mul_of_nonneg_left (B.turn_mono x hv.le) (by linarith [hs.2])
      have h₂ : s * (v / (B.topSteps x + 1)) < s * (v' / (B.topSteps x + 1)) :=
        mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hv (by positivity)) hs0
      exact add_lt_add_of_le_of_lt h₁ h₂
    rw [this.injective h]

/-- The square at the coordinates of a time and level. -/
theorem square_coord {a : ℝ × ℝ} (ha : a ∈ B.domain x) :
    B.square x (B.coord x a) = B.cellPoint x a :=
  have hex : ∃ a' ∈ B.domain x, B.coord x a' = B.coord x a := ⟨a, ha, rfl⟩
  (B.cellPoint_eq_iff x (Function.invFunOn_mem hex) ha).2 (Function.invFunOn_eq hex)

/-- A point of a square is the point of some time at its level. -/
theorem exists_coord {z : ℝ × ℝ} (hz : z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1) :
    ∃ a ∈ B.domain x, B.coord x a = z ∧ a.2 = z.2 ∧ B.square x z = B.cellPoint x a := by
  obtain ⟨a, ha, rfl⟩ := B.coord_surjOn x hz
  exact ⟨a, ha, rfl, rfl, B.square_coord x ha⟩

/-- **The square is continuous.** -/
theorem continuousOn_square : ContinuousOn (B.square x) (Icc 0 1 ×ˢ Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have : CompactSpace (B.domain x) :=
    isCompact_iff_compactSpace.1 (isCompact_Icc.prod isCompact_Icc)
  let f : B.domain x → ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := (B.coord_mapsTo x).restrict
  have hf : Continuous f := ((B.continuous_coord x).comp continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective f := fun ⟨z, hz⟩ => by
    obtain ⟨a, ha, e⟩ := B.coord_surjOn x hz
    exact ⟨⟨a, ha⟩, Subtype.ext e⟩
  rw [(hf.isClosedMap.isQuotientMap hf hsurj).continuous_iff]
  exact ((B.continuous_cellPoint x).comp continuous_subtype_val).congr fun a =>
    (B.square_coord x a.2).symm

/-- At the first end the side is straight. -/
theorem square_left {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    B.square x (0, s) =
      (1 - s / 2) • Pi.single (b x) (1 : ℝ) + (s / 2) • Pi.single (B.chosen x) 1 := by
  have ht : B.turn x 0 = 0 := B.turn_of_le x (Nat.cast_nonneg _)
  have h := B.square_coord x (a := (0, s)) ⟨⟨le_rfl, by positivity⟩, hs⟩
  rw [show B.coord x (0, s) = (0, s) by simp [coord, ht]] at h
  rw [h, cellPoint]
  simp only [ht, sub_zero, one_smul, zero_smul, add_zero,
    B.top_eq_left x le_rfl (Nat.cast_nonneg _), zero_add]
  rw [polygon_eq (B.start_mem x).2.le le_rfl (by linarith) (by exact_mod_cast (B.start_mem x).2.le)]
  simp [chosen]

/-- At the second end it is the side of the next square. -/
theorem square_right {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    B.square x (1, s) = B.square (σ x) (0, s) := by
  rw [B.square_left (σ x) hs]
  obtain ⟨hs₂, hs₃⟩ := B.start_mem (σ x)
  have hk : (B.turnStep x : ℝ) ≤ B.topSteps x := by exact_mod_cast B.turnStep_le_topSteps x
  have ht : B.turn x (B.topSteps x + 1) = 1 := B.turn_of_ge x (by linarith)
  have h := B.square_coord x (a := ((B.topSteps x : ℝ) + 1, s))
    ⟨⟨by positivity, le_rfl⟩, hs⟩
  rw [show B.coord x ((B.topSteps x : ℝ) + 1, s) = (1, s) by
    simp only [coord, ht, Prod.mk.injEq, and_true]
    rw [div_self (by positivity)]
    ring] at h
  rw [h, cellPoint]
  simp only [ht, sub_self, zero_smul, zero_add, one_smul, add_sub_cancel_right]
  rw [show (B.topSteps x : ℝ) = ((B.start (σ x) - 1 : ℕ) : ℝ) + B.turnStep x by
      rw [topSteps, Nat.cast_add, add_comm],
    B.top_eq_right x (Nat.cast_nonneg _) le_rfl,
    polygon_eq (i := B.start (σ x)) hs₃.le (by rw [Nat.cast_sub hs₂]; simp)
      (by rw [Nat.cast_sub hs₂]; simp) (by
        rw [Nat.cast_sub hs₂]; simpa using (show (B.start (σ x) : ℝ) ≤ (B.fan (σ x)).len by exact_mod_cast hs₃.le))]
  rw [Nat.cast_sub hs₂]
  simp [chosen]

/-- The bottom is the edge. -/
theorem square_bottom {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    B.square x (r, 0) = (1 - r) • Pi.single (b x) (1 : ℝ) + r • Pi.single (b (σ x)) 1 := by
  have hk : (B.turnStep x : ℝ) ≤ B.topSteps x := by exact_mod_cast B.turnStep_le_topSteps x
  have hk₀ := Nat.cast_nonneg (α := ℝ) (B.turnStep x)
  have ht : B.turn x (B.turnStep x + r) = r := by
    rw [B.turn_of_mem x (by linarith [hr.1]) (by linarith [hr.2])]; ring
  have h := B.square_coord x (a := ((B.turnStep x : ℝ) + r, 0))
    ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, le_rfl, zero_le_one⟩
  rw [show B.coord x ((B.turnStep x : ℝ) + r, 0) = (r, 0) by simp [coord, ht]] at h
  rw [h, cellPoint]
  simp [ht]

/-- **Squares meet only in their common sides.** -/
theorem square_eq_iff {x' : X} {z z' : ℝ × ℝ} (hz : z ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1)
    (hz' : z' ∈ Icc 0 1 ×ˢ Icc (0 : ℝ) 1) :
    B.square x z = B.square x' z' ↔ (x = x' ∧ z = z') ∨
      (x' = σ x ∧ z.1 = 1 ∧ z'.1 = 0 ∧ z.2 = z'.2) ∨
      (x = σ x' ∧ z.1 = 0 ∧ z'.1 = 1 ∧ z.2 = z'.2) := by
  constructor
  swap
  · rcases z with ⟨r, s⟩
    rcases z' with ⟨r', s'⟩
    rintro (⟨rfl, e⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · rw [e]
    · exact B.square_right x hz.2
    · exact (B.square_right x' hz.2).symm
  intro h
  obtain ⟨⟨u, s⟩, ha, rfl, -, hsq⟩ := B.exists_coord x hz
  obtain ⟨⟨u', s'⟩, ha', rfl, -, hsq'⟩ := B.exists_coord x' hz'
  rw [hsq, hsq'] at h
  obtain ⟨hu, hs⟩ := ha
  obtain ⟨hu', hs'⟩ := ha'
  have hb := fun y => congrFun h (b y)
  simp only [B.cellPoint_boundary] at hb
  obtain ⟨t₀, t₁⟩ := B.turn_mem x u
  obtain ⟨t₀', t₁'⟩ := B.turn_mem x' u'
  have hpos : 0 < 1 - s / 2 := by linarith [hs.2]
  have hne := B.induced.apply_ne x
  have hne' := B.induced.apply_ne x'
  by_cases hxx : x = x'
  · subst hxx
    exact .inl ⟨rfl, (B.cellPoint_eq_iff x ⟨hu, hs⟩ ⟨hu', hs'⟩).1 h⟩
  -- otherwise both points are on the common side
  have side : ∀ {x₁ : X} {u₁ s₁ : ℝ} {u₂ s₂ : ℝ},
      (u₁, s₁) ∈ B.domain x₁ → (u₂, s₂) ∈ B.domain (σ x₁) →
      B.cellPoint x₁ (u₁, s₁) = B.cellPoint (σ x₁) (u₂, s₂) →
      B.turn x₁ u₁ = 1 → B.turn (σ x₁) u₂ = 0 → s₁ = s₂ →
      (B.coord x₁ (u₁, s₁)).1 = 1 ∧ (B.coord (σ x₁) (u₂, s₂)).1 = 0 := by
    rintro x₁ u₁ s₁ u₂ s₂ ⟨hu₁, hs₁⟩ ⟨hu₂, -⟩ h e₁ e₂ rfl
    rcases eq_or_lt_of_le hs₁.1 with rfl | hs0
    · simp [coord, e₁, e₂]
    have h₂ : u₂ ≤ B.turnStep (σ x₁) := by
      by_contra hlt
      rcases le_total u₂ (B.turnStep (σ x₁) + 1 : ℝ) with h' | h'
      · rw [B.turn_of_mem _ (not_le.1 hlt).le h'] at e₂; linarith
      · rw [B.turn_of_ge _ h'] at e₂; linarith
    have h₁ : B.turnStep x₁ + 1 ≤ u₁ := by
      by_contra hlt
      rcases le_total u₁ (B.turnStep x₁ : ℝ) with h' | h'
      · rw [B.turn_of_le _ h'] at e₁; linarith
      · rw [B.turn_of_mem _ h' (not_le.1 hlt).le] at e₁; linarith
    obtain ⟨hs₂, hs₃⟩ := B.start_mem (σ x₁)
    have hN : (B.topSteps x₁ : ℝ) = B.turnStep x₁ + (B.start (σ x₁) - 1 : ℕ) := by
      rw [topSteps, Nat.cast_add]
    simp only [cellPoint, e₁, e₂, sub_self, zero_smul, zero_add, one_smul, sub_zero,
      add_zero] at h
    have htop := smul_right_injective (V → ℝ) (half_pos hs0).ne' (add_left_cancel h)
    rw [show u₁ - 1 = (u₁ - 1 - B.turnStep x₁) + B.turnStep x₁ by ring,
      B.top_eq_right x₁ (by linarith) (by linarith [hu₁.2]),
      B.top_eq_left (σ x₁) hu₂.1 h₂] at htop
    have hkl : ((B.start (σ x₁) - 1 : ℕ) : ℝ) + 1 = B.start (σ x₁) := by
      rw [Nat.cast_sub hs₂]; simp
    have hlen : (B.start (σ x₁) : ℝ) + B.turnStep (σ x₁) ≤ (B.fan (σ x₁)).len := by
      exact_mod_cast (show B.start (σ x₁) + B.turnStep (σ x₁) ≤ (B.fan (σ x₁)).len by
        simp only [turnStep]; omega)
    have := polygon_injOn (B.fan (σ x₁)).injOn (by linarith) (by linarith [hu₁.2])
      (by linarith) htop
    have hu₂0 : u₂ = 0 := by linarith [hu₁.2, hu₂.1]
    have hu₁N : u₁ = B.topSteps x₁ + 1 := by linarith [hu₁.2]
    subst hu₂0 hu₁N
    simp only [coord, e₁, e₂]
    rw [div_self (by positivity)]
    constructor <;> ring_nf
  have hx := hb x
  have hsx := hb (σ x)
  simp only [if_true, if_neg hne, if_neg hne.symm, if_neg hxx, mul_zero, mul_one, add_zero,
    zero_add] at hx hsx
  by_cases hxs : x = σ x'
  · subst hxs
    have hh : σ (σ x') ≠ x' := B.induced.apply_apply_ne x'
    simp only [if_true, if_neg hne, if_neg hh, mul_zero, add_zero, mul_one] at hx hsx
    have e₁ : B.turn (σ x') u = 0 := (mul_eq_zero.1 hsx).resolve_left hpos.ne'
    have hx' := hb x'
    simp only [if_true, if_neg hne'.symm, if_neg hh.symm, mul_zero, mul_one, add_zero] at hx'
    have e₂ : B.turn x' u' = 1 := by
      have := (mul_eq_zero.1 hx'.symm).resolve_left (by linarith [hs'.2])
      linarith
    rw [e₁, e₂] at hx
    have es : s = s' := by linarith
    exact .inr (.inr ⟨rfl, (side ⟨hu', hs'⟩ ⟨hu, hs⟩ h.symm e₂ e₁ es.symm).2,
      (side ⟨hu', hs'⟩ ⟨hu, hs⟩ h.symm e₂ e₁ es.symm).1, es⟩)
  simp only [if_neg hxs, mul_zero] at hx
  have e₁ : B.turn x u = 1 := by
    have := (mul_eq_zero.1 hx).resolve_left hpos.ne'
    linarith
  rw [e₁, mul_one] at hsx
  by_cases hsx' : σ x = x'
  · subst hsx'
    simp only [if_true, if_neg hne'.symm, mul_one, mul_zero, add_zero] at hsx
    have hxx' := hb (σ (σ x))
    simp only [if_true, if_neg hne', if_neg (B.induced.apply_apply_ne x), e₁, mul_zero,
      mul_one, add_zero, zero_add] at hxx'
    have e₂ : B.turn (σ x) u' = 0 := (mul_eq_zero.1 hxx'.symm).resolve_left (by linarith [hs'.2])
    rw [e₂] at hsx
    have es : s = s' := by linarith
    exact .inr (.inl ⟨rfl, (side ⟨hu, hs⟩ ⟨hu', hs'⟩ h e₁ e₂ es).1,
      (side ⟨hu, hs⟩ ⟨hu', hs'⟩ h e₁ e₂ es).2, es⟩)
  · simp only [if_neg hsx', if_neg fun e => hxx (σ.injective e), mul_zero, add_zero] at hsx
    linarith

end Collar

end FinePattern

end
