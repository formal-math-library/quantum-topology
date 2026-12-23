/-
The points where the edges leaving the boundary cross the middle of the band.
-/
import Canon.Lemmas.Combinatorics.FinePattern.Band.Cover
import Canon.Lemmas.Combinatorics.FinePattern.Band.CliqueComplex
import Canon.Lemmas.Triangulation.Truncation

/-!
# Spots

The middle of the band crosses the edges that leave the boundary.  These spots follow each other
along every square: between two of them the middle is straight, and the first spot of a square is
that of the chosen edge at its corner.

## Main definitions and results

* `FinePattern.Collar.Spot`, `FinePattern.Collar.edgeAt`, `FinePattern.Collar.spotTime`,
  `FinePattern.Collar.spotStop`, `FinePattern.Collar.spotSucc`.
* `FinePattern.Collar.cellPoint_step`, `FinePattern.Collar.coord_half_step`: straight steps.
* `FinePattern.Collar.square_step`: a step of the middle, read in time.
* `FinePattern.Collar.square_spot`: the point at a spot.
* `FinePattern.Collar.exists_spot`: each time of a square is in the step from a spot.
-/

noncomputable section

open Set
open AbstractSimplicialComplex (crossPoint)

namespace FinePattern.Collar

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {X : Type} {b : X → V}
  {σ : Equiv.Perm X} (B : Collar G b σ)

/-- The edge across the middle of a square after some steps. -/
def edgeAt (x : X) (i : ℕ) : V × V :=
  if i ≤ B.turnStep x then (b x, B.topVertex x i) else (b (σ x), B.topVertex x (i - 1))

/-- The crossings of one square before its last. -/
def Spot : Type := Σ x : X, Fin (B.topSteps x + 1)

instance [Finite X] : Finite B.Spot := inferInstanceAs (Finite (Σ x : X, Fin (B.topSteps x + 1)))

variable (x : X) {i : ℕ}

/-- At a whole time the turn is made or not begun. -/
theorem turn_natCast (i : ℕ) : B.turn x i = if i ≤ B.turnStep x then 0 else 1 := by
  split_ifs with h
  · exact B.turn_of_le x (by exact_mod_cast h)
  · exact B.turn_of_ge x (by exact_mod_cast not_le.1 h)

/-- The second end is off the boundary. -/
theorem edgeAt_snd (hi : i ≤ B.topSteps x + 1) : (B.edgeAt x i).2 ∉ range b := by
  unfold edgeAt
  split_ifs with h
  · exact B.notMem_range_topVertex x (h.trans (B.turnStep_le_topSteps x))
  · exact B.notMem_range_topVertex x (by omega)

/-- The first end is on the boundary. -/
theorem edgeAt_fst (i : ℕ) : (B.edgeAt x i).1 ∈ range b := by
  unfold edgeAt
  split_ifs
  · exact ⟨x, rfl⟩
  · exact ⟨σ x, rfl⟩

/-- Over the edge the top is the same from both ends. -/
theorem adj_right (hi : B.turnStep x ≤ i) (hi' : i ≤ B.topSteps x) :
    G.Adj (b (σ x)) (B.topVertex x i) := by
  obtain ⟨h₀, h₁⟩ := B.start_mem (σ x)
  rw [B.topVertex_of_ge x hi]
  exact (B.fan (σ x)).adj_center (by simp only [topSteps] at hi'; omega)

/-- Before the turn the top is joined to the first corner. -/
theorem adj_left (hi : i ≤ B.turnStep x) : G.Adj (b x) (B.topVertex x i) := by
  obtain ⟨h₀, h₁⟩ := B.start_mem x
  rw [topVertex, if_pos hi]
  exact (B.fan x).adj_center (by simp only [turnStep] at hi; omega)

/-- A crossed edge is an edge. -/
theorem adj_edgeAt (hi : i ≤ B.topSteps x + 1) : G.Adj (B.edgeAt x i).1 (B.edgeAt x i).2 := by
  unfold edgeAt
  split_ifs with h
  exacts [B.adj_left x h, B.adj_right x (by omega) (by omega)]

/-- The top runs along edges. -/
theorem adj_top (hi : i < B.topSteps x) : G.Adj (B.topVertex x i) (B.topVertex x (i + 1)) := by
  obtain ⟨h₀, h₁⟩ := B.start_mem x
  obtain ⟨h₂, h₃⟩ := B.start_mem (σ x)
  rcases lt_or_ge i (B.turnStep x) with h | h
  · rw [topVertex, topVertex, if_pos h.le, if_pos (show i + 1 ≤ B.turnStep x from h), ← add_assoc]
    exact (B.fan x).adj _ (by simp only [turnStep] at h; omega)
  · rw [B.topVertex_of_ge x h, B.topVertex_of_ge x (h.trans (Nat.le_succ i)),
      show 1 + (i + 1 - B.turnStep x) = 1 + (i - B.turnStep x) + 1 by omega]
    exact (B.fan (σ x)).adj _ (by simp only [topSteps] at hi; omega)

/-- **Two consecutive crossed edges are in one triangle**, with an end in common. -/
theorem edgeAt_succ (hi : i ≤ B.topSteps x) :
    ((B.edgeAt x i).1 = (B.edgeAt x (i + 1)).1 ∨ (B.edgeAt x i).2 = (B.edgeAt x (i + 1)).2) ∧
      ({(B.edgeAt x i).1, (B.edgeAt x i).2, (B.edgeAt x (i + 1)).1, (B.edgeAt x (i + 1)).2} :
        Finset V) ∈ cliques G := by
  have hσ : G.Adj (b x) (b (σ x)) := (B.induced.adj_iff _ _).2 (.inl rfl)
  have tri : ∀ p q r, G.Adj p q → G.Adj q r → G.Adj p r → ({p, q, r} : Finset V) ∈ cliques G :=
    fun p q r h₁ h₂ h₃ => ⟨Finset.card_le_three, by simp [SimpleGraph.isClique_insert, h₁, h₂, h₃]⟩
  unfold edgeAt
  rcases lt_trichotomy i (B.turnStep x) with h | rfl | h
  · rw [if_pos h.le, if_pos (Nat.succ_le_iff.2 h)]
    refine ⟨.inl rfl, ?_⟩
    convert tri _ _ _ (B.adj_left x h.le) (B.adj_top x (h.trans_le (B.turnStep_le_topSteps x)))
      (B.adj_left x h) using 1
    grind
  · rw [if_pos le_rfl, if_neg (by omega), Nat.add_sub_cancel]
    refine ⟨.inr rfl, ?_⟩
    convert tri _ _ _ hσ (B.adj_right x le_rfl hi) (B.adj_left x le_rfl) using 1
    grind
  · rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
    refine ⟨.inl rfl, ?_⟩
    have ht := B.adj_top x (i := i - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at ht
    convert tri _ _ _ (B.adj_right x (i := i - 1) (by omega) (by omega)) ht
      (B.adj_right x h.le hi) using 1
    grind

/-- A time and level of the domain on a crossed edge. -/
theorem mem_domain_natCast (hi : i ≤ B.topSteps x + 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ((i : ℝ), s) ∈ B.domain x :=
  ⟨⟨Nat.cast_nonneg _, show (i : ℝ) ≤ (B.topSteps x : ℝ) + 1 by exact_mod_cast hi⟩, hs⟩

/-- The point at a level on a crossed edge. -/
theorem cellPoint_natCast (hi : i ≤ B.topSteps x + 1) (s : ℝ) :
    B.cellPoint x ((i : ℝ), s) = crossPoint (1 - s / 2) (B.edgeAt x i) := by
  have hk : (B.turnStep x : ℝ) ≤ B.topSteps x := by exact_mod_cast B.turnStep_le_topSteps x
  unfold edgeAt crossPoint
  rw [cellPoint]
  simp only [B.turn_natCast x i, sub_sub_cancel]
  split_ifs with h
  · rw [polygon_eq (h.trans (B.turnStep_le_topSteps x)) (by simp) (by linarith)
      (by rw [sub_zero]; exact_mod_cast h.trans (B.turnStep_le_topSteps x))]
    simp
  · rw [polygon_eq (i := i - 1) (by omega) (by rw [Nat.cast_sub (by omega)]; simp)
      (by rw [Nat.cast_sub (by omega)]; simp) (by
        have : (i : ℝ) ≤ B.topSteps x + 1 := by exact_mod_cast hi
        linarith), Nat.cast_sub (by omega)]
    simp

/-- The point where an edge crosses the middle. -/
theorem cellPoint_half (hi : i ≤ B.topSteps x + 1) :
    B.cellPoint x ((i : ℝ), 1 / 2) = crossPoint (3 / 4) (B.edgeAt x i) := by
  rw [B.cellPoint_natCast x hi]
  norm_num

/-- In a step the time spent on the edge is straight. -/
theorem turn_step (i : ℕ) {u : ℝ} (h₁ : (i : ℝ) ≤ u) (h₂ : u ≤ i + 1) :
    B.turn x u = (1 - (u - i)) * B.turn x i + (u - i) * B.turn x (i + 1 : ℕ) := by
  rw [B.turn_natCast x i, B.turn_natCast x (i + 1)]
  rcases lt_trichotomy i (B.turnStep x) with h | rfl | h
  · have : (i : ℝ) + 1 ≤ B.turnStep x := by exact_mod_cast h
    rw [B.turn_of_le x (by linarith), if_pos h.le, if_pos (Nat.succ_le_iff.2 h)]
    ring
  · rw [B.turn_of_mem x h₁ h₂, if_pos le_rfl, if_neg (by omega)]
    ring
  · have : (B.turnStep x : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [B.turn_of_ge x (by linarith), if_neg (by omega), if_neg (by omega)]
    ring

/-- **Between two crossed edges a level is straight.** -/
theorem cellPoint_step (hi : i ≤ B.topSteps x) (s : ℝ) {u : ℝ} (h₁ : (i : ℝ) ≤ u)
    (h₂ : u ≤ i + 1) :
    B.cellPoint x (u, s) = (1 - (u - i)) • B.cellPoint x ((i : ℝ), s) +
      (u - i) • B.cellPoint x (((i + 1 : ℕ) : ℝ), s) := by
  have htop : polygon (B.topVertex x) (B.topSteps x) (u - B.turn x u) =
      (1 - (u - i)) • polygon (B.topVertex x) (B.topSteps x) ((i : ℝ) - B.turn x i) +
        (u - i) • polygon (B.topVertex x) (B.topSteps x)
          (((i + 1 : ℕ) : ℝ) - B.turn x (i + 1 : ℕ)) := by
    rw [B.turn_natCast x i, B.turn_natCast x (i + 1)]
    have hi' : (i : ℝ) ≤ B.topSteps x := by exact_mod_cast hi
    rcases lt_trichotomy i (B.turnStep x) with h | rfl | h
    · have hN : (i : ℝ) + 1 ≤ B.topSteps x := by
        exact_mod_cast h.trans_le (B.turnStep_le_topSteps x)
      have hk : (i : ℝ) + 1 ≤ B.turnStep x := by exact_mod_cast h
      rw [B.turn_of_le x (by linarith), if_pos h.le, if_pos (Nat.succ_le_iff.2 h)]
      simp only [sub_zero, Nat.cast_add, Nat.cast_one]
      rw [polygon_eq hi h₁ h₂ (by linarith), polygon_eq hi le_rfl (by linarith) hi',
        polygon_eq hi (t := (i : ℝ) + 1) (by linarith) le_rfl hN]
      simp
    · rw [B.turn_of_mem x h₁ h₂, if_pos le_rfl, if_neg (by omega), sub_sub_cancel]
      simp [← add_smul]
    · have hk : (B.turnStep x : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [B.turn_of_ge x (by linarith), if_neg (by omega), if_neg (by omega)]
      have hc : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub (by omega)]; simp
      simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      rw [polygon_eq (i := i - 1) (t := u - 1) (by omega) (by linarith) (by linarith)
          (by linarith [show (i : ℝ) ≤ B.topSteps x from hi']),
        polygon_eq (i := i - 1) (t := (i : ℝ) - 1) (by omega) (by linarith) (by linarith)
          (by linarith),
        polygon_eq (i := i - 1) (t := (i : ℝ)) (by omega) (by linarith) (by linarith) hi',
        hc]
      simp
  simp only [cellPoint]
  rw [htop, B.turn_step x i h₁ h₂]
  simp only [smul_add, smul_smul, sub_smul, add_smul, one_smul]
  module

/-- The coordinate in the middle is straight on each step. -/
theorem coord_half_step (i : ℕ) {u : ℝ} (h₁ : (i : ℝ) ≤ u) (h₂ : u ≤ i + 1) :
    (B.coord x (u, 1 / 2)).1 = (1 - (u - i)) * (B.coord x ((i : ℝ), 1 / 2)).1 +
      (u - i) * (B.coord x (((i + 1 : ℕ) : ℝ), 1 / 2)).1 := by
  simp only [coord, B.turn_step x i h₁ h₂, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- The time of a crossing. -/
def timeAt (i : ℕ) : ℝ := (B.coord x ((i : ℝ), 1 / 2)).1

/-- Crossings follow each other forward. -/
theorem timeAt_lt_succ (i : ℕ) : B.timeAt x i < B.timeAt x (i + 1) := by
  have h : (0 : ℝ) < B.topSteps x + 1 := by positivity
  have h₁ := B.turn_mono x (show (i : ℝ) ≤ ((i + 1 : ℕ) : ℝ) by simp)
  have h₂ : (i : ℝ) / (B.topSteps x + 1) < ((i + 1 : ℕ) : ℝ) / (B.topSteps x + 1) := by
    gcongr
    simp
  simp only [timeAt, coord]
  linarith

/-- Their times increase. -/
theorem timeAt_strictMono : StrictMono (B.timeAt x) :=
  strictMono_nat_of_lt_succ (B.timeAt_lt_succ x)

/-- The first is at the corner. -/
@[simp] theorem timeAt_zero : B.timeAt x 0 = 0 := by
  simp [timeAt, coord, B.turn_of_le x (Nat.cast_nonneg (α := ℝ) (B.turnStep x))]

/-- The last is at the next corner. -/
@[simp] theorem timeAt_last : B.timeAt x (B.topSteps x + 1) = 1 := by
  have h : B.turn x ((B.topSteps x + 1 : ℕ) : ℝ) = 1 := by
    rw [B.turn_natCast, if_neg (by have := B.turnStep_le_topSteps x; omega)]
  simp only [timeAt, coord, h]
  push_cast
  field_simp
  norm_num

/-- Their times are in the square. -/
theorem timeAt_mem (hi : i ≤ B.topSteps x + 1) : B.timeAt x i ∈ Icc (0 : ℝ) 1 :=
  ⟨(B.timeAt_zero x).symm.trans_le ((B.timeAt_strictMono x).monotone (Nat.zero_le i)),
    ((B.timeAt_strictMono x).monotone hi).trans_eq (B.timeAt_last x)⟩

/-- The middle at a crossing. -/
theorem square_timeAt (hi : i ≤ B.topSteps x + 1) :
    B.square x (B.timeAt x i, 1 / 2) = crossPoint (3 / 4) (B.edgeAt x i) := by
  rw [← B.cellPoint_half x hi, ← B.square_coord x
    (B.mem_domain_natCast x hi ⟨by norm_num, by norm_num⟩)]
  rfl

/-- **A step of the middle is straight in time.** -/
theorem square_step (hi : i ≤ B.topSteps x) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    B.square x ((1 - r) * B.timeAt x i + r * B.timeAt x (i + 1), 1 / 2) =
      (1 - r) • crossPoint (3 / 4) (B.edgeAt x i) +
        r • crossPoint (3 / 4) (B.edgeAt x (i + 1)) := by
  have hi' : (i : ℝ) ≤ B.topSteps x := by exact_mod_cast hi
  have hdom : ((i : ℝ) + r, (1 / 2 : ℝ)) ∈ B.domain x :=
    ⟨⟨by linarith [hr.1, Nat.cast_nonneg (α := ℝ) i], by linarith [hr.2]⟩,
      by norm_num, by norm_num⟩
  have hc := B.coord_half_step x i (u := (i : ℝ) + r) (by linarith [hr.1]) (by linarith [hr.2])
  rw [add_sub_cancel_left] at hc
  rw [show ((1 - r) * B.timeAt x i + r * B.timeAt x (i + 1), (1 / 2 : ℝ)) =
      B.coord x ((i : ℝ) + r, 1 / 2) from Prod.ext hc.symm rfl,
    B.square_coord x hdom, B.cellPoint_step x hi _ (by linarith [hr.1]) (by linarith [hr.2]),
    add_sub_cancel_left, B.cellPoint_half x (hi.trans (Nat.le_succ _)),
    B.cellPoint_half x (Nat.succ_le_succ hi)]

/-- The image of a step of the middle is a segment. -/
theorem image_square_step (hi : i ≤ B.topSteps x) :
    B.square x '' (Icc (B.timeAt x i) (B.timeAt x (i + 1)) ×ˢ {1 / 2}) =
      (fun r : ℝ => (1 - r) • crossPoint (3 / 4) (B.edgeAt x i) +
        r • crossPoint (3 / 4) (B.edgeAt x (i + 1))) '' Icc 0 1 := by
  have hd := sub_pos.2 (B.timeAt_lt_succ x i)
  have hu := fun r (hr : r ∈ Icc (0 : ℝ) 1) => B.square_step x hi hr
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    obtain rfl : s = 1 / 2 := hs
    set d := B.timeAt x (i + 1) - B.timeAt x i
    have hr : (t - B.timeAt x i) / d ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 ht.1) hd.le, (div_le_one hd).2 (sub_le_sub_right ht.2 _)⟩
    refine ⟨_, hr, (hu _ hr).symm.trans (congrArg _ (Prod.ext ?_ rfl))⟩
    have : (t - B.timeAt x i) / d * d = t - B.timeAt x i := div_mul_cancel₀ _ hd.ne'
    linarith
  · rintro _ ⟨r, hr, rfl⟩
    exact ⟨_, ⟨⟨by nlinarith [hr.1, hd], by nlinarith [hr.2, hd]⟩, mem_singleton _⟩, hu r hr⟩

/-- Where an edge leaves a corner at a time of the middle. -/
theorem square_germ (hi : i ≤ B.turnStep x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    B.square x (t * B.timeAt x i, t / 2) =
      crossPoint (1 - t / 4) (b x, B.topVertex x i) := by
  have hN : i ≤ B.topSteps x + 1 := by have := B.turnStep_le_topSteps x; omega
  have ht' : t / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have e : B.coord x ((i : ℝ), t / 2) = (t * B.timeAt x i, t / 2) := by
    simp only [timeAt, coord, B.turn_natCast x i, if_pos hi]
    refine Prod.ext ?_ rfl
    show _ = t * _
    ring
  rw [← e, B.square_coord x (B.mem_domain_natCast x hN ht'), B.cellPoint_natCast x hN, edgeAt,
    if_pos hi]
  congr 1
  ring

variable {x}

/-- The time of a spot. -/
def spotTime (s : B.Spot) : ℝ := B.timeAt s.1 s.2.1

/-- The time of the next one, read in the same square. -/
def spotStop (s : B.Spot) : ℝ := B.timeAt s.1 (s.2.1 + 1)

/-- The edge crossed at a spot. -/
def spotEdge (s : B.Spot) : V × V := B.edgeAt s.1 s.2.1

/-- Spots are before the end of the square. -/
theorem spotTime_mem (s : B.Spot) : B.spotTime s ∈ Ico (0 : ℝ) 1 :=
  ⟨(B.timeAt_mem s.1 s.2.2.le).1,
    (B.timeAt_strictMono s.1 s.2.2).trans_eq (B.timeAt_last s.1)⟩

/-- The next one is later. -/
theorem spotTime_lt_stop (s : B.Spot) : B.spotTime s < B.spotStop s := B.timeAt_lt_succ _ _

/-- It is in the square. -/
theorem spotStop_mem (s : B.Spot) : B.spotStop s ∈ Icc (0 : ℝ) 1 := B.timeAt_mem s.1 s.2.2

/-- The point at a spot. -/
theorem square_spot (s : B.Spot) :
    B.square s.1 (B.spotTime s, 1 / 2) = crossPoint (3 / 4) (B.spotEdge s) :=
  B.square_timeAt s.1 s.2.2.le

/-- Spots are determined by their squares and times. -/
theorem spot_ext {s s' : B.Spot} (h₁ : s.1 = s'.1) (h₂ : B.spotTime s = B.spotTime s') :
    s = s' := by
  obtain ⟨x, i⟩ := s
  obtain ⟨x', i'⟩ := s'
  obtain rfl : x = x' := h₁
  obtain rfl : i = i' := Fin.ext ((B.timeAt_strictMono x).injective h₂)
  rfl

/-- The spot at a corner. -/
def seat (x : X) : B.Spot := ⟨x, 0⟩

/-- A seat has time zero. -/
@[simp] theorem spotTime_seat (x : X) : B.spotTime (B.seat x) = 0 := B.timeAt_zero x

open scoped Classical in
/-- The next spot. -/
def spotNext (s : B.Spot) : B.Spot :=
  if h : s.2.1 < B.topSteps s.1 then ⟨s.1, ⟨s.2.1 + 1, Nat.succ_lt_succ h⟩⟩ else B.seat (σ s.1)

/-- **The next spot is in the same square or at the next corner.** -/
theorem spotNext_cases (s : B.Spot) :
    ((B.spotNext s).1 = s.1 ∧ B.spotTime (B.spotNext s) = B.spotStop s ∧ B.spotStop s < 1) ∨
      (B.spotStop s = 1 ∧ (B.spotNext s).1 = σ s.1 ∧ B.spotTime (B.spotNext s) = 0) := by
  by_cases h : s.2.1 < B.topSteps s.1
  · have e : B.spotNext s = ⟨s.1, ⟨s.2.1 + 1, Nat.succ_lt_succ h⟩⟩ := dif_pos h
    rw [e]
    exact .inl ⟨rfl, rfl, (B.timeAt_strictMono s.1 (Nat.succ_lt_succ h)).trans_eq
      (B.timeAt_last s.1)⟩
  · have e : B.spotNext s = B.seat (σ s.1) := dif_neg h
    rw [e]
    refine .inr ⟨?_, rfl, B.spotTime_seat _⟩
    rw [spotStop, show s.2.1 = B.topSteps s.1 by have := s.2.2; omega]
    exact B.timeAt_last _

/-- Different spots have different successors. -/
theorem injective_spotNext : Function.Injective B.spotNext := fun s s' h => by
  have hne : ∀ {s s' : B.Spot}, B.spotTime (B.spotNext s) = B.spotStop s →
      B.spotTime (B.spotNext s') = 0 → B.spotNext s ≠ B.spotNext s' := fun {s s'} e e' he => by
    rw [he, e'] at e
    exact ((B.spotTime_mem s).1.trans_lt (B.spotTime_lt_stop s)).ne e
  rcases B.spotNext_cases s with ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, h₃⟩ <;>
    rcases B.spotNext_cases s' with ⟨h₁', h₂', -⟩ | ⟨h₁', h₂', h₃'⟩
  · have hx : s.1 = s'.1 := h₁.symm.trans ((congrArg Sigma.fst h).trans h₁')
    obtain ⟨x, i⟩ := s
    obtain ⟨x', i'⟩ := s'
    obtain rfl : x = x' := hx
    rw [h, h₂'] at h₂
    obtain rfl : i' = i := Fin.ext (Nat.succ_injective ((B.timeAt_strictMono x).injective h₂))
    rfl
  · exact absurd h (hne h₂ h₃')
  · exact absurd h.symm (hne h₂' h₃)
  · have hx : s.1 = s'.1 := σ.injective (h₂.symm.trans ((congrArg Sigma.fst h).trans h₂'))
    obtain ⟨x, i⟩ := s
    obtain ⟨x', i'⟩ := s'
    obtain rfl : x = x' := hx
    have e : B.spotStop ⟨x, i⟩ = B.spotStop ⟨x, i'⟩ := h₁.trans h₁'.symm
    obtain rfl : i = i' := Fin.ext (Nat.succ_injective ((B.timeAt_strictMono x).injective e))
    rfl

/-- The successor of spots along the boundary. -/
def spotSucc [Finite X] : Equiv.Perm B.Spot :=
  Equiv.ofBijective B.spotNext
    ⟨B.injective_spotNext, Finite.injective_iff_surjective.1 B.injective_spotNext⟩

/-- The successor is the next spot. -/
@[simp] theorem spotSucc_apply [Finite X] (s : B.Spot) : B.spotSucc s = B.spotNext s := rfl

/-- At the end of a step is the next spot. -/
theorem crossPoint_spotNext (s : B.Spot) :
    crossPoint (3 / 4) (B.spotEdge (B.spotNext s)) =
      crossPoint (3 / 4) (B.edgeAt s.1 (s.2.1 + 1)) := by
  rw [← B.square_spot, ← B.square_timeAt s.1 s.2.2, ← spotStop.eq_def]
  rcases B.spotNext_cases s with ⟨h₁, h₂, -⟩ | ⟨h₁, h₂, h₃⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, h₃, B.square_right s.1 ⟨by norm_num, by norm_num⟩]

/-- **Every time of a square is in the step from a spot.** -/
theorem exists_spot (x : X) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ s : B.Spot, s.1 = x ∧ r ∈ Icc (B.spotTime s) (B.spotStop s) := by
  classical
  by_cases h : ∃ i ≤ B.topSteps x, r < B.timeAt x (i + 1)
  · have hi := Nat.find_spec h
    refine ⟨⟨x, ⟨Nat.find h, Nat.lt_succ_of_le hi.1⟩⟩, rfl, ?_, hi.2.le⟩
    show B.timeAt x (Nat.find h) ≤ r
    rcases Nat.eq_zero_or_pos (Nat.find h) with h0 | h0
    · rw [h0, B.timeAt_zero]; exact hr.1
    · by_contra hlt
      have := Nat.find_min h (show Nat.find h - 1 < Nat.find h by omega)
      exact this ⟨by omega, by rw [Nat.sub_add_cancel h0]; exact not_le.1 hlt⟩
  · push Not at h
    refine ⟨⟨x, ⟨B.topSteps x, Nat.lt_succ_self _⟩⟩, rfl, ?_,
      hr.2.trans_eq (B.timeAt_last x).symm⟩
    exact (B.timeAt_lt_succ x _).le.trans (h _ le_rfl)

end FinePattern.Collar

end
