/-
A valid layout of copies of any depth.
-/
import Canon.Lemmas.DiscEmbedding.Good.CopyLabel
import Canon.Lemmas.DiscEmbedding.Good.CopyCompact
import Mathlib.Data.Fintype.Card

/-!
# A valid layout of copies

Given routes in the caps and children avoiding the boxes and collars, the copies named by labels
of depth at most `k`, with offsets read off the clock, form a valid layout: copies of less depth
have a hole at every plumbing where they cover some level, the others small punctures.

## Main definitions

* `DiscEmbedding.CopyRoutes`: the routes.
* `DiscEmbedding.CopyRoutes.layout`: the layout of depth `k`.

## Main results

* `DiscEmbedding.CopyRoutes.isValid_layout`, `isCompact_arc`, `isCompact_path`.
-/

open Set Complex

namespace DiscEmbedding

attribute [local instance] CopyInput.topΩ₀ CopyInput.topΩ₁

theorem squareNorm_sub_le (u v w : ℂ) :
    squareNorm (u - w) ≤ squareNorm (u - v) + squareNorm (v - w) := by
  refine max_le ?_ ?_
  · calc |(u - w).re| ≤ |(u - v).re| + |(v - w).re| := by
          simp only [Complex.sub_re]; exact abs_sub_le _ _ _
      _ ≤ _ := add_le_add (le_max_left _ _) (le_max_left _ _)
  · calc |(u - w).im| ≤ |(u - v).im| + |(v - w).im| := by
          simp only [Complex.sub_im]; exact abs_sub_le _ _ _
      _ ≤ _ := add_le_add (le_max_right _ _) (le_max_right _ _)

theorem squareNorm_sub_comm (u v : ℂ) : squareNorm (u - v) = squareNorm (v - u) := by
  simp [squareNorm, abs_sub_comm]

/-- The point of a ray determines depth and angle. -/
theorem collarPoint_inj {s s' ρ ρ' : ℝ} (hs : s ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2))
    (hs' : s' ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)) (hρ : ρ < 1) (hρ' : ρ' < 1)
    (h : collarPoint s ρ = collarPoint s' ρ') : s = s' ∧ ρ = ρ' := by
  have hn := congrArg norm h
  rw [norm_collarPoint _ hρ.le, norm_collarPoint _ hρ'.le] at hn
  obtain rfl : ρ = ρ' := by linarith
  refine ⟨?_, rfl⟩
  have h0 : ((1 - ρ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 - ρ).ne'
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ h0 h)
  have h1 : ((2 * Real.pi * s : ℝ) : ℂ) = ((2 * Real.pi * s' + n * (2 * Real.pi) : ℝ) : ℂ) := by
    refine mul_right_cancel₀ Complex.I_ne_zero (hn.trans ?_)
    push_cast
    ring
  have h2 : s = s' + n := by
    have := Complex.ofReal_inj.1 h1
    have h3 : 2 * Real.pi * s = 2 * Real.pi * (s' + n) := by rw [this]; ring
    exact mul_left_cancel₀ (by positivity) h3
  have h4 : n = 0 := by
    have l : (n : ℝ) < 1 := by linarith [hs.2, hs'.1]
    have r : (-1 : ℝ) < n := by linarith [hs.1, hs'.2]
    have l' : n < 1 := by exact_mod_cast l
    have r' : -1 < n := by exact_mod_cast r
    omega
  simp [h2, h4]

/-- The point of a torus with given coordinates along and across the curve of half `h`. -/
def torusPoint (h : Bool) (t u : ℝ) : ℂ := if h then ⟨u, t⟩ else ⟨t, u⟩

theorem alongCoord_torusPoint (h : Bool) (t u : ℝ) : alongCoord h (torusPoint h t u) = t := by
  cases h <;> simp [alongCoord, torusPoint]

theorem acrossCoord_torusPoint (h : Bool) (t u : ℝ) : acrossCoord h (torusPoint h t u) = u := by
  cases h <;> simp [acrossCoord, torusPoint]

theorem torusPoint_mem {h : Bool} {t u : ℝ} (ht : t ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2))
    (hu : u ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)) : torusPoint h t u ∈ torusSquare := by
  cases h
  exacts [⟨ht, hu⟩, ⟨hu, ht⟩]

variable {G E : Type*} [Group G] [TopologicalSpace E] [MulAction G E] {A : CopyInput G E}

/-- **Routes** from the boxes and the tori to the collars. -/
structure CopyRoutes (P : PlumbingList A) where
  /-- The route in the cap met at a plumbing. -/
  capRoute : Fin P.n → Set ℂ
  /-- The route in a child from one of its tori. -/
  childRoute : ∀ c, A.J c → Set (A.Ω₁ c)
  /-- The routes in caps are compact. -/
  isCompact_capRoute : ∀ e, IsCompact (capRoute e)
  /-- They stay off the collar. -/
  norm_le : ∀ e, ∀ x ∈ capRoute e, ‖x‖ ≤ 1 - A.δ
  /-- They avoid the boxes. -/
  avoid_box : ∀ e e', P.fromCap e' = P.toCap e → ∀ x ∈ capRoute e,
    A.δ ≤ squareNorm (x - (P.site e').2.1)
  /-- The boxes in one cap are apart. -/
  sep : ∀ e e', P.fromCap e = P.fromCap e' → e ≠ e' →
    2 * A.δ ≤ squareNorm ((P.site e).2.1 - (P.site e').2.1)
  /-- A route joins the side of its box to the collar. -/
  joined_cap : ∀ e, JoinedIn (capRoute e) ((P.site e).2.2.2.1 + (A.δ : ℂ)) (collarPoint 0 A.δ)
  /-- The routes in children are compact. -/
  isCompact_childRoute : ∀ c j, IsCompact (childRoute c j)
  /-- They avoid the curves. -/
  avoid_near : ∀ c j j', ∀ z ∈ torusSquare, z ∈ nearCurves A.δ → A.τ c j' z ∉ childRoute c j
  /-- They avoid the collar. -/
  avoid_collar : ∀ c j, ∀ s, ∀ ρ ∈ Ico 0 A.δ, A.rim c s ρ ∉ childRoute c j
  /-- They hold the inner circle of the collar. -/
  rim_mem : ∀ c j s, A.rim c s A.δ ∈ childRoute c j
  /-- The lines at `1 / 4` are continuous. -/
  continuous_line : ∀ c j h, ContinuousOn (fun t => A.τ c j (torusPoint h t (1 / 4)))
    (Icc 0 (1 / 4))
  /-- They miss the collar. -/
  line_ne_rim : ∀ c j h, ∀ t ∈ Icc (0 : ℝ) (1 / 4), ∀ s, ∀ ρ ∈ Ico 0 A.δ,
    A.rim c s ρ ≠ A.τ c j (torusPoint h t (1 / 4))
  /-- A route joins the lines to the collar. -/
  joined_child : ∀ c j h, JoinedIn (childRoute c j) (A.τ c j (torusPoint h (1 / 4) (1 / 4)))
    (A.rim c 0 A.δ)

namespace CopyRoutes

variable {P : PlumbingList A} (R : CopyRoutes P) (k : ℕ)

/-- A move: a copy of less depth at a plumbing where it covers some level. -/
def MoveCond (u : CapLabel P × Fin P.n) : Prop :=
  u.1.IsReal ∧ u.1.depth < k ∧ P.fromCap u.2 = u.1.cap ∧ 0 < P.covered u.2 (u.1.time / 6)

variable (P) in
/-- The moves of depth below `k`. -/
abbrev MoveIndex : Type := {u : CapLabel P × Fin P.n // MoveCond k u}

variable (P) in
/-- The copies of caps of depth at most `k`. -/
abbrev CapIndex : Type := {i : CapLabel P // i.IsReal ∧ i.depth ≤ k}

variable [Finite A.ι] [∀ c, Finite (A.J c)]

instance : Finite (CapIndex P k) := (CapLabel.finite_setOf_isReal k).to_subtype

instance : Finite (MoveIndex P k) := by
  have h : {u : CapLabel P × Fin P.n | MoveCond k u}.Finite :=
    ((CapLabel.finite_setOf_isReal k).prod (Set.finite_univ : (univ : Set (Fin P.n)).Finite)).subset
      fun u hu => ⟨⟨hu.1, hu.2.1.le⟩, trivial⟩
  exact h.to_subtype

/-- The time of the slot of a move. -/
def moveSlot (u : CapLabel P × Fin P.n) : ℕ :=
  slotTime (P.covered u.2 (u.1.time / 6) - 1) (P.toCap u.2).1.2 (P.toCap u.2).2.2

/-- The time of the rim of a move. -/
def moveRim (u : CapLabel P × Fin P.n) : ℕ :=
  rimTime (P.covered u.2 (u.1.time / 6) - 1) (P.toCap u.2).1.2 (P.toCap u.2).2.2

omit [Finite A.ι] [∀ c, Finite (A.J c)] in
theorem moveSlot_lt_moveRim (u : CapLabel P × Fin P.n) : moveSlot u < moveRim u :=
  slotTime_lt_rimTime _ _ _

variable (P) in
/-- The number of a move. -/
noncomputable def moveNum (u : CapLabel P × Fin P.n) : Fin (Nat.card (MoveIndex P k) + 1) :=
  open Classical in
  if h : MoveCond k u then (Finite.equivFin (MoveIndex P k) ⟨u, h⟩).succ else 0

variable (P) in
/-- The unit of the offsets: all of them are below `A.δ`. -/
noncomputable def unit : ℝ :=
  have := Fintype.ofFinite (MoveIndex P k)
  A.δ / (((Finset.univ.sup fun m : MoveIndex P k => moveRim m.1) + 1) *
    (Nat.card (MoveIndex P k) + 1) * 3 + 1 : ℕ)

variable (P) in
/-- The offset at a time of the field `f` of a move. -/
noncomputable def offset (T : ℕ) (u : CapLabel P × Fin P.n) (f : Fin 3) : ℝ :=
  copyValue (unit P k) (Nat.card (MoveIndex P k) + 1) T (moveNum P k u) f

variable (P) in
/-- The offset of the roots. -/
noncomputable def rootOffset : ℝ :=
  copyValue (unit P k) (Nat.card (MoveIndex P k) + 1) 0 0 0

/-- The offset of a copy of a cap. -/
noncomputable def capOffset : CapLabel P → ℝ
  | .root _ _ => rootOffset P k
  | .dual i e => offset P k (moveSlot (i, e)) (i, e) 1
  | .childCap i e _ => offset P k (moveRim (i, e)) (i, e) 2

/-- The arc of a move in the cap met. -/
def moveArc (e : Fin P.n) (a p : ℝ) : Set ℂ :=
  (fun t : ℝ => (P.site e).2.2.2.1 + sheetFlip (P.site e).2.2.2.2.2 ⟨t, a⟩) '' Icc a A.δ ∪
    (fun t : ℝ => (P.site e).2.2.2.1 + (⟨A.δ, t⟩ : ℂ)) '' Icc (-A.δ) A.δ ∪ R.capRoute e ∪
    Metric.sphere 0 (1 - A.δ) ∪ (fun ρ => collarPoint p ρ) '' Icc p A.δ

/-- The slide of a move in the child of the cap met. -/
def movePath (e : Fin P.n) (p q : ℝ) : Set (A.Ω₁ (P.toCap e).1) :=
  (fun t => A.τ _ (P.toCap e).2.1 (torusPoint (P.toCap e).2.2 t (1 / 4))) '' Icc p (1 / 4) ∪
    R.childRoute _ (P.toCap e).2.1 ∪ (fun ρ => A.rim _ q ρ) '' Icc q A.δ

/-- **The layout of depth `k`.** -/
noncomputable def layout : CopyLayout A where
  CapCopy := CapIndex P k
  StageCopy := (A.ι × Bool) ⊕ MoveIndex P k
  Move := MoveIndex P k
  cap i := i.1.cap
  capPos i := i.1.pos
  capVal i := capOffset k i.1
  stage := Sum.elim id fun m => dualStage (P.toCap m.1.2)
  stagePos := Sum.elim (fun _ => 1) fun m => m.1.1.pos * P.colour m.1.2
  stageVal := Sum.elim (fun _ => rootOffset P k) fun m => offset P k (moveRim m.1) m.1 2
  src m := ⟨m.1.1, m.2.1, m.2.2.1.le⟩
  site m := P.site m.1.2
  r m := offset P k (moveSlot m.1) m.1 0
  p m := offset P k (moveSlot m.1) m.1 1
  q m := offset P k (moveRim m.1) m.1 2
  y₀ _ := 1 / 4
  arc m := R.moveArc m.1.2 (capOffset k m.1.1) (offset P k (moveSlot m.1) m.1 1)
  path m := R.movePath m.1.2 (offset P k (moveSlot m.1) m.1 1) (offset P k (moveRim m.1) m.1 2)
  Small i s j := i.1.depth = k ∧ ∃ e, P.site e = s ∧ P.fromCap e = i.1.cap ∧
    P.toCap e = j.1.cap ∧ j.1.time / 6 < P.covered e (i.1.time / 6) ∧
    j.1.pos ≠ i.1.pos * P.colour e
  a₀ := rootOffset P k
  ε := unit P k / 4

theorem unit_pos : 0 < unit P k := by
  unfold unit
  exact div_pos A.δ_pos.1 (Nat.cast_pos.2 (Nat.succ_pos _))

theorem copyValue_lt_size {T : ℕ} (hT : T = 0 ∨ ∃ m : MoveIndex P k, T ≤ moveRim m.1)
    (i : Fin (Nat.card (MoveIndex P k) + 1)) (f : Fin 3) :
    copyValue (unit P k) (Nat.card (MoveIndex P k) + 1) T i f < A.δ := by
  let := Fintype.ofFinite (MoveIndex P k)
  set T₀ := Finset.univ.sup fun m : MoveIndex P k => moveRim m.1 with hT₀
  have hle : T ≤ T₀ := by
    rcases hT with rfl | ⟨m, hm⟩
    · exact Nat.zero_le _
    · exact hm.trans (Finset.le_sup (f := fun m : MoveIndex P k => moveRim m.1) (Finset.mem_univ m))
  refine (copyValue_le (unit_pos k) hle i f).trans_lt ?_
  have hu : unit P k = A.δ / ((T₀ + 1) * (Nat.card (MoveIndex P k) + 1) * 3 + 1 : ℕ) := by
    rw [hT₀]
    rfl
  have hpos : (0 : ℝ) < ((T₀ + 1) * (Nat.card (MoveIndex P k) + 1) * 3 + 1 : ℕ) :=
    Nat.cast_pos.2 (Nat.succ_pos _)
  rw [hu, div_mul_eq_mul_div, div_lt_iff₀ hpos]
  exact mul_lt_mul_of_pos_left (Nat.cast_lt.2 (Nat.lt_succ_self _)) A.δ_pos.1

/-- A multiple of the unit below `A.δ` is at most `A.δ` less the unit. -/
theorem unit_mul_add_le {n : ℕ} (h : unit P k * n < A.δ) : unit P k * n + unit P k ≤ A.δ := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, unit P k * (N + 1 : ℕ) = A.δ := by
    let := Fintype.ofFinite (MoveIndex P k)
    refine ⟨((Finset.univ.sup fun m : MoveIndex P k => moveRim m.1) + 1) *
      (Nat.card (MoveIndex P k) + 1) * 3, ?_⟩
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
  have h1 : n < N + 1 := by
    rw [← hN] at h
    exact_mod_cast lt_of_mul_lt_mul_left h (unit_pos k).le
  calc unit P k * n + unit P k = unit P k * (n + 1 : ℕ) := by push_cast; ring
    _ ≤ unit P k * (N + 1 : ℕ) := mul_le_mul_of_nonneg_left (by exact_mod_cast h1) (unit_pos k).le
    _ = A.δ := hN

theorem moveNum_inj {m m' : MoveIndex P k} (h : moveNum P k m.1 = moveNum P k m'.1) : m = m' := by
  simp only [moveNum, dif_pos m.2, dif_pos m'.2] at h
  exact (Finite.equivFin _).injective (Fin.succ_injective _ h)

theorem moveNum_ne_zero (m : MoveIndex P k) : moveNum P k m.1 ≠ 0 := by
  simp [moveNum, dif_pos m.2]

/-- A copy of a cap is a root copy or one of the two made by a move. -/
theorem cap_cases (i : CapIndex P k) :
    (i.1.time = 0 ∧ i.1.pos = 1 ∧ capOffset k i.1 = rootOffset P k) ∨
      ∃ m : MoveIndex P k, i.1.pos = m.1.1.pos * P.colour m.1.2 ∧
        (i.1.time = moveSlot m.1 ∧ capOffset k i.1 = offset P k (moveSlot m.1) m.1 1 ∨
          i.1.time = moveRim m.1 ∧ capOffset k i.1 = offset P k (moveRim m.1) m.1 2) := by
  obtain ⟨i, hi, hd⟩ := i
  rcases i with ⟨c, j⟩ | ⟨i, e⟩ | ⟨i, e, j⟩
  · exact Or.inl ⟨rfl, rfl, rfl⟩
  · exact Or.inr ⟨⟨(i, e), hi.1, hd, hi.2.1, hi.2.2⟩, rfl, Or.inl ⟨rfl, rfl⟩⟩
  · exact Or.inr ⟨⟨(i, e), hi.1, hd, hi.2.1, hi.2.2⟩, rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- The offset of a copy of a cap is taken at its time. -/
theorem exists_capOffset_eq (i : CapIndex P k) : ∃ n f,
    capOffset k i.1 = copyValue (unit P k) (Nat.card (MoveIndex P k) + 1) i.1.time n f := by
  rcases cap_cases k i with ⟨hT, -, h⟩ | ⟨m, -, ⟨hT, h⟩ | ⟨hT, h⟩⟩ <;>
    exact ⟨_, _, by rw [h, hT]; rfl⟩

/-- At a slot aiming at it a copy lies below the numbers iff its level is covered. -/
theorem capOffset_lt_iff (i : CapIndex P k) {u : CapLabel P × Fin P.n}
    (hcov : 0 < P.covered u.2 (u.1.time / 6)) (hto : P.toCap u.2 = i.1.cap) (f : Fin 3) :
    capOffset k i.1 < offset P k (moveSlot u) u f ↔ i.1.time / 6 < P.covered u.2 (u.1.time / 6) := by
  obtain ⟨n, f', h⟩ := exists_capOffset_eq k i
  have hlev := cap_time_lt_slot_iff i.1.time_mem (P.covered u.2 (u.1.time / 6) - 1)
  have hne := cap_time_ne_slot i.1.time_mem (P.covered u.2 (u.1.time / 6) - 1)
  rw [← hto] at hlev hne
  change i.1.time < moveSlot u ↔ _ at hlev
  change i.1.time ≠ moveSlot u at hne
  rw [h, offset]
  refine ⟨fun hlt => ?_, fun hc => copyValue_lt_of_time_lt (unit_pos k) ?_ _ _ _ _⟩
  · rcases hne.lt_or_gt with h1 | h1
    · have := hlev.1 h1; omega
    · exact absurd (copyValue_lt_of_time_lt (unit_pos k) h1 _ _ _ _) (not_lt.2 hlt.le)
  · exact hlev.2 (by omega)

theorem capOffset_ne (i : CapIndex P k) {u : CapLabel P × Fin P.n} (hto : P.toCap u.2 = i.1.cap)
    (f : Fin 3) : capOffset k i.1 ≠ offset P k (moveSlot u) u f := by
  obtain ⟨n, f', h⟩ := exists_capOffset_eq k i
  have hne := cap_time_ne_slot i.1.time_mem (P.covered u.2 (u.1.time / 6) - 1)
  rw [← hto] at hne
  rw [h]
  exact fun hv => hne (copyValue_injective (unit_pos k) hv).1

/-- **The layout is valid.** -/
theorem isValid_layout : (R.layout k).IsValid where
  ε_pos := by show 0 < unit P k / 4; linarith [unit_pos (P := P) k]
  a₀_mem := ⟨copyValue_pos (unit_pos k) _ _ _ _, copyValue_lt_size k (Or.inl rfl) _ _⟩
  capVal_mem i := by
    obtain ⟨n, f, h⟩ := exists_capOffset_eq k i
    refine (show capOffset k i.1 ∈ Ioo 0 A.δ from ?_)
    rw [h]
    refine ⟨copyValue_pos (unit_pos k) _ _ _ _, copyValue_lt_size k ?_ _ _⟩
    rcases cap_cases k i with ⟨hT, -⟩ | ⟨m, -, ⟨hT, -⟩ | ⟨hT, -⟩⟩
    · exact Or.inl hT
    · exact Or.inr ⟨m, hT ▸ (moveSlot_lt_moveRim _).le⟩
    · exact Or.inr ⟨m, hT.le⟩
  stageVal_mem := by
    rintro (c | m)
    · exact ⟨copyValue_pos (unit_pos k) _ _ _ _, copyValue_lt_size k (Or.inl rfl) _ _⟩
    · exact ⟨copyValue_pos (unit_pos k) _ _ _ _, copyValue_lt_size k (Or.inr ⟨m, le_rfl⟩) _ _⟩
  move_mem m := ⟨copyValue_pos (unit_pos k) _ _ _ _, copyValue_lt_of_field_lt (unit_pos k) (by decide),
    copyValue_lt_of_time_lt (unit_pos k) (moveSlot_lt_moveRim _) _ _ _ _,
    copyValue_lt_size k (Or.inr ⟨m, le_rfl⟩) _ _,
    by show A.δ ≤ (1 / 4 : ℝ); linarith [A.δ_pos.2], by show (1 / 4 : ℝ) < 1 / 2; norm_num⟩
  site_mem m := ⟨P.site_mem _, m.2.2.2.1⟩
  arc_box m s hs x hx hcap hnear := by
    obtain ⟨e', rfl⟩ := P.surj s hs
    set e := m.1.2
    set y := (P.site e).2.2.2.1
    have hcap' : P.fromCap e' = P.fromCap (P.rev e) := by
      rw [show P.fromCap (P.rev e) = P.toCap e by rw [PlumbingList.fromCap, P.site_rev]; rfl]
      exact hcap
    have hrevx : (P.site (P.rev e)).2.1 = y := by rw [P.site_rev]; rfl
    have key : squareNorm (x - y) ≤ A.δ → e' = P.rev e := fun h => by
      by_contra hne
      have h1 := R.sep e' (P.rev e) hcap' hne
      rw [hrevx] at h1
      have h2 := squareNorm_sub_le (P.site e').2.1 x y
      rw [squareNorm_sub_comm (P.site e').2.1 x] at h2
      linarith
    have hnorm : 1 - A.δ ≤ ‖x‖ → False := fun h => by
      have h1 := A.pairs_norm _ _ _ _ _ _ (P.site_mem e')
      have h2 := norm_le_two_mul_squareNorm (x - (P.site e').2.1)
      linarith [norm_le_norm_add_norm_sub' x (P.site e').2.1]
    rcases hx with (((⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | hr) | hc) | ⟨ρ, hρ, rfl⟩
    · have ha : (0 : ℝ) < capOffset k m.1.1 := by
        obtain ⟨n, f, h⟩ := exists_capOffset_eq k ⟨m.1.1, m.2.1, m.2.2.1.le⟩
        rw [h]
        exact copyValue_pos (unit_pos k) _ _ _ _
      obtain rfl := key (by
        rw [add_sub_cancel_left, squareNorm_sheetFlip]
        refine max_le ?_ ?_
        · rw [abs_of_pos (ha.trans_le ht.1)]; exact ht.2
        · rw [abs_of_pos ha]; exact ht.1.trans ht.2)
      refine ⟨P.site_rev e, ?_, ?_⟩ <;>
        simp only [P.site_rev, revSite, show (R.layout k).capVal ((R.layout k).src m) =
          capOffset k m.1.1 from rfl]
      · change (sheetFlip _ (y + sheetFlip _ _ - y)).im = _
        rw [add_sub_cancel_left, sheetFlip_sheetFlip]
      · change _ ≤ (sheetFlip _ (y + sheetFlip _ _ - y)).re
        rw [add_sub_cancel_left, sheetFlip_sheetFlip]
        exact ht.1
    · have h1 : squareNorm ((⟨A.δ, t⟩ : ℂ)) = A.δ := by
        refine (max_eq_left ?_).trans (abs_of_pos A.δ_pos.1)
        rw [abs_of_pos A.δ_pos.1]
        exact abs_le.2 ht
      obtain rfl := key (by rw [add_sub_cancel_left, h1])
      rw [hrevx, add_sub_cancel_left, h1] at hnear
      exact absurd hnear (lt_irrefl _)
    · exact absurd hnear (not_lt.2 (R.avoid_box e e' hcap x hr))
    · exact (hnorm (mem_sphere_zero_iff_norm.1 hc).ge).elim
    · refine (hnorm ?_).elim
      rw [norm_collarPoint _ (by linarith [hρ.2, A.δ_pos.2] : ρ ≤ 1)]
      linarith [hρ.2]
  arc_collar m s hs ρ hρ hx := by
    have hn : ‖collarPoint s ρ‖ = 1 - ρ := norm_collarPoint _ (by linarith [hρ.2, A.δ_pos.2])
    have hy : ‖(P.site m.1.2).2.2.2.1‖ + 2 * A.δ < 1 - A.δ :=
      A.pairs_norm _ _ _ _ _ _ (A.rev_mem _ _ _ _ _ _ (P.site_mem m.1.2))
    have hball : ∀ w : ℂ, squareNorm w ≤ A.δ →
        collarPoint s ρ = (P.site m.1.2).2.2.2.1 + w → False := fun w hw h => by
      have := norm_add_le (P.site m.1.2).2.2.2.1 w
      rw [← h, hn] at this
      linarith [norm_le_two_mul_squareNorm w, hρ.2]
    rcases hx with (((⟨t, ht, h⟩ | ⟨t, ht, h⟩) | hr) | hc) | ⟨ρ', hρ', h⟩
    · refine (hball _ ?_ h.symm).elim
      have ha : (0 : ℝ) < capOffset k m.1.1 := by
        obtain ⟨n, f, h⟩ := exists_capOffset_eq k ⟨m.1.1, m.2.1, m.2.2.1.le⟩
        rw [h]
        exact copyValue_pos (unit_pos k) _ _ _ _
      rw [squareNorm_sheetFlip]
      refine max_le ?_ ?_
      · rw [abs_of_pos (ha.trans_le ht.1)]; exact ht.2
      · rw [abs_of_pos ha]; exact ht.1.trans ht.2
    · refine (hball _ ?_ h.symm).elim
      refine max_le ?_ (abs_le.2 ht)
      rw [abs_of_pos A.δ_pos.1]
    · linarith [R.norm_le _ _ hr, hρ.2]
    · rw [mem_sphere_zero_iff_norm, hn] at hc
      linarith [hρ.2]
    · have hp : (R.layout k).p m ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2) := by
        have h1 : (0 : ℝ) < (R.layout k).p m := copyValue_pos (unit_pos k) _ _ _ _
        have h2 : (R.layout k).p m < A.δ :=
          copyValue_lt_size k (Or.inr ⟨m, (moveSlot_lt_moveRim _).le⟩) _ _
        exact ⟨by linarith, by linarith [A.δ_pos.2]⟩
      obtain ⟨h1, rfl⟩ := collarPoint_inj hs hp (by linarith [hρ.2, A.δ_pos.2])
        (by linarith [hρ'.2, A.δ_pos.2]) h.symm
      exact ⟨h1, hρ'.1⟩
  path_near m j z hz hnear hmem := by
    rcases hmem with (⟨t, ht, h⟩ | hr) | ⟨ρ, hρ, h⟩
    · have hp : (0 : ℝ) < offset P k (moveSlot m.1) m.1 1 := copyValue_pos (unit_pos k) _ _ _ _
      have hmem' : torusPoint (P.toCap m.1.2).2.2 t (1 / 4) ∈ torusSquare :=
        torusPoint_mem ⟨by linarith [ht.1], by linarith [ht.2]⟩ ⟨by norm_num, by norm_num⟩
      obtain ⟨rfl, rfl⟩ := A.τ_inj _ _ _ _ _ hz hmem' hnear h.symm
      exact ⟨rfl, acrossCoord_torusPoint _ _ _, (ht.1.trans_eq (alongCoord_torusPoint _ _ _).symm)⟩
    · exact absurd hr (R.avoid_near _ _ _ z hz hnear)
    · rcases hρ.2.eq_or_lt with rfl | hlt
      · refine absurd ?_ (R.avoid_near _ (P.toCap m.1.2).2.1 j z hz hnear)
        show A.τ ((R.layout k).target m).1 j z ∈ _
        rw [← h]
        exact R.rim_mem _ _ _
      · have hq : (0 : ℝ) < offset P k (moveRim m.1) m.1 2 := copyValue_pos (unit_pos k) _ _ _ _
        exact absurd h (A.rim_ne_τ _ _ _ _ _ hz hnear ⟨by linarith [hρ.1], hlt⟩)
  path_collar m s hs ρ hρ hmem := by
    rcases hmem with (⟨t, ht, h⟩ | hr) | ⟨ρ', hρ', h⟩
    · have hp : (0 : ℝ) < offset P k (moveSlot m.1) m.1 1 := copyValue_pos (unit_pos k) _ _ _ _
      exact absurd h.symm (R.line_ne_rim _ _ _ t ⟨by linarith [ht.1], ht.2⟩ s ρ hρ)
    · exact absurd hr (R.avoid_collar _ _ s ρ hρ)
    · have hq : (0 : ℝ) < offset P k (moveRim m.1) m.1 2 := copyValue_pos (unit_pos k) _ _ _ _
      have hq' : offset P k (moveRim m.1) m.1 2 < A.δ := copyValue_lt_size k (Or.inr ⟨m, le_rfl⟩) _ _
      rcases hρ'.2.eq_or_lt with rfl | hlt
      · refine absurd ?_ (R.avoid_collar _ (P.toCap m.1.2).2.1 s ρ hρ)
        show A.rim ((R.layout k).target m).1 s ρ ∈ _
        rw [← h]
        exact R.rim_mem _ _ _
      · obtain ⟨h1, rfl⟩ := A.rim_inj _ _ _ _ _ hs
          ⟨by linarith, by linarith [A.δ_pos.2]⟩ hρ ⟨by linarith [hρ'.1], hlt⟩ h.symm
        exact ⟨h1, hρ'.1⟩
  cap_cap i j h := by
    rcases cap_cases k i with ⟨-, hp, hi⟩ | ⟨m, hp, hi⟩ <;>
      rcases cap_cases k j with ⟨-, hp', hj⟩ | ⟨m', hp', hj⟩
    · exact hp.trans hp'.symm
    · change capOffset k i.1 = capOffset k j.1 at h
      rw [hi] at h
      rcases hj with ⟨-, hj⟩ | ⟨-, hj⟩ <;> rw [hj] at h <;>
        exact absurd (copyValue_injective (unit_pos k) h).2.1.symm (moveNum_ne_zero k m')
    · change capOffset k i.1 = capOffset k j.1 at h
      rw [hj] at h
      rcases hi with ⟨-, hi⟩ | ⟨-, hi⟩ <;> rw [hi] at h <;>
        exact absurd (copyValue_injective (unit_pos k) h).2.1 (moveNum_ne_zero k m)
    · change capOffset k i.1 = capOffset k j.1 at h
      rcases hi with ⟨-, hi⟩ | ⟨-, hi⟩ <;> rcases hj with ⟨-, hj⟩ | ⟨-, hj⟩ <;> rw [hi, hj] at h <;>
        obtain rfl := moveNum_inj k (copyValue_injective (unit_pos k) h).2.1 <;>
        exact hp.trans hp'.symm
  cap_stage i j h := by
    change capOffset k i.1 = _ at h
    rcases cap_cases k i with ⟨-, hp, hi⟩ | ⟨m, hp, ⟨-, hi⟩ | ⟨-, hi⟩⟩ <;> rw [hi] at h <;>
      rcases j with c | m'
    all_goals first
      | exact hp
      | exact absurd (copyValue_injective (unit_pos k) h).2.1.symm (moveNum_ne_zero k m')
      | exact absurd (copyValue_injective (unit_pos k) h).2.1 (moveNum_ne_zero k m)
      | (obtain rfl := moveNum_inj k (copyValue_injective (unit_pos k) h).2.1; exact hp)
  stage_stage i j h := by
    rcases i with c | m <;> rcases j with c' | m'
    · rfl
    · exact absurd (copyValue_injective (unit_pos k) h).2.1.symm (moveNum_ne_zero k m')
    · exact absurd (copyValue_injective (unit_pos k) h).2.1 (moveNum_ne_zero k m)
    · obtain rfl := moveNum_inj k (copyValue_injective (unit_pos k) h).2.1
      rfl
  stage_root i h := by
    rcases i with c | m
    · rfl
    · exact absurd (copyValue_injective (unit_pos k) h).2.1 (moveNum_ne_zero k m)
  cap_p i m h := by
    change capOffset k i.1 = _ at h
    rcases cap_cases k i with ⟨-, hp, hi⟩ | ⟨m', hp, ⟨-, hi⟩ | ⟨-, hi⟩⟩ <;> rw [hi] at h
    · exact absurd (copyValue_injective (unit_pos k) h).2.1.symm (moveNum_ne_zero k m)
    all_goals
      obtain rfl := moveNum_inj k (copyValue_injective (unit_pos k) h).2.1
      exact hp
  stage_q i m h := by
    rcases i with c | m'
    · exact absurd (copyValue_injective (unit_pos k) h).2.1.symm (moveNum_ne_zero k m)
    · obtain rfl := moveNum_inj k (copyValue_injective (unit_pos k) h).2.1
      rfl
  move_move m m' h := by
    rcases h with h | h | h <;>
      obtain rfl := moveNum_inj k (copyValue_injective (unit_pos k) h).2.1 <;> rfl
  ne_of_kind m := by
    refine ⟨fun h => ?_, fun h => ?_, fun i h => ?_, fun i h => ?_⟩
    · exact moveNum_ne_zero k m (copyValue_injective (unit_pos k) h).2.1.symm
    · exact moveNum_ne_zero k m (copyValue_injective (unit_pos k) h).2.1.symm
    · change capOffset k i.1 = _ at h
      rcases cap_cases k i with ⟨-, -, hi⟩ | ⟨m', -, ⟨-, hi⟩ | ⟨-, hi⟩⟩ <;> rw [hi] at h
      · exact moveNum_ne_zero k m (copyValue_injective (unit_pos k) h).2.1.symm
      all_goals exact absurd (copyValue_injective (unit_pos k) h).2.2 (by decide)
    · rcases i with c | m'
      · exact moveNum_ne_zero k m (copyValue_injective (unit_pos k) h).2.1.symm
      · exact absurd (copyValue_injective (unit_pos k) h).2.2 (by decide)
  not_between m i h := by
    rintro ⟨h1, h2⟩
    have h3 := capOffset_lt_iff k i m.2.2.2.2 h.symm 0
    have h4 := capOffset_lt_iff k i m.2.2.2.2 h.symm 1
    exact not_lt.2 h1 (h3.2 (h4.1 (lt_of_le_of_ne h2 (capOffset_ne k i h.symm 1))))
  not_between_stage m i h := by
    rintro ⟨h1, h2⟩
    have hT : ∃ T n f, IsStageTime ((R.layout k).stage i).2 T ∧ (R.layout k).stageVal i =
        copyValue (unit P k) (Nat.card (MoveIndex P k) + 1) T n f := by
      rcases i with c | m'
      · exact ⟨0, _, _, Or.inl rfl, rfl⟩
      · exact ⟨moveRim m'.1, _, _, Or.inr ⟨_, _, by
          simp [layout, dualStage, moveRim]; rfl⟩, rfl⟩
    obtain ⟨T, n, f, hmem, hv⟩ := hT
    rw [h] at hmem
    rw [hv] at h1 h2
    rcases stage_time_lt_slot_or_rim_lt hmem (P.covered m.1.2 (m.1.1.time / 6) - 1)
      (P.toCap m.1.2).2.2 with h3 | h3
    · exact not_lt.2 h1 (copyValue_lt_of_time_lt (unit_pos k) h3 _ _ _ _)
    · exact not_lt.2 h2 (copyValue_lt_of_time_lt (unit_pos k) h3 _ _ _ _)
  covers s hs i j hi hj hne := by
    obtain ⟨e, rfl⟩ := P.surj s hs
    have hfrom : P.fromCap (P.rev e) = j.1.cap := by
      rw [PlumbingList.fromCap, P.site_rev]; exact hj.symm
    have hto : P.toCap (P.rev e) = i.1.cap := by
      rw [PlumbingList.toCap, P.site_rev]; exact hi.symm
    by_cases hc : j.1.time / 6 < P.covered e (i.1.time / 6)
    · left
      rcases i.2.2.eq_or_lt with hd | hd
      · exact Or.inl ⟨hd, e, rfl, hi.symm, hj.symm, hc, hne⟩
      · refine Or.inr ⟨⟨(i.1, e), i.2.1, hd, hi.symm, (Nat.zero_le _).trans_lt hc⟩, rfl, rfl, ?_⟩
        exact (capOffset_lt_iff k j (u := (i.1, e)) ((Nat.zero_le _).trans_lt hc) hj.symm 0).2 hc
    · right
      have hc' : i.1.time / 6 < P.covered (P.rev e) (j.1.time / 6) := by
        by_contra h
        exact hc ((P.lt_covered_iff e _ _).2 h)
      rcases j.2.2.eq_or_lt with hd | hd
      · refine Or.inl ⟨hd, P.rev e, P.site_rev e, hfrom, hto, hc', fun h => hne ?_⟩
        change i.1.pos = j.1.pos * P.colour (P.rev e) at h
        change j.1.pos = i.1.pos * (P.site e).2.2.2.2.1
        rw [h, show P.colour (P.rev e) = ((P.site e).2.2.2.2.1)⁻¹ by
          rw [PlumbingList.colour, P.site_rev]; rfl, inv_mul_cancel_right]
      · refine Or.inr ⟨⟨(j.1, P.rev e), j.2.1, hd, hfrom, (Nat.zero_le _).trans_lt hc'⟩, rfl, P.site_rev e, ?_⟩
        exact (capOffset_lt_iff k i (u := (j.1, P.rev e)) ((Nat.zero_le _).trans_lt hc') hto 0).2 hc'
  not_both m m' hsite := by
    rintro ⟨h1, h2⟩
    have hrev : m'.1.2 = P.rev m.1.2 := P.site_inj (hsite.trans (P.site_rev _).symm)
    have hto : P.toCap m.1.2 = m'.1.1.cap := by
      rw [← m'.2.2.2.1, hrev, PlumbingList.fromCap, P.site_rev]; rfl
    have hto' : P.toCap m'.1.2 = m.1.1.cap := by
      rw [← m.2.2.2.1, hrev, PlumbingList.toCap, P.site_rev]; rfl
    have c1 := (capOffset_lt_iff k ⟨m'.1.1, m'.2.1, m'.2.2.1.le⟩ m.2.2.2.2 hto 0).1
      (lt_of_le_of_ne h1 (capOffset_ne k ⟨m'.1.1, m'.2.1, m'.2.2.1.le⟩ hto 0))
    have c2 := (capOffset_lt_iff k ⟨m.1.1, m.2.1, m.2.2.1.le⟩ m'.2.2.2.2 hto' 0).1
      (lt_of_le_of_ne h2 (capOffset_ne k ⟨m.1.1, m.2.1, m.2.2.1.le⟩ hto' 0))
    rw [hrev] at c2
    exact (P.lt_covered_iff m.1.2 _ _).1 c1 c2

/-- The arcs are compact. -/
theorem isCompact_arc (m : (R.layout k).Move) : IsCompact ((R.layout k).arc m) := by
  refine ((((isCompact_Icc.image ?_).union (isCompact_Icc.image ?_)).union
    (R.isCompact_capRoute _)).union (isCompact_sphere 0 _)).union (isCompact_Icc.image ?_)
  · have h : Continuous fun t : ℝ => (⟨t, capOffset k m.1.1⟩ : ℂ) := by
      refine Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := capOffset k m.1.1)))
    refine continuous_const.add ?_
    cases (P.site m.1.2).2.2.2.2.2
    · exact (Complex.continuous_conj).comp h
    · exact h
  · exact continuous_const.add (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id))
  · unfold collarPoint
    fun_prop

/-- The slides are compact. -/
theorem isCompact_path (m : (R.layout k).Move) : IsCompact ((R.layout k).path m) := by
  refine ((isCompact_Icc.image_of_continuousOn ((R.continuous_line _ _ _).mono ?_)).union
    (R.isCompact_childRoute _ _)).union (isCompact_Icc.image_of_continuousOn ?_)
  · exact Icc_subset_Icc (copyValue_pos (unit_pos k) _ _ _ _).le le_rfl
  · exact (A.continuous_rim _).comp (continuousOn_const.prodMk continuousOn_id)
      fun ρ hρ => ⟨trivial, (copyValue_pos (unit_pos k) _ _ _ _).le.trans hρ.1, hρ.2⟩

end CopyRoutes

end DiscEmbedding
