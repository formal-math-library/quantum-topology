/-
Maps of degree one between decorated circles.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.CircleEquivalence
import Canon.Lemmas.Topology.StarGerm

/-!
# Maps of degree one between decorated circles

One goes round a decorated circle with equal angles between neighbouring vertices.  If maps of
degree one lead from one circle to another and back and keep the labels and the signs of the
surfaces, the circles are equivalent.

## Main definitions and results

* `DefectTQFT.StratifiedComplex.CyclicOrder.simplexAt`: the simplex at a given angle.
* `DefectTQFT.StratifiedComplex.CyclicOrder.IsLift`: lifts of maps that keep the labels.
* `DefectTQFT.StratifiedComplex.CyclicOrder.equivalent_of_isLift`
-/

open Set Filter Topology
open scoped Real

noncomputable section

universe u

/-- A lift of a map of degree one that carries only the points `e i` to points `e' i` meets no more
of these in one turn. -/
theorem DefectTQFT.le_of_lift {n n' : ℕ} {T : ℝ} {e e' : ℤ → ℝ} (hT : 0 < T)
    (hn : ∀ i, e (i + n) = e i - T) (he' : StrictAnti e') (hn' : ∀ i, e' (i + n') = e' i - T)
    {F : ℝ → ℝ} (hF : Continuous F) (h1 : ∀ t, F (t + T) = F t + T)
    (h : ∀ t, F t ∈ range e' → t ∈ range e) : n' ≤ n := by
  have hmul : ∀ (q : ℤ) t, F (t + q * T) = F t + q * T := fun q t => by
    induction q with
    | zero => simp
    | succ q ih =>
      push_cast at ih ⊢
      rw [add_one_mul, ← add_assoc, h1, ih, add_assoc]
    | pred q ih =>
      have := h1 (t + (-(q : ℝ) - 1) * T)
      push_cast at ih ⊢
      rw [show t + (-(q : ℝ) - 1) * T + T = t + -q * T by ring, ih] at this
      linarith
  have hmul' {m : ℕ} {a : ℤ → ℝ} (ha : ∀ i, a (i + m) = a i - T) (q i : ℤ) :
      a (i + q * m) = a i - q * T := by
    induction q with
    | zero => simp
    | succ q ih => rw [add_one_mul, ← add_assoc, ha, ih]; push_cast; ring
    | pred q ih =>
      have := ha (i + (-(q : ℤ) - 1) * m)
      rw [show i + (-(q : ℤ) - 1) * m + m = i + -q * m by ring, ih] at this
      push_cast at this ⊢
      linarith
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 => by
    subst h0
    have := hn 0
    simp at this
    linarith
  have hsurj : ∀ y, ∃ t, F t = y := fun y => by
    obtain ⟨a, ha⟩ := exists_int_lt ((y - F 0) / T)
    obtain ⟨b, hb⟩ := exists_int_gt ((y - F 0) / T)
    rw [lt_div_iff₀ hT] at ha
    rw [div_lt_iff₀ hT] at hb
    have h₂ := hmul a 0
    have h₃ := hmul b 0
    exact mem_range_of_exists_le_of_exists_ge hF ⟨_, by rw [h₂]; linarith⟩ ⟨_, by rw [h₃]; linarith⟩
  choose t ht using fun i => hsurj (e' i)
  choose m hm using fun i => h (t i) (ht i ▸ mem_range_self i)
  have hcard := Finset.card_le_card_of_injOn (s := Finset.range n') (t := Finset.range n)
    (fun i => (m i % n).toNat) (fun i _ => Finset.mem_coe.2 (Finset.mem_range.2 (by
      have := Int.emod_lt_of_pos (m i) (by omega : (0 : ℤ) < n)
      beta_reduce
      omega))) fun i hi j hj hij => by
    simp only [Finset.coe_range, mem_Iio] at hi hj
    have h₁ := Int.emod_nonneg (m i) (by omega : (n : ℤ) ≠ 0)
    have h₂ := Int.emod_nonneg (m j) (by omega : (n : ℤ) ≠ 0)
    obtain ⟨q, hq⟩ := (Int.ModEq.dvd (show m i % (n : ℤ) = m j % n by
      beta_reduce at hij
      omega) : (n : ℤ) ∣ m j - m i)
    have h₃ : t j = t i - q * T := by
      rw [← hm, ← hm, ← hmul' hn, sub_eq_iff_eq_add'.1 hq, mul_comm]
    have h₄ : e' j = e' (i + q * n') := by
      rw [hmul' hn', ← ht, ← ht, h₃]
      have := hmul (-q) (t i)
      push_cast at this
      rwa [neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg] at this
    have h₅ := he'.injective h₄
    have h₆ : q = 0 := by
      by_contra hq0
      rcases lt_or_gt_of_ne hq0 with h | h <;> nlinarith
    subst h₆
    omega
  simpa using hcard

namespace DefectTQFT.StratifiedComplex.CyclicOrder

variable {L : Fin 4 → Type u} {S S' : StratifiedComplex L 2} (C : CyclicOrder S)
  (C' : CyclicOrder S') {src tgt : L 2 → L 3}

/-- The vertices, counted on in both directions. -/
def place (i : ℤ) : ℕ :=
  C.vertex (i % C.size).toNat

/-- The angle of the vertex with the number `i`. -/
def angle (i : ℤ) : ℝ :=
  i * (2 * π / C.size)

/-- The simplex at the angle `t`. -/
def simplexAt (t : ℝ) : Finset ℕ :=
  {C.place ⌊t / (2 * π / C.size)⌋, C.place ⌈t / (2 * π / C.size)⌉}

/-- The surface at an angle, with the sign opposite to that of its point. -/
def letter (t : ℝ) : Option (L 2 × ℤˣ) :=
  (S.label (C.simplexAt t)).bind fun x =>
    if h : x.1 = 2 then some (h ▸ x.2, -S.orient (C.simplexAt t)) else none

theorem exists_place (i : ℤ) : ∃ j : ℕ, ∀ d : ℕ, C.place (i + d) = C.vertex (j + d) := by
  have hN : (C.size : ℤ) ≠ 0 := by have := C.size_pos; omega
  refine ⟨(i % C.size).toNat, fun d => C.vertex_eq_iff.2 ?_⟩
  zify
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hN), Int.toNat_of_nonneg (Int.emod_nonneg _ hN)]
  simp

theorem place_natCast (i : ℕ) : C.place i = C.vertex i := by
  rw [place, ← C.periodic.map_mod_nat i]
  congr 1

theorem gap_pos : 0 < 2 * π / C.size :=
  div_pos Real.two_pi_pos (Nat.cast_pos.2 C.size_pos)

theorem strictMono_angle : StrictMono C.angle := fun _ _ h =>
  mul_lt_mul_of_pos_right (Int.cast_lt.2 h) C.gap_pos

theorem simplexAt_angle (i : ℤ) : C.simplexAt (C.angle i) = {C.place i} := by
  rw [simplexAt, angle, mul_div_cancel_right₀ _ C.gap_pos.ne', Int.floor_intCast, Int.ceil_intCast,
    Finset.pair_eq_singleton]

theorem simplexAt_of_mem {i : ℤ} {t : ℝ} (h : t ∈ Ioo (C.angle i) (C.angle (i + 1))) :
    C.simplexAt t = {C.place i, C.place (i + 1)} := by
  have h₁ := (lt_div_iff₀ C.gap_pos).2 h.1
  have h₂ := (div_lt_iff₀ C.gap_pos).2 h.2
  push_cast at h₂
  rw [simplexAt, Int.floor_eq_iff.2 ⟨h₁.le, h₂⟩, (Int.ceil_eq_iff (z := i + 1)).2
    ⟨by push_cast; linarith, by push_cast; exact h₂.le⟩]

theorem exists_angle (t : ℝ) : ∃ i, t = C.angle i ∨ t ∈ Ioo (C.angle i) (C.angle (i + 1)) := by
  have h₁ := (le_div_iff₀ C.gap_pos).1 (Int.floor_le (t / (2 * π / C.size)))
  have h₂ := (div_lt_iff₀ C.gap_pos).1 (Int.lt_floor_add_one (t / (2 * π / C.size)))
  rcases h₁.eq_or_lt with h | h
  · exact ⟨_, .inl h.symm⟩
  · exact ⟨_, .inr ⟨h, by rw [angle]; push_cast; exact h₂⟩⟩

/-- The labels `l` before and `r` behind a point fit its label `m` and its sign `o`. -/
def Fits (src tgt : L 2 → L 3) (o : ℤˣ) (l m r : Option (Σ i, L i)) : Prop :=
  (∃ u, m = some ⟨3, u⟩ ∧ l = some ⟨3, u⟩ ∧ r = some ⟨3, u⟩) ∨
    ∃ y, m = some ⟨2, y⟩ ∧ l = some ⟨3, if o = 1 then src y else tgt y⟩ ∧
      r = some ⟨3, if o = 1 then tgt y else src y⟩

theorem isColoured_iff_place : C.IsColoured src tgt ↔ ∀ i : ℤ, Fits src tgt (S.orient {C.place i})
    (S.label {C.place (i - 1), C.place i}) (S.label {C.place i})
    (S.label {C.place i, C.place (i + 1)}) := by
  constructor
  · intro h i
    obtain ⟨j, hj⟩ := C.exists_place (i - 1)
    have h₀ := hj 0
    have h₁ := hj 1
    have h₂ := hj 2
    push_cast at h₀ h₁ h₂
    rw [add_zero, add_zero] at h₀
    rw [sub_add_cancel] at h₁
    rw [show i - 1 + 2 = i + 1 by ring] at h₂
    rw [h₀, h₁, h₂]
    exact h j
  · intro h i
    have h₀ := h (i + 1)
    have h₁ := C.place_natCast (i + 1)
    have h₂ := C.place_natCast (i + 2)
    push_cast at h₁ h₂
    rwa [add_sub_cancel_right, show (i : ℤ) + 1 + 1 = i + 2 by ring, h₁, h₂, C.place_natCast] at h₀

theorem eventually_lt (i : ℤ) :
    ∀ᶠ s in 𝓝[<] C.angle i, C.simplexAt s = {C.place (i - 1), C.place i} := by
  filter_upwards [Ioo_mem_nhdsLT (C.strictMono_angle (sub_one_lt i))] with s hs
  have := C.simplexAt_of_mem (i := i - 1) (t := s)
  rw [sub_add_cancel] at this
  exact this hs

theorem eventually_gt (i : ℤ) :
    ∀ᶠ s in 𝓝[>] C.angle i, C.simplexAt s = {C.place i, C.place (i + 1)} := by
  filter_upwards [Ioo_mem_nhdsGT (C.strictMono_angle (lt_add_one i))] with s hs
  exact C.simplexAt_of_mem hs

theorem exists_simplexAt_eq (j : ℕ) : ∃ t, C.simplexAt t = {C.vertex j, C.vertex (j + 1)} := by
  obtain ⟨t, ht⟩ := (C.eventually_gt j).exists
  have := C.place_natCast (j + 1)
  push_cast at this
  exact ⟨t, by rw [ht, this, C.place_natCast]⟩

theorem isColoured_iff_eventually : C.IsColoured src tgt ↔ ∀ t, ∃ l r,
    (∀ᶠ s in 𝓝[<] t, S.label (C.simplexAt s) = l) ∧ (∀ᶠ s in 𝓝[>] t, S.label (C.simplexAt s) = r) ∧
      Fits src tgt (S.orient (C.simplexAt t)) l (S.label (C.simplexAt t)) r := by
  rw [C.isColoured_iff_place]
  constructor
  · intro h t
    obtain ⟨i, rfl | hi⟩ := C.exists_angle t
    · refine ⟨_, _, (C.eventually_lt i).mono fun s hs => congrArg _ hs,
        (C.eventually_gt i).mono fun s hs => congrArg _ hs, ?_⟩
      rw [C.simplexAt_angle]
      exact h i
    · have hu : ∃ u, S.label {C.place i, C.place (i + 1)} = some ⟨3, u⟩ := by
        rcases h i with ⟨u, -, -, hu⟩ | ⟨y, -, -, hu⟩ <;> exact ⟨_, hu⟩
      obtain ⟨u, hu⟩ := hu
      have hn : ∀ᶠ s in 𝓝 t, S.label (C.simplexAt s) = some ⟨3, u⟩ :=
        (isOpen_Ioo.eventually_mem hi).mono fun s hs => by rw [C.simplexAt_of_mem hs, hu]
      exact ⟨_, _, hn.filter_mono nhdsWithin_le_nhds, hn.filter_mono nhdsWithin_le_nhds,
        .inl ⟨u, hn.self_of_nhds, rfl, rfl⟩⟩
  · intro h i
    obtain ⟨l, r, hl, hr, hf⟩ := h (C.angle i)
    obtain ⟨s, rfl, hs⟩ := (hl.and (C.eventually_lt i)).exists
    obtain ⟨s', rfl, hs'⟩ := (hr.and (C.eventually_gt i)).exists
    rwa [hs, hs', C.simplexAt_angle] at hf

variable {C C'}

/-- Off the surfaces the label of a coloured circle is locally constant. -/
theorem IsColoured.eventually_eq (h : C.IsColoured src tgt) {t : ℝ} {u : L 3}
    (ht : S.label (C.simplexAt t) = some ⟨3, u⟩) :
    ∀ᶠ s in 𝓝 t, S.label (C.simplexAt s) = some ⟨3, u⟩ := by
  obtain ⟨l, r, hl, hr, hf⟩ := C.isColoured_iff_eventually.1 h t
  rcases hf with ⟨v, hv, rfl, rfl⟩ | ⟨y, hy, -⟩
  · rw [← nhdsNE_sup_pure, ← nhdsLT_sup_nhdsGT, eventually_sup, eventually_sup, eventually_pure]
    rw [← hv, ht] at hl hr
    exact ⟨⟨hl, hr⟩, ht⟩
  · rw [ht] at hy
    cases hy

/-- The map `F` is a lift of a map of degree one between circles that keeps the labels. -/
structure IsLift (C : CyclicOrder S) (C' : CyclicOrder S') (F : ℝ → ℝ) : Prop where
  /-- The lift is continuous. -/
  continuous : Continuous F
  /-- The degree is one. -/
  add_two_pi : ∀ t, F (t + 2 * π) = F t + 2 * π
  /-- The labels agree. -/
  label_eq : ∀ t, S'.label (C'.simplexAt (F t)) = S.label (C.simplexAt t)

/-- A lift carries the colouring back if it keeps the signs and the sides of the surfaces. -/
theorem IsLift.isColoured {F : ℝ → ℝ} (hF : C.IsLift C' F) (h : C'.IsColoured src tgt)
    (hs : ∀ t y, S.label (C.simplexAt t) = some ⟨2, y⟩ →
      S'.orient (C'.simplexAt (F t)) = S.orient (C.simplexAt t) ∧
        Tendsto F (𝓝[<] t) (𝓝[<] F t) ∧ Tendsto F (𝓝[>] t) (𝓝[>] F t)) :
    C.IsColoured src tgt := by
  refine C.isColoured_iff_eventually.2 fun t => ?_
  obtain ⟨l, r, hl, hr, hf⟩ := C'.isColoured_iff_eventually.1 h (F t)
  rw [hF.label_eq] at hf
  rcases hf with ⟨u, hu, -⟩ | ⟨y, hy, rfl, rfl⟩
  · have hn' : ∀ᶠ s in 𝓝 t, S.label (C.simplexAt s) = some ⟨3, u⟩ :=
      (hF.continuous.continuousAt.eventually (h.eventually_eq ((hF.label_eq t).trans hu))).mono
        fun s hs => by rwa [hF.label_eq] at hs
    exact ⟨_, _, hn'.filter_mono nhdsWithin_le_nhds, hn'.filter_mono nhdsWithin_le_nhds,
      .inl ⟨u, hu, rfl, rfl⟩⟩
  · obtain ⟨ho, h₁, h₂⟩ := hs t y hy
    rw [← ho]
    exact ⟨_, _, (h₁.eventually hl).mono fun s hs => by rwa [hF.label_eq] at hs,
      (h₂.eventually hr).mono fun s hs => by rwa [hF.label_eq] at hs, .inr ⟨y, hy, rfl, rfl⟩⟩

/-! ### The rays of the surfaces -/

variable (C)

theorem angle_add_mul (i q : ℤ) : C.angle (i + q * C.size) = C.angle i + q * (2 * π) := by
  have hN : (C.size : ℝ) ≠ 0 := (Nat.cast_pos.2 C.size_pos).ne'
  simp only [angle]
  push_cast
  field_simp

theorem letter_angle (i : ℤ) : C.letter (C.angle i) = C.wall (i % C.size).toNat := by
  rw [letter, C.simplexAt_angle]
  rfl

theorem exists_of_letter {t : ℝ} {w : L 2 × ℤˣ} (h : C.letter t = some w) :
    ∃ i, t = C.angle i := by
  obtain ⟨i, hi | hi⟩ := C.exists_angle t
  · exact ⟨i, hi⟩
  · obtain ⟨j, hj⟩ := C.exists_place i
    have h₀ := hj 0
    have h₁ := hj 1
    push_cast at h₀ h₁
    rw [add_zero, add_zero] at h₀
    rw [letter, C.simplexAt_of_mem hi, h₀, h₁] at h
    obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
    have h₂ := S.card_le hx
    rw [Finset.card_pair (C.vertex_ne_succ j)] at h₂
    rw [dif_neg fun h₃ : x.1 = 2 => by rw [h₃] at h₂; exact absurd h₂ (by decide)] at h
    exact absurd h (by simp)

/-- The angles of the surfaces, in the order of the word. -/
theorem exists_rays (hw : C.word ≠ []) : ∃ e : ℤ → ℝ, StrictAnti e ∧
    (∀ i, e (i + C.word.length) = e i - 2 * π) ∧
    (∀ i, C.letter (e i) = C.word[(i % C.word.length).toNat]?) ∧
    ∀ t, (C.letter t).isSome ↔ t ∈ range e := by
  set n := C.word.length with hn
  have hn0 : 0 < n := List.length_pos_iff.2 hw
  have hp : ∀ k, ∃ i < C.size, k < n → C.wall i = C.word[k]? ∧
      (C.wallsBefore (i + 1)).length = n - k := fun k => by
    by_cases hk : k < n
    · obtain ⟨i, hi, h₁, h₂⟩ := C.exists_of_getElem?_word (List.getElem?_eq_getElem hk)
      exact ⟨i, hi, fun _ => ⟨by rw [h₁, List.getElem?_eq_getElem hk], h₂⟩⟩
    · exact ⟨0, C.size_pos, fun h => absurd h hk⟩
  choose p hpN hp using hp
  have hmono : Monotone fun i => (C.wallsBefore i).length := monotone_nat_of_le_succ fun i => by
    rw [C.wallsBefore_succ, List.length_append]
    exact Nat.le_add_right _ _
  have hα : ∀ k, k + 1 < n → C.angle (p (k + 1)) < C.angle (p k) := fun k hk => by
    refine C.strictMono_angle (Int.ofNat_lt.2 (not_le.1 fun hle => ?_))
    have h₁ := hmono (Nat.succ_le_succ hle)
    simp only [Nat.succ_eq_add_one, (hp _ hk).2, (hp k (by omega)).2] at h₁
    omega
  have hα' : C.angle (p 0) - 2 * π < C.angle (p (n - 1)) := by
    have h₁ := C.angle_add_mul (p (n - 1)) 1
    have h₂ := C.strictMono_angle (show (p 0 : ℤ) < p (n - 1) + 1 * C.size by
      have := hpN 0
      omega)
    push_cast at h₁
    linarith
  have hst := isStarGerm_rayAngle (G := {w : ℂ | w = 0 ∨ ∃ i < n, ∃ r : ℝ, 0 < r ∧
    w = 0 + r * Complex.exp (C.angle (p i) * Complex.I)}) (α := fun k => C.angle (p k)) hn0 hα hα'
    (.of_forall fun w => Iff.rfl)
  have hray : ∀ i : ℤ, rayAngle n (fun k => C.angle (p k)) i =
      C.angle (p (i % n).toNat + -(i / n) * C.size) := fun i => by
    rw [rayAngle, C.angle_add_mul]
    push_cast
    ring
  have hlt : ∀ i : ℤ, (i % n).toNat < n := fun i => by
    have := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < n)
    omega
  have hletter : ∀ i : ℤ, C.letter (rayAngle n (fun k => C.angle (p k)) i) =
      C.word[(i % n).toNat]? := fun i => by
    rw [hray, C.letter_angle, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega)
      (Int.ofNat_lt.2 (hpN _)), Int.toNat_natCast, (hp _ (hlt i)).1]
  refine ⟨_, hst.strictAnti, hst.add_eq, hletter, fun t => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨m, rfl⟩ := C.exists_of_letter hw
    rw [C.letter_angle] at hw
    set j := (m % C.size).toNat with hj
    have hN : (0 : ℤ) < C.size := Int.ofNat_lt.2 C.size_pos
    have hj' : (j : ℤ) = m % C.size := Int.toNat_of_nonneg (Int.emod_nonneg _ hN.ne')
    have hjN : j < C.size := by
      have := Int.emod_lt_of_pos m hN
      omega
    have hwj := C.getElem?_word hjN hw
    have hk := (List.getElem?_eq_some_iff.1 hwj).1
    obtain ⟨h₁, h₂⟩ := hp _ hk
    have hsucc : ∀ {i w}, C.wall i = some w →
        (C.wallsBefore (i + 1)).length = (C.wallsBefore i).length + 1 := fun {i w} h => by
      rw [C.wallsBefore_succ, h, List.length_append]
      rfl
    have hle := C.length_wallsBefore_le (i := j + 1) hjN
    have h₃ := hsucc hw
    have h₄ := hsucc (h₁.trans hwj)
    have hpj : p (C.word.length - (C.wallsBefore (j + 1)).length) = j := by
      rcases lt_trichotomy (p (C.word.length - (C.wallsBefore (j + 1)).length)) j with h | h | h
      · have := hmono (Nat.succ_le_of_lt h)
        simp only [Nat.succ_eq_add_one] at this
        omega
      · exact h
      · have := hmono (Nat.succ_le_of_lt h)
        simp only [Nat.succ_eq_add_one] at this
        omega
    refine ⟨(C.word.length - (C.wallsBefore (j + 1)).length : ℕ) + n * -(m / C.size), ?_⟩
    rw [rayAngle_add_mul hk, hpj]
    have := C.angle_add_mul j (m / C.size)
    rw [hj', mul_comm, Int.emod_add_mul_ediv] at this
    rw [this, ← hj']
    push_cast
    ring
  · rintro ⟨i, rfl⟩
    rw [hletter, List.getElem?_eq_getElem (hlt i)]
    rfl

theorem isSome_letter {t : ℝ} :
    (C.letter t).isSome ↔ ∃ y, S.label (C.simplexAt t) = some ⟨2, y⟩ := by
  rw [letter]
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨⟨i, y⟩, hx, h⟩ := Option.bind_eq_some_iff.1 hw
    by_cases hi : i = 2
    · subst hi
      exact ⟨y, hx⟩
    · rw [dif_neg hi] at h
      cases h
  · rintro ⟨y, hy⟩
    rw [hy]
    rfl

theorem word_eq_nil_iff : C.word = [] ↔ ∀ t, ¬(C.letter t).isSome := by
  constructor
  · intro h t ht
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 ht
    obtain ⟨m, rfl⟩ := C.exists_of_letter hw
    rw [C.letter_angle] at hw
    have := C.getElem?_word (by
      have h₁ : (0 : ℤ) < C.size := Int.ofNat_lt.2 C.size_pos
      have h₂ := Int.emod_lt_of_pos m h₁
      have h₃ := Int.emod_nonneg m h₁.ne'
      omega) hw
    simp [h] at this
  · intro h
    by_contra hw
    obtain ⟨e, -, -, -, he⟩ := C.exists_rays hw
    exact h _ ((he (e 0)).2 ⟨0, rfl⟩)

variable {C}

/-- **Maps of degree one between decorated circles.**  Circles are equivalent if maps of degree one
lead from one to the other and back and keep the labels and the signs of the surfaces. -/
theorem equivalent_of_isLift {F G : ℝ → ℝ} (h : C'.IsColoured src tgt) (hF : C.IsLift C' F)
    (hG : C'.IsLift C G) (ho : ∀ t y, S.label (C.simplexAt t) = some ⟨2, y⟩ →
      S'.orient (C'.simplexAt (F t)) = S.orient (C.simplexAt t)) : Equivalent S S' := by
  have hletter : ∀ t, C'.letter (F t) = C.letter t := fun t => by
    rw [letter, letter, hF.label_eq]
    rcases hx : S.label (C.simplexAt t) with _ | ⟨i, y⟩
    · rfl
    · by_cases hi : i = 2
      · subst hi
        simp only [Option.bind_some, ho t y hx]
      · simp only [Option.bind_some, dif_neg hi]
  have hF' : ∀ t, (C'.letter (F t)).isSome ↔ (C.letter t).isSome := fun t => by rw [hletter]
  have hG' : ∀ t, (C.letter (G t)).isSome ↔ (C'.letter t).isSome := fun t => by
    rw [isSome_letter, isSome_letter, hG.label_eq]
  obtain ⟨a, ha, -, ⟨φ⟩⟩ := C'.exists_chart h
  by_cases hw : C.word = []
  · have hw' : C'.word = [] := C'.word_eq_nil_iff.2 fun t ht =>
      C.word_eq_nil_iff.1 hw _ ((hG' t).2 ht)
    refine C.equivalent_of_chart (hF.isColoured h fun t y hy =>
      absurd (C.isSome_letter.2 ⟨y, hy⟩) (C.word_eq_nil_iff.1 hw t)) φ (by rw [hw, hw']) fun _ => ?_
    have hconst : IsLocallyConstant fun t => S'.label (C'.simplexAt t) :=
      (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
        obtain ⟨l, r, -, -, ⟨u, hu, -⟩ | ⟨y, hy, -⟩⟩ := C'.isColoured_iff_eventually.1 h t
        · rw [hu]
          exact h.eventually_eq hu
        · exact absurd (C'.isSome_letter.2 ⟨y, hy⟩) (C'.word_eq_nil_iff.1 hw' t)
    obtain ⟨t, ht⟩ := C.exists_simplexAt_eq (C.size - 1)
    obtain ⟨t', ht'⟩ := C'.exists_simplexAt_eq (C'.size - 1)
    rw [Nat.sub_add_cancel C.size_pos] at ht
    rw [Nat.sub_add_cancel C'.size_pos] at ht'
    rw [← ht, ← hF.label_eq, ← ha, ← ht']
    exact hconst.apply_eq_of_preconnectedSpace _ _
  · have hw' : C'.word ≠ [] := fun h => hw (C.word_eq_nil_iff.2 fun t ht =>
      C'.word_eq_nil_iff.1 h _ ((hF' t).2 ht))
    obtain ⟨e, he, hn, hl, hr⟩ := C.exists_rays hw
    obtain ⟨e', he', hn', hl', hr'⟩ := C'.exists_rays hw'
    have hlen : C'.word.length = C.word.length := le_antisymm
      (le_of_lift Real.two_pi_pos hn he' hn' hF.continuous hF.add_two_pi fun t ht =>
        (hr t).1 ((hF' t).1 ((hr' _).2 ht)))
      (le_of_lift Real.two_pi_pos hn' he hn hG.continuous hG.add_two_pi fun t ht =>
        (hr' t).1 ((hG' t).1 ((hr _).2 ht)))
    rw [hlen] at hn' hl'
    obtain ⟨k, hk⟩ := exists_shift_of_lift Real.two_pi_pos he hn he' hn' hF.continuous hF.add_two_pi
      fun t => by rw [← hr, ← hr', hF']
    refine C.equivalent_of_chart (hF.isColoured h fun t y hy => ⟨ho t y hy, ?_⟩) φ ?_
      fun h => absurd h hw'
    · obtain ⟨i, rfl⟩ := (hr t).1 (C.isSome_letter.2 ⟨y, hy⟩)
      have h₁ := hk (i - 1)
      rw [sub_add_cancel, show i - 1 + k + 1 = i + k by ring] at h₁
      rw [(hk i).1]
      have hc : Tendsto F (𝓝 (e i)) (𝓝 (e' (i + k))) := (hk i).1 ▸ hF.continuous.continuousAt
      exact ⟨tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds,
          mem_of_superset (Ioo_mem_nhdsLT (he (lt_add_one i))) fun s hs => ((hk i).2 s hs).2⟩,
        tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds,
          mem_of_superset (Ioo_mem_nhdsGT (he (sub_one_lt i))) fun s hs => (h₁.2 s hs).1⟩⟩
    · set n := C.word.length with hn
      have hn0 : (0 : ℤ) < n := Int.ofNat_lt.2 (List.length_pos_iff.2 hw)
      refine List.IsRotated.symm ⟨(k % n).toNat, List.ext_getElem? fun m => ?_⟩
      rcases lt_or_ge m n with hm | hm
      · have h₁ := hletter (e m)
        have h₂ : (m : ℤ) % n = m := Int.emod_eq_of_lt (by omega) (by omega)
        rw [(hk m).1, hl, hl', h₂, Int.toNat_natCast] at h₁
        rw [List.getElem?_rotate (hlen ▸ hm), hlen, ← h₁]
        congr 1
        zify
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn0.ne'),
          Int.toNat_of_nonneg (Int.emod_nonneg _ hn0.ne')]
        simp
      · rw [List.getElem?_eq_none (by rwa [List.length_rotate, hlen]), List.getElem?_eq_none hm]

end DefectTQFT.StratifiedComplex.CyclicOrder

end
