/-
Tests for centred triangles and loxodromic automorphisms.
-/
import Canon.Combinatorics.SimpleGraph.Hyperbolic
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Tests for hyperbolicity of graphs

The complete graph on three vertices is `1`-hyperbolic and not `k`-hyperbolic for `k < 1`; the
square grid is `k`-hyperbolic for no `k`; the line is `0`-hyperbolic and the cycle on seven
vertices is `1`-hyperbolic with centres that may lie off the first side.  The shift of the line is
loxodromic, as is the shift of the comb with hairs of every length; the identity is not, nor is the shift of the integers with an edge for every difference
`2 ^ k`.  A graph that is not connected is neither hyperbolic nor has it loxodromic automorphisms.
-/

namespace SimpleGraph.HyperbolicSanity

variable {V : Type*} {G : SimpleGraph V}

theorem abs_sub_le_length (f : V → ℤ) (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) {a b : V}
    (p : G.Walk a b) : |f a - f b| ≤ p.length := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    rw [SimpleGraph.Walk.length_cons]
    push_cast
    linarith [abs_sub_le (f a) (f b) (f c), hf a b h]

theorem abs_sub_le_dist (f : V → ℤ) (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) {a b : V}
    (h : G.Reachable a b) : |f a - f b| ≤ G.dist a b := by
  obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist
  exact hp ▸ abs_sub_le_length f hf p

/-! ### The triangle -/

theorem connected_triangle : (⊤ : SimpleGraph (Fin 3)).Connected :=
  SimpleGraph.connected_top

/-- The complete graph on three vertices is `1`-hyperbolic. -/
theorem isCentredHyperbolic_triangle :
    (⊤ : SimpleGraph (Fin 3)).IsCentredHyperbolic 1 := by
  refine ⟨connected_triangle, fun x y z p q r _ _ _ =>
    ⟨x, ⟨x, p.start_mem_support, by simp⟩, ⟨y, q.start_mem_support, ?_⟩,
      x, r.end_mem_support, by simp⟩⟩
  rcases eq_or_ne x y with rfl | h
  · simp
  · simp [SimpleGraph.dist_top_of_ne h]

/-- It is not `k`-hyperbolic for `k < 1`: no vertex lies on all three sides. -/
theorem not_isCentredHyperbolic_triangle {k : ℝ} (hk : k < 1) :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsCentredHyperbolic k := by
  rintro ⟨-, h⟩
  let p : (⊤ : SimpleGraph (Fin 3)).Walk 0 1 := .cons (by decide) .nil
  let q : (⊤ : SimpleGraph (Fin 3)).Walk 1 2 := .cons (by decide) .nil
  let r : (⊤ : SimpleGraph (Fin 3)).Walk 2 0 := .cons (by decide) .nil
  have hd : ∀ a b : Fin 3, a ≠ b → (⊤ : SimpleGraph (Fin 3)).dist a b = 1 :=
    fun a b hab => SimpleGraph.dist_top_of_ne hab
  obtain ⟨c, ⟨a, ha, hca⟩, ⟨b, hb, hcb⟩, d, hd', hcd⟩ :=
    h 0 1 2 p q r (by simp [p, hd]) (by simp [q, hd]) (by simp [r, hd])
  have key : ∀ v, ((⊤ : SimpleGraph (Fin 3)).dist c v : ℝ) ≤ k → v = c := fun v hv => by
    by_contra hne
    rw [hd c v (Ne.symm hne)] at hv
    norm_num at hv
    linarith
  simp [p, key a hca] at ha
  simp [q, key b hcb] at hb
  simp [r, key d hcd] at hd'
  rcases ha with rfl | rfl <;> simp_all

/-! ### The square grid -/

/-- The square grid. -/
def grid : SimpleGraph (ℤ × ℤ) where
  Adj a b := |a.1 - b.1| + |a.2 - b.2| = 1
  symm := ⟨fun a b h => by simpa [abs_sub_comm] using h⟩
  loopless := ⟨fun a h => by simp at h⟩

theorem adj_grid_fst {a b : ℤ × ℤ} (h : grid.Adj a b) : |a.1 - b.1| ≤ 1 := by
  have := abs_nonneg (a.2 - b.2)
  change |a.1 - b.1| + |a.2 - b.2| = 1 at h
  omega

theorem adj_grid_snd {a b : ℤ × ℤ} (h : grid.Adj a b) : |a.2 - b.2| ≤ 1 := by
  have := abs_nonneg (a.1 - b.1)
  change |a.1 - b.1| + |a.2 - b.2| = 1 at h
  omega

theorem adj_grid_sum {a b : ℤ × ℤ} (h : grid.Adj a b) :
    |(a.1 + a.2) - (b.1 + b.2)| ≤ 1 := by
  change |a.1 - b.1| + |a.2 - b.2| = 1 at h
  have := abs_add_le (a.1 - b.1) (a.2 - b.2)
  rw [show (a.1 + a.2) - (b.1 + b.2) = (a.1 - b.1) + (a.2 - b.2) by ring]
  omega

theorem exists_straight (d : ℤ × ℤ) (hd : |d.1| + |d.2| = 1) (a : ℤ × ℤ) (n : ℕ) :
    ∃ p : grid.Walk a (a + (n : ℤ) • d), p.length = n ∧
      ∀ v ∈ p.support, ∃ i : ℕ, i ≤ n ∧ v = a + (i : ℤ) • d := by
  induction n generalizing a with
  | zero => exact ⟨(Walk.nil : grid.Walk a a).copy rfl (by simp), by simp,
      fun v hv => ⟨0, le_rfl, by simpa using hv⟩⟩
  | succ n ih =>
    have hadj : grid.Adj a (a + d) := by
      change |a.1 - (a.1 + d.1)| + |a.2 - (a.2 + d.2)| = 1
      simpa using hd
    obtain ⟨p, hp, hps⟩ := ih (a + d)
    refine ⟨(Walk.cons hadj p).copy rfl (by push_cast; rw [add_zsmul, one_zsmul]; abel), by simp [hp], fun v hv => ?_⟩
    simp only [Walk.support_copy, Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := hps v hv
      exact ⟨i + 1, by omega, by push_cast; rw [add_zsmul, one_zsmul]; abel⟩

/-- The grid is not `k`-hyperbolic for any `k`: two sides of a square and its diagonal staircase,
taken along the other two sides, have no common centre. -/
theorem not_isCentredHyperbolic_grid (k : ℝ) : ¬ grid.IsCentredHyperbolic k := by
  rintro ⟨hc, h⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * k)
  obtain ⟨p, hp, hps⟩ := exists_straight (1, 0) (by simp) (0, 0) m
  obtain ⟨q, hq, hqs⟩ := exists_straight (0, 1) (by simp) ((0, 0) + (m : ℤ) • (1, 0)) m
  obtain ⟨r₁, hr₁, hr₁s⟩ := exists_straight (-1, 0) (by simp)
    ((0, 0) + (m : ℤ) • (1, 0) + (m : ℤ) • (0, 1)) m
  obtain ⟨r₂, hr₂, hr₂s⟩ := exists_straight (0, -1) (by simp) (0, (m : ℤ)) m
  have e1 : ((0, 0) + (m : ℤ) • (1, 0) + (m : ℤ) • (0, 1) + (m : ℤ) • (-1, 0) : ℤ × ℤ) =
      (0, (m : ℤ)) := by simp
  have e2 : ((0, (m : ℤ)) + (m : ℤ) • (0, -1) : ℤ × ℤ) = (0, 0) := by simp
  let r := (r₁.copy rfl e1).append (r₂.copy rfl e2)
  have hlen : ∀ {a b : ℤ × ℤ} (w : grid.Walk a b) (f : ℤ × ℤ → ℤ),
      (∀ u v, grid.Adj u v → |f u - f v| ≤ 1) → |f a - f b| = w.length →
        w.length = grid.dist a b := fun w f hf he => by
    refine le_antisymm ?_ (SimpleGraph.dist_le w)
    have := abs_sub_le_dist f hf w.reachable
    omega
  obtain ⟨c, ⟨u, hu, hcu⟩, ⟨v, hv, hcv⟩, w, hw, hcw⟩ :=
    h _ _ _ p q r (hlen p (·.1) (fun _ _ => adj_grid_fst) (by simp [hp]))
      (hlen q (·.2) (fun _ _ => adj_grid_snd) (by simp [hq]))
      (hlen r (fun a => a.1 + a.2) (fun _ _ => adj_grid_sum) (by simp [r, hr₁, hr₂]))
  have bd : ∀ (f : ℤ × ℤ → ℤ), (∀ a b, grid.Adj a b → |f a - f b| ≤ 1) → ∀ z,
      (grid.dist c z : ℝ) ≤ k → |((f c : ℤ) : ℝ) - f z| ≤ k := fun f hf z hz => by
    have h1 := abs_sub_le_dist f hf (hc c z)
    have h2 : ((|f c - f z| : ℤ) : ℝ) ≤ ((grid.dist c z : ℤ) : ℝ) := Int.cast_le.2 h1
    push_cast at h2
    linarith
  obtain ⟨i, hi, rfl⟩ := hps u hu
  obtain ⟨j, hj, rfl⟩ := hqs v hv
  have b1 := bd (·.2) (fun _ _ => adj_grid_snd) _ hcu
  have b2 := bd (·.1) (fun _ _ => adj_grid_fst) _ hcv
  simp at b1 b2
  simp only [r, Walk.mem_support_append_iff, Walk.support_copy] at hw
  rw [abs_le] at b1 b2
  rcases hw with hw | hw
  · obtain ⟨l, hl, rfl⟩ := hr₁s w hw
    have b3 := bd (·.2) (fun _ _ => adj_grid_snd) _ hcw
    simp [abs_le] at b3
    linarith
  · obtain ⟨l, hl, rfl⟩ := hr₂s w hw
    have b3 := bd (·.1) (fun _ _ => adj_grid_fst) _ hcw
    simp [abs_le] at b3
    linarith

/-! ### Loxodromic automorphisms of the line -/

/-- The line with the integers as vertices. -/
def line : SimpleGraph ℤ where
  Adj a b := |a - b| = 1
  symm := ⟨fun a b h => by simpa [abs_sub_comm] using h⟩
  loopless := ⟨fun a h => by simp at h⟩

/-- The shift by one. -/
def shift : line ≃g line where
  toEquiv := Equiv.addRight 1
  map_rel_iff' := by intro a b; simp [line]

theorem exists_walk_line (a : ℤ) (n : ℕ) : ∃ p : line.Walk a (a + n), p.length = n := by
  induction n generalizing a with
  | zero => exact ⟨(Walk.nil : line.Walk a a).copy rfl (by simp), by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (a + 1)
    have hadj : line.Adj a (a + 1) := by simp [line]
    exact ⟨(Walk.cons hadj p).copy rfl (by push_cast; ring), by simp [hp]⟩

theorem connected_line : line.Connected := by
  refine ⟨fun a b => ?_⟩
  rcases le_total a b with h | h
  · obtain ⟨p, -⟩ := exists_walk_line a (b - a).toNat
    exact ⟨p.copy rfl (by omega)⟩
  · obtain ⟨p, -⟩ := exists_walk_line b (a - b).toNat
    exact ⟨(p.copy rfl (by omega)).reverse⟩

theorem dist_line (a b : ℤ) : (line.dist a b : ℤ) = |a - b| := by
  refine le_antisymm ?_ (abs_sub_le_dist id (fun _ _ h => le_of_eq h) (connected_line a b))
  rcases le_total a b with h | h
  · obtain ⟨p, hp⟩ := exists_walk_line a (b - a).toNat
    have := SimpleGraph.dist_le (p.copy rfl (show a + ((b - a).toNat : ℤ) = b by omega))
    rw [Walk.length_copy, hp] at this
    rw [abs_sub_comm, abs_of_nonneg (by omega)]
    omega
  · obtain ⟨p, hp⟩ := exists_walk_line b (a - b).toNat
    have := SimpleGraph.dist_le (p.copy rfl (show b + ((a - b).toNat : ℤ) = a by omega))
    rw [Walk.length_copy, hp, SimpleGraph.dist_comm] at this
    rw [abs_of_nonneg (by omega)]
    omega

theorem shift_zpow_apply (i a : ℤ) : (shift ^ i) a = a + i := by
  induction i using Int.induction_on generalizing a with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, RelIso.mul_apply, ih]
    change a + 1 + _ = _
    ring
  | pred i ih =>
    rw [zpow_sub_one, RelIso.mul_apply, ih]
    change a + -1 + _ = _
    ring

/-- The shift of the line is loxodromic, with orbit maps isometric embeddings. -/
theorem isLoxodromic_shift : IsLoxodromic shift := by
  refine ⟨connected_line, fun v => ⟨1, 0, le_rfl, le_rfl, fun i j => ?_⟩⟩
  have h : (line.dist ((shift ^ i) v) ((shift ^ j) v) : ℝ) = |(i : ℝ) - j| := by
    rw [shift_zpow_apply, shift_zpow_apply]
    have h1 := dist_line (v + i) (v + j)
    rw [show v + i - (v + j) = i - j by ring] at h1
    have h2 : ((line.dist (v + i) (v + j) : ℤ) : ℝ) = ((|i - j| : ℤ) : ℝ) := by rw [h1]
    push_cast at h2
    exact h2
  constructor <;> simp [h]

/-- The identity of the line is not loxodromic. -/
theorem not_isLoxodromic_one : ¬ IsLoxodromic (1 : line ≃g line) := by
  rintro ⟨-, h⟩
  obtain ⟨L, C, hL, -, hb⟩ := h 0
  obtain ⟨n, hn⟩ := exists_nat_gt (C * L)
  have h1 := (hb n 0).1
  simp at h1
  rw [div_le_iff₀ (by linarith)] at h1
  linarith

/-- A walk of the line passes through every vertex between its ends. -/
theorem mem_support_line {a b : ℤ} (p : line.Walk a b) {v : ℤ} (hv : min a b ≤ v)
    (hv' : v ≤ max a b) : v ∈ p.support := by
  induction p with
  | nil => simp at hv hv'; simp; omega
  | @cons a b c h q ih =>
    rw [Walk.support_cons, List.mem_cons]
    by_cases hva : v = a
    · exact Or.inl hva
    · have h' : |a - b| = 1 := h
      rw [abs_eq one_pos.le] at h'
      exact Or.inr (ih (by omega) (by omega))

/-- The line is `0`-hyperbolic: the middle one of the corners lies on all three sides. -/
theorem isCentredHyperbolic_line : line.IsCentredHyperbolic 0 := by
  refine ⟨connected_line, fun x y z p q r _ _ _ => ?_⟩
  obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ : ∃ c, min x y ≤ c ∧ c ≤ max x y ∧ min y z ≤ c ∧
      c ≤ max y z ∧ min z x ≤ c ∧ c ≤ max z x :=
    ⟨max (min x y) (min (max x y) z), by omega, by omega, by omega, by omega, by omega, by omega⟩
  exact ⟨c, ⟨c, mem_support_line p h1 h2, by simp⟩, ⟨c, mem_support_line q h3 h4, by simp⟩,
    c, mem_support_line r h5 h6, by simp⟩

/-- The integers, two of them adjacent when they differ by a power of `2`. -/
def powers : SimpleGraph ℤ where
  Adj a b := ∃ k : ℕ, |a - b| = 2 ^ k
  symm := ⟨fun a b ⟨k, h⟩ => ⟨k, abs_sub_comm a b ▸ h⟩⟩
  loopless := ⟨fun a ⟨k, h⟩ => by simp at h; exact absurd h (pow_pos two_pos k).ne⟩

/-- The shift by one. -/
def powShift : powers ≃g powers where
  toEquiv := Equiv.addRight 1
  map_rel_iff' := by intro a b; simp [powers]

theorem powShift_zpow_apply (i a : ℤ) : (powShift ^ i) a = a + i := by
  induction i using Int.induction_on generalizing a with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, RelIso.mul_apply, ih]
    change a + 1 + _ = _
    ring
  | pred i ih =>
    rw [zpow_sub_one, RelIso.mul_apply, ih]
    change a + -1 + _ = _
    ring

/-- An automorphism with unbounded orbits that are not quasi-geodesics is not loxodromic: the
shift reaches `2 ^ m` in one step. -/
theorem not_isLoxodromic_powShift : ¬ IsLoxodromic powShift := by
  rintro ⟨-, h⟩
  obtain ⟨L, C, hL, -, hb⟩ := h 0
  obtain ⟨n, hn⟩ := exists_nat_gt (L * (1 + C))
  have h1 := (hb ((2 : ℤ) ^ n) 0).1
  rw [powShift_zpow_apply, powShift_zpow_apply] at h1
  have hd : powers.dist (0 + (2 : ℤ) ^ n) (0 + 0) = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.2 ⟨n, by simp⟩
  rw [hd] at h1
  have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  push_cast at h1
  rw [sub_zero, abs_of_nonneg (by positivity), sub_le_iff_le_add, div_le_iff₀ (by linarith)] at h1
  linarith [h1, h2, hn]

/-! ### Properties -/

/-- One vertex with a quasi-isometrically embedded orbit suffices: another orbit stays at bounded
distance from it. -/
theorem isLoxodromic_iff_exists_vertex (hG : G.Connected) (e : G ≃g G) :
    IsLoxodromic e ↔ ∃ v : V, ∃ L C : ℝ, 1 ≤ L ∧ 0 ≤ C ∧ ∀ i j : ℤ,
      |(i : ℝ) - j| / L - C ≤ G.dist ((e ^ i) v) ((e ^ j) v) ∧
        (G.dist ((e ^ i) v) ((e ^ j) v) : ℝ) ≤ L * |(i : ℝ) - j| + C := by
  refine ⟨fun h => ?_, fun ⟨v, L, C, hL, hC, hb⟩ => ⟨hG, fun w => ?_⟩⟩
  · obtain ⟨v⟩ := hG.nonempty
    exact ⟨v, h.2 v⟩
  refine ⟨L, C + 2 * G.dist v w, hL, by positivity, fun i j => ?_⟩
  have hiso : ∀ (f : G ≃g G) (a b : V), G.dist (f a) (f b) = G.dist a b := fun f a b => by
    refine le_antisymm ?_ ?_
    · obtain ⟨p, hp⟩ := (hG a b).exists_walk_length_eq_dist
      calc G.dist (f a) (f b) ≤ (p.map f.toHom).length := SimpleGraph.dist_le _
        _ = G.dist a b := by rw [Walk.length_map, hp]
    · obtain ⟨p, hp⟩ := (hG (f a) (f b)).exists_walk_length_eq_dist
      calc G.dist a b ≤ ((p.map f.symm.toHom).copy (f.symm_apply_apply a)
            (f.symm_apply_apply b)).length := SimpleGraph.dist_le _
        _ = G.dist (f a) (f b) := by rw [Walk.length_copy, Walk.length_map, hp]
  have h1 := hG.dist_triangle (u := (e ^ i) v) (v := (e ^ i) w) (w := (e ^ j) v)
  have h2 := hG.dist_triangle (u := (e ^ i) w) (v := (e ^ j) w) (w := (e ^ j) v)
  have h3 := hG.dist_triangle (u := (e ^ i) w) (v := (e ^ i) v) (w := (e ^ j) w)
  have h4 := hG.dist_triangle (u := (e ^ i) v) (v := (e ^ j) v) (w := (e ^ j) w)
  rw [hiso] at h1 h2 h3 h4
  have := hb i j
  rw [SimpleGraph.dist_comm (u := w) (v := v)] at h2 h3
  replace h1 := (Nat.cast_le (α := ℝ)).2 h1
  replace h2 := (Nat.cast_le (α := ℝ)).2 h2
  replace h3 := (Nat.cast_le (α := ℝ)).2 h3
  replace h4 := (Nat.cast_le (α := ℝ)).2 h4
  push_cast at h1 h2 h3 h4
  constructor <;> linarith

/-- The inverse of a loxodromic automorphism is loxodromic. -/
theorem isLoxodromic_inv {e : G ≃g G} (h : IsLoxodromic e) : IsLoxodromic e⁻¹ := by
  refine ⟨h.1, fun v => ?_⟩
  obtain ⟨L, C, hL, hC, hb⟩ := h.2 v
  refine ⟨L, C, hL, hC, fun i j => ?_⟩
  have := hb (-i) (-j)
  rw [inv_zpow', inv_zpow']
  rwa [show |((-i : ℤ) : ℝ) - (-j : ℤ)| = |(i : ℝ) - j| by
    push_cast; rw [neg_sub_neg, abs_sub_comm]] at this

/-- The line with a hair of every length at each vertex. -/
def comb : SimpleGraph (ℤ × ℕ) where
  Adj a b := (a.1 = b.1 ∧ (a.2 = b.2 + 1 ∨ b.2 = a.2 + 1)) ∨
    (a.2 = 0 ∧ b.2 = 0 ∧ |a.1 - b.1| = 1)
  symm := ⟨fun a b h => h.imp (fun h => ⟨h.1.symm, h.2.symm⟩)
    fun h => ⟨h.2.1, h.1, abs_sub_comm a.1 b.1 ▸ h.2.2⟩⟩
  loopless := ⟨fun a h => by rcases h with ⟨-, h⟩ | ⟨-, -, h⟩ <;> simp at h⟩

/-- The shift along the comb. -/
def combShift : comb ≃g comb where
  toEquiv := (Equiv.addRight (1 : ℤ)).prodCongr (Equiv.refl ℕ)
  map_rel_iff' := by intro a b; simp [comb]

theorem combShift_zpow_apply (i : ℤ) (a : ℤ × ℕ) : (combShift ^ i) a = (a.1 + i, a.2) := by
  induction i using Int.induction_on generalizing a with
  | zero => simp
  | succ i ih =>
    rw [zpow_add_one, RelIso.mul_apply, ih]
    exact Prod.ext (show a.1 + 1 + (i : ℤ) = a.1 + ((i : ℤ) + 1) by ring) rfl
  | pred i ih =>
    rw [zpow_sub_one, RelIso.mul_apply, ih]
    exact Prod.ext (show a.1 + -1 + (-(i : ℤ)) = a.1 + (-(i : ℤ) - 1) by ring) rfl

/-- The spine of the comb is a copy of the line. -/
def spine : line →g comb where
  toFun a := (a, 0)
  map_rel' h := Or.inr ⟨rfl, rfl, h⟩

theorem connected_comb : comb.Connected := by
  have hh : ∀ (a : ℤ) (n : ℕ), comb.Reachable (a, n) (a, 0) := fun a n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (SimpleGraph.Adj.reachable (show comb.Adj (a, n + 1) (a, n) from
        Or.inl ⟨rfl, Or.inl rfl⟩)).trans ih
  exact ⟨fun a b => ((hh a.1 a.2).trans ((connected_line a.1 b.1).map spine)).trans
    (hh b.1 b.2).symm⟩

/-- The shift of the comb is loxodromic, though the constants of the orbit of a vertex grow with
the length of its hair. -/
theorem isLoxodromic_combShift : IsLoxodromic combShift := by
  refine (isLoxodromic_iff_exists_vertex connected_comb _).2
    ⟨(0, 0), 1, 0, le_rfl, le_rfl, fun i j => ?_⟩
  rw [combShift_zpow_apply, combShift_zpow_apply, zero_add, zero_add]
  have h1 := abs_sub_le_dist (fun a : ℤ × ℕ => a.1) (fun a b h => by
    rcases h with ⟨h, -⟩ | ⟨-, -, h⟩
    · simp [h]
    · exact h.le) (connected_comb (i, 0) (j, 0))
  obtain ⟨p, hp⟩ := (connected_line i j).exists_walk_length_eq_dist
  have h2 := SimpleGraph.dist_le (p.map spine)
  rw [Walk.length_map, hp] at h2
  have h3 := dist_line i j
  have h4 : ((comb.dist (i, 0) (j, 0) : ℤ) : ℝ) = ((|i - j| : ℤ) : ℝ) := by
    congr 1
    change comb.dist (i, 0) (j, 0) ≤ line.dist i j at h2
    simp only at h1
    omega
  push_cast at h4
  constructor <;> simp [h4]

/-! ### Graphs that are not connected -/

/-- Two vertices without an edge are not hyperbolic: the graph is not connected. -/
theorem not_isCentredHyperbolic_twoPoints (k : ℝ) :
    ¬ (⊥ : SimpleGraph Bool).IsCentredHyperbolic k := by
  rintro ⟨h, -⟩
  exact absurd (SimpleGraph.reachable_bot.1 (h true false)) (by decide)

/-- The shift of each of two disjoint lines. -/
def twoLines : SimpleGraph (Bool × ℤ) where
  Adj a b := a.1 = b.1 ∧ |a.2 - b.2| = 1
  symm := ⟨fun a b h => ⟨h.1.symm, abs_sub_comm a.2 b.2 ▸ h.2⟩⟩
  loopless := ⟨fun a h => by simp at h⟩

/-- The shift by one on both lines. -/
def twoShift : twoLines ≃g twoLines where
  toEquiv := (Equiv.refl Bool).prodCongr (Equiv.addRight 1)
  map_rel_iff' := by intro a b; simp [twoLines]

/-- A graph that is not connected has no loxodromic automorphism. -/
theorem not_isLoxodromic_twoShift : ¬ IsLoxodromic twoShift := by
  rintro ⟨h, -⟩
  obtain ⟨p⟩ := h (true, 0) (false, 0)
  have key : ∀ {a b : Bool × ℤ}, twoLines.Walk a b → a.1 = b.1 := by
    intro a b q
    induction q with
    | nil => rfl
    | cons h _ ih => exact h.1.trans ih
  exact Bool.noConfusion (key p)

/-! ### The cycle with seven vertices -/

/-- The cycle with seven vertices. -/
def seven : SimpleGraph (Fin 7) where
  Adj a b := b = a + 1 ∨ a = b + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by revert h; revert a; decide⟩

/-- The number of steps between two vertices the shorter way round. -/
def steps (a b : Fin 7) : ℕ := min (b - a).val (a - b).val

theorem exists_closer : ∀ a b : Fin 7, steps a b ≠ 0 →
    ∃ c, (c = a + 1 ∨ a = c + 1) ∧ steps c b + 1 = steps a b := by decide

theorem steps_le_length {a b : Fin 7} (p : seven.Walk a b) : steps a b ≤ p.length := by
  induction p with
  | @nil a => revert a; decide
  | @cons a b c h q ih =>
    have key : ∀ u v w : Fin 7, (v = u + 1 ∨ u = v + 1) → steps u w ≤ steps v w + 1 := by decide
    exact (key a b c h).trans (Nat.add_le_add_right ih 1)

theorem exists_walk_seven : ∀ (n : ℕ) (a b : Fin 7), steps a b = n →
    ∃ p : seven.Walk a b, p.length = n := by
  intro n
  induction n with
  | zero =>
    intro a b h
    have key : ∀ u v : Fin 7, steps u v = 0 → u = v := by decide
    obtain rfl := key a b h
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    intro a b h
    obtain ⟨c, hc, hd⟩ := exists_closer a b (by omega)
    obtain ⟨p, hp⟩ := ih c b (by omega)
    exact ⟨.cons (show seven.Adj a c from hc) p, congrArg (· + 1) hp⟩

theorem dist_seven (a b : Fin 7) : seven.dist a b = steps a b := by
  obtain ⟨p, hp⟩ := exists_walk_seven _ a b rfl
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact le_antisymm (hp ▸ SimpleGraph.dist_le p) (hq ▸ steps_le_length q)

theorem connected_seven : seven.Connected :=
  ⟨fun a b => (exists_walk_seven _ a b rfl).choose.reachable⟩

theorem mem_geodesic {a b : Fin 7} (p : seven.Walk a b) :
    p.length ≤ steps a b → ∀ v, steps a v + steps v b = steps a b → v ∈ p.support := by
  induction p with
  | @nil a =>
    intro _ v hv
    have key : ∀ u v : Fin 7, steps u v + steps v u = steps u u → v = u := by decide
    simp [key a v hv]
  | @cons a b c h q ih =>
    intro hlen v hv
    rw [Walk.length_cons] at hlen
    rw [Walk.support_cons, List.mem_cons]
    have key : ∀ a b c v : Fin 7, (b = a + 1 ∨ a = b + 1) → v ≠ a →
        steps b c + 1 ≤ steps a c → steps a v + steps v c = steps a c →
        steps b v + steps v c = steps b c := by decide
    by_cases hva : v = a
    · exact Or.inl hva
    · have := steps_le_length q
      have key' : ∀ a b c : Fin 7, (b = a + 1 ∨ a = b + 1) → steps a c ≤ steps b c + 1 := by
        decide
      have := key' a b c h
      exact Or.inr (ih (by omega) v (key a b c v h hva (by omega) hv))

theorem exists_centre : ∀ x y z : Fin 7, ∃ c : Fin 7,
    (∃ v, steps c v ≤ 1 ∧ steps x v + steps v y = steps x y) ∧
    (∃ v, steps c v ≤ 1 ∧ steps y v + steps v z = steps y z) ∧
    ∃ v, steps c v ≤ 1 ∧ steps z v + steps v x = steps z x := by decide

/-- Triangles in the seven-cycle are `1`-centred, at a vertex that need not lie on the first side
and whose three distances to the sides may each be as large as `1`. -/
theorem isCentredHyperbolic_seven : seven.IsCentredHyperbolic 1 := by
  refine ⟨connected_seven, fun x y z p q r hp hq hr => ?_⟩
  obtain ⟨c, ⟨u, hu, hu'⟩, ⟨v, hv, hv'⟩, w, hw, hw'⟩ := exists_centre x y z
  rw [dist_seven] at hp hq hr
  refine ⟨c, ⟨u, mem_geodesic p hp.le u hu', ?_⟩, ⟨v, mem_geodesic q hq.le v hv', ?_⟩,
    w, mem_geodesic r hr.le w hw', ?_⟩ <;>
  · rw [dist_seven]
    exact_mod_cast ‹steps c _ ≤ 1›

end SimpleGraph.HyperbolicSanity
