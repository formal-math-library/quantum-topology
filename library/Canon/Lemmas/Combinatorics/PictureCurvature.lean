import Canon.Lemmas.CombinatorialMap.GenusZeroCycles
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Curvature of spherical pictures

A picture is a map of genus zero whose darts carry a letter and a position in a group, each vertex
being either a tail (two inverse letters) or lying in a cell, a coset with its relations. If the
relations of the cell `c` change their generator at least `2 m c` times and the reciprocals of the
`m` of three cells around a triangle add to at most one, the flows of a picture in all cells
vanish: a picture with the most faces, fewest cell darts and fewest vertices has no cell darts,
because its angles `π / m c` have total curvature below that of the spheres it consists of.

* `PictureCurvature.Geometry`: the cells and their properties.
* `PictureCurvature.Picture`, `PictureCurvature.Picture.flow`: pictures and their flows.
* `PictureCurvature.Picture.flow_eq_zero`: the flows vanish.
-/

open Equiv CombinatorialMapB
open scoped Real

namespace PictureCurvature

variable {β G C : Type*} [Group G]

/-- Cells with at least two generators each, such that two cells with two common generators at
one position coincide, relations are long and triangles are not spherical. -/
structure Geometry (ν : β → G) (C : Type*) where
  /-- The generators of a cell. -/
  gens : C → Set β
  /-- The positions of a cell. -/
  verts : C → Set G
  /-- The length of a corner of a cell. -/
  order : C → ℕ
  two_le_order : ∀ c, 2 ≤ order c
  eq_of_mem : ∀ c c' g, ∀ a b : β, a ≠ b → a ∈ gens c → b ∈ gens c → a ∈ gens c' → b ∈ gens c' →
    g ∈ verts c → g ∈ verts c' → c = c'
  two_mul_order_le : ∀ c, ∀ (n : ℕ) (f : ℕ → β × Bool), 0 < n → (∀ i, f (i + n) = f i) →
    (∀ i, (f i).1 ∈ gens c) → (∀ i, f (i + 1) ≠ ((f i).1, !(f i).2)) →
    ((List.range n).map fun i => letterValue ν (f i)).prod = 1 →
    ∀ S : Finset ℕ, (∀ i, i < n → (f i).1 ≠ (f (i + 1)).1 → i ∈ S) → 2 * order c ≤ S.card
  triangle : ∀ c₁ c₂ c₃, ∀ a b d : β, a ≠ b → b ≠ d → d ≠ a → a ∈ gens c₁ → b ∈ gens c₁ →
    b ∈ gens c₂ → d ∈ gens c₂ → d ∈ gens c₃ → a ∈ gens c₃ →
    (1 / order c₁ + 1 / order c₂ + 1 / order c₃ : ℝ) ≤ 1

variable {ν : β → G}

/-- A map of genus zero with a letter and a position at each dart, each vertex a tail or in a
cell. -/
structure Picture (𝒢 : Geometry ν C) (D : Type*) where
  /-- The rotation. -/
  rot : Perm D
  /-- The edges. -/
  edge : Perm D
  /-- The letter of a dart. -/
  lab : D → β × Bool
  /-- The position of a dart. -/
  pos : D → G
  /-- The cell of the vertex of a dart. -/
  cell : D → Option C
  edge_edge : ∀ x, edge (edge x) = x
  edge_ne : ∀ x, edge x ≠ x
  lab_edge : ∀ x, lab (edge x) = ((lab x).1, !(lab x).2)
  pos_edge : ∀ x, pos (edge x) = pos x * letterValue ν (lab x)
  genus : IsGenusZero rot edge
  pos_rot : ∀ x, pos (rot x) = pos (edge x)
  cell_rot : ∀ x, cell (rot x) = cell x
  tail : ∀ x, cell x = none →
    rot (rot x) = x ∧ rot x ≠ x ∧ lab (rot x) = ((lab x).1, !(lab x).2)
  mem_cell : ∀ x c, cell x = some c → (lab x).1 ∈ 𝒢.gens c ∧ pos x ∈ 𝒢.verts c

variable {𝒢 : Geometry ν C} {D : Type*}

namespace Picture

variable (P : Picture 𝒢 D)

open Classical in
/-- What a dart contributes to the flow of the cell `c` along the edge `e`. -/
noncomputable def contribution (c : C) (e : G × β) (x : D) : ℤ :=
  if P.cell x = some c then
    bif (P.lab x).2 then (if (P.pos x, (P.lab x).1) = e then 1 else 0)
    else -(if (P.pos (P.edge x), (P.lab x).1) = e then 1 else 0)
  else 0

/-- The flow of the vertices of the cell `c`. -/
noncomputable def flow [Fintype D] (c : C) (e : G × β) : ℤ := ∑ x, P.contribution c e x

/-- The positions are constant along faces. -/
theorem pos_face {x y : D} (h : (P.rot * P.edge).SameCycle x y) : P.pos x = P.pos y := by
  refine Perm.SameCycle.rel_of_forall_rel_apply (r := fun u v => P.pos u = P.pos v)
    ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩ (fun u => ?_) h
  rw [Perm.mul_apply, P.pos_rot, P.edge_edge]

/-- The number of vertices. -/
noncomputable def numVerts : ℕ := Nat.card (Quotient (Perm.SameCycle.setoid P.rot))

/-- The number of faces. -/
noncomputable def numFaces : ℕ := Nat.card (Quotient (Perm.SameCycle.setoid (P.rot * P.edge)))

/-- Two darts of one cell whose edges lie on one face: gluing or cutting there keeps the flows,
and either there are more faces and vertices or as many and fewer vertices. -/
theorem exists_of_face [Fintype D] {x y : D} (hxy : x ≠ y) {c : C} (hx : P.cell x = some c)
    (hy : P.cell y = some c) (hface : (P.rot * P.edge).SameCycle (P.edge x) (P.edge y)) :
    ∃ P' : Picture 𝒢 D, (∀ d e, P'.flow d e = P.flow d e) ∧ P'.cell = P.cell ∧
      (P.numVerts + P.numFaces < P'.numVerts + P'.numFaces ∨
        P'.numVerts + P'.numFaces = P.numVerts + P.numFaces ∧ P'.numVerts < P.numVerts) := by
  classical
  have hne : P.edge x ≠ P.edge y := fun h => hxy (P.edge.injective h)
  have hgenus : IsGenusZero (P.rot * swap x y) P.edge := by
    by_cases h : P.rot.SameCycle x y
    · exact P.genus.mul_swap_left_split P.edge_edge hxy h
    · exact P.genus.mul_swap_left_of_sameCycle_face P.edge_edge h hface
  have hpos : P.pos (P.edge x) = P.pos (P.edge y) := P.pos_face hface
  have hcell : ∀ z, P.cell (swap x y z) = P.cell z := by
    intro z
    by_cases h1 : z = x
    · rw [h1, swap_apply_left, hx, hy]
    by_cases h2 : z = y
    · rw [h2, swap_apply_right, hx, hy]
    · rw [swap_apply_of_ne_of_ne h1 h2]
  refine ⟨{ P with
    rot := P.rot * swap x y
    genus := hgenus
    pos_rot := fun z => ?_
    cell_rot := fun z => by rw [Perm.mul_apply, P.cell_rot, hcell]
    tail := fun z hz => ?_ }, fun d e => rfl, rfl, ?_⟩
  · rw [Perm.mul_apply, P.pos_rot]
    by_cases h1 : z = x
    · rw [h1, swap_apply_left, hpos]
    by_cases h2 : z = y
    · rw [h2, swap_apply_right, hpos]
    · rw [swap_apply_of_ne_of_ne h1 h2]
  · have hz1 : ∀ w, P.cell w = none → swap x y w = w := fun w hw =>
      swap_apply_of_ne_of_ne (fun h => by rw [h, hx] at hw; simp at hw)
        fun h => by rw [h, hy] at hw; simp at hw
    simp only [Perm.mul_apply, hz1 z hz, hz1 _ ((P.cell_rot z).trans hz)]
    exact P.tail z hz
  · have h2 := Perm.card_cycles_mul_swap_of_sameCycle (P.rot * P.edge) hface hne
    rw [← mul_swap_mul_eq P.rot P.edge P.edge_edge] at h2
    by_cases h : P.rot.SameCycle x y
    · have h1 := Perm.card_cycles_mul_swap_of_sameCycle P.rot h hxy
      left; simp only [numVerts, numFaces]; omega
    · have h1 := Perm.card_cycles_mul_swap_of_not_sameCycle P.rot h
      right; simp only [numVerts, numFaces]; omega

/-- A letter followed by its inverse in a cell may be detached as a tail, with the same flows. -/
theorem exists_of_backtrack [Fintype D] {x : D} {c : C} (hx : P.cell x = some c)
    (hb : P.lab (P.rot x) = ((P.lab x).1, !(P.lab x).2)) :
    ∃ P' : Picture 𝒢 D, (∀ d e, P'.flow d e = P.flow d e) ∧
      P.numVerts + P.numFaces ≤ P'.numVerts + P'.numFaces ∧
      {z | P'.cell z ≠ none}.ncard < {z | P.cell z ≠ none}.ncard := by
  classical
  set y := P.rot x with hy
  set p := P.rot⁻¹ x with hp
  have hyx : y ≠ x := fun h => by rw [h] at hb; simpa using (congrArg Prod.snd hb).symm
  have hpx : p ≠ x := fun h => hyx (by
    rw [hy]; conv_rhs => rw [← P.rot.apply_symm_apply x, show P.rot.symm x = x from h])
  have hrp : P.rot p = x := P.rot.apply_symm_apply x
  have hcp : P.cell p = some c := by rw [← P.cell_rot p, hrp, hx]
  have hcy : P.cell y = some c := by rw [hy, P.cell_rot, hx]
  have hsc : P.rot.SameCycle p y := ⟨2, by rw [zpow_two, Perm.mul_apply, hrp, hy]⟩
  have hyval : P.pos (P.edge y) = P.pos x := by
    rw [P.pos_edge, hb, show P.pos y = P.pos (P.edge x) from P.pos_rot x, P.pos_edge, mul_assoc,
      letterValue_mul_not, mul_one]
  have hpos : P.pos (P.edge p) = P.pos (P.edge y) := by rw [← P.pos_rot p, hrp, hyval]
  have hrot : ∀ z, z ≠ p → z ≠ y → (P.rot * swap p y) z = P.rot z := fun z h1 h2 => by
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
  have hx' : (P.rot * swap p y) x = y := hrot x hpx.symm hyx.symm
  have hy' : (P.rot * swap p y) y = x := by rw [Perm.mul_apply, swap_apply_right, hrp]
  let cell' : D → Option C := fun z => if z = x ∨ z = y then none else P.cell z
  have hgenus : IsGenusZero (P.rot * swap p y) P.edge := by
    by_cases h : p = y
    · rw [h, swap_self]; exact P.genus
    · exact P.genus.mul_swap_left_split P.edge_edge h hsc
  have hpy : ∀ z, P.cell (swap p y z) = P.cell z := by
    intro z
    by_cases h1 : z = p
    · rw [h1, swap_apply_left, hcp, hcy]
    by_cases h2 : z = y
    · rw [h2, swap_apply_right, hcp, hcy]
    · rw [swap_apply_of_ne_of_ne h1 h2]
  refine ⟨{ P with
    rot := P.rot * swap p y
    cell := cell'
    genus := hgenus
    pos_rot := fun z => ?_
    cell_rot := fun z => ?_
    tail := fun z hz => ?_
    mem_cell := fun z d hd => ?_ }, fun d e => ?_, ?_, ?_⟩
  · rw [Perm.mul_apply, P.pos_rot]
    by_cases h1 : z = p
    · rw [h1, swap_apply_left, hpos]
    by_cases h2 : z = y
    · rw [h2, swap_apply_right, hpos]
    · rw [swap_apply_of_ne_of_ne h1 h2]
  · have h1 : ((P.rot * swap p y) z = x ∨ (P.rot * swap p y) z = y) ↔ (z = x ∨ z = y) := by
      rw [or_comm (a := z = x)]
      constructor
      · rintro (h | h)
        · exact .inl ((P.rot * swap p y).injective (h.trans hy'.symm))
        · exact .inr ((P.rot * swap p y).injective (h.trans hx'.symm))
      · rintro (rfl | rfl)
        · exact .inl hy'
        · exact .inr hx'
    simp only [cell', h1]
    rw [Perm.mul_apply, P.cell_rot, hpy]
  · simp only [cell'] at hz
    split_ifs at hz with h
    · rcases h with rfl | rfl
      · rw [hx', hy']; exact ⟨rfl, hyx, hb⟩
      · rw [hy', hx']; exact ⟨rfl, hyx.symm, by rw [hb]; simp⟩
    · have hzp : z ≠ p := fun h => by rw [h, hcp] at hz; simp at hz
      have hzy : z ≠ y := fun h' => h (.inr h')
      have hr : P.cell (P.rot z) = none := (P.cell_rot z).trans hz
      rw [hrot z hzp hzy, hrot _ (fun h' => by rw [h', hcp] at hr; simp at hr)
        fun h' => by rw [h', hcy] at hr; simp at hr]
      exact P.tail z hz
  · simp only [cell'] at hd
    split_ifs at hd
    exact P.mem_cell z d hd
  · simp only [flow]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib,
      ← Finset.sum_subset (Finset.subset_univ {x, y}) fun z _ hz => ?_]
    · rw [Finset.sum_pair hyx.symm]
      simp only [contribution, cell', true_or, or_true, if_true, if_false, reduceCtorEq, hx, hcy]
      rw [show (P.lab y).1 = (P.lab x).1 by rw [hb], show (P.lab y).2 = !(P.lab x).2 by rw [hb],
        hyval, show P.pos y = P.pos (P.edge x) from P.pos_rot x]
      cases (P.lab x).2 <;> simp <;> split_ifs <;> simp
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
      simp [contribution, cell', hz.1, hz.2]
  · simp only [numVerts, numFaces]
    by_cases h : p = y
    · rw [h, swap_self, ← Perm.one_def, mul_one]
    · have h1 := Perm.card_cycles_mul_swap_of_sameCycle P.rot hsc h
      have hne : P.edge p ≠ P.edge y := fun h' => h (P.edge.injective h')
      by_cases hf : (P.rot * P.edge).SameCycle (P.edge p) (P.edge y)
      · have h2 := Perm.card_cycles_mul_swap_of_sameCycle (P.rot * P.edge) hf hne
        rw [← mul_swap_mul_eq P.rot P.edge P.edge_edge] at h2
        omega
      · have h2 := Perm.card_cycles_mul_swap_of_not_sameCycle (P.rot * P.edge) hf
        rw [← mul_swap_mul_eq P.rot P.edge P.edge_edge] at h2
        omega
  · refine Set.ncard_lt_ncard ⟨fun z hz => ?_, fun h => ?_⟩ (Set.toFinite _)
    · simp only [Set.mem_ofPred_eq, cell'] at hz ⊢
      split_ifs at hz with h
      · exact absurd rfl hz
      · exact hz
    · have := h (show x ∈ {z | P.cell z ≠ none} by simp [hx])
      simp [cell'] at this

/-- The darts of the cycle of `x` are its iterates below the period. -/
theorem sum_cycle [Fintype D] [DecidableEq D] (φ : Perm D) (x : D) (F : D → ℝ)
    [DecidablePred fun y => φ.SameCycle x y] :
    0 < Function.minimalPeriod φ x ∧
      ∑ y ∈ Finset.univ.filter (fun y => φ.SameCycle x y), F y =
        ∑ i ∈ Finset.range (Function.minimalPeriod φ x), F (φ^[i] x) := by
  have hper : Function.IsPeriodicPt φ (orderOf φ) x := by
    simp [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, pow_orderOf_eq_one]
  have hpos : 0 < Function.minimalPeriod φ x := hper.minimalPeriod_pos (orderOf_pos φ)
  refine ⟨hpos, Eq.symm <| Finset.sum_bij (fun i _ => φ^[i] x) (fun i _ => ?_)
    (fun i hi j hj h => ?_) (fun y hy => ?_) fun _ _ => rfl⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨i, by rw [zpow_natCast, Perm.coe_pow]⟩⟩
  · exact Function.iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) h
  · obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hy).2.exists_nat_pow_eq
    refine ⟨k % Function.minimalPeriod φ x, Finset.mem_range.2 (Nat.mod_lt _ hpos), ?_⟩
    rw [Function.iterate_mod_minimalPeriod_eq, ← Perm.coe_pow, hk]

open Classical in
/-- The angle at the corner after a dart. -/
noncomputable def angle (x : D) : ℝ :=
  match P.cell x with
  | none => π
  | some c => if (P.lab (P.rot x)).1 = (P.lab x).1 then 0 else π / 𝒢.order c

/-- The angle at a tail. -/
theorem angle_none {x : D} (h : P.cell x = none) : P.angle x = π := by
  simp [angle, h]

open Classical in
/-- The angle at a corner of a cell. -/
theorem angle_some {x : D} {c : C} (h : P.cell x = some c) :
    P.angle x = if (P.lab (P.rot x)).1 = (P.lab x).1 then 0 else π / 𝒢.order c := by
  simp [angle, h]

open Classical in
/-- Without backtracking a vertex has angle sum at least `2 π`. -/
theorem two_pi_le_vertex [Fintype D]
    (hb : ∀ x c, P.cell x = some c → P.lab (P.rot x) ≠ ((P.lab x).1, !(P.lab x).2)) (x : D) :
    2 * π ≤ ∑ y ∈ Finset.univ.filter (fun y => P.rot.SameCycle x y), P.angle y := by
  rcases hc : P.cell x with _ | c
  · obtain ⟨h2, h1, -⟩ := P.tail x hc
    have hcls : Finset.univ.filter (fun y => P.rot.SameCycle x y) = {x, P.rot x} := by
      ext y
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · intro hy
        obtain ⟨k, rfl⟩ := hy.exists_nat_pow_eq
        clear hy
        induction k with
        | zero => exact .inl rfl
        | succ k ih =>
          rw [pow_succ', Perm.mul_apply]
          rcases ih with h | h <;> rw [h]
          · exact .inr rfl
          · exact .inl h2
      · rintro (rfl | rfl)
        · exact Perm.SameCycle.refl _ _
        · exact ⟨1, by simp⟩
    rw [hcls, Finset.sum_pair h1.symm, P.angle_none hc, P.angle_none ((P.cell_rot x).trans hc)]
    linarith

  · obtain ⟨hn, hsum⟩ := sum_cycle P.rot x P.angle
    rw [hsum]
    set n := Function.minimalPeriod P.rot x
    have hcell : ∀ i : ℕ, P.cell (P.rot^[i] x) = some c := by
      intro i
      induction i with
      | zero => exact hc
      | succ i ih => rw [Function.iterate_succ_apply', P.cell_rot, ih]
    have hper : ∀ i, P.rot^[i + n] x = P.rot^[i] x := fun i => by
      rw [Function.iterate_add_apply, Function.iterate_minimalPeriod]
    let f : ℕ → β × Bool := fun i => P.lab (P.rot^[i] x)
    have hprod : ∀ k, P.pos (P.rot^[k] x) =
        P.pos x * ((List.range k).map fun i => letterValue ν (f i)).prod := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', P.pos_rot, P.pos_edge, ih, List.range_succ,
          List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_assoc]
    set S := (Finset.range n).filter fun i => (f i).1 ≠ (f (i + 1)).1 with hS
    have h1 := 𝒢.two_mul_order_le c n f hn (fun i => by simp only [f, hper])
      (fun i => (P.mem_cell _ _ (hcell i)).1)
      (fun i => by
        simp only [f, Function.iterate_succ_apply']
        exact hb _ c (hcell i))
      (mul_eq_left.1 ((hprod n).symm.trans (by rw [Function.iterate_minimalPeriod])))
      S fun i hi ht => Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, ht⟩
    have hval : ∀ i ∈ Finset.range n, P.angle (P.rot^[i] x) =
        if (f i).1 ≠ (f (i + 1)).1 then π / 𝒢.order c else 0 := fun i _ => by
      rw [P.angle_some (hcell i)]
      simp only [f, Function.iterate_succ_apply', ne_eq, ite_not, eq_comm]
    rw [Finset.sum_congr rfl hval, ← Finset.sum_filter, Finset.sum_const, ← hS, nsmul_eq_mul]
    have ho : (0 : ℝ) < 𝒢.order c := by exact_mod_cast (by linarith [𝒢.two_le_order c] : 0 < 𝒢.order c)
    calc 2 * π = (2 * 𝒢.order c : ℕ) * (π / 𝒢.order c) := by push_cast; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (by positivity)

open Classical in
/-- In a picture without two darts of a cell on one face and without backtracking, a face with a
corner in a cell has exterior angle sum at least `2 π`. -/
theorem two_pi_le_face [Fintype D]
    (ha : ∀ x y c, x ≠ y → P.cell x = some c → P.cell y = some c →
      ¬(P.rot * P.edge).SameCycle (P.edge x) (P.edge y))
    (hb : ∀ x c, P.cell x = some c → P.lab (P.rot x) ≠ ((P.lab x).1, !(P.lab x).2)) (d : D)
    (hd : P.cell (P.edge d) ≠ none) :
    2 * π ≤ ∑ y ∈ Finset.univ.filter (fun y => (P.rot * P.edge).SameCycle d y),
      (π - P.angle (P.edge y)) := by
  set φ := P.rot * P.edge with hφ
  obtain ⟨hn, hsum⟩ := sum_cycle φ d fun y => π - P.angle (P.edge y)
  rw [hsum]
  set n := Function.minimalPeriod φ d
  let e : ℕ → D := fun i => P.edge (φ^[i] d)
  have hrot : ∀ i, P.rot (e i) = φ^[i + 1] d := fun i => by
    rw [Function.iterate_succ_apply']; rfl
  have hgen : ∀ i, (P.lab (e i)).1 = (P.lab (φ^[i] d)).1 := fun i => by simp [e, P.lab_edge]
  have hface : ∀ i, φ.SameCycle d (φ^[i] d) := fun i => ⟨i, by rw [zpow_natCast, Perm.coe_pow]⟩
  have hpos : ∀ i, P.pos (φ^[i] d) = P.pos d := fun i => (P.pos_face (hface i)).symm
  have hmem : ∀ i c, P.cell (e i) = some c → (P.lab (φ^[i] d)).1 ∈ 𝒢.gens c ∧
      (P.lab (φ^[i + 1] d)).1 ∈ 𝒢.gens c ∧ P.pos d ∈ 𝒢.verts c := by
    intro i c hc
    have h := P.mem_cell (P.rot (e i)) c (by rw [P.cell_rot, hc])
    rw [hrot, hpos] at h
    exact ⟨hgen i ▸ (P.mem_cell _ c hc).1, h⟩
  set S := (Finset.range n).filter fun i => P.cell (e i) ≠ none with hS
  have hzero : ∀ i, P.cell (e i) = none → π - P.angle (e i) = 0 := fun i h => by
    rw [P.angle_none h, sub_self]
  rw [← Finset.sum_filter_of_ne (p := fun i => P.cell (e i) ≠ none)
    fun i _ hi h => hi (hzero i h), ← hS]
  change 2 * π ≤ ∑ i ∈ S, (π - P.angle (e i))
  have hterm : ∀ i ∈ S, π / 2 ≤ π - P.angle (e i) := by
    intro i hi
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 hi).2
    rw [P.angle_some hc]
    have h2 : (2 : ℝ) ≤ 𝒢.order c := by exact_mod_cast 𝒢.two_le_order c
    have h3 : π / 𝒢.order c ≤ π / 2 := div_le_div_of_nonneg_left Real.pi_pos.le two_pos h2
    split_ifs <;> linarith [Real.pi_pos]
  rcases Nat.lt_or_ge S.card 4 with hcard | hcard
  swap
  · calc 2 * π ≤ S.card * (π / 2) := by
          have : (4 : ℝ) ≤ S.card := by exact_mod_cast hcard
          nlinarith [Real.pi_pos]
      _ ≤ _ := by
          rw [← nsmul_eq_mul]
          exact Finset.card_nsmul_le_sum _ _ _ hterm
  -- between two cell corners the letter does not change
  have hconst : ∀ i j, i ≤ j → (∀ k, i ≤ k → k < j → P.cell (e k) = none) →
      P.lab (φ^[j] d) = P.lab (φ^[i] d) := by
    intro i j hij h
    induction j, hij using Nat.le_induction with
    | base => rfl
    | succ j hij ih =>
      rw [← hrot, (P.tail _ (h j hij (Nat.lt_succ_self j))).2.2,
        ← ih fun k h1 h2 => h k h1 (by omega)]
      simp [e, P.lab_edge]
  -- at a corner without turn the sign changes
  have hflip : ∀ i c, P.cell (e i) = some c →
      (P.lab (φ^[i + 1] d)).1 = (P.lab (φ^[i] d)).1 →
      P.lab (φ^[i + 1] d) = ((P.lab (φ^[i] d)).1, !(P.lab (φ^[i] d)).2) := by
    intro i c hc hg
    refine Prod.ext hg (Bool.eq_not.2 fun h => hb _ c hc ?_)
    rw [hrot]
    exact Prod.ext (by rw [hg, hgen]) (by simp only [e, P.lab_edge, Bool.not_not, h])
  have hangle : ∀ i c, P.cell (e i) = some c → π - P.angle (e i) =
      if (P.lab (φ^[i + 1] d)).1 = (P.lab (φ^[i] d)).1 then π else π - π / 𝒢.order c := by
    intro i c hc
    rw [P.angle_some hc, hrot, hgen]
    split_ifs <;> simp
  have h0 : 0 ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, hd⟩
  have hlt : ∀ i ∈ S, i < n := fun i hi => Finset.mem_range.1 (Finset.mem_filter.1 hi).1
  have hgap : ∀ i, i < n → i ∉ S → P.cell (e i) = none := fun i hi h => by
    by_contra hne
    exact h (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hne⟩)
  have hlast : P.lab (φ^[n] d) = P.lab (φ^[0] d) := by
    rw [Function.iterate_minimalPeriod, Function.iterate_zero_apply]
  -- two corners of one cell cannot lie on the face
  have hdistinct : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → P.cell (e i) ≠ P.cell (e j) := by
    intro i hi j hj hij h
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 hi).2
    refine ha (e i) (e j) c (fun he => hij ?_) hc (h ▸ hc) ?_
    · exact Function.iterate_injOn_Iio_minimalPeriod (hlt i hi) (hlt j hj) (P.edge.injective he)
    · simp only [e, P.edge_edge]
      exact (hface i).symm.trans (hface j)
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hd
  obtain h1 | h2 | h3 : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by
    have := Finset.card_pos.2 ⟨0, h0⟩
    omega
  · exfalso
    obtain ⟨a, ha'⟩ := Finset.card_eq_one.1 h1
    rw [ha', Finset.mem_singleton] at h0
    have hlab := hconst 1 n hn fun k hk hk' => hgap k hk' (by simp [ha', ← h0]; omega)
    rw [hlast] at hlab
    have h := hflip 0 c hc (by rw [← hlab])
    rw [zero_add, ← hlab] at h
    simpa using congrArg Prod.snd h
  · obtain ⟨i, hi⟩ := Finset.card_eq_one.1
      (show (S.erase 0).card = 1 by rw [Finset.card_erase_of_mem h0]; omega)
    have hS' : S = {0, i} := by rw [← Finset.insert_erase h0, hi]
    have hi0 : i ∈ S ∧ i ≠ 0 :=
      let h := Finset.mem_erase.1 (hi ▸ Finset.mem_singleton_self i); ⟨h.2, h.1⟩
    obtain ⟨c', hc'⟩ := Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 hi0.1).2
    have hl1 := hconst 1 i (by omega) fun k h1 h2 =>
      hgap k (h2.trans (hlt i hi0.1)) (by simp [hS']; omega)
    have hl2 := hconst (i + 1) n (hlt i hi0.1) fun k h1 h2 => hgap k h2 (by simp [hS']; omega)
    rw [hlast] at hl2
    rw [hS', Finset.sum_pair hi0.2.symm, hangle 0 c hc, hangle i c' hc', zero_add]
    by_cases hg : (P.lab (φ^[1] d)).1 = (P.lab (φ^[0] d)).1
    · rw [if_pos hg, if_pos (by rw [← hl2, hl1, hg])]; linarith
    · exfalso
      obtain ⟨h1, h2, h3⟩ := hmem 0 c hc
      obtain ⟨h4, h5, h6⟩ := hmem i c' hc'
      rw [zero_add] at h2
      rw [hl1] at h4
      rw [← hl2] at h5
      refine hdistinct 0 h0 i hi0.1 hi0.2.symm ?_
      rw [hc', show P.cell (e 0) = some c from hc,
        𝒢.eq_of_mem c c' _ _ _ hg h2 h1 h4 h5 h3 h6]
  · obtain ⟨i, j, hij, hS'⟩ : ∃ i j, i < j ∧ S.erase 0 = {i, j} := by
      obtain ⟨i, j, hne, h⟩ := Finset.card_eq_two.1
        (show (S.erase 0).card = 2 by rw [Finset.card_erase_of_mem h0]; omega)
      rcases lt_or_gt_of_ne hne with h' | h'
      · exact ⟨i, j, h', h⟩
      · exact ⟨j, i, h', h.trans (Finset.pair_comm i j)⟩
    have hS'' : S = {0, i, j} := by rw [← Finset.insert_erase h0, hS']
    have hi : i ∈ S ∧ i ≠ 0 :=
      let h := Finset.mem_erase.1 (hS' ▸ Finset.mem_insert_self i {j}); ⟨h.2, h.1⟩
    have hj : j ∈ S ∧ j ≠ 0 :=
      let h := Finset.mem_erase.1 (hS' ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      ⟨h.2, h.1⟩
    obtain ⟨c₂, hc₂⟩ := Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 hi.1).2
    obtain ⟨c₃, hc₃⟩ := Option.ne_none_iff_exists'.1 (Finset.mem_filter.1 hj.1).2
    have hl1 := hconst 1 i (by omega) fun k h1 h2 =>
      hgap k (h2.trans (hlt i hi.1)) (by simp [hS'']; omega)
    have hl2 := hconst (i + 1) j hij fun k h1 h2 =>
      hgap k (h2.trans (hlt j hj.1)) (by simp [hS'']; omega)
    have hl3 := hconst (j + 1) n (hlt j hj.1) fun k h1 h2 => hgap k h2 (by simp [hS'']; omega)
    rw [hlast] at hl3
    rw [hS'', Finset.sum_insert (by simp; omega), Finset.sum_pair hij.ne, hangle 0 c hc,
      hangle i c₂ hc₂, hangle j c₃ hc₃, zero_add, ← hl3, hl1, hl2]
    have hm : ∀ c : C, π / 𝒢.order c ≤ π / 2 := fun c =>
      div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by exact_mod_cast 𝒢.two_le_order c)
    have := hm c; have := hm c₂; have := hm c₃
    by_cases hab : (P.lab (φ^[1] d)).1 = (P.lab (φ^[0] d)).1
    · rw [if_pos hab]; split_ifs <;> linarith [Real.pi_pos]
    by_cases hbd : (P.lab (φ^[i + 1] d)).1 = (P.lab (φ^[1] d)).1
    · rw [if_pos hbd]; split_ifs <;> linarith [Real.pi_pos]
    by_cases hda : (P.lab (φ^[0] d)).1 = (P.lab (φ^[i + 1] d)).1
    · rw [if_pos hda]; rw [if_neg hab, if_neg hbd]; linarith [Real.pi_pos]
    rw [if_neg hab, if_neg hbd, if_neg hda]
    obtain ⟨g1, g2, -⟩ := hmem 0 c hc
    obtain ⟨g3, g4, -⟩ := hmem i c₂ hc₂
    obtain ⟨g5, g6, -⟩ := hmem j c₃ hc₃
    rw [zero_add] at g2
    rw [hl1] at g3
    rw [hl2] at g5
    rw [← hl3] at g6
    have htri := 𝒢.triangle c c₂ c₃ _ _ _ (Ne.symm hab) (Ne.symm hbd) (Ne.symm hda) g1 g2 g3 g4
      g5 g6
    have h := mul_le_mul_of_nonneg_left htri Real.pi_pos.le
    rw [mul_one, mul_add, mul_add, mul_one_div, mul_one_div, mul_one_div] at h
    linarith

open Classical in
/-- The faces all of whose corners are tails are at most two in each piece, and none are in a
piece with a cell. -/
theorem card_tailFaces_lt [Fintype D] {x : D} {c : C} (hx : P.cell x = some c) :
    (Finset.univ.filter fun q : Quotient (Perm.SameCycle.setoid (P.rot * P.edge)) =>
        ∀ d, (⟦d⟧ : Quotient (Perm.SameCycle.setoid (P.rot * P.edge))) = q →
          P.cell (P.edge d) = none).card <
      2 * Nat.card (Quotient (Perm.SameCycle.setoid P.rot ⊔ Perm.SameCycle.setoid P.edge)) := by
  set φ := P.rot * P.edge
  set R := Perm.SameCycle.setoid P.rot ⊔ Perm.SameCycle.setoid P.edge
  set T := Finset.univ.filter fun q : Quotient (Perm.SameCycle.setoid φ) =>
    ∀ d, (⟦d⟧ : Quotient (Perm.SameCycle.setoid φ)) = q → P.cell (P.edge d) = none
  let proj : Quotient (Perm.SameCycle.setoid φ) → Quotient R :=
    Quotient.lift (fun d => (⟦d⟧ : Quotient R))
      fun a b h => Quotient.sound (Perm.sameCycle_setoid_mul_le P.rot P.edge h)
  -- the piece of a face without cell corners consists of tails, with at most two faces
  have key : ∀ d, (⟦d⟧ : Quotient (Perm.SameCycle.setoid φ)) ∈ T → ∀ y, R d y →
      (φ.SameCycle d y ∨ φ.SameCycle d (P.edge y)) ∧ P.cell y = none := by
    intro d hd y hy
    have hd' : ∀ z, φ.SameCycle d z → P.cell (P.edge z) = none := fun z hz =>
      (Finset.mem_filter.1 hd).2 z (Quotient.sound hz.symm)
    have hback : ∀ z, φ.SameCycle d z → φ.SameCycle d (P.edge (P.rot z)) := fun z hz => by
      obtain ⟨z', rfl⟩ : ∃ z', φ z' = z := ⟨φ⁻¹ z, φ.apply_symm_apply z⟩
      have hz' : φ.SameCycle d z' := Perm.sameCycle_apply_right.1 hz
      rw [show φ z' = P.rot (P.edge z') from rfl, (P.tail _ (hd' z' hz')).1, P.edge_edge]
      exact hz'
    let O : D → Prop := fun z => φ.SameCycle d z ∨ φ.SameCycle d (P.edge z)
    have hOe : ∀ z, O (P.edge z) ↔ O z := fun z => by simp [O, P.edge_edge, or_comm]
    have hOr' : ∀ z, O z → O (P.rot z) := by
      rintro z (h | h)
      · exact .inr (hback z h)
      · left
        have h2 := Perm.sameCycle_apply_right.2 h
        rwa [Perm.mul_apply, P.edge_edge] at h2
    have hOnone : ∀ z, O z → P.cell z = none := by
      rintro z (h | h)
      · obtain ⟨z', rfl⟩ : ∃ z', φ z' = z := ⟨φ⁻¹ z, φ.apply_symm_apply z⟩
        rw [show φ z' = P.rot (P.edge z') from rfl, P.cell_rot,
          hd' z' (Perm.sameCycle_apply_right.1 h)]
      · simpa [P.edge_edge] using hd' _ h
    have hOr : ∀ z, O (P.rot z) ↔ O z := by
      refine fun z => ⟨fun h => ?_, hOr' z⟩
      have hnone : P.cell z = none := (P.cell_rot z).symm.trans (hOnone _ h)
      exact (P.tail z hnone).1 ▸ hOr' _ h
    have hOy : O y := (sup_rel_iff_of_closed hOr hOe hy).1 (.inl (Perm.SameCycle.refl _ _))
    exact ⟨hOy, hOnone y hOy⟩
  have himg : T.image proj ⊆ Finset.univ.erase (⟦x⟧ : Quotient R) := fun o ho => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ho
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_univ _⟩
    simpa [hx] using (key d hq x (Quotient.exact h)).2
  have hfib : ∀ o ∈ T.image proj, (T.filter fun q => proj q = o).card ≤ 2 := by
    intro o ho
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ho
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    refine (Finset.card_le_card (t := {⟦d⟧, ⟦P.edge d⟧}) fun q' hq' => ?_).trans Finset.card_le_two
    obtain ⟨hq'T, hq'⟩ := Finset.mem_filter.1 hq'
    obtain ⟨d', rfl⟩ := Quotient.exists_rep q'
    rcases (key d hq d' (Quotient.exact hq'.symm)).1 with h | h
    · exact Finset.mem_insert.2 (.inl (Quotient.sound h.symm))
    · rcases (key d' hq'T (P.edge d) (Setoid.trans' _ (Quotient.exact hq')
        (sup_rel_apply_right _ _ d))).1 with h' | h'
      · exact Finset.mem_insert.2 (.inr (Finset.mem_singleton.2 (Quotient.sound h')))
      · rw [P.edge_edge] at h'
        exact Finset.mem_insert.2 (.inl (Quotient.sound h'))
  have h2 := Finset.card_le_mul_card_image T 2 hfib
  have h3 := Finset.card_le_card himg
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h3
  have h4 : 0 < Fintype.card (Quotient R) := Fintype.card_pos_iff.2 ⟨⟦x⟧⟩
  rw [Nat.card_eq_fintype_card]
  omega

open Classical in
/-- A picture without two darts of a cell on one face and without backtracking has no cells. -/
theorem cell_eq_none [Fintype D]
    (ha : ∀ x y c, x ≠ y → P.cell x = some c → P.cell y = some c →
      ¬(P.rot * P.edge).SameCycle (P.edge x) (P.edge y))
    (hb : ∀ x c, P.cell x = some c → P.lab (P.rot x) ≠ ((P.lab x).1, !(P.lab x).2)) (x : D) :
    P.cell x = none := by
  by_contra hx
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 hx
  set φ := P.rot * P.edge
  have hfib : ∀ (ψ : Perm D) (F : D → ℝ), ∑ y, F y =
      ∑ q : Quotient (Perm.SameCycle.setoid ψ), ∑ y ∈ Finset.univ.filter
        (fun y => (⟦y⟧ : Quotient (Perm.SameCycle.setoid ψ)) = q), F y :=
    fun ψ F => (Finset.sum_fiberwise _ _ _).symm
  have hclass : ∀ (ψ : Perm D) (d : D), Finset.univ.filter
      (fun y => (⟦y⟧ : Quotient (Perm.SameCycle.setoid ψ)) = ⟦d⟧) =
      Finset.univ.filter (fun y => ψ.SameCycle d y) := fun ψ d => by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Quotient.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  set T := Finset.univ.filter fun q : Quotient (Perm.SameCycle.setoid φ) =>
    ∀ d, (⟦d⟧ : Quotient (Perm.SameCycle.setoid φ)) = q → P.cell (P.edge d) = none
  have hV : (P.numVerts : ℝ) * (2 * π) ≤ ∑ y, P.angle y := by
    rw [hfib P.rot, numVerts, Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ]
    refine Finset.card_nsmul_le_sum _ _ _ fun q _ => ?_
    obtain ⟨d, rfl⟩ := Quotient.exists_rep q
    rw [hclass]
    exact P.two_pi_le_vertex hb d
  have hF : ((P.numFaces : ℝ) - T.card) * (2 * π) ≤ ∑ y, (π - P.angle (P.edge y)) := by
    rw [hfib φ, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q => q ∈ T)]
    have h1 : ∀ q : Quotient (Perm.SameCycle.setoid φ), q ∈ T →
        ∑ y ∈ Finset.univ.filter (fun y => (⟦y⟧ : Quotient _) = q),
          (π - P.angle (P.edge y)) = 0 := fun q hq =>
      Finset.sum_eq_zero fun y hy => by
        rw [P.angle_none ((Finset.mem_filter.1 hq).2 y (Finset.mem_filter.1 hy).2), sub_self]
    rw [Finset.sum_eq_zero fun q hq => h1 q (Finset.mem_filter.1 hq).2, zero_add]
    have hcard : ((Finset.univ.filter fun q : Quotient (Perm.SameCycle.setoid φ) =>
        ¬q ∈ T).card : ℝ) = P.numFaces - T.card := by
      rw [show (Finset.univ.filter fun q => ¬q ∈ T) = Tᶜ by ext; simp, Finset.card_compl,
        numFaces, Nat.card_eq_fintype_card, Nat.cast_sub T.card_le_univ]
    rw [← hcard, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun q hq => ?_
    have hq' := (Finset.mem_filter.1 hq).2
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hq'
    obtain ⟨d, rfl, hd⟩ := hq'
    rw [hclass]
    exact P.two_pi_le_face ha hb d hd
  have hswap : ∑ y, P.angle (P.edge y) = ∑ y, P.angle y := Equiv.sum_comp P.edge P.angle
  rw [Finset.sum_sub_distrib, hswap, Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hF
  have hT := P.card_tailFaces_lt hc
  have hg := (isGenusZero_iff _ _).1 P.genus
  have hE := two_mul_numOrbits_involution P.edge P.edge_edge P.edge_ne
  rw [numOrbits_singleton] at hE
  rw [Nat.card_eq_fintype_card (α := D)] at hg
  have h1 : (Fintype.card D : ℝ) +
      2 * ((2 : ℕ) * Nat.card (Quotient (Perm.SameCycle.setoid P.rot ⊔
        Perm.SameCycle.setoid P.edge)) : ℕ) = 2 * P.numVerts + 2 * P.numFaces := by
    have h2 : Fintype.card D + 2 * (2 * Nat.card (Quotient (Perm.SameCycle.setoid P.rot ⊔
        Perm.SameCycle.setoid P.edge))) = 2 * P.numVerts + 2 * P.numFaces := by
      simp only [numVerts, numFaces]; omega
    exact_mod_cast h2
  have h3 : (T.card : ℝ) < ((2 : ℕ) * Nat.card (Quotient (Perm.SameCycle.setoid P.rot ⊔
      Perm.SameCycle.setoid P.edge)) : ℕ) := by exact_mod_cast hT
  nlinarith [Real.pi_pos]

/-- There are at most as many cycles as darts. -/
theorem numVerts_add_numFaces_le [Fintype D] :
    P.numVerts + P.numFaces ≤ 2 * Fintype.card D := by
  have h : ∀ s : Setoid D, Nat.card (Quotient s) ≤ Fintype.card D := fun s => by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_surjective _ Quotient.mk_surjective
  have := h (Perm.SameCycle.setoid P.rot)
  have := h (Perm.SameCycle.setoid (P.rot * P.edge))
  simp only [numVerts, numFaces]
  omega

/-- **The flows of a picture vanish.** -/
theorem flow_eq_zero [Fintype D] (P : Picture 𝒢 D) (c : C) (e : G × β) : P.flow c e = 0 := by
  classical
  by_cases ha : ∀ x y c, x ≠ y → P.cell x = some c → P.cell y = some c →
      ¬(P.rot * P.edge).SameCycle (P.edge x) (P.edge y)
  · by_cases hb : ∀ x c, P.cell x = some c → P.lab (P.rot x) ≠ ((P.lab x).1, !(P.lab x).2)
    · exact Finset.sum_eq_zero fun x _ => by simp [contribution, P.cell_eq_none ha hb x]
    · simp only [not_forall, not_not] at hb
      obtain ⟨x, d, hx, hb⟩ := hb
      obtain ⟨P', hflow, hle, hcells⟩ := P.exists_of_backtrack hx hb
      rw [← hflow]
      exact flow_eq_zero P' c e
  · simp only [not_forall, not_not] at ha
    obtain ⟨x, y, d, hxy, hx, hy, hf⟩ := ha
    obtain ⟨P', hflow, hcell, h⟩ := P.exists_of_face hxy hx hy hf
    rw [← hflow]
    exact flow_eq_zero P' c e
termination_by (2 * Fintype.card D - (P.numVerts + P.numFaces),
  {z | P.cell z ≠ none}.ncard, P.numVerts)
decreasing_by
  · have := P'.numVerts_add_numFaces_le
    rcases hle.lt_or_eq with h | h
    · exact Prod.Lex.left _ _ (by omega)
    · rw [h]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ hcells)
  · have := P'.numVerts_add_numFaces_le
    rcases h with h | ⟨h, h'⟩
    · exact Prod.Lex.left _ _ (by omega)
    · rw [h, hcell]
      exact Prod.Lex.right _ (Prod.Lex.right _ h')

end Picture

end PictureCurvature
