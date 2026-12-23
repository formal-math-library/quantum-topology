/-
The diagram of a polygonal link whose vertices are the points of a finite type with a successor.
-/
import Canon.Lemmas.Diagram.Polygon
import Canon.Lemmas.Diagram.Realization.CycleEnumeration

/-!
# Polygons given by a successor on their vertices

In `Diagram.PD.IsDiagramOfPolygons` the vertices of the polygons of a link are numbered by a
polygon and a position on it.  A construction of a polygonal link produces instead a finite set
`W` of vertices, the vertex `σ w` that follows each vertex `w`, and the points `P w` of space.
This file states what it means for a code to be the diagram of such a family
(`Diagram.PD.IsDiagramOfCycles`) and proves that the code is then the diagram of polygons in the
sense of `Diagram.PD.IsDiagramOfPolygons`, after listing the cycles of `σ`.

* `Diagram.cyclePoint`, `Diagram.cycleTurn`, `Diagram.cyclePassage`: points of the edges, the
  turn of two edges and the passage of a dart.
* `Diagram.PD.IsDiagramOfCycles`: the conditions, the components without crossings left aside.
* `Diagram.isNextOnCircle_neg_one_iff`: downwards `y` follows `x` exactly when upwards `x`
  follows `y`.
* `Diagram.PD.IsDiagramOfCycles.exists_isDiagramOfPolygons`: the passage to vertex lists.
-/

open Set

namespace Diagram

variable {W : Type*}

/-- The point at position `p.2` of the edge that leads from the vertex `p.1` to the vertex
`σ p.1` after it. -/
noncomputable def cyclePoint (σ : Equiv.Perm W) (P : W → EuclideanSpace ℝ (Fin 3)) (p : W × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  AffineMap.lineMap (P p.1) (P (σ p.1)) p.2

/-- The coordinates of a point of an edge. -/
theorem cyclePoint_apply (σ : Equiv.Perm W) (P : W → EuclideanSpace ℝ (Fin 3)) (w : W) (s : ℝ)
    (k : Fin 3) : cyclePoint σ P (w, s) k = (1 - s) * P w k + s * P (σ w) k := by
  simp [cyclePoint, AffineMap.lineMap_apply_module]

/-- The determinant of the shadows of the edges that leave the vertices `e` and `f`. -/
def cycleTurn (σ : Equiv.Perm W) (P : W → EuclideanSpace ℝ (Fin 3)) (e f : W) : ℝ :=
  (P (σ e) 0 - P e 0) * (P (σ f) 1 - P f 1) - (P (σ e) 1 - P e 1) * (P (σ f) 0 - P f 0)

/-- The passage through its crossing on which the dart `d` lies: the darts `0` and `2` lie on the
passage `a`, the darts `1` and `3` on the passage `b`. -/
def cyclePassage {n : ℕ} (a b : Fin n → W × ℝ) (d : Fin n × ZMod 4) : W × ℝ :=
  if d.2 = 0 ∨ d.2 = 2 then a d.1 else b d.1

/-- The code `D` is the diagram of the closed polygons whose vertices are the points `P w` of
space, `w : W`, the vertex `w` being followed by `σ w`; the passages `a c` and `b c` through the
crossing `c` are given by the first vertex of their edge and the position on it, each edge carries
at most one passage, and `out d` tells whether the polygon runs through the crossing of the dart
`d` towards `d`.  The components without crossings are not mentioned. -/
structure PD.IsDiagramOfCycles (D : PD) (σ : Equiv.Perm W) (P : W → EuclideanSpace ℝ (Fin 3))
    (a b : D.Crossing → W × ℝ) (out : D.Dart → Bool) : Prop where
  /-- The polygons are simple and pairwise disjoint. -/
  injOn : InjOn (cyclePoint σ P) (univ ×ˢ Ico (0 : ℝ) 1)
  /-- The passages lie on different edges. -/
  edge_injective : Function.Injective (Sum.elim (fun c => (a c).1) fun c => (b c).1)
  /-- The passage `a c` lies in the interior of its edge. -/
  mem_a : ∀ c, (a c).2 ∈ Ioo (0 : ℝ) 1
  /-- The passage `b c` lies in the interior of its edge. -/
  mem_b : ∀ c, (b c).2 ∈ Ioo (0 : ℝ) 1
  /-- The two passages through a crossing have the same shadow. -/
  shadow_eq : ∀ c, polygonShadow (cyclePoint σ P (a c)) = polygonShadow (cyclePoint σ P (b c))
  /-- The darts `0` and `1` are met in this order counterclockwise. -/
  turn_pos : ∀ c,
    0 < (if out (c, 0) = out (c, 1) then 1 else -1) * cycleTurn σ P (a c).1 (b c).1
  /-- The strand through the darts `1` and `3` passes over exactly when `b c` is higher. -/
  over_iff : ∀ c, D.oddOver c = true ↔ cyclePoint σ P (a c) 2 < cyclePoint σ P (b c) 2
  /-- Two points with the same shadow are the two passages through a crossing. -/
  eq_passage : ∀ p ∈ univ ×ˢ Ico (0 : ℝ) 1, ∀ q ∈ univ ×ˢ Ico (0 : ℝ) 1, p ≠ q →
    polygonShadow (cyclePoint σ P p) = polygonShadow (cyclePoint σ P q) →
      ∃ c, (p = a c ∧ q = b c) ∨ (p = b c ∧ q = a c)
  /-- An arc leaves exactly one of its two ends. -/
  out_edge : ∀ d, out (D.edge d) = !out d
  /-- A strand leaves a crossing opposite to where it arrives. -/
  out_opp : ∀ d, out (D.opp d) = !out d
  /-- After the passage of a dart `d` that leaves its crossing, the next edge with a passage
  carries the passage of `D.edge d`. -/
  next : ∀ d, out d = true → ∃ r : ℕ, 0 < r ∧
    (σ ^ r) (cyclePassage a b d).1 = (cyclePassage a b (D.edge d)).1 ∧
    ∀ q, 0 < q → q < r → ∀ d', (cyclePassage a b d').1 ≠ (σ ^ q) (cyclePassage a b d).1

/-- Downwards the member `y` follows `x` exactly when upwards `x` follows `y`. -/
theorem isNextOnCircle_neg_one_iff {S : Set ℝ} {T x y : ℝ} :
    IsNextOnCircle S T (-1) x y ↔ IsNextOnCircle S T 1 y x := by
  constructor
  · rintro ⟨z, h1, h2⟩
    refine ⟨-z, ?_, fun s hs w hw => h2 s hs (w + z) ?_⟩
    · push_cast at h1 ⊢
      linarith
    · push_cast at hw ⊢
      constructor <;> nlinarith [hw.1, hw.2]
  · rintro ⟨z, h1, h2⟩
    refine ⟨-z, ?_, fun s hs w hw => h2 s hs (w + z) ?_⟩
    · push_cast at h1 ⊢
      linarith
    · push_cast at hw ⊢
      constructor <;> nlinarith [hw.1, hw.2]

/-- Upwards from the place `i + s`, the place `ie + se` is the next one, `r` edges further, when
every member of the set, taken `q` edges after `i` with `q` less than the period, has `q = 0` and
is the starting place, or has `r ≤ q`, with equality only for the place `ie + se` itself. -/
theorem isNextOnCircle_of_steps {S : Set ℝ} {T : ℝ} {i ie r : ℕ} {s se : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (hse : se ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hrT : (r : ℝ) + 1 ≤ T ∨ ((r : ℝ) = T ∧ se = s)) (z : ℤ) (hz : (ie : ℝ) + z * T = i + r)
    (hS : ∀ x ∈ S, ∃ (q : ℕ) (n : ℤ) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧ x + n * T = i + q + t - T ∧
      (q : ℝ) + 1 ≤ T ∧ (q = 0 → t = s) ∧ (q ≠ 0 → r ≤ q) ∧ (q = r → t = se)) :
    IsNextOnCircle S T 1 (i + s) (ie + se) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  refine isNextOnCircle_of_gaps (Or.inl rfl) z ?_ fun x hx => ?_
  · push_cast
    linarith [hs.1, hs.2, hse.1, hse.2]
  · obtain ⟨q, n, t, ht, hx, hq, h0, h1, h2⟩ := hS x hx
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · have hts := h0 rfl
      subst hts
      refine ⟨n + 1, ?_, ?_⟩
      · push_cast at hx ⊢
        linarith
      · push_cast at hx ⊢
        rcases hrT with hlt | ⟨heq, hse'⟩
        · linarith [ht.1, ht.2, hse.1, hse.2]
        · linarith [ht.1, ht.2, hse.1, hse.2]
    · have hrq := h1 hq0.ne'
      refine ⟨n, ?_, ?_⟩
      · push_cast at hx ⊢
        linarith [hs.1, hs.2, ht.1, ht.2]
      · push_cast at hx ⊢
        rcases hrq.lt_or_eq with hlt | heq
        · have hlt' : (r : ℝ) + 1 ≤ q := by exact_mod_cast hlt
          linarith [hs.1, hs.2, ht.1, ht.2, hse.1, hse.2]
        · have := h2 heq.symm
          subst this
          have heq' : (r : ℝ) = q := by exact_mod_cast heq
          linarith [hs.1, hs.2, ht.1, ht.2]

section Listing

variable {k : ℕ} {m : Fin k → ℕ} {σ : Equiv.Perm W} {P : W → EuclideanSpace ℝ (Fin 3)}
  (φ : (Σ j : Fin k, Fin (m j + 1)) ≃ W)

/-- The vertex lists of the polygons, read off a listing of the cycles of the successor. -/
def cycleVertices (P : W → EuclideanSpace ℝ (Fin 3)) (φ : (Σ j : Fin k, Fin (m j + 1)) ≃ W)
    (j : Fin k) (i : Fin (m j + 1)) : EuclideanSpace ℝ (Fin 3) :=
  P (φ ⟨j, i⟩)

/-- A point of the listed polygons is the point of the edge after the listed vertex. -/
theorem polygonPoint_cycleVertices (hφ : ∀ j (i : Fin (m j + 1)), φ ⟨j, i + 1⟩ = σ (φ ⟨j, i⟩))
    (p : (Σ j : Fin k, Fin (m j + 1)) × ℝ) :
    polygonPoint (cycleVertices P φ) p = cyclePoint σ P (φ p.1, p.2) := by
  obtain ⟨⟨j, i⟩, s⟩ := p
  simp only [polygonPoint, Knot.polygonPath, cycleVertices, cyclePoint, hφ]

/-- The turn of two edges of the listed polygons. -/
theorem polygonTurn_cycleVertices (hφ : ∀ j (i : Fin (m j + 1)), φ ⟨j, i + 1⟩ = σ (φ ⟨j, i⟩))
    (e f : Σ j : Fin k, Fin (m j + 1)) :
    polygonTurn (cycleVertices P φ) e f = cycleTurn σ P (φ e) (φ f) := by
  obtain ⟨j, i⟩ := e
  obtain ⟨j', i'⟩ := f
  simp only [polygonTurn, cycleVertices, cycleTurn, hφ]

/-- Along a listed cycle the successor moves the position forward, modulo the length. -/
theorem pow_apply_listing (hφ : ∀ j (i : Fin (m j + 1)), φ ⟨j, i + 1⟩ = σ (φ ⟨j, i⟩))
    (j : Fin k) (i : Fin (m j + 1)) (q : ℕ) :
    (σ ^ q) (φ ⟨j, i⟩) = φ ⟨j, ⟨(i + q) % (m j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ := by
  induction q with
  | zero =>
    simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Nat.add_zero]
    congr 2
    exact Fin.ext (Nat.mod_eq_of_lt i.2).symm
  | succ q ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, ← hφ]
    congr 2
    refine Fin.ext ?_
    rw [Fin.val_add, Fin.val_one']
    simp only [Nat.add_mod_mod, Nat.mod_add_mod]
    rw [Nat.add_assoc]

/-- Two vertices lie in one cycle of the successor exactly when they are listed in the same
cycle. -/
theorem sameCycle_iff_listing [Finite W]
    (hφ : ∀ j (i : Fin (m j + 1)), φ ⟨j, i + 1⟩ = σ (φ ⟨j, i⟩)) (w w' : W) :
    σ.SameCycle w w' ↔ (φ.symm w).1 = (φ.symm w').1 := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := h.exists_nat_pow_eq
    obtain ⟨⟨j, i⟩, rfl⟩ := φ.surjective w
    rw [pow_apply_listing φ hφ] at hq
    rw [← hq]
    simp
  · intro h
    obtain ⟨⟨j, i⟩, rfl⟩ := φ.surjective w
    obtain ⟨⟨j', i'⟩, rfl⟩ := φ.surjective w'
    simp only [Equiv.symm_apply_apply] at h
    subst h
    refine ⟨((i' + (m j + 1 - i) : ℕ) : ℤ), ?_⟩
    rw [zpow_natCast, pow_apply_listing φ hφ]
    congr 2
    refine Fin.ext ?_
    have hi := i.2
    have hi' := i'.2
    show (i + (i' + (m j + 1 - i))) % (m j + 1) = i'
    rw [show (i : ℕ) + (i' + (m j + 1 - i)) = i' + (m j + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi']

end Listing

section Main

variable {D : PD} {σ : Equiv.Perm W} {P : W → EuclideanSpace ℝ (Fin 3)}
  {a b : D.Crossing → W × ℝ} {out : D.Dart → Bool}

/-- The passage of every dart lies in the interior of its edge. -/
theorem PD.IsDiagramOfCycles.cyclePassage_mem (h : D.IsDiagramOfCycles σ P a b out) (d : D.Dart) :
    (cyclePassage a b d).2 ∈ Ioo (0 : ℝ) 1 := by
  unfold cyclePassage
  split_ifs
  · exact h.mem_a d.1
  · exact h.mem_b d.1

/-- Two darts whose passages lie on the same edge have the same passage. -/
theorem PD.IsDiagramOfCycles.cyclePassage_eq (h : D.IsDiagramOfCycles σ P a b out) {d d' : D.Dart}
    (hdd : (cyclePassage a b d).1 = (cyclePassage a b d').1) :
    cyclePassage a b d = cyclePassage a b d' := by
  unfold cyclePassage at hdd ⊢
  split_ifs at hdd ⊢ with h1 h2 h2
  · rw [Sum.inl.inj (h.edge_injective (a₁ := Sum.inl d.1) (a₂ := Sum.inl d'.1) hdd)]
  · exact absurd (h.edge_injective (a₁ := Sum.inl d.1) (a₂ := Sum.inr d'.1) hdd) (by simp)
  · exact absurd (h.edge_injective (a₁ := Sum.inr d.1) (a₂ := Sum.inl d'.1) hdd) (by simp)
  · rw [Sum.inr.inj (h.edge_injective (a₁ := Sum.inr d.1) (a₂ := Sum.inr d'.1) hdd)]

section Transport

variable {k : ℕ} {m : Fin k → ℕ} (φ : (Σ j : Fin k, Fin (m j + 1)) ≃ W)

/-- The passages in the listed polygons. -/
def listedPassage (φ : (Σ j : Fin k, Fin (m j + 1)) ≃ W) (a : D.Crossing → W × ℝ)
    (c : D.Crossing) : (Σ j : Fin k, Fin (m j + 1)) × ℝ :=
  (φ.symm (a c).1, (a c).2)

/-- The passage of a dart in the listed polygons. -/
theorem dartPassage_listedPassage (d : D.Dart) :
    dartPassage (listedPassage φ a) (listedPassage φ b) d =
      (φ.symm (cyclePassage a b d).1, (cyclePassage a b d).2) := by
  unfold dartPassage cyclePassage listedPassage
  split_ifs <;> rfl

/-- In the listed polygons a dart leaves its crossing along the polygon exactly when `out` says
so. -/
theorem PD.IsDiagramOfCycles.dartDirection_eq (h : D.IsDiagramOfCycles σ P a b out)
    (hφ : ∀ j (i : Fin (m j + 1)), φ ⟨j, i + 1⟩ = σ (φ ⟨j, i⟩)) (d : D.Dart) :
    dartDirection (cycleVertices P φ) (listedPassage φ a) (listedPassage φ b)
      (fun c => if out (c, 0) = true then 1 else -1) d = if out d = true then 1 else -1 := by
  have hturn : ∀ c, polygonTurn (cycleVertices P φ) (listedPassage φ a c).1
      (listedPassage φ b c).1 = cycleTurn σ P (a c).1 (b c).1 := by
    intro c
    rw [polygonTurn_cycleVertices φ hφ]
    simp [listedPassage]
  have h2 : ∀ c, out (c, 2) = !out (c, 0) := fun c => h.out_opp (c, 0)
  have h3 : ∀ c, out (c, 3) = !out (c, 1) := fun c => h.out_opp (c, 1)
  have h1 : ∀ c, ((if out (c, 0) = true then (1 : ℤˣ) else -1 : ℤˣ) : ℤ) *
      (SignType.sign (cycleTurn σ P (a c).1 (b c).1) : ℤ) =
        if out (c, 1) = true then 1 else -1 := by
    intro c
    have ht := h.turn_pos c
    by_cases hc : out (c, 0) = out (c, 1)
    · rw [if_pos hc, one_mul] at ht
      rw [sign_pos ht, ← hc]
      split_ifs <;> simp
    · rw [if_neg hc, neg_one_mul, neg_pos] at ht
      rw [sign_neg ht]
      cases h0 : out (c, 0) <;> cases h1 : out (c, 1) <;> simp_all
  revert d
  rw [forall_dart_iff]
  intro c
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dartDirection_zero]
    split_ifs <;> simp
  · rw [dartDirection_one, hturn, h1]
  · rw [dartDirection_two, h2]
    cases out (c, 0) <;> simp
  · rw [dartDirection_three, hturn, h1, h3]
    cases out (c, 1) <;> simp

/-- In the listed polygons, the passage of `D.edge d` lies on the polygon of the passage of a
dart `d` that leaves its crossing, and is the next passage met upwards. -/
theorem PD.IsDiagramOfCycles.isNextOnCircle_listed (h : D.IsDiagramOfCycles σ P a b out)
    (hφ : ∀ j (i : Fin (m j + 1)), φ ⟨j, i + 1⟩ = σ (φ ⟨j, i⟩)) {d : D.Dart}
    (hd : out d = true) :
    (dartPassage (listedPassage φ a) (listedPassage φ b) (D.edge d)).1.1 =
        (dartPassage (listedPassage φ a) (listedPassage φ b) d).1.1 ∧
      IsNextOnCircle
        (polygonPlace '' {p | (∃ c, p = listedPassage φ a c ∨ p = listedPassage φ b c) ∧
          p.1.1 = (dartPassage (listedPassage φ a) (listedPassage φ b) d).1.1})
        (m (dartPassage (listedPassage φ a) (listedPassage φ b) d).1.1 + 1) 1
        (polygonPlace (dartPassage (listedPassage φ a) (listedPassage φ b) d))
        (polygonPlace (dartPassage (listedPassage φ a) (listedPassage φ b) (D.edge d))) := by
  obtain ⟨r, hr, hσ, hfree⟩ := h.next d hd
  rw [dartPassage_listedPassage, dartPassage_listedPassage]
  obtain ⟨⟨j, i⟩, hw⟩ : ∃ x, φ x = (cyclePassage a b d).1 := φ.surjective _
  have hw' : φ.symm (cyclePassage a b d).1 = ⟨j, i⟩ := by rw [← hw, Equiv.symm_apply_apply]
  have hpow : ∀ q : ℕ, (σ ^ q) (cyclePassage a b d).1 =
      φ ⟨j, ⟨(i + q) % (m j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ := by
    intro q
    rw [← hw, pow_apply_listing φ hφ]
  have hwe : φ.symm (cyclePassage a b (D.edge d)).1 =
      ⟨j, ⟨(i + r) % (m j + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩⟩ := by
    rw [← hσ, hpow, Equiv.symm_apply_apply]
  rw [hw', hwe]
  refine ⟨rfl, ?_⟩
  have hi := i.2
  have hrT : r ≤ m j + 1 := by
    by_contra hcon
    rw [not_le] at hcon
    refine hfree (m j + 1) (Nat.succ_pos _) hcon d ?_
    rw [hpow, ← hw]
    congr 2
    refine Fin.ext ?_
    show (i : ℕ) = (i + (m j + 1)) % (m j + 1)
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  show IsNextOnCircle _ ((m j : ℝ) + 1) 1 (((i : ℕ) : ℝ) + (cyclePassage a b d).2)
    ((((i + r) % (m j + 1) : ℕ) : ℝ) + (cyclePassage a b (D.edge d)).2)
  refine isNextOnCircle_of_steps (h.cyclePassage_mem d) (h.cyclePassage_mem _) hr ?_
    (((i + r) / (m j + 1) : ℕ) : ℤ) ?_ ?_
  · rcases hrT.lt_or_eq with hlt | heq
    · left
      exact_mod_cast hlt
    · right
      refine ⟨by exact_mod_cast heq, ?_⟩
      have h1 : (cyclePassage a b (D.edge d)).1 = (cyclePassage a b d).1 := by
        rw [← hσ, hpow, ← hw]
        congr 2
        refine Fin.ext ?_
        show (i + r) % (m j + 1) = (i : ℕ)
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      rw [h.cyclePassage_eq h1]
  · have := Nat.mod_add_div (i + r) (m j + 1)
    have h2 : (((i + r) % (m j + 1) : ℕ) : ℝ) + ((m j : ℝ) + 1) * (((i + r) / (m j + 1) : ℕ) : ℝ) =
        (i : ℝ) + r := by exact_mod_cast this
    rw [Int.cast_natCast]
    linarith
  · rintro x ⟨p, ⟨⟨c, hc⟩, hpj⟩, rfl⟩
    obtain ⟨d', hd'⟩ : ∃ d' : D.Dart, p = (φ.symm (cyclePassage a b d').1,
        (cyclePassage a b d').2) := by
      rcases hc with rfl | rfl
      · exact ⟨(c, 0), by rw [← dartPassage_listedPassage, dartPassage_zero]⟩
      · exact ⟨(c, 1), by rw [← dartPassage_listedPassage, dartPassage_one]⟩
    subst hd'
    obtain ⟨⟨j', i'⟩, hw2⟩ : ∃ x, φ x = (cyclePassage a b d').1 := φ.surjective _
    have hw2' : φ.symm (cyclePassage a b d').1 = ⟨j', i'⟩ := by
      rw [← hw2, Equiv.symm_apply_apply]
    rw [hw2'] at hpj ⊢
    have hjj : j' = j := hpj
    subst hjj
    have hi' := i'.2
    have key : ∀ q : ℕ, (i + q) % (m j' + 1) = i' →
        (q = 0 → (cyclePassage a b d').2 = (cyclePassage a b d).2) ∧ (q ≠ 0 → r ≤ q) ∧
          (q = r → (cyclePassage a b d').2 = (cyclePassage a b (D.edge d)).2) := by
      intro q hq
      have hq' : (σ ^ q) (cyclePassage a b d).1 = (cyclePassage a b d').1 := by
        rw [hpow, ← hw2]
        congr 2
        exact Fin.ext hq
      refine ⟨fun h0 => ?_, fun h0 => ?_, fun h0 => ?_⟩
      · subst h0
        rw [h.cyclePassage_eq (d := d') (d' := d) hq'.symm]
      · by_contra hcon
        rw [not_le] at hcon
        exact hfree q (Nat.pos_of_ne_zero h0) hcon d' hq'.symm
      · subst h0
        rw [h.cyclePassage_eq (d := d') (d' := D.edge d) (hq'.symm.trans hσ)]
    show ∃ (q : ℕ) (n : ℤ) (t : ℝ), t ∈ Ioo (0 : ℝ) 1 ∧
      ((i' : ℕ) : ℝ) + (cyclePassage a b d').2 + n * ((m j' : ℝ) + 1) =
        ((i : ℕ) : ℝ) + q + t - ((m j' : ℝ) + 1) ∧ _
    rcases le_or_gt (i : ℕ) i' with hle | hgt
    · refine ⟨i' - i, -1, (cyclePassage a b d').2, h.cyclePassage_mem d', ?_, ?_, key _ ?_⟩
      · rw [Nat.cast_sub hle]
        push_cast
        ring
      · have : ((i' - i : ℕ) : ℝ) + 1 ≤ ((m j' + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (i' : ℕ) - i + 1 ≤ m j' + 1)
        exact_mod_cast this
      · rw [Nat.add_sub_cancel' hle, Nat.mod_eq_of_lt hi']
    · refine ⟨i' + (m j' + 1) - i, 0, (cyclePassage a b d').2, h.cyclePassage_mem d', ?_, ?_,
        key _ ?_⟩
      · rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      · have : ((i' + (m j' + 1) - i : ℕ) : ℝ) + 1 ≤ ((m j' + 1 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : (i' : ℕ) + (m j' + 1) - i + 1 ≤ m j' + 1)
        exact_mod_cast this
      · rw [Nat.add_sub_cancel' (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hi']

end Transport

/-- A code that is the diagram of closed polygons given by a successor on their vertices is the
diagram of the polygons of a listing of the cycles.  The components without crossings are the
cycles of the vertices `f i`, one for each such component, which carry no passage; every other
cycle carries a passage. -/
theorem PD.IsDiagramOfCycles.isDiagramOfPolygons_cycleVertices [Finite W]
    (h : D.IsDiagramOfCycles σ P a b out) {k : ℕ} {m : Fin k → ℕ}
    (φ : (Σ j : Fin k, Fin (m j + 1)) ≃ W)
    (hφ : ∀ j (i : Fin (m j + 1)), φ ⟨j, i + 1⟩ = σ (φ ⟨j, i⟩)) (f : Fin D.loops → W)
    (hf : ∀ i i', σ.SameCycle (f i) (f i') → i = i')
    (hfa : ∀ i c, ¬σ.SameCycle (f i) (a c).1 ∧ ¬σ.SameCycle (f i) (b c).1)
    (hall : ∀ w, (∃ i, σ.SameCycle (f i) w) ∨
      ∃ c, σ.SameCycle (a c).1 w ∨ σ.SameCycle (b c).1 w) :
    D.IsDiagramOfPolygons (cycleVertices P φ) := by
  have hpt := polygonPoint_cycleVertices (P := P) φ hφ
  have hpa : ∀ c,
      polygonPoint (cycleVertices P φ) (listedPassage φ a c) = cyclePoint σ P (a c) := by
    intro c
    rw [hpt]
    simp [listedPassage]
  have hpb : ∀ c,
      polygonPoint (cycleVertices P φ) (listedPassage φ b c) = cyclePoint σ P (b c) := by
    intro c
    rw [hpt]
    simp [listedPassage]
  have hdir := h.dartDirection_eq φ hφ
  have hsc := sameCycle_iff_listing φ hφ
  refine ⟨?_, listedPassage φ a, listedPassage φ b,
    fun c => if out (c, 0) = true then 1 else -1, ?_, fun c => ⟨h.mem_a c, h.mem_b c, ?_, ?_, ?_⟩,
    ?_, fun d => ?_, ?_⟩
  · intro p hp q hq hpq
    rw [hpt, hpt] at hpq
    have := h.injOn (x₁ := (φ p.1, p.2)) ⟨mem_univ _, hp.2⟩ (x₂ := (φ q.1, q.2)) ⟨mem_univ _, hq.2⟩
      hpq
    rw [Prod.mk.injEq] at this
    exact Prod.ext (φ.injective this.1) this.2
  · intro x y hxy
    have key : ∀ x, Sum.elim (fun c => (a c).1) (fun c => (b c).1) x =
        φ (Sum.elim (listedPassage φ a) (listedPassage φ b) x).1 := by
      rintro (c | c) <;> simp [listedPassage]
    exact h.edge_injective (by rw [key, key, hxy])
  · rw [hpa, hpb]
    exact h.shadow_eq c
  · rw [polygonTurn_cycleVertices φ hφ]
    intro h0
    have ht := h.turn_pos c
    simp only [listedPassage, Equiv.apply_symm_apply] at h0
    rw [h0, mul_zero] at ht
    exact lt_irrefl _ ht
  · rw [hpa, hpb]
    exact h.over_iff c
  · intro p hp q hq hne hsh
    rw [hpt, hpt] at hsh
    have hne' : (φ p.1, p.2) ≠ (φ q.1, q.2) := by
      intro heq
      rw [Prod.mk.injEq] at heq
      exact hne (Prod.ext (φ.injective heq.1) heq.2)
    obtain ⟨c, hc⟩ := h.eq_passage (φ p.1, p.2) ⟨mem_univ _, hp.2⟩ (φ q.1, q.2)
      ⟨mem_univ _, hq.2⟩ hne' hsh
    have hback : ∀ (p : (Σ j : Fin k, Fin (m j + 1)) × ℝ) (x : D.Crossing → W × ℝ) (c : D.Crossing),
        (φ p.1, p.2) = x c → p = listedPassage φ x c := by
      intro p x c hpx
      refine Prod.ext ?_ ?_
      · simp [listedPassage, ← hpx]
      · simp [listedPassage, ← hpx]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨c, Or.inl ⟨hback _ _ _ h1, hback _ _ _ h2⟩⟩
    · exact ⟨c, Or.inr ⟨hback _ _ _ h1, hback _ _ _ h2⟩⟩
  · rw [hdir, hdir, h.out_edge]
    cases hd : out d
    · have hd' : out (D.edge d) = true := by rw [h.out_edge, hd]; rfl
      obtain ⟨h1, h2⟩ := h.isNextOnCircle_listed φ hφ hd'
      rw [D.edge_edge] at h1 h2
      refine ⟨h1.symm, by simp, ?_⟩
      simp only [Bool.false_eq_true, if_false]
      rw [isNextOnCircle_neg_one_iff, h1]
      exact h2
    · obtain ⟨h1, h2⟩ := h.isNextOnCircle_listed φ hφ hd
      refine ⟨h1, by simp, ?_⟩
      simp only [if_true]
      exact h2
  · have himg : (Finset.univ.filter fun j : Fin k =>
        ∀ c, (listedPassage φ a c).1.1 ≠ j ∧ (listedPassage φ b c).1.1 ≠ j) =
        Finset.univ.image fun i => (φ.symm (f i)).1 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hj
        have hj0 : (φ.symm (φ ⟨j, 0⟩)).1 = j := by rw [Equiv.symm_apply_apply]
        rcases hall (φ ⟨j, 0⟩) with ⟨i, hi⟩ | ⟨c, hc | hc⟩
        · exact ⟨i, by rw [(hsc _ _).1 hi, hj0]⟩
        · exact absurd (((hsc _ _).1 hc).trans hj0) (hj c).1
        · exact absurd (((hsc _ _).1 hc).trans hj0) (hj c).2
      · rintro ⟨i, rfl⟩ c
        exact ⟨fun hc => (hfa i c).1 ((hsc _ _).2 hc.symm),
          fun hc => (hfa i c).2 ((hsc _ _).2 hc.symm)⟩
    rw [himg, Finset.card_image_of_injective _ fun i i' hii => hf i i' ((hsc _ _).2 hii),
      Finset.card_univ, Fintype.card_fin]

/-- A code that is the diagram of closed polygons given by a successor on their vertices is the
diagram of polygons given by vertex lists, with `f` as in
`Diagram.PD.IsDiagramOfCycles.isDiagramOfPolygons_cycleVertices`. -/
theorem PD.IsDiagramOfCycles.exists_isDiagramOfPolygons [Finite W]
    (h : D.IsDiagramOfCycles σ P a b out) (f : Fin D.loops → W)
    (hf : ∀ i i', σ.SameCycle (f i) (f i') → i = i')
    (hfa : ∀ i c, ¬σ.SameCycle (f i) (a c).1 ∧ ¬σ.SameCycle (f i) (b c).1)
    (hall : ∀ w, (∃ i, σ.SameCycle (f i) w) ∨
      ∃ c, σ.SameCycle (a c).1 w ∨ σ.SameCycle (b c).1 w) :
    ∃ (k : ℕ) (m : Fin k → ℕ) (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3)),
      D.IsDiagramOfPolygons v := by
  obtain ⟨k, m, φ, hφ⟩ := exists_cycle_enumeration σ
  exact ⟨k, m, _, h.isDiagramOfPolygons_cycleVertices φ hφ f hf hfa hall⟩

end Main

end Diagram
