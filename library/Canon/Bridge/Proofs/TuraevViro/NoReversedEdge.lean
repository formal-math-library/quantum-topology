/-
A truncated gluing whose space is a manifold reverses no edge.
-/
import Canon.Bridge.Proofs.TuraevViro.VertexLink
import Canon.Lemmas.Topology.ConvexPuncture
import Canon.Lemmas.Topology.RankOneLift
import Mathlib.Data.Sym.Sym2

/-!
# No reversed edge in a manifold

If an edge of a gluing of truncated tetrahedra were glued to itself with its ends exchanged, its
middle would have the cone over a projective plane as a neighbourhood.  To each point near the
middle and each way of reading the edge there a vector is attached, odd in the reading, agreeing
across the faces and nonzero off the middle.  Its square is a function on the glued space.  On a
punctured ball, which is simply connected, a square root of it picks a reading, and on the
connected parts near the middle the reading picked is constant along the glued tetrahedra, so
both readings are picked at once.

## Main results

* `Canon.TetrahedralGluing.hasNoReversedEdge_plain_of_manifold`
-/

noncomputable section

open Set Filter Topology Equiv

namespace Canon.TetrahedralGluing

variable (G : TetrahedralGluing)

/-- The weight of the two ends `i`, `j` at a point with coordinates `c`: positive only where both
coordinates exceed one third. -/
def edgeWeight (i j : Fin 4) (c : Fin 4 → ℝ) : ℝ :=
  max 0 (min (c i) (c j) - 1 / 3)

/-- An edge with a third vertex, read across the face that they span. -/
def flipThird (z : G.Tetrahedron × Fin 4 × Fin 4 × Fin 4) :
    G.Tetrahedron × Fin 4 × Fin 4 × Fin 4 :=
  let f : G.Tetrahedron × Fin 4 := (z.1, 2 - z.2.1 - z.2.2.1 - z.2.2.2)
  ((G.partner f).1, G.vertexMap f z.2.1, G.vertexMap f z.2.2.1, G.vertexMap f z.2.2.2)

/-- An edge with a third vertex, up to the gluing of the face that they span. -/
def thirdKey (z : G.Tetrahedron × Fin 4 × Fin 4 × Fin 4) :
    Sym2 (G.Tetrahedron × Fin 4 × Fin 4 × Fin 4) :=
  s(z, G.flipThird z)

/-- The index set of the vectors attached to read edges. -/
abbrev EdgeIndex : Type :=
  Unit ⊕ (G.Tetrahedron × Fin 4 × Fin 4) ⊕ Sym2 (G.Tetrahedron × Fin 4 × Fin 4 × Fin 4)

open scoped Classical in
/-- The vector of the edge from `i` to `j` at a point with coordinates `c`: the difference of the
two coordinates, the product of the other two and each of the other two, signed by the reading. -/
def edgeVector (x : G.Tetrahedron × Fin 4 × Fin 4) (c : Fin 4 → ℝ) : G.EdgeIndex → ℝ :=
  fun y => edgeWeight x.2.1 x.2.2 c * Sum.elim (fun _ => c x.2.1 - c x.2.2)
    (Sum.elim
      (fun w => (∏ k ∈ Finset.univ \ {x.2.1, x.2.2}, c k) *
        ((if x = w then (1 : ℝ) else 0) - if (x.1, x.2.2, x.2.1) = w then 1 else 0))
      (fun w => ∑ k ∈ Finset.univ \ {x.2.1, x.2.2}, c k *
        ((if G.thirdKey (x.1, x.2.1, x.2.2, k) = w then (1 : ℝ) else 0) -
          if G.thirdKey (x.1, x.2.2, x.2.1, k) = w then 1 else 0))) y

open scoped Classical in
/-- The sum over the read edges of a class of the squares of their vectors. -/
def edgeSquare (C : G.plain.EndPair) (p : G.TruncatedPieces) : G.EdgeIndex → G.EdgeIndex → ℝ :=
  fun a b => ∑ e : Fin 4 × Fin 4, if G.plain.endPair (p.1.1, e.1, e.2) = C then
    G.edgeVector (p.1.1, e) (G.coord p) a * G.edgeVector (p.1.1, e) (G.coord p) b else 0

open scoped Classical in
/-- The sum over the read edges of a class of their weights. -/
def edgeWeightSum (C : G.plain.EndPair) (p : G.TruncatedPieces) : ℝ :=
  ∑ e : Fin 4 × Fin 4,
    if G.plain.endPair (p.1.1, e.1, e.2) = C then edgeWeight e.1 e.2 (G.coord p) else 0

/-- The coordinates of the middle of the edge from `i` to `j`. -/
def middleCoord (i j : Fin 4) (k : Fin 4) : ℝ :=
  (if k = i then 1 / 2 else 0) + if k = j then 1 / 2 else 0

variable {G}

theorem edgeWeight_comm (i j : Fin 4) (c : Fin 4 → ℝ) : edgeWeight i j c = edgeWeight j i c := by
  rw [edgeWeight, edgeWeight, min_comm]

theorem edgeWeight_eq_zero {i j : Fin 4} {c : Fin 4 → ℝ} {a : Fin 4} (ha : c a = 0)
    (h : a = i ∨ a = j) : edgeWeight i j c = 0 := by
  rw [edgeWeight, max_eq_left]
  rcases h with rfl | rfl <;> simp [ha]

/-- At most one edge of a tetrahedron has positive weight at a point. -/
theorem eq_or_eq_of_edgeWeight_pos {i j i' j' : Fin 4} {c : Fin 4 → ℝ}
    (hc : c ∈ stdSimplex ℝ (Fin 4)) (hij : i ≠ j) (hij' : i' ≠ j')
    (h : 0 < edgeWeight i j c) (h' : 0 < edgeWeight i' j' c) :
    (i' = i ∧ j' = j) ∨ (i' = j ∧ j' = i) := by
  have hw : ∀ {i j : Fin 4}, 0 < edgeWeight i j c → 1 / 3 < c i ∧ 1 / 3 < c j := fun {i j} h => by
    rwa [edgeWeight, lt_max_iff, or_iff_right (lt_irrefl _), sub_pos, lt_min_iff] at h
  obtain ⟨hi, hj⟩ := hw h
  obtain ⟨hi', hj'⟩ := hw h'
  have hsum : ∑ k, c k = 1 := hc.2
  have key : ∀ k, 1 / 3 < c k → k = i ∨ k = j := by
    intro k hk
    by_contra! hne
    have h3 : ∑ m ∈ ({i, j, k} : Finset (Fin 4)), c m ≤ 1 :=
      hsum ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ => hc.1 m
    rw [Finset.sum_insert (by simp [hij, hne.1.symm]), Finset.sum_pair hne.2.symm] at h3
    linarith
  rcases key i' hi' with rfl | rfl <;> rcases key j' hj' with rfl | rfl <;> simp_all

theorem flipThird_eq {t : G.Tetrahedron} {a i j k : Fin 4} (hij : i ≠ j) (hk : k ≠ i ∧ k ≠ j)
    (ha : a ≠ i ∧ a ≠ j ∧ a ≠ k) :
    G.flipThird (t, i, j, k) =
      ((G.partner (t, a)).1, G.vertexMap (t, a) i, G.vertexMap (t, a) j,
        G.vertexMap (t, a) k) := by
  have h4 : ∀ a i j k : Fin 4, i = j ∨ k = i ∨ k = j ∨ a = i ∨ a = j ∨ a = k ∨
      2 - i - j - k = a := by decide
  have := h4 a i j k
  simp only [hij, hk.1, hk.2, ha.1, ha.2.1, ha.2.2, false_or] at this
  simp only [flipThird, this]

/-- Across a face the class of an edge with a third vertex does not change. -/
theorem thirdKey_map {t : G.Tetrahedron} {a i j k : Fin 4} (hij : i ≠ j) (hk : k ≠ i ∧ k ≠ j)
    (ha : a ≠ i ∧ a ≠ j ∧ a ≠ k) :
    G.thirdKey ((G.partner (t, a)).1, G.vertexMap (t, a) i, G.vertexMap (t, a) j,
      G.vertexMap (t, a) k) = G.thirdKey (t, i, j, k) := by
  set σ := G.vertexMap (t, a)
  have hσ : (G.partner (t, a)).2 = σ a := (G.vertexMap_opposite (t, a)).symm
  have hback : G.flipThird ((G.partner (t, a)).1, σ i, σ j, σ k) = (t, i, j, k) := by
    rw [flipThird_eq (a := σ a) (σ.injective.ne hij)
      ⟨σ.injective.ne hk.1, σ.injective.ne hk.2⟩
      ⟨σ.injective.ne ha.1, σ.injective.ne ha.2.1, σ.injective.ne ha.2.2⟩, ← hσ, Prod.mk.eta,
      G.partner_partner, G.vertexMap_partner]
    simp [σ]
  rw [thirdKey, thirdKey, hback, flipThird_eq hij hk ha]
  exact Sym2.eq_swap

/-- The vector is odd in the reading. -/
theorem edgeVector_reverse (t : G.Tetrahedron) (i j : Fin 4) (c : Fin 4 → ℝ) (y : G.EdgeIndex) :
    G.edgeVector (t, j, i) c y = -G.edgeVector (t, i, j) c y := by
  classical
  simp only [edgeVector, edgeWeight_comm j i, Finset.pair_comm j i]
  rcases y with _ | w | w <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · ring
  · ring
  · rw [← mul_neg, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)

/-- Across a face the vector does not change. -/
theorem edgeVector_map {t : G.Tetrahedron} {a i j : Fin 4} (hij : i ≠ j) (hi : a ≠ i)
    (hj : a ≠ j) {c c' : Fin 4 → ℝ} (ha : c a = 0)
    (hc : ∀ v, c' (G.vertexMap (t, a) v) = c v) (y : G.EdgeIndex) :
    G.edgeVector ((G.partner (t, a)).1, G.vertexMap (t, a) i, G.vertexMap (t, a) j) c' y =
      G.edgeVector (t, i, j) c y := by
  classical
  set σ := G.vertexMap (t, a)
  have hmap : Finset.univ \ {σ i, σ j} = (Finset.univ \ {i, j}).map σ.toEmbedding := by
    ext k
    simp [Finset.mem_map_equiv, Equiv.symm_apply_eq]
  simp only [edgeVector, edgeWeight, hmap, Finset.prod_map, Finset.sum_map, Equiv.coe_toEmbedding,
    hc]
  congr 1
  rcases y with _ | w | w <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · have h0 : ∏ k ∈ Finset.univ \ {i, j}, c k = 0 :=
      Finset.prod_eq_zero (i := a) (by simp [hi, hj]) ha
    simp [h0]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and, not_or] at hk
    rcases eq_or_ne a k with rfl | hak
    · simp [ha]
    · have e₁ : G.thirdKey ((G.partner (t, a)).1, σ i, σ j, σ k) = G.thirdKey (t, i, j, k) :=
        thirdKey_map hij hk ⟨hi, hj, hak⟩
      have e₂ : G.thirdKey ((G.partner (t, a)).1, σ j, σ i, σ k) = G.thirdKey (t, j, i, k) :=
        thirdKey_map hij.symm hk.symm ⟨hj, hi, hak⟩
      simp only [e₁, e₂]

/-- A sum over the read edges of one class that is the same across faces. -/
theorem sum_classEdges_eq {α : Type*} [AddCommMonoid α] (C : G.plain.EndPair)
    {p q : G.TruncatedPieces} (h : G.PointRel p q) {F : G.Tetrahedron → Fin 4 × Fin 4 →
      (Fin 4 → ℝ) → α} (hz : ∀ t i j c a, c a = 0 → (a = i ∨ a = j) → F t (i, j) c = 0)
    (hmap : ∀ t a i j (c c' : Fin 4 → ℝ), i ≠ j → a ≠ i → a ≠ j → c a = 0 →
      (∀ v, c' (G.vertexMap (t, a) v) = c v) →
      F (G.partner (t, a)).1 (G.vertexMap (t, a) i, G.vertexMap (t, a) j) c' = F t (i, j) c)
    (hC : ∀ t i, G.plain.endPair (t, i, i) ≠ C) [∀ t e, Decidable (G.plain.endPair (t, e) = C)] :
    (∑ e : Fin 4 × Fin 4, if G.plain.endPair (p.1.1, e) = C then F p.1.1 e (G.coord p) else 0) =
      ∑ e : Fin 4 × Fin 4, if G.plain.endPair (q.1.1, e) = C then F q.1.1 e (G.coord q) else 0 := by
  obtain ⟨a, ha, hq, hv⟩ := h
  set σ := G.vertexMap (p.1.1, a)
  refine Fintype.sum_equiv (σ.prodCongr σ) _ _ fun ⟨i, j⟩ => ?_
  change _ = if G.plain.endPair (q.1.1, σ i, σ j) = C then F q.1.1 (σ i, σ j) (G.coord q) else 0
  by_cases hij : a = i ∨ a = j
  · rw [hz _ _ _ (G.coord p) a ha hij, hz _ _ _ (G.coord q) (σ a) ((hv a).trans ha)
      (hij.imp (congrArg σ) (congrArg σ))]
    simp
  · obtain ⟨hi, hj⟩ := not_or.1 hij
    have hclass : G.plain.endPair (q.1.1, σ i, σ j) = G.plain.endPair (p.1.1, i, j) := by
      rw [hq]
      exact G.plain.endPair_map hi hj
    refine if_ctx_congr (by rw [hclass]) (fun hp => ?_) fun _ => rfl
    have hne : i ≠ j := by
      rintro rfl
      exact hC _ _ (hclass ▸ hp)
    rw [hq, hmap _ a i j (G.coord p) (G.coord q) hne hi hj ha hv]

/-- Where the vector vanishes with positive weight, the point is the middle of the edge. -/
theorem eq_middleCoord_of_edgeVector_eq_zero {t : G.Tetrahedron} {i j : Fin 4} (hij : i ≠ j)
    {c : Fin 4 → ℝ} (hc : c ∈ stdSimplex ℝ (Fin 4)) (hw : edgeWeight i j c ≠ 0)
    (h : G.edgeVector (t, i, j) c = 0) : c = middleCoord i j := by
  classical
  have hv : ∀ y, _ = (0 : ℝ) := fun y => (mul_eq_zero.1 (congrFun h y)).resolve_left hw
  have hdiff : c i = c j := sub_eq_zero.1 (hv (Sum.inl ()))
  have hne : ((t, j, i) : G.Tetrahedron × Fin 4 × Fin 4) ≠ (t, i, j) := fun e =>
    hij (congrArg (fun x => x.2.1) e).symm
  have hprod := hv (Sum.inr (Sum.inl (t, i, j)))
  simp only [Sum.elim_inl, Sum.elim_inr, if_true, hne, if_false, sub_zero, mul_one] at hprod
  obtain ⟨k₀, hk₀, hck₀⟩ := Finset.prod_eq_zero_iff.1 hprod
  simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and, not_or] at hk₀
  obtain ⟨k₁, ⟨hk₁, hk₁₀⟩, hall⟩ : ∃ k₁, ((k₁ ≠ i ∧ k₁ ≠ j) ∧ k₁ ≠ k₀) ∧
      ∀ k, k = i ∨ k = j ∨ k = k₀ ∨ k = k₁ := by
    clear hdiff hne hprod hck₀ hv h hw hc
    revert i j k₀
    decide
  have hsum : ∀ f : Fin 4 → ℝ, ∑ k, f k = f i + f j + f k₀ + f k₁ := fun f => by
    have huniv : (Finset.univ : Finset (Fin 4)) = {i, j, k₀, k₁} := by
      ext k; simpa using hall k
    rw [huniv, Finset.sum_insert (by simp [hij, Ne.symm hk₀.1, hk₁.1.symm]),
      Finset.sum_insert (by simp [Ne.symm hk₀.2, hk₁.2.symm]), Finset.sum_pair hk₁₀.symm]
    ring
  have hkey : G.thirdKey (t, j, i, k₁) ≠ G.thirdKey (t, i, j, k₁) := by
    intro e
    rcases Sym2.eq_iff.1 e with ⟨e, -⟩ | ⟨e, -⟩
    · exact hij (congrArg (fun x => x.2.1) e).symm
    · rw [flipThird_eq hij hk₁ ⟨hk₀.1, hk₀.2, hk₁₀.symm⟩] at e
      simp only [Prod.mk.injEq] at e
      obtain ⟨ht, hi, hj, hk⟩ := e
      set σ := G.vertexMap (t, k₀) with hσ
      have hfix : σ k₀ = k₀ := by
        rcases hall (σ k₀) with h' | h' | h' | h'
        · exact absurd (σ.injective (h'.trans hj)) hk₀.2
        · exact absurd (σ.injective (h'.trans hi)) hk₀.1
        · exact h'
        · exact absurd (σ.injective (h'.trans hk)) hk₁₀.symm
      refine G.partner_ne (t, k₀) (Prod.ext ht.symm ?_)
      exact (G.vertexMap_opposite (t, k₀)).symm.trans hfix
  have hk₁0 : c k₁ = 0 := by
    have h1 := hv (Sum.inr (Sum.inr (G.thirdKey (t, i, j, k₁))))
    simp only [Sum.elim_inr] at h1
    rw [Finset.sum_eq_single_of_mem k₁ (by simp [hk₁.1, hk₁.2]) fun k hk hne => ?_] at h1
    · simpa [hkey] using h1
    · simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hk
      rcases hall k with rfl | rfl | rfl | rfl
      exacts [absurd rfl hk.1, absurd rfl hk.2, by simp [hck₀], absurd rfl hne]
  have htot := hsum c
  rw [hc.2, hck₀, hk₁0] at htot
  funext k
  rcases hall k with rfl | rfl | rfl | rfl <;>
    simp [middleCoord, hij, hij.symm, hk₀.1, hk₀.2, hk₁.1, hk₁.2, hck₀, hk₁0] <;> linarith

theorem middleCoord_mem (i j : Fin 4) : middleCoord i j ∈ stdSimplex ℝ (Fin 4) := by
  refine ⟨fun k => ?_, ?_⟩
  · unfold middleCoord
    split_ifs <;> norm_num
  · simp only [middleCoord, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    norm_num

variable (G) in
/-- The coordinates of the points near the middle of the edge from `i` to `j`. -/
def nearMiddle (i j : Fin 4) (ε : ℝ) : Set (Fin 4 → ℝ) :=
  stdSimplex ℝ (Fin 4) ∩ {c | |c i - 1 / 2| < ε ∧ |c j - 1 / 2| < ε}

/-- Points near the middle of an edge are below the truncations. -/
theorem le_two_thirds_of_mem_nearMiddle {i j : Fin 4} (hij : i ≠ j) {ε : ℝ} (hε : ε ≤ 1 / 8)
    {c : Fin 4 → ℝ} (hc : c ∈ nearMiddle i j ε) (k : Fin 4) : c k ≤ 2 / 3 := by
  obtain ⟨hs, hi, hj⟩ := hc
  rw [abs_lt] at hi hj
  by_cases hk : k = i ∨ k = j
  · rcases hk with rfl | rfl <;> linarith
  · obtain ⟨hki, hkj⟩ := not_or.1 hk
    have h3 : ∑ m ∈ ({i, j, k} : Finset (Fin 4)), c m ≤ 1 :=
      hs.2 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun m _ _ => hs.1 m
    rw [Finset.sum_insert (by simp [hij, Ne.symm hki]), Finset.sum_pair (Ne.symm hkj)] at h3
    linarith

/-- Near the middle the weight is positive. -/
theorem edgeWeight_pos_of_mem_nearMiddle {i j : Fin 4} {ε : ℝ} (hε : ε ≤ 1 / 8)
    {c : Fin 4 → ℝ} (hc : c ∈ nearMiddle i j ε) : 0 < edgeWeight i j c := by
  obtain ⟨-, hi, hj⟩ := hc
  rw [abs_lt] at hi hj
  rw [edgeWeight, lt_max_iff, sub_pos, lt_min_iff]
  exact Or.inr ⟨by linarith, by linarith⟩

open scoped Classical in
variable (G) in
/-- A point near the middle of an edge as a point of the glued space. -/
def nearPoint (t : G.Tetrahedron) (c : Fin 4 → ℝ) : G.TruncatedPieces :=
  if h : c ∈ stdSimplex ℝ (Fin 4) ∧ ∀ k, c k ≤ 2 / 3 then ⟨⟨t, c, h.1⟩, fun k _ => h.2 k⟩
  else ⟨⟨t, ⟨fun _ => 1 / 4, fun _ => by norm_num, by norm_num [Fin.sum_univ_four]⟩⟩,
    fun k _ => show (1 / 4 : ℝ) ≤ 2 / 3 by norm_num⟩

theorem nearPoint_fst (t : G.Tetrahedron) (c : Fin 4 → ℝ) : (G.nearPoint t c).1.1 = t := by
  unfold nearPoint
  split_ifs <;> rfl

theorem coord_nearPoint {t : G.Tetrahedron} {c : Fin 4 → ℝ} (hs : c ∈ stdSimplex ℝ (Fin 4))
    (hc : ∀ k, c k ≤ 2 / 3) : G.coord (G.nearPoint t c) = c := by
  unfold nearPoint
  rw [dif_pos ⟨hs, hc⟩]
  rfl

/-- A property of read edges carried across faces holds for the whole class of one of them. -/
theorem forall_endPair_eq {Q : G.Tetrahedron × Fin 4 × Fin 4 → Prop}
    {x₀ : G.Tetrahedron × Fin 4 × Fin 4} (h₀ : Q x₀)
    (h : ∀ x y, G.plain.endPair x = G.plain.endPair x₀ → G.plain.PairGlued x y → (Q x ↔ Q y))
    (x : G.Tetrahedron × Fin 4 × Fin 4) (hx : G.plain.endPair x = G.plain.endPair x₀) : Q x := by
  suffices key : ∀ u v, Relation.EqvGen G.plain.PairGlued u v →
      G.plain.endPair u = G.plain.endPair x₀ → (Q u ↔ Q v) from
    (key x₀ x (Quot.eqvGen_exact hx.symm) rfl).1 h₀
  intro u v huv
  induction huv with
  | rel u v huv => exact fun hu => h u v hu huv
  | refl u => exact fun _ => Iff.rfl
  | symm u v huv ih => exact fun hv => (ih ((Quot.eqvGen_sound huv).trans hv)).symm
  | trans u v w huv _ ih ih' =>
    exact fun hu => (ih hu).trans (ih' ((Quot.eqvGen_sound huv).symm.trans hu))

/-- **No edge is reversed in a manifold.**  If the space of a gluing of truncated tetrahedra is a
manifold with boundary, no edge is glued to itself with its ends exchanged. -/
theorem hasNoReversedEdge_plain_of_manifold (G : TetrahedralGluing)
    (hX : IsTopologicalManifoldWithBoundary 3 G.GluedSpace) : G.plain.HasNoReversedEdge := by
  classical
  intro t₀ i₀ j₀ h₀ hrev
  set C := G.plain.endPair (t₀, i₀, j₀)
  have hne : ∀ {t i j}, G.plain.endPair (t, i, j) = C → i ≠ j := fun {t i j} h e =>
    h₀ ((G.plain.isVertexPair_iff_of_eq h).1 e)
  have hswap : ∀ {t i j}, G.plain.endPair (t, i, j) = C → G.plain.endPair (t, j, i) = C :=
    fun {t i j} h =>
      ((congrArg G.plain.reverse h :) : G.plain.endPair (t, j, i) = _).trans hrev.symm
  have hdiag : ∀ t i, G.plain.endPair (t, i, i) ≠ C := fun t i h => hne h rfl
  -- the two functions on the glued space
  let P : G.GluedSpace → G.EdgeIndex → G.EdgeIndex → ℝ :=
    Quot.lift (G.edgeSquare C) fun p q h => funext fun a => funext fun b =>
      sum_classEdges_eq C h
        (F := fun t e c => G.edgeVector (t, e) c a * G.edgeVector (t, e) c b)
        (fun t i j c z hz hij => by simp [edgeVector, edgeWeight_eq_zero hz hij])
        (fun t z i j c c' hij hi hj hz hc => by
          simp only [edgeVector_map hij hi hj hz hc]) hdiag
  let W : G.GluedSpace → ℝ := Quot.lift (G.edgeWeightSum C) fun p q h =>
    sum_classEdges_eq C h (F := fun _ e c => edgeWeight e.1 e.2 c)
      (fun t i j c z hz hij => edgeWeight_eq_zero hz hij)
      (fun t z i j c c' _ _ _ _ hc => by simp only [edgeWeight, hc]) hdiag
  have hcw : ∀ (i j : Fin 4), Continuous (edgeWeight i j) := fun i j =>
    continuous_const.max (((continuous_apply i).min (continuous_apply j)).sub continuous_const)
  have htet : ∀ {α : Type} [TopologicalSpace α] (f : G.Tetrahedron → (Fin 4 → ℝ) → α),
      (∀ t, Continuous (f t)) → Continuous fun p : G.TruncatedPieces => f p.1.1 (G.coord p) :=
    fun f hf => ((continuous_sigma (f := fun z : Σ _ : G.Tetrahedron, stdSimplex ℝ (Fin 4) =>
      f z.1 z.2) fun t => (hf t).comp continuous_subtype_val).comp continuous_subtype_val)
  have hvc : ∀ x y, Continuous fun c => G.edgeVector x c y := fun x y => by
    refine (hcw x.2.1 x.2.2).mul ?_
    rcases y with _ | w | w <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hPc : Continuous P := by
    refine continuous_quot_lift _ (continuous_pi fun a => continuous_pi fun b => ?_)
    refine htet (fun t c => ∑ e : Fin 4 × Fin 4, if G.plain.endPair (t, e.1, e.2) = C then
      G.edgeVector (t, e) c a * G.edgeVector (t, e) c b else 0) fun t => ?_
    refine continuous_finsetSum _ fun e _ => ?_
    split_ifs
    · exact (hvc _ a).mul (hvc _ b)
    · exact continuous_const
  have hWc : Continuous W := continuous_quot_lift _
    (htet (fun t c => ∑ e : Fin 4 × Fin 4,
      if G.plain.endPair (t, e.1, e.2) = C then edgeWeight e.1 e.2 c else 0) fun t =>
      continuous_finsetSum _ fun e _ => by split_ifs <;> [exact hcw _ _; exact continuous_const])
  -- at a point where a reading has positive weight only its two orders count
  have hP : ∀ {p : G.TruncatedPieces} {i j}, G.plain.endPair (p.1.1, i, j) = C →
      0 < edgeWeight i j (G.coord p) → ∀ a b, G.edgeSquare C p a b =
        2 * (G.edgeVector (p.1.1, i, j) (G.coord p) a *
          G.edgeVector (p.1.1, i, j) (G.coord p) b) := by
    intro p i j h hw a b
    rw [edgeSquare, ← Finset.sum_subset (Finset.subset_univ {(i, j), (j, i)}) fun e _ he => ?_,
      Finset.sum_pair (by simp [hne h]), if_pos h, if_pos (hswap h)]
    · simp only [edgeVector_reverse p.1.1 i j]
      ring
    · split_ifs with he'
      · by_cases hw' : edgeWeight e.1 e.2 (G.coord p) = 0
        · simp [edgeVector, hw']
        · rcases eq_or_eq_of_edgeWeight_pos p.1.2.2 (hne h) (hne he') hw
            (lt_of_le_of_ne (le_max_left _ _) (Ne.symm hw')) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp [Prod.ext_iff, h1, h2] at he
      · rfl
  have hW : ∀ {p : G.TruncatedPieces}, 0 < G.edgeWeightSum C p → ∃ i j,
      G.plain.endPair (p.1.1, i, j) = C ∧ 0 < edgeWeight i j (G.coord p) := by
    intro p hp
    obtain ⟨e, -, he⟩ := Finset.exists_lt_of_sum_lt (f := fun _ => (0 : ℝ))
      ((Finset.sum_const_zero).trans_lt hp)
    split_ifs at he with h
    exacts [⟨e.1, e.2, h, he⟩, absurd he (lt_irrefl _)]
  -- the middles of the edges of the class are one point
  let mid : G.Tetrahedron × Fin 4 × Fin 4 → G.GluedSpace := fun x =>
    Quot.mk _ (G.nearPoint x.1 (middleCoord x.2.1 x.2.2))
  set m := mid (t₀, i₀, j₀)
  have hmid23 : ∀ {i j : Fin 4}, i ≠ j → ∀ k, middleCoord i j k ≤ 2 / 3 := fun {i j} hij k => by
    unfold middleCoord
    split_ifs with h1 h2 <;> first | exact absurd (h1.symm.trans h2) hij | norm_num
  have hmid : ∀ x, G.plain.endPair x = C → mid x = m := by
    refine forall_endPair_eq (Q := fun x => mid x = m) rfl fun x y hx hxy => ?_
    obtain ⟨a, hai, haj, rfl⟩ := hxy
    obtain ⟨t, i, j⟩ := x
    have hij := hne hx
    suffices e : mid ((G.partner (t, a)).1, G.vertexMap (t, a) i, G.vertexMap (t, a) j) =
        mid (t, i, j) by exact ⟨e.trans, e.symm.trans⟩
    refine (Quot.sound ⟨a, ?_, ?_, fun v => ?_⟩).symm
    · show G.coord (G.nearPoint t _) a = 0
      rw [coord_nearPoint (middleCoord_mem i j) (hmid23 hij)]
      simp [middleCoord, hai, haj]
    · rw [nearPoint_fst, nearPoint_fst]
    · show G.coord (G.nearPoint _ _) (G.vertexMap ((G.nearPoint t _).1.1, a) v) =
        G.coord (G.nearPoint t _) v
      rw [nearPoint_fst, coord_nearPoint (middleCoord_mem i j) (hmid23 hij),
        coord_nearPoint (middleCoord_mem _ _) (hmid23 ((G.vertexMap (t, a)).injective.ne hij))]
      simp [middleCoord]
  have hm_mem : middleCoord i₀ j₀ ∈ nearMiddle i₀ j₀ (1 / 8) :=
    ⟨middleCoord_mem _ _, by simp [middleCoord, h₀], by simp [middleCoord, h₀.symm]⟩
  have hWm : 0 < W m := by
    show 0 < G.edgeWeightSum C (G.nearPoint t₀ (middleCoord i₀ j₀))
    refine Finset.sum_pos' (fun e _ => ?_) ⟨(i₀, j₀), Finset.mem_univ _, ?_⟩
    · split_ifs
      exacts [le_max_left _ _, le_rfl]
    · rw [nearPoint_fst, if_pos rfl, coord_nearPoint (middleCoord_mem _ _) (hmid23 h₀)]
      exact edgeWeight_pos_of_mem_nearMiddle le_rfl hm_mem
  have hPm : P m = 0 := by
    funext a b
    show G.edgeSquare C (G.nearPoint t₀ (middleCoord i₀ j₀)) a b = 0
    have hw : 0 < edgeWeight i₀ j₀ (G.coord (G.nearPoint t₀ (middleCoord i₀ j₀))) := by
      rw [coord_nearPoint (middleCoord_mem _ _) (hmid23 h₀)]
      exact edgeWeight_pos_of_mem_nearMiddle le_rfl hm_mem
    rw [hP (p := G.nearPoint t₀ (middleCoord i₀ j₀)) (by rw [nearPoint_fst]) hw,
      coord_nearPoint (middleCoord_mem _ _) (hmid23 h₀)]
    have h0 : ∀ y, G.edgeVector (t₀, i₀, j₀) (middleCoord i₀ j₀) y = 0 := fun y => by
      have hout : ∀ k ∈ Finset.univ \ ({i₀, j₀} : Finset (Fin 4)), middleCoord i₀ j₀ k = 0 := by
        intro k hk
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [middleCoord, hk.2.1, hk.2.2]
      refine mul_eq_zero_of_right _ ?_
      rcases y with _ | w | w <;> simp only [Sum.elim_inl, Sum.elim_inr]
      · simp [middleCoord, h₀, h₀.symm]
      · have hne4 : ∀ i j : Fin 4, (Finset.univ \ ({i, j} : Finset (Fin 4))).Nonempty := by decide
        obtain ⟨k, hk⟩ := hne4 i₀ j₀
        rw [Finset.prod_eq_zero hk (hout k hk), zero_mul]
      · exact Finset.sum_eq_zero fun k hk => by rw [hout k hk, zero_mul]
    simp [nearPoint_fst, h0]
  -- the middle has a punctured ball as a punctured neighbourhood
  have hmint : m ∈ manifoldInterior 3 G.GluedSpace := by
    by_contra hni
    obtain ⟨p, hp, v, hv, hpv⟩ := G.manifoldBoundary_subset_truncationTriangles hX hni
    rw [← hp] at hWm
    obtain ⟨i, j, hC, hw⟩ := hW (p := p) hWm
    obtain ⟨hi, hj⟩ : 1 / 3 < G.coord p i ∧ 1 / 3 < G.coord p j := by
      rwa [edgeWeight, lt_max_iff, or_iff_right (lt_irrefl _), sub_pos, lt_min_iff] at hw
    have hpv' : G.coord p v = 2 / 3 := hpv
    have hsum : ∑ k, G.coord p k = 1 := p.1.2.2.2
    have hnn : ∀ k, 0 ≤ G.coord p k := p.1.2.2.1
    have hij := hne hC
    by_cases hvi : v = i
    · subst hvi
      have h2 : ∑ k ∈ ({v, j} : Finset (Fin 4)), G.coord p k ≤ 1 :=
        hsum ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hnn k
      rw [Finset.sum_pair hij] at h2
      linarith
    · have h2 : ∑ k ∈ ({v, i} : Finset (Fin 4)), G.coord p k ≤ 1 :=
        hsum ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hnn k
      rw [Finset.sum_pair hvi] at h2
      linarith
  obtain ⟨e, hme⟩ := hmint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (e.open_target.mem_nhds (e.map_source hme))
    ((e.continuousAt_symm (e.map_source hme)).preimage_mem_nhds
      (by rw [e.left_inv hme]; exact (isOpen_lt continuous_const hWc).mem_nhds hWm)))
  let A : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball (e m) r \ {e m}
  have : SimplyConnectedSpace A := Convex.isSimplyConnected_diff_singleton
    (by rw [finrank_euclideanSpace_fin]; norm_num) (convex_ball _ _) Metric.isOpen_ball
    (Metric.mem_ball_self hr)
  have : LocallyPathConnectedSpace A :=
    (Metric.isOpen_ball.sdiff isClosed_singleton).locallyPathConnectedSpace
  have hroot : ∀ z : A, ∃ v : G.EdgeIndex → ℝ, v ≠ 0 ∧
      ∀ a b, P (e.symm z) a b = v a * v b := by
    rintro ⟨z, hz, hzm⟩
    obtain ⟨p, hp⟩ := Quot.exists_rep (e.symm z)
    have hpW : 0 < G.edgeWeightSum C p := by
      have := (hball hz).2
      rwa [mem_preimage, ← hp] at this
    obtain ⟨i, j, hC, hw⟩ := hW hpW
    refine ⟨Real.sqrt 2 • G.edgeVector (p.1.1, i, j) (G.coord p), fun h0 => hzm ?_, fun a b => ?_⟩
    · have hv := (smul_eq_zero.1 h0).resolve_left (by norm_num)
      have hc := eq_middleCoord_of_edgeVector_eq_zero (hne hC) p.1.2.2 hw.ne' hv
      have hpm : Quot.mk G.PointRel p = m := by
        rw [← hmid _ hC]
        refine congrArg _ (piece_ext_coord (nearPoint_fst _ _).symm ?_)
        rw [coord_nearPoint (middleCoord_mem _ _) (hmid23 (hne hC))]
        exact hc
      rw [mem_singleton_iff, ← e.right_inv (hball hz).1, ← hp, hpm]
    · rw [← hp]
      show G.edgeSquare C p a b = _
      rw [hP hC hw, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_mul_mul_comm,
        Real.mul_self_sqrt zero_le_two]
  obtain ⟨ψ, hψc, hψ⟩ := exists_continuous_forall_eq_mul_mul (A := A)
    (P := fun z => P (e.symm z))
    (hPc.comp (continuousOn_iff_continuous_domRestrict.1
      (e.continuousOn_symm.mono fun z hz => (hball hz.1).1))) hroot
  -- small neighbourhoods of the middles lie in the ball
  set N : Set G.GluedSpace := e.source ∩ e ⁻¹' Metric.ball (e m) r
  have hNo : IsOpen N := e.isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨ε, ⟨hε, hε8⟩, hεN⟩ : ∃ ε : ℝ, (0 < ε ∧ ε ≤ 1 / 8) ∧ ∀ x, G.plain.endPair x = C →
      ∀ c ∈ nearMiddle x.2.1 x.2.2 ε, Quot.mk G.PointRel (G.nearPoint x.1 c) ∈ N := by
    have hx : ∀ x, ∀ᶠ ε in 𝓝[>] (0 : ℝ), G.plain.endPair x = C →
        ∀ c ∈ nearMiddle x.2.1 x.2.2 ε, Quot.mk G.PointRel (G.nearPoint x.1 c) ∈ N := by
      intro x
      by_cases hx : G.plain.endPair x = C
      · obtain ⟨t, i, j⟩ := x
        have hij := hne hx
        let f : nearMiddle i j (1 / 8) → G.GluedSpace := fun c =>
          Quot.mk G.PointRel (G.nearPoint t c)
        have hf : Continuous f := by
          have h : Continuous fun c : nearMiddle i j (1 / 8) => (⟨⟨t, c.1, c.2.1⟩,
              fun k _ => le_two_thirds_of_mem_nearMiddle hij le_rfl c.2 k⟩ : G.TruncatedPieces) :=
            ((continuous_sigmaMk (σ := fun _ : G.Tetrahedron => stdSimplex ℝ (Fin 4))).comp
              (continuous_subtype_val.subtype_mk _)).subtype_mk _
          refine (continuous_quot_mk.comp h).congr fun c => ?_
          refine congrArg (Quot.mk G.PointRel) (piece_ext_coord (nearPoint_fst t c.1).symm ?_)
          exact (coord_nearPoint c.2.1 (le_two_thirds_of_mem_nearMiddle hij le_rfl c.2)).symm
        let c₀ : nearMiddle i j (1 / 8) := ⟨middleCoord i j, middleCoord_mem _ _,
          by simp [middleCoord, hij], by simp [middleCoord, hij.symm]⟩
        have h0 : f c₀ ∈ N := by
          rw [show f c₀ = m from hmid (t, i, j) hx]
          exact ⟨hme, Metric.mem_ball_self hr⟩
        obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhds_iff.1
          (hf.continuousAt.preimage_mem_nhds (hNo.mem_nhds h0))
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < min (δ / 3) (1 / 8) by positivity)]
          with ε hε _ c hc
        obtain ⟨hs, hi, hj⟩ := hc
        have hε' := lt_min_iff.1 hε.2
        have hc8 : c ∈ nearMiddle i j (1 / 8) := ⟨hs, hi.trans hε'.2, hj.trans hε'.2⟩
        refine hδN (show (⟨c, hc8⟩ : nearMiddle i j (1 / 8)) ∈ Metric.ball c₀ δ from ?_)
        rw [Metric.mem_ball, Subtype.dist_eq]
        refine (dist_pi_lt_iff hδ).2 fun k => ?_
        rw [Real.dist_eq, abs_lt]
        rw [abs_lt] at hi hj
        show -δ < c k - middleCoord i j k ∧ c k - middleCoord i j k < δ
        rcases eq_or_ne k i with rfl | hki
        · simp only [middleCoord, if_true, if_neg hij, add_zero]
          exact ⟨by linarith, by linarith⟩
        rcases eq_or_ne k j with rfl | hkj
        · simp only [middleCoord, if_true, if_neg hki, zero_add]
          exact ⟨by linarith, by linarith⟩
        have h3 : ∑ l ∈ ({i, j, k} : Finset (Fin 4)), c l ≤ 1 :=
          hs.2 ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun l _ _ => hs.1 l
        rw [Finset.sum_insert (by simp [hij, hki.symm]), Finset.sum_pair hkj.symm] at h3
        simp only [middleCoord, if_neg hki, if_neg hkj, add_zero, sub_zero]
        exact ⟨by linarith [hs.1 k], by linarith⟩
      · exact Filter.Eventually.of_forall fun _ h => absurd h hx
    have h8 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioc 0 (1 / 8) := Ioc_mem_nhdsGT (by norm_num)
    obtain ⟨ε, hε, hεN⟩ := (h8.and (eventually_all.2 hx)).exists
    exact ⟨ε, hε, hεN⟩
  let R : Fin 4 → Fin 4 → Set (Fin 4 → ℝ) := fun i j =>
    nearMiddle i j ε ∩ {c | c i + c j < 1}
  have hR23 : ∀ {i j}, i ≠ j → ∀ c ∈ R i j, G.coord (G.nearPoint t₀ c) = c ∧ ∀ k, c k ≤ 2 / 3 :=
    fun {i j} hij c hc => ⟨coord_nearPoint hc.1.1 (le_two_thirds_of_mem_nearMiddle hij hε8 hc.1),
      le_two_thirds_of_mem_nearMiddle hij hε8 hc.1⟩
  -- the points of the regions are read in the punctured ball
  have hmemA : ∀ {t i j}, G.plain.endPair (t, i, j) = C → ∀ c ∈ R i j,
      e (Quot.mk _ (G.nearPoint t c)) ∈ A ∧
        e.symm (e (Quot.mk _ (G.nearPoint t c))) = Quot.mk _ (G.nearPoint t c) ∧
        ∀ a b, P (Quot.mk _ (G.nearPoint t c)) a b =
          2 * (G.edgeVector (t, i, j) c a * G.edgeVector (t, i, j) c b) := by
    intro t i j hC c hc
    have hij := hne hC
    have hcoord := coord_nearPoint (t := t) hc.1.1 (hR23 hij c hc).2
    have hPeq : ∀ a b, P (Quot.mk _ (G.nearPoint t c)) a b =
        2 * (G.edgeVector (t, i, j) c a * G.edgeVector (t, i, j) c b) := fun a b => by
      show G.edgeSquare C (G.nearPoint t c) a b = _
      rw [hP (p := G.nearPoint t c) (i := i) (j := j) (by rw [nearPoint_fst]; exact hC)
        (by rw [hcoord]; exact edgeWeight_pos_of_mem_nearMiddle hε8 hc.1), nearPoint_fst, hcoord]
    obtain ⟨hs, hb⟩ := hεN (t, i, j) hC c hc.1
    refine ⟨⟨hb, fun heq => ?_⟩, e.left_inv hs, hPeq⟩
    have heq' : Quot.mk _ (G.nearPoint t c) = m := e.injOn hs hme heq
    have hv : G.edgeVector (t, i, j) c = 0 := funext fun a => by
      have := hPeq a a
      rw [heq', hPm] at this
      simpa using this.symm
    have hc2 : c i + c j < 1 := hc.2
    rw [eq_middleCoord_of_edgeVector_eq_zero hij hc.1.1
      (edgeWeight_pos_of_mem_nearMiddle hε8 hc.1).ne' hv] at hc2
    norm_num [middleCoord, hij, hij.symm] at hc2
  -- the reading picked by the square root
  let s : G.Tetrahedron × Fin 4 × Fin 4 → (Fin 4 → ℝ) → ℝ := fun x c =>
    if h : e (Quot.mk _ (G.nearPoint x.1 c)) ∈ A then ∑ a, ψ ⟨_, h⟩ a * G.edgeVector x c a else 0
  have hs0 : ∀ {x : G.Tetrahedron × Fin 4 × Fin 4}, G.plain.endPair x = C →
      ∀ c ∈ R x.2.1 x.2.2, s x c ≠ 0 := by
    rintro ⟨t, i, j⟩ hC c hc h0
    obtain ⟨hA, hinv, hPeq⟩ := hmemA hC c hc
    simp only [s, dif_pos hA] at h0
    have hsq : (∑ a, ψ ⟨_, hA⟩ a * G.edgeVector (t, i, j) c a) ^ 2 =
        2 * (∑ a, G.edgeVector (t, i, j) c a ^ 2) ^ 2 := by
      rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h1 := hψ ⟨_, hA⟩ a b
      simp only [hinv, hPeq] at h1
      rw [mul_mul_mul_comm, ← h1]
      ring
    rw [h0, zero_pow two_ne_zero, eq_comm, mul_eq_zero, or_iff_right two_ne_zero,
      sq_eq_zero_iff, Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _] at hsq
    have hc2 : c i + c j < 1 := hc.2
    rw [eq_middleCoord_of_edgeVector_eq_zero (hne hC) hc.1.1
      (edgeWeight_pos_of_mem_nearMiddle hε8 hc.1).ne'
      (funext fun a => sq_eq_zero_iff.1 (hsq a (Finset.mem_univ a)))] at hc2
    norm_num [middleCoord, hne hC, (hne hC).symm] at hc2
  have hsconst : ∀ {x : G.Tetrahedron × Fin 4 × Fin 4}, G.plain.endPair x = C →
      ∀ c ∈ R x.2.1 x.2.2, 0 < s x c → ∀ d ∈ R x.2.1 x.2.2, 0 < s x d := by
    rintro ⟨t, i, j⟩ hC c hc hpos d hd
    have hij := hne hC
    have hconv : Convex ℝ (R i j) := by
      have hslab : ∀ k, Convex ℝ {c : Fin 4 → ℝ | |c k - 1 / 2| < ε} := fun k =>
        (convex_ball (1 / 2 : ℝ) ε).linear_preimage
          (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k)
      refine ((convex_stdSimplex ℝ (Fin 4)).inter ((hslab i).inter (hslab j))).inter ?_
      exact convex_halfSpace_lt (f := fun c : Fin 4 → ℝ => c i + c j)
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i + LinearMap.proj j).isLinear 1
    have hcont : ContinuousOn (s (t, i, j)) (R i j) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hpiece : Continuous fun c : R i j => (⟨⟨t, c.1, c.2.1.1⟩,
          fun k _ => (hR23 hij c.1 c.2).2 k⟩ : G.TruncatedPieces) :=
        ((continuous_sigmaMk (σ := fun _ : G.Tetrahedron => stdSimplex ℝ (Fin 4))).comp
          (continuous_subtype_val.subtype_mk _)).subtype_mk _
      have hq : Continuous fun c : R i j => Quot.mk G.PointRel (G.nearPoint t c.1) := by
        refine (continuous_quot_mk.comp hpiece).congr fun c => ?_
        refine congrArg (Quot.mk G.PointRel) (piece_ext_coord (nearPoint_fst t c.1).symm ?_)
        exact (coord_nearPoint c.2.1.1 (hR23 hij c.1 c.2).2).symm
      have hz : Continuous fun c : R i j =>
          (⟨e (Quot.mk G.PointRel (G.nearPoint t c.1)), (hmemA hC c.1 c.2).1⟩ : A) :=
        (e.continuousOn.comp_continuous hq fun c => (hεN (t, i, j) hC c.1 c.2.1).1).subtype_mk _
      have hev : ∀ a, Continuous fun c : R i j => G.edgeVector (t, i, j) c.1 a := fun a =>
        (hvc _ a).comp continuous_subtype_val
      convert (continuous_finsetSum Finset.univ fun a _ =>
        (((continuous_apply a).comp (hψc.comp hz)).mul (hev a))) using 1
      funext c
      exact dif_pos (hmemA hC c.1 c.2).1
    by_contra hle
    obtain ⟨z, hz, hz0⟩ := hconv.isPreconnected.intermediate_value hd hc hcont
      ⟨not_lt.1 hle, hpos.le⟩
    exact hs0 hC z hz hz0
  -- a test point on a side
  have hpt : ∀ {i j k a : Fin 4}, i ≠ j → k ≠ i ∧ k ≠ j → a ≠ i ∧ a ≠ j ∧ a ≠ k →
      ∃ c ∈ R i j, c a = 0 := by
    intro i j k a hij hk ha
    have hall : ∀ l, l = i ∨ l = j ∨ l = k ∨ l = a := by
      obtain ⟨hki, hkj⟩ := hk
      obtain ⟨hai, haj, hak⟩ := ha
      revert hij hki hkj hai haj hak
      clear * -
      revert i j k a
      decide
    let c : Fin 4 → ℝ := fun l =>
      if l = i ∨ l = j then 1 / 2 - ε / 4 else if l = k then ε / 2 else 0
    refine ⟨c, ⟨⟨⟨fun l => ?_, ?_⟩, ?_, ?_⟩, ?_⟩, by simp [c, ha.1, ha.2.1, ha.2.2]⟩
    · simp only [c]
      split_ifs <;> linarith
    · have huniv : (Finset.univ : Finset (Fin 4)) = {i, j, k, a} := by
        ext l; simpa using hall l
      rw [huniv, Finset.sum_insert (by simp [hij, hk.1.symm, ha.1.symm]),
        Finset.sum_insert (by simp [hk.2.symm, ha.2.1.symm]), Finset.sum_pair ha.2.2.symm]
      simp [c, hk.1, hk.2, ha.1, ha.2.1, ha.2.2]
      ring
    · simp [c, abs_of_pos (show 0 < ε / 4 by linarith)]
      linarith
    · simp [c, abs_of_pos (show 0 < ε / 4 by linarith)]
      linarith
    · show c i + c j < 1
      simp [c]
      linarith
  let Q : G.Tetrahedron × Fin 4 × Fin 4 → Prop := fun x => ∀ c ∈ R x.2.1 x.2.2, 0 < s x c
  have hQ : ∀ {x : G.Tetrahedron × Fin 4 × Fin 4}, G.plain.endPair x = C →
      ∀ {c}, c ∈ R x.2.1 x.2.2 → (Q x ↔ 0 < s x c) := fun {x} hC {c} hc =>
    ⟨fun h => h c hc, fun h => hsconst hC c hc h⟩
  have hodd : ∀ {t i j}, G.plain.endPair (t, i, j) = C → (Q (t, i, j) ↔ ¬Q (t, j, i)) := by
    intro t i j hC
    have hij := hne hC
    obtain ⟨k, a, hk, ha⟩ : ∃ k a : Fin 4, (k ≠ i ∧ k ≠ j) ∧ (a ≠ i ∧ a ≠ j ∧ a ≠ k) := by
      clear * - hij
      revert i j
      decide
    obtain ⟨c, hc, -⟩ := hpt hij hk ha
    have hc' : c ∈ R j i := ⟨⟨hc.1.1, hc.1.2.2, hc.1.2.1⟩, by
      show c j + c i < 1
      rw [add_comm]; exact hc.2⟩
    rw [hQ hC hc, hQ (hswap hC) hc']
    have hneg : s (t, j, i) c = -s (t, i, j) c := by
      simp only [s, dif_pos (hmemA hC c hc).1, edgeVector_reverse t i j, mul_neg,
        Finset.sum_neg_distrib]
    have := hs0 hC c hc
    rw [hneg, Left.neg_pos_iff, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h this.symm⟩
  have hstep : ∀ x y, G.plain.endPair x = C → G.plain.PairGlued x y → (Q x ↔ Q y) := by
    rintro ⟨t, i, j⟩ y hC ⟨a, hai, haj, rfl⟩
    simp only at hai haj
    have hij := hne hC
    obtain ⟨k, hk, hak⟩ : ∃ k : Fin 4, (k ≠ i ∧ k ≠ j) ∧ a ≠ k := by
      clear * - hij hai haj
      revert hij hai haj
      revert i j a
      decide
    obtain ⟨c, hc, hca⟩ := hpt hij hk ⟨hai, haj, hak⟩
    set σ := G.vertexMap (t, a)
    have hC' : G.plain.endPair ((G.partner (t, a)).1, σ i, σ j) = C :=
      (G.plain.endPair_map hai haj).trans hC
    set c' : Fin 4 → ℝ := c ∘ σ.symm
    have hc' : c' ∈ R (σ i) (σ j) := by
      obtain ⟨⟨⟨hnn, hsum⟩, hi, hj⟩, hlt⟩ := hc
      refine ⟨⟨⟨fun l => hnn _, (Equiv.sum_comp σ.symm c).trans hsum⟩, ?_, ?_⟩, ?_⟩
      · simpa [c'] using hi
      · simpa [c'] using hj
      · simpa [c'] using hlt
    have hσc : ∀ v, c' (σ v) = c v := fun v => by simp [c']
    show Q (t, i, j) ↔ Q ((G.partner (t, a)).1, σ i, σ j)
    rw [hQ hC hc, hQ hC' hc']
    have hglue : Quot.mk G.PointRel (G.nearPoint t c) =
        Quot.mk G.PointRel (G.nearPoint (G.partner (t, a)).1 c') := by
      refine Quot.sound ⟨a, ?_, ?_, fun v => ?_⟩
      · exact (congrFun (coord_nearPoint hc.1.1 (hR23 hij c hc).2) a).trans hca
      · rw [nearPoint_fst, nearPoint_fst]
      · show G.coord (G.nearPoint _ c') (G.vertexMap ((G.nearPoint t c).1.1, a) v) =
          G.coord (G.nearPoint t c) v
        rw [nearPoint_fst, coord_nearPoint hc.1.1 (hR23 hij c hc).2,
          coord_nearPoint hc'.1.1 (hR23 (σ.injective.ne hij) c' hc').2]
        exact hσc v
    have heq : s ((G.partner (t, a)).1, σ i, σ j) c' = s (t, i, j) c := by
      have hev : ∀ x, G.edgeVector ((G.partner (t, a)).1, σ i, σ j) c' x =
          G.edgeVector (t, i, j) c x := edgeVector_map hij hai haj hca hσc
      simp only [s, hglue, hev]
    rw [heq]
  rcases em (Q (t₀, i₀, j₀)) with h | h
  · exact (hodd rfl).1 h (forall_endPair_eq h hstep _ hrev.symm)
  · refine h ((hodd rfl).2 ?_)
    exact fun h' => h ((forall_endPair_eq (Q := fun x => ¬Q x) h
      (fun x y hx hxy => not_congr (hstep x y hx hxy)) _ hrev.symm) h').elim

end Canon.TetrahedralGluing
