/-
Closed normal paths of ordered gluings as closed paths in the glued space.
-/
import Canon.Topology.Triangulation.NormalPath
import Canon.Lemmas.Triangulation.OrderedGluingSpace
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval

/-!
# Normal paths in the glued space

The records of passages that `OrderedGluing.IsNormalPath` singles out are those of the closed paths
in the glued space that meet no vertex and no edge and cross every triangle which they meet from one
side to the other. Such a path runs in the star of a vertex, the open cone on its link, exactly when
the record is one of `OrderedGluing.IsLinkCurve`: it can then be drawn to the vertex along the
segments of the tetrahedra.

## Main results

* `Checks.OrderedGluing.isNormalPath_iff_exists_loop`
* `Checks.OrderedGluing.isLinkCurve_iff_exists_coneLoop`
* `Checks.OrderedGluing.exists_isLinkCurve_iff_openStar`
-/

open Set

namespace Checks.OrderedGluing

variable {K : OrderedGluing}

/-- A point inside a triangle is glued only to itself and to a point inside the partner triangle, in
the order of the vertices. -/
theorem eq_or_eq_partner {t t' : Fin K.numTet} {i i' : Fin 4} {x y : stdSimplex ℝ (Fin 4)}
    (hx : ∀ j, x j = 0 ↔ j = i) (hy : ∀ j, y j = 0 ↔ j = i') (h : K.toSpace t x = K.toSpace t' y) :
    ((t', i') = (t, i) ∨ (t', i') = K.partner (t, i)) ∧
      ∀ k, y (i'.succAbove k) = x (i.succAbove k) := by
  have key : ∀ b, Relation.ReflTransGen K.GlueStep (t, x) b → ∃ l, (∀ j, b.2 j = 0 ↔ j = l) ∧
      ((b.1, l) = (t, i) ∨ (b.1, l) = K.partner (t, i)) ∧
        ∀ k, b.2 (l.succAbove k) = x (i.succAbove k) := by
    intro b hb
    induction hb with
    | refl => exact ⟨i, hx, Or.inl rfl, fun _ => rfl⟩
    | @tail b c _ hbc ih =>
      obtain ⟨l, hl, hp, hk⟩ := ih
      obtain ⟨l', h₁, h₂, h₃⟩ := hbc
      obtain rfl : l' = l := (hl l').1 h₁
      have hk' : ∀ k, c.2 ((K.partner (b.1, l')).2.succAbove k) = x (i.succAbove k) :=
        fun k => (h₃ k).trans (hk k)
      refine ⟨(K.partner (b.1, l')).2, fun j => ?_, ?_, hk'⟩
      · have e := stdSimplex.sum_eq_one c.2
        have e' := stdSimplex.sum_eq_one x
        rw [Fin.sum_univ_succAbove _ (K.partner (b.1, l')).2] at e
        rw [Fin.sum_univ_succAbove _ i, (hx i).2 rfl] at e'
        simp only [hk'] at e
        refine ⟨fun hj => by_contra fun hne => ?_, fun hj => by rw [hj]; linarith⟩
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
        exact Fin.succAbove_ne i k ((hx _).1 ((hk' k).symm.trans hj))
      · rw [h₂]
        rcases hp with hp | hp
        · exact Or.inr (congrArg K.partner hp)
        · exact Or.inl (by rw [hp, K.partner_partner])
  obtain ⟨l, hl, hp, hk⟩ := key _ (OrderedGluing.toSpace_eq_toSpace_iff.1 h)
  obtain rfl : l = i' := (hy l).1 ((hl l).2 rfl)
  exact ⟨hp, hk⟩

/-- Arcs of which each ends where the next one begins, in cyclic order, form a closed path. -/
theorem exists_loop {X : Type*} [TopologicalSpace X] {m : ℕ} [NeZero m]
    (q : Fin m → C(unitInterval, X)) (h : ∀ k, q k 1 = q (k + 1) 0) :
    ∃ p : C(AddCircle (m : ℝ), X), ∀ (k : Fin m) (s : unitInterval),
      p ((((k : ℕ) : ℝ) + s : ℝ) : AddCircle (m : ℝ)) = q k s := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
  have : Fact ((0 : ℝ) < m) := ⟨hm⟩
  let f : ℝ → X := fun t => q (Fin.ofNat m ⌊t⌋₊) (projIcc 0 1 zero_le_one (t - ⌊t⌋₊))
  have hf : ∀ k : Fin m, ∀ t ∈ Icc ((k : ℕ) : ℝ) ((k : ℕ) + 1),
      f t = q k (projIcc 0 1 zero_le_one (t - (k : ℕ))) := by
    intro k t ht
    rcases ht.2.lt_or_eq with h' | h'
    · have e : ⌊t⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg _) ht.1)).2 ⟨ht.1, h'⟩
      simp only [f, e]
      congr
      exact Fin.ext (Nat.mod_eq_of_lt k.2)
    · have e : ⌊t⌋₊ = (k : ℕ) + 1 := by
        rw [h']; exact_mod_cast Nat.floor_natCast ((k : ℕ) + 1)
      have e' : Fin.ofNat m ((k : ℕ) + 1) = k + 1 := by
        ext; simp [Fin.val_add]
      have h₁ : projIcc (0 : ℝ) 1 zero_le_one (t - (k : ℕ)) = 1 :=
        Subtype.ext (by rw [h', add_sub_cancel_left]; simp)
      have h₀ : projIcc (0 : ℝ) 1 zero_le_one (t - ((k : ℕ) + 1 : ℕ)) = 0 :=
        Subtype.ext (by rw [h']; simp)
      simp only [f, e, e']
      rw [h₁, h₀, h]
  have hc : ContinuousOn f (Icc 0 (0 + m)) := by
    have hu : Icc (0 : ℝ) (0 + m) ⊆ ⋃ k : Fin m, Icc ((k : ℕ) : ℝ) ((k : ℕ) + 1) := by
      intro t ht
      rw [zero_add] at ht
      rcases ht.2.lt_or_eq with h' | h'
      · exact mem_iUnion.2 ⟨⟨⌊t⌋₊, (Nat.floor_lt ht.1).2 h'⟩, Nat.floor_le ht.1,
          (Nat.lt_floor_add_one t).le⟩
      · have e : ((m - 1 : ℕ) : ℝ) = m - 1 := by
          rw [Nat.cast_sub (NeZero.pos m), Nat.cast_one]
        exact mem_iUnion.2 ⟨⟨m - 1, Nat.sub_lt (NeZero.pos m) one_pos⟩, by
          simp only [e, h', mem_Icc]; constructor <;> linarith⟩
    refine ContinuousOn.mono ?_ hu
    refine (locallyFinite_of_finite _).continuousOn_iUnion (fun _ => isClosed_Icc) fun k => ?_
    refine ContinuousOn.congr (Continuous.continuousOn ?_) (hf k)
    exact (q k).continuous.comp (continuous_projIcc.comp (continuous_id.sub continuous_const))
  have h0 : f 0 = f (0 + m) := by
    simp [f]
  refine ⟨⟨AddCircle.liftIco (m : ℝ) 0 f, AddCircle.liftIco_continuous h0 hc⟩, fun k s => ?_⟩
  have hk : ((k : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast k.2
  have hs : ((k : ℕ) : ℝ) + s ∈ Icc ((k : ℕ) : ℝ) ((k : ℕ) + 1) :=
    ⟨le_add_of_nonneg_right s.2.1, add_le_add_right s.2.2 _⟩
  have e : f ((k : ℕ) + s) = q k s := by
    rw [hf k _ hs, add_sub_cancel_left, projIcc_val]
  show AddCircle.liftIco (m : ℝ) 0 f _ = _
  rw [← e]
  rcases (hs.2.trans hk).lt_or_eq with h' | h'
  · exact AddCircle.liftIco_coe_apply ⟨le_trans (Nat.cast_nonneg _) hs.1, by rwa [zero_add]⟩
  · rw [h', AddCircle.coe_period, ← AddCircle.coe_zero,
      AddCircle.liftIco_coe_apply ⟨le_rfl, by rwa [zero_add]⟩, h0, zero_add]

/-- A passage through a tetrahedron: an arc from a point inside the triangle opposite to `i` through
interior points to a point inside the triangle opposite to `j`. -/
structure IsPassage (i j : Fin 4) (c : C(unitInterval, stdSimplex ℝ (Fin 4))) : Prop where
  /-- It begins inside the triangle opposite to `i`. -/
  start : ∀ l, c 0 l = 0 ↔ l = i
  /-- It ends inside the triangle opposite to `j`. -/
  finish : ∀ l, c 1 l = 0 ↔ l = j
  /-- In between it meets no triangle. -/
  inside : ∀ s, s ≠ 0 → s ≠ 1 → ∀ l, c s l ≠ 0

/-- From any triangle of a tetrahedron to any triangle of it there is a passage between their
centres that stays away from the vertices. -/
theorem exists_isPassage_le (i j : Fin 4) : ∃ c : C(unitInterval, stdSimplex ℝ (Fin 4)),
    IsPassage i j c ∧ (∀ l, c 0 l = if l = i then 0 else 1 / 3) ∧
      (∀ l, c 1 l = if l = j then 0 else 1 / 3) ∧ ∀ s l, c s l ≤ 1 / 3 := by
  let b : Fin 4 → Fin 4 → ℝ := fun i l => if l = i then 0 else 1 / 3
  have hb : ∀ i l, 0 ≤ b i l := fun i l => by simp only [b]; split_ifs <;> norm_num
  have hb' : ∀ i l, b i l ≤ 1 / 3 := fun i l => by simp only [b]; split_ifs <;> norm_num
  have hs : ∀ i, ∑ l, b i l = 1 := fun i => by
    fin_cases i <;> simp [b, Fin.sum_univ_four] <;> norm_num
  refine ⟨⟨fun s => ⟨fun l => (1 - s) ^ 2 * b i l + 2 * s * (1 - s) * (1 / 4) + s ^ 2 * b j l,
    fun l => ?_, ?_⟩, ?_⟩, ?_⟩
  · have h₀ := s.2.1
    have h₁ := sub_nonneg.2 s.2.2
    have := hb i l
    have := hb j l
    positivity
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    simp
    ring
  · exact Continuous.subtype_mk (by fun_prop) _
  rw [and_iff_right_of_imp]
  · refine ⟨fun l => ?_, fun l => ?_, fun s l => ?_⟩
    · show (1 - ((0 : unitInterval) : ℝ)) ^ 2 * b i l + _ + _ = b i l
      simp
    · show _ + _ + ((1 : unitInterval) : ℝ) ^ 2 * b j l = b j l
      simp
    · show (1 - (s : ℝ)) ^ 2 * b i l + 2 * s * (1 - s) * (1 / 4) + s ^ 2 * b j l ≤ 1 / 3
      nlinarith [mul_le_mul_of_nonneg_left (hb' i l) (sq_nonneg (1 - (s : ℝ))),
        mul_le_mul_of_nonneg_left (hb' j l) (sq_nonneg (s : ℝ)),
        mul_nonneg s.2.1 (sub_nonneg.2 s.2.2)]
  · rintro ⟨h₀, h₁, -⟩
    refine ⟨fun l => by rw [h₀]; simp, fun l => by rw [h₁]; simp, fun s h₀ h₁ l => ?_⟩
    have h₀ : 0 < (s : ℝ) := unitInterval.pos_iff_ne_zero.2 h₀
    have h₁ : 0 < 1 - (s : ℝ) := sub_pos.2 (unitInterval.lt_one_iff_ne_one.2 h₁)
    have := hb i l
    have := hb j l
    have : 0 < (1 - s) ^ 2 * b i l + 2 * s * (1 - s) * (1 / 4) + s ^ 2 * b j l := by positivity
    exact this.ne'

/-- From any triangle of a tetrahedron to any triangle of it there is a passage between their
centres. -/
theorem exists_isPassage (i j : Fin 4) : ∃ c : C(unitInterval, stdSimplex ℝ (Fin 4)),
    IsPassage i j c ∧ (∀ l, c 0 l = if l = i then 0 else 1 / 3) ∧
      ∀ l, c 1 l = if l = j then 0 else 1 / 3 :=
  (exists_isPassage_le i j).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

/-- The closed path `p` in the glued space is a normal path with the passages `γ`: it runs through
the tetrahedra of `γ` one after the other, each time from inside the entry triangle to inside the
exit triangle, and comes out on the other side of this triangle. So it meets no vertex and no edge,
and crosses every triangle that it meets. -/
def IsNormalLoop {m : ℕ} [NeZero m] (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4)
    (p : C(AddCircle (m : ℝ), K.Space)) : Prop :=
  ∀ k : Fin m, (∃ c, IsPassage (γ k).2.1 (γ k).2.2 c ∧ ∀ s : unitInterval,
      p ((((k : ℕ) : ℝ) + s : ℝ) : AddCircle (m : ℝ)) = K.toSpace (γ k).1 (c s)) ∧
    ((γ (k + 1)).1, (γ (k + 1)).2.1) ≠ ((γ k).1, (γ k).2.2)

/-- The end of a passage is the beginning of the next one. -/
theorem coe_add_one_eq {m : ℕ} [NeZero m] (k : Fin m) :
    ((((k : ℕ) : ℝ) + (1 : unitInterval) : ℝ) : AddCircle (m : ℝ)) =
      ((((k + 1 : Fin m) : ℕ) : ℝ) + (0 : unitInterval) : ℝ) := by
  rcases (Nat.succ_le_of_lt k.2).lt_or_eq with h | h
  · simp [Fin.val_add, Nat.mod_eq_of_lt h]
  · have : ((k : ℕ) : ℝ) + 1 = m := by exact_mod_cast h
    simp [Fin.val_add, show (k : ℕ) + 1 = m from h, this]

/-- The maps of the tetrahedra into the glued space are continuous. -/
theorem continuous_toSpace (t : Fin K.numTet) : Continuous (K.toSpace t) :=
  continuous_quot_mk.comp (continuous_const.prodMk continuous_id)

/-- **Normal paths.** For at least one passage the condition `OrderedGluing.IsNormalPath` holds
exactly for the passages of the closed normal paths in the glued space. -/
theorem isNormalPath_iff_exists_loop {m : ℕ} [NeZero m]
    (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4) :
    K.IsNormalPath γ ↔ ∃ p : C(AddCircle (m : ℝ), K.Space), IsNormalLoop γ p := by
  constructor
  · intro h
    have h' : ∀ k, K.partner ((γ k).1, (γ k).2.2) = ((γ (k + 1)).1, (γ (k + 1)).2.1) := fun k =>
      finRotate_apply (n := m) k ▸ h k
    choose c hc h₀ h₁ using fun k => exists_isPassage (γ k).2.1 (γ k).2.2
    have hj : ∀ k, K.toSpace (γ k).1 (c k 1) = K.toSpace (γ (k + 1)).1 (c (k + 1) 0) := fun k =>
      Quot.sound ⟨(γ k).2.2, (h₁ k _).trans (if_pos rfl), by rw [h'], fun l => by
        rw [h']
        exact ((h₀ _ _).trans (if_neg (Fin.succAbove_ne _ l))).trans
          ((h₁ _ _).trans (if_neg (Fin.succAbove_ne _ l))).symm⟩
    obtain ⟨p, hp⟩ := exists_loop (fun k => ⟨fun s => K.toSpace (γ k).1 (c k s),
      (continuous_toSpace _).comp (c k).continuous⟩) hj
    exact ⟨p, fun k => ⟨⟨c k, hc k, hp k⟩, fun e => K.partner_ne _ ((h' k).trans e)⟩⟩
  · rintro ⟨p, hp⟩ k
    obtain ⟨⟨c, hc, hpc⟩, hne⟩ := hp k
    obtain ⟨⟨c', hc', hpc'⟩, -⟩ := hp (k + 1)
    rw [finRotate_apply]
    exact ((eq_or_eq_partner hc.finish hc'.start
      (by rw [← hpc, ← hpc', coe_add_one_eq])).1.resolve_left hne).symm

/-- The point at the fraction `s` of the way from `x` to the vertex `a`. -/
def toVertex (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) (s : unitInterval) : stdSimplex ℝ (Fin 4) :=
  ⟨fun l => (1 - s) * x l + s * if l = a then 1 else 0, fun l => add_nonneg
    (mul_nonneg (sub_nonneg.2 s.2.2) (x.2.1 l)) (mul_nonneg s.2.1 (by split_ifs <;> norm_num)), by
    simp [Finset.sum_add_distrib, ← Finset.mul_sum]⟩

/-- The barycentric coordinates of the point at the fraction `s` of the way to the vertex `a`. -/
theorem toVertex_apply (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) (s : unitInterval) (l : Fin 4) :
    toVertex a x s l = (1 - s) * x l + s * if l = a then 1 else 0 :=
  rfl

/-- At the fraction `0` the point is `x`. -/
theorem toVertex_zero (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) : toVertex a x 0 = x :=
  Subtype.ext <| funext fun l => by
    show (1 - ((0 : unitInterval) : ℝ)) * x l + (0 : unitInterval) * _ = x l
    simp

/-- A closed normal path with the passages `γ`, drawn to a vertex: each of its points runs along the
segment of the tetrahedron to the corner `a` of that passage, and the path stays closed all the
time. So the path runs in the open cone on the link of the vertex. -/
def IsConeLoop {m : ℕ} [NeZero m] (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4) (a : Fin m → Fin 4)
    (H : C(AddCircle (m : ℝ), C(unitInterval, K.Space))) : Prop :=
  ∀ k : Fin m, (∃ c, IsPassage (γ k).2.1 (γ k).2.2 c ∧ ∀ u s : unitInterval,
      H ((((k : ℕ) : ℝ) + u : ℝ) : AddCircle (m : ℝ)) s =
        K.toSpace (γ k).1 (toVertex (a k) (c u) s)) ∧
    ((γ (k + 1)).1, (γ (k + 1)).2.1) ≠ ((γ k).1, (γ k).2.2)

/-- An interior point of a tetrahedron is glued to no other point. -/
theorem eq_of_interior {t t' : Fin K.numTet} {x y : stdSimplex ℝ (Fin 4)} (hx : ∀ j, x j ≠ 0)
    (h : K.toSpace t x = K.toSpace t' y) : t' = t ∧ y = x := by
  have key : ∀ b, Relation.ReflTransGen K.GlueStep (t, x) b → b = (t, x) := by
    intro b hb
    induction hb with
    | refl => rfl
    | tail _ hbc ih =>
      obtain ⟨i, hi, -⟩ := ih ▸ hbc
      exact absurd hi (hx i)
  exact Prod.ext_iff.1 (key _ (OrderedGluing.toSpace_eq_toSpace_iff.1 h))

/-- Two points inside triangles on different sides, from which the segments to two corners are glued
together, lie in glued triangles, and the corners are glued as well. -/
theorem exists_corner {t t' : Fin K.numTet} {i j a a' : Fin 4} {x y : stdSimplex ℝ (Fin 4)}
    (hx : ∀ l, x l = 0 ↔ l = j) (hy : ∀ l, y l = 0 ↔ l = i) (hne : (t', i) ≠ (t, j))
    (h : ∀ s, K.toSpace t (toVertex a x s) = K.toSpace t' (toVertex a' y s)) :
    a' ≠ i ∧ ∃ l, a = j.succAbove l ∧ a' = i.succAbove l := by
  have hx0 : ∀ l, 0 ≤ x l := x.2.1
  have hy0 : ∀ l, 0 ≤ y l := y.2.1
  let r : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hr : ∀ (b : Fin 4) (z : stdSimplex ℝ (Fin 4)) (l : Fin 4),
      toVertex b z r l = (z l + if l = b then 1 else 0) / 2 := fun b z l => by
    rw [toVertex_apply]
    show (1 - 1 / 2) * z l + 1 / 2 * _ = _
    ring
  have hlt : ∀ l, l ≠ j → x l < 1 := fun l hl => by
    obtain ⟨n, hnj, hnl⟩ := (by decide : ∀ j l : Fin 4, ∃ n, n ≠ j ∧ n ≠ l) j l
    have hn : 0 < x n := lt_of_le_of_ne (hx0 n) fun e => hnj ((hx n).1 e.symm)
    have h2 : x n + x l ≤ 1 := by
      rw [← stdSimplex.sum_eq_one x, ← Finset.sum_pair hnl]
      exact Finset.sum_le_univ_sum_of_nonneg hx0
    linarith
  have haj : a ≠ j := by
    rintro rfl
    have hX : ∀ l, toVertex a x r l ≠ 0 := fun l e => by
      rw [hr] at e
      have := hx0 l
      by_cases hl : l = a
      · rw [if_pos hl] at e; linarith
      · rw [if_neg hl] at e; exact hl ((hx l).1 (by linarith))
    obtain ⟨ht, e⟩ := eq_of_interior hX (h r)
    have e' := (hr a' y i).symm.trans ((congrArg (fun z : stdSimplex ℝ (Fin 4) => z i) e).trans
      (hr a x i))
    have hia : i ≠ a := fun e => hne (by rw [ht, e])
    rw [(hy i).2 rfl, if_neg hia] at e'
    have := hlt i hia
    have h0 : x i ≠ 0 := fun e => hia ((hx i).1 e)
    split_ifs at e'
    · linarith
    · exact h0 (by linarith)
  have hai : a' ≠ i := by
    rintro rfl
    have hY : ∀ l, toVertex a' y r l ≠ 0 := fun l e => by
      rw [hr] at e
      have := hy0 l
      by_cases hl : l = a'
      · rw [if_pos hl] at e; linarith
      · rw [if_neg hl] at e; exact hl ((hy l).1 (by linarith))
    obtain ⟨ht, e⟩ := eq_of_interior hY (h r).symm
    have e' := (hr a x j).symm.trans ((congrArg (fun z : stdSimplex ℝ (Fin 4) => z j) e).trans
      (hr a' y j))
    have hja : j ≠ a' := fun e => hne (by rw [ht, e])
    rw [(hx j).2 rfl, if_neg haj.symm, if_neg hja] at e'
    exact hja ((hy j).1 (by linarith))
  obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq haj
  have hX : ∀ l, toVertex a x r l = 0 ↔ l = j := fun l => by
    rw [hr, ← hx l]
    have := hx0 l
    refine ⟨fun e => ?_, fun e => ?_⟩
    · split_ifs at e <;> linarith
    · rw [e, if_neg (((hx l).1 e).trans_ne haj.symm), add_zero, zero_div]
  have hY : ∀ l, toVertex a' y r l = 0 ↔ l = i := fun l => by
    rw [hr, ← hy l]
    have := hy0 l
    refine ⟨fun e => ?_, fun e => ?_⟩
    · split_ifs at e <;> linarith
    · rw [e, if_neg (((hy l).1 e).trans_ne hai.symm), add_zero, zero_div]
  have e₀ := (eq_or_eq_partner hx hy (by simpa [toVertex_zero] using h 0)).2 l
  have e₁ := (eq_or_eq_partner hX hY (h r)).2 l
  rw [hr, hr, e₀, if_pos hl] at e₁
  refine ⟨hai, l, hl.symm, ?_⟩
  by_contra hn
  rw [if_neg fun e => hn e.symm] at e₁
  linarith

/-- **Curves in the link of a vertex.** For at least one passage the condition
`OrderedGluing.IsLinkCurve` holds exactly for the passages and corners of the closed normal paths
that can be drawn to a vertex. -/
theorem isLinkCurve_iff_exists_coneLoop {m : ℕ} [NeZero m]
    (γ : Fin m → Fin K.numTet × Fin 4 × Fin 4) (a : Fin m → Fin 4) :
    K.IsLinkCurve γ a ↔
      ∃ H : C(AddCircle (m : ℝ), C(unitInterval, K.Space)), IsConeLoop γ a H := by
  constructor
  · rintro ⟨h, ha⟩
    have h' : ∀ k, K.partner ((γ k).1, (γ k).2.2) = ((γ (k + 1)).1, (γ (k + 1)).2.1) := fun k =>
      finRotate_apply (n := m) k ▸ h k
    choose c hc h₀ h₁ using fun k => exists_isPassage (γ k).2.1 (γ k).2.2
    let q : Fin m → C(unitInterval, C(unitInterval, K.Space)) := fun k => ContinuousMap.curry
      ⟨fun u => K.toSpace (γ k).1 (toVertex (a k) (c k u.1) u.2), (continuous_toSpace _).comp
        (Continuous.subtype_mk (continuous_pi fun l => by
          have : Continuous fun u : unitInterval × unitInterval => (c k u.1) l :=
            (continuous_apply l).comp (continuous_subtype_val.comp
              ((c k).continuous.comp continuous_fst))
          have hs : Continuous fun u : unitInterval × unitInterval => (u.2 : ℝ) :=
            continuous_subtype_val.comp continuous_snd
          exact ((continuous_const.sub hs).mul this).add (hs.mul continuous_const)) _)⟩
    have hj : ∀ k, q k 1 = q (k + 1) 0 := fun k => ContinuousMap.ext fun s => by
      obtain ⟨l, hl, hl'⟩ := (ha k).2
      refine Quot.sound ⟨(γ k).2.2, ?_, by rw [h'], fun n => ?_⟩
      · show (1 - (s : ℝ)) * c k 1 (γ k).2.2 + s * (if (γ k).2.2 = a k then 1 else 0) = 0
        rw [h₁, if_pos rfl, if_neg (hl ▸ Fin.ne_succAbove _ _), mul_zero, mul_zero, add_zero]
      · rw [h']
        show (1 - (s : ℝ)) * c (k + 1) 0 _ + s * (if _ = a (k + 1) then 1 else 0) =
          (1 - (s : ℝ)) * c k 1 _ + s * (if _ = a k then 1 else 0)
        rw [h₀, h₁, if_neg (Fin.succAbove_ne _ n), if_neg (Fin.succAbove_ne _ n), hl, hl']
        simp only [Fin.succAbove_right_inj]
    obtain ⟨H, hH⟩ := exists_loop q hj
    refine ⟨H, fun k => ⟨⟨c k, hc k, fun u s => by rw [hH]; rfl⟩,
      fun e => K.partner_ne _ ((h' k).trans e)⟩⟩
  · rintro ⟨H, hH⟩
    have hn : K.IsNormalPath γ := (isNormalPath_iff_exists_loop γ).2
      ⟨⟨fun θ => H θ 0, (continuous_eval_const 0).comp H.continuous⟩, fun k => by
        obtain ⟨⟨c, hc, hp⟩, hne⟩ := hH k
        exact ⟨⟨c, hc, fun s => (hp s 0).trans (by rw [toVertex_zero])⟩, hne⟩⟩
    have key : ∀ k, a (k + 1) ≠ (γ (k + 1)).2.1 ∧ ∃ l, a k = (γ k).2.2.succAbove l ∧
        a (k + 1) = (γ (k + 1)).2.1.succAbove l := by
      intro k
      obtain ⟨⟨c, hc, hp⟩, hne⟩ := hH k
      obtain ⟨⟨c', hc', hp'⟩, -⟩ := hH (k + 1)
      exact exists_corner hc.finish hc'.start hne fun s => by rw [← hp, ← hp', coe_add_one_eq]
    exact ⟨hn, fun k => ⟨sub_add_cancel k 1 ▸ (key (k - 1)).1, (key k).2⟩⟩

/-- The open star of a vertex `v` of the glued space: the union of the open simplices that have `v`
as a vertex. -/
def openStar (v : K.Space) : Set K.Space :=
  {w | ∃ t x l, K.toSpace t x = w ∧ x l ≠ 0 ∧ K.toSpace t (stdSimplex.vertex l) = v}

/-- Every tetrahedron through a point of the open star has a corner at the vertex, in the face
spanned by the point. -/
theorem toSpace_mem_openStar_iff {v : K.Space} {t : Fin K.numTet} {x : stdSimplex ℝ (Fin 4)} :
    K.toSpace t x ∈ openStar v ↔ ∃ l, x l ≠ 0 ∧ K.toSpace t (stdSimplex.vertex l) = v := by
  refine ⟨?_, fun ⟨l, hl, hv⟩ => ⟨t, x, l, rfl, hl, hv⟩⟩
  rintro ⟨t', y, l, hy, hl, rfl⟩
  obtain ⟨φ, hφ, rfl⟩ := OrderedGluing.toSpace_eq_toSpace_iff_exists_isTransfer.1 hy
  refine ⟨φ l, ?_, ?_⟩
  · rw [stdSimplex.map_apply_of_injOn hφ.strictMonoOn.injOn subset_rfl hl]
    exact hl
  · rw [hφ.toSpace_map (stdSimplex.vertex l) fun m hm => ?_, stdSimplex.map_vertex]
    have : m = l := by
      by_contra h
      exact hm (by simp [h])
    exact this ▸ hl

/-- Every point of a closed path of `m` arcs is on one of them. -/
theorem exists_coe_eq {m : ℕ} [NeZero m] (θ : AddCircle (m : ℝ)) :
    ∃ (k : Fin m) (u : unitInterval), ((((k : ℕ) : ℝ) + u : ℝ) : AddCircle (m : ℝ)) = θ := by
  have : Fact ((0 : ℝ) < m) := ⟨Nat.cast_pos.2 (NeZero.pos m)⟩
  obtain ⟨t, ht, rfl⟩ := (AddCircle.coe_image_Ico_eq (m : ℝ) 0).ge (mem_univ θ)
  rw [zero_add] at ht
  refine ⟨⟨⌊t⌋₊, (Nat.floor_lt ht.1).2 ht.2⟩, ⟨t - ⌊t⌋₊, sub_nonneg.2 (Nat.floor_le ht.1),
    by linarith [Nat.lt_floor_add_one t]⟩, by simp⟩

/-- **The star of a vertex in a simplicial complex.** If the simplices embed, then a closed normal
path runs in the open star of the vertex `v` exactly when its passages have corners at `v` with
which they satisfy `OrderedGluing.IsLinkCurve`. -/
theorem exists_isLinkCurve_iff_openStar
    (hK : ∀ t, Function.Injective fun l => K.toSpace t (stdSimplex.vertex l)) {m : ℕ} [NeZero m]
    {γ : Fin m → Fin K.numTet × Fin 4 × Fin 4} {p : C(AddCircle (m : ℝ), K.Space)}
    (hp : IsNormalLoop γ p) (v : K.Space) :
    (∃ a, K.IsLinkCurve γ a ∧ ∀ k, K.toSpace (γ k).1 (stdSimplex.vertex (a k)) = v) ↔
      ∀ θ, p θ ∈ openStar v := by
  constructor
  · rintro ⟨a, ha, hv⟩ θ
    obtain ⟨k, u, rfl⟩ := exists_coe_eq θ
    obtain ⟨⟨c, hc, hpc⟩, -⟩ := hp k
    obtain ⟨l, hl, -⟩ := (ha.2 k).2
    rw [hpc, toSpace_mem_openStar_iff]
    refine ⟨a k, ?_, hv k⟩
    rcases eq_or_ne u 0 with rfl | h₀
    · exact fun e => (ha.2 k).1 ((hc.start _).1 e)
    rcases eq_or_ne u 1 with rfl | h₁
    · exact fun e => Fin.succAbove_ne _ l (hl.symm.trans ((hc.finish _).1 e))
    · exact hc.inside u h₀ h₁ _
  · intro h
    have key : ∀ k, (∃ b, b ≠ (γ k).2.1 ∧ K.toSpace (γ k).1 (stdSimplex.vertex b) = v) ∧
        ∃ b, b ≠ (γ k).2.2 ∧ K.toSpace (γ k).1 (stdSimplex.vertex b) = v := fun k => by
      obtain ⟨⟨c, hc, hpc⟩, -⟩ := hp k
      obtain ⟨b, hb, hv⟩ := toSpace_mem_openStar_iff.1 (hpc 0 ▸ h _)
      obtain ⟨b', hb', hv'⟩ := toSpace_mem_openStar_iff.1 (hpc 1 ▸ h _)
      exact ⟨⟨b, fun e => hb ((hc.start b).2 e), hv⟩, b', fun e => hb' ((hc.finish b').2 e), hv'⟩
    choose a ha hv using fun k => (key k).1
    have hn := (isNormalPath_iff_exists_loop γ).2 ⟨p, hp⟩
    refine ⟨a, ⟨hn, fun k => ⟨ha k, ?_⟩⟩, hv⟩
    obtain ⟨b, hb, hvb⟩ := (key k).2
    obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hb
    refine ⟨l, hK _ ((hv k).trans hvb.symm), hK _ ((hv _).trans (hvb.symm.trans ?_))⟩
    have e := hn k
    rw [finRotate_apply] at e
    refine Quot.sound ⟨(γ k).2.2, ?_, by rw [e], fun n => ?_⟩
    · simp [Fin.ne_succAbove]
    · rw [e]
      simp [Pi.single_apply]

end Checks.OrderedGluing
