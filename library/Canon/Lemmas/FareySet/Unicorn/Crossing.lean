/-
The crossings of two arcs, measured along both.
-/
import Canon.Lemmas.FareySet.Unicorn.Side

/-!
# Unicorn lifts as minimal crossings

A translate `k • b` which crosses `a` has a position `along a b k` on `a` and, carried back, a
position `along' a b k` on `b`. A unicorn lift is a crossing with no other one nearer to both
first ends, so the unicorn lifts form a chain in which the next one is found by minimising.

* `FareySet.Placement.unicorn_iff`, `exists_next`, `IsNext.free`.
* `FareySet.Miss`, `FareySet.Placement.OnPath`.
-/

namespace FareySet

variable {G C : Type*} [Group G] [CircularOrder C] [MulAction G C]

variable (G) in
/-- No translate of `y` crosses `x`: the arcs can be made disjoint. -/
def Miss (x y : C × C) : Prop := ∀ g : G, ¬ Cr x (g • y)

/-- Missing is symmetric. -/
theorem Miss.symm [IsFareyAction G C] {x y : C × C} (h : Miss G x y) : Miss G y x := fun g hg =>
  h g⁻¹ (cr_smul_left_iff.1 hg.symm)

/-- A simple chord misses itself. -/
theorem miss_self [IsFareyAction G C] {a : C × C} (ha : IsSimplePair G s(a.1, a.2)) :
    Miss G a a := not_cr_smul_right ha

/-- Missing depends only on the orbit of the first chord. -/
theorem miss_smul_left [IsFareyAction G C] (h : G) {x y : C × C} :
    Miss G (h • x) y ↔ Miss G x y := by
  refine ⟨fun k g hg => k (h * g) ?_, fun k g hg => k (h⁻¹ * g) ?_⟩
  · rw [mul_smul]
    exact (cr_smul_iff h).2 hg
  · rw [mul_smul]
    exact cr_smul_left_iff.1 hg

/-- Disjointness only depends on the unordered pair. -/
theorem miss_congr {x x' y : C × C} (e : SamePair x x') : Miss G x y ↔ Miss G x' y := by
  simp only [Miss, Cr]
  rw [(e : s(x.1, x.2) = _)]

namespace Placement

variable (P : Placement G C)

/-- The position on `a` of the crossing with the translate of `b`. -/
noncomputable def along (a b : C × C) (k : G) : ℝ := P.pos a (k • b)

/-- The position on `b` of the crossing of `a` with its translate, carried back to `b`. -/
noncomputable def along' (a b : C × C) (k : G) : ℝ := P.pos b (k⁻¹ • a)

/-- The order of two positions on `b` in terms of positions on a translate. -/
theorem along'_lt_iff {a b : C × C} {h k : G} :
    P.along' a b k < P.along' a b h ↔ P.pos (h • b) ((h * k⁻¹) • a) < P.pos (h • b) a := by
  rw [along', along', ← P.pos_lt_pos_smul_iff h]
  simp [smul_smul]

/-- A unicorn lift is a crossing with no other nearer to both first ends. -/
theorem unicorn_iff {a b : C × C} {h : G} : P.Unicorn a b h ↔ Cr a (h • b) ∧
    ∀ k : G, Cr a (k • b) → P.along a b k < P.along a b h →
      ¬ P.along' a b k < P.along' a b h :=
  and_congr_right fun _ => forall_congr' fun _ => by rw [along'_lt_iff]; rfl

/-- The next crossing beyond a unicorn lift: the first one nearer to the end of `b`. -/
def IsNext (a b : C × C) (j p : G) : Prop :=
  Cr a (p • b) ∧ P.along a b j < P.along a b p ∧ P.along' a b p < P.along' a b j ∧
    ∀ k : G, Cr a (k • b) → P.along a b j < P.along a b k → P.along' a b k < P.along' a b j →
      P.along a b p ≤ P.along a b k

variable [IsFareyAction G C] {a b : C × C} {h j p : G}

/-- Either there is a next crossing, or the lift is first from the side of `b`. -/
theorem exists_next (hb : IsSimplePair G s(b.1, b.2)) (hu : P.Unicorn a b j)
    (hfin : {g : G | Cr a (g • b)}.Finite) :
    (∃ p, P.IsNext a b j p) ∨ P.IsFirst b a j⁻¹ := by
  set S := {k : G | Cr a (k • b) ∧ P.along a b j < P.along a b k ∧
    P.along' a b k < P.along' a b j} with hS
  by_cases hne : S.Nonempty
  · obtain ⟨p, hp, hmin⟩ :=
      (hfin.subset fun k hk => hk.1 : S.Finite).exists_minimalFor (P.along a b) S hne
    exact Or.inl ⟨p, hp.1, hp.2.1, hp.2.2, fun k h1 h2 h3 =>
      le_of_not_gt fun hlt => (hmin ⟨h1, h2, h3⟩ hlt.le).not_gt hlt⟩
  · refine Or.inr ⟨cr_smul_left_iff.1 hu.1.symm, fun k hk => ?_⟩
    have hk' : Cr a (k⁻¹ • b) := cr_smul_left_iff.1 hk.symm
    refine le_of_not_gt fun hlt => hne ⟨k⁻¹, hk', ?_⟩
    have hlt' : P.along' a b k⁻¹ < P.along' a b j := by rwa [along', inv_inv]
    refine ⟨lt_of_le_of_ne (not_lt.1 fun hl => (P.unicorn_iff.1 hu).2 _ hk' hl hlt') fun e => ?_,
      hlt'⟩
    exact hlt'.ne (by rw [P.eq_of_pos_eq hb hu.1 hk' e])

variable {P}

/-- The next crossing is a unicorn lift. -/
theorem IsNext.unicorn (hn : P.IsNext a b j p) (hb : IsSimplePair G s(b.1, b.2))
    (hu : P.Unicorn a b j) : P.Unicorn a b p := by
  obtain ⟨hp, h1, h2, hmin⟩ := hn
  refine P.unicorn_iff.2 ⟨hp, fun k hk hlt hlt' => ?_⟩
  rcases lt_trichotomy (P.along a b k) (P.along a b j) with h | h | h
  · exact (P.unicorn_iff.1 hu).2 k hk h (hlt'.trans h2)
  · obtain rfl := P.eq_of_pos_eq hb hk hu.1 h
    exact h2.not_gt hlt'
  · exact (hmin k hk h (hlt'.trans h2)).not_gt hlt

/-- Between two consecutive unicorn lifts there is no crossing near both ends. -/
theorem IsNext.free (hn : P.IsNext a b j p) (hb : IsSimplePair G s(b.1, b.2))
    (hu : P.Unicorn a b j) {k : G} (hk : Cr a (k • b)) (h1 : P.along a b k ≤ P.along a b p)
    (h2 : P.along' a b k < P.along' a b j) : k = p := by
  obtain ⟨hp, g1, g2, hmin⟩ := hn
  rcases lt_trichotomy (P.along a b k) (P.along a b j) with h | h | h
  · exact absurd h2 ((P.unicorn_iff.1 hu).2 k hk h)
  · obtain rfl := P.eq_of_pos_eq hb hk hu.1 h
    exact absurd h2 (lt_irrefl _)
  · exact P.eq_of_pos_eq hb hk hp (le_antisymm h1 (hmin k hk h h2))

/-- The same with the two ends exchanged. -/
theorem IsNext.free' (hn : P.IsNext a b j p) (ha : IsSimplePair G s(a.1, a.2))
    (hb : IsSimplePair G s(b.1, b.2)) (hu : P.Unicorn a b j) {k : G} (hk : Cr a (k • b))
    (h1 : P.along a b k < P.along a b p) (h2 : P.along' a b k ≤ P.along' a b j) : k = j := by
  rcases h2.lt_or_eq with h | h
  · exact absurd (hn.free hb hu hk h1.le h) fun e => h1.ne (by rw [e])
  · exact inv_injective (P.eq_of_pos_eq ha (cr_smul_left_iff.1 hk.symm)
      (cr_smul_left_iff.1 hu.1.symm) h)

variable (P) in
/-- The arc `x` lies on the unicorn path from `a` to `b` for the chosen first ends. -/
def OnPath (a b x : C × C) : Prop :=
  ∃ g : G, SamePair (g • x) a ∨ SamePair (g • x) b ∨
    ∃ h, P.Unicorn a b h ∧ SamePair (g • x) (corner a (h • b))

omit [IsFareyAction G C] in
/-- The first chord is on the path. -/
theorem onPath_left (a b : C × C) : P.OnPath a b a := ⟨1, Or.inl (by simp [SamePair])⟩

omit [IsFareyAction G C] in
/-- The second chord is on the path. -/
theorem onPath_right (a b : C × C) : P.OnPath a b b := ⟨1, Or.inr (Or.inl (by simp [SamePair]))⟩

omit [IsFareyAction G C] in
/-- The arc of a unicorn lift is on the path. -/
theorem Unicorn.onPath (hu : P.Unicorn a b h) : P.OnPath a b (corner a (h • b)) :=
  ⟨1, Or.inr (Or.inr ⟨h, hu, by simp [SamePair]⟩)⟩

omit [CircularOrder C] [IsFareyAction G C] in
/-- The group keeps equality of unordered chords. -/
theorem samePair_smul {x y : C × C} (g : G) (e : SamePair x y) : SamePair (g • x) (g • y) := by
  have := congrArg (Sym2.map (fun c => g • c)) (e : s(x.1, x.2) = _)
  rwa [map_smul_pair, map_smul_pair] at this

/-- The path read backwards. -/
theorem OnPath.symm {x : C × C} (hx : P.OnPath a b x) : P.OnPath b a x := by
  obtain ⟨g, hx | hx | ⟨h, hu, hx⟩⟩ := hx
  · exact ⟨g, Or.inr (Or.inl hx)⟩
  · exact ⟨g, Or.inl hx⟩
  · refine ⟨h⁻¹ * g, Or.inr (Or.inr ⟨h⁻¹, hu.symm, ?_⟩)⟩
    rw [mul_smul]
    refine (samePair_smul h⁻¹ hx).trans ?_
    rw [smul_corner, inv_smul_smul]
    exact Sym2.eq_swap

end Placement

end FareySet
