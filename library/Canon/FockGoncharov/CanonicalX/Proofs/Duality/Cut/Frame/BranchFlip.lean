import Canon.FockGoncharov.CanonicalX.Proofs.Duality.Cut.Frame.Nested

/-!
# One flip inside a branch

The flip at the child edge above an inner node of a branch gives a branch with the same leaves,
keeps the other classes and exchanges the class of the node for a new one.

## Main results

* `Branch.classes_flip_left`, `Branch.classes_flip_right`: the classes after the flip.
-/

namespace ConjectureProofs.FGDuality.Cut

open FockGoncharov FockGoncharov.TrivalentRibbonGraph Stable

variable {E : Type*} [DecidableEq E] {Γ : TrivalentRibbonGraph E} {L : List (E × E)}

/-- A vector takes one of the values two and zero on all the edges of a list. -/
def IsTwoOrZero (v : E → ℤ) (l : List E) : Prop :=
  (∀ e ∈ l, v e = 2) ∨ ∀ e ∈ l, v e = 0

omit [DecidableEq E] in
/-- A vector with one of the two values on a list has it on a smaller one. -/
theorem IsTwoOrZero.mono {v : E → ℤ} {l l' : List E} (h : IsTwoOrZero v l) (hl : l' ⊆ l) :
    IsTwoOrZero v l' :=
  h.imp (fun h e he => h e (hl he)) fun h e he => h e (hl he)

/-- A part of a branch vanishes at the edges off the bands that are no stems of the branch. -/
theorem Branch.OnBands.part_apply_eq_zero {t : Branch E} {d : E × Bool} (hb : t.OnBands L)
    (ht : t.Hangs Γ d) {p : (E × Bool) × Branch E} (hp : p ∈ t.parts d) {e : E}
    (he : IsOffBands L e) (hn : e ∉ t.stems) : p.2.vec e = 0 := by
  obtain ⟨-, hb', hsub, -⟩ := Branch.part_spec ht hb hp
  rw [hb'.vec_apply he, List.count_eq_zero_of_not_mem fun h => hn (hsub.subset h)]
  rfl

/-- A flip that keeps a vector. -/
theorem tropAFlip_eq_of_values {e p q r s : E × Bool} (h : ¬ Γ.IsLoop e.1) (hp : Γ.rot e = p)
    (hq : Γ.rot p = q) (hr : Γ.rot (otherEnd e) = r) (hs : Γ.rot r = s) {v : E → ℤ}
    (hv : max (v p.1 + v r.1) (v q.1 + v s.1) = 2 * v e.1) : tropAFlip Γ e.1 v = v := by
  funext k
  by_cases hk : k = e.1
  · subst hk
    rw [tropAFlip_apply_self h hp hq hr hs, hv]
    ring
  · rw [tropAFlip_of_ne Γ e.1 v k hk]

namespace Branch

variable {q x y a b : E × Bool} {A B C tx ty : Branch E}

omit [DecidableEq E] in
/-- A stem of a branch with different edges is counted once. -/
theorem count_cast_eq [DecidableEq E] {t : Branch E} (hn : t.stems.Nodup) (e : E) :
    (e ∈ t.stems → (t.stems.count e : ℤ) = 1) ∧ (e ∉ t.stems → (t.stems.count e : ℤ) = 0) :=
  ⟨fun h => by rw [List.count_eq_one_of_mem hn h]; rfl,
    fun h => by rw [List.count_eq_zero_of_not_mem h]; rfl⟩

/-- The branch after the flip at its first child. -/
theorem hangs_flip_left (ht : (Branch.node x y (.node a b A B) ty).Hangs Γ q)
    (hb : (Branch.node x y (.node a b A B) ty).OnBands L) (hqo : IsOffBands L q.1)
    (hn : (q.1 :: (Branch.node x y (.node a b A B) ty).stems).Nodup) :
    (Branch.node a x A (.node b y B ty)).Hangs (Γ.flip x.1) q ∧ ¬ Γ.IsLoop x.1 ∧
      ∀ z : E × Bool, z.1 ∉ (Branch.node x y (.node a b A B) ty).stems → z ≠ otherEnd q →
        (Γ.flip x.1).rot z = Γ.rot z := by
  obtain ⟨⟨v1, v2, v3⟩, ⟨⟨w1, w2, w3⟩, gA, gB⟩, gy⟩ := ht
  obtain ⟨⟨ox, oy⟩, ⟨⟨oa, ob⟩, bA, bB⟩, bty⟩ := hb
  simp only [stems, List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append,
    List.cons_append, not_or] at hn
  obtain ⟨⟨qx, qy, qa, qb, ⟨qA, qB⟩, qty⟩, ⟨xy, xa, xb, ⟨xA, xB⟩, xty⟩,
    ⟨ya, yb, ⟨yA, yB⟩, yty⟩, ⟨ab, ⟨aA, aB⟩, tya⟩, ⟨⟨bnA, bnB⟩, tyb⟩, -⟩ := hn
  have hx : ¬ Γ.IsLoop x.1 := not_isLoop_of_rot v2 w1 (Ne.symm xy) (Ne.symm xa)
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_vertices_of_rot hx v2 v3 w1 w2
  have away : ∀ z : E × Bool, z.1 ≠ x.1 → z ≠ y → z ≠ otherEnd q → z ≠ a → z ≠ b →
      (Γ.flip x.1).rot z = Γ.rot z := fun z => flip_rot_away v2 v3 w1 w2
  have inside : ∀ {t : Branch E}, t.OnBands L → x.1 ∉ t.stems → y.1 ∉ t.stems → q.1 ∉ t.stems →
      a.1 ∉ t.stems → b.1 ∉ t.stems → ∀ z : E × Bool, z.1 ∈ t.edges →
      (Γ.flip x.1).rot z = Γ.rot z := by
    intro t bt n1 n2 n3 n4 n5 z hz
    have : z.1 ≠ x.1 ∧ z.1 ≠ y.1 ∧ z.1 ≠ q.1 ∧ z.1 ≠ a.1 ∧ z.1 ≠ b.1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> rw [e] at hz <;>
        rcases List.mem_append.1 hz with hz | hz <;>
        first | contradiction | exact bt.not_isOffBands hz ‹_›
    exact away z this.1 (ne_of_fst_ne this.2.1) (ne_of_fst_ne this.2.2.1)
      (ne_of_fst_ne this.2.2.2.1) (ne_of_fst_ne this.2.2.2.2)
  refine ⟨⟨⟨f2, f3, f1⟩, gA.congr ?_ (inside bA xA yA qA aA bnA), ⟨f4, f5, f6⟩,
      gB.congr ?_ (inside bB xB yB qB aB bnB), gy.congr ?_ (inside bty xty yty qty tya tyb)⟩, hx,
      fun z hz hzq => ?_⟩
  · exact away _ (Ne.symm xa) (ne_of_fst_ne (Ne.symm ya)) (ne_of_fst_ne (Ne.symm qa))
      (otherEnd_ne a) (ne_of_fst_ne ab)
  · exact away _ (Ne.symm xb) (ne_of_fst_ne (Ne.symm yb)) (ne_of_fst_ne (Ne.symm qb))
      (ne_of_fst_ne (Ne.symm ab)) (otherEnd_ne b)
  · exact away _ (Ne.symm xy) (otherEnd_ne y) (ne_of_fst_ne (Ne.symm qy)) (ne_of_fst_ne ya)
      (ne_of_fst_ne yb)
  · simp only [stems, List.mem_cons, List.mem_append, not_or] at hz
    exact away z hz.1 (ne_of_fst_ne hz.2.1) hzq (ne_of_fst_ne hz.2.2.1.1)
      (ne_of_fst_ne hz.2.2.1.2.1)

/-- A vector with one value on the five edges around the flip at the first child does not
change. -/
theorem fixed_flip_left (ht : (Branch.node x y (.node a b A B) ty).Hangs Γ q)
    (hx : ¬ Γ.IsLoop x.1) {v : E → ℤ} (hv : IsTwoOrZero v [q.1, x.1, y.1, a.1, b.1]) :
    0 ≤ shear Γ v x.1 ∧ tropAFlip Γ x.1 v = v := by
  obtain ⟨⟨-, v2, v3⟩, ⟨⟨w1, w2, -⟩, -⟩, -⟩ := ht
  have ho : (otherEnd q).1 = q.1 := rfl
  refine ⟨?_, tropAFlip_eq_of_values hx v2 v3 w1 w2 ?_⟩
  · rw [shear_fst, v2, v3, w1, w2, ho]
    rcases hv with hv | hv <;> simp [hv]
  · rw [ho]
    rcases hv with hv | hv <;> simp [hv]

/-- The classes of the branch at the flip of its first child. -/
theorem classes_flip_left (ht : (Branch.node x y (.node a b A B) ty).Hangs Γ q)
    (hb : (Branch.node x y (.node a b A B) ty).OnBands L) (hqo : IsOffBands L q.1)
    (hn : (q.1 :: (Branch.node x y (.node a b A B) ty).stems).Nodup) (hx : ¬ Γ.IsLoop x.1)
    {p : (E × Bool) × Branch E} (hp : p ∈ (Branch.node x y (.node a b A B) ty).parts q) :
    p.2.vec = (Branch.node a b A B).vec ∨
      ((0 ≤ shear Γ p.2.vec x.1 ∧ tropAFlip Γ x.1 p.2.vec = p.2.vec) ∧
        ∃ p' ∈ (Branch.node a x A (.node b y B ty)).parts q, p'.2.vec = p.2.vec) := by
  have ht₀ := ht
  have hb₀ := hb
  obtain ⟨⟨v1, v2, v3⟩, ⟨⟨w1, w2, -⟩, gA, gB⟩, gy⟩ := ht
  obtain ⟨⟨ox, oy⟩, ⟨⟨oa, ob⟩, bA, bB⟩, bty⟩ := hb
  obtain ⟨hqn, hsn⟩ := List.nodup_cons.1 hn
  simp only [stems, List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append,
    List.cons_append, not_or] at hn
  obtain ⟨⟨qx, qy, qa, qb, ⟨qA, qB⟩, qty⟩, ⟨xy, xa, xb, ⟨xA, xB⟩, xty⟩,
    ⟨ya, yb, ⟨yA, yB⟩, yty⟩, ⟨ab, ⟨aA, aB⟩, tya⟩, ⟨⟨bnA, bnB⟩, tyb⟩, -⟩ := hn
  simp only [parts, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | (rfl | h | h) | h
  · right
    have two : ∀ e ∈ [x.1, y.1, a.1, b.1],
        (Branch.node x y (.node a b A B) ty).vec e = 2 := fun e he => by
      have he' : e ∈ (Branch.node x y (.node a b A B) ty).stems := by
        simp [stems] at he ⊢
        tauto
      rw [hb₀.vec_apply (hb₀.isOffBands he'), (count_cast_eq hsn e).1 he']
      rfl
    have zero : (Branch.node x y (.node a b A B) ty).vec q.1 = 0 := by
      rw [hb₀.vec_apply hqo, (count_cast_eq hsn _).2 hqn]
      rfl
    refine ⟨⟨?_, tropAFlip_eq_of_values hx v2 v3 w1 w2 ?_⟩,
      (q, .node a x A (.node b y B ty)), List.mem_cons_self, ?_⟩
    · rw [shear_fst, v2, v3, w1, w2, show (otherEnd q).1 = q.1 from rfl, zero]
      simp [two]
    · rw [show (otherEnd q).1 = q.1 from rfl, zero]
      simp [two]
    · simp only [vec]
      abel
  · exact Or.inl rfl
  all_goals
    refine Or.inr ⟨fixed_flip_left ht₀ hx (Or.inr fun e he => ?_), p, by simp [parts, h], rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  · rcases he with rfl | rfl | rfl | rfl | rfl <;> apply bA.part_apply_eq_zero gA h <;> assumption
  · rcases he with rfl | rfl | rfl | rfl | rfl <;> apply bB.part_apply_eq_zero gB h <;> assumption
  · rcases he with rfl | rfl | rfl | rfl | rfl <;> apply bty.part_apply_eq_zero gy h <;> assumption

/-- The new class at the flip of the first child. -/
theorem new_flip_left (ht : (Branch.node x y (.node a b A B) ty).Hangs Γ q)
    (hb : (Branch.node x y (.node a b A B) ty).OnBands L) (hqo : IsOffBands L q.1)
    (hn : (q.1 :: (Branch.node x y (.node a b A B) ty).stems).Nodup) (hx : ¬ Γ.IsLoop x.1)
    {s₀ : E → ℤ} (hs : s₀ = (Branch.node b y B ty).vec + (2 : ℤ) • Pi.single x.1 1) :
    shear Γ s₀ x.1 = 0 ∧ tropAFlip Γ x.1 s₀ = (Branch.node b y B ty).vec := by
  obtain ⟨⟨-, v2, v3⟩, ⟨⟨w1, w2, -⟩, -⟩, -⟩ := ht
  obtain ⟨⟨ox, oy⟩, ⟨⟨oa, ob⟩, bA, bB⟩, bty⟩ := hb
  simp only [stems, List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append,
    List.cons_append, not_or] at hn
  obtain ⟨⟨qx, qy, qa, qb, ⟨qA, qB⟩, qty⟩, ⟨xy, xa, xb, ⟨xA, xB⟩, xty⟩,
    ⟨ya, yb, ⟨yA, yB⟩, yty⟩, ⟨ab, ⟨aA, aB⟩, tya⟩, ⟨⟨bnA, bnB⟩, tyb⟩, hAB, hty, hdis⟩ := hn
  have hc : (Branch.node b y B ty).OnBands L := ⟨⟨ob, oy⟩, bB, bty⟩
  have hcn : (Branch.node b y B ty).stems.Nodup := by
    simp only [stems, List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append, not_or]
    exact ⟨⟨Ne.symm yb, bnB, tyb⟩, ⟨yB, yty⟩, hAB.2.1, hty,
      fun u hu v hv => hdis u (Or.inr hu) v hv⟩
  have val : ∀ e, IsOffBands L e → (e ∈ (Branch.node b y B ty).stems →
      (Branch.node b y B ty).vec e = 2) ∧ (e ∉ (Branch.node b y B ty).stems →
      (Branch.node b y B ty).vec e = 0) := fun e he => by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [hc.vec_apply he]
    · rw [(count_cast_eq hcn e).1 h]; rfl
    · rw [(count_cast_eq hcn e).2 h]; rfl
  have hy2 := (val y.1 oy).1 (by simp [stems])
  have hb2 := (val b.1 ob).1 (by simp [stems])
  have hq0 := (val q.1 hqo).2 (by simp [stems, qb, qy, qB, qty])
  have ha0 := (val a.1 oa).2 (by simp [stems, ab, Ne.symm ya, aB, tya])
  have hx0 := (val x.1 ox).2 (by simp [stems, xb, xy, xB, xty])
  have ho : (otherEnd q).1 = q.1 := rfl
  subst hs
  refine ⟨?_, funext fun k => ?_⟩
  · rw [shear_fst, v2, v3, w1, w2, ho]
    simp [hy2, hb2, hq0, ha0, qx, Ne.symm xy, Ne.symm xa, Ne.symm xb]
  · by_cases hk : k = x.1
    · subst hk
      rw [tropAFlip_apply_self hx v2 v3 w1 w2, ho]
      simp [hy2, hb2, hq0, ha0, hx0, qx, Ne.symm xy, Ne.symm xa, Ne.symm xb]
    · rw [tropAFlip_of_ne Γ x.1 _ k hk]
      simp [hk]

/-- The branch after the flip at its second child. -/
theorem hangs_flip_right (ht : (Branch.node x y tx (.node a b B C)).Hangs Γ q)
    (hb : (Branch.node x y tx (.node a b B C)).OnBands L)
    (hqo : IsOffBands L q.1)
    (hn : (q.1 :: (Branch.node x y tx (.node a b B C)).stems).Nodup) :
    (Branch.node (otherEnd y) b (.node x a tx B) C).Hangs (Γ.flip y.1) q ∧ ¬ Γ.IsLoop y.1 ∧
      ∀ z : E × Bool, z.1 ∉ (Branch.node x y tx (.node a b B C)).stems → z ≠ otherEnd q →
        (Γ.flip y.1).rot z = Γ.rot z := by
  obtain ⟨⟨v1, v2, v3⟩, gx, ⟨w1, w2, w3⟩, gB, gC⟩ := ht
  obtain ⟨⟨ox, oy⟩, btx, ⟨oa, ob⟩, bB, bC⟩ := hb
  simp only [stems, List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append,
    not_or] at hn
  obtain ⟨⟨qx, qy, qtx, qa, qb, qB, qC⟩, ⟨xy, xtx, xa, xb, xB, xC⟩,
    ⟨ytx, ya, yb, yB, yC⟩, -, ⟨⟨ab, aB, aC⟩, ⟨bnB, bnC⟩, -⟩, hdis⟩ := hn
  have txa : a.1 ∉ tx.stems := fun h => hdis _ h _ (Or.inl rfl) rfl
  have txb : b.1 ∉ tx.stems := fun h => hdis _ h _ (Or.inr (Or.inl rfl)) rfl
  have hy : ¬ Γ.IsLoop y.1 := not_isLoop_of_rot v3 w1 qy (Ne.symm ya)
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := flip_vertices_of_rot hy v3 v1 w1 w2
  have away : ∀ z : E × Bool, z.1 ≠ y.1 → z ≠ otherEnd q → z ≠ x → z ≠ a → z ≠ b →
      (Γ.flip y.1).rot z = Γ.rot z := fun z => flip_rot_away v3 v1 w1 w2
  have inside : ∀ {t : Branch E}, t.OnBands L → x.1 ∉ t.stems → y.1 ∉ t.stems → q.1 ∉ t.stems →
      a.1 ∉ t.stems → b.1 ∉ t.stems → IsOffBands L q.1 → ∀ z : E × Bool, z.1 ∈ t.edges →
      (Γ.flip y.1).rot z = Γ.rot z := by
    intro t bt n1 n2 n3 n4 n5 hqo z hz
    have : z.1 ≠ y.1 ∧ z.1 ≠ q.1 ∧ z.1 ≠ x.1 ∧ z.1 ≠ a.1 ∧ z.1 ≠ b.1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> rw [e] at hz <;>
        rcases List.mem_append.1 hz with hz | hz <;>
        first | contradiction | exact bt.not_isOffBands hz ‹_›
    exact away z this.1 (ne_of_fst_ne this.2.1) (ne_of_fst_ne this.2.2.1)
      (ne_of_fst_ne this.2.2.2.1) (ne_of_fst_ne this.2.2.2.2)
  refine ⟨⟨⟨f6, f4, f5⟩, ⟨⟨by rw [otherEnd_otherEnd_eq]; exact f1, f2,
      by rw [otherEnd_otherEnd_eq]; exact f3⟩, gx.congr ?_ (inside btx xtx ytx qtx txa txb hqo),
      gB.congr ?_ (inside bB xB yB qB aB bnB hqo)⟩,
      gC.congr ?_ (inside bC xC yC qC aC bnC hqo)⟩, hy, fun z hz hzq => ?_⟩
  · exact away _ xy (ne_of_fst_ne (Ne.symm qx)) (otherEnd_ne x) (ne_of_fst_ne xa)
      (ne_of_fst_ne xb)
  · exact away _ (Ne.symm ya) (ne_of_fst_ne (Ne.symm qa)) (ne_of_fst_ne (Ne.symm xa))
      (otherEnd_ne a) (ne_of_fst_ne ab)
  · exact away _ (Ne.symm yb) (ne_of_fst_ne (Ne.symm qb)) (ne_of_fst_ne (Ne.symm xb))
      (ne_of_fst_ne (Ne.symm ab)) (otherEnd_ne b)
  · simp only [stems, List.mem_cons, List.mem_append, not_or] at hz
    exact away z hz.2.1 hzq (ne_of_fst_ne hz.1) (ne_of_fst_ne hz.2.2.2.1)
      (ne_of_fst_ne hz.2.2.2.2.1)

/-- A vector with one value on the five edges around the flip at the second child does not
change. -/
theorem fixed_flip_right (ht : (Branch.node x y tx (.node a b B C)).Hangs Γ q)
    (hy : ¬ Γ.IsLoop y.1) {v : E → ℤ} (hv : IsTwoOrZero v [q.1, x.1, y.1, a.1, b.1]) :
    shear Γ v y.1 ≤ 0 ∧ tropAFlip Γ y.1 v = v := by
  obtain ⟨⟨v1, -, v3⟩, -, ⟨w1, w2, -⟩, -⟩ := ht
  have ho : (otherEnd q).1 = q.1 := rfl
  refine ⟨?_, tropAFlip_eq_of_values hy v3 v1 w1 w2 ?_⟩
  · rw [shear_fst, v3, v1, w1, w2, ho]
    rcases hv with hv | hv <;> simp [hv]
  · rw [ho]
    rcases hv with hv | hv <;> simp [hv]

/-- The classes of the branch at the flip of its second child. -/
theorem classes_flip_right (ht : (Branch.node x y tx (.node a b B C)).Hangs Γ q)
    (hb : (Branch.node x y tx (.node a b B C)).OnBands L) (hqo : IsOffBands L q.1)
    (hn : (q.1 :: (Branch.node x y tx (.node a b B C)).stems).Nodup) (hy : ¬ Γ.IsLoop y.1)
    {p : (E × Bool) × Branch E} (hp : p ∈ (Branch.node x y tx (.node a b B C)).parts q) :
    p.2.vec = (Branch.node a b B C).vec ∨
      ((shear Γ p.2.vec y.1 ≤ 0 ∧ tropAFlip Γ y.1 p.2.vec = p.2.vec) ∧
        ∃ p' ∈ (Branch.node (otherEnd y) b (.node x a tx B) C).parts q, p'.2.vec = p.2.vec) := by
  have ht₀ := ht
  have hb₀ := hb
  obtain ⟨⟨v1, v2, v3⟩, gx, ⟨w1, w2, -⟩, gB, gC⟩ := ht
  obtain ⟨⟨ox, oy⟩, btx, ⟨oa, ob⟩, bB, bC⟩ := hb
  obtain ⟨hqn, hsn⟩ := List.nodup_cons.1 hn
  simp only [stems, List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append,
    not_or] at hn
  obtain ⟨⟨qx, qy, qtx, qa, qb, qB, qC⟩, ⟨xy, xtx, xa, xb, xB, xC⟩,
    ⟨ytx, ya, yb, yB, yC⟩, -, ⟨⟨ab, aB, aC⟩, ⟨bnB, bnC⟩, -⟩, hdis⟩ := hn
  have txa : a.1 ∉ tx.stems := fun h => hdis _ h _ (Or.inl rfl) rfl
  have txb : b.1 ∉ tx.stems := fun h => hdis _ h _ (Or.inr (Or.inl rfl)) rfl
  simp only [parts, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | h | (rfl | h | h)
  · right
    have two : ∀ e ∈ [x.1, y.1, a.1, b.1],
        (Branch.node x y tx (.node a b B C)).vec e = 2 := fun e he => by
      have he' : e ∈ (Branch.node x y tx (.node a b B C)).stems := by
        simp [stems] at he ⊢
        tauto
      rw [hb₀.vec_apply (hb₀.isOffBands he'), (count_cast_eq hsn e).1 he']
      rfl
    have zero : (Branch.node x y tx (.node a b B C)).vec q.1 = 0 := by
      rw [hb₀.vec_apply hqo, (count_cast_eq hsn _).2 hqn]
      rfl
    refine ⟨⟨?_, tropAFlip_eq_of_values hy v3 v1 w1 w2 ?_⟩,
      (q, .node (otherEnd y) b (.node x a tx B) C), List.mem_cons_self, ?_⟩
    · rw [shear_fst, v3, v1, w1, w2, show (otherEnd q).1 = q.1 from rfl, zero]
      simp [two]
    · rw [show (otherEnd q).1 = q.1 from rfl, zero]
      simp [two]
    · simp only [vec, show (otherEnd y).1 = y.1 from rfl]
      abel
  rotate_left
  · exact Or.inl rfl
  all_goals
    refine Or.inr ⟨fixed_flip_right ht₀ hy (Or.inr fun e he => ?_), p, by simp [parts, h], rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  · rcases he with rfl | rfl | rfl | rfl | rfl <;> apply bB.part_apply_eq_zero gB h <;> assumption
  · rcases he with rfl | rfl | rfl | rfl | rfl <;> apply bC.part_apply_eq_zero gC h <;> assumption
  · rcases he with rfl | rfl | rfl | rfl | rfl <;> apply btx.part_apply_eq_zero gx h <;> assumption

/-- The new class at the flip of the second child. -/
theorem new_flip_right (ht : (Branch.node x y tx (.node a b B C)).Hangs Γ q)
    (hb : (Branch.node x y tx (.node a b B C)).OnBands L) (hqo : IsOffBands L q.1)
    (hn : (q.1 :: (Branch.node x y tx (.node a b B C)).stems).Nodup) (hy : ¬ Γ.IsLoop y.1)
    {r₀ : E → ℤ} (hr : r₀ = (Branch.node x a tx B).vec + (2 : ℤ) • Pi.single y.1 1) :
    shear Γ r₀ y.1 = 0 ∧ tropAFlip Γ y.1 r₀ = (Branch.node x a tx B).vec := by
  obtain ⟨⟨v1, -, v3⟩, -, ⟨w1, w2, -⟩, -⟩ := ht
  obtain ⟨⟨ox, oy⟩, btx, ⟨oa, ob⟩, bB, bC⟩ := hb
  simp only [stems, List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append,
    not_or] at hn
  obtain ⟨⟨qx, qy, qtx, qa, qb, qB, qC⟩, ⟨xy, xtx, xa, xb, xB, xC⟩,
    ⟨ytx, ya, yb, yB, yC⟩, htx, ⟨⟨ab, aB, aC⟩, ⟨bnB, bnC⟩, hB, -⟩, hdis⟩ := hn
  have txa : a.1 ∉ tx.stems := fun h => hdis _ h _ (Or.inl rfl) rfl
  have txb : b.1 ∉ tx.stems := fun h => hdis _ h _ (Or.inr (Or.inl rfl)) rfl
  have hc : (Branch.node x a tx B).OnBands L := ⟨⟨ox, oa⟩, btx, bB⟩
  have hcn : (Branch.node x a tx B).stems.Nodup := by
    simp only [stems, List.nodup_cons, List.mem_cons, List.mem_append, List.nodup_append, not_or]
    exact ⟨⟨xa, xtx, xB⟩, ⟨txa, aB⟩, htx, hB,
      fun u hu v hv => hdis u hu v (Or.inr (Or.inr (Or.inl hv)))⟩
  have val : ∀ e, IsOffBands L e → (e ∈ (Branch.node x a tx B).stems →
      (Branch.node x a tx B).vec e = 2) ∧ (e ∉ (Branch.node x a tx B).stems →
      (Branch.node x a tx B).vec e = 0) := fun e he => by
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [hc.vec_apply he]
    · rw [(count_cast_eq hcn e).1 h]; rfl
    · rw [(count_cast_eq hcn e).2 h]; rfl
  have hx2 := (val x.1 ox).1 (by simp [stems])
  have ha2 := (val a.1 oa).1 (by simp [stems])
  have hq0 := (val q.1 hqo).2 (by simp [stems, qx, qa, qtx, qB])
  have hb0 := (val b.1 ob).2 (by simp [stems, Ne.symm xb, Ne.symm ab, txb, bnB])
  have hy0 := (val y.1 oy).2 (by simp [stems, Ne.symm xy, ya, ytx, yB])
  have ho : (otherEnd q).1 = q.1 := rfl
  subst hr
  refine ⟨?_, funext fun k => ?_⟩
  · rw [shear_fst, v3, v1, w1, w2, ho]
    simp [hx2, ha2, hq0, hb0, qy, xy, Ne.symm ya, Ne.symm yb]
  · by_cases hk : k = y.1
    · subst hk
      rw [tropAFlip_apply_self hy v3 v1 w1 w2, ho]
      simp [hx2, ha2, hq0, hb0, hy0, qy, xy, Ne.symm ya, Ne.symm yb]
    · rw [tropAFlip_of_ne Γ y.1 _ k hk]
      simp [hk]

end Branch

end ConjectureProofs.FGDuality.Cut
