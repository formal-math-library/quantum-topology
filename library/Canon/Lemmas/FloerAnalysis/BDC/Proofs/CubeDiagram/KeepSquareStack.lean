import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.KeepSquareMoves

/-!
# A kept square becomes a stack of squares

A square whose two rungs have marked faces beyond them is followed through the algorithm of
Sarkar and Wang. While bad faces of distance two or more remain it is untouched, if the faces
beyond its alpha edges are sheltered: at most one edge away from the marked ones, or bigons and
squares which no chain enters and no finger starts in. Afterwards pushes and slides only cut it
into squares that lie one on another.

## Main definitions

* `Canon.Floer.Heegaard.SquareMap.IsStack`: unmarked squares from one rung to another;
* `Canon.Floer.Heegaard.SquareMap.IsSheltered`: faces which the first moves leave alone;
* `Canon.Floer.Heegaard.SquareMap.IsKeptSquare`: the invariant of the algorithm.

## Main results

* `Canon.Floer.Heegaard.SquareMap.IsPivot.isKeptSquare_push`,
  `Canon.Floer.Heegaard.SquareMap.IsPivot.isKeptSquare_slide`.
-/

open Function

noncomputable section

namespace Canon.Floer.Heegaard.SquareMap

/-- Unmarked squares one on another from the rung at `x` to that at `z`: the alpha edge of `x`
ends at the next rung, on whose other side is the next square. The rungs strictly between start and
end at darts off the set `O`. -/
inductive IsStack (M : SquareMap) (O : Set M.Dart) : M.Dart → M.Dart → Prop
  | single {x : M.Dart} : ¬ M.marked x → M.half x = 2 → IsStack M O x (M.sA x)
  | cons {x z : M.Dart} : ¬ M.marked x → M.half x = 2 → M.sA x ∉ O → M.sB (M.sA x) ∉ O →
      IsStack M O (M.fB (M.sA x)) z → IsStack M O x z

/-- The face of `y` is at most one beta edge away from the marked ones, or is a bigon or square
next across its alpha edges to such faces and, while bad faces of distance above two remain,
across its beta edges to faces of distance at most two. -/
def IsSheltered (M : SquareMap) (y : M.Dart) : Prop :=
  M.dist y ≤ 1 ∨ M.half y ≤ 2 ∧ ∀ z, M.SameFace y z →
    M.dist (M.fA z) ≤ 1 ∧ (M.farthest ≤ 2 ∨ M.dist (M.fB z) ≤ 2)

/-- Squares between the rungs from `x` to `x'` and from `z` to `z'`, both with marked faces
beyond; as long as a bad face has distance two or more a single one, next to sheltered faces. -/
structure IsKeptSquare (M : SquareMap) (O : Set M.Dart) (x x' z z' : M.Dart) : Prop where
  isStack : M.IsStack O x z
  sB_left : M.sB x = x'
  sB_right : M.sB z = z'
  marked_left : M.marked (M.fB x)
  marked_right : M.marked (M.fB z)
  farthest_or_single : M.farthest ≤ 1 ∨ z = M.sA x ∧ ∀ y, M.SameFace x y → M.IsSheltered (M.fA y)

variable {M : SquareMap}

theorem IsStack.trans {O : Set M.Dart} {x y z : M.Dart} (h : M.IsStack O x y) (hy : y ∉ O)
    (hy' : M.sB y ∉ O) (h' : M.IsStack O (M.fB y) z) : M.IsStack O x z := by
  induction h with
  | single h₁ h₂ => exact .cons h₁ h₂ hy hy' h'
  | cons h₁ h₂ h₃ h₄ _ ih => exact .cons h₁ h₂ h₃ h₄ (ih hy hy' h')

theorem IsStack.not_marked_half {O : Set M.Dart} {x z : M.Dart} (h : M.IsStack O x z) :
    (¬ M.marked x ∧ M.half x = 2) ∧ ¬ M.marked z ∧ M.half z = 2 := by
  induction h with
  | single h₁ h₂ => exact ⟨⟨h₁, h₂⟩, by simpa using h₁, by simpa using h₂⟩
  | cons h₁ h₂ _ _ _ ih => exact ⟨⟨h₁, h₂⟩, ih.2⟩

/-- A face of at most four darts whose alpha and beta edge at `x` differ is a square. -/
theorem half_eq_two {x : M.Dart} (h : M.half x ≤ 2) (hne : M.sA x ≠ M.sB x) : M.half x = 2 := by
  by_contra h2
  have h1 : M.half x = 1 := by have := half_pos x; omega
  have e := congrArg M.sB (minimalPeriod_eq_one_iff_isFixedPt.1 h1).eq
  exact hne (by simpa [rot] using e)

theorem dist_ne_zero (hcov : M.IsCovered) {x : M.Dart} (hx : ¬ M.marked x) : M.dist x ≠ 0 :=
  fun h0 => by
    have hr := hcov.reach_dist x
    rw [h0] at hr
    rcases hr.marked_or_cross with ⟨-, hm⟩ | ⟨j, y, hk, -⟩
    exacts [hx hm, Nat.succ_ne_zero j hk.symm]

/-- Beyond the beta edges of a square with marked faces beyond both rungs all is marked. -/
theorem marked_fB_of_square {x y : M.Dart} (hx : M.half x = 2) (h₁ : M.marked (M.fB x))
    (h₂ : M.marked (M.fB (M.sA x))) (hy : M.SameFace x y) : M.marked (M.fB y) := by
  refine (hy.mem_of_closed (T := {y | M.SameFace x y ∧ M.marked (M.fB y)}) ?_ ⟨.refl x, h₁⟩).2
  rintro w ⟨hw, hm⟩
  refine ⟨⟨sameFace_sA_right.2 hw, ?_⟩, sameFace_sB_right.2 hw, by
    rw [← M.sB_fB]; exact (M.marked_sB _).2 hm⟩
  obtain ⟨i, hi, e | e⟩ := sameFace_iff_exists.1 hw <;> rw [hx] at hi <;>
    interval_cases i <;> subst e
  · simpa using h₂
  · rw [iterate_one, rot, ← sA_sB_comm hx, M.sA_sA, ← M.sB_fB]
    exact (M.marked_sB _).2 h₁
  · simpa using h₁
  · rw [iterate_one, rot, M.sA_sA, ← M.sB_fB]
    exact (M.marked_sB _).2 h₂

variable {t : M.Dart} {j N : ℕ} {O : Set M.Dart}

/-- The complexity measures the farthest bad face first. -/
theorem farthest_le_of_complexity_lt {L : SquareMap} (h : L.complexity < M.complexity) :
    L.farthest ≤ M.farthest := by
  rw [complexity, complexity, Prod.Lex.toLex_lt_toLex] at h
  rcases h with h | ⟨h, -⟩
  exacts [h.le, h.le]

/-- A square with marked faces beyond both rungs avoids the pivot and its edge. -/
theorem IsPivot.avoids_square (ht : M.IsPivot t) {x : M.Dart} (hx : M.half x = 2)
    (h₁ : M.marked (M.fB x)) (h₂ : M.marked (M.fB (M.sA x))) {y : M.Dart}
    (hy : M.SameFace x y) : ¬ M.SameFace t y ∧ ¬ ∃ q, betaEnd t q = y := by
  have hnt : ¬ M.SameFace t y := fun hs => by
    have h := ht.isBad.2
    rw [← (hs.trans hy.symm).half_eq, hx] at h
    omega
  refine ⟨hnt, ?_⟩
  rintro ⟨⟨e, k⟩, rfl⟩
  cases k
  · exact hnt (sameFace_betaEnd e false)
  refine ht.isBad.1 ((sameFace_betaEnd e false).marked_iff.2 ?_)
  convert marked_fB_of_square hx h₁ h₂ hy using 1
  cases e <;> simp [betaEnd]

/-- The rungs at the ends of kept squares are not the edge of the pivot. -/
theorem IsPivot.notMem_betaEnd (ht : M.IsPivot t) (hcov : M.IsCovered) {x x' z z' : M.Dart}
    (hk : M.IsKeptSquare O x x' z z') :
    (¬ ∃ q, betaEnd t q = x) ∧ ¬ ∃ q, betaEnd t q = z := by
  obtain ⟨⟨hxu, hx2⟩, hzu, hz2⟩ := hk.isStack.not_marked_half
  by_cases hd : M.dist t ≤ 1
  · have hp : ∀ y, ¬ M.marked y → M.half y = 2 → ¬ ∃ q, betaEnd t q = y :=
      fun y h₁ h₂ ⟨q, hq⟩ => ht.not_isPassable_betaEnd q
        (hq ▸ ⟨h₁, h₂, hd.trans (Nat.one_le_iff_ne_zero.2 (dist_ne_zero hcov h₁))⟩)
    exact ⟨hp x hxu hx2, hp z hzu hz2⟩
  obtain ⟨rfl, -⟩ := hk.farthest_or_single.resolve_left fun hf => hd (ht.farthest_eq ▸ hf)
  exact ⟨(ht.avoids_square hx2 hk.marked_left hk.marked_right (.refl x)).2,
    (ht.avoids_square hx2 hk.marked_left hk.marked_right (sameFace_sA x)).2⟩

section Push

variable (ht : M.IsPivot t) (h : M.IsChain (M.dist t) (M.corner t j) N)
  (ha : M.CanPush t (M.pushEdges t j N))

include ht h ha in
/-- A passable square is kept by a push or cut into three, one on another. -/
theorem IsPivot.isStack_push_square {x : M.Dart} (hp : M.IsPassable (M.dist t) x) :
    (pushed ha).IsStack (Sum.inl '' O) (.inl x) (.inl (M.sA x)) := by
  have hnb : ¬ ∃ q, betaEnd t q = x := fun ⟨q, hq⟩ => ht.not_isPassable_betaEnd q (hq ▸ hp)
  have hB := push_sB_inl ha hnb
  have hle := half_inl_passable_le ht h ha hp
  by_cases hr : ∃ q, alphaEnd (M.pushEdges t j N) q = x
  swap
  · rw [← push_sA_inl ha hr]
    refine .single hp.1 (half_eq_two hle ?_)
    rw [hB, push_sA_inl ha hr]
    exact fun e => sA_ne_sB_of_half hp.2.1.ge (Sum.inl_injective e)
  obtain ⟨⟨i, e, f⟩, rfl⟩ := hr
  have hf : (f = true → i ≠ Fin.last N) ∧ (f = false → i ≠ 0) := by
    have hpass := (sameFace_alphaEnd i e f).isPassable_iff.2 hp
    refine ⟨?_, ?_⟩ <;> rintro rfl rfl
    exacts [h.stop hpass, not_isPassable_corner ht.isBad j hpass]
  have hA := push_sA_alphaEnd ha i e f
  have hend : ∀ b, M.IsPassable (M.dist t) (alphaEnd (M.pushEdges t j N) (i, b, f)) := fun b =>
    ((sameFace_alphaEnd i e f).symm.trans (sameFace_alphaEnd i b f)).isPassable_iff.1 hp
  have hlast : (pushed ha).sA (.inr (i, !e, f, false)) =
      .inl (M.sA (alphaEnd (M.pushEdges t j N) (i, e, f))) := by
    rw [sA_alphaEnd]
    exact push_sA_inr_outer ha i (!e) f
  have hsB : ∀ b k, ∃ i', (pushed ha).sB (.inr (i, b, f, k)) = .inr (i', b, !f, k) := fun b k => by
    cases f
    · cases i using Fin.cases with
      | zero => exact absurd rfl (hf.2 rfl)
      | succ m => exact ⟨_, push_sB_succ ha m b k⟩
    · cases i using Fin.lastCases with
      | last => exact absurd rfl (hf.1 rfl)
      | cast m => exact ⟨_, push_sB_castSucc ha m b k⟩
  have hout : (pushed ha).SameFace (.inr (i, !e, f, false))
      (.inl (alphaEnd (M.pushEdges t j N) (i, !e, f))) :=
    push_sA_inr_outer ha i (!e) f ▸ sameFace_sA _
  refine .cons hp.1 (half_eq_two hle ?_) (hA ▸ fun ⟨_, _, hc⟩ => Sum.inl_ne_inr hc) ?_ ?_
  · rw [hA, hB]
    exact Sum.inr_ne_inl
  · obtain ⟨i', hi'⟩ := hsB e false
    rw [hA, hi']
    exact fun ⟨_, _, hc⟩ => Sum.inl_ne_inr hc
  rw [hA]
  change (pushed ha).IsStack _ (.inr (i, e, f, true)) _
  refine .cons ?_ (half_eq_two (half_strip_le ha i e f ?_) ?_)
    (push_sA_inr_inner ha i e f ▸ fun ⟨_, _, hc⟩ => Sum.inl_ne_inr hc) ?_ ?_
  · cases f
    · exact fun hm => hf.2 rfl hm.1
    · exact id
  · cases f
    exacts [Or.inr (hf.2 rfl), Or.inl rfl]
  · obtain ⟨i', hi'⟩ := hsB e true
    rw [hi', push_sA_inr_inner]
    intro he
    have := congrArg (fun q : Fin (N + 1) × Bool × Bool × Bool => q.2.2.1) (Sum.inr_injective he)
    cases f <;> exact Bool.noConfusion this
  · obtain ⟨i', hi'⟩ := hsB (!e) true
    rw [push_sA_inr_inner, hi']
    exact fun ⟨_, _, hc⟩ => Sum.inl_ne_inr hc
  rw [push_sA_inr_inner]
  change (pushed ha).IsStack _ (.inr (i, !e, f, false)) _
  rw [← hlast]
  refine .single ?_ (half_eq_two ?_ ?_)
  · exact fun hm => (hend !e).1 (hout.marked_iff.1 hm)
  · exact hout.half_eq ▸ half_inl_passable_le ht h ha (hend !e)
  · obtain ⟨i', hi'⟩ := hsB (!e) false
    rw [hi', push_sA_inr_outer]
    exact Sum.inl_ne_inr

include ht h ha in
theorem IsPivot.isStack_push (hcov : M.IsCovered) (hd : M.dist t ≤ 1) {x z : M.Dart}
    (hs : M.IsStack O x z) : (pushed ha).IsStack (Sum.inl '' O) (.inl x) (.inl z) := by
  have hp : ∀ y, ¬ M.marked y → M.half y = 2 → M.IsPassable (M.dist t) y := fun y h₁ h₂ =>
    ⟨h₁, h₂, hd.trans (Nat.one_le_iff_ne_zero.2 (dist_ne_zero hcov h₁))⟩
  induction hs with
  | single h₁ h₂ => exact ht.isStack_push_square h ha (hp _ h₁ h₂)
  | cons h₁ h₂ h₃ h₄ _ ih =>
    refine (ht.isStack_push_square h ha (hp _ h₁ h₂)).trans
      (fun hm => h₃ (Sum.inl_injective.mem_set_image.1 hm)) ?_ ih
    rw [push_sB_inl ha fun ⟨q, hq⟩ => ht.not_isPassable_betaEnd q
      (hq ▸ hp _ ((M.marked_sA _).not.2 h₁) ((half_sA _).trans h₂))]
    exact fun hm => h₄ (Sum.inl_injective.mem_set_image.1 hm)

include h in
/-- The edges crossed by a push are entered from faces no nearer to the marked ones than the
pivot. -/
theorem IsChain.dist_le_pushEdges (i : Fin (N + 1)) :
    M.dist t ≤ M.dist (M.pushEdges t j N i) := by
  rcases chainEdge_cases h i false with ⟨rfl, -⟩ | hp | ⟨-, hf⟩
  · exact (sameFace_corner t j).dist_eq.ge
  · exact hp.2.2
  · exact absurd hf (by simp)

include ht h in
/-- A push from a pivot at distance two or more does not meet a sheltered face of that distance,
neither with its path nor with its foot. -/
theorem IsPivot.notMem_ends_of_isSheltered (hd : ¬ M.dist t ≤ 1) {y z : M.Dart}
    (hy : ¬ M.dist y ≤ 1) (hsh : M.IsSheltered y) (hz : M.SameFace y z) :
    (¬ ∃ q, alphaEnd (M.pushEdges t j N) q = z) ∧ ¬ ∃ q, betaEnd t q = z := by
  obtain ⟨h2, hW⟩ := hsh.resolve_left hy
  have hnt : ¬ M.SameFace t z := fun hs => by
    have := ht.isBad.2
    rw [← (hs.trans hz.symm).half_eq] at this
    omega
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨i, e, f⟩, rfl⟩
    have hf := (sameFace_alphaEnd (a := M.pushEdges t j N) i e f)
    cases f
    · cases i using Fin.cases with
      | zero => exact hnt ((sameFace_corner t j).trans hf)
      | succ m =>
        have hnx : M.pushEdges t j N m.succ = M.next (M.pushEdges t j N m.castSucc) :=
          iterate_succ_apply' M.next m _
        have hs : M.SameFace y (M.fA (M.pushEdges t j N m.castSucc)) :=
          (hz.trans hf.symm).trans (hnx ▸ (sameFace_next _).symm)
        have := (hW _ hs).1
        rw [M.fA_fA] at this
        exact hd ((h.dist_le_pushEdges _).trans this)
    · have hs : M.SameFace (M.pushEdges t j N i)
          (M.fA (alphaEnd (M.pushEdges t j N) (i, e, true))) := by
        rw [show M.fA (alphaEnd (M.pushEdges t j N) (i, e, true)) =
          alphaEnd (M.pushEdges t j N) (i, e, false) by cases e <;> simp [alphaEnd]]
        exact (sameFace_alphaEnd (a := M.pushEdges t j N) i e false :)
      exact hd ((h.dist_le_pushEdges i).trans (hs.dist_eq ▸ (hW _ hz).1))
  · rintro ⟨⟨e, k⟩, rfl⟩
    cases k
    · exact hnt (sameFace_betaEnd e false)
    have hb : M.fB (betaEnd t (e, true)) = betaEnd t (e, false) := by cases e <;> simp [betaEnd]
    have h₁ : M.dist (M.fB (betaEnd t (e, true))) = M.dist t := by
      rw [hb]
      exact (sameFace_betaEnd e false).dist_eq
    have h₂ : M.dist (M.fB t) = M.dist y :=
      (sameFace_betaEnd e true).dist_eq.symm.trans hz.dist_eq
    rcases (hW _ hz).2 with hfar | hbeta
    · have := ht.dist_fB
      rw [ht.farthest_eq] at hfar
      omega
    · have := ht.dist_fB
      omega

include ht h ha in
/-- A push keeps sheltered faces sheltered. -/
theorem IsPivot.isSheltered_push (hcov : M.IsCovered) (hd : ¬ M.dist t ≤ 1)
    (hlt : (pushed ha).complexity < M.complexity) {y : M.Dart} (hsh : M.IsSheltered y) :
    (pushed ha).IsSheltered (.inl y) := by
  have hle : ∀ {w}, M.dist w < M.dist t → (pushed ha).dist (.inl w) ≤ M.dist w := fun hw =>
    dist_inl_le h ha hcov (isOutside_of_dist_lt hw) hw.le
  by_cases hy : M.dist y ≤ 1
  · exact Or.inl ((hle (by omega)).trans hy)
  obtain ⟨h2, hW⟩ := hsh.resolve_left hy
  have hno := fun z (hz : M.SameFace y z) => ht.notMem_ends_of_isSheltered h hd hy hsh hz
  have hT : ∀ w ∈ Sum.inl '' {z | M.SameFace y z},
      (pushed ha).sA w ∈ Sum.inl '' {z | M.SameFace y z} ∧
        (pushed ha).sB w ∈ Sum.inl '' {z | M.SameFace y z} := by
    rintro - ⟨z, hz, rfl⟩
    exact ⟨⟨_, sameFace_sA_right.2 hz, (push_sA_inl ha (hno z hz).1).symm⟩,
      ⟨_, sameFace_sB_right.2 hz, (push_sB_inl ha (hno z hz).2).symm⟩⟩
  have hmem : (.inl y : (pushed ha).Dart) ∈ Sum.inl '' {z | M.SameFace y z} := ⟨y, .refl y, rfl⟩
  refine Or.inr ⟨(half_le_of_closed hT hmem
    ((Set.ncard_image_le (Set.toFinite _)).trans (ncard_face y).le)).trans h2, fun w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hw.mem_of_closed hT hmem
  obtain ⟨h₁, h₂⟩ := hW z hz
  refine ⟨(hle (w := M.fA z) (by omega)).trans h₁, ?_⟩
  by_cases hfar : M.farthest ≤ 2
  · exact Or.inl ((farthest_le_of_complexity_lt hlt).trans hfar)
  · rw [ht.farthest_eq] at hfar
    have h₃ := h₂.resolve_left (by rw [ht.farthest_eq]; exact hfar)
    exact Or.inr ((hle (w := M.fB z) (by omega)).trans h₃)

include ht h ha in
/-- A push of the algorithm keeps the squares. -/
theorem IsPivot.isKeptSquare_push (hcov : M.IsCovered)
    (hlt : (pushed ha).complexity < M.complexity) {x x' z z' : M.Dart}
    (hk : M.IsKeptSquare O x x' z z') :
    (pushed ha).IsKeptSquare (Sum.inl '' O) (.inl x) (.inl x') (.inl z) (.inl z') := by
  obtain ⟨hs, hxB, hzB, hxm, hzm, hcase⟩ := hk
  by_cases hd : M.dist t ≤ 1
  · have hnb : ∀ y, ¬ M.marked y ∧ M.half y = 2 → (pushed ha).sB (.inl y) = .inl (M.sB y) :=
      fun y hy => push_sB_inl ha fun ⟨q, hq⟩ => ht.not_isPassable_betaEnd q
        (hq ▸ ⟨hy.1, hy.2, hd.trans (Nat.one_le_iff_ne_zero.2 (dist_ne_zero hcov hy.1))⟩)
    exact ⟨ht.isStack_push h ha hcov hd hs, by rw [hnb x hs.not_marked_half.1, hxB],
      by rw [hnb z hs.not_marked_half.2, hzB], hxm, hzm,
      Or.inl ((farthest_le_of_complexity_lt hlt).trans (ht.farthest_eq.trans_le hd))⟩
  obtain ⟨rfl, hnear⟩ := hcase.resolve_left fun hf => hd (ht.farthest_eq ▸ hf)
  obtain ⟨hum, h2⟩ := hs.not_marked_half.1
  have hxd : ∀ y, M.SameFace x y → M.dist y ≤ 1 := fun y hy => by
    have := (Reach.marked hxm).cross
    rw [M.fB_fB] at this
    exact hy.dist_eq ▸ this.dist_le
  have havoid := fun y (hy : M.SameFace x y) => (ht.avoids_square h2 hxm hzm hy).2
  have hA : ∀ y, M.SameFace x y → ¬ ∃ q, alphaEnd (M.pushEdges t j N) q = y := by
    rintro - hy ⟨⟨i, e, f⟩, rfl⟩
    have hedge := (h.dist_le_pushEdges i).trans_eq
      (sameFace_alphaEnd (a := M.pushEdges t j N) i e false).dist_eq.symm
    cases f
    · exact hd (hedge.trans (hxd _ hy))
    have hfA : M.fA (alphaEnd (M.pushEdges t j N) (i, e, true)) =
        alphaEnd (M.pushEdges t j N) (i, e, false) := by cases e <;> simp [alphaEnd]
    have hsh := hnear _ hy
    rw [hfA] at hsh
    exact (ht.notMem_ends_of_isSheltered h hd (fun hle => hd (hedge.trans hle)) hsh (.refl _)).1
      ⟨_, rfl⟩
  have hT : ∀ w ∈ Sum.inl '' {y | M.SameFace x y},
      (pushed ha).sA w ∈ Sum.inl '' {y | M.SameFace x y} ∧
        (pushed ha).sB w ∈ Sum.inl '' {y | M.SameFace x y} := by
    rintro - ⟨y, hy, rfl⟩
    exact ⟨⟨_, sameFace_sA_right.2 hy, (push_sA_inl ha (hA y hy)).symm⟩,
      ⟨_, sameFace_sB_right.2 hy, (push_sB_inl ha (havoid y hy)).symm⟩⟩
  have hmem : (.inl x : (pushed ha).Dart) ∈ Sum.inl '' {y | M.SameFace x y} :=
    ⟨x, .refl x, rfl⟩
  have hxz := push_sA_inl ha (hA x (.refl x))
  refine ⟨?_, by rw [push_sB_inl ha (havoid x (.refl x)), hxB],
    by rw [push_sB_inl ha (havoid _ (sameFace_sA x)), hzB], hxm, hzm,
    Or.inr ⟨hxz.symm, fun w hw => ?_⟩⟩
  · rw [← hxz]
    refine .single hum (half_eq_two ?_ ?_)
    · exact (half_le_of_closed hT hmem
        ((Set.ncard_image_le (Set.toFinite _)).trans (ncard_face x).le)).trans h2.le
    · rw [hxz, push_sB_inl ha (havoid x (.refl x))]
      exact fun e => sA_ne_sB_of_half h2.ge (Sum.inl_injective e)
  · obtain ⟨y, hy, rfl⟩ := hw.mem_of_closed hT hmem
    exact ht.isSheltered_push h ha hcov hd hlt (hnear y hy)

end Push

section Slide

variable (ht : M.IsPivot t) (h : M.IsChain (M.dist t) (M.corner t j) N)
  (hret : M.fA (M.next^[N] (M.corner t j)) = M.sA (M.corner t (j + 1)))
  (hs : M.CanSlide t (M.sA (M.corner t j)))

theorem kept_injective : Injective (kept hs) := fun x y e => by
  by_cases hx : x ∈ M.side (M.sA (M.corner t j)) <;>
    by_cases hy : y ∈ M.side (M.sA (M.corner t j)) <;>
    simp only [kept, slideOld, hx, hy, dite_true, dite_false] at e
  exacts [congrArg Subtype.val (congrArg Prod.fst (Sum.inr_injective e)),
    absurd e Sum.inr_ne_inl, absurd e Sum.inl_ne_inr, Sum.inl_injective e]

include ht in
/-- A passable square is kept by a slide or cut by the parallel circle, one piece on another. -/
theorem IsPivot.isStack_slide_square {x : M.Dart} (hp : M.IsPassable (M.dist t) x) :
    (slid hs).IsStack (Sum.inl '' O) (.inl x) (.inl (M.sA x)) := by
  have hp' := (sameFace_sA x).isPassable_iff.1 hp
  have hnt : ∀ {w}, M.IsPassable (M.dist t) w → ¬ M.SameFace t w := fun hw hs' =>
    ht.not_isPassable (hs'.isPassable_iff.2 hw)
  have hnb : ∀ {w}, M.IsPassable (M.dist t) w → ¬ ∃ q, betaEnd t q = w := fun hw ⟨q, hq⟩ =>
    ht.not_isPassable_betaEnd q (hq ▸ hw)
  have hum : ∀ {w}, M.IsPassable (M.dist t) w → ¬ (slid hs).marked (.inl w) := by
    rintro w hw (⟨e | e, -⟩ | e)
    exacts [(ne_sA_corner (hnt hw)).1 e, (ne_sA_corner (hnt hw)).2 e, hw.1 e]
  have hkept : ∀ {w}, M.IsPassable (M.dist t) w →
      ¬ (slid hs).marked (kept hs w) ∧ (slid hs).half (kept hs w) = 2 := fun {w} hw => by
    obtain ⟨h₁, h₂⟩ := ne_sA_corner (j := j) (hnt hw)
    refine ⟨fun hm => hw.1 ((slide_marked_old hs w).1 hm),
      half_eq_two (half_kept_passable_le ht hs hw) ?_⟩
    rw [slid_sA_kept, slid_sB_kept hs (hnb hw) h₁ h₂]
    exact fun e => sA_ne_sB_of_half hw.2.1.ge (kept_injective hs e)
  have hstrip : ∀ {w}, M.IsPassable (M.dist t) w → w ∈ M.side (M.sA (M.corner t j)) →
      (slid hs).half (.inl w) = 2 := fun {w} hw hm => by
    obtain ⟨h₁, h₂⟩ := ne_sA_corner (j := j) (hnt hw)
    refine half_eq_two (half_slide_strip_le hs hm h₁ h₂) ?_
    rw [slide_sA_inl hs hm, slide_sB_inl hs (hnb hw)]
    exact Sum.inr_ne_inl
  have hnew : ∀ w, M.IsPassable (M.dist t) w → ∀ hm : w ∈ M.side (M.sA (M.corner t j)),
      ∀ b, (slid hs).sB (.inr (⟨w, hm⟩, b)) ∉ Sum.inl '' O := fun w hw hm b ⟨_, _, hc⟩ => by
    obtain ⟨h₁, h₂⟩ := ne_sA_corner (j := j) (hnt hw)
    have he : (slid hs).sB (.inr (⟨w, hm⟩, b)) = .inr (⟨M.sB w, (sB_mem_side _).2 hm⟩, b) := by
      simp [slid, slide, slideSB, h₁, h₂]
    exact Sum.inl_ne_inr (hc.trans he)
  -- the piece from the old square to the rung beyond
  have hright : (slid hs).IsStack (Sum.inl '' O) (kept hs x) (.inl (M.sA x)) := by
    by_cases hm : M.sA x ∈ M.side (M.sA (M.corner t j))
    · refine .cons (hkept hp).1 (hkept hp).2 (fun ⟨_, _, hc⟩ => Sum.inl_ne_inr
        (hc.trans ((slid_sA_kept hs x).trans (slideOld_of_mem hm)))) ?_ ?_
      · rw [slid_sA_kept, kept, slideOld_of_mem hm]
        exact hnew _ hp' hm false
      rw [slid_sA_kept, kept, slideOld_of_mem hm]
      change (slid hs).IsStack _ (.inr (⟨M.sA x, hm⟩, true)) _
      have hsA : (slid hs).sA (.inr (⟨M.sA x, hm⟩, true)) = .inl (M.sA x) := rfl
      have hsf : (slid hs).SameFace (.inl (M.sA x)) (.inr (⟨M.sA x, hm⟩, true)) :=
        slide_sA_inl hs hm ▸ sameFace_sA _
      rw [← hsA]
      exact .single (fun hc => hum hp' (hsf.marked_iff.2 hc))
        (hsf.half_eq.trans (hstrip hp' hm))
    · have := slid_sA_kept hs x
      rw [kept, kept, slideOld_of_notMem hm] at this
      rw [← this]
      exact .single (hkept hp).1 (hkept hp).2
  by_cases hm : x ∈ M.side (M.sA (M.corner t j))
  · refine .cons (hum hp) (hstrip hp hm)
      (fun ⟨_, _, hc⟩ => Sum.inl_ne_inr (hc.trans (slide_sA_inl hs hm))) ?_ ?_
    · rw [slide_sA_inl hs hm]
      exact hnew _ hp hm true
    rw [slide_sA_inl hs hm]
    change (slid hs).IsStack _ (.inr (⟨x, hm⟩, false)) _
    rwa [kept, slideOld_of_mem hm] at hright
  · rwa [kept, slideOld_of_notMem hm] at hright

include ht in
theorem IsPivot.isStack_slide (hcov : M.IsCovered) (hd : M.dist t ≤ 1) {x z : M.Dart}
    (hst : M.IsStack O x z) : (slid hs).IsStack (Sum.inl '' O) (.inl x) (.inl z) := by
  have hp : ∀ y, ¬ M.marked y → M.half y = 2 → M.IsPassable (M.dist t) y := fun y h₁ h₂ =>
    ⟨h₁, h₂, hd.trans (Nat.one_le_iff_ne_zero.2 (dist_ne_zero hcov h₁))⟩
  induction hst with
  | single h₁ h₂ => exact ht.isStack_slide_square hs (hp _ h₁ h₂)
  | cons h₁ h₂ h₃ h₄ _ ih =>
    refine (ht.isStack_slide_square hs (hp _ h₁ h₂)).trans
      (fun hm => h₃ (Sum.inl_injective.mem_set_image.1 hm)) ?_ ih
    rw [slide_sB_inl hs fun ⟨q, hq⟩ => ht.not_isPassable_betaEnd q
      (hq ▸ hp _ ((M.marked_sA _).not.2 h₁) ((half_sA _).trans h₂))]
    exact fun hm => h₄ (Sum.inl_injective.mem_set_image.1 hm)

include ht h hret in
/-- No dart of a sheltered face of a pivot at distance two or more, nor of one across an alpha edge
from it, is on the side slid over, nor at the foot of the slide. -/
theorem IsPivot.notMem_side_of_isSheltered (hd : ¬ M.dist t ≤ 1) {y z : M.Dart}
    (hy : ¬ M.dist y ≤ 1) (hsh : M.IsSheltered y) (hz : M.SameFace y z) :
    z ∉ M.side (M.sA (M.corner t j)) ∧ ¬ ∃ q, betaEnd t q = z := by
  obtain ⟨-, hW⟩ := hsh.resolve_left hy
  refine ⟨fun hm => ?_, (ht.notMem_ends_of_isSheltered h hd hy hsh hz).2⟩
  have h₁ := (hW z hz).1
  exact (isOutside_of_dist_lt (t := t) (x := M.fA z) (by omega)).notMem_side h hret
    ((fA_mem_side _).2 hm)

include ht h hret in
/-- A slide keeps sheltered faces sheltered. -/
theorem IsPivot.isSheltered_slide (hcov : M.IsCovered) (hd : ¬ M.dist t ≤ 1)
    (hlt : (slid hs).complexity < M.complexity) {y : M.Dart} (hsh : M.IsSheltered y) :
    (slid hs).IsSheltered (kept hs y) := by
  have hle : ∀ {w}, M.dist w < M.dist t → (slid hs).dist (.inl w) ≤ M.dist w := fun {w} hw => by
    have ho := isOutside_of_dist_lt hw
    have := dist_kept_le h hret hs hcov ho hw.le
    rwa [kept, slideOld_of_notMem (ho.notMem_side h hret)] at this
  by_cases hy : M.dist y ≤ 1
  · rw [kept, slideOld_of_notMem ((isOutside_of_dist_lt (by omega)).notMem_side h hret)]
    exact Or.inl ((hle (by omega)).trans hy)
  obtain ⟨h2, hW⟩ := hsh.resolve_left hy
  have hno := fun z (hz : M.SameFace y z) => ht.notMem_side_of_isSheltered h hret hd hy hsh hz
  have hkeep : ∀ z, M.SameFace y z → kept hs z = .inl z := fun z hz =>
    slideOld_of_notMem (hno z hz).1
  rw [hkeep y (.refl y)]
  have hT : ∀ w ∈ Sum.inl '' {z | M.SameFace y z},
      (slid hs).sA w ∈ Sum.inl '' {z | M.SameFace y z} ∧
        (slid hs).sB w ∈ Sum.inl '' {z | M.SameFace y z} := by
    rintro - ⟨z, hz, rfl⟩
    refine ⟨⟨M.sA z, sameFace_sA_right.2 hz, ?_⟩,
      ⟨_, sameFace_sB_right.2 hz, (slide_sB_inl hs (hno z hz).2).symm⟩⟩
    have := slid_sA_kept hs z
    rw [hkeep z hz, hkeep _ (sameFace_sA_right.2 hz)] at this
    exact this.symm
  have hmem : (.inl y : (slid hs).Dart) ∈ Sum.inl '' {z | M.SameFace y z} := ⟨y, .refl y, rfl⟩
  refine Or.inr ⟨(half_le_of_closed hT hmem
    ((Set.ncard_image_le (Set.toFinite _)).trans (ncard_face y).le)).trans h2, fun w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := hw.mem_of_closed hT hmem
  obtain ⟨h₁, h₂⟩ := hW z hz
  refine ⟨(hle (w := M.fA z) (by omega)).trans h₁, ?_⟩
  by_cases hfar : M.farthest ≤ 2
  · exact Or.inl ((farthest_le_of_complexity_lt hlt).trans hfar)
  · rw [ht.farthest_eq] at hfar
    have h₃ := h₂.resolve_left (by rw [ht.farthest_eq]; exact hfar)
    exact Or.inr ((hle (w := M.fB z) (by omega)).trans h₃)

include ht h hret in
/-- A slide of the algorithm keeps the squares. -/
theorem IsPivot.isKeptSquare_slide (hcov : M.IsCovered)
    (hlt : (slid hs).complexity < M.complexity) {x x' z z' : M.Dart}
    (hk : M.IsKeptSquare O x x' z z') :
    (slid hs).IsKeptSquare (Sum.inl '' O) (.inl x) (.inl x') (.inl z) (.inl z') := by
  obtain ⟨hst, hxB, hzB, hxm, hzm, hcase⟩ := hk
  have hmk : ∀ y, M.marked y → (slid hs).marked (.inl y) := fun y hy => Or.inr hy
  by_cases hd : M.dist t ≤ 1
  · have hnb : ∀ y, ¬ M.marked y ∧ M.half y = 2 → (slid hs).sB (.inl y) = .inl (M.sB y) :=
      fun y hy => slide_sB_inl hs fun ⟨q, hq⟩ => ht.not_isPassable_betaEnd q
        (hq ▸ ⟨hy.1, hy.2, hd.trans (Nat.one_le_iff_ne_zero.2 (dist_ne_zero hcov hy.1))⟩)
    exact ⟨ht.isStack_slide hs hcov hd hst, by rw [hnb x hst.not_marked_half.1, hxB],
      by rw [hnb z hst.not_marked_half.2, hzB], hmk _ hxm, hmk _ hzm,
      Or.inl ((farthest_le_of_complexity_lt hlt).trans (ht.farthest_eq.trans_le hd))⟩
  obtain ⟨rfl, hnear⟩ := hcase.resolve_left fun hf => hd (ht.farthest_eq ▸ hf)
  obtain ⟨hum, h2⟩ := hst.not_marked_half.1
  have hout : ∀ y, M.dist y ≤ 1 → M.IsOutside t y ∧ y ∉ M.side (M.sA (M.corner t j)) := fun y hy =>
    have ho := isOutside_of_dist_lt (t := t) (x := y) (by omega)
    ⟨ho, ho.notMem_side h hret⟩
  have hface : ∀ y, M.SameFace x y → y ∉ M.side (M.sA (M.corner t j)) := fun y hy => by
    have := (Reach.marked hxm).cross
    rw [M.fB_fB] at this
    exact (hout y (hy.dist_eq ▸ this.dist_le)).2
  have havoid := fun y (hy : M.SameFace x y) => ht.avoids_square h2 hxm hzm hy
  have hkeep : ∀ y, M.SameFace x y → kept hs y = .inl y := fun y hy =>
    slideOld_of_notMem (hface y hy)
  have hsA : ∀ y, M.SameFace x y → (slid hs).sA (.inl y) = .inl (M.sA y) := fun y hy => by
    have := slid_sA_kept hs y
    rwa [hkeep y hy, hkeep _ (sameFace_sA_right.2 hy)] at this
  have hsB := fun y hy => slide_sB_inl hs (havoid y hy).2
  have hT : ∀ w ∈ Sum.inl '' {y | M.SameFace x y},
      (slid hs).sA w ∈ Sum.inl '' {y | M.SameFace x y} ∧
        (slid hs).sB w ∈ Sum.inl '' {y | M.SameFace x y} := by
    rintro - ⟨y, hy, rfl⟩
    exact ⟨⟨_, sameFace_sA_right.2 hy, (hsA y hy).symm⟩,
      ⟨_, sameFace_sB_right.2 hy, (hsB y hy).symm⟩⟩
  have hmem : (.inl x : (slid hs).Dart) ∈ Sum.inl '' {y | M.SameFace x y} := ⟨x, .refl x, rfl⟩
  have hxz := hsA x (.refl x)
  refine ⟨?_, by rw [hsB x (.refl x), hxB], by rw [hsB _ (sameFace_sA x), hzB], hmk _ hxm,
    hmk _ hzm, Or.inr ⟨hxz.symm, fun w hw => ?_⟩⟩
  · rw [← hxz]
    refine .single (fun hm => ?_) (half_eq_two ?_ ?_)
    · rw [← hkeep x (.refl x)] at hm
      exact hum ((slide_marked_old hs x).1 hm)
    · exact (half_le_of_closed hT hmem
        ((Set.ncard_image_le (Set.toFinite _)).trans (ncard_face x).le)).trans h2.le
    · rw [hxz, hsB x (.refl x)]
      exact fun e => sA_ne_sB_of_half h2.ge (Sum.inl_injective e)
  · obtain ⟨y, hy, rfl⟩ := hw.mem_of_closed hT hmem
    have := ht.isSheltered_slide h hret hs hcov hd hlt (hnear y hy)
    rwa [kept, slideOld_of_notMem fun hm => hface y hy ((fA_mem_side _).1 hm)] at this

end Slide

end Canon.Floer.Heegaard.SquareMap

end
