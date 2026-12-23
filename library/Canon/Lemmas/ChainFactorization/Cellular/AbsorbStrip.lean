/-
Absorbing thin strips in cells of surfaces.
-/
import Canon.Lemmas.ChainFactorization.Cellular.GlueDegree
import Canon.Lemmas.ChainFactorization.Cellular.RelationSurface
import Canon.Lemmas.ChainFactorization.Cellular.SurfaceSlots
import Canon.Lemmas.ChainFactorization.CellularUnion.Relation

/-!
# Thin strips are absorbed

A thin strip is a disc with two slots, one at an outgoing and one at an incoming open boundary.
When one of the two boundaries has been glued, the disc is absorbed and the other boundary moves
to the far end of the edge, without a sign in either case: in the second case the exchange of the
items and the reversal of the edge give `(-1)^(d (d + 1)) = 1`.

* `ChainFactorization.cellClass_moveRight`, `cellClass_moveLeft`: moving an item.
* `ChainFactorization.cellClass_perm_zero`, `cellClass_unsort`: items of degree zero move freely.
* `ChainFactorization.cellClass_absorb_incoming`, `cellClass_absorb_outgoing`: one strip.
* `ChainFactorization.cellClass_absorb_incomings`, `cellClass_absorb_outgoings`: a list of strips.
-/

universe w u

namespace ChainFactorization

open CellList CellItem

variable {K : Type w} [CommRing K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L} {m : ℤ}

/-- A relation with non-zero coefficient leads from a cell to a cell. -/
theorem cellClass_step {l l' : CellList α β} {c : ℤ} (hl : l.IsNodal ∧ l.degree d = m)
    (h : CellRelation d l c l') (hc : c ≠ 0) :
    (l'.IsNodal ∧ l'.degree d = m) ∧
      cellClass K d m l = (c : K) • cellClass K d m l' :=
  ⟨⟨h.isNodal hl.1 hc, (h.degree_eq hc).trans hl.2⟩, cellClass_eq_of_relation hl h⟩

/-- Moving an item to the right past others multiplies by the Koszul sign. -/
theorem cellClass_moveRight (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)) (mid : CellList α β) : ∀ pre post : CellList α β,
    (pre ++ x :: (mid ++ post)).IsNodal ∧
        (pre ++ x :: (mid ++ post) : CellList α β).degree d = m →
      ((pre ++ mid ++ x :: post).IsNodal ∧
          (pre ++ mid ++ x :: post : CellList α β).degree d = m) ∧
        cellClass K d m (pre ++ x :: (mid ++ post)) =
          (((x.degree d * itemsDegree d mid).negOnePow : ℤ) : K) •
            cellClass K d m (pre ++ mid ++ x :: post) := by
  induction mid with
  | nil => intro pre post h; simpa [itemsDegree] using h
  | cons y mid ih =>
    intro pre post h
    obtain ⟨h₁, e₁⟩ := cellClass_step (K := K) h
      (CellRelation.exchange pre (mid ++ post) x y) (Units.ne_zero _)
    obtain ⟨h₂, e₂⟩ := ih (pre ++ [y]) post (by simpa using h₁)
    refine ⟨by simpa using h₂, ?_⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e₁ e₂ ⊢
    rw [e₁, e₂, smul_smul]
    simp [itemsDegree, mul_add, Int.negOnePow_add]

/-- An item of degree zero moves to the left without a sign. -/
theorem cellClass_moveLeft (x : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen)) (hx : x.degree d = 0) (mid : CellList α β) : ∀ pre post : CellList α β,
    (pre ++ mid ++ x :: post).IsNodal ∧ (pre ++ mid ++ x :: post : CellList α β).degree d = m →
      ((pre ++ x :: (mid ++ post)).IsNodal ∧
          (pre ++ x :: (mid ++ post) : CellList α β).degree d = m) ∧
        cellClass K d m (pre ++ mid ++ x :: post) =
          cellClass K d m (pre ++ x :: (mid ++ post)) := by
  induction mid with
  | nil => intro pre post h; simpa using h
  | cons y mid ih =>
    intro pre post h
    obtain ⟨h₁, e₁⟩ := ih (pre ++ [y]) post (by simpa using h)
    obtain ⟨h₂, e₂⟩ := cellClass_step (K := K) (by simpa using h₁)
      (CellRelation.exchange pre (mid ++ post) y x) (Units.ne_zero _)
    refine ⟨by simpa using h₂, ?_⟩
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e₁ e₂ ⊢
    rw [e₁, e₂, hx, mul_zero, Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]

/-- Items of degree zero permute without a sign. -/
theorem cellClass_perm_zero {Z Z' : CellList α β} (p : Z.Perm Z') (hZ : ∀ x ∈ Z, x.degree d = 0) :
    ∀ pre post : CellList α β,
      (pre ++ Z ++ post).IsNodal ∧ (pre ++ Z ++ post).degree d = m →
        ((pre ++ Z' ++ post).IsNodal ∧ (pre ++ Z' ++ post).degree d = m) ∧
          cellClass K d m (pre ++ Z ++ post) = cellClass K d m (pre ++ Z' ++ post) := by
  induction p with
  | nil => intro pre post h; exact ⟨h, rfl⟩
  | cons x _ ih =>
    intro pre post h
    have := ih (fun y hy => hZ y (List.mem_cons_of_mem _ hy)) (pre ++ [x]) post (by simpa using h)
    simpa using this
  | swap x y Z =>
    intro pre post h
    obtain ⟨h₁, e₁⟩ := cellClass_step (K := K) (by simpa using h)
      (CellRelation.exchange pre (Z ++ post) y x) (Units.ne_zero _)
    refine ⟨by simpa using h₁, ?_⟩
    simp only [List.append_assoc, List.cons_append] at e₁ ⊢
    rw [e₁, hZ y List.mem_cons_self, zero_mul, Int.negOnePow_zero, Units.val_one, Int.cast_one,
      one_smul]
  | trans p _ ih₁ ih₂ =>
    intro pre post h
    obtain ⟨h₁, e₁⟩ := ih₁ hZ pre post h
    obtain ⟨h₂, e₂⟩ := ih₂ (fun y hy => hZ y (p.mem_iff.2 hy)) pre post h₁
    exact ⟨h₂, e₁.trans e₂⟩

/-- Items of degree zero that stand behind all others go back to their places without a sign. -/
theorem cellClass_unsort (p : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
      (Fin β.numOpen) → Bool) (l : CellList α β) (hl : ∀ x ∈ l, p x = true → x.degree d = 0) :
    ∀ pre : CellList α β,
      (pre ++ (l.filter fun x => !p x) ++ l.filter p).IsNodal ∧
          (pre ++ (l.filter fun x => !p x) ++ l.filter p).degree d = m →
        ((pre ++ l).IsNodal ∧ (pre ++ l).degree d = m) ∧
          cellClass K d m (pre ++ (l.filter fun x => !p x) ++ l.filter p) =
            cellClass K d m (pre ++ l) := by
  induction l with
  | nil => intro pre h; simpa using h
  | cons x l ih =>
    intro pre h
    have ih' := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (pre ++ [x])
    cases hp : p x with
    | false =>
      simp only [List.filter_cons, hp, Bool.not_false, if_true, List.append_assoc,
        List.cons_append, List.nil_append, Bool.false_eq_true, if_false] at h ih' ⊢
      exact ih' h
    | true =>
      simp only [List.filter_cons, hp, Bool.not_true, if_true, Bool.false_eq_true,
        if_false] at h ⊢
      obtain ⟨h₁, e₁⟩ := cellClass_moveLeft (K := K) x (hl x List.mem_cons_self hp)
        (l.filter fun x => !p x) pre (l.filter p) h
      simp only [List.append_assoc, List.cons_append, List.nil_append] at h₁ e₁ ih' ⊢
      obtain ⟨h₂, e₂⟩ := ih' h₁
      exact ⟨h₂, e₁.trans e₂⟩

/-- Moving the ends of the items that do not meet a slot changes nothing. -/
theorem map_mapEnds_eq_self {W CI OI OO : Type} (l : List (CellItem L W CI OI OO)) {b y : ℕ}
    (h : ∀ x ∈ l, b ∉ x.ends) :
    l.map (mapEnds fun v => if v = b then y else v) = l := by
  refine (List.map_congr_left fun x hx => ?_).trans (List.map_id l)
  have := h x hx
  cases x <;> simp_all [mapEnds, ends, eq_comm]

/-- A strip that meets a glued slot `y` with its outgoing end is absorbed: its incoming boundary
moves to `y`. -/
theorem cellClass_absorb_incoming (pre post : CellList α β) (a b y : ℕ) (la lb : Option L)
    (i : Fin α.numOpen)
    (h : (pre ++ disc [(a, la), (b, lb)] :: edge y b :: openIn i a :: post).IsNodal ∧
      (pre ++ disc [(a, la), (b, lb)] :: edge y b :: openIn i a :: post :
        CellList α β).degree d = m) :
    ((pre ++ openIn i y :: post).IsNodal ∧
        (pre ++ openIn i y :: post : CellList α β).degree d = m) ∧
      cellClass K d m (pre ++ disc [(a, la), (b, lb)] :: edge y b :: openIn i a :: post) =
        cellClass K d m (pre ++ openIn i y :: post) := by
  have hn := h.1.nodup_ends
  simp only [List.map_append, List.map_cons, ends, List.flatten_append, List.flatten_cons,
    List.nil_append, List.cons_append, List.nodup_append, List.nodup_cons, List.mem_cons,
    List.mem_flatten, List.mem_map] at hn
  obtain ⟨-, ⟨hy, hb, ha⟩, hpre⟩ := hn
  obtain ⟨h₁, e₁⟩ := cellClass_step (K := K) h
    (CellRelation.rotate pre (edge y b :: openIn i a :: post) (a, la) [(b, lb)])
    (Units.ne_zero _)
  obtain ⟨h₂, e₂⟩ := cellClass_step (K := K) (by simpa using h₁)
    (CellRelation.absorbBivalent pre (openIn i a :: post) b a y lb la
      fun e => hy (Or.inr (Or.inl e))) one_ne_zero
  have key : (pre ++ openIn i a :: post).map (mapEnds fun v => if v = a then y else v) =
      pre ++ openIn i y :: post := by
    rw [List.map_append, List.map_cons, map_mapEnds_eq_self, map_mapEnds_eq_self]
    · simp [mapEnds]
    · exact fun x hx hax => ha.1 ⟨x.ends, ⟨x, hx, rfl⟩, hax⟩
    · exact fun x hx hax => hpre a ⟨x.ends, ⟨x, hx, rfl⟩, hax⟩ a (by simp) rfl
  rw [key] at h₂ e₂
  refine ⟨h₂, ?_⟩
  rw [e₁, show ([(b, lb)] ++ [(a, la)] : List (ℕ × Option L)) = [(b, lb), (a, la)] from rfl,
    e₂, smul_smul]
  simp [rotationSign]

/-- A strip that meets a glued slot with its incoming end is absorbed: its outgoing boundary
moves to the far end of the edge. -/
theorem cellClass_absorb_outgoing (pre mid post : CellList α β) (a b c : ℕ) (la lb : Option L)
    (o : Fin β.numOpen)
    (h : (pre ++ disc [(a, la), (b, lb)] :: openOut o b :: (mid ++ edge a c :: post)).IsNodal ∧
      (pre ++ disc [(a, la), (b, lb)] :: openOut o b :: (mid ++ edge a c :: post) :
        CellList α β).degree d = m) :
    ((pre ++ mid ++ openOut o c :: post).IsNodal ∧
        (pre ++ mid ++ openOut o c :: post : CellList α β).degree d = m) ∧
      cellClass K d m (pre ++ disc [(a, la), (b, lb)] :: openOut o b :: (mid ++ edge a c :: post)) =
        cellClass K d m (pre ++ mid ++ openOut o c :: post) := by
  obtain ⟨h₁, e₁⟩ := cellClass_moveRight (K := K) (openOut o b) (mid ++ [edge a c])
    (pre ++ [disc [(a, la), (b, lb)]]) post (by simpa using h)
  obtain ⟨h₂, e₂⟩ := cellClass_moveRight (K := K) (disc [(a, la), (b, lb)]) mid pre
    (edge a c :: openOut o b :: post) (by simpa using h₁)
  obtain ⟨h₃, e₃⟩ := cellClass_step (K := K) (by simpa using h₂)
    (CellRelation.reverse (pre ++ mid ++ [disc [(a, la), (b, lb)]]) (openOut o b :: post) a c)
    (Units.ne_zero _)
  have hn := h₃.1.nodup_ends
  simp only [List.map_append, List.map_cons, ends, List.flatten_append, List.flatten_cons,
    List.map_nil, List.flatten_nil, List.nil_append, List.append_nil, List.cons_append,
    List.nodup_append, List.nodup_cons, List.mem_cons, List.mem_flatten, List.mem_map,
    List.mem_append] at hn
  obtain ⟨-, ⟨hc, ha, hb⟩, hpre⟩ := hn
  obtain ⟨h₄, e₄⟩ := cellClass_step (K := K) (by simpa using h₃)
    (CellRelation.absorbBivalent (pre ++ mid) (openOut o b :: post) a b c la lb
      fun e => hc (Or.inr (Or.inl e))) one_ne_zero
  have key : (pre ++ mid ++ openOut o b :: post).map (mapEnds fun v => if v = b then c else v) =
      pre ++ mid ++ openOut o c :: post := by
    rw [List.map_append, List.map_cons, map_mapEnds_eq_self, map_mapEnds_eq_self]
    · simp [mapEnds]
    · exact fun x hx hax => hb.1 ⟨x.ends, ⟨x, hx, rfl⟩, hax⟩
    · refine fun x hx hax => hpre b ?_ b (by simp) rfl
      exact (List.mem_append.1 hx).imp (fun hx => ⟨x.ends, ⟨x, hx, rfl⟩, hax⟩)
        (fun hx => ⟨x.ends, ⟨x, hx, rfl⟩, hax⟩)
  rw [key] at h₄ e₄
  refine ⟨h₄, ?_⟩
  simp only [List.append_assoc, List.cons_append, List.nil_append] at e₁ e₂ e₃ e₄ ⊢
  rw [e₁, e₂, e₃, e₄, smul_smul, smul_smul, Int.cast_one, one_smul]
  have hs : ((openOut o b : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
        (Fin β.numOpen)).degree d * itemsDegree d (mid ++ [edge a c]) +
      (disc [(a, la), (b, lb)] : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen)
        (Fin β.numOpen)).degree d * itemsDegree d mid + d).negOnePow = 1 := by
    refine Int.negOnePow_even _ ?_
    have hd : Even (d * d + d) := by
      simpa [mul_add] using Int.even_mul_succ_self d
    convert hd using 1
    simp [itemsDegree, CellItem.degree, cellDim, detCount]
    ring
  rw [← Int.cast_mul, ← Int.cast_mul, ← Units.val_mul, ← Units.val_mul, ← Int.negOnePow_add,
    ← Int.negOnePow_add, hs, Units.val_one, Int.cast_one, one_smul]

/-- A row of strips glued at their outgoing ends is absorbed. -/
theorem cellClass_absorb_incomings
    (S : List ((ℕ × Option L) × (ℕ × Option L) × Fin α.numOpen × ℕ)) :
    ∀ pre post : CellList α β,
    let strips : CellList α β := S.flatMap fun s =>
      [disc [s.1, s.2.1], edge s.2.2.2 s.2.1.1, openIn s.2.2.1 s.1.1]
    let opens : CellList α β := S.map fun s => openIn s.2.2.1 s.2.2.2
    (pre ++ strips ++ post).IsNodal ∧ (pre ++ strips ++ post).degree d = m →
      ((pre ++ opens ++ post).IsNodal ∧ (pre ++ opens ++ post).degree d = m) ∧
        cellClass K d m (pre ++ strips ++ post) = cellClass K d m (pre ++ opens ++ post) := by
  induction S with
  | nil => intro pre post; simp
  | cons s S ih =>
    intro pre post strips opens h
    obtain ⟨⟨a, la⟩, ⟨b, lb⟩, i, y⟩ := s
    simp only [strips, opens, List.flatMap_cons, List.map_cons, List.append_assoc, List.cons_append,
      List.nil_append] at h ⊢
    obtain ⟨h₁, e₁⟩ := cellClass_absorb_incoming (K := K) pre _ a b y la lb i h
    have := ih (pre ++ [openIn i y]) post
    simp only [List.append_assoc, List.cons_append, List.nil_append] at this
    obtain ⟨h₂, e₂⟩ := this h₁
    exact ⟨h₂, e₁.trans e₂⟩

/-- A row of strips glued at their incoming ends is absorbed.  Each of them meets an edge among
the items `M`, and `f` says what becomes of these. -/
theorem cellClass_absorb_outgoings
    (S : List ((ℕ × Option L) × (ℕ × Option L) × Fin β.numOpen)) :
    ∀ (pre M : CellList α β)
      (f : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) →
        CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen)),
    let strips : CellList α β := S.flatMap fun s => [disc [s.1, s.2.1], openOut s.2.2 s.2.1.1]
    (∀ s ∈ S, ∃ c, edge s.1.1 c ∈ M ∧ f (edge s.1.1 c) = openOut s.2.2 c) →
    (∀ x ∈ M, (∀ s ∈ S, ∀ c, x ≠ edge s.1.1 c) → f x = x) →
    (pre ++ strips ++ M).IsNodal ∧ (pre ++ strips ++ M).degree d = m →
      ((pre ++ M.map f).IsNodal ∧ (pre ++ M.map f).degree d = m) ∧
        cellClass K d m (pre ++ strips ++ M) = cellClass K d m (pre ++ M.map f) := by
  induction S with
  | nil =>
    intro pre M f strips _ h₂ h
    have hM : M.map f = M :=
      (List.map_congr_left fun x hx => h₂ x hx (by simp)).trans (List.map_id M)
    simpa [strips, hM] using h
  | cons s S ih =>
    intro pre M f strips h₁ h₂ h
    classical
    obtain ⟨⟨a, la⟩, ⟨b, lb⟩, o⟩ := s
    obtain ⟨c, hc, hfc⟩ := h₁ _ List.mem_cons_self
    obtain ⟨M₁, M₂, rfl⟩ := List.append_of_mem hc
    set R : CellList α β := S.flatMap fun s => [disc [s.1, s.2.1], openOut s.2.2 s.2.1.1]
    have hn := h.1.nodup_ends
    have hslots := h.1.nodup_slots
    simp only [strips, List.flatMap_cons, List.append_assoc, List.cons_append,
      List.nil_append] at h hn hslots ⊢
    simp only [slots, List.flatMap_append, List.flatMap_cons, word, List.map_append, List.map_cons,
      List.cons_append, List.nil_append] at hslots
    obtain ⟨h', e'⟩ := cellClass_absorb_outgoing (K := K) pre (R ++ M₁) M₂ a b c la lb o
      (by simpa using h)
    simp only [List.map_append, List.map_cons, ends, List.flatten_append, List.flatten_cons,
      List.nil_append, List.cons_append] at hn
    have hocc : ∀ x ∈ M₁ ++ M₂, a ∉ x.ends := by
      intro x hx hax
      have hM := (List.nodup_append.1 (List.nodup_cons.1
        (List.nodup_append.1 hn).2.1).2).2.1
      rcases List.mem_append.1 hx with hx | hx
      · exact (List.nodup_append.1 hM).2.2 a
          (List.mem_flatten.2 ⟨x.ends, List.mem_map_of_mem hx, hax⟩) a List.mem_cons_self rfl
      · exact (List.nodup_cons.1 (List.nodup_append.1 hM).2.1).1
          (List.mem_cons_of_mem _ (List.mem_flatten.2 ⟨x.ends, List.mem_map_of_mem hx, hax⟩))
    have hne : ∀ x ∈ M₁ ++ M₂, ∀ c', x ≠ edge a c' := fun x hx c' e =>
      hocc x hx (by simp [e, ends])
    let f' : CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) →
        CellItem L (Fin β.numClosed) (Fin α.numClosed) (Fin α.numOpen) (Fin β.numOpen) :=
      fun x => if ∃ s ∈ S, ∃ c, x = edge s.1.1 c then f x else x
    obtain ⟨hr, er⟩ := ih pre (M₁ ++ openOut o c :: M₂) f' (fun s hs => by
        obtain ⟨c', hc', hf'⟩ := h₁ s (List.mem_cons_of_mem _ hs)
        refine ⟨c', ?_, (if_pos ⟨s, hs, c', rfl⟩).trans hf'⟩
        rcases List.mem_append.1 hc' with hm | hm
        · exact List.mem_append_left _ hm
        · rcases List.mem_cons.1 hm with hm | hm
          · cases hm
            refine absurd hs fun hs => ?_
            have hw := (List.nodup_append.1 hslots).2.1
            refine (List.nodup_cons.1 hw).1 (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))
            exact List.mem_map.2 ⟨s.1, List.mem_flatMap.2
              ⟨_, List.mem_flatMap.2 ⟨s, hs, List.mem_cons_self⟩, List.mem_cons_self⟩, rfl⟩
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      (fun x _ hx => if_neg fun ⟨s, hs, c', e⟩ => hx s hs c' e) (by simpa using h')
    have hmap : (M₁ ++ openOut o c :: M₂).map f' = (M₁ ++ edge a c :: M₂).map f := by
      have key : ∀ x ∈ M₁ ++ M₂, f' x = f x := fun x hx => by
        by_cases hS : ∃ s ∈ S, ∃ c, x = edge s.1.1 c
        · exact if_pos hS
        · refine (if_neg hS).trans (h₂ x (by simp at hx ⊢; tauto) fun s hs c' => ?_).symm
          rcases List.mem_cons.1 hs with rfl | hs
          · exact hne x hx c'
          · exact fun e => hS ⟨s, hs, c', e⟩
      simp only [List.map_append, List.map_cons, hfc]
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun x hx => key x (List.mem_append_left _ hx))
        (congrArg₂ List.cons (if_neg (by simp))
          (List.map_congr_left fun x hx => key x (List.mem_append_right _ hx)))
    rw [hmap] at hr er
    refine ⟨hr, ?_⟩
    simp only [List.append_assoc] at e' er ⊢
    exact e'.trans er

end ChainFactorization
