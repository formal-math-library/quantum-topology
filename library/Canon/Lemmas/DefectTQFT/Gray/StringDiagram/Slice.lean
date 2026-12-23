/-
Vertical segments of string diagrams as lists of the strata they cross.
-/
import Canon.Lemmas.DefectTQFT.Gray.StringDiagram.Basic

/-!
# Vertical segments as lists

A vertical segment that meets finitely many lines and vertices is given by the list of their
positions and labels. `StringDiagram.paint c l` is the segment with the list `l` that starts in the
region `c`.
-/

open Set

universe u

namespace DefectTQFT.StringDiagram

variable {D : DefectData₃.{u}} {a b c d : D.D3}
  {G : ∀ {c d : D.D3}, SurfaceWord D c d → SurfaceWord D c d → Type u}
  {l m l' m' : List (ℝ × StratumLabel G)}

/-- The vertical segment that crosses the strata `l` at the given positions, starting in the
region `c`. -/
noncomputable def paint : D.D3 → List (ℝ × StratumLabel G) → ℝ → StratumLabel G
  | c, [], _ => .region c
  | c, p :: l, x => if x < p.1 then .region c else if x = p.1 then p.2 else paint p.2.finish l x

/-- The strata `l` can be crossed one after the other, from the region `c` to the region `d`. -/
def Joins : D.D3 → List (StratumLabel G) → D.D3 → Prop
  | c, [], d => c = d
  | c, k :: l, d => k.start = c ∧ Joins k.finish l d

theorem Joins.append {l m : List (StratumLabel G)} : ∀ {c : D.D3}, Joins c l d → Joins d m b →
    Joins c (l ++ m) b := by
  induction l with
  | nil => rintro c rfl h; exact h
  | cons k l ih => exact fun h h' => ⟨h.1, ih h.2 h'⟩

theorem Joins.split {l m : List (StratumLabel G)} : ∀ {c : D.D3}, Joins c (l ++ m) b →
    ∃ d, Joins c l d ∧ Joins d m b := by
  induction l with
  | nil => exact fun h => ⟨_, rfl, h⟩
  | cons k l ih => exact fun h => (ih h.2).imp fun d hd => ⟨⟨h.1, hd.1⟩, hd.2⟩

/-- The lines of a word can be crossed one after the other. -/
theorem joins_line_iff : ∀ {c d : D.D3} {l : List (D.D2 × ℤˣ)},
    Joins (G := G) c (l.map .line) d ↔ IsChainFrom D c l d
  | _, _, [] => .rfl
  | _, _, _ :: _ => and_congr .rfl joins_line_iff

/-- The lines that reach a stratum lead from the region below it to the region above it. -/
theorem StratumLabel.joins_source : ∀ k : StratumLabel G,
    Joins (G := G) k.start (k.source.map .line) k.finish
  | .region _ => rfl
  | .line _ => ⟨rfl, rfl⟩
  | .vertex (src := f) _ => joins_line_iff.2 f.isChain

/-- The lines that leave a stratum lead from the region below it to the region above it. -/
theorem StratumLabel.joins_target : ∀ k : StratumLabel G,
    Joins (G := G) k.start (k.target.map .line) k.finish
  | .region _ => rfl
  | .line _ => ⟨rfl, rfl⟩
  | .vertex (tgt := f) _ => joins_line_iff.2 f.isChain

theorem paint_of_lt {x : ℝ} (h : ∀ p ∈ l, x < p.1) : paint c l x = .region c := by
  cases l with
  | nil => rfl
  | cons p l => exact if_pos (h p List.mem_cons_self)

/-- Strata above a point do not matter. -/
theorem paint_append_of_lt {x : ℝ} (h : ∀ p ∈ m, x < p.1) :
    ∀ {c : D.D3}, paint c (l ++ m) x = paint c l x := by
  induction l with
  | nil => exact paint_of_lt h
  | cons p l ih => intro c; simp only [List.cons_append, paint, ih]

/-- Of the strata below a point only the last one matters. -/
theorem paint_append_of_gt {x : ℝ} (h : ∀ p ∈ l, p.1 < x) :
    ∀ {c : D.D3}, Joins c (l.map Prod.snd) d → paint c (l ++ m) x = paint d m x := by
  induction l with
  | nil => rintro c rfl; rfl
  | cons p l ih =>
    intro c hj
    have hp := h p List.mem_cons_self
    simp only [List.cons_append, paint, if_neg hp.not_gt, if_neg hp.ne']
    exact ih (fun q hq => h q (List.mem_cons_of_mem p hq)) hj.2

theorem paint_of_mem (hs : l.Pairwise fun p q => p.1 < q.1) :
    ∀ {c : D.D3} {p}, p ∈ l → paint c l p.1 = p.2 := by
  induction l with
  | nil => exact fun h => absurd h List.not_mem_nil
  | cons q l ih =>
    rw [List.pairwise_cons] at hs
    rintro c p h
    rcases List.mem_cons.1 h with rfl | h
    · simp [paint]
    · have := hs.1 p h
      simp only [paint, if_neg this.not_gt, if_neg this.ne', ih hs.2 h]

theorem mem_of_dim_paint {x : ℝ} :
    ∀ {c : D.D3}, (paint c l x).dim < 2 → (x, paint c l x) ∈ l := by
  induction l with
  | nil => exact fun h => absurd h (lt_irrefl 2)
  | cons p l ih =>
    intro c h
    simp only [paint] at h ⊢
    split_ifs at h ⊢ with h1 h2
    · exact absurd h (lt_irrefl 2)
    · subst h2
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- `l` lists the lines and vertices on a vertical segment of the square that leads from the region
`a` to the region `b`. -/
structure IsSegment (a b : D.D3) (l : List (ℝ × StratumLabel G)) : Prop where
  sorted : l.Pairwise fun p q => p.1 < q.1
  joins : Joins a (l.map Prod.snd) b
  mem : ∀ p ∈ l, p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2.dim < 2

theorem IsSegment.mem_iff (h : IsSegment a b l) {p : ℝ × StratumLabel G} :
    p ∈ l ↔ paint a l p.1 = p.2 ∧ p.2.dim < 2 :=
  ⟨fun hp => ⟨paint_of_mem h.sorted hp, (h.mem p hp).2⟩, fun ⟨hp, hd⟩ => by
    have := mem_of_dim_paint (l := l) (c := a) (x := p.1) (by rwa [hp])
    rwa [hp] at this⟩

/-- The list of a segment is determined by the segment. -/
theorem IsSegment.eq_of_eqOn (h : IsSegment a b l) (h' : IsSegment a b m)
    (e : EqOn (paint a l) (paint a m) (Ioo 0 1)) : l = m := by
  have : Std.Antisymm fun p q : ℝ × StratumLabel G => p.1 < q.1 :=
    ⟨fun _ _ h h' => absurd h' h.not_gt⟩
  have : Std.Irrefl fun p q : ℝ × StratumLabel G => p.1 < q.1 := ⟨fun _ => lt_irrefl _⟩
  refine h.sorted.eq_of_mem_iff h'.sorted fun p => ⟨fun hp => ?_, fun hp => ?_⟩
  · exact h'.mem_iff.2 (e (h.mem p hp).1 ▸ h.mem_iff.1 hp)
  · exact h.mem_iff.2 ((e (h'.mem p hp).1).symm ▸ h'.mem_iff.1 hp)

theorem dim_eq_one_of_map {E : Type*} {l : List (E × StratumLabel G)} {w : List (D.D2 × ℤˣ)}
    (h : l.map Prod.snd = w.map .line) {p : E × StratumLabel G} (hp : p ∈ l) : p.2.dim = 1 := by
  have := List.mem_map_of_mem (f := Prod.snd) hp
  rw [h, List.mem_map] at this
  obtain ⟨c, -, hc⟩ := this
  rw [← hc]
  rfl

/-- Every stratum of the list `l` is replaced by lines labelled as `w` says, in the same order and
less than `ε` away from it. -/
inductive Near {E : Type*} [PseudoMetricSpace E] (ε : ℝ) (w : StratumLabel G → List (D.D2 × ℤˣ)) :
    List (E × StratumLabel G) → List (E × StratumLabel G) → Prop
  | nil : Near ε w [] []
  | cons {p : E × StratumLabel G} {l B m : List (E × StratumLabel G)}
      (hB : B.map Prod.snd = (w p.2).map .line) (hε : ∀ q ∈ B, dist q.1 p.1 < ε)
      (h : Near ε w l m) : Near ε w (p :: l) (B ++ m)

namespace Near

variable {E : Type*} [PseudoMetricSpace E] {ε : ℝ} {w : StratumLabel G → List (D.D2 × ℤˣ)}
  {l m l' m' : List (E × StratumLabel G)}

theorem append (h : Near ε w l l') (h' : Near ε w m m') : Near ε w (l ++ m) (l' ++ m') := by
  induction h with
  | nil => exact h'
  | cons hB hε _ ih =>
    rw [List.append_assoc]
    exact .cons hB hε ih

theorem split : ∀ {l m m' : List (E × StratumLabel G)}, Near ε w (l ++ m) m' →
    ∃ l₁ m₁, m' = l₁ ++ m₁ ∧ Near ε w l l₁ ∧ Near ε w m m₁
  | [], _, _, h => ⟨[], _, rfl, .nil, h⟩
  | _ :: _, _, _, .cons hB hε h =>
    let ⟨l₁, m₁, e, h₁, h₂⟩ := split h
    ⟨_ ++ l₁, m₁, by rw [e, List.append_assoc], .cons hB hε h₁, h₂⟩

theorem joins (hw : ∀ k, Joins (G := G) k.start ((w k).map .line) k.finish) (h : Near ε w l m) :
    ∀ {c d : D.D3}, Joins c (l.map Prod.snd) d → Joins c (m.map Prod.snd) d := by
  induction h with
  | nil => exact fun h => h
  | @cons p l B m hB _ _ ih =>
    rintro c d ⟨rfl, h⟩
    rw [List.map_append, hB]
    exact (hw p.2).append (ih h)

theorem exists_near (h : Near ε w l m) : ∀ q ∈ m, ∃ p ∈ l, dist q.1 p.1 < ε := by
  induction h with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | @cons p l B m _ hε _ ih =>
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact ⟨p, List.mem_cons_self, hε q hq⟩
    · obtain ⟨r, hr, h⟩ := ih q hq
      exact ⟨r, List.mem_cons_of_mem _ hr, h⟩

theorem dim_eq_one (h : Near ε w l m) : ∀ q ∈ m, q.2.dim = 1 := by
  induction h with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | @cons p l B m hB _ _ ih =>
    intro q hq
    rcases List.mem_append.1 hq with hq | hq
    · exact dim_eq_one_of_map hB hq
    · exact ih q hq

/-- Lines are near themselves. -/
theorem refl (hε : 0 < ε) (hw : ∀ z, w (.line z) = [z]) : ∀ {l : List (E × StratumLabel G)}
    {v : List (D.D2 × ℤˣ)}, l.map Prod.snd = v.map .line → Near ε w l l
  | [], _, _ => .nil
  | p :: l, z :: v, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    exact .cons (B := [p]) (by rw [h.1, hw, List.map_singleton, h.1]; rfl) (by simp [hε])
      (refl hε hw h.2)

end Near

/-- The stratum at a point as a list: nothing if it is a region. -/
def StratumLabel.pointList (x : ℝ) : StratumLabel G → List (ℝ × StratumLabel G)
  | .region _ => []
  | k => [(x, k)]

theorem exists_gap {x : ℝ} : ∀ {l : List (ℝ × StratumLabel G)}, (∀ p ∈ l, x < p.1) →
    ∃ η > 0, ∀ p ∈ l, x + η < p.1
  | [], _ => ⟨1, one_pos, by simp⟩
  | p :: l, h => by
    obtain ⟨η, hη, hl⟩ := exists_gap fun q hq => h q (List.mem_cons_of_mem p hq)
    have hp := h p List.mem_cons_self
    refine ⟨min η ((p.1 - x) / 2), lt_min hη (by linarith), fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · linarith [min_le_right η ((q.1 - x) / 2)]
    · linarith [hl q hq, min_le_left η ((p.1 - x) / 2)]

/-- The strata on a segment below, at and above a point. -/
theorem exists_split (x : ℝ) : ∀ {l : List (ℝ × StratumLabel G)} {c : D.D3},
    (l.Pairwise fun p q => p.1 < q.1) → (∀ p ∈ l, p.2.dim < 2) → Joins c (l.map Prod.snd) b →
    ∃ (L R : List (ℝ × StratumLabel G)) (η : ℝ), 0 < η ∧
      l = L ++ ((paint c l x).pointList x ++ R) ∧ (∀ p ∈ L, p.1 + η < x) ∧ (∀ p ∈ R, x + η < p.1) ∧
      Joins c (L.map Prod.snd) (paint c l x).start ∧ Joins (paint c l x).finish (R.map Prod.snd) b
  | [], c, _, _, h => ⟨[], [], 1, one_pos, rfl, by simp, by simp, rfl, h⟩
  | p :: l, c, hs, hd, h => by
    rw [List.pairwise_cons] at hs
    rcases lt_trichotomy x p.1 with hx | hx | hx
    · have e : paint c (p :: l) x = .region c := if_pos hx
      rw [e]
      refine ⟨[], p :: l, (p.1 - x) / 2, by linarith, rfl, by simp, fun q hq => ?_, rfl, h⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · linarith
      · linarith [hs.1 q hq]
    · obtain ⟨η, hη, hl⟩ := exists_gap hs.1
      have e : paint c (p :: l) x = p.2 := by simp [paint, hx]
      rw [e, hx]
      refine ⟨[], l, η, hη, ?_, by simp, hl, h.1.symm, h.2⟩
      have := hd p List.mem_cons_self
      obtain ⟨y, _ | _ | _⟩ := p
      exacts [absurd this (lt_irrefl 2), rfl, rfl]
    · have e : paint c (p :: l) x = paint p.2.finish l x := by
        simp only [paint, if_neg hx.not_gt, if_neg hx.ne']
      obtain ⟨L, R, η, hη, hl, hL, hR, hj, hj'⟩ := exists_split x hs.2
        (fun q hq => hd q (List.mem_cons_of_mem p hq)) h.2
      rw [e]
      refine ⟨p :: L, R, min η ((x - p.1) / 2), lt_min hη (by linarith), congrArg (p :: ·) hl,
        fun q hq => ?_, fun q hq => ?_, ⟨h.1, hj⟩, hj'⟩
      · rcases List.mem_cons.1 hq with rfl | hq
        · linarith [min_le_right η ((x - q.1) / 2)]
        · linarith [hL q hq, min_le_left η ((x - p.1) / 2)]
      · linarith [hR q hq, min_le_left η ((x - p.1) / 2)]

theorem Near.pointList {ε x : ℝ} {w : StratumLabel G → List (D.D2 × ℤˣ)} {k : StratumLabel G}
    (hw : ∀ c, w (.region c) = []) (h : Near ε w (k.pointList x) m) :
    m.map Prod.snd = (w k).map .line ∧ ∀ q ∈ m, |q.1 - x| < ε := by
  have key : Near ε w [(x, k)] m → m.map Prod.snd = (w k).map .line ∧ ∀ q ∈ m, |q.1 - x| < ε := by
    rintro (_ | ⟨hB, hε, ⟨⟩⟩)
    rw [List.append_nil]
    exact ⟨hB, hε⟩
  rcases k with c | z | y
  · cases h
    exact ⟨by rw [hw]; rfl, by simp⟩
  · exact key h
  · exact key h

/-- Around a point of a segment, the segment and those near it look as the label of the point
says. -/
theorem IsSegment.exists_window (h : IsSegment a b l) (x : ℝ) : ∃ η > 0,
    (∀ y, |y - x| < η → paint a l y =
      paint (paint a l x).start ((paint a l x).pointList x) y) ∧
    ∀ w : StratumLabel G → List (D.D2 × ℤˣ),
      (∀ k, Joins (G := G) k.start ((w k).map .line) k.finish) → (∀ c, w (.region c) = []) →
      ∀ ε ≤ η, ∀ m, Near ε w l m → ∃ B : List (ℝ × StratumLabel G), B.Sublist m ∧
        B.map Prod.snd = (w (paint a l x)).map .line ∧ (∀ q ∈ B, |q.1 - x| < ε) ∧
        ∀ y, |y - x| < η → paint a m y = paint (paint a l x).start B y := by
  obtain ⟨L, R, η, hη, hl, hL, hR, hj, hj'⟩ :=
    exists_split x h.sorted (fun p hp => (h.mem p hp).2) h.joins
  set k := paint a l x
  refine ⟨η / 2, half_pos hη, fun y hy => ?_, fun w hw hw0 ε hε m hm => ?_⟩
  · rw [abs_lt] at hy
    rw [hl, paint_append_of_gt (fun p hp => by linarith [hL p hp]) hj,
      paint_append_of_lt fun p hp => by linarith [hR p hp]]
  · rw [hl] at hm
    obtain ⟨L', m', rfl, hL', hm'⟩ := hm.split
    obtain ⟨B, R', rfl, hB, hR'⟩ := hm'.split
    obtain ⟨hB, hB'⟩ := hB.pointList hw0
    refine ⟨B, (List.sublist_append_left _ _).trans (List.sublist_append_right _ _), hB, hB',
      fun y hy => ?_⟩
    rw [abs_lt] at hy
    rw [paint_append_of_gt (fun q hq => ?_) (hL'.joins hw hj), paint_append_of_lt fun q hq => ?_]
    · obtain ⟨p, hp, hqp⟩ := hR'.exists_near q hq
      rw [Real.dist_eq, abs_lt] at hqp
      linarith [hR p hp]
    · obtain ⟨p, hp, hqp⟩ := hL'.exists_near q hq
      rw [Real.dist_eq, abs_lt] at hqp
      linarith [hL p hp]

end DefectTQFT.StringDiagram
