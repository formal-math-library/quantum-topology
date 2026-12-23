/-
The sum of two tangle diagrams, corner by corner.
-/
import Canon.Diagram.TangleSum
import Canon.Lemmas.Diagram.DetachThread

/-!
# The sum of two tangles as a gluing

To add two tangles, draw `T` to the right of `S` and connect the corners that face each other: NE
with NW, and SE with SW.  Taken literally, this puts the arcs of `S` and of `T` and two joins side
by side; the strands that arise are the connected pieces of this picture.  A piece with an end point
in the sum is an arc of the sum, and a piece without one is a circle.

## Main results

* `Checks.TangleJoin.edge_tangleSum_iff`: two points of the sum bound one arc if and only if they
  lie on one strand after the joining.
* `Checks.TangleJoin.loops_tangleSum`: the circles of the sum are those of the summands and the
  strands that have closed up.
-/

namespace Checks.TangleJoin

open Diagram Sum

/-- What lies side by side when the corners are joined: the arcs of `S`, the arcs of `T`, the join
of the corner NE of `S` with the corner NW of `T`, and that of SE with SW. -/
inductive Joined (S T : TangleB.PD 2 2) : S.Dart ⊕ T.Dart → S.Dart ⊕ T.Dart → Prop
  | left (x : S.Dart) : Joined S T (inl x) (inl (S.edge x))
  | right (y : T.Dart) : Joined S T (inr y) (inr (T.edge y))
  | top : Joined S T (inl (inr endNE)) (inr (inr endNW))
  | bottom : Joined S T (inl (inr endSE)) (inr (inr endSW))

/-- A point and its partner after a cut are equivalent if points and their partners before the cut
are, and the two points that are cut out. -/
theorem rel_detach {α : Type*} [DecidableEq α] {e : α → α} (h2 : ∀ x, e (e x) = x)
    (h : ∀ x, e x ≠ x) {a b : α} (hab : a ≠ b) {r : Setoid α} (hr : ∀ x, r x (e x)) (hr' : r a b)
    (x : α) : r x (detach e a b x) := by
  by_cases hxa : x = a
  · subst hxa
    rwa [detach_left h2 h hab]
  by_cases hxb : x = b
  · subst hxb
    rw [detach_right h hab]
    exact r.symm hr'
  by_cases hx : e x = a
  · obtain rfl : x = e a := by rw [← hx, h2]
    rw [detach_partner h2 h hab]
    exact r.trans (r.symm (hr a)) (r.trans hr' (hr b))
  by_cases hx' : e x = b
  · obtain rfl : x = e b := by rw [← hx', h2]
    have hd : detach e a b (e b) = e a := by
      have hd := detach_detach h2 a b (e a)
      rwa [detach_partner h2 h hab] at hd
    rw [hd]
    exact r.trans (r.symm (hr b)) (r.trans (r.symm hr') (hr a))
  rw [detach_of_pair h2 rfl hxa hx hxb hx']
  exact hr x

/-- Two points of the sum are the ends of one arc if and only if they lie on one strand after the
corners are joined. -/
theorem edge_tangleSum_iff (S T : TangleB.PD 2 2) (x y : (tangleSum S T).Dart) :
    (tangleSum S T).edge x = y ↔
      x ≠ y ∧ Relation.EqvGen (Joined S T) (sumIncl _ _ x) (sumIncl _ _ y) := by
  classical
  set a : S.Dart ⊕ T.Dart := inl (inr endNE)
  set b : S.Dart ⊕ T.Dart := inr (inr endNW)
  set c : S.Dart ⊕ T.Dart := inl (inr endSE)
  set d : S.Dart ⊕ T.Dart := inr (inr endSW)
  set e : S.Dart ⊕ T.Dart → S.Dart ⊕ T.Dart := Sum.map S.edge T.edge with he
  set e₁ := detach e a b
  have h2 : ∀ x, e (e x) = x := by
    rintro (x | x) <;> simp [he, S.edge_edge, T.edge_edge]
  have hne : ∀ x, e x ≠ x := by
    rintro (x | x) <;> simp [he, S.edge_ne, T.edge_ne]
  have i1 : ∀ x, e₁ (e₁ x) = x := detach_detach h2 a b
  have f1 : ∀ x, e₁ x ≠ x := detach_ne hne a b
  have i2 : ∀ x, detach e₁ c d (detach e₁ c d x) = x := detach_detach i1 c d
  have hab : a ≠ b := by simp [a, b]
  have hcd : c ≠ d := by simp [c, d]
  have hca : c ≠ a := by simp [a, c]
  have hcb : c ≠ b := by simp [b, c]
  have hda : d ≠ a := by simp [a, d]
  have hdb : d ≠ b := by simp [b, d]
  have hinj : ∀ {x y}, sumIncl S.numCrossings T.numCrossings x = sumIncl _ _ y → x = y :=
    fun h => Option.some_injective _
      ((sumProj_sumIncl _ _ _).symm.trans ((congrArg _ h).trans (sumProj_sumIncl _ _ _)))
  have hedge : sumIncl _ _ ((tangleSum S T).edge x) =
      detach e₁ c d (sumIncl S.numCrossings T.numCrossings x) := by
    obtain ⟨x', hx'⟩ := exists_detach_detach_sumIncl S T x
    exact (congrArg _ (pull_eq (sumProj_sumIncl _ _) hx')).trans hx'.symm
  constructor
  · rintro rfl
    refine ⟨((tangleSum S T).edge_ne x).symm, ?_⟩
    rw [hedge]
    refine rel_detach i1 f1 hcd (r := Relation.EqvGen.setoid (Joined S T)) (fun y =>
      rel_detach h2 hne hab (r := Relation.EqvGen.setoid (Joined S T)) ?_ (.rel _ _ .top) y)
      (.rel _ _ .bottom) _
    rintro (y | y)
    · exact .rel _ _ (.left y)
    · exact .rel _ _ (.right y)
  · rintro ⟨hxy, h⟩
    let K : S.Dart ⊕ T.Dart → S.Dart ⊕ T.Dart := fun y => threadPair e₁ c d (threadPair e a b y)
    have hK : ∀ y, detach e₁ c d (K y) = K (e y) := fun y =>
      (detach_threadPair i1 f1 hcd _).trans (congrArg _ (detach_threadPair h2 hne hab _))
    have hfix : ∀ z, K (sumIncl _ _ z) = sumIncl _ _ z := fun z => by
      have hz := sumIncl_ne S.numCrossings T.numCrossings z
      simp only [not_or] at hz
      show threadPair e₁ c d (threadPair e a b _) = _
      rw [threadPair_of_ne hz.1 hz.2.1, threadPair_of_ne hz.2.2.1 hz.2.2.2]
    have hpair : ∀ u v, Relation.EqvGen (Joined S T) u v →
        K u = K v ∨ detach e₁ c d (K u) = K v := by
      intro u v huv
      induction huv with
      | rel u v huv =>
        rcases huv with y | y | _ | _
        · exact Or.inr (hK _)
        · exact Or.inr (hK _)
        · exact Or.inr ((detach_threadPair i1 f1 hcd _).trans
            (congrArg _ (detach_threadPair_pair h2 hne hab)))
        · refine Or.inr ?_
          show detach e₁ c d (threadPair e₁ c d (threadPair e a b c)) =
            threadPair e₁ c d (threadPair e a b d)
          rw [threadPair_of_ne hca hcb, threadPair_of_ne hda hdb]
          exact detach_threadPair_pair i1 f1 hcd
      | refl => exact Or.inl rfl
      | symm u v _ ih =>
        exact ih.imp Eq.symm fun h => by rw [← h, i2]
      | trans u v w _ _ ih ih' =>
        rcases ih with h | h <;> rcases ih' with h' | h'
        · exact Or.inl (h.trans h')
        · exact Or.inr (h ▸ h')
        · exact Or.inr (h.trans h')
        · exact Or.inl (by rw [← h', ← h, i2])
    rcases hpair _ _ h with h | h
    · exact absurd (hinj ((hfix x).symm.trans (h.trans (hfix y)))) hxy
    · exact hinj (hedge.trans ((congrArg _ (hfix x)).symm.trans (h.trans (hfix y))))

/-- The circles of the sum are the circles of the two summands and the strands without end that
arise when the corners are joined. -/
theorem loops_tangleSum (S T : TangleB.PD 2 2) :
    (tangleSum S T).loops = S.loops + T.loops + Nat.card {C : Quot (Joined S T) //
      ∀ x : (tangleSum S T).Dart, Quot.mk _ (sumIncl _ _ x) ≠ C} := by
  have htop : Quot.mk (Joined S T) (inl (inr endNE)) = Quot.mk _ (inr (inr endNW)) :=
    Quot.sound .top
  have hbottom : Quot.mk (Joined S T) (inl (inr endSE)) = Quot.mk _ (inr (inr endSW)) :=
    Quot.sound .bottom
  have flip {D : TangleB.PD 2 2} {u v w : D.Dart} (h : D.edge u = v) : D.edge w = v ↔ w = u :=
    ⟨fun h' => by rw [← D.edge_edge w, h', ← h, D.edge_edge], fun h' => h' ▸ h⟩
  let P : S.Dart ⊕ T.Dart → Prop := Sum.elim (fun u => u = inr endNE ∨ u = inr endSE)
    fun v => v = inr endNW ∨ v = inr endSW
  have hsum (y) (hy : ¬ P y) : ∃ x : (tangleSum S T).Dart, sumIncl _ _ x = y := by
    refine (exists_sumIncl _ _ y fun h => hy ?_).imp fun _ => Eq.symm
    rcases h with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, Or.inl rfl, Or.inr rfl, Or.inr rfl]
  show _ + _ + (if _ then 1 else 0) = _
  congr 1
  split_ifs with h
  · obtain ⟨hS, hT⟩ := h
    have hS' : S.edge (inr endSE) = inr endNE := by rw [← hS, S.edge_edge]
    have hT' : T.edge (inr endSW) = inr endNW := by rw [← hT, T.edge_edge]
    have hside : Quot.mk (Joined S T) (inl (inr endNE)) = Quot.mk _ (inl (inr endSE)) :=
      (Quot.sound (.left _)).trans (by rw [hS])
    have hP : ∀ u v, Joined S T u v → P u = P v := by
      rintro _ _ (y | y | _ | _)
      · exact propext (or_comm.trans (or_congr (flip hS').symm (flip hS).symm))
      · exact propext (or_comm.trans (or_congr (flip hT').symm (flip hT).symm))
      · exact propext (iff_of_true (Or.inl rfl) (Or.inl rfl))
      · exact propext (iff_of_true (Or.inr rfl) (Or.inr rfl))
    have key (C : Quot (Joined S T))
        (hC : ∀ x : (tangleSum S T).Dart, Quot.mk _ (sumIncl _ _ x) ≠ C) :
        C = Quot.mk _ (inl (inr endNE)) := by
      obtain ⟨y⟩ := C
      by_cases h : P y
      · rcases y with y | y <;> rcases h with rfl | rfl
        exacts [rfl, hside.symm, htop.symm, hbottom.symm.trans hside.symm]
      · obtain ⟨x, rfl⟩ := hsum y h
        exact absurd rfl (hC x)
    refine (Nat.card_eq_one_iff_unique.mpr
      ⟨⟨fun C C' => Subtype.ext ((key C.1 C.2).trans (key C'.1 C'.2).symm)⟩,
        ⟨Quot.mk _ (inl (inr endNE)), fun x hx => ?_⟩⟩).symm
    have hx' : P (sumIncl _ _ x) := (congrArg (Quot.lift P hP) hx).mpr (Or.inl rfl)
    have hne := sumIncl_ne _ _ x
    generalize sumIncl S.numCrossings T.numCrossings x = y at hx' hne
    rcases y with y | y <;> rcases hx' with rfl | rfl <;> simp at hne
  · refine (Nat.card_eq_zero.mpr (Or.inl ⟨?_⟩)).symm
    have away {D : TangleB.PD 2 2} {u v : D.Dart} (h : D.edge u ≠ v) :
        ¬(D.edge u = u ∨ D.edge u = v) ∧ ¬(D.edge v = u ∨ D.edge v = v) :=
      ⟨not_or.mpr ⟨D.edge_ne u, h⟩,
        not_or.mpr ⟨fun h' => h (by rw [← h', D.edge_edge]), D.edge_ne v⟩⟩
    have hmeet {y y'} (hy : Joined S T y y') (hy' : ¬P y') :
        ∃ x : (tangleSum S T).Dart, Quot.mk (Joined S T) (sumIncl _ _ x) = Quot.mk _ y :=
      (hsum y' hy').imp fun x hx => (congrArg _ hx).trans (Quot.sound hy).symm
    have hcorner : (∃ x : (tangleSum S T).Dart,
          Quot.mk (Joined S T) (sumIncl _ _ x) = Quot.mk _ (inl (inr endNE))) ∧
        ∃ x : (tangleSum S T).Dart,
          Quot.mk (Joined S T) (sumIncl _ _ x) = Quot.mk _ (inl (inr endSE)) := by
      by_cases hS : S.edge (inr endNE) = inr endSE
      · have hT := away fun hT => h ⟨hS, hT⟩
        rw [htop, hbottom]
        exact ⟨hmeet (.right _) hT.1, hmeet (.right _) hT.2⟩
      · exact ⟨hmeet (.left _) (away hS).1, hmeet (.left _) (away hS).2⟩
    rintro ⟨⟨y⟩, hy⟩
    by_cases hPy : P y
    · obtain ⟨⟨x, hx⟩, x', hx'⟩ := hcorner
      rcases y with y | y <;> rcases hPy with rfl | rfl
      exacts [hy x hx, hy x' hx', hy x (hx.trans htop), hy x' (hx'.trans hbottom)]
    · obtain ⟨x, rfl⟩ := hsum y hPy
      exact absurd rfl (hy x)

end Checks.TangleJoin
