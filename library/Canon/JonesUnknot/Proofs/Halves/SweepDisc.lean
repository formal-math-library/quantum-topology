/-
A line is swept over a disc of a knot diagram.
-/
import Canon.JonesUnknot.Proofs.Halves.Gluing

/-!
# Sweeping a line over a disc

A line runs beside some crossings of a diagram and passes the arcs at certain darts of them, in this
order.  It is pushed over a further crossing when it passes one of its arcs, and then it passes the
other three; and it is pulled back from an arc that it passes there and back.  In this way it is
pushed over a whole disc with a code made crossing by crossing, from some of the arcs on the rim to
all the others.  Planarity is not used, since the growth of the disc shows the way.

## Main result

* `RefinedNotions.JonesUnknot.Disc.IsGrown.sweep`
-/

open Diagram

namespace RefinedNotions.JonesUnknot.Disc

variable {P : PD} {φ : ℕ → P.Dart} {p : Set P.Crossing → List P.Dart → Prop}

/-- A line is pulled back from several arcs that it passes there and back. -/
theorem pull_back (hcap : ∀ S A x B, p S (A ++ x :: P.edge x :: B) → p S (A ++ B))
    {S : Set P.Crossing} {A B : List P.Dart} {ys : List P.Dart}
    (h : p S (A ++ ((ys.map P.edge).reverse ++ (ys ++ B)))) : p S (A ++ B) := by
  induction ys generalizing A with
  | nil => simpa using h
  | cons y ys ih =>
    have h1 := hcap S (A ++ (ys.map P.edge).reverse) (P.edge y) (ys ++ B)
      (by simpa [P.edge_edge] using h)
    exact ih (by simpa using h1)

/-- The crossings of a disc with one more crossing. -/
theorem crossings_attach_eq (A : Disc) (r : ℕ) (b : Bool) (φ : ℕ → P.Dart) :
    (A.attach r b).crossings φ = insert (φ (4 * A.size)).1 (A.crossings φ) := by
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h | rfl
    exacts [.inr ⟨c, h, rfl⟩, .inl rfl]
  · rintro (rfl | ⟨c, hc, rfl⟩)
    exacts [⟨A.size, Nat.lt_succ_self _, rfl⟩, ⟨c, Nat.lt_succ_of_lt hc, rfl⟩]

/-- The other three darts of a crossing, clockwise. -/
theorem other_darts {z w : P.Dart} {X Y : List P.Dart}
    (h : [z, (z.1, z.2 + 1), (z.1, z.2 + 2), (z.1, z.2 + 3)] = X ++ w :: Y) :
    w.1 = z.1 ∧ [(w.1, w.2 + 3), (w.1, w.2 + 2), (w.1, w.2 + 1)] = (Y ++ X).reverse := by
  have key : ∀ i : ZMod 4, i + 1 + 3 = i ∧ i + 1 + 2 = i + 3 ∧ i + 1 + 1 = i + 2 ∧
      i + 2 + 3 = i + 1 ∧ i + 2 + 2 = i ∧ i + 2 + 1 = i + 3 ∧ i + 3 + 3 = i + 2 ∧
      i + 3 + 2 = i + 1 ∧ i + 3 + 1 = i := by decide
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := key z.2
  rcases X with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, X⟩⟩⟩⟩ <;>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · obtain ⟨rfl, rfl, rfl⟩ := h
    simp [k1, k2, k3]
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    simp [k4, k5, k6]
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    simp [k7, k8, k9]
  · simp at h

/-- A line that passes one arc on the rim of a disc is pushed over the disc, and then it passes the
other arcs on the rim. -/
theorem IsGrown.sweep_one {m : ℕ} {T : Disc} (hT : T.IsGrown m) (hφ : T.IsPlaced P φ)
    (hjoin : ∀ S A x B, (P.edge x).1 ∉ S → p S (A ++ x :: B) →
      p (insert (P.edge x).1 S) (A ++ ([((P.edge x).1, (P.edge x).2 + 3),
        ((P.edge x).1, (P.edge x).2 + 2), ((P.edge x).1, (P.edge x).2 + 1)] ++ B)))
    (hcap : ∀ S A x B, p S (A ++ x :: P.edge x :: B) → p S (A ++ B))
    {S : Set P.Crossing} (hS : Disjoint S (T.crossings φ)) {A B X Y : List P.Dart} {x : P.Dart}
    (hx : T.rim.map φ = X ++ P.edge x :: Y) (h : p S (A ++ x :: B)) :
    p (S ∪ T.crossings φ) (A ++ ((Y ++ X).reverse ++ B)) := by
  -- the line is pushed over one crossing
  have push : ∀ {z : P.Dart} {S : Set P.Crossing} {A B X Y : List P.Dart} {x : P.Dart},
      z.1 ∉ S → [z, (z.1, z.2 + 1), (z.1, z.2 + 2), (z.1, z.2 + 3)] = X ++ P.edge x :: Y →
      p S (A ++ x :: B) → p (insert z.1 S) (A ++ ((Y ++ X).reverse ++ B)) :=
    fun {z S A B X Y x} hz hx h => by
      obtain ⟨h1, h2⟩ := other_darts hx
      rw [← h2, ← h1]
      exact hjoin S A x B (by rwa [h1]) h
  have four : ∀ {A : Disc} {c : ℕ}, A.IsPlaced P φ → c < A.size →
      [φ (4 * c), φ (4 * c + 1), φ (4 * c + 2), φ (4 * c + 3)] = [φ (4 * c),
        ((φ (4 * c)).1, (φ (4 * c)).2 + 1), ((φ (4 * c)).1, (φ (4 * c)).2 + 2),
          ((φ (4 * c)).1, (φ (4 * c)).2 + 3)] := fun {A c} h hc => by
    rw [h.turn c hc 1 (by norm_num), h.turn c hc 2 (by norm_num), h.turn c hc 3 (by norm_num)]
    rfl
  induction hT generalizing S A B X Y x with
  | single b =>
    have h2 : (Disc.single b).crossings φ = {(φ 0).1} := by
      ext y
      constructor
      · rintro ⟨c, hc, rfl⟩
        obtain rfl : c = 0 := Nat.lt_one_iff.1 hc
        rfl
      · rintro rfl
        exact ⟨0, Nat.one_pos, rfl⟩
    rw [h2] at hS ⊢
    rw [Set.union_singleton]
    exact push (by simpa using hS) ((four hφ Nat.one_pos).symm.trans hx) h
  | @rotate T hT q ih =>
    have h1 : T.IsPlaced P φ := { hφ with toIsWellFormed := hT.isWellFormed }
    obtain ⟨l₁, l₂, e₁, e₂⟩ : ∃ l₁ l₂, T.rim.map φ = l₁ ++ l₂ ∧ (T.rotate q).rim.map φ = l₂ ++ l₁ :=
      ⟨_, _, (List.take_append_drop _ _).symm,
        (List.map_rotate _ _ _).trans List.rotate_eq_drop_append_take_mod⟩
    change p (S ∪ T.crossings φ) _
    rcases List.append_eq_append_iff.1 (e₂.symm.trans hx) with ⟨C, rfl, rfl⟩ | ⟨C, rfl, h5⟩
    · simpa using ih h1 hS (X := C) (Y := Y ++ l₂) (by rw [e₁]; simp) h
    · rcases C with _ | ⟨e, C⟩
      · rw [List.nil_append] at h5
        simpa using ih h1 hS (X := []) (Y := Y ++ X) (by rw [e₁, ← h5]; simp) h
      · obtain ⟨rfl, rfl⟩ := List.cons.inj h5
        simpa using ih h1 hS (X := l₁ ++ X) (Y := C) (by rw [e₁, List.append_assoc]) h
  | @attach T hT r h0 h4 hr b hm ih =>
    obtain ⟨h1, h2, h3, -, h5⟩ := (isPlaced_attach_iff hT.isWellFormed h4.le hr.le).1 hφ
    rw [crossings_attach_eq] at hS ⊢
    have hS1 : Disjoint S (T.crossings φ) := hS.mono_right (Set.subset_insert _ _)
    have hz : (φ (4 * T.size)).1 ∉ S := fun h => Set.disjoint_left.1 hS h (Set.mem_insert _ _)
    have hzT : (φ (4 * T.size)).1 ∉ T.crossings φ := fun ⟨c, hc, e⟩ => h2 c hc e
    obtain ⟨us, vs, hus, huv, hrim, htake⟩ : ∃ us vs : List P.Dart, us.length = r ∧
      [φ (4 * T.size), ((φ (4 * T.size)).1, (φ (4 * T.size)).2 + 1),
        ((φ (4 * T.size)).1, (φ (4 * T.size)).2 + 2),
        ((φ (4 * T.size)).1, (φ (4 * T.size)).2 + 3)] = us ++ vs ∧
      (T.attach r b).rim.map φ = vs ++ (T.rim.drop r).map φ ∧
      T.rim.map φ = (us.map P.edge).reverse ++ (T.rim.drop r).map φ := by
      refine ⟨(List.range' (4 * T.size) r).map φ, (List.range' (4 * T.size + r) (4 - r)).map φ,
        by simp, ?_, by simp [Disc.attach], ?_⟩
      · rw [← four hφ (Nat.lt_succ_self _), ← List.map_append, List.range'_append_1,
          Nat.add_sub_cancel' h4.le]
        rfl
      · rw [h5]
        conv_lhs => rw [← List.take_append_drop r T.rim, List.map_append]
        simp [Function.comp_def, P.edge_edge]
    rw [Set.union_insert]
    obtain ⟨u, us, rfl⟩ := List.exists_cons_of_length_pos (hus ▸ h0)
    rw [hrim] at hx
    -- the line passes the old disc first
    have first : ∀ D, X = vs ++ D → (T.rim.drop r).map φ = D ++ P.edge x :: Y →
        p (insert (φ (4 * T.size)).1 (S ∪ T.crossings φ)) (A ++ ((Y ++ X).reverse ++ B)) := by
      rintro D rfl hD
      have e := ih h1 hS1 (X := ((u :: us).map P.edge).reverse ++ D) (Y := Y)
        (by rw [htake, hD, List.append_assoc]) h
      have e1 := push (z := φ (4 * T.size)) (S := S ∪ T.crossings φ) (A := A ++ D.reverse) (X := [])
        (Y := us ++ vs) (x := P.edge u) (B := us.map P.edge ++ (Y.reverse ++ B))
        (by simp [hz, hzT]) (by simpa [P.edge_edge] using huv) (by simpa using e)
      have e2 := pull_back hcap (A := A ++ (D.reverse ++ vs.reverse)) (ys := us.map P.edge)
        (B := Y.reverse ++ B) (by simpa [Function.comp_def, P.edge_edge] using e1)
      simpa using e2
    rcases List.append_eq_append_iff.1 hx with ⟨D, hD, hD'⟩ | ⟨D, hD, hD'⟩
    · exact first D hD hD'
    rcases D with _ | ⟨d, D⟩
    · exact first [] (by simpa using hD.symm) (by simpa using hD'.symm)
    -- the line passes the new crossing first
    obtain ⟨rfl, rfl⟩ := List.cons.inj hD'
    subst hD
    have e := push (X := u :: us ++ X) (Y := D) hz (by simpa using huv) h
    obtain ⟨w, ws, hw⟩ : ∃ w ws, (u :: us).reverse = w :: ws :=
      List.exists_cons_of_ne_nil (by simp)
    have e1 := ih h1 (S := insert (φ (4 * T.size)).1 S) (by simp [hS1, hzT]) (A := A ++ X.reverse)
      (X := []) (x := w) (Y := ws.map P.edge ++ (T.rim.drop r).map φ) (B := ws ++ (D.reverse ++ B))
      (by rw [htake, ← List.map_reverse, hw]; simp) (by
        rw [List.reverse_append, List.reverse_append, hw] at e
        simpa using e)
    have e2 := pull_back hcap (A := A ++ (X.reverse ++ ((T.rim.drop r).map φ).reverse)) (ys := ws)
      (B := D.reverse ++ B) (by simpa using e1)
    rw [← Set.insert_union]
    simpa using e2

/-- **A line is pushed over a disc.**  It passes some neighbouring arcs on the rim before, and the
other ones afterwards. -/
theorem IsGrown.sweep {m : ℕ} {T : Disc} (hT : T.IsGrown m) (hφ : T.IsPlaced P φ)
    (hjoin : ∀ S A x B, (P.edge x).1 ∉ S → p S (A ++ x :: B) →
      p (insert (P.edge x).1 S) (A ++ ([((P.edge x).1, (P.edge x).2 + 3),
        ((P.edge x).1, (P.edge x).2 + 2), ((P.edge x).1, (P.edge x).2 + 1)] ++ B)))
    (hcap : ∀ S A x B, p S (A ++ x :: P.edge x :: B) → p S (A ++ B))
    {S : Set P.Crossing} (hS : Disjoint S (T.crossings φ)) {A B X Y xs : List P.Dart} {x : P.Dart}
    (hx : T.rim.map φ = X ++ ((x :: xs).map P.edge ++ Y)) (h : p S (A ++ (x :: xs ++ B))) :
    p (S ∪ T.crossings φ) (A ++ ((Y ++ X).reverse ++ B)) := by
  have h1 := hT.sweep_one hφ hjoin hcap hS (X := X) (Y := xs.map P.edge ++ Y) hx h
  have h2 := pull_back hcap (A := A ++ (Y ++ X).reverse) (ys := xs) (B := B) (by simpa using h1)
  simpa using h2

end RefinedNotions.JonesUnknot.Disc
