/-
The codes read off closed networks labelled by `R` and `Q` under the moves and the relations.
-/
import Canon.Lemmas.BMWPlanar.ReaderCode
import Canon.Lemmas.BMWPlanar.ReaderPlanar
import Canon.Lemmas.BMWPlanar.ReaderCurl
import Canon.Lemmas.BMWPlanar.ReaderTurn
import Canon.Lemmas.BMWPlanar.Exchange
import Canon.Lemmas.BMWPlanar.Triangle
import Canon.Lemmas.BMWPlanar.Bigon

/-!
# The codes of closed networks under the moves and the relations

The code `PlanarAlgebraB.BMW.diagramOfWord` read off a closed list of slices has the arcs of the
strand state of the list, for every admissible choice of names
(`PlanarAlgebraB.BMW.presents_diagramOfWord`).  This file chooses names for a closed list that is
cut into an upper part, a short middle part and a lower part, and so turns the comparisons of
strand states into statements about the codes themselves: the code is planar, it changes by a
relabelling under the isotopy moves of lists of slices and under a half turn of a box, a box with
two neighbouring end points joined is a curl, two boxes with different labels one above the
other or side by side bound a bigon, the two sides of relation (iv) differ by a third Reidemeister
move, and a closed string without boxes is one more component.

## Main results

* `PlanarAlgebraB.BMW.Model.presents_inContext`: the code of a closed list with a named middle
  part.
* `PlanarAlgebraB.BMW.isPlanar_diagramOfWord`, `PlanarAlgebraB.BMW.numComponents_diagramOfWord_pos`.
* `PlanarAlgebraB.BMW.diagramOfWord_snake`, `PlanarAlgebraB.BMW.diagramOfWord_exchange`,
  `PlanarAlgebraB.BMW.diagramOfWord_rotation`: the isotopy moves.
* `PlanarAlgebraB.BMW.diagramOfWord_halfTurn`, `PlanarAlgebraB.BMW.diagramOfWord_curl_right`,
  `PlanarAlgebraB.BMW.diagramOfWord_curl_top`, `PlanarAlgebraB.BMW.diagramOfWord_box_box`,
  `PlanarAlgebraB.BMW.diagramOfWord_beside`, `PlanarAlgebraB.BMW.diagramOfWord_triangle`,
  `PlanarAlgebraB.BMW.diagramOfWord_loop`: relations (i) to (iv) and the closed string.
-/

namespace PlanarAlgebraB

namespace BMW

open Diagram

namespace Model

/-! ### Names for the slices of a list in a context -/

/-- The key of a cap. -/
@[simp]
theorem key_cap (m i : ℕ) : key (m, Slice.cap i) = some (false, m) :=
  rfl

/-- A cup has no key. -/
@[simp]
theorem key_cup (m i : ℕ) : key (m, Slice.cup i) = none :=
  rfl

/-- The key of a box. -/
@[simp]
theorem key_box (c i : ℕ) {k : ℕ} (l : Label k) : key (c, Slice.box i l) = some (true, c) :=
  rfl

/-- The names of a list of named slices between two lists of slices, the slices of the two
lists being named by the numbers from 16 on. -/
abbrev inContext (u : List (Slice Label)) (nl : List (ℕ × Slice Label)) (v : List (Slice Label)) :
    List (ℕ × Slice Label) :=
  nameFrom 16 u ++ nl ++ nameFrom (16 + u.length) v

/-- The slices of a list of named slices in a context. -/
theorem map_snd_inContext (u : List (Slice Label)) (nl : List (ℕ × Slice Label))
    (v : List (Slice Label)) : (inContext u nl v).map Prod.snd = u ++ nl.map Prod.snd ++ v := by
  unfold inContext
  rw [List.map_append, List.map_append, map_snd_nameFrom, map_snd_nameFrom]

/-- A list of named slices with names below 16, no two caps and no two boxes having the same
name, has admissible names in every context. -/
theorem admissible_inContext (u v : List (Slice Label)) {nl : List (ℕ × Slice Label)}
    (hl : (nl.filterMap key).Nodup) (hlt : ∀ ng ∈ nl, ng.1 < 16) :
    Admissible (inContext u nl v) := by
  refine admissible_of_nodup_key ?_
  unfold inContext
  have hu : ∀ p ∈ (nameFrom 16 u).filterMap key, 16 ≤ p.2 ∧ p.2 < 16 + u.length := fun p hp => by
    have := snd_mem_of_mem_filterMap_key hp
    rw [map_fst_nameFrom] at this
    exact List.mem_range'_1.1 this
  have hv : ∀ p ∈ (nameFrom (16 + u.length) v).filterMap key, 16 + u.length ≤ p.2 := fun p hp => by
    have := snd_mem_of_mem_filterMap_key hp
    rw [map_fst_nameFrom] at this
    exact (List.mem_range'_1.1 this).1
  have hn : ∀ p ∈ nl.filterMap key, p.2 < 16 := fun p hp => by
    obtain ⟨ng, hng, e⟩ := List.mem_map.1 (snd_mem_of_mem_filterMap_key hp)
    rw [← e]
    exact hlt ng hng
  rw [List.filterMap_append, List.filterMap_append, List.nodup_append, List.nodup_append]
  refine ⟨⟨nodup_filterMap_key (by rw [map_fst_nameFrom]; exact List.nodup_range'),
    hl, fun p hp q hq e => ?_⟩, nodup_filterMap_key (by
      rw [map_fst_nameFrom]; exact List.nodup_range'), fun p hp q hq e => ?_⟩
  · have h1 := (hu p hp).1
    have h2 := hn q hq
    rw [e] at h1
    omega
  · have h2 := hv q hq
    rw [← e] at h2
    rcases List.mem_append.1 hp with hp | hp
    · have := (hu p hp).2
      omega
    · have := hn p hp
      omega

/-- **The code of a closed word in a context.**  The code read off a closed word has the arcs
of the strand state of the word with the names of `inContext`. -/
theorem presents_inContext {s : Bool} (u v : List (Slice Label)) {nl : List (ℕ × Slice Label)}
    (hl : (nl.filterMap key).Nodup) (hlt : ∀ ng ∈ nl, ng.1 < 16)
    (hv : Valid s 0 (u ++ nl.map Prod.snd ++ v) 0) :
    Presents (boxNames (inContext u nl v)) (boxFlags ((inContext u nl v).map Prod.snd))
      (runWord (inContext u nl v) init) (diagramOfWord (u ++ nl.map Prod.snd ++ v)) := by
  have h := presents_diagramOfWord (s := s) (admissible_inContext u v hl hlt)
    (by rw [map_snd_inContext]; exact hv)
  exact Eq.mp (congrArg (Presents _ _ _) (congrArg diagramOfWord (map_snd_inContext u nl v))) h

/-- The number of points that hang below a valid list of slices named from `N` on. -/
theorem length_row_nameFrom {s : Bool} {c : ℕ} {u : List (Slice Label)} (N : ℕ)
    (hu : Valid s 0 u c) : (runWord (nameFrom N u) init).row.length = c :=
  length_row_run (by rw [map_snd_nameFrom]; exact hu) rfl


/-- The code read off a closed word that is cut in two has the arcs of the strand state of
the word with the names of `inContext`. -/
theorem presents_append {s : Bool} (u v : List (Slice Label)) (hv : Valid s 0 (u ++ v) 0) :
    Presents (boxNames (nameFrom 16 u ++ nameFrom (16 + u.length) v))
      (boxFlags ((nameFrom 16 u ++ nameFrom (16 + u.length) v).map Prod.snd))
      (runWord (nameFrom 16 u ++ nameFrom (16 + u.length) v) init) (diagramOfWord (u ++ v)) := by
  have h := presents_inContext (s := s) u v (nl := []) List.nodup_nil
    (fun _ h => absurd h List.not_mem_nil) (by simpa using hv)
  simpa [inContext] using h

/-- A valid list of slices that is cut in three. -/
theorem valid_middle {s : Bool} {a b : ℕ} {u l v : List (Slice Label)}
    (h : Valid s a (u ++ l ++ v) b) :
    ∃ c c', Valid s a u c ∧ Valid s c l c' ∧ Valid s c' v b := by
  obtain ⟨c', huv, hv⟩ := h.of_append
  obtain ⟨c, hu, hl⟩ := huv.of_append
  exact ⟨c, c', hu, hl, hv⟩

end Model

open Model

/-! ### The codes of closed words under the moves and the relations -/

/-- **The code read off a closed network is planar.** -/
theorem isPlanar_diagramOfWord {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0) :
    (diagramOfWord w).IsPlanar := by
  have hadm : Admissible (nameFrom 0 w) :=
    admissible_of_nodup_key (nodup_filterMap_key (by
      rw [map_fst_nameFrom]; exact List.nodup_range'))
  have hD := presents_diagramOfWord (s := s) hadm (by rw [map_snd_nameFrom]; exact h)
  rw [map_snd_nameFrom] at hD
  exact Presents.isPlanar hadm hD

/-- **The code of a closed network with at least one slice has a component.** -/
theorem numComponents_diagramOfWord_pos {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0)
    (hw : w ≠ []) : 0 < (diagramOfWord w).numComponentsB := by
  have hadm : Admissible (nameFrom 0 w) :=
    admissible_of_nodup_key (nodup_filterMap_key (by
      rw [map_fst_nameFrom]; exact List.nodup_range'))
  have hv : Valid s 0 ((nameFrom 0 w).map Prod.snd) 0 := by rw [map_snd_nameFrom]; exact h
  have hD := presents_diagramOfWord hadm hv
  have hne : nameFrom 0 w ≠ [] := fun e => hw (by rw [← map_snd_nameFrom 0 w, e]; rfl)
  rw [map_snd_nameFrom] at hD
  exact Presents.numComponents_pos hadm hne hv hD

/-- **Removing a zigzag does not change the code**, up to a relabelling. -/
theorem diagramOfWord_snake {s : Bool} {u v l : List (Slice Label)} (hl : Snake l)
    (h : Valid s 0 (u ++ l ++ v) 0) :
    (diagramOfWord (u ++ l ++ v)).Iso (diagramOfWord (u ++ v)) := by
  obtain ⟨c, c', hu, hlv, hv⟩ := valid_middle h
  obtain ⟨i, rfl | rfl⟩ := hl
  · obtain ⟨h1, h2, h3⟩ := hlv
    have h1' : i ≤ c := h1
    have h2' : i + 1 + 2 ≤ c - 0 + 2 := h2
    have h3' : c - 0 + 2 - 2 + 0 = c' := h3
    have h0 : Valid s 0 (u ++ v) 0 := hu.append (by
      have e : c = c' := by omega
      rw [e]; exact hv)
    have hD := presents_inContext u v (nl := [(1, Slice.cap i), (0, Slice.cup (i + 1))])
      (by simp [List.filterMap_cons]) (by simp) h
    have hD' := presents_append u v h0
    have hadm := admissible_inContext u v (nl := [(1, Slice.cap i), (0, Slice.cup (i + 1))])
      (by simp [List.filterMap_cons]) (by simp)
    have e1 : boxNames (inContext u [(1, Slice.cap i), (0, Slice.cup (i + 1))] v) =
        boxNames (nameFrom 16 u ++ nameFrom (16 + u.length) v) := by
      rw [boxNames_append, boxNames_append, boxNames_append]
      exact congrArg (· ++ _) (List.append_nil _)
    have e2 : boxFlags ((inContext u [(1, Slice.cap i), (0, Slice.cup (i + 1))] v).map Prod.snd) =
        boxFlags ((nameFrom 16 u ++ nameFrom (16 + u.length) v).map Prod.snd) := by
      rw [List.map_append, List.map_append, List.map_append, boxFlags_append, boxFlags_append,
        boxFlags_append]
      exact congrArg (· ++ _) (List.append_nil _)
    rw [e1, e2] at hD
    exact Presents.iso_snake false rfl hadm (by rw [length_row_nameFrom 16 hu]; omega) hD hD'
  · obtain ⟨h1, h2, h3⟩ := hlv
    have h1' : i + 1 ≤ c := h1
    have h3' : c - 0 + 2 - 2 + 0 = c' := h3
    have h0 : Valid s 0 (u ++ v) 0 := hu.append (by
      have e : c = c' := by omega
      rw [e]; exact hv)
    have hD := presents_inContext u v (nl := [(1, Slice.cap (i + 1)), (0, Slice.cup i)])
      (by simp [List.filterMap_cons]) (by simp) h
    have hD' := presents_append u v h0
    have hadm := admissible_inContext u v (nl := [(1, Slice.cap (i + 1)), (0, Slice.cup i)])
      (by simp [List.filterMap_cons]) (by simp)
    have e1 : boxNames (inContext u [(1, Slice.cap (i + 1)), (0, Slice.cup i)] v) =
        boxNames (nameFrom 16 u ++ nameFrom (16 + u.length) v) := by
      rw [boxNames_append, boxNames_append, boxNames_append]
      exact congrArg (· ++ _) (List.append_nil _)
    have e2 : boxFlags ((inContext u [(1, Slice.cap (i + 1)), (0, Slice.cup i)] v).map Prod.snd) =
        boxFlags ((nameFrom 16 u ++ nameFrom (16 + u.length) v).map Prod.snd) := by
      rw [List.map_append, List.map_append, List.map_append, boxFlags_append, boxFlags_append,
        boxFlags_append]
      exact congrArg (· ++ _) (List.append_nil _)
    rw [e1, e2] at hD
    exact Presents.iso_snake true rfl hadm (by rw [length_row_nameFrom 16 hu]; omega) hD hD'

/-- **A height exchange does not change the code**, up to a relabelling. -/
theorem diagramOfWord_exchange {s : Bool} {u v l l' : List (Slice Label)} (hl : Exchange l l')
    (h : Valid s 0 (u ++ l ++ v) 0) :
    (diagramOfWord (u ++ l ++ v)).Iso (diagramOfWord (u ++ l' ++ v)) := by
  have h' : Valid s 0 (u ++ l' ++ v) 0 := h.context fun _ _ => hl.valid
  obtain ⟨c, c', hu, hlv, hv⟩ := valid_middle h
  obtain ⟨g, t, d, rfl, rfl⟩ := hl
  obtain ⟨h1, h2, -⟩ := hlv
  have h1' := h1.pos_add_top_le
  have h2' := h2.pos_add_top_le
  have hrow : g.pos + g.top + d + Slice.top ((0, t) : Slice Label) ≤
      (runWord (nameFrom 16 u) init).row.length := by
    rw [length_row_nameFrom 16 hu]
    have e : Slice.top ((g.pos + g.bot + d, t) : Slice Label) =
        Slice.top ((0, t) : Slice Label) := by
      rcases t with (_ | _) | x <;> rfl
    have e' : Slice.pos ((g.pos + g.bot + d, t) : Slice Label) = g.pos + g.bot + d := rfl
    rw [e, e'] at h2'
    omega
  exact Presents.iso_exchange (ν₁ := 1) (ν₂ := 2) g t d
    (admissible_inContext u v (nl := [(1, g), (2, (g.pos + g.bot + d, t))])
      (nodup_filterMap_key (by simp)) (by simp)) hrow
    (presents_inContext u v (nl := [(1, g), (2, (g.pos + g.bot + d, t))])
      (nodup_filterMap_key (by simp)) (by simp) h)
    (presents_inContext u v (nl := [(2, (g.pos + g.top + d, t)), (1, g)])
      (nodup_filterMap_key (by simp)) (by simp) h')

/-- The slices of a box after a full turn, on the left (`b = false`) or on the right
(`b = true`), with names: the caps are named 1, 2, 3, 4 and the box 5. -/
def turnNames (b : Bool) (i : ℕ) (x : Label 2) : List (ℕ × Slice Label) :=
  (List.range 4).map (fun t => (1 + t,
      (Slice.cap (if b then i + 2 + t else i + t) : Slice Label))) ++
    (5, Slice.box (i + 4) x) :: (List.range 4).reverse.map (fun t =>
      (0, (Slice.cup (if b then i + t else i + 2 + t) : Slice Label)))

/-- **A full turn of a box does not change the code**, up to a relabelling. -/
theorem diagramOfWord_rotation {s : Bool} {u v l l' : List (Slice Label)}
    (hl : Rotation (fun _ => True) l l') (h : Valid s 0 (u ++ l ++ v) 0)
    (h' : Valid s 0 (u ++ l' ++ v) 0) :
    (diagramOfWord (u ++ l ++ v)).Iso (diagramOfWord (u ++ l' ++ v)) := by
  obtain ⟨c, c', hu, hlv, hv⟩ := valid_middle h
  obtain ⟨i, k, x, -, rfl, hl'⟩ := hl
  obtain rfl : k = 2 := by cases x <;> rfl
  have hi : i + 2 ≤ c := hlv.1.1
  have hrow : i + 2 ≤ (runWord (nameFrom 16 u) init).row.length := by
    rw [length_row_nameFrom 16 hu]; exact hi
  have hD := presents_inContext u v (nl := [(5, Slice.box i x)]) (by simp) (by simp) h
  have hk : ∀ b, (List.filterMap key (turnNames b i x)).Nodup := fun b => by
    cases b <;> simp [turnNames, List.filterMap_cons, List.range_succ]
  have hlt : ∀ b, ∀ ng ∈ turnNames b i x, ng.1 < 16 := fun b => by
    cases b <;> simp [turnNames, List.range_succ]
  have key : ∀ b, Valid s 0 (u ++ (turnNames b i x).map Prod.snd ++ v) 0 →
      (diagramOfWord (u ++ [Slice.box i x] ++ v)).Iso
        (diagramOfWord (u ++ (turnNames b i x).map Prod.snd ++ v)) := fun b hb =>
    Presents.iso_rotation (ν := 5) (μ := 1) x b rfl (admissible_inContext u v (hk b) (hlt b)) hrow
      hD (presents_inContext u v (hk b) (hlt b) hb)
  rcases hl' with rfl | rfl
  · exact key false h'
  · exact key true h'

/-- **A half turn of a box does not change the code**, up to a relabelling (relation (i),
first half). -/
theorem diagramOfWord_halfTurn {s : Bool} {u v : List (Slice Label)} (l : Label 2) (i : ℕ)
    (h : Valid s 0 (u ++ [Slice.box i l] ++ v) 0)
    (h' : Valid s 0 (u ++ (halfTurn l).map (Slice.shift i) ++ v) 0) :
    (diagramOfWord (u ++ [Slice.box i l] ++ v)).Iso
      (diagramOfWord (u ++ (halfTurn l).map (Slice.shift i) ++ v)) := by
  obtain ⟨c, c', hu, hlv, hv⟩ := valid_middle h
  have hi : i + 2 ≤ c := hlv.1.1
  exact Presents.iso_halfTurn (ν := 3) (μ₁ := 1) (μ₂ := 2) l
    (admissible_inContext u v (nl := [(1, Slice.cap i), (2, Slice.cap (i + 1)),
      (3, Slice.box (i + 2) l), (0, Slice.cup (i + 3)), (0, Slice.cup (i + 2))])
      (by simp [List.filterMap_cons]) (by simp))
    (by rw [length_row_nameFrom 16 hu]; exact hi)
    (presents_inContext u v (nl := [(3, Slice.box i l)]) (by simp) (by simp) h)
    (presents_inContext u v (nl := [(1, Slice.cap i), (2, Slice.cap (i + 1)),
      (3, Slice.box (i + 2) l), (0, Slice.cup (i + 3)), (0, Slice.cup (i + 2))])
      (by simp [List.filterMap_cons]) (by simp) h')

/-- **A box with its two right end points joined is a curl** (relation (iii)), positive for
`R` and negative for `Q`. -/
theorem diagramOfWord_curl_right {s : Bool} {u v : List (Slice Label)} (l : Label 2) (i : ℕ)
    (h : Valid s 0 (u ++ [Slice.cap (i + 1), Slice.box i l, Slice.cup (i + 1)] ++ v) 0)
    (h0 : Valid s 0 (u ++ v) 0) :
    PD.AddsCurl (decide (l = Label.R)) (diagramOfWord (u ++ v))
      (diagramOfWord (u ++ [Slice.cap (i + 1), Slice.box i l, Slice.cup (i + 1)] ++ v)) := by
  obtain ⟨c, c', hu, hlv, hv⟩ := valid_middle h
  have hi : i + 1 ≤ c := hlv.1
  exact Presents.addsCurl_right (ν := 2) (μ := 1) l
    (admissible_inContext u v (nl := [(1, Slice.cap (i + 1)), (2, Slice.box i l),
      (0, Slice.cup (i + 1))]) (by simp [List.filterMap_cons]) (by simp))
    (by rw [length_row_nameFrom 16 hu]; exact hi)
    (presents_inContext u v (nl := [(1, Slice.cap (i + 1)), (2, Slice.box i l),
      (0, Slice.cup (i + 1))]) (by simp [List.filterMap_cons]) (by simp) h)
    (presents_append u v h0)

/-- **A box with its two upper end points joined is a curl** (relation (iii)), positive for
`Q` and negative for `R`. -/
theorem diagramOfWord_curl_top {s : Bool} {u v : List (Slice Label)} (l : Label 2) (i : ℕ)
    (h : Valid s 0 (u ++ [Slice.cap i, Slice.box i l, Slice.cup (i + 1)] ++ v) 0)
    (h0 : Valid s 0 (u ++ v) 0) :
    PD.AddsCurl (decide (l = Label.Q)) (diagramOfWord (u ++ v))
      (diagramOfWord (u ++ [Slice.cap i, Slice.box i l, Slice.cup (i + 1)] ++ v)) := by
  obtain ⟨c, c', hu, hlv, hv⟩ := valid_middle h
  have hi : i + 1 + 2 ≤ c - 0 + 2 - 2 + 2 := hlv.2.2.1
  exact Presents.addsCurl_top (ν := 2) (μ := 1) l
    (admissible_inContext u v (nl := [(1, Slice.cap i), (2, Slice.box i l),
      (0, Slice.cup (i + 1))]) (by simp [List.filterMap_cons]) (by simp))
    (by rw [length_row_nameFrom 16 hu]; omega)
    (presents_inContext u v (nl := [(1, Slice.cap i), (2, Slice.box i l),
      (0, Slice.cup (i + 1))]) (by simp [List.filterMap_cons]) (by simp) h)
    (presents_append u v h0)

/-- **A closed string without boxes**, anywhere in a closed network, is one more component
without crossings. -/
theorem diagramOfWord_loop {s : Bool} {u v : List (Slice Label)} (i : ℕ)
    (h : Valid s 0 (u ++ [Slice.cap i, Slice.cup i] ++ v) 0) (h0 : Valid s 0 (u ++ v) 0) :
    (diagramOfWord (u ++ [Slice.cap i, Slice.cup i] ++ v)).Iso
      (diagramOfWord (u ++ v)).addLoop := by
  obtain ⟨c, c', hu, hlv, hv⟩ := valid_middle h
  have hi : i ≤ c := hlv.1
  exact Presents.iso_addLoop (μ := 1) (μ' := 0)
    (admissible_inContext u v (nl := [(1, Slice.cap i), (0, Slice.cup i)])
      (by simp [List.filterMap_cons]) (by simp))
    (by rw [length_row_nameFrom 16 hu]; exact hi)
    (presents_inContext u v (nl := [(1, Slice.cap i), (0, Slice.cup i)])
      (by simp [List.filterMap_cons]) (by simp) h)
    (presents_append u v h0)

/-- **Two boxes with different labels, one above the other, bound a bigon** (relation (i),
second half): the code of the network without the two boxes is the code with the bigon
removed. -/
theorem diagramOfWord_box_box {s : Bool} {u v : List (Slice Label)} {l l' : Label 2}
    (hl : l ≠ l') (i : ℕ) (h : Valid s 0 (u ++ [Slice.box i l, Slice.box i l'] ++ v) 0)
    (h0 : Valid s 0 (u ++ v) 0) :
    PD.AddsBigon (diagramOfWord (u ++ v))
      (diagramOfWord (u ++ [Slice.box i l, Slice.box i l'] ++ v)) := by
  obtain ⟨c, c', hu, hlv, hv⟩ := valid_middle h
  have hi : i + 2 ≤ c := hlv.1.1
  exact Presents.addsBigon_box_box (ν₁ := 1) (ν₂ := 2) hl
    (admissible_inContext u v (nl := [(1, Slice.box i l), (2, Slice.box i l')])
      (by simp) (by simp))
    (by rw [length_row_nameFrom 16 hu]; exact hi)
    (presents_inContext u v (nl := [(1, Slice.box i l), (2, Slice.box i l')])
      (by simp) (by simp) h)
    (presents_append u v h0)

/-- **Two boxes with different labels side by side, with their inner end points joined, bound a
bigon** (relation (ii)): the code of the network with a cup above a cap in their place is the
code with the bigon removed. -/
theorem diagramOfWord_beside {s : Bool} {u v : List (Slice Label)} {l l' : Label 2}
    (hl : l ≠ l') (i : ℕ)
    (h : Valid s 0 (u ++ [Slice.cap (i + 1), Slice.box i l, Slice.box (i + 2) l',
      Slice.cup (i + 1)] ++ v) 0)
    (h' : Valid s 0 (u ++ [Slice.cup i, Slice.cap i] ++ v) 0) :
    PD.AddsBigon (diagramOfWord (u ++ [Slice.cup i, Slice.cap i] ++ v))
      (diagramOfWord (u ++ [Slice.cap (i + 1), Slice.box i l, Slice.box (i + 2) l',
        Slice.cup (i + 1)] ++ v)) := by
  obtain ⟨c, c', hu, hlv, hv⟩ := valid_middle h'
  have hi : i + 2 ≤ c := hlv.1
  exact Presents.addsBigon_beside (ν₁ := 2) (ν₂ := 3) (μ := 1) (μ' := 4) hl
    (admissible_inContext u v (nl := [(1, Slice.cap (i + 1)), (2, Slice.box i l),
      (3, Slice.box (i + 2) l'), (0, Slice.cup (i + 1))]) (by simp [List.filterMap_cons]) (by simp))
    (admissible_inContext u v (nl := [(0, Slice.cup i), (4, Slice.cap i)])
      (by simp [List.filterMap_cons]) (by simp))
    (by rw [length_row_nameFrom 16 hu]; exact hi)
    (presents_inContext u v (nl := [(1, Slice.cap (i + 1)), (2, Slice.box i l),
      (3, Slice.box (i + 2) l'), (0, Slice.cup (i + 1))]) (by simp [List.filterMap_cons]) (by simp)
      h)
    (presents_inContext u v (nl := [(0, Slice.cup i), (4, Slice.cap i)])
      (by simp [List.filterMap_cons]) (by simp) h')

/-- **The two sides of relation (iv) differ by a third Reidemeister move**: a string is moved
across a crossing. -/
theorem diagramOfWord_triangle {s : Bool} {u v : List (Slice Label)} (i : ℕ)
    (h : Valid s 0 (u ++ [Slice.box i Label.Q, Slice.cap (i + 3), Slice.box (i + 2) Label.Q,
      Slice.cup (i + 1), Slice.box i Label.R] ++ v) 0)
    (h' : Valid s 0 (u ++ [Slice.cap (i + 3), Slice.box (i + 2) Label.Q, Slice.cup (i + 1),
      Slice.box i Label.R, Slice.cap (i + 3), Slice.box (i + 2) Label.R, Slice.cup (i + 1)] ++ v)
      0) :
    (diagramOfWord (u ++ [Slice.box i Label.Q, Slice.cap (i + 3), Slice.box (i + 2) Label.Q,
      Slice.cup (i + 1), Slice.box i Label.R] ++ v)).IsOmega3
      (diagramOfWord (u ++ [Slice.cap (i + 3), Slice.box (i + 2) Label.Q, Slice.cup (i + 1),
        Slice.box i Label.R, Slice.cap (i + 3), Slice.box (i + 2) Label.R, Slice.cup (i + 1)] ++
        v)) := by
  obtain ⟨c, c', hu, hlv, hv⟩ := valid_middle h
  have hi : i + 2 ≤ c := hlv.1.1
  have hi3 : i + 3 ≤ c - 2 + 2 := hlv.2.1
  exact Presents.isOmega3 (ν₁ := 1) (ν₂ := 2) (ν₃ := 3) (μ := 4) (μ' := 5)
    (admissible_inContext u v (nl := [(1, Slice.box i Label.Q), (4, Slice.cap (i + 3)),
      (2, Slice.box (i + 2) Label.Q), (0, Slice.cup (i + 1)), (3, Slice.box i Label.R)])
      (by simp [List.filterMap_cons]) (by simp))
    (admissible_inContext u v (nl := [(4, Slice.cap (i + 3)), (3, Slice.box (i + 2) Label.Q),
      (0, Slice.cup (i + 1)), (2, Slice.box i Label.R), (5, Slice.cap (i + 3)),
      (1, Slice.box (i + 2) Label.R), (0, Slice.cup (i + 1))])
      (by simp [List.filterMap_cons]) (by simp))
    (by rw [length_row_nameFrom 16 hu]; omega)
    (presents_inContext u v (nl := [(1, Slice.box i Label.Q), (4, Slice.cap (i + 3)),
      (2, Slice.box (i + 2) Label.Q), (0, Slice.cup (i + 1)), (3, Slice.box i Label.R)])
      (by simp [List.filterMap_cons]) (by simp) h)
    (presents_inContext u v (nl := [(4, Slice.cap (i + 3)), (3, Slice.box (i + 2) Label.Q),
      (0, Slice.cup (i + 1)), (2, Slice.box i Label.R), (5, Slice.cap (i + 3)),
      (1, Slice.box (i + 2) Label.R), (0, Slice.cup (i + 1))])
      (by simp [List.filterMap_cons]) (by simp) h')

end BMW

end PlanarAlgebraB
