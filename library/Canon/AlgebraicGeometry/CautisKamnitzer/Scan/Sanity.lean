/-
Tests for the scan of tangle diagrams.
-/
import Canon.AlgebraicGeometry.CautisKamnitzer.Scan

/-!
# Tests for the scan of tangle diagrams

The trefoils, a circle with a curl and a strand with a zigzag have the expected generators.  A
stack is scanned from the top, and reversed arrows change nothing.  The caps `g_n^i`, the cups
`f_n^i` and the crossings `t_n^i(l)` exist for the numbers of strands and the places that the source
allows.  Diagrams whose generators are those of a Reidemeister move of the type (0) or (II) are
isotopic to straight strands.
-/

namespace CautisKamnitzer.ScanSanity

open Diagram Diagram.Layered Piece TangleDiagram

variable {u m v : List Bool} {n i : ℕ} {l : TangleLayer}

/-! ### Values -/

/-- A closed braid of three equal crossings; the strand from the lower left passes over when `ov` is
true. -/
def trefoil (ov : Bool) : TangleDiagram [] [] :=
  ⟨[([], cup true, []), ([true], cup true, [false]), ([], cross true true ov, [false, false]),
    ([], cross true true ov, [false, false]), ([], cross true true ov, [false, false]),
    ([true], cap false, [false]), ([], cap false, [])], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The trefoils**: the caps `g_2^1` and `g_4^2`, three crossings `t_4^1` of the type one or of
the type two, and the cups `f_4^2` and `f_2^1`. -/
theorem scan_trefoil :
    (trefoil true).scan = [(.inl true, 2, 0), (.inl true, 4, 1), (.inr 0, 4, 0), (.inr 0, 4, 0),
        (.inr 0, 4, 0), (.inl false, 4, 1), (.inl false, 2, 0)] ∧
      (trefoil false).scan = [(.inl true, 2, 0), (.inl true, 4, 1), (.inr 1, 4, 0), (.inr 1, 4, 0),
        (.inr 1, 4, 0), (.inl false, 4, 1), (.inl false, 2, 0)] :=
  ⟨rfl, rfl⟩

/-- A circle with one crossing, whose strands point opposite ways. -/
def curledCircle (ov : Bool) : TangleDiagram [] [] :=
  ⟨[([], cup true, []), ([], cross true false ov, []), ([], cap true, [])], rfl, rfl, rfl, rfl⟩

/-- **The two circles with a curl** have crossings of the types three and four. -/
theorem scan_curledCircle :
    (curledCircle true).scan = [(.inl true, 2, 0), (.inr 2, 2, 0), (.inl false, 2, 0)] ∧
      (curledCircle false).scan = [(.inl true, 2, 0), (.inr 3, 2, 0), (.inl false, 2, 0)] :=
  ⟨rfl, rfl⟩

/-- A strand with a minimum and then a maximum to its right, or the other way round. -/
def zigzag : Bool → TangleDiagram [true] [true]
  | true => ⟨[([], cup true, [true]), ([true], cap true, [])], rfl, rfl, rfl⟩
  | false => ⟨[([true], cup false, []), ([], cap false, [true])], rfl, rfl, rfl⟩

/-- **The two sides of the move (0)**: `f_3^1 ∘ g_3^2` and `f_3^2 ∘ g_3^1`. -/
theorem scan_zigzag :
    (zigzag true).scan = [(.inl true, 3, 1), (.inl false, 3, 0)] ∧
      (zigzag false).scan = [(.inl true, 3, 0), (.inl false, 3, 1)] :=
  ⟨rfl, rfl⟩

/-- **A stack is scanned from the top**: the upper diagram comes first. -/
theorem scan_stack (T : TangleDiagram u m) (T' : TangleDiagram m v) :
    (T.stack T').scan = T'.scan ++ T.scan := by
  simp [scan, stack]

/-- A layer with all arrows reversed. -/
def reversed : TangleLayer → TangleLayer
  | (_, .inl f, _) => f.elim
  | (p, .inr (.inl x), q) => (p.map not, cap (!x), q.map not)
  | (p, .inr (.inr (.inl x)), q) => (p.map not, cup (!x), q.map not)
  | (p, .inr (.inr (.inr (x, y, ov))), q) => (p.map not, cross (!x) (!y) ov, q.map not)

/-- **Reversing all arrows changes nothing.** -/
theorem scan_reversed {u' v' : List Bool} {D : TangleDiagram u v} {D' : TangleDiagram u' v'}
    (h : D'.1 = D.1.map reversed) : D'.scan = D.scan := by
  have key (l : TangleLayer) : layerGenerator (reversed l) = layerGenerator l := by
    rcases l with ⟨p, f | x | x | ⟨x, y, o⟩, q⟩
    · exact f.elim
    · simp [reversed, layerGenerator, cap]
    · simp [reversed, layerGenerator, cup]
    · simp [reversed, layerGenerator, cross]
      decide +revert
  rw [scan, h, List.map_map, scan]
  exact congrArg _ (List.map_congr_left fun l _ => key l)

/-! ### Diagrams with given generators -/

theorem eq_cap_of_generator (h : layerGenerator l = (.inl true, n, i)) :
    ∃ p x q, l = (p, cap x, q) ∧ p.length = i ∧ p.length + 2 + q.length = n := by
  rcases l with ⟨p, f | x | x | ⟨x, y, o⟩, q⟩
  · exact f.elim
  all_goals simp [layerGenerator] at h
  exact ⟨p, x, q, rfl, h.2, h.1⟩

theorem eq_cup_of_generator (h : layerGenerator l = (.inl false, n, i)) :
    ∃ p x q, l = (p, cup x, q) ∧ p.length = i ∧ p.length + 2 + q.length = n := by
  rcases l with ⟨p, f | x | x | ⟨x, y, o⟩, q⟩
  · exact f.elim
  all_goals simp [layerGenerator] at h
  exact ⟨p, x, q, rfl, h.2, h.1⟩

theorem eq_cross_of_generator {t : Fin 4} (h : layerGenerator l = (.inr t, n, i)) :
    ∃ p x y o q, l = (p, cross x y o, q) ∧ p.length = i ∧ p.length + 2 + q.length = n ∧
      crossingType x y o = t := by
  rcases l with ⟨p, f | x | x | ⟨x, y, o⟩, q⟩
  · exact f.elim
  all_goals simp [layerGenerator] at h
  exact ⟨p, x, y, o, q, rfl, h.2.2, h.2.1, h.1⟩

/-- The layers of a diagram have the generators of its scan, from the bottom up. -/
theorem map_layerGenerator {D : TangleDiagram u v} {L : List ((Bool ⊕ Fin 4) × ℕ × ℕ)}
    (h : D.scan = L) : D.1.map layerGenerator = L.reverse := by
  rw [← h, scan, List.reverse_reverse]

/-- The layer of a diagram with one generator. -/
theorem exists_layer_of_scan {D : TangleDiagram u v} {g : (Bool ⊕ Fin 4) × ℕ × ℕ}
    (h : D.scan = [g]) : ∃ l, layerGenerator l = g ∧ l.dom opposite PEmpty.elim = u ∧
      l.cod opposite PEmpty.elim = v := by
  obtain ⟨ls, h'⟩ := D
  obtain ⟨l, ls, rfl, hl, hls⟩ := List.map_eq_cons_iff.1 (map_layerGenerator h)
  obtain rfl := List.map_eq_nil_iff.1 hls
  exact ⟨l, hl, h'.1.symm, h'.2⟩

/-- **The caps `g_n^i`** exist for `n - 2` ends at the top, `n` at the bottom and `1 ≤ i < n`. -/
theorem exists_scan_cap_iff {k m : ℕ} : (∃ (u v : List Bool) (D : TangleDiagram u v),
    u.length = m ∧ v.length = k ∧ D.scan = [(.inl true, n, i)]) ↔ m = n ∧ n = k + 2 ∧ i ≤ k := by
  constructor
  · rintro ⟨u, v, D, rfl, rfl, h⟩
    obtain ⟨l, hl, rfl, rfl⟩ := exists_layer_of_scan h
    obtain ⟨p, x, q, rfl, rfl, rfl⟩ := eq_cap_of_generator hl
    simp [Layer.dom, Layer.cod, Piece.dom, Piece.cod, cap]
    omega
  · rintro ⟨rfl, rfl, h⟩
    let p := List.replicate i true
    let q := List.replicate (k - i) true
    refine ⟨p ++ [false, true] ++ q, p ++ [] ++ q, ⟨[(p, cap true, q)], rfl, rfl⟩, ?_, ?_, ?_⟩
    · simp [p, q]
      omega
    · simp [p, q]
      omega
    · simp [scan, layerGenerator, cap, p, q]
      omega

/-- **The cups `f_n^i`** exist for `n` ends at the top, `n - 2` at the bottom and `1 ≤ i < n`. -/
theorem exists_scan_cup_iff {k m : ℕ} : (∃ (u v : List Bool) (D : TangleDiagram u v),
    u.length = k ∧ v.length = m ∧ D.scan = [(.inl false, n, i)]) ↔ m = n ∧ n = k + 2 ∧ i ≤ k := by
  constructor
  · rintro ⟨u, v, D, rfl, rfl, h⟩
    obtain ⟨l, hl, rfl, rfl⟩ := exists_layer_of_scan h
    obtain ⟨p, x, q, rfl, rfl, rfl⟩ := eq_cup_of_generator hl
    simp [Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup]
    omega
  · rintro ⟨rfl, rfl, h⟩
    let p := List.replicate i true
    let q := List.replicate (k - i) true
    refine ⟨p ++ [] ++ q, p ++ [true, false] ++ q, ⟨[(p, cup true, q)], rfl, rfl⟩, ?_, ?_, ?_⟩
    · simp [p, q]
      omega
    · simp [p, q]
      omega
    · simp [scan, layerGenerator, cup, p, q]
      omega

/-- **The crossings `t_n^i(l)`** of all four types exist for `n` ends on both sides and
`1 ≤ i < n`. -/
theorem exists_scan_cross_iff {k m : ℕ} {t : Fin 4} : (∃ (u v : List Bool) (D : TangleDiagram u v),
    u.length = k ∧ v.length = m ∧ D.scan = [(.inr t, n, i)]) ↔ k = n ∧ m = n ∧ i + 2 ≤ n := by
  constructor
  · rintro ⟨u, v, D, rfl, rfl, h⟩
    obtain ⟨l, hl, rfl, rfl⟩ := exists_layer_of_scan h
    obtain ⟨p, x, y, o, q, rfl, rfl, rfl, -⟩ := eq_cross_of_generator hl
    simp [Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross]
    omega
  · rintro ⟨rfl, rfl, h⟩
    obtain ⟨x, y, o, rfl⟩ : ∃ x y o, crossingType x y o = t := by decide +revert
    let p := List.replicate i true
    let q := List.replicate (m - i - 2) true
    refine ⟨p ++ [x, y] ++ q, p ++ [y, x] ++ q, ⟨[(p, cross x y o, q)], rfl, rfl⟩, ?_, ?_, ?_⟩
    · simp [p, q]
      omega
    · simp [p, q]
      omega
    · simp [scan, layerGenerator, cross, p, q]
      omega

/-! ### Reidemeister moves -/

theorem exists_append_singleton {p : List Bool} (h : p.length = i + 1) :
    ∃ p' x, p = p' ++ [x] ∧ p'.length = i := by
  rcases List.eq_nil_or_concat p with rfl | ⟨p', x, rfl⟩
  · simp at h
  · exact ⟨p', x, by simp, by simpa using h⟩

/-- A move between some straight strands is an isotopy. -/
theorem isotopic_of_whisker {D E : TangleDiagram u v} {M : List TangleLayer} {p q : List Bool}
    (hM : Move opposite PEmpty.elim PEmpty.elim M [] ∨ IsCurl M)
    (hD : D.1 = M.map (Layer.whisker p q)) (hE : E.scan = []) : D.Isotopic E := by
  have hE : E.1 = [] := List.map_eq_nil_iff.1 (map_layerGenerator hE)
  refine .rel _ _ (hM.imp (fun hM => ⟨[], [], M, [], p, q, hM, ?_, ?_⟩)
    fun hM => ⟨[], [], M, p, q, hM, ?_, ?_⟩) <;> simp [hD, hE]

/-- The two layers of a diagram with two generators. -/
theorem exists_layers_of_scan {D : TangleDiagram u v} {g g' : (Bool ⊕ Fin 4) × ℕ × ℕ}
    (h : D.scan = [g', g]) : ∃ l l', D.1 = [l, l'] ∧ layerGenerator l = g ∧ layerGenerator l' = g' ∧
      l.cod opposite PEmpty.elim = l'.dom opposite PEmpty.elim := by
  obtain ⟨ls, h'⟩ := D
  obtain ⟨l, ls, rfl, hl, hls⟩ := List.map_eq_cons_iff.1 (map_layerGenerator h)
  obtain ⟨l', ls, rfl, hl', hls⟩ := List.map_eq_cons_iff.1 hls
  obtain rfl := List.map_eq_nil_iff.1 hls
  exact ⟨l, l', rfl, hl, hl', h'.2.1⟩

/-- **The move (0)**: `f_n^i ∘ g_n^{i+1} = id = f_n^{i+1} ∘ g_n^i`. -/
theorem isotopic_of_scan_zigzag {D E : TangleDiagram u v}
    (hD : D.scan = [(.inl true, n, i + 1), (.inl false, n, i)] ∨
      D.scan = [(.inl true, n, i), (.inl false, n, i + 1)]) (hE : E.scan = []) : D.Isotopic E := by
  rcases hD with hD | hD <;> obtain ⟨l, l', hls, hl, hl', h⟩ := exists_layers_of_scan hD <;>
    obtain ⟨p, x, q, rfl, hp, -⟩ := eq_cup_of_generator hl <;>
    obtain ⟨p', y, q', rfl, hp', -⟩ := eq_cap_of_generator hl' <;>
    simp only [Layer.dom, Layer.cod, Piece.dom, Piece.cod, cup, cap] at h
  · obtain ⟨p', z, rfl, hz⟩ := exists_append_singleton hp'
    obtain ⟨rfl, h⟩ := List.append_inj (s₁ := p) (s₂ := p') (by simpa using h) (by omega)
    obtain ⟨rfl, rfl, rfl⟩ : x = z ∧ x = y ∧ q = y :: q' := by simpa using h
    exact isotopic_of_whisker (p := p) (q := q') (.inl (.inr (.inl ⟨x, rfl, rfl⟩)))
      (by simpa [Layer.whisker, cup, cap] using hls) hE
  · obtain ⟨p, z, rfl, hz⟩ := exists_append_singleton hp
    obtain ⟨rfl, h⟩ := List.append_inj (s₁ := p) (s₂ := p') (by simpa using h) (by omega)
    obtain ⟨rfl, rfl, rfl⟩ : z = !y ∧ x = y ∧ (!x) :: q = q' := by simpa using h
    exact isotopic_of_whisker (p := p) (q := q) (.inl (.inr (.inr (.inl ⟨x, rfl, rfl⟩))))
      (by simpa [Layer.whisker, cup, cap] using hls) hE

/-- Of two crossings of the types one and two the other strand is over. -/
theorem eq_not_of_crossingType {x y o o' : Bool} {t : Fin 4} (ht : t = 0 ∨ t = 1)
    (h : crossingType x y o = 1 - t) (h' : crossingType y x o' = t) : o' = !o := by
  subst h'
  decide +revert

/-- **The move (II)**: `t_n^i(2) ∘ t_n^i(1) = id = t_n^i(1) ∘ t_n^i(2)`. -/
theorem isotopic_of_scan_cross_cross {D E : TangleDiagram u v} {t : Fin 4} (ht : t = 0 ∨ t = 1)
    (hD : D.scan = [(.inr t, n, i), (.inr (1 - t), n, i)]) (hE : E.scan = []) : D.Isotopic E := by
  obtain ⟨l, l', hls, hl, hl', h⟩ := exists_layers_of_scan hD
  obtain ⟨p, x, y, o, q, rfl, hp, -, hxy⟩ := eq_cross_of_generator hl
  obtain ⟨p', x', y', o', q', rfl, hp', -, hxy'⟩ := eq_cross_of_generator hl'
  simp only [Layer.dom, Layer.cod, Piece.dom, Piece.cod, cross] at h
  obtain ⟨rfl, h⟩ := List.append_inj (s₁ := p) (s₂ := p') (by simpa using h) (by omega)
  obtain ⟨rfl, rfl, rfl⟩ : y = x' ∧ x = y' ∧ q = q' := by simpa using h
  obtain rfl := eq_not_of_crossingType ht hxy hxy'
  exact isotopic_of_whisker (p := p) (q := q)
    (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, y, o, rfl, rfl⟩)))))))
    (by simpa [Layer.whisker, cross] using hls) hE

end CautisKamnitzer.ScanSanity
