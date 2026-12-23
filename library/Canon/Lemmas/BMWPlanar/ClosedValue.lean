/-
The values of Kauffman's invariant on the link diagrams of closed networks.
-/
import Canon.Lemmas.BMWPlanar.CodeMoves
import Canon.Lemmas.BMWPlanar.RelationWords
import Canon.Lemmas.LinkPoly.KauffmanExistence

/-!
# The values of Kauffman's invariant on the link diagrams of closed networks

The partition function of the planar algebra BMW is computed from the values `Λ(D)` of
Kauffman's invariant of regular isotopy, at the parameters `a`, `x` and the value
`δ = (a + a⁻¹) / x - 1` of a closed string, on the link diagrams of closed networks
(`PlanarAlgebraB.BMW.diagramOfWord`).  Here `Λ` is `LinkPoly.KauffmanDescent.value (-1) a x δ`,
over any commutative ring.  This file proves the properties of these values that do not involve
a relation of BMW:

* `PlanarAlgebraB.BMW.value_iso`, `value_curl`, `value_bigon`, `value_omega3`, `value_skein`,
  `value_addLoop`: the properties of the invariant on planar codes, in the form in which they are
  applied to the codes of networks.
* `PlanarAlgebraB.BMW.value_step`: the value is unchanged by the isotopy moves of closed networks.
* `PlanarAlgebraB.BMW.value_loop`, `PlanarAlgebraB.BMW.value_around`: a closed string beside or
  around a network that is not empty multiplies the value by `δ`.
* `PlanarAlgebraB.BMW.value_circle`: the value of the circle is one.
-/

namespace PlanarAlgebraB

namespace BMW

open Diagram LinkPoly LinkPoly.KauffmanDescent Model

variable {K : Type*} [CommRing K] (a x : Kˣ)

/-- The value of a closed string is the one for which Kauffman's invariant exists. -/
theorem delta_spec :
    (x : K) * (BMWAlgebraB.delta a x - -1) = (a : K) - -1 * ((a⁻¹ : Kˣ) : K) := by
  unfold BMWAlgebraB.delta
  linear_combination ((a : K) + ((a⁻¹ : Kˣ) : K)) * x.mul_inv

/-- The values of planar codes have the properties of the invariant. -/
theorem good_value (n : ℕ) : Good (-1) a (x : K) (BMWAlgebraB.delta a x) n :=
  good (by ring) (delta_spec a x) n

/-- Codes that differ by a relabelling have the same value. -/
theorem value_iso {D D' : PD} (hD : D.IsPlanar) (h : D.Iso D') :
    value (-1) a (x : K) (BMWAlgebraB.delta a x) D =
      value (-1) a (x : K) (BMWAlgebraB.delta a x) D' :=
  (good_value a x _).iso D D' hD le_rfl h

/-- A curl multiplies the value by `a` or by `a⁻¹`. -/
theorem value_curl {ε : Bool} {D D' : PD} (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (h : PD.AddsCurl ε D D') :
    value (-1) a (x : K) (BMWAlgebraB.delta a x) D' =
      (if ε then (a : K) else ((a⁻¹ : Kˣ) : K)) * value (-1) a (x : K) (BMWAlgebraB.delta a x) D :=
  (good_value a x _).curl ε D D' hD hD' le_rfl h

/-- A bigon between two strings, one above the other, does not change the value. -/
theorem value_bigon {D D' : PD} (hD : D.IsPlanar) (hD' : D'.IsPlanar) (h : PD.AddsBigon D D') :
    value (-1) a (x : K) (BMWAlgebraB.delta a x) D' =
      value (-1) a (x : K) (BMWAlgebraB.delta a x) D :=
  (good_value a x _).bigon D D' hD hD' le_rfl h

/-- A string moved across a crossing does not change the value. -/
theorem value_omega3 {D D' : PD} (hD : D.IsPlanar) (hD' : D'.IsPlanar) (h : PD.IsOmega3 D D') :
    value (-1) a (x : K) (BMWAlgebraB.delta a x) D =
      value (-1) a (x : K) (BMWAlgebraB.delta a x) D' := by
  rcases h with h | h
  · exact (good_value a x _).triangle D D' hD le_rfl h
  · exact ((good_value a x _).triangle D' D hD' le_rfl h).symm

/-- A circle without crossings beside a code that is not empty multiplies the value by the value
of a closed string. -/
theorem value_addLoop {D : PD} (hD : D.IsPlanar) (h : 0 < D.numComponentsB) :
    value (-1) a (x : K) (BMWAlgebraB.delta a x) D.addLoop =
      BMWAlgebraB.delta a x * value (-1) a (x : K) (BMWAlgebraB.delta a x) D :=
  (good_value a x _).loop D hD le_rfl h

/-- The relation of Kauffman between the values of a code, of the code with a crossing changed
and of the two codes without the crossing. -/
theorem value_skein {D : PD} (hD : D.IsPlanar) (c : D.Crossing) :
    value (-1) a (x : K) (BMWAlgebraB.delta a x) D +
        value (-1) a (x : K) (BMWAlgebraB.delta a x) (switch D c) =
      (x : K) * (value (-1) a (x : K) (BMWAlgebraB.delta a x) (D.resolve c false) +
        value (-1) a (x : K) (BMWAlgebraB.delta a x) (D.resolve c true)) := by
  rw [(good_value a x _).skein (by ring) exists_isStacking _ D hD rfl le_rfl c]
  ring

/-- **The value is unchanged by the isotopy moves of closed networks.** -/
theorem value_step (w w' : List (Slice Label)) (hw : Valid false 0 w 0)
    (hw' : Valid false 0 w' 0) (h : Step (fun _ => True) w w') :
    value (-1) a (x : K) (BMWAlgebraB.delta a x) (diagramOfWord w) =
      value (-1) a (x : K) (BMWAlgebraB.delta a x) (diagramOfWord w') := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  rcases h with ⟨hl, rfl⟩ | hl | hl
  · rw [List.append_nil]
    exact value_iso a x (isPlanar_diagramOfWord hw) (diagramOfWord_snake hl hw)
  · exact value_iso a x (isPlanar_diagramOfWord hw) (diagramOfWord_exchange hl hw)
  · exact value_iso a x (isPlanar_diagramOfWord hw) (diagramOfWord_rotation hl hw hw')

/-- **A closed string beside a network that is not empty** multiplies the value by the value of
a closed string. -/
theorem value_loop (u v : List (Slice Label)) (i c : ℕ) (hc : IsContext 0 u c i 0 v)
    (huv : u ++ v ≠ []) :
    value (-1) a (x : K) (BMWAlgebraB.delta a x)
        (diagramOfWord (u ++ [Slice.cap i, Slice.cup i] ++ v)) =
      BMWAlgebraB.delta a x *
        value (-1) a (x : K) (BMWAlgebraB.delta a x) (diagramOfWord (u ++ v)) := by
  obtain ⟨hu, hi, hs, hv⟩ := hc
  have h0 : Valid false 0 (u ++ v) 0 := hu.append hv
  have hi' : i ≤ c := hi
  have hl : Valid false c [(Slice.cap i : Slice Label), Slice.cup i] c :=
    ⟨hi', Nat.add_le_add_right hi' 2, rfl⟩
  have h : Valid false 0 (u ++ [Slice.cap i, Slice.cup i] ++ v) 0 := (hu.append hl).append hv
  rw [value_iso a x (isPlanar_diagramOfWord h) (diagramOfWord_loop i h h0)]
  exact value_addLoop a x (isPlanar_diagramOfWord h0) (numComponents_diagramOfWord_pos h0 huv)

/-- **The value of the circle is one.** -/
theorem value_circle :
    value (-1) a (x : K) (BMWAlgebraB.delta a x) (diagramOfWord [Slice.cap 0, Slice.cup 0]) =
      1 := by
  have h0 : (diagramOfWord [Slice.cap 0, Slice.cup 0]).numCrossings = 0 := by decide
  have h1 : (diagramOfWord [Slice.cap 0, Slice.cup 0]).loops = 1 := by decide
  rw [value_of_numCrossings_eq_zero _ a (x : K) _ h0,
    PD.numComponents_of_numCrossings_eq_zero _ h0, h1, pow_zero]

/-- **A string around a closed network adds a circle without crossings** to its code, up to a
relabelling. -/
theorem diagramOfWord_around {s : Bool} {w : List (Slice Label)} (h : Valid s 0 w 0) :
    (diagramOfWord (Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0]))).Iso
      (diagramOfWord w).addLoop := by
  have hnw : (nameFrom 16 w).map Prod.snd = w := map_snd_nameFrom 16 w
  have hsh : (shiftWord 1 (nameFrom 16 w)).map Prod.snd = w.map (Slice.shift 1) := by
    rw [shiftWord, List.map_map]
    conv_rhs => rw [← hnw, List.map_map]
    rfl
  have hfst : (shiftWord 1 (nameFrom 16 w)).map Prod.fst = List.range' 16 w.length := by
    rw [shiftWord, List.map_map, ← map_fst_nameFrom 16 w]
    rfl
  have hsnd : ((1, Slice.cap 0) :: shiftWord 1 (nameFrom 16 w) ++
      [(0, (Slice.cup 0 : Slice Label))]).map Prod.snd =
      Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0]) := by
    rw [List.cons_append, List.map_cons, List.map_append, hsh]
    rfl
  have hadm : Admissible ((1, Slice.cap 0) :: shiftWord 1 (nameFrom 16 w) ++
      [(0, (Slice.cup 0 : Slice Label))]) := by
    refine admissible_of_nodup_key (nodup_filterMap_key ?_)
    rw [List.cons_append, List.map_cons, List.map_append, hfst]
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_append, List.mem_range',
      List.mem_singleton, List.nodup_append, List.nodup_nil, List.not_mem_nil]
    refine ⟨?_, List.nodup_range', ⟨not_false, trivial⟩, ?_⟩
    · rintro (⟨j, -, hj⟩ | h0) <;> omega
    · rintro _ ⟨j, -, rfl⟩ _ rfl
      omega
  have hadm' : Admissible (nameFrom 16 w) :=
    admissible_of_nodup_key (nodup_filterMap_key (by
      rw [map_fst_nameFrom]; exact List.nodup_range'))
  have h1 : Valid (shade s 1) 1 (w.map (Slice.shift 1)) 1 := h.shift_left 1
  have hv : Valid (shade s 1) 0 (Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])) 0 :=
    ⟨Nat.le_refl 0, (h1.add_right 1).append ⟨Nat.le_refl 2, rfl⟩⟩
  have hD := presents_diagramOfWord (s := shade s 1) hadm (by rw [hsnd]; exact hv)
  have hD' := presents_diagramOfWord (s := s) hadm' (by rw [hnw]; exact h)
  rw [hsnd] at hD
  rw [hnw] at hD'
  exact Presents.iso_addLoop_around (by rw [hnw]; exact h) hadm (by rw [hsnd]; exact hD)
    (by rw [hnw]; exact hD')

/-- **A closed string around a network that is not empty** multiplies the value by the value of
a closed string. -/
theorem value_around (w : List (Slice Label)) (h : Valid true 0 w 0) (hw : w ≠ []) :
    value (-1) a (x : K) (BMWAlgebraB.delta a x)
        (diagramOfWord (Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0]))) =
      BMWAlgebraB.delta a x * value (-1) a (x : K) (BMWAlgebraB.delta a x) (diagramOfWord w) := by
  have h1 : Valid false 1 (w.map (Slice.shift 1)) 1 := h.shift_left 1
  have hv : Valid false 0 (Slice.cap 0 :: (w.map (Slice.shift 1) ++ [Slice.cup 0])) 0 :=
    ⟨Nat.le_refl 0, (h1.add_right 1).append ⟨Nat.le_refl 2, rfl⟩⟩
  rw [value_iso a x (isPlanar_diagramOfWord hv) (diagramOfWord_around h)]
  exact value_addLoop a x (isPlanar_diagramOfWord h) (numComponents_diagramOfWord_pos h hw)

end BMW

end PlanarAlgebraB
