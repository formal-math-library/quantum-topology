import Canon.DefectTQFT.Bord.DefectData.Witnesses.Recursion
import Canon.Lemmas.DefectTQFT.Bord.Examples.LowDimensions
import Canon.Lemmas.FurtherTheory.GrayReadingRealise

/-!
# The circles around points of the plane

In dimension two the sphere around a point is a circle.  It lies in one phase or crosses lines one
after another, each crossing beginning in the phase where the one before ends, so it is given by a
phase or a cyclic word of signed lines.  The circles around lines in dimension three are of the
same kind, and the case of the plane follows from this one by raising all indices by one.

* `DefectTQFT.DefectDataSanity.junctionCircle s t a l`: the circle with the word `l`.
* `DefectTQFT.DefectDataSanity.exists_junctions`: these are all spheres around points, and two of
  them are isomorphic exactly when their words agree up to rotation.
-/

noncomputable section

open Finset

namespace DefectTQFT.DefectDataSanity

open StratifiedComplex
open _root_.FurtherTheory.DefectFold (circleOrder word_circleOrder label_circleSphere_zero)
open _root_.FurtherTheory.GrayRealise (isColoured_circleOrder)

section Letters

variable {α β : Type} {l l' : List (β × ℤˣ)}

/-- In the cyclic word `l` of signed letters with sources and targets each letter begins where the
one before it ends; a negative letter runs from its target to its source. -/
def IsComposable (s t : β → α) (l : List (β × ℤˣ)) : Prop :=
  ∀ i (hi : i < l.length), ∀ w ∈ l[(i + 1) % l.length]?,
    (if w.2 = 1 then s w.1 else t w.1) = if l[i].2 = 1 then t l[i].1 else s l[i].1

/-- The word read backwards, with the opposite signs. -/
def opposite (l : List (β × ℤˣ)) : List (β × ℤˣ) := (l.map fun p => (p.1, -p.2)).reverse

theorem opposite_opposite : opposite (opposite l) = l := by
  simp [opposite, List.map_reverse, Function.comp_def]

theorem isRotated_opposite_iff : opposite l ~r opposite l' ↔ l ~r l' := by
  have key : ∀ {m m' : List (β × ℤˣ)}, m ~r m' → opposite m ~r opposite m' := fun h =>
    (h.map _).reverse
  exact ⟨fun h => by simpa only [opposite_opposite] using key h, key⟩

end Letters

section Space

variable {L : Fin 4 → Type} {S Q : StratifiedComplex L 2} {s t : L 2 → L 3}

/-- Coloured circles are isomorphic exactly when their words agree up to rotation and, without
letters, they lie in the same region. -/
theorem equivalent_iff_word (C : CyclicOrder S) (C' : CyclicOrder Q) (h : C.IsColoured s t)
    (h' : C'.IsColoured s t) : Equivalent S Q ↔ C.word ~r C'.word ∧ (C.word = [] →
      S.label {C.vertex (C.size - 1), C.vertex C.size} =
        Q.label {C'.vertex (C'.size - 1), C'.vertex C'.size}) := by
  obtain ⟨a, ha, -, ⟨φ⟩⟩ := C.exists_chart h
  obtain ⟨a', ha', -, ⟨ψ⟩⟩ := C'.exists_chart h'
  refine ⟨fun ⟨e⟩ => ?_, fun ⟨hw, hl⟩ => C.equivalent_of_chart h ψ hw fun h0 =>
    (hl (List.isRotated_nil_iff.1 (h0 ▸ hw))).trans ha'⟩
  obtain ⟨K, -⟩ := φ.exists_spaceChart (isTame_middleSquare _ _ _ _)
  obtain ⟨K', -⟩ := ψ.exists_spaceChart (isTame_middleSquare _ _ _ _)
  obtain ⟨K'', -⟩ := K'.exists_comp_iso e (isTame_middleSquare _ _ _ _).isVolume
  obtain ⟨hr, hr'⟩ := SpaceChart.word_isRotated K K''
  exact ⟨hr, fun h0 => by rw [ha, ha', hr' h0]⟩

variable (s t) in
/-- The circle that crosses the surfaces of `l` in turn, at the vertices `0, 3, 6, …` and with their
signs, and lies in the region `a` if `l` is empty. -/
def surfaceCircle (a : L 3) (l : List (L 2 × ℤˣ)) : StratifiedComplex L 2 :=
  circleSphere (fun i : Fin l.length => l[i]) fun i => (l[i]?).elim a (DefectData₃.signedEnd t s)

variable (s t) in
/-- The vertices of this circle in the order of their numbers. -/
def surfaceOrder (a : L 3) (l : List (L 2 × ℤˣ)) : CyclicOrder (surfaceCircle s t a l) :=
  circleOrder _ _

variable {a a' : L 3} {l l' : List (L 2 × ℤˣ)}

theorem word_surfaceOrder : (surfaceOrder s t a l).word = opposite l := by
  refine (word_circleOrder _ _).trans (congrArg List.reverse (List.ext_getElem (by simp) ?_))
  simp

theorem mem_faces_surfaceCircle {u : Finset ℕ} : u ∈ (surfaceCircle s t a l).faces ↔
    ∃ v < 3 * max l.length 1, u = {v} ∨ u = {v, (v + 1) % (3 * max l.length 1)} :=
  isSome_circleLabel _ _ u

theorem surfaceCircle_surface {i : ℕ} (hi : i < l.length) :
    (surfaceCircle s t a l).label {3 * i} = some ⟨2, l[i].1⟩ ∧
      (surfaceCircle s t a l).orient {3 * i} = l[i].2 := by
  have hv : 3 * i < circleSize l.length := by
    have : circleSize l.length = 3 * max l.length 1 := rfl
    omega
  have h : 3 * i / 3 < l.length ∧ 3 * i % 3 = 0 := by omega
  refine ⟨(circleLabel_singleton _ _ hv).trans ?_, (isTop_circleSphere_wall _ _ hv h).trans ?_⟩
  · rw [circleVertexLabel, dif_pos h]
    simp
  · simp

/-- All other simplices lie in regions. -/
theorem exists_of_label_surfaceCircle {u : Finset ℕ} {y : L 2}
    (h : (surfaceCircle s t a l).label u = some ⟨2, y⟩) : ∃ i < l.length, u = {3 * i} := by
  obtain ⟨v, hv, rfl | rfl⟩ := mem_faces_surfaceCircle.1 (mem_faces.2 (Option.isSome_iff_exists.2
    ⟨_, h⟩))
  · have h' := (circleLabel_singleton _ _ hv).symm.trans h
    rw [circleVertexLabel] at h'
    split_ifs at h' with h0
    · exact ⟨v / 3, h0.1, by rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h0.2)]⟩
    · simp at h'
  · have h' := (circleLabel_edge _ _ hv).symm.trans h
    simp at h'

/-- The circle runs through its vertices in the order of their numbers. -/
theorem orient_edge_surfaceCircle {v : ℕ} (hv : v + 1 < 3 * max l.length 1) :
    (surfaceCircle s t a l).orient {v, v + 1} = 1 := by
  have h := orient_circleSphere_edge (fun i : Fin l.length => l[i])
    (fun i => (l[i]?).elim a (DefectData₃.signedEnd t s)) (i := v) (Nat.lt_of_succ_lt hv)
  rwa [Nat.mod_eq_of_lt (show v + 1 < circleSize l.length from hv), if_pos v.lt_succ_self] at h

theorem surfaceCircle_sides (hl : IsComposable s t l) (i : Fin l.length) :
    (l[(i + l.length - 1) % l.length]?).elim a (DefectData₃.signedEnd t s) =
        (if l[i].2 = 1 then s l[i].1 else t l[i].1) ∧
      (l[(i : ℕ)]?).elim a (DefectData₃.signedEnd t s) =
        (if l[i].2 = 1 then t l[i].1 else s l[i].1) := by
  have hn : 0 < l.length := i.pos
  have hm := Nat.mod_lt (i + l.length - 1) hn
  refine ⟨?_, by rw [List.getElem?_eq_getElem i.isLt]; rfl⟩
  rw [List.getElem?_eq_getElem hm, Option.elim_some]
  refine (hl _ hm l[i] ?_).symm
  rw [Nat.mod_add_mod, show (i : ℕ) + l.length - 1 + 1 = i + l.length by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  exact List.getElem?_eq_getElem i.isLt

theorem isColoured_surfaceOrder (hl : IsComposable s t l) :
    (surfaceOrder s t a l).IsColoured s t :=
  isColoured_circleOrder _ _ s t (surfaceCircle_sides hl)

/-- Without letters the circle lies in its region. -/
theorem label_surfaceCircle (hl : l = []) {u : Finset ℕ} (hu : u ∈ (surfaceCircle s t a l).faces) :
    (surfaceCircle s t a l).label u = some ⟨3, a⟩ := by
  subst hl
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hu
  exact hx.trans (congrArg some (label_circleSphere_zero _ _ hx))

theorem equivalent_surfaceCircle_iff (hl : IsComposable s t l) (hl' : IsComposable s t l') :
    Equivalent (surfaceCircle s t a l) (surfaceCircle s t a' l') ↔
      l ~r l' ∧ (l = [] → a = a') := by
  rw [equivalent_iff_word _ _ (isColoured_surfaceOrder hl) (isColoured_surfaceOrder hl'),
    word_surfaceOrder, word_surfaceOrder, isRotated_opposite_iff]
  refine and_congr_right fun hr => ?_
  rw [show opposite l = [] ↔ l = [] by simp [opposite]]
  refine forall_congr' fun h => ?_
  have key : ∀ {a m}, m = [] → (surfaceCircle s t a m).label
      {(surfaceOrder s t a m).vertex ((surfaceOrder s t a m).size - 1),
        (surfaceOrder s t a m).vertex (surfaceOrder s t a m).size} = some ⟨3, a⟩ := by
    intro a m hm
    have he := (surfaceOrder s t a m).edge_mem ((surfaceOrder s t a m).size - 1)
    rw [Nat.sub_add_cancel (surfaceOrder s t a m).size_pos] at he
    exact label_surfaceCircle hm he
  rw [key h, key (List.isRotated_nil_iff.1 (h ▸ hr).symm)]
  simp

variable {adj : ∀ i : Fin 3, L i.castSucc → ℤˣ → Class L (i + 1)}
  (hadj : ∀ y, adj 2 y 1 = Class.mk (twoPointSphere (s y) (t y)))

include hadj

/-- The circles of composable words are decorated spheres. -/
theorem isDefectSphere_surfaceCircle (hl : IsComposable s t l) :
    IsDefectSphere adj (i := 1) (surfaceCircle s t a l) :=
  isDefectSphere_circleSphere adj s t hadj (surfaceCircle_sides hl)

/-- Every decorated circle is that of a composable word. -/
theorem exists_equivalent_surfaceCircle (h : IsDefectSphere adj (i := 1) S) :
    ∃ a l, IsComposable s t l ∧ Equivalent S (surfaceCircle s t a l) := by
  obtain ⟨C⟩ := exists_cyclicOrder h hadj
  have hC : C.IsColoured s t := C.label_cases h.1 hadj
  have hR := C.isColoured_reverse hC
  obtain ⟨a, ha, -, -⟩ := C.exists_chart hC
  obtain ⟨b, hb, hchain, -⟩ := C.reverse.exists_chart hR
  have hex : ∀ i, ∃ u, S.reverse.label {C.reverse.vertex i, C.reverse.vertex (i + 1)} =
      some ⟨3, u⟩ := fun i => by
    rcases hR i with ⟨u, -, h1, -⟩ | ⟨y, -, h1, -⟩ <;> exact ⟨_, h1⟩
  choose reg hreg using hex
  have hb' : reg (C.reverse.size - 1) = b := by
    have := hreg (C.reverse.size - 1)
    rw [Nat.sub_add_cancel C.reverse.size_pos, hb] at this
    simpa using this.symm
  have hlast := C.reverse.bulkAfter_word_length hR hreg
  rw [hb'] at hlast
  have hl : IsComposable s t C.reverse.word := by
    intro i hi w hw
    have hi' : bulkAfter s t b C.reverse.word (i + 1) =
        if C.reverse.word[i].2 = 1 then t C.reverse.word[i].1 else s C.reverse.word[i].1 := by
      rw [bulkAfter, List.getElem?_eq_getElem hi]
      rfl
    refine (hchain _ w hw).trans (Eq.trans ?_ hi')
    rcases Nat.lt_or_ge (i + 1) C.reverse.word.length with h1 | h1
    · rw [Nat.mod_eq_of_lt h1]
    · rw [show i + 1 = C.reverse.word.length by omega, Nat.mod_self, hlast]
      rfl
  refine ⟨a, _, hl, (equivalent_iff_word C _ hC (isColoured_surfaceOrder hl)).2 ⟨?_, fun h0 => ?_⟩⟩
  · rw [word_surfaceOrder, CyclicOrder.word_reverse]
    exact (opposite_opposite (l := C.word)).symm ▸ List.IsRotated.refl _
  · have he := (surfaceOrder s t a C.reverse.word).edge_mem
      ((surfaceOrder s t a C.reverse.word).size - 1)
    rw [Nat.sub_add_cancel (surfaceOrder s t a C.reverse.word).size_pos] at he
    rw [ha, label_surfaceCircle (by rw [CyclicOrder.word_reverse, h0]; rfl) he]

end Space

section Plane

open _root_.FurtherTheory.PointDefects

/-- The labels `L` for the strata of positive dimension, and no labels of points. -/
def pointlessLabel (L : Fin 3 → Type) : Fin 4 → Type := Fin.cases PEmpty L

variable (D : DefectData.{0} 2)

/-- The data `D` for the strata of positive dimension, and no labels of points. -/
def pointless : DefectData.{0} 3 :=
  extend ⟨D, PEmpty, fun x => x.elim, fun x => x.elim, fun x => x.elim⟩

variable {D} {s t : D.Label 1 → D.Label 2} {a : D.Label 2} {l : List (D.Label 1 × ℤˣ)}

variable (s t a l) in
/-- The circle that crosses the lines of `l` in turn, at the vertices `0, 3, 6, …` and with their
signs, and lies in the phase `a` if `l` is empty. -/
def junctionCircle : StratifiedComplex D.Label 1 :=
  (exists_raise_eq (surfaceCircle (L := pointlessLabel D.Label) s t a l)).choose

variable (s t a l) in
theorem raise_junctionCircle :
    raise (L := (pointless D).Label) (junctionCircle s t a l) = surfaceCircle s t a l :=
  (exists_raise_eq (surfaceCircle (L := (pointless D).Label) s t a l)).choose_spec

theorem label_junctionCircle {u : Finset ℕ} {x : Σ i, D.Label i} :
    (junctionCircle s t a l).label u = some x ↔
      (surfaceCircle (L := (pointless D).Label) s t a l).label u = some ⟨x.1.succ, x.2⟩ :=
  (Option.map_injective (raiseLabel_injective (L := (pointless D).Label))).eq_iff.symm.trans
    (iff_of_eq (congrArg (fun K => K.label u = some ⟨x.1.succ, x.2⟩)
      (raise_junctionCircle s t a l)))

theorem orient_junctionCircle (u : Finset ℕ) : (junctionCircle s t a l).orient u =
    (surfaceCircle (L := (pointless D).Label) s t a l).orient u :=
  congrArg (fun K => K.orient u) (raise_junctionCircle s t a l)

/-- The circle of a word is a polygon with three edges for each letter, running through its vertices
in the order of their numbers.  It meets the lines of the letters at the vertices `0, 3, 6, …`, with
their signs. -/
theorem junctionCircle_polygon :
    (∀ u, u ∈ (junctionCircle s t a l).faces ↔
        ∃ v < 3 * max l.length 1, u = {v} ∨ u = {v, (v + 1) % (3 * max l.length 1)}) ∧
      (∀ v, v + 1 < 3 * max l.length 1 → (junctionCircle s t a l).orient {v, v + 1} = 1) ∧
      (∀ i (hi : i < l.length), (junctionCircle s t a l).label {3 * i} = some ⟨1, l[i].1⟩ ∧
        (junctionCircle s t a l).orient {3 * i} = l[i].2) ∧
      ∀ u y, (junctionCircle s t a l).label u = some ⟨1, y⟩ → ∃ i < l.length, u = {3 * i} := by
  refine ⟨fun u => ?_, fun v hv => (orient_junctionCircle _).trans (orient_edge_surfaceCircle hv),
    fun i hi => ?_, fun u y h => exists_of_label_surfaceCircle (label_junctionCircle.1 h)⟩
  · exact (iff_of_eq ((congrArg (u ∈ ·) (faces_raise (L := (pointless D).Label)).symm).trans
      (congrArg (u ∈ faces ·) (raise_junctionCircle s t a l)))).trans mem_faces_surfaceCircle
  · have h := surfaceCircle_surface (L := (pointless D).Label) (s := s) (t := t) (a := a) hi
    exact ⟨label_junctionCircle.2 h.1, (orient_junctionCircle _).trans h.2⟩

/-- Spheres around points of `D` are spheres around lines in one dimension more. -/
theorem isDefectSphere_raise_iff {S : StratifiedComplex D.Label 1} :
    IsDefectSphere (pointless D).adjacency (i := 1) (raise (L := (pointless D).Label) S) ↔
      IsDefectSphere D.adjacency (i := 0) S := by
  have h : ∀ v, IsModelledAt (pointless D).adjacency (raise (L := (pointless D).Label) S) v ↔
      IsModelledAt D.adjacency S v := fun v => isModelledAt_extendAdjacency_iff
  exact and_congr ⟨fun hS v hv => (h v).1 (hS v (faces_raise.superset hv)),
    fun hS v hv => (h v).2 (hS v (faces_raise.subset hv))⟩
    (exists_congr fun o => equivalent_underlying_raise_iff)

theorem adjacency_pointless (h : ∀ y, D.adjacency 1 y 1 =
    Class.mk (Witness.sidePair (m := 1) (s y) (t y))) (y : D.Label 1) :
    (pointless D).adjacency 2 y 1 =
      Class.mk (twoPointSphere (L := (pointless D).Label) (s y) (t y)) := by
  refine (congrArg (raiseClass (L := (pointless D).Label)) (h y)).trans (class_mk_eq_mk_iff.2
    (IsSignedPair.equivalent (fun σ => ?_)
      (isSignedPair_twoPointSphere (L := (pointless D).Label) (s y) (t y))))
  obtain ⟨l0, l1⟩ := Witness.label_sidePair (m := 1) (s y) (t y)
  obtain ⟨o0, o1⟩ := Witness.orient_sidePair (m := 1) (s y) (t y)
  have hv : ∀ w ∈ (raise (L := (pointless D).Label)
      (Witness.sidePair (m := 1) (s y) (t y))).vertices, w = 0 ∨ w = 1 := fun w hw =>
    Witness.mem_vertices_sidePair.1 (faces_raise.subset hw)
  have e0 := congrArg (Option.map (raiseLabel (L := (pointless D).Label))) l0
  have e1 := congrArg (Option.map (raiseLabel (L := (pointless D).Label))) l1
  rcases Int.units_eq_one_or σ with rfl | rfl
  · refine ⟨1, e1, o1, fun w hw ho => ?_⟩
    rcases hv w hw with rfl | rfl
    · exact absurd (o0.symm.trans ho) (by decide)
    · rfl
  · refine ⟨0, e0, o0, fun w hw ho => ?_⟩
    rcases hv w hw with rfl | rfl
    · rfl
    · exact absurd (o1.symm.trans ho) (by decide)

theorem equivalent_junctionCircle_iff {S : StratifiedComplex D.Label 1} :
    Equivalent S (junctionCircle s t a l) ↔
      Equivalent (raise (L := (pointless D).Label) S) (surfaceCircle s t a l) :=
  (equivalent_raise (L := (pointless D).Label)).symm.trans
    (iff_of_eq (congrArg (Equivalent _) (raise_junctionCircle s t a l)))

/-- The spheres around points of the plane are the circles of composable words. -/
theorem exists_junctions (D : DefectData.{0} 2) : ∃ s t : D.Label 1 → D.Label 2,
    (∀ y, D.adjacency 1 y 1 = Class.mk (Witness.sidePair (m := 1) (s y) (t y))) ∧
      (∀ a l, IsComposable s t l → IsDefectSphere D.adjacency (i := 0) (junctionCircle s t a l)) ∧
      (∀ S, IsDefectSphere D.adjacency (i := 0) S →
        ∃ a l, IsComposable s t l ∧ Equivalent S (junctionCircle s t a l)) ∧
      ∀ a a' l l', IsComposable s t l → IsComposable s t l' →
        (Equivalent (junctionCircle s t a l) (junctionCircle s t a' l') ↔
          l ~r l' ∧ (l = [] → a = a')) := by
  choose s t h h' using Witness.exists_sidePair (m := 1) D
  have hadj := adjacency_pointless h
  refine ⟨s, t, h, fun a l hl => ?_, fun S hS => ?_, fun a a' l l' hl hl' => ?_⟩
  · rw [← isDefectSphere_raise_iff, raise_junctionCircle]
    exact isDefectSphere_surfaceCircle hadj hl
  · obtain ⟨a, l, hl, he⟩ := exists_equivalent_surfaceCircle hadj (isDefectSphere_raise_iff.2 hS)
    exact ⟨a, l, hl, equivalent_junctionCircle_iff.2 he⟩
  · exact equivalent_junctionCircle_iff.trans
      ((iff_of_eq (congrArg (Equivalent · _) (raise_junctionCircle s t a l))).trans
        (equivalent_surfaceCircle_iff (L := (pointless D).Label) hl hl'))

end Plane

end DefectTQFT.DefectDataSanity

end
