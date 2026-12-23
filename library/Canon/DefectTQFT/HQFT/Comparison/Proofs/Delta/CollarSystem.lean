/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Delta.CollarCoord
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.GluedSystem

/-!
# The glued system of the four tetrahedra over the triangles of a closed pattern

Finitely many ordered triangles that are glued in pairs along their edges, with the orders kept,
make a space.  Over each of them stand the tetrahedron that stars it and those on its three sides,
those on the two sides of an edge glued along the triangle on it and its middle.  They make a
glued system on the part of the product with the line under the common largest height.  Its free
faces are the old triangles at the bottom and the triangles of the subdivision at the top.

## Main definitions

* `FieldTheoryResults.DeltaSurface.IsClosedPattern`: the triangles with their gluing and signs.
* `FieldTheoryResults.DeltaSurface.collarSpace`, `collarEnds`: the space and its two ends.
* `FieldTheoryResults.DeltaSurface.subdivisionCollar`: the system.

## Main results

* `FieldTheoryResults.DeltaSurface.isGlued_subdivisionCollar`: the system is glued.
* `FieldTheoryResults.DeltaSurface.collarCell_bottom`, `collarCell_top`: its free faces.
-/

open Set Function DefectTQFT
open Relation (EqvGen)
open FieldTheoryResults.Orbifold (spanMap spanMap_apply edgeTransfer edgeTransfer_self edgeTransfer_succAbove
  edgeTransfer_trans FaceStep systemOfGluing isGlued_systemOfGluing)

noncomputable section

namespace FieldTheoryResults.DeltaSurface

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- A point of an edge and the same point on the glued edge. -/
def EdgeStep (mate : Fin n × Fin 3 → Fin n × Fin 3)
    (z z' : Fin n × stdSimplex ℝ (Fin 3)) : Prop :=
  ∃ k q, z.2 = stdSimplex.map (Fin.succAbove k) q ∧
    z' = ((mate (z.1, k)).1, stdSimplex.map (mate (z.1, k)).2.succAbove q)

/-- **A closed pattern**: ordered triangles that cover the space and are glued in pairs along
their edges, keeping the orders and respecting the signs; nothing else is identified. -/
structure IsClosedPattern (tri : Fin n → C(stdSimplex ℝ (Fin 3), X)) (positive : Fin n → Bool)
    (mate : Fin n × Fin 3 → Fin n × Fin 3) : Prop where
  /-- The gluing is mutual. -/
  mate_mate : ∀ a, mate (mate a) = a
  /-- No edge is glued to itself. -/
  mate_ne : ∀ a, mate a ≠ a
  /-- Glued edges agree, end by end. -/
  tri_edge : ∀ a (q : stdSimplex ℝ (Fin 2)),
    tri a.1 (stdSimplex.map a.2.succAbove q) =
      tri (mate a).1 (stdSimplex.map (mate a).2.succAbove q)
  /-- Glued edges are run through in opposite senses. -/
  direction : ∀ a, (positive a.1 == decide (a.2 = 1)) =
    !(positive (mate a).1 == decide ((mate a).2 = 1))
  /-- Equal points are identified by the gluing. -/
  glued : ∀ z z', tri z.1 z.2 = tri z'.1 z'.2 → EqvGen (EdgeStep mate) z z'
  /-- The triangles cover the space. -/
  surjective : ∀ p, ∃ i x, tri i x = p

variable (tri : Fin n → C(stdSimplex ℝ (Fin 3), X)) (positive : Fin n → Bool)
  (mate : Fin n × Fin 3 → Fin n × Fin 3)

/-- The part of the product with the line from `0` to the largest height over a point. -/
def collarSpace : Set (X × ℝ) :=
  {z | ∃ i x, tri i x = z.1 ∧ 0 ≤ z.2 ∧ z.2 ≤ collarTop x}

/-- Its two ends. -/
def collarEnds : Set (collarSpace tri) :=
  {z | z.1.2 = 0 ∨ ∃ i x, tri i x = z.1.1 ∧ z.1.2 = collarTop x}

/-- The tetrahedra: over a triangle, the star and one for each side. -/
def collarIndex (n : ℕ) : Fin (n * 4) ≃ Fin n × Option (Fin 3) :=
  finProdFinEquiv.symm.trans ((Equiv.refl _).prodCongr (finSuccEquiv 3))

/-- A tetrahedron in the space. -/
def collarCell (a : Fin n × Option (Fin 3)) : C(stdSimplex ℝ (Fin 4), collarSpace tri) where
  toFun y := ⟨(tri a.1 (collarBase a.2 y), collarHeight a.2 y),
    a.1, collarBase a.2 y, rfl, collarHeight_mem a.2 y⟩
  continuous_toFun := Continuous.subtype_mk
    (((tri a.1).comp (collarBase a.2)).continuous.prodMk (continuous_collarHeight a.2)) _

/-- The signs of the tetrahedra. -/
def collarPositive : Fin n × Option (Fin 3) → Bool
  | (i, none) => positive i
  | (i, some m) => !(positive i == decide (m = 1))

/-- The gluing of the faces. -/
def collarMate : (Fin n × Option (Fin 3)) × Fin 4 → Option ((Fin n × Option (Fin 3)) × Fin 4)
  | ((i, none), j) => Fin.lastCases none (fun m => some ((i, some m), 3)) j
  | ((i, some m), j) => ![none, none, some (((mate (i, m)).1, some (mate (i, m)).2), 2),
      some ((i, none), m.castSucc)] j

variable {tri positive mate} (h : IsClosedPattern tri positive mate)

omit [TopologicalSpace X] in
/-- A step moves the weights by the transfer of the edge. -/
theorem exists_of_edgeStep {z z' : Fin n × stdSimplex ℝ (Fin 3)} (hz : EdgeStep mate z z') :
    ∃ k, z.2 k = 0 ∧ z'.1 = (mate (z.1, k)).1 ∧
      z'.2 = stdSimplex.map (edgeTransfer k (mate (z.1, k)).2) z.2 := by
  obtain ⟨k, q, hx, rfl⟩ := hz
  refine ⟨k, by rw [hx]; exact stdSimplex.map_succAbove_apply_self k q, rfl, ?_⟩
  rw [hx, stdSimplex.map_comp_apply]
  exact congrArg (fun f => stdSimplex.map f q) (funext fun l => (edgeTransfer_succAbove _ _ l).symm)

namespace IsClosedPattern

include h in
/-- A point of an edge, read in the neighbouring triangle. -/
theorem tri_transfer {i : Fin n} {x : stdSimplex ℝ (Fin 3)} {k : Fin 3} (hk : x k = 0) :
    tri i x = tri (mate (i, k)).1 (stdSimplex.map (edgeTransfer k (mate (i, k)).2) x) := by
  obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq k x hk
  rw [stdSimplex.map_comp_apply, h.tri_edge (i, k) q]
  exact congrArg (fun f => tri _ (stdSimplex.map f q))
    (funext fun l => (edgeTransfer_succAbove _ _ l).symm)

end IsClosedPattern

omit [TopologicalSpace X] in
/-- The top is a function on the space. -/
theorem collarTop_eq_of_eqvGen {z z' : Fin n × stdSimplex ℝ (Fin 3)}
    (e : EqvGen (EdgeStep mate) z z') : collarTop z.2 = collarTop z'.2 := by
  induction e with
  | rel z z' hz =>
    obtain ⟨k, -, -, hx⟩ := exists_of_edgeStep hz
    rw [hx, collarTop_map]
  | refl z => rfl
  | symm z z' _ ih => exact ih.symm
  | trans z z' z'' _ _ ih ih' => exact ih.trans ih'

include h in
/-- **The ends of the space**, read in any triangle. -/
theorem mem_collarEnds_iff (a : Fin n × Option (Fin 3)) (y : stdSimplex ℝ (Fin 4)) :
    collarCell tri a y ∈ collarEnds tri ↔
      collarHeight a.2 y = 0 ∨ collarHeight a.2 y = collarTop (collarBase a.2 y) := by
  refine or_congr Iff.rfl ⟨?_, fun e => ⟨a.1, _, rfl, e⟩⟩
  rintro ⟨i, x, hx, e⟩
  exact e.trans (collarTop_eq_of_eqvGen (h.glued (i, x) (a.1, _) hx))

/-- The tetrahedra agree on the face of the star opposite a corner. -/
theorem collar_star_eq_side (m : Fin 3) (q : stdSimplex ℝ (Fin 3)) :
    collarBase none (stdSimplex.map m.castSucc.succAbove q) =
        collarBase (some m) (stdSimplex.map (Fin.succAbove 3) q) ∧
      collarHeight none (stdSimplex.map m.castSucc.succAbove q) =
        collarHeight (some m) (stdSimplex.map (Fin.succAbove 3) q) := by
  set y := stdSimplex.map m.castSucc.succAbove q with hy
  set y' := stdSimplex.map (Fin.succAbove 3) q with hy'
  have a := fun l => stdSimplex.map_succAbove_apply m.castSucc q l
  have b := fun l => stdSimplex.map_succAbove_apply (3 : Fin 4) q l
  have az : y m.castSucc = 0 := stdSimplex.map_succAbove_apply_self m.castSucc q
  have bz : y' 3 = 0 := stdSimplex.map_succAbove_apply_self (3 : Fin 4) q
  rw [← hy] at a
  rw [← hy'] at b
  have e0 : y (m.succAbove 0).castSucc = y' 0 ∧ y (m.succAbove 1).castSucc = y' 1 ∧
      y 3 = y' 2 := by
    have key : ∀ m : Fin 3, m.castSucc.succAbove 0 = (m.succAbove 0).castSucc ∧
        m.castSucc.succAbove 1 = (m.succAbove 1).castSucc ∧ m.castSucc.succAbove 2 = 3 ∧
        (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧
        (3 : Fin 4).succAbove 2 = 2 := by decide
    obtain ⟨k₀, k₁, k₂, l₀, l₁, l₂⟩ := key m
    exact ⟨(congrArg y k₀.symm).trans ((a 0).trans ((b 0).symm.trans (congrArg y' l₀))),
      (congrArg y k₁.symm).trans ((a 1).trans ((b 1).symm.trans (congrArg y' l₁))),
      (congrArg y k₂.symm).trans ((a 2).trans ((b 2).symm.trans (congrArg y' l₂)))⟩
  refine ⟨stdSimplex.ext (funext fun r => (collarBase_star y r).trans ?_), ?_⟩
  · obtain ⟨c₀, c₁, c₂⟩ := collarBase_side y' m
    rcases Fin.eq_self_or_eq_succAbove m r with rfl | ⟨l, rfl⟩
    · rw [c₀, az, e0.2.2, zero_add]
    · fin_cases l
      · show y (m.succAbove 0).castSucc + _ = collarBase (some m) y' (m.succAbove 0)
        rw [c₁, bz, e0.1, e0.2.2]; simp
      · show y (m.succAbove 1).castSucc + _ = collarBase (some m) y' (m.succAbove 1)
        rw [c₂, bz, e0.2.1, e0.2.2]; simp
  · simp only [collarHeight, bz, e0.2.2, add_zero]

/-- The tetrahedra on the two sides of an edge agree on the triangle on it and its middle. -/
theorem collar_side_eq_side {m : Fin 3} (m' : Fin 3) {y : stdSimplex ℝ (Fin 4)} (hy : y 2 = 0) :
    collarBase (some m) y m = 0 ∧
      collarBase (some m') y = stdSimplex.map (edgeTransfer m m') (collarBase (some m) y) ∧
      collarHeight (some m') y = collarHeight (some m) y := by
  obtain ⟨c₀, c₁, c₂⟩ := collarBase_side y m
  obtain ⟨d₀, d₁, d₂⟩ := collarBase_side y m'
  refine ⟨by rw [c₀, hy, zero_div], stdSimplex.ext (funext fun r => ?_), rfl⟩
  refine Eq.trans ?_ (map_perm_apply (edgeTransfer m m') _ r).symm
  rcases Fin.eq_self_or_eq_succAbove m' r with rfl | ⟨l, rfl⟩
  · rw [(Equiv.symm_apply_eq _).2 (edgeTransfer_self m r).symm, c₀, d₀]
  · rw [(Equiv.symm_apply_eq _).2 (edgeTransfer_succAbove m m' l).symm]
    fin_cases l
    · exact d₁.trans c₁.symm
    · exact d₂.trans c₂.symm

/-- Steps between tetrahedra named by triangle and side. -/
abbrev CollarStep (mate : Fin n × Fin 3 → Fin n × Fin 3)
    (z z' : (Fin n × Option (Fin 3)) × stdSimplex ℝ (Fin 4)) : Prop :=
  ∃ j j' q, collarMate mate (z.1, j) = some (z'.1, j') ∧ z.2 = stdSimplex.map (Fin.succAbove j) q ∧
    z'.2 = stdSimplex.map (Fin.succAbove j') q

omit [TopologicalSpace X] in
theorem eqvGen_side_star {i : Fin n} {m : Fin 3} {y' : stdSimplex ℝ (Fin 4)} (hy : y' 3 = 0) :
    ∃ y, collarBase none y = collarBase (some m) y' ∧
      collarHeight none y = collarHeight (some m) y' ∧
      EqvGen (CollarStep mate) ((i, some m), y') ((i, none), y) := by
  obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq 3 y' hy
  exact ⟨_, (collar_star_eq_side m q).1, (collar_star_eq_side m q).2,
    .rel _ _ ⟨3, m.castSucc, q, rfl, rfl, rfl⟩⟩

omit [TopologicalSpace X] in
/-- Points of one triangle and height are glued. -/
theorem eqvGen_same {i : Fin n} {p p' : Option (Fin 3)} {y y' : stdSimplex ℝ (Fin 4)}
    (hb : collarBase p y = collarBase p' y') (hh : collarHeight p y = collarHeight p' y') :
    EqvGen (CollarStep mate) ((i, p), y) ((i, p'), y') := by
  rcases eq_or_ne p p' with rfl | hne
  · rw [collar_injective hb hh]
    exact .refl _
  have key : ∀ {m : Fin 3} {y y' : stdSimplex ℝ (Fin 4)},
      collarBase none y = collarBase (some m) y' →
      collarHeight none y = collarHeight (some m) y' → y' 3 = 0 →
      EqvGen (CollarStep mate) ((i, some m), y') ((i, none), y) := by
    intro m y y' hb hh hz
    obtain ⟨u, hu, hu', e⟩ := eqvGen_side_star (mate := mate) (i := i) (m := m) hz
    rwa [collar_injective (hb.trans hu.symm) (hh.trans hu'.symm)]
  match p, p', hne with
  | none, none, hne => exact absurd rfl hne
  | none, some m, _ => exact .symm _ _ (key hb hh (collar_eq_star_side hb hh).1)
  | some m, none, _ => exact key hb.symm hh.symm (collar_eq_star_side hb.symm hh.symm).1
  | some m, some m', hne =>
    obtain ⟨hz, hz'⟩ := collar_eq_side_side (fun e => hne (congrArg some e)) hb hh
    obtain ⟨u, hu, hu', e⟩ := eqvGen_side_star (mate := mate) (i := i) (m := m) hz
    exact .trans _ _ _ e (.symm _ _ (key (hu.trans hb) (hu'.trans hh) hz'))

/-- Over a point of an edge every height occurs on the triangle on the edge and its middle. -/
theorem exists_side_eq {x : stdSimplex ℝ (Fin 3)} {m : Fin 3} (hx : x m = 0) {t : ℝ}
    (h₀ : 0 ≤ t) (h₁ : t ≤ collarTop x) :
    ∃ y, y 2 = 0 ∧ collarBase (some m) y = x ∧ collarHeight (some m) y = t := by
  have hle : ∀ r, x m ≤ x r := fun r => by rw [hx]; exact stdSimplex.zero_le x r
  rw [le_collarTop x m (hle _) (hle _), hx] at h₁
  have hs := DefectTQFT.SurgeryHQFT.OpenBook.Model.sum_simplex x
  have hsum : x (m.succAbove 0) + x (m.succAbove 1) = 1 := by
    fin_cases m <;>
      simp [Fin.succAbove, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at hx ⊢ <;> linarith
  have ha := min_le_left (x (m.succAbove 0)) (x (m.succAbove 1))
  have hb := min_le_right (x (m.succAbove 0)) (x (m.succAbove 1))
  have hmem : ![x (m.succAbove 0) - t / 2, x (m.succAbove 1) - t / 2, 0, t] ∈
      stdSimplex ℝ (Fin 4) := by
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_four]; linarith
  obtain ⟨c₀, c₁, c₂⟩ := collarBase_side ⟨_, hmem⟩ m
  refine ⟨⟨_, hmem⟩, rfl, stdSimplex.ext (funext fun r => ?_), by simp [collarHeight, mk_apply]⟩
  simp only [mk_apply] at c₀ c₁ c₂
  rcases Fin.eq_self_or_eq_succAbove m r with rfl | ⟨l, rfl⟩
  · exact c₀.trans (by simp [hx])
  · fin_cases l
    · exact c₁.trans (by simp)
    · exact c₂.trans (by simp)

include h in
/-- **Equal points are glued.** -/
theorem eqvGen_of_collarCell_eq {a a' : Fin n × Option (Fin 3)} {y y' : stdSimplex ℝ (Fin 4)}
    (e : collarCell tri a y = collarCell tri a' y') :
    EqvGen (CollarStep mate) (a, y) (a', y') := by
  have e₁ : tri a.1 (collarBase a.2 y) = tri a'.1 (collarBase a'.2 y') :=
    congrArg (fun z : collarSpace tri => z.1.1) e
  have e₂ : collarHeight a.2 y = collarHeight a'.2 y' :=
    congrArg (fun z : collarSpace tri => z.1.2) e
  suffices key : ∀ z z', EqvGen (EdgeStep mate) z z' → ∀ (p p' : Option (Fin 3))
      (y y' : stdSimplex ℝ (Fin 4)), collarBase p y = z.2 → collarBase p' y' = z'.2 →
      collarHeight p y = collarHeight p' y' →
      EqvGen (CollarStep mate) ((z.1, p), y) ((z'.1, p'), y') from
    key (a.1, collarBase a.2 y) (a'.1, collarBase a'.2 y') (h.glued _ _ e₁) a.2 a'.2 y y' rfl rfl e₂
  intro z z' hz
  induction hz with
  | rel z z' hz =>
    intro p p' y y' hy hy' ht
    obtain ⟨k, hk, hi, hx⟩ := exists_of_edgeStep hz
    obtain ⟨hm, hm'⟩ := collarHeight_mem p y
    rw [hy] at hm'
    obtain ⟨u, hu, hu₁, hu₂⟩ := exists_side_eq hk hm hm'
    obtain ⟨-, hside, hheight⟩ :=
      collar_side_eq_side (m := k) (mate (z.1, k)).2 hu
    refine .trans _ _ _ (eqvGen_same (hy.trans hu₁.symm) hu₂.symm) ?_
    obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq 2 u hu
    refine .trans _ _ _ (.rel _ ((( mate (z.1, k)).1, some (mate (z.1, k)).2),
      stdSimplex.map (Fin.succAbove 2) q) ⟨2, 2, q, rfl, rfl, rfl⟩) ?_
    rw [hi]
    exact eqvGen_same (hside.trans (by rw [hu₁, ← hx, hy'])) ((hheight.trans hu₂).trans ht)
  | refl z =>
    intro p p' y y' hy hy' ht
    exact eqvGen_same (hy.trans hy'.symm) ht
  | symm z z' _ ih =>
    intro p p' y y' hy hy' ht
    exact .symm _ _ (ih p' p y' y hy' hy ht.symm)
  | trans z z' z'' e₁ e₂ ih₁ ih₂ =>
    intro p p' y y' hy hy' ht
    obtain ⟨hm, hm'⟩ := collarHeight_mem p y
    rw [hy, collarTop_eq_of_eqvGen e₁] at hm'
    obtain ⟨s, u, hu, hu'⟩ := exists_collar_eq z'.2 _ hm hm'
    exact .trans _ _ _ (ih₁ p s y u hy hu hu'.symm) (ih₂ s p' u y' hu hy' (hu'.trans ht))

include h in
theorem collarMate_symm (a b : (Fin n × Option (Fin 3)) × Fin 4)
    (e : collarMate mate a = some b) : collarMate mate b = some a := by
  obtain ⟨⟨i, _ | m⟩, j⟩ := a
  · induction j using Fin.lastCases with
    | last => simp only [collarMate, Fin.lastCases_last, reduceCtorEq] at e
    | cast m =>
      simp only [collarMate, Fin.lastCases_castSucc, Option.some.injEq] at e
      subst e
      rfl
  · fin_cases j
    · simp [collarMate] at e
    · simp [collarMate] at e
    · simp [collarMate] at e
      subst e
      simp [collarMate, h.mate_mate]
    · simp [collarMate] at e
      subst e
      simp [collarMate]

include h in
theorem collarMate_ne (a : (Fin n × Option (Fin 3)) × Fin 4) : collarMate mate a ≠ some a := by
  obtain ⟨⟨i, _ | m⟩, j⟩ := a
  · induction j using Fin.lastCases <;>
      simp only [collarMate, Fin.lastCases_last, Fin.lastCases_castSucc] <;> simp
  · intro e
    fin_cases j <;> simp [collarMate] at e
    exact h.mate_ne (i, m) (Prod.ext e.1 e.2)

include h in
theorem collarCell_face (a b : (Fin n × Option (Fin 3)) × Fin 4)
    (e : collarMate mate a = some b) (q : stdSimplex ℝ (Fin 3)) :
    collarCell tri a.1 (stdSimplex.map a.2.succAbove q) =
      collarCell tri b.1 (stdSimplex.map b.2.succAbove q) := by
  have star : ∀ (i : Fin n) (m : Fin 3),
      collarCell tri (i, none) (stdSimplex.map m.castSucc.succAbove q) =
        collarCell tri (i, some m) (stdSimplex.map (Fin.succAbove 3) q) := fun i m =>
    Subtype.ext (Prod.ext (congrArg (tri i) (collar_star_eq_side m q).1)
      (collar_star_eq_side m q).2)
  obtain ⟨⟨i, _ | m⟩, j⟩ := a
  · induction j using Fin.lastCases with
    | last => simp only [collarMate, Fin.lastCases_last, reduceCtorEq] at e
    | cast m =>
      simp only [collarMate, Fin.lastCases_castSucc, Option.some.injEq] at e
      subst e
      exact star i m
  · fin_cases j
    · simp [collarMate] at e
    · simp [collarMate] at e
    · simp [collarMate] at e
      subst e
      obtain ⟨hz, hb, hh⟩ := collar_side_eq_side (m := m) (mate (i, m)).2
        (stdSimplex.map_succAbove_apply_self (2 : Fin 4) q)
      exact Subtype.ext (Prod.ext ((h.tri_transfer hz).trans (congrArg _ hb.symm)) hh.symm)
    · simp [collarMate] at e
      subst e
      exact (star i m).symm

include h in
theorem collar_direction (a b : (Fin n × Option (Fin 3)) × Fin 4)
    (e : collarMate mate a = some b) :
    (collarPositive positive a.1 == DualModel.isUpper a.2) =
      !(collarPositive positive b.1 == DualModel.isUpper b.2) := by
  have star : ∀ (P : Bool) (m : Fin 3), (P == DualModel.isUpper m.castSucc) =
      !((!(P == decide (m = 1))) == DualModel.isUpper 3) := by
    simp only [DualModel.isUpper]
    decide
  obtain ⟨⟨i, _ | m⟩, j⟩ := a
  · induction j using Fin.lastCases with
    | last => simp only [collarMate, Fin.lastCases_last, reduceCtorEq] at e
    | cast m =>
      simp only [collarMate, Fin.lastCases_castSucc, Option.some.injEq] at e
      subst e
      exact star (positive i) m
  · fin_cases j
    · simp [collarMate] at e
    · simp [collarMate] at e
    · simp [collarMate] at e
      subst e
      have d := h.direction (i, m)
      simp only [collarPositive, DualModel.isUpper]
      dsimp only at d
      rw [d]
      simp
    · simp [collarMate] at e
      subst e
      simp only [collarPositive]
      rw [star (positive i) m, Bool.not_not]
      rfl

include h in
/-- **The free open faces make the ends.** -/
theorem collar_mem_boundary (a : Fin n × Option (Fin 3)) (y : stdSimplex ℝ (Fin 4))
    (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) :
    collarCell tri a y ∈ collarEnds tri ↔ ∃ j, y j = 0 ∧ collarMate mate (a, j) = none := by
  obtain ⟨i, p⟩ := a
  obtain ⟨hbot, htop⟩ := collarHeight_eq_iff p y hy
  rw [mem_collarEnds_iff h, hbot, htop]
  cases p with
  | none =>
    simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false]
    refine ⟨fun e => ⟨3, e, rfl⟩, ?_⟩
    rintro ⟨j, hj, e⟩
    induction j using Fin.lastCases with
    | last => exact hj
    | cast m => simp [collarMate] at e
  | some m =>
    simp only [reduceCtorEq, false_and, ne_eq, not_false_eq_true, true_and, false_or]
    refine ⟨fun e => e.elim (fun e => ⟨0, e, rfl⟩) fun e => ⟨1, e, rfl⟩, ?_⟩
    rintro ⟨j, hj, e⟩
    fin_cases j <;> simp [collarMate] at e
    exacts [.inl hj, .inr hj]

theorem collarCell_surjective (z : collarSpace tri) : ∃ a y, collarCell tri a y = z := by
  obtain ⟨⟨p, t⟩, i, x, hx, h₀, h₁⟩ := z
  obtain ⟨s, y, hy, hy'⟩ := exists_collar_eq x t h₀ h₁
  exact ⟨(i, s), y, Subtype.ext (Prod.ext ((congrArg (tri i) hy).trans hx) hy')⟩

/-- **The system of the four tetrahedra over the triangles of a closed pattern.** -/
def subdivisionCollar : TetraSystem (collarSpace tri) (collarEnds tri) :=
  systemOfGluing (fun t => collarCell tri (collarIndex n t))
    (fun t => collarPositive positive (collarIndex n t))
    (fun a => (collarMate mate (collarIndex n a.1, a.2)).map
      fun b => ((collarIndex n).symm b.1, b.2))
    (fun a b e => by
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e
      simp [collarMate_symm h _ _ hc])
    (fun a e => by
      obtain ⟨c, hc, e'⟩ := Option.map_eq_some_iff.1 e
      refine collarMate_ne h _ (hc.trans (congrArg some ?_))
      rw [← e']; simp)
    (fun a b e => by
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e
      simpa using collarCell_face h _ _ hc)
    (fun a b e => by
      obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 e
      simpa using collar_direction h _ _ hc)
    (fun x x' e => by
      have key := eqvGen_of_collarCell_eq h e
      suffices H : ∀ z z', EqvGen (CollarStep mate) z z' → EqvGen _
          ((collarIndex n).symm z.1, z.2) ((collarIndex n).symm z'.1, z'.2) by
        simpa using H _ _ key
      intro z z' hz
      induction hz with
      | rel z z' hz =>
        obtain ⟨j, j', q, hm, h₁, h₂⟩ := hz
        exact .rel _ _ ⟨j, j', q, by simp [hm], h₁, h₂⟩
      | refl z => exact .refl _
      | symm z z' _ ih => exact .symm _ _ ih
      | trans z z' z'' _ _ ih ih' => exact .trans _ _ _ ih ih')
    (fun z => by
      obtain ⟨a, y, e⟩ := collarCell_surjective z
      exact ⟨(collarIndex n).symm a, y, by simpa using e⟩)
    (fun t y hy => by
      rw [collar_mem_boundary h _ y hy]
      simp)

/-- The system is glued. -/
theorem isGlued_subdivisionCollar : (subdivisionCollar h).IsGlued :=
  by apply isGlued_systemOfGluing

/-- The free face at the bottom is the old triangle, with its order. -/
theorem collarCell_bottom (i : Fin n) (q : stdSimplex ℝ (Fin 3)) :
    (collarCell tri (i, none) (stdSimplex.map (Fin.succAbove 3) q) : X × ℝ) = (tri i q, 0) := by
  refine Prod.ext (congrArg (tri i) (stdSimplex.ext (funext fun r => ?_)))
    (stdSimplex.map_succAbove_apply_self (3 : Fin 4) q)
  have z : stdSimplex.map (Fin.succAbove 3) q (3 : Fin 4) = 0 :=
    stdSimplex.map_succAbove_apply_self (3 : Fin 4) q
  have key : ∀ r : Fin 3, r.castSucc = (3 : Fin 4).succAbove r := by decide
  rw [collarBase_star, z, zero_div, add_zero, key]
  exact stdSimplex.map_succAbove_apply (3 : Fin 4) q r

/-- The free faces at the top are the triangles of the subdivision: the corner at the end `s` of a
side, the centre and the middle of the side. -/
theorem collarCell_top (i : Fin n) (m : Fin 3) (s : Fin 2) (q : stdSimplex ℝ (Fin 3)) :
    (collarCell tri (i, some m) (stdSimplex.map ((![1, 0] : Fin 2 → Fin 4) s).succAbove q) :
        X × ℝ) =
      (tri i (spanMap ![stdSimplex.vertex (m.succAbove s), centrePoint, sideMiddlePoint m] q),
        collarTop (spanMap ![stdSimplex.vertex (m.succAbove s), centrePoint, sideMiddlePoint m]
          q)) := by
  have hb : collarBase (some m) (stdSimplex.map ((![1, 0] : Fin 2 → Fin 4) s).succAbove q) =
      spanMap ![stdSimplex.vertex (m.succAbove s), centrePoint, sideMiddlePoint m] q := by
    refine stdSimplex.ext (funext fun r => (FieldTheoryResults.Orbifold.spanMap_map _ _ _ _).trans ?_)
    rw [spanMap_apply]
    fin_cases s <;> simp [collarCorner, Fin.sum_univ_three, Fin.succAbove, Fin.castSucc,
      Fin.castAdd, Fin.castLE, Fin.succ]
  refine Prod.ext (congrArg (tri i) hb) ?_
  rw [← hb, collarTop_side]
  show collarHeight (some m) _ = _
  have z : (stdSimplex.map ((![1, 0] : Fin 2 → Fin 4) s).succAbove q) (![1, 0] s) = 0 :=
    stdSimplex.map_succAbove_apply_self _ q
  have h0 := stdSimplex.zero_le (stdSimplex.map ((![1, 0] : Fin 2 → Fin 4) s).succAbove q)
  fin_cases s <;> simp at z h0 ⊢ <;> simp [collarHeight, z, h0 0, h0 1]

end FieldTheoryResults.DeltaSurface

end
