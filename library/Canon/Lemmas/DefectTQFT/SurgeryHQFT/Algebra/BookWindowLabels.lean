/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookColourNeutral
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCut
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutMove
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.Algebra.BookCutSaddleWindow

/-!
# The window of a crossing with colours

The edges of the window of a crossing have degrees, and in every triangle the degree of the long
edge is the product of those of the short ones.  After the crossing the window has the edges made
by its flips, with the names of the slits exchanged.  Every edge has the colour of its degree.  A
step of the sweep may leave an object of a given degree behind; that of a triangle leaves one of
degree one, that of a slit one of the degree of the slit.

## Main definitions

* `DefectTQFT.BookCells.WindowEdges`: the degrees of a window.
* `DefectTQFT.BookCells.WindowLabels`, `WindowLabels.next`: also those of the edges that a crossing
  makes, and the window after it.
* `DefectTQFT.BookCells.Step`: a step of a sweep with the degree of what it leaves behind.
* `DefectTQFT.BookCells.Step.fallLong`, `fallHigh`, `riseLow`, `riseHigh`: cut edges.
* `DefectTQFT.BookCells.WindowCells`: the steps in a window.
* `DefectTQFT.BookCells.WindowEdges.run`: the sweep of the window.
-/

open CategoryTheory MonoidalCategory TensorCat Autonomous DefectTQFT.NeutralBraiding

noncomputable section

universe w w' v u

namespace DefectTQFT.BookCells

/-- The degrees of the edges of a window, each named by its two corners, the lower side of a
slit with a prime. -/
structure WindowEdges (G : Type w') [Group G] where
  /-- The degree of the edge. -/
  (Bp pT Ba ap aT ab ab' bT Bb Bc cb cT ce ce' eT Be Bq qe qT : G)
  tri₀ : Bp = Ba * ap
  tri₁ : aT = ap * pT
  tri₂ : Bb = Ba * ab'
  tri₃ : aT = ab * bT
  tri₄ : Bb = Bc * cb
  tri₅ : cT = cb * bT
  tri₆ : Be = Bc * ce'
  tri₇ : cT = ce * eT
  tri₈ : Be = Bq * qe
  tri₉ : qT = qe * eT

/-- The degrees of the edges of a window and of those that a crossing makes in it. -/
structure WindowLabels (G : Type w') [Group G] extends WindowEdges G where
  /-- The degree of a new edge. -/
  (ac be cp qb ae aN bN Bn En : G)
  tri_ac' : ab = ac * cb
  tri_be : ce' = cb * be
  tri_cp : ap = ac * cp
  tri_qb : Bb = Bq * qb
  tri_ae' : ae = ac * ce'
  tri_bN' : bN = be * eT
  tri_aN' : aN = ae * eT
  tri_Bn : Bn = Ba * ac
  tri_En' : En = Ba * ae

namespace WindowLabels

variable {G : Type w'} [Group G] (L : WindowLabels G)

theorem tri_ac : L.aT = L.ac * L.cT := by rw [L.tri₅, L.tri₃, L.tri_ac', mul_assoc]

theorem tri_Be : L.Be = L.Bb * L.be := by rw [L.tri₆, L.tri₄, L.tri_be, mul_assoc]

theorem tri_cp' : L.cT = L.cp * L.pT := by
  apply mul_left_cancel (a := L.ac)
  rw [← mul_assoc, ← L.tri_cp, ← L.tri₁, L.tri_ac]

theorem tri_qb' : L.qe = L.qb * L.be := by
  apply mul_left_cancel (a := L.Bq)
  rw [← mul_assoc, ← L.tri_qb, ← L.tri_Be, L.tri₈]

theorem tri_ae : L.ae = L.ab * L.be := by rw [L.tri_ae', L.tri_be, L.tri_ac', mul_assoc]

theorem tri_bN : L.qT = L.qb * L.bN := by rw [L.tri_bN', ← mul_assoc, ← L.tri_qb', L.tri₉]

theorem tri_aN : L.aN = L.ab * L.bN := by rw [L.tri_aN', L.tri_bN', L.tri_ae, mul_assoc]

theorem tri_Bp : L.Bp = L.Bn * L.cp := by rw [L.tri_Bn, mul_assoc, ← L.tri_cp, L.tri₀]

theorem tri_En : L.En = L.Bn * L.ce' := by rw [L.tri_En', L.tri_ae', L.tri_Bn, mul_assoc]

/-- The degrees after the crossing, with the names of the slits exchanged. -/
def next : WindowEdges G where
  Bp := L.Bp
  pT := L.pT
  Ba := L.Bn
  ap := L.cp
  aT := L.cT
  ab := L.ce
  ab' := L.ce'
  bT := L.eT
  Bb := L.En
  Bc := L.Ba
  cb := L.ae
  cT := L.aN
  ce := L.ab
  ce' := L.ab'
  eT := L.bN
  Be := L.Bb
  Bq := L.Bq
  qe := L.qb
  qT := L.qT
  tri₀ := L.tri_Bp
  tri₁ := L.tri_cp'
  tri₂ := L.tri_En
  tri₃ := L.tri₇
  tri₄ := L.tri_En'
  tri₅ := L.tri_aN'
  tri₆ := L.tri₂
  tri₇ := L.tri_aN
  tri₈ := L.tri_qb
  tri₉ := L.tri_bN

end WindowLabels

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- An object of degree one that may be split off an edge. -/
structure EdgeCut (x : C) where
  /-- What is split off. -/
  obj : C
  mem : S.grading.component 1 obj
  /-- The splitting. -/
  map : x ⟶ obj ⊗ x

/-- A step of a sweep that leaves an object of degree `z` behind. -/
structure Step (z : G) (U : List C) (A : C) (V : List C) where
  /-- What is left behind. -/
  obj : C
  mem : S.grading.component z obj
  /-- The step. -/
  map : path U ⊗ A ⟶ path (obj :: V)

/-- An edge alone has the degree of its colour. -/
theorem component_path_singleton {g : G} {x : C} (hx : S.grading.component g x) :
    S.grading.component g (path [x]) :=
  (S.grading.component g).prop_of_iso (ρ_ x).symm hx

namespace Step

variable {S} {U V : List C} {A : C}

/-- A step that only leaves the unit behind. -/
def ofCell (h1 : S.grading.component 1 (𝟙_ C)) (φ : path U ⊗ A ⟶ path V) : Step S 1 U A V :=
  ⟨𝟙_ C, h1, plain φ⟩

variable {g : G} {x a b : C}

/-- Degree one is closed under products and the action. -/
theorem component_tensor_one {X Y : C} (hX : S.grading.component 1 X)
    (hY : S.grading.component 1 Y) : S.grading.component 1 (X ⊗ Y) := by
  simpa using S.grading.tensor_mem hX hY

theorem component_act_one (g : G) {X : C} (hX : S.grading.component 1 X) :
    S.grading.component 1 ((S.action.F g).obj X) := by
  simpa using S.map_component g 1 X hX

/-- A step of a triangle swept upwards, its long edge cut. -/
def fallLong (φ : Step S 1 [x] A V) (K : EdgeCut S x) : Step S 1 [x] A V :=
  ⟨K.obj ⊗ φ.obj, component_tensor_one K.mem φ.mem,
    preCut (cutEdge K.map []) φ.map⟩

/-- A step of a triangle swept upwards, its upper short edge cut. -/
def fallHigh (φ : Step S 1 U A [a, x]) (ha : S.grading.component g a) (K : EdgeCut S x) :
    Step S 1 U A [a, x] :=
  ⟨φ.obj ⊗ (S.action.F g).obj K.obj,
    component_tensor_one φ.mem (component_act_one g K.mem),
    postCut φ.map (cutCarry S (cutEdge K.map []) (component_path_singleton S ha))⟩

/-- A step of a triangle swept downwards, its lower short edge cut. -/
def riseLow (φ : Step S 1 [x, b] A V) (K : EdgeCut S x) : Step S 1 [x, b] A V :=
  ⟨K.obj ⊗ φ.obj, component_tensor_one K.mem φ.mem,
    preCut (cutEdge K.map [b]) φ.map⟩

/-- A step of a triangle swept downwards, its long edge cut. -/
def riseHigh (φ : Step S 1 U A [x]) (K : EdgeCut S x) : Step S 1 U A [x] :=
  ⟨φ.obj ⊗ K.obj, component_tensor_one φ.mem K.mem,
    postCut φ.map (cutEdge K.map [])⟩

end Step

variable [MonoidalPreadditive C] [RightRigidCategory C] [PivotalCategoryB C] {c : G → C}
  (hc : ∀ g, S.grading.component g (c g))

variable {S} in
include hc in
omit [PivotalCategoryB C] in
/-- The colour of a triangle whose degrees multiply has degree one, and so has its dual. -/
theorem component_triangle {e a b : G} (he : e = a * b) :
    S.grading.component 1 (triangle ((c e)ᘁ : C) (c a) (c b)) ∧
      S.grading.component 1 ((triangle ((c e)ᘁ : C) (c a) (c b))ᘁ : C) := by
  subst he
  exact S.grading.colour_mem (hc a) (hc b) (hc (a * b))

/-- The colour of a triangle in the degrees. -/
abbrev faceObj (c : G → C) (e a b : G) : C := triangle ((c e)ᘁ : C) (c a) (c b)

/-- The step of a triangle swept upwards, leaving the unit behind. -/
abbrev fallStep (c : G → C) (e a b : G) : Step S 1 [c e] (faceObj c e a b) [c a, c b] :=
  .ofCell S.grading.unit_mem (fallEdge _ _ _)

/-- The step of a triangle swept downwards, leaving the unit behind. -/
abbrev riseStep (c : G → C) (e a b : G) :
    Step S 1 [c a, c b] ((faceObj c e a b)ᘁ : C) [c e] :=
  .ofCell S.grading.unit_mem (riseEdge _ _ _)

/-- The steps in a window: those of its ten triangles and of its two slits, which hold `i` and
`j`. -/
structure WindowCells (c : G → C) (L : WindowEdges G) (i j : C) where
  /-- The step of a triangle. -/
  t₀ : Step S 1 [c L.Bp] (faceObj c L.Bp L.Ba L.ap) [c L.Ba, c L.ap]
  /-- The step of a triangle. -/
  t₁ : Step S 1 [c L.ap, c L.pT] ((faceObj c L.aT L.ap L.pT)ᘁ : C) [c L.aT]
  /-- The step of a triangle. -/
  t₂ : Step S 1 [c L.Ba, c L.ab'] ((faceObj c L.Bb L.Ba L.ab')ᘁ : C) [c L.Bb]
  /-- The step of a triangle. -/
  t₃ : Step S 1 [c L.aT] (faceObj c L.aT L.ab L.bT) [c L.ab, c L.bT]
  /-- The step of a triangle. -/
  t₄ : Step S 1 [c L.Bb] (faceObj c L.Bb L.Bc L.cb) [c L.Bc, c L.cb]
  /-- The step of a triangle. -/
  t₅ : Step S 1 [c L.cb, c L.bT] ((faceObj c L.cT L.cb L.bT)ᘁ : C) [c L.cT]
  /-- The step of a triangle. -/
  t₆ : Step S 1 [c L.Bc, c L.ce'] ((faceObj c L.Be L.Bc L.ce')ᘁ : C) [c L.Be]
  /-- The step of a triangle. -/
  t₇ : Step S 1 [c L.cT] (faceObj c L.cT L.ce L.eT) [c L.ce, c L.eT]
  /-- The step of a triangle. -/
  t₈ : Step S 1 [c L.Be] (faceObj c L.Be L.Bq L.qe) [c L.Bq, c L.qe]
  /-- The step of a triangle. -/
  t₉ : Step S 1 [c L.qe, c L.eT] ((faceObj c L.qT L.qe L.eT)ᘁ : C) [c L.qT]
  /-- The step of the left slit. -/
  slot : Step S (L.ab * L.ab'⁻¹) [c L.ab] i [c L.ab']
  /-- The step of the right slit. -/
  slot' : Step S (L.ce * L.ce'⁻¹) [c L.ce] j [c L.ce']

/-- The steps of a window without holes. -/
def WindowCells.plain (L : WindowEdges G) {i j : C}
    (s : Step S (L.ab * L.ab'⁻¹) [c L.ab] i [c L.ab'])
    (s' : Step S (L.ce * L.ce'⁻¹) [c L.ce] j [c L.ce']) : WindowCells S c L i j where
  t₀ := fallStep S c _ _ _
  t₁ := riseStep S c _ _ _
  t₂ := riseStep S c _ _ _
  t₃ := fallStep S c _ _ _
  t₄ := fallStep S c _ _ _
  t₅ := riseStep S c _ _ _
  t₆ := riseStep S c _ _ _
  t₇ := fallStep S c _ _ _
  t₈ := fallStep S c _ _ _
  t₉ := riseStep S c _ _ _
  slot := s
  slot' := s'

/-- **The sweep of a window with colours.** -/
def WindowEdges.run (L : WindowEdges G) {i j : C} (K : WindowCells S c L i j)
    (hi : S.grading.component 1 i) (hj : S.grading.component 1 j) :
    Run [c L.Bp, c L.pT] [c L.Bq, c L.qT] :=
  cutWindow S (component_path_singleton S (hc L.Ba)) (component_path_singleton S (hc L.Bc))
    (component_path_singleton S (hc L.Bq))
    K.t₀.map (component_triangle hc L.tri₀).1 K.t₁.map K.t₃.map K.slot.map hi
    K.t₂.map (component_triangle hc L.tri₂).2 K.t₄.map (component_triangle hc L.tri₄).1
    K.t₅.map K.t₇.map K.slot'.map hj K.t₆.map (component_triangle hc L.tri₆).2
    K.t₈.map (component_triangle hc L.tri₈).1 K.t₉.map

end DefectTQFT.BookCells

end
