/-
The cobordisms made of disks between the smoothings of the second and of the third Reidemeister
move have no torsion.
-/
import Canon.Lemmas.BarNatan.BigonDisks
import Canon.Lemmas.BarNatan.ReducedEntry
import Canon.Lemmas.BarNatan.ReidemeisterTwo
import Canon.Lemmas.BarNatan.SaddleTorsion
import Canon.Lemmas.BarNatan.SmoothingModel

/-!
# The disks of the second and of the third Reidemeister move

The chain maps of the second Reidemeister move are made of four cobordisms between a smoothing
of the bigon and the two parallel strands: the product cobordisms between the smoothing `01`
and the parallel strands, and the cobordisms between the smoothing `10`, which has a circle,
and the parallel strands: a saddle with a disk bounded by the circle.

* `BarNatan.eq_zero_of_zsmul_homMk_disks_bigon_10` and its three companions: no nonzero integer
  multiple of the class of one of the four cobordisms vanishes in `Cob3l 4`; they are told
  apart from zero by Khovanov's topological field theory after the disk is closed up by two
  arcs (`BarNatan.closeFour`, `BarNatan.closeFourOuter`).
* `BarNatan.eq_zero_of_zsmul_homMk_disks_triangle`,
  `BarNatan.eq_zero_of_zsmul_homMk_disks_triangle'`: the same for the cobordisms made of disks
  between the smoothings `111` of the two triangles of the third Reidemeister move whose
  strands `0`, `1`, `2` lie at increasing heights; here the two smoothings are first replaced
  by their models, three nested arcs, which `BarNatan.closeSixNested` closes up to a circle.

Each of these facts is a theorem of its own and rests on one computation by the kernel only,
so that a proof that uses one of them does not depend on the others.
-/

open CategoryTheory

namespace BarNatan

open TangleDiagram

/-- The planar arc diagram that closes up a disk with four marked points by two arcs, each
joining an even marked point of the one hole to the next marked point; it has no marked point
on the outer circle. -/
def closeFour : ArcDiagram (Fin 1) (fun _ => 4) 0 where
  pair := Sum.elim (fun q => q.elim0) (fun y => Sum.inr ⟨y.1, ![1, 0, 3, 2] y.2⟩)
  loops := 0

/-- The arc diagram `closeFour` is planar. -/
theorem closeFour_isDrawable : closeFour.IsDrawable := by decide

/-- The planar arc diagram that closes up a disk with four marked points by two nested arcs,
one joining the marked points `0` and `3` of the one hole and one joining `1` and `2`; it has
no marked point on the outer circle. -/
def closeFourOuter : ArcDiagram (Fin 1) (fun _ => 4) 0 where
  pair := Sum.elim (fun q => q.elim0) (fun y => Sum.inr ⟨y.1, ![3, 2, 1, 0] y.2⟩)
  loops := 0

/-- The arc diagram `closeFourOuter` is planar. -/
theorem closeFourOuter_isDrawable : closeFourOuter.IsDrawable := by decide

set_option maxRecDepth 100000 in
/-- Closed up by the arc diagram `closeFourOuter`, the cobordism made of disks from the
smoothing `10` of the bigon to the parallel strands caps a circle off and merges two circles:
its matrix entry between the states in which all circles carry `v₋` is `1`. -/
theorem khovanovEntry_disks_bigon_10 :
    (closeFourOuter.map (O := fun _ => bigon.smoothing ![true, false])
      (O' := fun _ => parallel.smoothing ![])
      fun _ => Cobordism.disks (bigon.smoothing ![true, false])
        (parallel.smoothing ![])).khovanovEntry Finset.univ Finset.univ = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Closed up by the arc diagram `closeFourOuter`, the cobordism made of disks from the
parallel strands to the smoothing `10` of the bigon merges two circles and creates a circle:
its matrix entry between the states in which all circles carry `v₊` is `1`. -/
theorem khovanovEntry_disks_parallel_10 :
    (closeFourOuter.map (O := fun _ => parallel.smoothing ![])
      (O' := fun _ => bigon.smoothing ![true, false])
      fun _ => Cobordism.disks (parallel.smoothing ![])
        (bigon.smoothing ![true, false])).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Closed up by the arc diagram `closeFour`, the cobordism made of disks from the smoothing
`01` of the bigon to the parallel strands is the product cobordism of a circle: its matrix
entry between the states in which the circle carries `v₊` is `1`. -/
theorem khovanovEntry_disks_bigon_01 :
    (closeFour.map (O := fun _ => bigon.smoothing ![false, true])
      (O' := fun _ => parallel.smoothing ![])
      fun _ => Cobordism.disks (bigon.smoothing ![false, true])
        (parallel.smoothing ![])).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Closed up by the arc diagram `closeFour`, the cobordism made of disks from the parallel
strands to the smoothing `01` of the bigon is the product cobordism of a circle: its matrix
entry between the states in which the circle carries `v₊` is `1`. -/
theorem khovanovEntry_disks_parallel_01 :
    (closeFour.map (O := fun _ => parallel.smoothing ![])
      (O' := fun _ => bigon.smoothing ![false, true])
      fun _ => Cobordism.disks (parallel.smoothing ![])
        (bigon.smoothing ![false, true])).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

/-- **The disk and the saddle out of the circle of the bigon have no torsion**: no nonzero
integer multiple of the class of the cobordism made of disks from the smoothing `10` of the
bigon to the parallel strands is zero in `Cob3l 4`. -/
theorem eq_zero_of_zsmul_homMk_disks_bigon_10 {n : ℤ}
    (h : n • Cob3l.homMk (Cobordism.disks (bigon.smoothing ![true, false])
      (parallel.smoothing ![])) = 0) : n = 0 :=
  Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeFourOuter closeFourOuter_isDrawable _ _ _
    khovanovEntry_disks_bigon_10 h

/-- **The saddle and the disk into the circle of the bigon have no torsion**: no nonzero
integer multiple of the class of the cobordism made of disks from the parallel strands to the
smoothing `10` of the bigon is zero in `Cob3l 4`. -/
theorem eq_zero_of_zsmul_homMk_disks_parallel_10 {n : ℤ}
    (h : n • Cob3l.homMk (Cobordism.disks (parallel.smoothing ![])
      (bigon.smoothing ![true, false])) = 0) : n = 0 :=
  Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeFourOuter closeFourOuter_isDrawable _ _ _
    khovanovEntry_disks_parallel_10 h

/-- No nonzero integer multiple of the class of the cobordism made of disks from the smoothing
`01` of the bigon to the parallel strands is zero in `Cob3l 4`. -/
theorem eq_zero_of_zsmul_homMk_disks_bigon_01 {n : ℤ}
    (h : n • Cob3l.homMk (Cobordism.disks (bigon.smoothing ![false, true])
      (parallel.smoothing ![])) = 0) : n = 0 :=
  Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeFour closeFour_isDrawable _ _ _
    khovanovEntry_disks_bigon_01 h

/-- No nonzero integer multiple of the class of the cobordism made of disks from the parallel
strands to the smoothing `01` of the bigon is zero in `Cob3l 4`. -/
theorem eq_zero_of_zsmul_homMk_disks_parallel_01 {n : ℤ}
    (h : n • Cob3l.homMk (Cobordism.disks (parallel.smoothing ![])
      (bigon.smoothing ![false, true])) = 0) : n = 0 :=
  Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeFour closeFour_isDrawable _ _ _
    khovanovEntry_disks_parallel_01 h

/-- For the triangles of three strands at the heights `0`, `1`, `2`, the odd strand is over at
every crossing, before and after the move. -/
theorem triangle_one_oddOver :
    (triangle 1).oddOver = ![true, true, true] ∧ (triangle' 1).oddOver = ![true, true, true] := by
  constructor
  · change (![decide ((1 : Equiv.Perm (Fin 3)) 0 < (1 : Equiv.Perm (Fin 3)) 1),
      decide ((1 : Equiv.Perm (Fin 3)) 0 < (1 : Equiv.Perm (Fin 3)) 2),
      decide ((1 : Equiv.Perm (Fin 3)) 1 < (1 : Equiv.Perm (Fin 3)) 2)] : Fin 3 → Bool) = _
    decide
  · change (![decide ((1 : Equiv.Perm (Fin 3)) 0 < (1 : Equiv.Perm (Fin 3)) 1),
      decide ((1 : Equiv.Perm (Fin 3)) 0 < (1 : Equiv.Perm (Fin 3)) 2),
      decide ((1 : Equiv.Perm (Fin 3)) 1 < (1 : Equiv.Perm (Fin 3)) 2)] : Fin 3 → Bool) = _
    decide

/-- The vertices of the cube of the triangle of three strands at the heights `0`, `1`, `2` that
the homotopy contracts, the identification of the other vertices and its signs: the circle is
in the smoothing `010`, contracted with `000` and `110`; the identification exchanges the first
two crossings where the third is `1`-smoothed, so that it exchanges `011` and `101` and fixes
`100`, `001` and `111`; it carries the sign `-1` at `111` only. -/
theorem triangle_one_vertices :
    triangleCircle (triangle 1).oddOver = ![false, true, false] ∧
      triangleEdge (triangle 1).oddOver false = ![false, false, false] ∧
      triangleEdge (triangle 1).oddOver true = ![true, true, false] ∧
      (∀ a, triangleIdent (triangle 1).oddOver a = if a 2 then ![a 1, a 0, a 2] else a) ∧
      ∀ a, triangleSign (triangle 1).oddOver a = if a = ![true, true, true] then -1 else 1 := by
  rw [triangle_one_oddOver.1]
  decide

/-- The three vertices of the cubes of the triangles of three strands at the heights `0`, `1`,
`2` that the homotopies contract are different. -/
theorem triangle_one_ne :
    triangleCircle (triangle 1).oddOver ≠ triangleEdge (triangle 1).oddOver true ∧
      triangleEdge (triangle 1).oddOver false ≠ triangleCircle (triangle 1).oddOver := by
  rw [triangle_one_oddOver.1]
  decide

/-- In the state `111` of the triangles of three strands at the heights `0`, `1`, `2` the odd
strand is smoothed as the over strand at every crossing. -/
theorem triangle_one_overState :
    (triangle 1).overState ![true, true, true] = ![true, true, true] ∧
      (triangle' 1).overState ![true, true, true] = ![true, true, true] := by
  constructor
  · change (fun c => (![true, true, true] : Fin 3 → Bool) c == (triangle 1).oddOver c) = _
    rw [triangle_one_oddOver.1]
    decide
  · change (fun c => (![true, true, true] : Fin 3 → Bool) c == (triangle' 1).oddOver c) = _
    rw [triangle_one_oddOver.2]
    decide

/-- The smoothings `111` of the two triangles of three strands at the heights `0`, `1`, `2`
are the smoothings of their arcs in which the odd strand is smoothed as the over strand at
every crossing. -/
theorem triangle_one_smoothing_top :
    (triangle 1).smoothing ![true, true, true] = triArcs.smoothing (triO ![true, true, true]) ∧
      (triangle' 1).smoothing ![true, true, true] =
        triArcs'.smoothing (triO ![true, true, true]) := by
  constructor
  · refine ((triangle 1).smoothing_eq_overState _).trans ?_
    rw [triangle_one_overState.1]
    rfl
  · refine ((triangle' 1).smoothing_eq_overState _).trans ?_
    rw [triangle_one_overState.2]
    rfl

/-- Whether an integer multiple of the class of the cobordism made of disks vanishes does not
depend on the names of the loops of the two smoothings. -/
theorem Cob3l.zsmul_homMk_disks_eq_zero_of_iso {k : ℕ} {O₁ O₂ O₁' O₂' : Smoothing k}
    (a : O₁.Iso O₁') (b : O₂.Iso O₂') {n : ℤ}
    (h : n • Cob3l.homMk (Cobordism.disks O₁ O₂) = 0) :
    n • Cob3l.homMk (Cobordism.disks O₁' O₂') = 0 := by
  have h1 : Cob3l.homMk (Cobordism.ofIso a) ≫ (n • Cob3l.homMk (Cobordism.disks O₁' O₂')) =
      0 := by
    rw [Preadditive.comp_zsmul, Cob3l.homMk_ofIso_comp_disks a b, ← Preadditive.zsmul_comp, h,
      Limits.zero_comp]
  have h2 : Cob3l.homMk (Cobordism.ofIso a.symm) ≫ Cob3l.homMk (Cobordism.ofIso a) ≫
      (n • Cob3l.homMk (Cobordism.disks O₁' O₂')) = 0 := by
    rw [h1, Limits.comp_zero]
  rwa [← Category.assoc, Cob3l.homMk_comp, Cobordism.ofIso_symm_comp_ofIso, Cob3l.homMk_id,
    Category.id_comp] at h2

/-- The planar arc diagram that closes up a disk with six marked points by three arcs: one
joining the marked points `0` and `1` of the one hole, one joining `2` and `5`, and one joining
`3` and `4`; it has no marked point on the outer circle.  It closes three nested arcs up to a
single circle. -/
def closeSixNested : ArcDiagram (Fin 1) (fun _ => 6) 0 where
  pair := Sum.elim (fun q => q.elim0) (fun y => Sum.inr ⟨y.1, ![1, 0, 5, 4, 3, 2] y.2⟩)
  loops := 0

/-- The arc diagram `closeSixNested` is planar. -/
theorem closeSixNested_isDrawable : closeSixNested.IsDrawable := by decide

set_option maxRecDepth 100000 in
/-- Closed up by the arc diagram `closeSixNested`, the cobordism made of disks from the model
`111` of the triangle before the move to the model `111` of the triangle after the move is the
product cobordism of a circle: its matrix entry between the states in which the circle carries
`v₊` is `1`. -/
theorem khovanovEntry_disks_triModelL_111 :
    (closeSixNested.map (O := fun _ => triModelL ![true, true, true])
      (O' := fun _ => triModelR ![true, true, true])
      fun _ => Cobordism.disks (triModelL ![true, true, true])
        (triModelR ![true, true, true])).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Closed up by the arc diagram `closeSixNested`, the cobordism made of disks from the model
`111` of the triangle after the move to the model `111` of the triangle before the move is the
product cobordism of a circle: its matrix entry between the states in which the circle carries
`v₊` is `1`. -/
theorem khovanovEntry_disks_triModelR_111 :
    (closeSixNested.map (O := fun _ => triModelR ![true, true, true])
      (O' := fun _ => triModelL ![true, true, true])
      fun _ => Cobordism.disks (triModelR ![true, true, true])
        (triModelL ![true, true, true])).khovanovEntry ∅ ∅ = 1 := by
  decide +kernel

/-- **The disks between the highest smoothings of the two triangles have no torsion**: for
three strands at the heights `0`, `1`, `2`, no nonzero integer multiple of the class of the
cobordism made of disks from the smoothing `111` of the triangle before the third Reidemeister
move to the smoothing `111` of the triangle after the move is zero in `Cob3l 6`. -/
theorem eq_zero_of_zsmul_homMk_disks_triangle {n : ℤ}
    (h : n • Cob3l.homMk (Cobordism.disks ((triangle 1).smoothing ![true, true, true])
      ((triangle' 1).smoothing ![true, true, true])) = 0) : n = 0 := by
  rw [triangle_one_smoothing_top.1, triangle_one_smoothing_top.2] at h
  exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSixNested closeSixNested_isDrawable _ _ _
    khovanovEntry_disks_triModelL_111
    (Cob3l.zsmul_homMk_disks_eq_zero_of_iso
      (Smoothing.Iso.ofCard (O' := triModelL ![true, true, true]) triVertexL_111.1
        triVertexL_111.2)
      (Smoothing.Iso.ofCard (O' := triModelR ![true, true, true]) triVertexR_111.1
        triVertexR_111.2) h)

/-- The same for the cobordism made of disks from the smoothing `111` of the triangle after
the third Reidemeister move to the smoothing `111` of the triangle before the move. -/
theorem eq_zero_of_zsmul_homMk_disks_triangle' {n : ℤ}
    (h : n • Cob3l.homMk (Cobordism.disks ((triangle' 1).smoothing ![true, true, true])
      ((triangle 1).smoothing ![true, true, true])) = 0) : n = 0 := by
  rw [triangle_one_smoothing_top.1, triangle_one_smoothing_top.2] at h
  exact Cob3l.eq_zero_of_zsmul_homMk_eq_zero closeSixNested closeSixNested_isDrawable _ _ _
    khovanovEntry_disks_triModelR_111
    (Cob3l.zsmul_homMk_disks_eq_zero_of_iso
      (Smoothing.Iso.ofCard (O' := triModelR ![true, true, true]) triVertexR_111.1
        triVertexR_111.2)
      (Smoothing.Iso.ofCard (O' := triModelL ![true, true, true]) triVertexL_111.1
        triVertexL_111.2) h)

end BarNatan
