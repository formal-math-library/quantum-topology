/-
Planar arc diagrams with their regions: the regions and the pieces of a diagram form a tree.
-/
import Canon.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarArcDiagram
import Canon.Lemmas.BarNatan.PlanarCheckerboard
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The regions and the pieces of a planar arc diagram form a tree

In a planar arc diagram the regions, the connected pieces of arcs and circles, and the closed
arcs form a tree under adjacency.  Hence a closed arc has two different sides, different closed
arcs separate different pairs of regions, and two faces of one piece lie in different regions.

The proof is by linear algebra.  Consider the graph whose vertices are the regions and the pieces
and whose edges are the faces, each joining its region to its piece, and the closed arcs, each
joining its two sides.  It is connected, and the count of regions in the definition of a planar
arc diagram says that it has one vertex more than it has edges; so its coboundary map, from
rational functions on the vertices to rational functions on the edges, is surjective, and no two
edges have the same ends.

## Main results

* `BarNatan.PlanarArcCode.coboundary_surjective`: the coboundary map is surjective.
* `BarNatan.PlanarArcCode.not_isDiag_sides`: the two sides of a closed arc are different.
* `BarNatan.PlanarArcCode.sides_injective`: different closed arcs have different pairs of
  sides.
* `BarNatan.PlanarArcCode.sameCycle_of_region_eq`: two marked points of one piece at which the
  same region lies are on one face.
-/

namespace BarNatan

namespace PlanarArcCode

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- The faces of the arcs between marked points of a diagram: the cycles of the rotation
followed by the arcs. -/
abbrev Face (D : PlanarArcCode ι ks k) : Type :=
  Quotient (Equiv.Perm.SameCycle.setoid (ArcDiagram.rotPerm ι ks k * D.toArcDiagram.pairPerm))

/-- The connected pieces of the arcs between marked points and their circles. -/
abbrev Piece (D : PlanarArcCode ι ks k) : Type :=
  ↥(Finset.univ.image fun x : ArcEnd ι ks k =>
    D.toArcDiagram.ball (ArcDiagram.circle x) (Fintype.card ι))

/-- The piece on which a marked point lies. -/
def pieceOf (D : PlanarArcCode ι ks k) (x : ArcEnd ι ks k) : D.Piece :=
  ⟨D.toArcDiagram.ball (ArcDiagram.circle x) (Fintype.card ι),
    Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

/-- Every piece is the piece of a marked point. -/
theorem pieceOf_surjective (D : PlanarArcCode ι ks k) : Function.Surjective D.pieceOf := by
  rintro ⟨P, hP⟩
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
  exact ⟨x, rfl⟩

/-- The two ends of an arc lie on one piece. -/
theorem pieceOf_pair (D : PlanarArcCode ι ks k) (x : ArcEnd ι ks k) :
    D.pieceOf (D.toArcDiagram.pair x) = D.pieceOf x :=
  Subtype.ext (D.toArcDiagram.ball_eq_of_adj ⟨x, rfl, rfl⟩).symm

/-- The region is the same at all marked points of a face. -/
theorem region_eq_of_sameCycle (D : PlanarArcCode ι ks k) {x y : ArcEnd ι ks k}
    (h : (ArcDiagram.rotPerm ι ks k * D.toArcDiagram.pairPerm).SameCycle x y) :
    D.region x = D.region y :=
  Equiv.Perm.sameCycle_one.1 (sameCycle_map
    (f := ArcDiagram.rotPerm ι ks k * D.toArcDiagram.pairPerm)
    (g := 1) D.region (fun a => (D.region_face a).symm) h)

/-- The piece is the same at all marked points of a face. -/
theorem pieceOf_eq_of_sameCycle (D : PlanarArcCode ι ks k) {x y : ArcEnd ι ks k}
    (h : (ArcDiagram.rotPerm ι ks k * D.toArcDiagram.pairPerm).SameCycle x y) :
    D.pieceOf x = D.pieceOf y :=
  Equiv.Perm.sameCycle_one.1 (sameCycle_map
    (f := ArcDiagram.rotPerm ι ks k * D.toArcDiagram.pairPerm)
    (g := 1) D.pieceOf (fun a => ((D.pieceOf_pair a).symm.trans (Subtype.ext (congrArg
      (fun c => D.toArcDiagram.ball c (Fintype.card ι))
      (ArcDiagram.circle_rotPerm (D.toArcDiagram.pair a)).symm)))) h)

/-- The region in which a face lies. -/
def faceRegion (D : PlanarArcCode ι ks k) : D.Face → Fin D.regions :=
  Quotient.lift D.region fun _ _ h => D.region_eq_of_sameCycle h

/-- The piece that a face borders. -/
def facePiece (D : PlanarArcCode ι ks k) : D.Face → D.Piece :=
  Quotient.lift D.pieceOf fun _ _ h => D.pieceOf_eq_of_sameCycle h

/-- The two sides of a closed arc, in an order chosen once and for all. -/
noncomputable def sidePair (D : PlanarArcCode ι ks k) (l : Fin D.toArcDiagram.loops) :
    Fin D.regions × Fin D.regions :=
  Quot.out (D.sides l)

/-- The chosen pair of sides of a closed arc gives its two sides. -/
theorem mk_sidePair (D : PlanarArcCode ι ks k) (l : Fin D.toArcDiagram.loops) :
    s((D.sidePair l).1, (D.sidePair l).2) = D.sides l :=
  Quot.out_eq (D.sides l)

/-- The coboundary of the graph whose vertices are the regions and the pieces of a diagram and
whose edges are the faces, each joining its region to its piece, and the closed arcs, each
joining its two sides: a function on the vertices is sent to its differences along the edges. -/
noncomputable def coboundary (D : PlanarArcCode ι ks k) :
    ((Fin D.regions → ℚ) × (D.Piece → ℚ)) →ₗ[ℚ]
      ((D.Face → ℚ) × (Fin D.toArcDiagram.loops → ℚ)) where
  toFun p := (fun φ => p.1 (D.faceRegion φ) - p.2 (D.facePiece φ),
    fun l => p.1 (D.sidePair l).1 - p.1 (D.sidePair l).2)
  map_add' p q := by
    ext <;> simp <;> ring
  map_smul' c p := by
    ext <;> simp <;> ring

/-- The coboundary along the face of a marked point. -/
theorem coboundary_apply_mk (D : PlanarArcCode ι ks k)
    (p : (Fin D.regions → ℚ) × (D.Piece → ℚ)) (x : ArcEnd ι ks k) :
    (D.coboundary p).1 ⟦x⟧ = p.1 (D.region x) - p.2 (D.pieceOf x) :=
  rfl

/-- The coboundary across a closed arc. -/
theorem coboundary_apply_snd (D : PlanarArcCode ι ks k)
    (p : (Fin D.regions → ℚ) × (D.Piece → ℚ)) (l : Fin D.toArcDiagram.loops) :
    (D.coboundary p).2 l = p.1 (D.sidePair l).1 - p.1 (D.sidePair l).2 :=
  rfl

/-- A function on the regions and the pieces of a diagram with zero coboundary is constant. -/
theorem eq_smul_of_coboundary_eq_zero (D : PlanarArcCode ι ks k)
    {p : (Fin D.regions → ℚ) × (D.Piece → ℚ)} (hp : D.coboundary p = 0) :
    p = p.1 (D.base none) • ((fun _ => 1, fun _ => 1) : (Fin D.regions → ℚ) × (D.Piece → ℚ)) := by
  have h1 : ∀ x, p.1 (D.region x) = p.2 (D.pieceOf x) := fun x =>
    sub_eq_zero.1 ((D.coboundary_apply_mk p x).symm.trans (by rw [hp]; rfl))
  have h2 : ∀ l, p.1 (D.sidePair l).1 = p.1 (D.sidePair l).2 := fun l =>
    sub_eq_zero.1 ((D.coboundary_apply_snd p l).symm.trans (by rw [hp]; rfl))
  have h3 : ∀ r r', p.1 r' = p.1 r := by
    intro r r'
    have h := D.connected (fun s => decide (p.1 s = p.1 r))
      (fun x => by rw [h1, h1, D.pieceOf_pair])
      (fun l => by rw [← D.mk_sidePair l, Sym2.map_mk, Sym2.mk_isDiag_iff, h2 l]) r r'
    simpa using h.symm
  refine Prod.ext (funext fun r => ?_) (funext fun P => ?_)
  · simpa using h3 (D.base none) r
  · obtain ⟨x, rfl⟩ := D.pieceOf_surjective P
    simpa using (h1 x).symm.trans (h3 (D.base none) (D.region x))

/-- **The regions and the pieces of a planar arc diagram form a tree**: every function on the
faces and the closed arcs is the coboundary of a function on the regions and the pieces. -/
theorem coboundary_surjective (D : PlanarArcCode ι ks k) :
    Function.Surjective D.coboundary := by
  classical
  rw [← LinearMap.range_eq_top]
  apply Submodule.eq_top_of_finrank_eq
  have hone : ((fun _ => 1, fun _ => 1) : (Fin D.regions → ℚ) × (D.Piece → ℚ)) ≠ 0 := fun h =>
    one_ne_zero (congrFun (congrArg Prod.fst h) (D.base none))
  have hker : Module.finrank ℚ (LinearMap.ker D.coboundary) ≤ 1 := by
    rw [← finrank_span_singleton (K := ℚ) hone]
    refine Submodule.finrank_mono fun p hp => ?_
    rw [Submodule.mem_span_singleton]
    exact ⟨_, (D.eq_smul_of_coboundary_eq_zero (LinearMap.mem_ker.1 hp)).symm⟩
  have hrn := LinearMap.finrank_range_add_finrank_ker D.coboundary
  have hdom : Module.finrank ℚ ((Fin D.regions → ℚ) × (D.Piece → ℚ)) =
      D.regions + D.toArcDiagram.numPieces := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      Fintype.card_coe]
    rfl
  have hcod : Module.finrank ℚ ((D.Face → ℚ) × (Fin D.toArcDiagram.loops → ℚ)) =
      D.toArcDiagram.numFaces + D.toArcDiagram.loops := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card,
      Fintype.card_eq_nat_card]
    show Nat.card D.Face + D.toArcDiagram.loops =
      Diagram.numCycles (ArcDiagram.rotPerm ι ks k * D.toArcDiagram.pairPerm) + D.toArcDiagram.loops
    unfold Diagram.numCycles
    rw [Fintype.card_eq_nat_card]
  have hle := Submodule.finrank_le (LinearMap.range D.coboundary)
  have hcard := D.card_regions
  omega

/-- The two sides of a closed arc of a planar arc diagram are different regions. -/
theorem not_isDiag_sides (D : PlanarArcCode ι ks k) (l : Fin D.toArcDiagram.loops) :
    ¬ (D.sides l).IsDiag := by
  intro h
  rw [← D.mk_sidePair l, Sym2.mk_isDiag_iff] at h
  obtain ⟨p, hp⟩ := D.coboundary_surjective (0, Pi.single l 1)
  have h1 := D.coboundary_apply_snd p l
  rw [hp, h, sub_self] at h1
  simp only [Pi.single_eq_same] at h1
  exact one_ne_zero h1

/-- Different closed arcs of a planar arc diagram separate different pairs of regions. -/
theorem sides_injective (D : PlanarArcCode ι ks k) : Function.Injective D.sides := by
  intro l l' h
  by_contra hne
  obtain ⟨p, hp⟩ := D.coboundary_surjective (0, Pi.single l 1)
  have h1 := D.coboundary_apply_snd p l
  have h2 := D.coboundary_apply_snd p l'
  have hs : D.sidePair l = D.sidePair l' := congrArg Quot.out h
  rw [hp] at h1 h2
  rw [hs, ← h2] at h1
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne)] at h1
  exact one_ne_zero h1

/-- Two marked points of one connected piece of a planar arc diagram at which the same region
lies are on one face of that piece. -/
theorem sameCycle_of_region_eq (D : PlanarArcCode ι ks k) {x y : ArcEnd ι ks k}
    (hp : D.toArcDiagram.ball (ArcDiagram.circle x) (Fintype.card ι) =
      D.toArcDiagram.ball (ArcDiagram.circle y) (Fintype.card ι))
    (h : D.region x = D.region y) :
    (ArcDiagram.rotPerm ι ks k * D.toArcDiagram.pairPerm).SameCycle x y := by
  classical
  by_contra hne
  have hxy : (⟦y⟧ : D.Face) ≠ ⟦x⟧ := fun h' => hne (Quotient.exact h'.symm)
  obtain ⟨p, hp'⟩ := D.coboundary_surjective (Pi.single ⟦x⟧ 1, 0)
  have h1 := D.coboundary_apply_mk p x
  have h2 := D.coboundary_apply_mk p y
  have h3 : D.pieceOf x = D.pieceOf y := Subtype.ext hp
  rw [hp'] at h1 h2
  rw [h, h3, ← h2] at h1
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hxy] at h1
  exact one_ne_zero h1

end PlanarArcCode

end BarNatan
