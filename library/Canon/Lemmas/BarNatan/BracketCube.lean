import Canon.BarNatan.Bracket
import Canon.Lemmas.BarNatan.CubeCob
import Canon.Lemmas.BarNatan.CompId
import Canon.Lemmas.BarNatan.CubeReorder
import Canon.Lemmas.BarNatan.PlanarMapCompClosed
import Canon.Lemmas.BarNatan.PlanarMapId

/-!
# The cube of cobordisms of a tangle diagram

The cobordisms between the smoothings of a tangle diagram compose: along a chain of states
`s ≤ s₁ ≤ u`, the cobordism from `s` to `s₁` followed by the cobordism from `s₁` to `u` is the
cobordism from `s` to `u` (`BarNatan.TangleDiagram.cubeCob_comp`), because planar composition is
compatible with the composition of cobordisms.  Hence the square faces of the cube of a tangle
diagram commute (`BarNatan.TangleDiagram.isCommCube_cubeEdgeMap`; Bar-Natan, *Khovanov's homology
for tangles and cobordisms*, Section 2: distant saddles commute), and the Khovanov bracket is the
formal complex of that cube.

The hypotheses on the diagram are those of the laws of planar composition: a checkerboard typing
of its marked points, and smoothings whose arcs are the composed curves; both hold for the
diagrams drawn in a disk.

The proofs work within `Kob`: `BarNatan.bracket` is the formal complex of the cube of the classes
`BarNatan.TangleDiagram.cubeEdgeMap` of the edge cobordisms modulo the local relations, and
`BarNatan.toKob_obj_khovanovBracket_of_isCommCube` identifies it with the Khovanov bracket
`BarNatan.khovanovBracket` regarded within `Kob`.
-/

open CategoryTheory

namespace BarNatan

variable {k : ℕ}

/-- The morphism of `Cob3l k` between two smoothings of a tangle diagram given by the cobordism
`cubeCob`: the class of that cobordism modulo the local relations. -/
noncomputable def TangleDiagram.cubeEdgeMap (T : TangleDiagram k) (s s' : T.State) :
    Cob3l.of (T.smoothing s) ⟶ Cob3l.of (T.smoothing s') :=
  Cob3l.homMk (T.cubeCob s s')

open Classical in
/-- The Khovanov bracket within `Kob`, in the form used in the proofs: the formal complex over
the additive closure of `Cob3l s.length` of the cube of the classes of the edge cobordisms of
`T`, with the heights lowered by the number of negative crossings; the zero complex when the
square faces of that cube do not commute.  For a diagram in a disk it is the Khovanov bracket
`khovanovBracket T lo so` regarded within `Kob` (`toKob_obj_khovanovBracket_of_isCommCube`). -/
noncomputable def bracket {s : List Bool} (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) : Kom (Mat_ (Cob3l s.length)) :=
  if h : IsCommCube T.cubeEdgeMap then
    ⟨cubeComplex T.cubeEdgeMap h lo so T.numNegative, finiteLength_cubeComplex _ h lo so _⟩
  else ⟨HomologicalComplex.zero, ⟨0, 0, fun _ _ => Limits.isZero_zero _⟩⟩

namespace TangleDiagram

/-- The two cobordisms along consecutive edges of the cube of a tangle diagram compose to the
cobordism between their ends. -/
theorem cubeEdgeMap_comp (T : TangleDiagram k) {t : ArcEnd T.Crossing (fun _ => 4) k → Bool}
    (ht : T.arcs.IsCheckerboard t) (hO : T.HasComposedArcs) {s s₁ u : T.State}
    (h : IsCubeEdge s s₁) (h' : IsCubeEdge s₁ u) :
    T.cubeEdgeMap s s₁ ≫ T.cubeEdgeMap s₁ u = T.cubeEdgeMap s u := by
  unfold cubeEdgeMap
  rw [Cob3l.homMk_comp, cubeCob_comp T ht hO s s₁ u]
  intro c
  by_cases hs : s c = true
  · left
    rw [hs]
    exact h.1 c hs
  · by_cases hu : s₁ c = true
    · right
      rw [hu]
      exact (h'.1 c hu).symm
    · left
      rw [Bool.not_eq_true] at hs hu
      rw [hs, hu]

/-- **The square faces of the cube of a tangle diagram commute**: the cube of cobordisms between
the smoothings of a tangle diagram is commutative. -/
theorem isCommCube_cubeEdgeMap (T : TangleDiagram k)
    {t : ArcEnd T.Crossing (fun _ => 4) k → Bool} (ht : T.arcs.IsCheckerboard t)
    (hO : T.HasComposedArcs) : IsCommCube T.cubeEdgeMap :=
  fun _ _ _ _ h1 h2 h3 h4 =>
    (cubeEdgeMap_comp T ht hO h1 h2).trans (cubeEdgeMap_comp T ht hO h3 h4).symm

/-- The cube of a diagram with at most one crossing has no square faces, so it is
commutative. -/
theorem isCommCube_cubeEdgeMap_of_numCrossings_le_one (T : TangleDiagram k)
    (h : T.numCrossings ≤ 1) : IsCommCube T.cubeEdgeMap := by
  intro s s₁ s₂ t h1 h2 _ _
  have ht := cubeHeight_le t
  rw [Fintype.card_fin] at ht
  have := h1.2
  have := h2.2
  omega

end TangleDiagram

/-- An oriented tangle diagram without crossings has no negative crossing. -/
theorem OrientedTangleDiagram.numNegative_eq_zero {s : List Bool} (L : OrientedTangleDiagram s)
    (h : L.numCrossings = 0) : L.numNegative = 0 :=
  Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun c => (Fin.cast h c).elim0)

/-- When the square faces of the cube of cobordisms commute, the bracket is the formal complex
of that cube, with the heights lowered by the number of negative crossings. -/
theorem bracket_obj_of_isCommCube {s : List Bool} (T : OrientedTangleDiagram s)
    (h : IsCommCube T.cubeEdgeMap) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    (bracket T lo so).obj = cubeComplex T.cubeEdgeMap h lo so T.numNegative := by
  unfold bracket
  rw [dif_pos h]

/-- When the square faces of the cube of cobordisms do not commute, the bracket is zero. -/
theorem bracket_obj_of_not_isCommCube {s : List Bool} (T : OrientedTangleDiagram s)
    (h : ¬ IsCommCube T.cubeEdgeMap) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    (bracket T lo so).obj = HomologicalComplex.zero := by
  unfold bracket
  rw [dif_neg h]

/-- The quotient functor sends the edge cobordism of the cube of a tangle diagram to its class
modulo the local relations. -/
theorem TangleDiagram.quotient_map_cubeFreeMap (T : TangleDiagram k) (s s' : T.State) :
    (Cob3l.quotient k).map (T.cubeFreeMap s s') = T.cubeEdgeMap s s' :=
  rfl

/-- The square faces of the cube of a tangle diagram commute before the local relations are
imposed: the two composites of edge cobordisms around a square face are the same cobordism. -/
theorem TangleDiagram.isCommCube_cubeFreeMap (T : TangleDiagram k)
    {t : ArcEnd T.Crossing (fun _ => 4) k → Bool} (ht : T.arcs.IsCheckerboard t)
    (hO : T.HasComposedArcs) : IsCommCube T.cubeFreeMap := by
  have key : ∀ {s s₁ u : T.State}, IsCubeEdge s s₁ → IsCubeEdge s₁ u →
      T.cubeFreeMap s s₁ ≫ T.cubeFreeMap s₁ u = T.cubeFreeMap s u := by
    intro s s₁ u h h'
    unfold TangleDiagram.cubeFreeMap
    rw [Cob3.freeMk_comp, T.cubeCob_comp ht hO s s₁ u]
    intro c
    by_cases hs : s c = true
    · left
      rw [hs]
      exact h.1 c hs
    · by_cases hu : s₁ c = true
      · right
        rw [hu]
        exact (h'.1 c hu).symm
      · left
        rw [Bool.not_eq_true] at hs hu
        rw [hs, hu]
  exact fun _ _ _ _ h1 h2 h3 h4 => (key h1 h2).trans (key h3 h4).symm

/-- The cube of formal combinations of cobordisms of a diagram with at most one crossing has no
square faces, so it is commutative. -/
theorem TangleDiagram.isCommCube_cubeFreeMap_of_numCrossings_le_one (T : TangleDiagram k)
    (h : T.numCrossings ≤ 1) : IsCommCube T.cubeFreeMap := by
  intro s s₁ s₂ t h1 h2 _ _
  have ht := cubeHeight_le t
  rw [Fintype.card_fin] at ht
  have := h1.2
  have := h2.2
  omega

/-- A functor sends a commutative cube to a commutative cube. -/
theorem IsCommCube.map_functor {ι : Type} [Fintype ι] {C D : Type*} [Category C] [Preadditive C]
    [Category D] [Preadditive D] (F : C ⥤ D) {X : (ι → Bool) → C} {e : ∀ s s', X s ⟶ X s'}
    (he : IsCommCube e) :
    IsCommCube (X := fun s => F.obj (X s)) fun s s' => F.map (e s s') :=
  fun s s₁ s₂ t h1 h2 h3 h4 => by
    rw [← F.map_comp, ← F.map_comp, he s s₁ s₂ t h1 h2 h3 h4]

/-- An additive functor sends the formal complex of a commutative cube to the formal complex of
the image of the cube: it is applied to every entry of every differential. -/
theorem mapHomologicalComplex_cubeComplex {ι : Type} [Fintype ι] [DecidableEq ι] {C D : Type*}
    [Category C] [Preadditive C] [Category D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    [F.mapMat_.PreservesZeroMorphisms] {X : (ι → Bool) → C} (e : ∀ s s', X s ⟶ X s')
    (he : IsCommCube e) (lo : LinearOrder ι) (so : LinearOrder (ι → Bool)) (shift : ℤ) :
    (F.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).obj (cubeComplex e he lo so shift) =
      cubeComplex (X := fun s => F.obj (X s)) (fun s s' => F.map (e s s')) (he.map_functor F)
        lo so shift := by
  refine HomologicalComplex.ext rfl fun i j hij => ?_
  obtain rfl : i + 1 = j := hij
  have h1 : ((F.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (cubeComplex e he lo so shift)).d i (i + 1) = F.mapMat_.map (cubeD e lo so shift i) := by
    rw [Functor.mapHomologicalComplex_obj_d, cubeComplex_d]
    rfl
  have h2 := cubeComplex_d (X := fun s => F.obj (X s)) (fun s s' => F.map (e s s'))
    (he.map_functor F) lo so shift i
  refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine funext fun a => funext fun b => ?_
  change F.map (cubeEdge e lo _ _) = cubeEdge (fun s s' => F.map (e s s')) lo _ _
  unfold cubeEdge
  split_ifs
  · exact F.map_zsmul
  · exact F.map_zero _ _

/-- When the square faces of the cube of cobordisms commute, the Khovanov bracket is the formal
complex of that cube, with the heights lowered by the number of negative crossings. -/
theorem khovanovBracket_obj_of_isCommCube {s : List Bool} (T : OrientedTangleDiagram s)
    (h : IsCommCube T.cubeFreeMap) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    (khovanovBracket T lo so).obj = cubeComplex T.cubeFreeMap h lo so T.numNegative := by
  rfl

/-- **The Khovanov bracket regarded within `Kob`** is the formal complex of the cube of the
classes of the edge cobordisms modulo the local relations, as soon as the square faces of the
cube of cobordisms commute. -/
theorem toKob_obj_khovanovBracket_of_isCommCube {s : List Bool} (T : OrientedTangleDiagram s)
    (h : IsCommCube T.cubeFreeMap) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) :
    (toKob s.length).obj (khovanovBracket T lo so) = bracket T lo so := by
  have h' : IsCommCube T.cubeEdgeMap := h.map_functor (Cob3l.quotient s.length)
  refine ObjectProperty.FullSubcategory.ext ?_
  rw [bracket_obj_of_isCommCube T h' lo so]
  change ((Cob3l.quotient s.length).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).obj
    (khovanovBracket T lo so).obj = _
  rw [khovanovBracket_obj_of_isCommCube T h lo so]
  exact mapHomologicalComplex_cubeComplex (Cob3l.quotient s.length) T.cubeFreeMap h lo so _

/-- The bracket does not depend, up to isomorphism of complexes, on the order of the crossings
and on the order in which the states are listed. -/
theorem nonempty_bracket_obj_iso {s : List Bool} (T : OrientedTangleDiagram s)
    (lo lo' : LinearOrder T.Crossing) (so so' : LinearOrder T.State) :
    Nonempty ((bracket T lo so).obj ≅ (bracket T lo' so').obj) := by
  by_cases h : IsCommCube T.cubeEdgeMap
  · rw [bracket_obj_of_isCommCube T h lo so, bracket_obj_of_isCommCube T h lo' so']
    exact nonempty_cubeComplex_iso T.cubeEdgeMap h lo lo' so so' T.numNegative
  · rw [bracket_obj_of_not_isCommCube T h lo so, bracket_obj_of_not_isCommCube T h lo' so']
    exact ⟨Iso.refl _⟩

end BarNatan
