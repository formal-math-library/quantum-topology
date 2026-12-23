/-
Tests for the Khovanov bracket with embedded cobordisms.
-/
import Canon.BarNatan.Bracket.DiskBracket
import Canon.BarNatan.Bracket.Sanity
import Canon.BarNatan.OrientedTangleDiagram.Sanity
import Canon.Lemmas.BarNatan.BracketInvariance
import Canon.Lemmas.BarNatan.DiskCob3.CrossingEnds
import Canon.Lemmas.BarNatan.DiskCob3.DrawingCube
import Canon.Lemmas.BarNatan.DiskCob3.JoinedEnds
import Canon.Lemmas.BarNatan.DiskCob3.PictureUnit
import Canon.Lemmas.BarNatan.TangleActUnoriented
import Canon.Lemmas.BarNatan.TanglePicture.Parts

/-!
# Tests for the Khovanov bracket with embedded cobordisms

* Drawings: every diagram has one; the arcs of a drawing join the ends and darts as the diagram
  says, its closed arcs are the closed curves of the diagram, and they lie in the regions in which
  the diagram has them, so that a picture with a circle on the right of a strand is no drawing of
  the diagram with the circle on the left.
* A single crossing: the two smoothings join the same ends as the abstract smoothings, the
  cobordism between them is the saddle, and the bracket is the complex with this saddle as its
  differential, in the degrees `0` and `1` for a positive crossing and `-1` and `0` for a negative
  one.
* The left-handed trefoil: the edges of the cube carry the signs of the source's figure.
* The bracket does not depend, up to isomorphism, on the drawing, on the record of the diagram and
  on the auxiliary orders.
* Within `Kob` the bracket keeps its summands, and two chain maps agree exactly when their entries
  agree modulo the local relations.
-/

namespace BarNatan.DiskBracketSanity

open Set Metric CategoryTheory
open OrientedTangleDiagramSanity (crossingCode crossing strandCircleCode)
open BracketSanity (trefoil)

variable {k : ℕ}

/-! ### Drawings -/

/-- Every tangle diagram has a drawing. -/
theorem nonempty_drawing (T : TangleDiagram k) : Nonempty T.Drawing :=
  PlanarArcDiagram.nonempty_drawing _

/-- The arcs of a drawing join the same ends and darts as the arcs of the diagram. -/
theorem mark_mem_connectedComponentIn {T : TangleDiagram k} (P : T.Drawing)
    (x y : ArcEnd T.Crossing (fun _ => 4) k) :
    P.mark y ∈ connectedComponentIn (⋃₀ P.arcs) (P.mark x) ↔ y = x ∨ y = T.arcs.pair x :=
  P.isRecord.mark_mem_connectedComponentIn x y

/-- A drawing has as many closed arcs as the diagram has closed curves without crossings. -/
theorem ncard_isJordanCurve {T : TangleDiagram k} (P : T.Drawing) :
    {A ∈ P.arcs | Jordan.IsJordanCurve A}.ncard = T.arcs.loops := by
  obtain ⟨L, R, h⟩ := P.isRecord
  rw [← h.closed_arcs.image_eq, h.closed_arcs.injOn.ncard_image, ncard_univ,
    Nat.card_eq_fintype_card]
  exact Fintype.card_fin _

/-! ### Smoothings and saddles -/

/-- The arcs of the diagram of a single crossing run from the crossing to the ends. -/
theorem arcs_crossingCode (o : Bool) : (crossingCode o).arcs = ArcDiagram.radial 4 :=
  ArcDiagram.ext (by decide +revert) rfl

/-- **A single crossing.**  In every drawing of the diagram with one crossing, whose arcs run from
the crossing to the ends, the smoothings are those of the crossing, and the cobordism between them
is the saddle. -/
theorem exists_iso_crossing (o : Bool) (P : (crossingCode o).Drawing) :
    ∃ θ : ∀ b, P.smoothing (fun _ => b) ≅ DiskCob3.crossing o b, ∀ b b',
      P.cubeCob (fun _ => b) (fun _ => b') ≫ (θ b').hom =
        (θ b).hom ≫ DiskCob3.crossingCob o b b' := by
  obtain ⟨α⟩ := P.isCollared.nonempty_act_iso_eval P.isRecord (arcs_crossingCode o)
  exact ⟨fun b => α.app fun _ => DiskCob3.crossing o b, fun b b' =>
    α.hom.naturality (X := fun _ => DiskCob3.crossing o b) (Y := fun _ => DiskCob3.crossing o b')
      fun _ => DiskCob3.crossingCob o b b'⟩

/-- **The ends of a smoothing.**  The curve of a smoothing of a single crossing joins the same ends
as the abstract smoothing of the crossing. -/
theorem mem_connectedComponentIn_smoothing (o b : Bool) (P : (crossingCode o).Drawing)
    (p q : Fin 4) : (Circle.exp (markAngle 4 q) : ℂ) ∈
        connectedComponentIn (P.smoothing fun _ => b).curve (Circle.exp (markAngle 4 p)) ↔
      q = p ∨ q = (crossingSmoothing o b).pair p := by
  obtain ⟨θ, -⟩ := exists_iso_crossing o P
  exact (DiskCob3.mem_connectedComponentIn_iff_of_iso (θ b) (Circle.norm_coe _)
    (Circle.norm_coe _)).trans (DiskCob3.mem_connectedComponentIn_crossing_iff o b p q)

/-- The smoothing of a diagram without crossings is the diagram itself. -/
theorem curve_smoothing_of_isEmpty (T : TangleDiagram k) [IsEmpty T.Crossing] (P : T.Drawing)
    (t : T.State) : (P.smoothing t).curve = ⋃₀ P.arcs := by
  change P.actCurve _ = _
  rw [ArcPicture.actCurve, iUnion_of_empty, union_empty]

/-- **A drawing shows on which side of a strand a closed curve lies.**  The strand runs from the top
to the bottom of the disc, and the point `1` of the circle, the base point, is on its right.  The
closed curve touches the region of the base point exactly when it lies on the right of the strand in
the diagram, where the region of the base point has the number `1`. -/
theorem inter_closure_nonempty_iff (r : Fin 2) (P : (strandCircleCode r).Drawing)
    (t : (strandCircleCode r).State) {z : ℂ} (hz : z ∈ (P.smoothing t).curve)
    (hJ : Jordan.IsJordanCurve (connectedComponentIn (P.smoothing t).curve z)) :
    (connectedComponentIn (P.smoothing t).curve z ∩
      closure (connectedComponentIn (closedBall 0 1 \ (P.smoothing t).curve) 1)).Nonempty ↔
        r = 1 := by
  have : IsEmpty (strandCircleCode r).Crossing := inferInstanceAs (IsEmpty (Fin 0))
  rw [curve_smoothing_of_isEmpty] at hz hJ ⊢
  obtain ⟨A, hA, hzA⟩ := hz
  rw [ArcPicture.connectedComponentIn_sUnion_arcs hA hzA] at hJ ⊢
  obtain ⟨L, R, h⟩ := P.isRecord
  obtain ⟨l, -, rfl⟩ := h.closed_arcs.surjOn ⟨hA, hJ⟩
  have h1 : (1 : ℂ) ∈ R ((strandCircleCode r).outside.base none) := by
    simpa [HoledDisc.point, P.isCollared.start_none] using h.base none
  have hs : P.surface = closedBall 0 1 := by
    exact (congrArg (closedBall 0 1 \ ·) (iUnion_of_empty (ι := Fin 0) _)).trans sdiff_empty
  obtain ⟨w, -, hw⟩ := h.regions.mapsTo (mem_univ ((strandCircleCode r).outside.base none))
  rw [hs] at hw
  rw [hw] at h1
  rw [← connectedComponentIn_eq h1, ← hw, ← h.sides]
  change (1 : Fin 3) ∈ s(Fin.castSucc r, (2 : Fin 3)) ↔ r = 1
  clear * -
  clear this
  decide +revert

/-! ### The bracket -/

/-- The number of summands of the chain object in degree `j`: the number of states with `j + n₋`
crossings smoothed by their `1`-smoothing. -/
theorem card_diskBracket_X {s : List Bool} (T : OrientedTangleDiagram s) (P : T.Drawing)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (j : ℤ) :
    Fintype.card ((diskBracket T P lo so).obj.X j).ι =
      (cubeLayer T.Crossing T.numNegative j).card :=
  Fintype.card_fin _

/-- **The degrees.**  The bracket of a positive crossing has one summand in each of the degrees `0`
and `1`, and the bracket of a negative crossing has one in each of the degrees `-1` and `0`. -/
theorem card_diskBracket_crossing (o a c : Bool) (P : (crossing o a c).Drawing)
    (lo : LinearOrder (crossing o a c).Crossing) (so : LinearOrder (crossing o a c).State) :
    Fintype.card ((diskBracket (crossing o a c) P lo so).obj.X (-1)).ι =
        (if (crossing o a c).sign (0 : Fin 1) = 1 then 0 else 1) ∧
      Fintype.card ((diskBracket (crossing o a c) P lo so).obj.X 0).ι = 1 ∧
      Fintype.card ((diskBracket (crossing o a c) P lo so).obj.X 1).ι =
        if (crossing o a c).sign (0 : Fin 1) = 1 then 1 else 0 := by
  rw [card_diskBracket_X, card_diskBracket_X, card_diskBracket_X]
  clear P lo so
  decide +revert

/-- The entries of the differential are the signed edge maps of the cube of smoothings. -/
theorem diskBracket_d_apply {s : List Bool} (T : OrientedTangleDiagram s) (P : T.Drawing)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (j : ℤ)
    (p : Fin (cubeLayer T.Crossing T.numNegative j).card)
    (q : Fin (cubeLayer T.Crossing T.numNegative (j + 1)).card) :
    (diskBracket T P lo so).obj.d j (j + 1) p q = cubeEdge (fun s s' =>
      (Free.embedding ℤ (DiskCob3 (circlePoints _))).map (P.cubeCob s s')) lo
        (cubeVertex so T.numNegative j p) (cubeVertex so T.numNegative (j + 1) q) :=
  congrFun (congrFun (cubeComplex_d _ P.isCommCube_map_cubeCob lo so T.numNegative j) p) q

/-- **The bracket of a single crossing** is the saddle: the differential between its two summands
is, up to isomorphisms of the summands, the saddle from the `0`-smoothing to the `1`-smoothing. -/
theorem exists_iso_diskBracket_crossing (o a c : Bool) (P : (crossing o a c).Drawing)
    (lo : LinearOrder (crossing o a c).Crossing) (so : LinearOrder (crossing o a c).State) (j : ℤ)
    (p : ((diskBracket (crossing o a c) P lo so).obj.X j).ι)
    (q : ((diskBracket (crossing o a c) P lo so).obj.X (j + 1)).ι) :
    ∃ (α : ((diskBracket (crossing o a c) P lo so).obj.X j).X p ≅
        (Free.embedding ℤ (DiskCob3 (circlePoints 4))).obj (DiskCob3.crossing o false))
      (β : ((diskBracket (crossing o a c) P lo so).obj.X (j + 1)).X q ≅
        (Free.embedding ℤ (DiskCob3 (circlePoints 4))).obj (DiskCob3.crossing o true)),
      (diskBracket (crossing o a c) P lo so).obj.d j (j + 1) p q ≫ β.hom =
        α.hom ≫ (Free.embedding ℤ (DiskCob3 (circlePoints 4))).map
          (DiskCob3.crossingCob o false true) := by
  obtain ⟨θ, hθ⟩ := exists_iso_crossing o P
  let F := Free.embedding ℤ (DiskCob3 (circlePoints 4))
  have key (s t : (crossing o a c).State) (h : cubeHeight t = cubeHeight s + 1) :
      ∃ (α : F.obj (P.smoothing s) ≅ F.obj (DiskCob3.crossing o false))
        (β : F.obj (P.smoothing t) ≅ F.obj (DiskCob3.crossing o true)),
        cubeEdge (fun s s' => F.map (P.cubeCob s s')) lo s t ≫ β.hom =
          α.hom ≫ F.map (DiskCob3.crossingCob o false true) := by
    have h' : ∀ s t : Fin 1 → Bool, cubeHeight t = cubeHeight s + 1 →
      s = (fun _ => false) ∧ t = fun _ => true := by decide
    obtain ⟨rfl, rfl⟩ := h' s t h
    refine ⟨F.mapIso (θ false), F.mapIso (θ true), ?_⟩
    have h1 : cubeEdge (fun s s' => F.map (P.cubeCob s s')) lo (fun _ => false) (fun _ => true) =
        F.map (P.cubeCob (fun _ => false) fun _ => true) := by
      have he : IsCubeEdge (ι := Fin 1) (fun _ => false) fun _ => true := by decide
      have h2 : cubeSign (ι := Fin 1) lo (fun _ => false) (fun _ => true) = 1 := by simp [cubeSign]
      exact (cubeEdge_eq _ lo he).trans ((congrArg (· • _) h2).trans (one_smul ℤ _))
    exact (congrArg (· ≫ F.map (θ true).hom) h1).trans ((F.map_comp _ _).symm.trans
      ((congrArg F.map (hθ false true)).trans (F.map_comp _ _)))
  have hp := (mem_cubeLayer_iff _ _ _).1 (cubeVertex_mem so ((crossing o a c).numNegative : ℤ) j p)
  have hq := (mem_cubeLayer_iff _ _ _).1
    (cubeVertex_mem so ((crossing o a c).numNegative : ℤ) (j + 1) q)
  obtain ⟨α, β, h⟩ := key (cubeVertex so (crossing o a c).numNegative j p)
    (cubeVertex so (crossing o a c).numNegative (j + 1) q) (by omega)
  exact ⟨α, β, (congrArg (· ≫ β.hom) (diskBracket_d_apply (crossing o a c) P lo so j p q)).trans h⟩

/-- The bracket of a diagram does not depend on the drawing, nor on the record of the diagram, nor
on the orders of the crossings and of the states, up to isomorphism. -/
theorem nonempty_diskBracket_iso {s : List Bool} {T T' : OrientedTangleDiagram s} (h : T.Iso T')
    (P : T.Drawing) (P' : T'.Drawing) (lo : LinearOrder T.Crossing) (so : LinearOrder T.State)
    (lo' : LinearOrder T'.Crossing) (so' : LinearOrder T'.State) :
    Nonempty (diskBracket T P lo so ≅ diskBracket T' P' lo' so') := by
  obtain ⟨e, θ, hθ⟩ := P.exists_iso_of_iso h.toTangleDiagram P'
  obtain ⟨α⟩ := nonempty_cubeComplex_iso_of_reindex e P.isCommCube_map_cubeCob
    P'.isCommCube_map_cubeCob
    (fun s => (Free.embedding ℤ _).mapIso (θ s)) (fun s s' => by
      rw [Functor.mapIso_hom, Functor.mapIso_hom, ← Functor.map_comp, ← Functor.map_comp, hθ])
    lo so lo' so' T.numNegative
  have hn : T'.numNegative = T.numNegative := h.codeIso.numNegative_eq.symm
  rw [diskBracket, diskBracket]
  simp only [hn]
  exact ⟨ObjectProperty.isoMk _ α⟩

/-- **The signs of the trefoil.**  With the crossings of the left-handed trefoil in their usual
order, the differential has a minus sign at the edges `01⋆`, `10⋆`, `1⋆0` and `1⋆1` of the cube of
states, and a plus sign at the other eight edges. -/
theorem diskBracket_trefoil_d (P : trefoil.Drawing) (so : LinearOrder (Fin 3 → Bool)) (j : ℤ)
    (p : Fin (cubeLayer (Fin 3) 3 j).card) (q : Fin (cubeLayer (Fin 3) 3 (j + 1)).card)
    (h : IsCubeEdge (cubeVertex so 3 j p) (cubeVertex so 3 (j + 1) q)) :
    (diskBracket trefoil P (inferInstance : LinearOrder (Fin 3)) so).obj.d j (j + 1) p q =
      (if (cubeVertex so 3 j p, cubeVertex so 3 (j + 1) q) ∈
          ({(![false, true, false], ![false, true, true]),
            (![true, false, false], ![true, false, true]),
            (![true, false, false], ![true, true, false]),
            (![true, false, true], ![true, true, true])} :
              Finset ((Fin 3 → Bool) × (Fin 3 → Bool))) then -1 else 1 : ℤ) •
        (Free.embedding ℤ (DiskCob3 (circlePoints 0))).map
          (P.cubeCob (cubeVertex so 3 j p) (cubeVertex so 3 (j + 1) q)) := by
  refine (diskBracket_d_apply trefoil P _ so j p q).trans ((cubeEdge_eq _ _ h).trans
    (congrArg (· • _) ?_))
  generalize cubeVertex so 3 j p = s at h ⊢
  generalize cubeVertex so 3 (j + 1) q = t at h ⊢
  revert s t
  decide

/-! ### Formal complexes modulo the local relations -/

/-- Within `Kob` the bracket keeps its summands in every degree. -/
theorem card_toDiskKob_obj_X {s : List Bool} (T : OrientedTangleDiagram s) (P : T.Drawing)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (j : ℤ) :
    Fintype.card (((toDiskKob s.length).obj (diskBracket T P lo so)).obj.X j).ι =
      (cubeLayer T.Crossing T.numNegative j).card :=
  Fintype.card_fin _

/-- Two chain maps of formal complexes of cobordisms agree in `Kob` exactly when their entries
agree modulo the relations `S`, `T` and `4Tu`. -/
theorem toDiskKob_map_eq_iff {K L : Kom (Mat_ (Free ℤ (DiskCob3 (circlePoints k))))}
    (f g : K ⟶ L) : (toDiskKob k).map f = (toDiskKob k).map g ↔ ∀ i p q,
      Preadditive.idealRel (DiskCob3.LocalRelation _) (f.hom.f i p q) (g.hom.f i p q) := by
  have key : ∀ i p q, (CategoryTheory.Quotient.functor (Preadditive.idealRel
      (DiskCob3.LocalRelation (circlePoints k)))).map (f.hom.f i p q) =
        (CategoryTheory.Quotient.functor _).map (g.hom.f i p q) ↔
      Preadditive.idealRel (DiskCob3.LocalRelation _) (f.hom.f i p q) (g.hom.f i p q) :=
    fun i p q => CategoryTheory.Quotient.functor_map_eq_iff _ _ _
  simp only [← key]
  refine ⟨fun h i p q => congrFun (congrFun (congrArg (fun φ => φ.hom.f i) h) p) q, fun h => ?_⟩
  exact ObjectProperty.hom_ext _ (HomologicalComplex.hom_ext _ _ fun i =>
    funext fun p => funext fun q => h i p q)

end BarNatan.DiskBracketSanity
