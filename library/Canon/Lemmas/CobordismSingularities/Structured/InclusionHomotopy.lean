import Canon.CobordismSingularities.NaturalHomotopy
import Canon.Lemmas.CobordismSingularities.Structured.InclusionHeight

/-!
# The placements of shorter data are homotopic maps

For `a > 0` the placements at the radial coordinate `a` form a map of the bordisms of the shorter
datum to those of the datum, and this map is homotopic to the inclusion naturally in the pointed
sets and the levels.

## Main definitions

* `StructuredSingularityDatum.movedPlacement X ha w`: a bordism of the shorter datum placed at a
  radial coordinate that moves, along the parameters, from `1` to `a` by the weights `w` of the
  vertices.
* `StructuredSingularityDatum.placement X ha`: the map of placements at `a`.

## Main results

* `StructuredSingularityDatum.exists_placement_homotopic`: the homotopy.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Bundle HigherBord HigherCat

open scoped ContDiff

noncomputable section

namespace CobordismSingularities

variable {n k l l' m m' : ℕ} {K K' : Fin n → ℕ}

/-- Two functions that agree on the extended simplex rescale graphs alike. -/
theorem scaleGraph_preimage_congr {F B : Type} {E : B → Type} {g g' : (Fin (l + 1) → ℝ) → ℝ}
    (h : ∀ s : ExtSimplex l, g s.1 = g' s.1) (S : Set (GraphInf F E n l)) :
    scaleGraph g ⁻¹' S = scaleGraph g' ⁻¹' S := by
  ext z
  simp [scaleGraph, h]

/-- Two functions that agree on the extended simplex rescale walls alike. -/
theorem scaleWall_preimage_congr {g g' : (Fin (l + 1) → ℝ) → ℝ}
    (h : ∀ s : ExtSimplex l, g s.1 = g' s.1) (S : Set (WallGraph n l)) :
    scaleWall g ⁻¹' S = scaleWall g' ⁻¹' S := by
  ext z
  simp [scaleWall, scaleSource, h]

/-- Restriction of graphs along a map of parameters commutes with rescaling by the pulled back
function. -/
theorem map_preimage_scaleGraph_comp {F B : Type} {E : B → Type} (f : Fin (l' + 1) → Fin (l + 1))
    {g : (Fin (l + 1) → ℝ) → ℝ} {g' : (Fin (l' + 1) → ℝ) → ℝ}
    (h : ∀ s : ExtSimplex l', g (ExtSimplex.map f s).1 = g' s.1) (S : Set (GraphInf F E n l)) :
    GraphInf.map f ⁻¹' (scaleGraph g ⁻¹' S) = scaleGraph g' ⁻¹' (GraphInf.map f ⁻¹' S) := by
  ext z
  simp [scaleGraph, GraphInf.map, TotalInf.map, h]

/-- Restriction of walls along a map of parameters commutes with rescaling by the pulled back
function. -/
theorem map_preimage_scaleWall_comp (f : Fin (l' + 1) → Fin (l + 1))
    {g : (Fin (l + 1) → ℝ) → ℝ} {g' : (Fin (l' + 1) → ℝ) → ℝ}
    (h : ∀ s : ExtSimplex l', g (ExtSimplex.map f s).1 = g' s.1) (S : Set (WallGraph n l)) :
    WallGraph.map f ⁻¹' (scaleWall g ⁻¹' S) = scaleWall g' ⁻¹' (WallGraph.map f ⁻¹' S) := by
  ext z
  simp [scaleWall, scaleSource, WallGraph.map, mapSource, TotalInf.map, h]

/-- The inverse radial coordinate that moves from `1` to `a` by the weights `w` of the vertices. -/
def movingScale (a : ℝ) (w : Fin (l + 1) → ℝ) (s : Fin (l + 1) → ℝ) : ℝ :=
  1 + (a⁻¹ - 1) * Real.smoothTransition (∑ i, w i * s i)

/-- The moving scale is smooth. -/
theorem contDiff_movingScale (a : ℝ) (w : Fin (l + 1) → ℝ) : ContDiff ℝ ∞ (movingScale a w) :=
  contDiff_const.add (contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (ContDiff.sum fun i _ => contDiff_const.mul (contDiff_apply ℝ ℝ i))))

/-- The moving scale lies between `1` and `a⁻¹`. -/
theorem le_movingScale (a : ℝ) (w : Fin (l + 1) → ℝ) (s : Fin (l + 1) → ℝ) :
    min 1 a⁻¹ ≤ movingScale a w s := by
  unfold movingScale
  have h0 := Real.smoothTransition.nonneg (∑ i, w i * s i)
  have h1 := Real.smoothTransition.le_one (∑ i, w i * s i)
  rcases le_total (1 : ℝ) a⁻¹ with hle | hle
  · rw [min_eq_left hle]
    nlinarith
  · rw [min_eq_right hle]
    nlinarith

/-- The moving scale pulls back along maps of vertices with the weights. -/
theorem movingScale_map (a : ℝ) (w : Fin (l + 1) → ℝ) (f : Fin (l' + 1) → Fin (l + 1))
    (s : ExtSimplex l') :
    movingScale a w (ExtSimplex.map f s).1 = movingScale a (w ∘ f) s.1 := by
  unfold movingScale
  congr 3
  show ∑ j, w j * ExtSimplex.pushforward f s.1 j = _
  simp only [ExtSimplex.pushforward, ContinuousLinearMap.pi_apply,
    sum_apply, ContinuousLinearMap.proj_apply, Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ f fun i => (w ∘ f) i * s.1 i]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i hi => ?_
  rw [Function.comp_apply, (Finset.mem_filter.1 hi).2]

/-- With constant weights the moving scale is constant on the extended simplex. -/
theorem movingScale_const (a : ℝ) (s : ExtSimplex l) :
    movingScale a (fun _ => 0) s.1 = 1 ∧ movingScale a (fun _ => 1) s.1 = a⁻¹ := by
  have h : ∑ i, s.1 i = 1 := s.2
  constructor <;> simp [movingScale, h]

namespace StructuredSingularityDatum

variable (X : StructuredSingularityDatum n (k + 1)) {a : ℝ}

/-- The inclusion of a bordism has empty deepest stratum. -/
theorem toLonger_strata_last (p : X.below.toStructuredShape.Tuple m K l) (β : Fin m) :
    (X.toLonger p).strata (Fin.last (k + 1)) β = ∅ := by
  show X.toStructuredShape.shiftGraphs p.strata (Fin.last (k + 1)) β = ∅
  simp [StructuredShape.shiftGraphs]

/-- A bordism of the shorter datum placed at a radial coordinate that moves from `1` to `a` by
the weights of the vertices. -/
def movedPlacement (ha : 0 < a) (w : Fin (l + 1) → ℝ)
    (p : X.below.toStructuredShape.Tuple m K l) : X.toStructuredShape.Tuple m K l :=
  ((X.toLonger p).exists_scale (X.toLonger_strata_last p) (contDiff_movingScale a w)
    (lt_min one_pos (inv_pos.2 ha)) (le_movingScale a w)).choose

/-- The intervals, strata and walls of a moved placement. -/
theorem movedPlacement_spec (ha : 0 < a) (w : Fin (l + 1) → ℝ)
    (p : X.below.toStructuredShape.Tuple m K l) :
    (X.movedPlacement ha w p).intervals = p.intervals ∧
      (∀ j β, (X.movedPlacement ha w p).strata j β =
        scaleGraph (movingScale a w) ⁻¹' (X.toLonger p).strata j β) ∧
      ∀ i j β, (X.movedPlacement ha w p).walls i j β =
        scaleWall (movingScale a w) ⁻¹' (X.toLonger p).walls i j β :=
  ((X.toLonger p).exists_scale (X.toLonger_strata_last p) (contDiff_movingScale a w)
    (lt_min one_pos (inv_pos.2 ha)) (le_movingScale a w)).choose_spec

/-- Moved placements commute with the spatial structure maps. -/
theorem movedPlacement_spatial (ha : 0 < a) (w : Fin (l + 1) → ℝ)
    (f : Fin (l' + 1) → Fin (l + 1)) (p : X.below.toStructuredShape.Tuple m K l) :
    StructuredShape.Tuple.spatial f (X.movedPlacement ha w p) =
      X.movedPlacement ha (w ∘ f) (StructuredShape.Tuple.spatial f p) := by
  obtain ⟨hI, hS, hW⟩ := X.movedPlacement_spec ha w p
  obtain ⟨hI', hS', hW'⟩ :=
    X.movedPlacement_spec ha (w ∘ f) (StructuredShape.Tuple.spatial f p)
  refine StructuredShape.Tuple.ext ?_ (fun j β => ?_) fun i j β => ?_
  · rw [hI']
    exact congrArg (fun (I : ∀ d : Fin n, IntSimplex (K d) l) d => (I d).spatial f) hI
  · rw [hS', X.toLonger_spatial]
    show GraphInf.map f ⁻¹' _ = scaleGraph _ ⁻¹' (GraphInf.map f ⁻¹' _)
    rw [hS, map_preimage_scaleGraph_comp f (movingScale_map a w f)]
  · rw [hW', X.toLonger_spatial]
    show WallGraph.map f ⁻¹' _ = scaleWall _ ⁻¹' (WallGraph.map f ⁻¹' _)
    rw [hW, map_preimage_scaleWall_comp f (movingScale_map a w f)]

/-- Moved placements commute with the simplicial structure maps. -/
theorem movedPlacement_reindex (ha : 0 < a) (w : Fin (l + 1) → ℝ)
    (g : ∀ d : Fin n, Fin (K' d + 1) →o Fin (K d + 1))
    (p : X.below.toStructuredShape.Tuple m K l) :
    X.movedPlacement ha w (StructuredShape.Tuple.reindex g p) =
      StructuredShape.Tuple.reindex g (X.movedPlacement ha w p) := by
  obtain ⟨hI, hS, hW⟩ := X.movedPlacement_spec ha w p
  obtain ⟨hI', hS', hW'⟩ := X.movedPlacement_spec ha w (StructuredShape.Tuple.reindex g p)
  refine StructuredShape.Tuple.ext ?_ (fun j β => ?_) fun i j β => ?_
  · rw [hI']
    exact (congrArg (fun (I : ∀ d : Fin n, IntSimplex (K d) l) d => (I d).reindex (g d)) hI).symm
  · rw [hS', X.toLonger_reindex]
    show scaleGraph _ ⁻¹' ((X.toLonger p).strata j β ∩ {z | z.1.1.2 ∈ boxFamily fun d =>
        ((X.toLonger p).intervals d).reindex (g d)}) = (X.movedPlacement ha w p).strata j β ∩
      {z | z.1.1.2 ∈ boxFamily fun d => ((X.movedPlacement ha w p).intervals d).reindex (g d)}
    rw [hS, hI]
    rfl
  · rw [hW', X.toLonger_reindex]
    show scaleWall _ ⁻¹' ((X.toLonger p).walls i j β ∩ {z | z.1.1.1.2 ∈ boxFamily fun d =>
        ((X.toLonger p).intervals d).reindex (g d)}) = (X.movedPlacement ha w p).walls i j β ∩
      {z | z.1.1.1.2 ∈ boxFamily fun d => ((X.movedPlacement ha w p).intervals d).reindex (g d)}
    rw [hW, hI]
    rfl

/-- Moved placements commute with the action of pointed maps. -/
theorem movedPlacement_gamma (ha : 0 < a) (w : Fin (l + 1) → ℝ)
    (f : Fin (m + 1) → Fin (m' + 1)) (p : X.below.toStructuredShape.Tuple m K l) :
    X.movedPlacement ha w (StructuredShape.Tuple.gamma f p) =
      StructuredShape.Tuple.gamma f (X.movedPlacement ha w p) := by
  obtain ⟨hI, hS, hW⟩ := X.movedPlacement_spec ha w p
  obtain ⟨hI', hS', hW'⟩ := X.movedPlacement_spec ha w (StructuredShape.Tuple.gamma f p)
  refine StructuredShape.Tuple.ext ?_ (fun j b => ?_) fun i j b => ?_
  · rw [hI']
    exact hI.symm
  · rw [hS', X.toLonger_gamma]
    show scaleGraph _ ⁻¹' (⋃ β, ⋃ (_ : f β.succ = b.succ), (X.toLonger p).strata j β) =
      ⋃ β, ⋃ (_ : f β.succ = b.succ), (X.movedPlacement ha w p).strata j β
    simp only [Set.preimage_iUnion, hS]
  · rw [hW', X.toLonger_gamma]
    show scaleWall _ ⁻¹' (⋃ β, ⋃ (_ : f β.succ = b.succ), (X.toLonger p).walls i j β) =
      ⋃ β, ⋃ (_ : f β.succ = b.succ), (X.movedPlacement ha w p).walls i j β
    simp only [Set.preimage_iUnion, hW]

/-- At the weights zero a moved placement is the inclusion. -/
theorem movedPlacement_zero (ha : 0 < a) (p : X.below.toStructuredShape.Tuple m K l) :
    X.movedPlacement ha (fun _ => 0) p = X.toLonger p := by
  obtain ⟨hI, hS, hW⟩ := X.movedPlacement_spec ha (fun _ => 0) p
  refine StructuredShape.Tuple.ext hI (fun j β => ?_) fun i j β => ?_
  · rw [hS, scaleGraph_preimage_congr (g' := fun _ => 1) fun s => (movingScale_const a s).1]
    ext z
    simp [scaleGraph, mulFirst_one]
  · rw [hW, scaleWall_preimage_congr (g' := fun _ => 1) fun s => (movingScale_const a s).1]
    ext z
    simp [scaleWall, scaleSource, mulFirst_one]

/-- The placements at the radial coordinate `a`, as a map of `Γ`-objects. -/
def placement (ha : 0 < a) : X.below.bord ⟶ X.bord where
  app M :=
    { app := fun K =>
        { app := fun L => TypeCat.ofHom fun p => X.movedPlacement ha (fun _ => 1) p
          naturality := fun L L' f => by
            ext p : 3
            exact (X.movedPlacement_spatial ha (fun _ => 1) f.unop.toOrderHom p).symm }
      naturality := fun K K' g => by
        ext L p : 4
        exact X.movedPlacement_reindex ha _ (fun d => (g.unop d).toOrderHom) p }
  naturality M M' f := by
    ext K L p : 6
    exact X.movedPlacement_gamma ha _ f.hom.toFun p

/-- A placement at `a` has the strata and the walls of the bordism at the radial coordinate `a`
and nothing in the deepest codimension. -/
theorem placement_spec (ha : 0 < a) {M : SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (p : ((X.below.bord.obj M).obj K).obj L) :
    ((((X.placement ha).app M).app K).app L p).1.1 = p.1.1 ∧
      (∀ β, ((((X.placement ha).app M).app K).app L p).1.2.1 (Fin.last (k + 1)) β = ∅) ∧
      (∀ (j : Fin (k + 1)) β, ((((X.placement ha).app M).app K).app L p).1.2.1 j.castSucc β =
        GraphInf.shift a '' p.1.2.1 j β) ∧
      (∀ j β, ((((X.placement ha).app M).app K).app L p).1.2.2 (Fin.last k) j β = ∅) ∧
      ∀ (i : Fin k) j β, ((((X.placement ha).app M).app K).app L p).1.2.2 i.castSucc j β =
        WallGraph.shiftBy a '' p.1.2.2 i j β := by
  obtain ⟨hI, hS, hW⟩ := X.movedPlacement_spec ha (fun _ => 1) p
  refine ⟨hI, fun β => ?_, fun j β => ?_, fun j β => ?_, fun i j β => ?_⟩
  · exact (hS _ β).trans ((congrArg (scaleGraph _ ⁻¹' ·)
      (X.toLonger_strata_last (K := fun d => (K.unop d).len) p β)).trans Set.preimage_empty)
  · refine (hS _ β).trans ?_
    rw [scaleGraph_preimage_congr (g' := fun _ => a⁻¹) fun s => (movingScale_const a s).2]
    show scaleGraph _ ⁻¹' X.toStructuredShape.shiftGraphs p.1.2.1 j.castSucc β = _
    simp only [StructuredShape.shiftGraphs, Fin.lastCases_castSucc]
    exact scaleGraph_preimage_shift ha.ne' _
  · refine (hW _ j β).trans ?_
    show scaleWall _ ⁻¹' StructuredShape.shiftWalls p.1.2.2 (Fin.last k) j β = _
    simp [StructuredShape.shiftWalls]
  · refine (hW _ j β).trans ?_
    rw [scaleWall_preimage_congr (g' := fun _ => a⁻¹) fun s => (movingScale_const a s).2]
    show scaleWall _ ⁻¹' StructuredShape.shiftWalls p.1.2.2 i.castSucc j β = _
    simp only [StructuredShape.shiftWalls, Fin.lastCases_castSucc]
    exact scaleWall_preimage_shift ha.ne' _

/-- The homotopy on one pointed set and one level: a simplex of the interval gives the weights of
its vertices. -/
def placementHomotopy (ha : 0 < a) (M : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    SSet.Homotopy ((X.inclusion.app M).app K) (((X.placement ha).app M).app K) where
  h :=
    { app := fun L => TypeCat.ofHom fun p => X.movedPlacement ha
        (fun v => (((SSet.stdSimplex.objEquiv p.2).toOrderHom v : ℕ) : ℝ)) p.1
      naturality := fun L L' f => by
        ext p : 3
        exact (X.movedPlacement_spatial ha
          (fun v => (((SSet.stdSimplex.objEquiv p.2).toOrderHom v : ℕ) : ℝ))
          f.unop.toOrderHom p.1).symm }
  h₀ := by
    ext L x
    have hw : (fun v => (((SSet.stdSimplex.objEquiv (SSet.ι₀.app L x).2).toOrderHom v : ℕ) : ℝ)) =
        fun _ => (0 : ℝ) := funext fun _ => Nat.cast_zero
    exact (congrArg (X.movedPlacement ha · x) hw).trans (X.movedPlacement_zero ha x)
  h₁ := by
    ext L x
    have hw : (fun v => (((SSet.stdSimplex.objEquiv (SSet.ι₁.app L x).2).toOrderHom v : ℕ) : ℝ)) =
        fun _ => (1 : ℝ) := funext fun _ => Nat.cast_one
    exact congrArg (X.movedPlacement ha · x) hw
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- **The radial coordinate of the inclusion is harmless.** For every `a > 0` the placements at
`a` form a map of `Γ`-objects of `n`-uple simplicial spaces that is homotopic to the inclusion
naturally in the pointed sets and the levels. -/
theorem exists_placement_homotopic (ha : 0 < a) :
    ∃ φ : X.below.bord ⟶ X.bord,
      (∀ M K L (p : ((X.below.bord.obj M).obj K).obj L),
        ((φ.app M).app K).app L p |>.1.1 = p.1.1 ∧
        (∀ β, (((φ.app M).app K).app L p).1.2.1 (Fin.last (k + 1)) β = ∅) ∧
        (∀ (j : Fin (k + 1)) β, (((φ.app M).app K).app L p).1.2.1 j.castSucc β =
          GraphInf.shift a '' p.1.2.1 j β) ∧
        ∀ (i : Fin k) j β, (((φ.app M).app K).app L p).1.2.2 i.castSucc j β =
          WallGraph.shiftBy a '' p.1.2.2 i j β) ∧
      AreNaturallyHomotopic (Functor.uncurry.map X.inclusion) (Functor.uncurry.map φ) := by
  refine ⟨X.placement ha, fun M K L p => ?_,
    .rel _ _ ⟨fun d => X.placementHomotopy ha d.1 d.2, fun d d' e => ?_⟩⟩
  · obtain ⟨h1, h2, h3, -, h5⟩ := X.placement_spec ha p
    exact ⟨h1, h2, h3, h5⟩
  · refine NatTrans.ext (funext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_)
    exact (X.movedPlacement_reindex ha _ (fun i => (e.2.unop i).toOrderHom) _).trans
      (congrArg (StructuredShape.Tuple.reindex fun i => (e.2.unop i).toOrderHom)
        (X.movedPlacement_gamma ha _ e.1.hom.toFun p.1))

end StructuredSingularityDatum

end CobordismSingularities
