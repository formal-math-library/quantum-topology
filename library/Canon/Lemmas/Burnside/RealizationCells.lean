/-
The cells of the realisation of a spatial refinement and the parts over sets of vertices.
-/
import Canon.Burnside.CellularClass
import Canon.Lemmas.BoxMap.WedgeCohomology
import Canon.Lemmas.Burnside.CubeConstant
import Canon.Lemmas.Burnside.CubeDevissage
import Canon.Lemmas.Burnside.CubeRestrictCohomology
import Canon.Lemmas.Burnside.CubeRestrictSplit
import Canon.Lemmas.Burnside.CubeWeightSets
import Canon.Lemmas.RelativeCohomology.CofibreSequence

/-!
# The filtration by cells and the parts over sets of vertices

The stage `m` of the filtration by cells of the realisation of a spatial refinement is the image
of the part of the realisation over the vertices of weight less than `m`, and the quotient of
two consecutive stages is the part over a level of the cube.  The union of a stage with a cell
of the next dimension is the image of the homotopy colimit of a sub-diagram, so its quotient by
the stage is the part over one vertex of a single sphere.  Hence the cellular cochain of a class
can be read in the cohomology of the levels.

## Main definitions

* `HomotopyCoherentDiagram.subDiagram`: the diagram on a family of subsets that the maps of a
  diagram preserve.
* `Burnside.SpatialRefinement.skeletonInclusion`: the inclusion of a stage of the filtration.
* `Burnside.SpatialRefinement.cellInclusion`: the sphere of an element as a strict map.

## Main results

* `Burnside.SpatialRefinement.range_skeletonInclusion`: the stages of the filtration by cells.
* `Burnside.SpatialRefinement.representsCellular_iff_restrict`: cellular cochains read in the
  cohomology of the levels.
-/

universe u v w

open CategoryTheory HomotopyCoherentDiagram AlgebraicTopology Topology

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C] {X : C → Type w} [∀ c, TopologicalSpace (X c)]
  {base : ∀ c, X c}

/-- The diagram on a family of subsets that contain the base points and that the maps of `G`
preserve. -/
def subDiagram (G : HomotopyCoherentDiagram X base) (Z : ∀ c, Set (X c))
    (hb : ∀ c, base c ∈ Z c)
    (hmap : ∀ {x y : C} (p : Quiver.Path x y) (t : Fin (p.length - 1) → unitInterval),
      ∀ a ∈ Z x, G.map p (t, a) ∈ Z y) :
    HomotopyCoherentDiagram (fun c => ↥(Z c)) (fun c => ⟨base c, hb c⟩) where
  map p := ⟨fun q => ⟨G.map p (q.1, q.2.1), hmap p q.1 q.2.1 q.2.2⟩, by fun_prop⟩
  map_base p t := Subtype.ext (G.map_base p t)
  map_nil x t a := Subtype.ext (G.map_nil x t a.1)
  map_zero p q t a h := Subtype.ext (G.map_zero p q t a.1 h)
  map_one p f g q t a h := Subtype.ext (G.map_one p f g q t a.1 h)
  map_id_first q t a := Subtype.ext (G.map_id_first q t a.1)
  map_id_middle p q t a hp hq := Subtype.ext (G.map_id_middle p q t a.1 hp hq)
  map_id_last p t a := Subtype.ext (G.map_id_last p t a.1)

end HomotopyCoherentDiagram

namespace Burnside

namespace SpatialRefinement

variable {n k : ℕ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube n)) FiniteSet.{u}}

/-- The vertices of weight less than `m` are restrictable to all vertices. -/
theorem isRestrictable_below_univ (n m : ℕ) : IsRestrictable (Cube.below n m) Set.univ :=
  fun _ _ hxy hx _ => ⟨trivial, Cube.mem_below.2
    (lt_of_le_of_lt (Cube.weight_le_of_hom hxy.some) (Cube.mem_below.1 hx))⟩

/-- The inclusion in the space of the realisation of its part over the vertices of weight less
than `m`, the stage `m` of the filtration by cells. -/
noncomputable def skeletonInclusion (R : SpatialRefinement F k) (m : ℕ) :
    C((CubePlus.restrictHocolim R.diagram (Cube.below n m)
        (Cube.isCofibreTriple_below n m).isConvex_left).right, R.realization.space.right) :=
  ContinuousMap.comp
    ⟨CubePlus.restrictHocolimUnivHomeomorph R.diagram,
      (CubePlus.restrictHocolimUnivHomeomorph R.diagram).continuous⟩
    (CubePlus.restrictHocolimMap R.diagram (Cube.isCofibreTriple_below n m).isConvex_left
      isConvex_univ (isRestrictable_below_univ n m))

/-- The inclusion of a stage keeps the base points. -/
theorem skeletonInclusion_pt (R : SpatialRefinement F k) (m : ℕ) :
    R.skeletonInclusion m (CubePlus.restrictHocolim R.diagram (Cube.below n m)
      (Cube.isCofibreTriple_below n m).isConvex_left).pt = R.realization.space.pt :=
  rfl

open Classical in
/-- The inclusion of the sphere of `x ∈ F(v)` in the wedge at `v`, and constant maps at the
other vertices. -/
noncomputable def cellFamily (v : Cube n) (x : (F.obj ⟨v⟩).carrier) (c : Cube n) :
    C(BoxMap.Wedge PUnit.{u + 1} k, BoxMap.Wedge (F.obj ⟨c⟩).carrier k) :=
  if h : c = v then h ▸ BoxMap.Wedge.incl k x else ContinuousMap.const _ BoxMap.Wedge.base

/-- The family at the vertex of the cell. -/
theorem cellFamily_self (v : Cube n) (x : (F.obj ⟨v⟩).carrier) :
    cellFamily (k := k) v x v = BoxMap.Wedge.incl k x := by
  rw [cellFamily, dif_pos rfl]

/-- The family at the other vertices. -/
theorem cellFamily_of_ne {v c : Cube n} (x : (F.obj ⟨v⟩).carrier) (h : c ≠ v)
    (y : BoxMap.Wedge PUnit.{u + 1} k) : cellFamily v x c y = BoxMap.Wedge.base := by
  rw [cellFamily, dif_neg h]
  rfl

/-- The family keeps the base points. -/
theorem cellFamily_base (v : Cube n) (x : (F.obj ⟨v⟩).carrier) (c : Cube n) :
    cellFamily (k := k) v x c BoxMap.Wedge.base = BoxMap.Wedge.base := by
  by_cases h : c = v
  · subst h
    rw [cellFamily_self]
    exact BoxMap.Wedge.incl_base k x
  · exact cellFamily_of_ne x h _

/-- A family of maps of the spaces of two diagrams is strict on a single vertex. -/
theorem map_family_singleton {X X' : Cube n → Type u} [∀ c, TopologicalSpace (X c)]
    [∀ c, TopologicalSpace (X' c)] {b : ∀ c, X c} {b' : ∀ c, X' c}
    (G : HomotopyCoherentDiagram X b) (G' : HomotopyCoherentDiagram X' b')
    (φ : ∀ c, X c → X' c) (v : Cube n) {a c : Cube n} (p : Quiver.Path a c)
    (ha : a ∈ ({v} : Set (Cube n))) (hc : c ∈ ({v} : Set (Cube n)))
    (t : Fin (p.length - 1) → unitInterval) (y : X a) :
    G'.map p (t, φ a y) = φ c (G.map p (t, y)) := by
  refine map_map_of_noIdentity G G' φ (fun {a c} p hp ha hc t y => ?_) p ha hc t y
  obtain rfl : a = v := ha
  obtain rfl : c = a := hc
  cases p with
  | nil => rw [G'.map_nil, G.map_nil]
  | cons q g =>
    rename_i z
    exfalso
    rw [noIdentity_cons] at hp
    obtain rfl : z = c := Cube.eq_of_hom g (composePath q)
    exact hp.2 rfl (Cube.hom_eq_eqToHom g rfl)

/-- The sphere of `x ∈ F(v)` as a strict map on `{v}`. -/
noncomputable def cellInclusion (R : SpatialRefinement F k) (v : Cube n)
    (x : (F.obj ⟨v⟩).carrier) :
    StrictMapOn ({v} : Set (Cube n))
      (Cube.constDiagram n (BoxMap.Wedge PUnit.{u + 1} k) BoxMap.Wedge.base) R.diagram where
  toFun := cellFamily v x
  map_pt := cellFamily_base v x
  map_map p ha hb t y := map_family_singleton _ R.diagram (fun c w => cellFamily v x c w) v p ha hb t y

open Classical in
/-- The projection of the wedge at `v` to the sphere of `x ∈ F(v)`, and constant maps at the
other vertices. -/
noncomputable def projectionFamily (v : Cube n) (x : (F.obj ⟨v⟩).carrier) (c : Cube n) :
    C(BoxMap.Wedge (F.obj ⟨c⟩).carrier k, BoxMap.Wedge PUnit.{u + 1} k) :=
  if h : c = v then h ▸ BoxMap.Wedge.proj k x else ContinuousMap.const _ BoxMap.Wedge.base

/-- The projection to the sphere of `x ∈ F(v)` as a strict map on `{v}`. -/
noncomputable def cellProjection (R : SpatialRefinement F k) (v : Cube n)
    (x : (F.obj ⟨v⟩).carrier) :
    StrictMapOn ({v} : Set (Cube n)) R.diagram
      (Cube.constDiagram n (BoxMap.Wedge PUnit.{u + 1} k) BoxMap.Wedge.base) where
  toFun := projectionFamily v x
  map_pt c := by
    by_cases h : c = v
    · subst h
      rw [projectionFamily, dif_pos rfl]
      exact BoxMap.Wedge.proj_base k x
    · rw [projectionFamily, dif_neg h]
      rfl
  map_map p ha hb t y :=
    map_family_singleton R.diagram _ (fun c w => projectionFamily v x c w) v p ha hb t y

/-- The inclusion of a stage at a point over a vertex. -/
theorem skeletonInclusion_mk (R : SpatialRefinement F k) (m : ℕ) {u : Cube n} {y : CubePlus n}
    (p : Quiver.Path (CubePlus.vertex u) y) (t : Fin p.length → unitInterval)
    (a : RestrictSpace (fun c => BoxMap.Wedge (F.obj ⟨c⟩).carrier k)
      (fun _ => BoxMap.Wedge.base) (Cube.below n m) u) :
    R.skeletonInclusion m (Hocolim.mk (CubePlus.extend (R.diagram.restrict (Cube.below n m)
        (Cube.isCofibreTriple_below n m).isConvex_left)) p t a) =
      Hocolim.mk (CubePlus.extend R.diagram) p t a.1 :=
  congrArg (Hocolim.mk (CubePlus.extend R.diagram) p t)
    (val_restrictToFun_of_mem (Set.mem_univ u) a)

/-- The stage `m` of the filtration by cells is the image of the part over the vertices of
weight less than `m`. -/
theorem range_skeletonInclusion (R : SpatialRefinement F k) (m : ℕ) :
    Set.range (R.skeletonInclusion m) = R.skeleton m := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Hocolim.induction_on with
    | base => exact Or.inl rfl
    | @mk x y p t a =>
      cases x with
      | star =>
        exact Or.inl (Hocolim.mk_base (CubePlus.extend R.diagram) p t)
      | vertex u =>
        by_cases hu : u ∈ Cube.below n m
        · exact Or.inr ⟨u, y, p, t, _, hu, R.skeletonInclusion_mk m p t a⟩
        · refine Or.inl ((R.skeletonInclusion_mk m p t a).trans ?_)
          rw [RestrictSpace.eq_pt_of_notMem
            (X := fun c => BoxMap.Wedge (F.obj ⟨c⟩).carrier k)
            (base := fun _ => BoxMap.Wedge.base) hu a]
          exact Hocolim.mk_base (CubePlus.extend R.diagram) p t
  · rintro (rfl | ⟨u, y, p, t, a, hu, rfl⟩)
    · exact ⟨_, R.skeletonInclusion_pt m⟩
    · exact ⟨Hocolim.mk (CubePlus.extend (R.diagram.restrict (Cube.below n m)
        (Cube.isCofibreTriple_below n m).isConvex_left)) p t ⟨a, Or.inl hu⟩,
        R.skeletonInclusion_mk m p t _⟩

/-- The inclusion of a stage of the filtration by cells is a closed embedding. -/
theorem isEmbedding_skeletonInclusion (R : SpatialRefinement F k) (m : ℕ) :
    IsEmbedding (R.skeletonInclusion m) := by
  have := compactSpace_wedge F k
  have := Hocolim.compactSpace (CubePlus.extend (R.diagram.restrict (Cube.below n m)
    (Cube.isCofibreTriple_below n m).isConvex_left)) (CubePlus.chainLengthLE n)
  refine (CubePlus.restrictHocolimUnivHomeomorph R.diagram).isEmbedding.comp
    (Hocolim.isClosedEmbedding_map CubePlus.eq_of_hom _ fun c => ?_).isEmbedding
  cases c with
  | vertex u => exact restrictToFun_injective (Set.subset_univ _) u
  | star => exact fun _ _ _ => rfl

/-- The inclusion of a stage factors through the next one. -/
theorem skeletonInclusion_restrictHocolimMap (R : SpatialRefinement F k) (m : ℕ)
    (q : (CubePlus.restrictHocolim R.diagram (Cube.below n m)
      (Cube.isCofibreTriple_below n m).isConvex_left).right) :
    R.skeletonInclusion (m + 1) (CubePlus.restrictHocolimMap R.diagram
      (Cube.isCofibreTriple_below n m).isConvex_left (Cube.isCofibreTriple_below n m).isConvex
      (Cube.isCofibreTriple_below n m).isRestrictable_left q) = R.skeletonInclusion m q :=
  congrArg (CubePlus.restrictHocolimUnivHomeomorph R.diagram)
    (CubePlus.restrictHocolimMap_restrictHocolimMap R.diagram _ _ _ _ _ _
      (fun _ hc => (Cube.isCofibreTriple_below n m).subset_left hc.1) q)

/-- The image of the stage `m` in the part over the vertices of weight less than `m + 1` is
the inverse image of the stage. -/
theorem range_restrictHocolimMap_below (R : SpatialRefinement F k) (m : ℕ) :
    Set.range (CubePlus.restrictHocolimMap R.diagram
      (Cube.isCofibreTriple_below n m).isConvex_left (Cube.isCofibreTriple_below n m).isConvex
      (Cube.isCofibreTriple_below n m).isRestrictable_left) =
    R.skeletonInclusion (m + 1) ⁻¹' R.skeleton m := by
  rw [← R.range_skeletonInclusion m]
  ext q
  constructor
  · rintro ⟨q', rfl⟩
    exact ⟨q', (R.skeletonInclusion_restrictHocolimMap m q').symm⟩
  · rintro ⟨q', hq'⟩
    exact ⟨q', (R.isEmbedding_skeletonInclusion (m + 1)).injective
      ((R.skeletonInclusion_restrictHocolimMap m q').trans hq')⟩

section Cell

variable (R : SpatialRefinement F k) {m : ℕ} {v : Cube n} (hv : v.weight = m)
  (x : (F.obj ⟨v⟩).carrier)

/-- The points over the vertices of weight less than `m` and those of the sphere of `x`. -/
def cellStage (_R : SpatialRefinement F k) (m : ℕ) (v : Cube n) (x : (F.obj ⟨v⟩).carrier)
    (c : Cube n) : Set (BoxMap.Wedge (F.obj ⟨c⟩).carrier k) :=
  {_a | c.weight < m} ∪ Set.range (cellFamily v x c)

include hv in
/-- The maps of the refinement preserve the points of a stage and of a cell. -/
theorem map_mem_cellStage {a b : Cube n} (p : Quiver.Path a b)
    (t : Fin (p.length - 1) → unitInterval) (y : BoxMap.Wedge (F.obj ⟨a⟩).carrier k)
    (hy : y ∈ R.cellStage m v x a) : R.diagram.map p (t, y) ∈ R.cellStage m v x b := by
  have hw : b.weight ≤ a.weight := Cube.weight_le_of_hom (composePath p)
  by_cases hb : b.weight < m
  · exact Or.inl hb
  rcases hy with hy | ⟨y, rfl⟩
  · exact Or.inl (lt_of_le_of_lt hw hy)
  refine Or.inr ?_
  by_cases ha : a = v
  · subst ha
    obtain rfl : a = b := Cube.eq_of_hom_of_weight_le (composePath p) (by omega)
    exact ⟨_, ((R.cellInclusion a x).map_map p rfl rfl t y).symm⟩
  · exact ⟨BoxMap.Wedge.base, by
      rw [cellFamily_base, cellFamily_of_ne x ha, R.diagram.map_base]⟩

/-- The diagram of a stage and a cell. -/
def cellSubdiagram :
    HomotopyCoherentDiagram (fun c => ↥(R.cellStage m v x c))
      (fun c => ⟨BoxMap.Wedge.base, Or.inr ⟨BoxMap.Wedge.base, cellFamily_base v x c⟩⟩) :=
  subDiagram R.diagram (R.cellStage m v x)
    (fun c => Or.inr ⟨BoxMap.Wedge.base, cellFamily_base v x c⟩)
    fun p t y hy => R.map_mem_cellStage hv x p t y hy

/-- The sub-diagram in the refinement. -/
def cellSubdiagramInclusion : StrictMap (R.cellSubdiagram hv x) R.diagram where
  toFun _ := ⟨Subtype.val, continuous_subtype_val⟩
  map_pt _ := rfl
  map_map _ _ _ := rfl

include hv in
/-- A point of a stage and a cell is the base point outside the vertices of weight at most
`m`. -/
theorem mem_below_succ_or_eq_base {c : Cube n} {y : BoxMap.Wedge (F.obj ⟨c⟩).carrier k}
    (hy : y ∈ R.cellStage m v x c) : c ∈ Cube.below n (m + 1) ∨ y = BoxMap.Wedge.base := by
  rcases hy with hy | ⟨y, rfl⟩
  · exact Or.inl (Cube.mem_below.2 (Nat.lt_succ_of_lt hy))
  · by_cases hc : c = v
    · subst hc
      exact Or.inl (Cube.mem_below.2 (hv ▸ Nat.lt_succ_self m))
    · exact Or.inr (cellFamily_of_ne x hc y)

/-- The sub-diagram of a stage and a cell in the diagram of the next stage. -/
def cellSubdiagramToStage : StrictMap (R.cellSubdiagram hv x)
    (R.diagram.restrict (Cube.below n (m + 1)) (Cube.isCofibreTriple_below n m).isConvex) where
  toFun c := ⟨fun a => ⟨a.1, R.mem_below_succ_or_eq_base hv x a.2⟩,
    continuous_subtype_val.subtype_mk _⟩
  map_pt _ := rfl
  map_map {a b} p t y := by
    refine Subtype.ext ?_
    by_cases ha : a ∈ Cube.below n (m + 1)
    · exact restrictMap_of_mem R.diagram p ha (Cube.mem_below.2 (lt_of_le_of_lt
        (Cube.weight_le_of_hom (composePath p)) (Cube.mem_below.1 ha))) t _
    · have hy : y.1 = BoxMap.Wedge.base :=
        (R.mem_below_succ_or_eq_base hv x y.2).resolve_left ha
      refine (congrArg Subtype.val (restrictMap_of_not R.diagram (S := Cube.below n (m + 1)) p
        (fun h => ha h.1) t _)).trans ?_
      change BoxMap.Wedge.base = R.diagram.map p (t, y.1)
      rw [hy, R.diagram.map_base]

/-- The map of the homotopy colimit of a stage and a cell to the next stage. -/
noncomputable def cellStageMap :
    C((Hocolim (CubePlus.extend (R.cellSubdiagram hv x))).right,
      (CubePlus.restrictHocolim R.diagram (Cube.below n (m + 1))
        (Cube.isCofibreTriple_below n m).isConvex).right) :=
  Hocolim.map (CubePlus.extendStrictMap (R.cellSubdiagramToStage hv x))

/-- The map to the next stage is injective. -/
theorem injective_cellStageMap : Function.Injective (R.cellStageMap hv x) := by
  have := compactSpace_wedge F k
  refine Hocolim.map_injective CubePlus.eq_of_hom _ fun c => ?_
  cases c with
  | vertex u => exact fun a a' h => Subtype.ext (congrArg Subtype.val h :)
  | star => exact fun _ _ _ => rfl

/-- The image of the homotopy colimit of a stage and a cell is their union. -/
theorem range_skeletonInclusion_cellStageMap :
    Set.range (fun q => R.skeletonInclusion (m + 1) (R.cellStageMap hv x q)) =
      R.skeleton m ∪ R.cell v x := by
  ext z
  constructor
  · rintro ⟨q, rfl⟩
    induction q using Hocolim.induction_on with
    | base => exact Or.inl (Or.inl (R.skeletonInclusion_pt (m + 1)))
    | @mk a y p t w =>
      cases a with
      | star => exact Or.inl (Or.inl (Hocolim.mk_base (CubePlus.extend R.diagram) p t))
      | vertex u =>
        dsimp only
        have h : R.skeletonInclusion (m + 1) (R.cellStageMap hv x
            (Hocolim.mk (CubePlus.extend (R.cellSubdiagram hv x)) p t w)) =
              Hocolim.mk (CubePlus.extend R.diagram) p t w.1 :=
          R.skeletonInclusion_mk (m + 1) p t _
        rw [h]
        suffices key : ∀ z ∈ R.cellStage m v x u,
            Hocolim.mk (CubePlus.extend R.diagram) p t z ∈ R.skeleton m ∪ R.cell v x from
          key w.1 w.2
        rintro _ (hz | ⟨b, rfl⟩)
        · exact Or.inl (Or.inr ⟨u, y, p, t, _, hz, rfl⟩)
        by_cases hu : u = v
        · subst hu
          induction b using BoxMap.Wedge.ind with
          | hbase =>
            refine Or.inl (Or.inl ?_)
            rw [cellFamily_base]
            exact Hocolim.mk_base (CubePlus.extend R.diagram) p t
          | hmk _ b =>
            refine Or.inr ⟨y, p, t, b, ?_⟩
            rw [cellFamily_self]
            rfl
        · refine Or.inl (Or.inl ?_)
          rw [cellFamily_of_ne x hu]
          exact Hocolim.mk_base (CubePlus.extend R.diagram) p t
  · rintro ((rfl | ⟨u, y, p, t, a, hu, rfl⟩) | ⟨y, p, t, b, rfl⟩)
    · exact ⟨(Hocolim (CubePlus.extend (R.cellSubdiagram hv x))).pt,
        R.skeletonInclusion_pt (m + 1)⟩
    · exact ⟨Hocolim.mk (CubePlus.extend (R.cellSubdiagram hv x)) p t ⟨a, Or.inl hu⟩,
        R.skeletonInclusion_mk (m + 1) p t _⟩
    · exact ⟨Hocolim.mk (CubePlus.extend (R.cellSubdiagram hv x)) p t
        ⟨BoxMap.Wedge.mk x b, Or.inr ⟨BoxMap.Wedge.mk PUnit.unit b, by
          rw [cellFamily_self]; rfl⟩⟩, R.skeletonInclusion_mk (m + 1) p t _⟩

/-- The points over the stage `m` in the homotopy colimit of a stage and a cell are cofibred. -/
theorem cofibred_preimage_skeleton :
    Cofibred ((fun q => R.skeletonInclusion (m + 1) (R.cellStageMap hv x q)) ⁻¹' R.skeleton m) := by
  classical
  have := compactSpace_wedge F k
  have hcl : ∀ c, IsClosed (R.cellStage m v x c) := fun c =>
    (isClosed_const.union (isCompact_range (cellFamily v x c).continuous).isClosed)
  have : ∀ c, CompactSpace ↥(R.cellStage m v x c) := fun c =>
    isCompact_iff_compactSpace.1 (hcl c).isCompact
  have := Hocolim.compactSpace (CubePlus.extend (R.cellSubdiagram hv x))
    (CubePlus.chainLengthLE n)
  have := Hocolim.t2Space (CubePlus.extend (R.cellSubdiagram hv x)) CubePlus.eq_of_hom
  have := Hocolim.finite_noIdentity_paths (CubePlus.chainLengthLE n)
  let E := CubePlus.extend (R.cellSubdiagram hv x)
  let Z : ∀ c : CubePlus n, Set (CubePlus.Space (fun c => ↥(R.cellStage m v x c)) c) := fun c =>
    match c with
    | CubePlus.vertex u => {a | u.weight < m ∨ a.1 = BoxMap.Wedge.base}
    | CubePlus.star => Set.univ
  have hsub : (fun q => R.skeletonInclusion (m + 1) (R.cellStageMap hv x q)) ⁻¹' R.skeleton m =
      Hocolim.sub E Z := by
    ext q
    constructor
    · rintro (h | ⟨u, y, p, t, a, hu, h⟩)
      · refine Or.inl ((R.injective_cellStageMap hv x)
          ((R.isEmbedding_skeletonInclusion (m + 1)).injective ?_))
        exact h.trans (R.skeletonInclusion_pt (m + 1)).symm
      · refine Or.inr ⟨CubePlus.vertex u, y, p, t, ⟨a, Or.inl hu⟩, Or.inl hu,
          (R.injective_cellStageMap hv x)
            ((R.isEmbedding_skeletonInclusion (m + 1)).injective ?_)⟩
        exact h.trans (R.skeletonInclusion_mk (m + 1) p t
          ⟨a, Or.inl (Cube.mem_below.2 (Nat.lt_succ_of_lt hu))⟩).symm
    · rintro (rfl | ⟨c, y, p, t, a, ha, rfl⟩)
      · exact Or.inl (R.skeletonInclusion_pt (m + 1))
      · cases c with
        | star => exact Or.inl (Hocolim.mk_base (CubePlus.extend R.diagram) p t)
        | vertex u =>
          rcases (show u.weight < m ∨ a.1 = BoxMap.Wedge.base from ha) with hu | hb
          · exact Or.inr ⟨u, y, p, t, a.1, hu, R.skeletonInclusion_mk (m + 1) p t _⟩
          · refine Or.inl ((R.skeletonInclusion_mk (m + 1) p t _).trans ?_)
            change Hocolim.mk (CubePlus.extend R.diagram) p t a.1 = _
            rw [hb]
            exact Hocolim.mk_base (CubePlus.extend R.diagram) p t
  rw [hsub]
  refine Hocolim.cofibred_sub E (Hocolim.uniqueReduced CubePlus.eq_of_hom E) Z ?_ ?_ ?_
  · intro c
    cases c with
    | star => exact cofibred_univ
    | vertex u =>
      change Cofibred {a : ↥(R.cellStage m v x u) | u.weight < m ∨ a.1 = BoxMap.Wedge.base}
      by_cases hu : u.weight < m
      · convert cofibred_univ using 1
        exact Set.eq_univ_of_forall fun a => Or.inl hu
      by_cases huv : u = v
      · subst huv
        let g : C(↥(R.cellStage m u x u), BoxMap.Wedge PUnit.{u + 1} k) :=
          (BoxMap.Wedge.proj k x).comp ⟨Subtype.val, continuous_subtype_val⟩
        let f : C(BoxMap.Wedge PUnit.{u + 1} k, ↥(R.cellStage m u x u)) :=
          ⟨fun b => ⟨cellFamily u x u b, Or.inr ⟨b, rfl⟩⟩,
            (cellFamily u x u).continuous.subtype_mk _⟩
        have hgf : ∀ b, g (f b) = b := fun b => by
          change BoxMap.Wedge.proj k x (cellFamily u x u b) = b
          rw [cellFamily_self, ← ContinuousMap.comp_apply, BoxMap.Wedge.proj_comp_incl_self]
          rfl
        have hfg : ∀ a, f (g a) = a := by
          rintro ⟨a, ha | ⟨b, rfl⟩⟩
          · exact absurd ha hu
          · exact congrArg f (hgf b)
        let e : ↥(R.cellStage m u x u) ≃ₜ BoxMap.Wedge PUnit.{u + 1} k :=
          ⟨⟨g, f, hfg, hgf⟩, g.continuous, f.continuous⟩
        convert (BoxMap.Wedge.cofibred_singleton_base (X := PUnit.{u + 1}) (k := k)).preimage_homeomorph e
          using 1
        ext a
        constructor
        · rintro (h | h)
          · exact absurd h hu
          · change BoxMap.Wedge.proj k x a.1 = _
            rw [h, BoxMap.Wedge.proj_base]
        · intro h
          refine Or.inr ?_
          rw [← hfg a]
          change cellFamily u x u (g a) = _
          rw [show g a = BoxMap.Wedge.base from h, cellFamily_base]
      · convert cofibred_univ using 1
        refine Set.eq_univ_of_forall fun a => ?_
        rcases a.2 with h | ⟨b, hb⟩
        · exact Or.inl h
        · exact Or.inr (hb.symm.trans (cellFamily_of_ne x huv b))
  · intro c
    cases c with
    | star => exact trivial
    | vertex u => exact Or.inr rfl
  · intro a b p t w hw
    cases b with
    | star => exact trivial
    | vertex b =>
    cases a with
    | star => exact absurd (CubePlus.eq_star_of_path p) (fun h => nomatch h)
    | vertex a =>
      rcases (show a.weight < m ∨ w.1 = BoxMap.Wedge.base from hw) with h | h
      · exact Or.inl (lt_of_le_of_lt
          (Cube.weight_le_of_hom (composePath ((CubePlus.toCube n).toPrefunctor.mapPath p))) h)
      · refine Or.inr ?_
        change R.diagram.map ((CubePlus.toCube n).toPrefunctor.mapPath p) (_, w.1) = _
        exact (congrArg (fun z => R.diagram.map _ (_, z)) h).trans (R.diagram.map_base _ _)

/-- The map of the homotopy colimit of a stage and a cell to the part over `{v}` of one
sphere: the projection to the sphere of `x`. -/
noncomputable def cellCollapse :
    C((Hocolim (CubePlus.extend (R.cellSubdiagram hv x))).right,
      (CubePlus.restrictHocolim (Cube.constDiagram n (BoxMap.Wedge PUnit.{u + 1} k)
        BoxMap.Wedge.base) {v} (Cube.isConvex_singleton v)).right) :=
  ((CubePlus.restrictHocolimOfStrictMap (R.cellProjection v x) (Cube.isConvex_singleton v)).comp
    (CubePlus.restrictHocolimMap R.diagram (Cube.isCofibreTriple_below n m).isConvex
      (Cube.isConvex_singleton v) (Cube.isRestrictable_below_singleton hv))).comp
    (R.cellStageMap hv x)

/-- The part over `{v}` of one sphere in the part over the level of `v`. -/
noncomputable def cellLevelMap :
    C((CubePlus.restrictHocolim (Cube.constDiagram n (BoxMap.Wedge PUnit.{u + 1} k)
        BoxMap.Wedge.base) {v} (Cube.isConvex_singleton v)).right,
      (CubePlus.restrictHocolim R.diagram (Cube.level n m)
        (Cube.isCofibreTriple_below n m).isConvex_right).right) :=
  (CubePlus.restrictHocolimMap R.diagram (Cube.isConvex_singleton v)
    (Cube.isCofibreTriple_below n m).isConvex_right
    (Cube.isRestrictable_singleton_of_antichain (Cube.isAntichain_level n m)
      (Cube.mem_level.2 hv))).comp
    (CubePlus.restrictHocolimOfStrictMap (R.cellInclusion v x) (Cube.isConvex_singleton v))

/-- The map to the part over `{v}` of one sphere keeps the base points. -/
theorem cellCollapse_pt : R.cellCollapse hv x (Hocolim _).pt = (Hocolim _).pt :=
  rfl

/-- On a stage and a cell, the map to the level is the projection to the sphere followed by its
inclusion. -/
theorem cellLevelMap_cellCollapse
    (q : (Hocolim (CubePlus.extend (R.cellSubdiagram hv x))).right) :
    R.cellLevelMap hv x (R.cellCollapse hv x q) =
      CubePlus.restrictHocolimMap R.diagram (Cube.isCofibreTriple_below n m).isConvex
        (Cube.isCofibreTriple_below n m).isConvex_right
        (Cube.isCofibreTriple_below n m).isRestrictable_right (R.cellStageMap hv x q) := by
  induction q using Hocolim.induction_on with
  | base => rfl
  | @mk a y p t w =>
    refine congrArg (Hocolim.mk _ p t) ?_
    cases a with
    | star => rfl
    | vertex u =>
      refine Subtype.ext ?_
      change (restrictToFun _ _ {v} (Cube.level n m) u
          (((R.cellInclusion v x).restrict (Cube.isConvex_singleton v)).toFun u
            (((R.cellProjection v x).restrict (Cube.isConvex_singleton v)).toFun u
              (restrictToFun _ _ (Cube.below n (m + 1)) {v} u
                ((R.cellSubdiagramToStage hv x).toFun u w))))).1 =
        (restrictToFun _ _ (Cube.below n (m + 1)) (Cube.level n m) u
          ((R.cellSubdiagramToStage hv x).toFun u w)).1
      by_cases hl : u ∈ Cube.level n m
      · rw [val_restrictToFun_of_mem hl, val_restrictToFun_of_mem hl, StrictMapOn.val_restrict_toFun,
          StrictMapOn.val_restrict_toFun]
        change cellFamily v x u (projectionFamily v x u _) = w.1
        by_cases hu : u = v
        · subst hu
          rw [val_restrictToFun_of_mem (Set.mem_singleton u), cellFamily_self, projectionFamily,
            dif_pos rfl]
          change BoxMap.Wedge.incl k x (BoxMap.Wedge.proj k x w.1) = w.1
          rcases w.2 with hw | ⟨b, hb⟩
          · exact absurd hw (by rw [Cube.mem_level.1 hl]; exact Nat.lt_irrefl m)
          · rw [← hb, cellFamily_self, ← ContinuousMap.comp_apply (BoxMap.Wedge.proj k x),
              BoxMap.Wedge.proj_comp_incl_self]
            rfl
        · rw [cellFamily_of_ne x hu]
          rcases w.2 with hw | ⟨b, hb⟩
          · exact absurd hw (by rw [Cube.mem_level.1 hl]; exact Nat.lt_irrefl m)
          · exact ((cellFamily_of_ne x hu b).symm.trans hb)
      · rw [restrictToFun_of_notMem hl, restrictToFun_of_notMem hl]

/-- The projection to the sphere of a cell is a collapse of the stage below it. -/
theorem isCollapse_cellCollapse :
    IsCollapse ((fun q => R.skeletonInclusion (m + 1) (R.cellStageMap hv x q)) ⁻¹' R.skeleton m)
      (R.cellCollapse hv x) := by
  have := compactSpace_wedge F k
  have hcl : ∀ c, IsClosed (R.cellStage m v x c) := fun c =>
    (isClosed_const.union (isCompact_range (cellFamily v x c).continuous).isClosed)
  have : ∀ c, CompactSpace ↥(R.cellStage m v x c) := fun c =>
    isCompact_iff_compactSpace.1 (hcl c).isCompact
  have := Hocolim.compactSpace (CubePlus.extend (R.cellSubdiagram hv x))
    (CubePlus.chainLengthLE n)
  have := Hocolim.t2Space (CubePlus.extend ((Cube.constDiagram n (BoxMap.Wedge PUnit.{u + 1} k)
    BoxMap.Wedge.base).restrict {v} (Cube.isConvex_singleton v))) CubePlus.eq_of_hom
  have hfib := R.range_restrictHocolimMap_below m
  have hc := (R.hasCofibreSequences_diagram _ _ _ (Cube.isCofibreTriple_below n m).isConvex_left
    (Cube.isCofibreTriple_below n m).isConvex (Cube.isCofibreTriple_below n m).isConvex_right
    (Cube.isCofibreTriple_below n m).isRestrictable_left
    (Cube.isCofibreTriple_below n m).isRestrictable_right
    (Cube.isCofibreTriple_below n m).subset_left (Cube.isCofibreTriple_below n m).eq_diff).2.2
  have hs : Function.Surjective (R.cellCollapse hv x) := by
    intro q
    induction q using Hocolim.induction_on with
    | base => exact ⟨_, R.cellCollapse_pt hv x⟩
    | @mk a y p t w =>
      cases a with
      | star => exact ⟨_, (R.cellCollapse_pt hv x).trans (Hocolim.mk_base _ p t).symm⟩
      | vertex u =>
        by_cases hu : u = v
        · subst hu
          refine ⟨Hocolim.mk (CubePlus.extend (R.cellSubdiagram hv x)) p t
            ⟨BoxMap.Wedge.incl k x w.1, Or.inr ⟨w.1, by rw [cellFamily_self]⟩⟩, ?_⟩
          refine congrArg (Hocolim.mk _ p t) (Subtype.ext ?_)
          change (((R.cellProjection u x).restrict (Cube.isConvex_singleton u)).toFun u
            (restrictToFun _ _ (Cube.below n (m + 1)) {u} u
              ((R.cellSubdiagramToStage hv x).toFun u _))).1 = w.1
          rw [StrictMapOn.val_restrict_toFun, val_restrictToFun_of_mem (Set.mem_singleton u)]
          change projectionFamily u x u (BoxMap.Wedge.incl k x w.1) = w.1
          rw [projectionFamily, dif_pos rfl]
          change (BoxMap.Wedge.proj k x).comp (BoxMap.Wedge.incl k x) w.1 = w.1
          rw [BoxMap.Wedge.proj_comp_incl_self]
          rfl
        · refine ⟨_, (R.cellCollapse_pt hv x).trans ?_⟩
          rw [RestrictSpace.eq_pt_of_notMem (X := fun _ => BoxMap.Wedge PUnit.{u + 1} k)
            (base := fun _ => BoxMap.Wedge.base) (S := {v}) hu w]
          exact (Hocolim.mk_base _ p t).symm
  refine ⟨(R.cellCollapse hv x).continuous.isClosedMap.isQuotientMap
    (R.cellCollapse hv x).continuous hs, fun q q' => ⟨fun h => ?_, ?_⟩⟩
  · have h' := (congrArg (R.cellLevelMap hv x) h)
    rw [cellLevelMap_cellCollapse, cellLevelMap_cellCollapse] at h'
    rcases (hc.2 _ _).1 h' with h'' | ⟨hq, hq'⟩
    · exact Or.inl (R.injective_cellStageMap hv x h'')
    · rw [hfib] at hq hq'
      exact Or.inr ⟨hq, hq'⟩
  · rintro (rfl | ⟨hq, hq'⟩)
    · rfl
    · have key : ∀ q, R.cellStageMap hv x q ∈ R.skeletonInclusion (m + 1) ⁻¹' R.skeleton m →
          R.cellCollapse hv x q = (Hocolim _).pt := by
        intro q hq
        rw [← hfib] at hq
        obtain ⟨q₀, hq₀⟩ := hq
        change CubePlus.restrictHocolimOfStrictMap _ _
          (CubePlus.restrictHocolimMap _ _ _ _ (R.cellStageMap hv x q)) = _
        have hr : IsRestrictable (Cube.below n m) ({v} : Set (Cube n)) := by
          rintro a b hab ha rfl
          exfalso
          have := Cube.weight_le_of_hom hab.some
          have := Cube.mem_below.1 ha
          omega
        rw [← hq₀, CubePlus.restrictHocolimMap_restrictHocolimMap R.diagram _ _ _ _ _ hr
          (fun c hc => (Cube.isCofibreTriple_below n m).subset_left hc.1),
          CubePlus.restrictHocolimMap_of_disjoint R.diagram _ _ hr (Set.disjoint_singleton_right.2
            fun h => absurd (Cube.mem_below.1 h) (by omega))]
        rfl
      exact (key q hq).trans (key q' hq').symm

end Cell

/-- The part over the vertices of weight less than `m` is the stage `m`. -/
noncomputable def skeletonHomeomorph (R : SpatialRefinement F k) (m : ℕ) :
    (CubePlus.restrictHocolim R.diagram (Cube.below n m)
      (Cube.isCofibreTriple_below n m).isConvex_left).right ≃ₜ ↥(R.skeleton m) :=
  (R.isEmbedding_skeletonInclusion m).toHomeomorph.trans
    (Homeomorph.setCongr (R.range_skeletonInclusion m))

/-- The homeomorphism onto a stage as a continuous map. -/
noncomputable def skeletonMap (R : SpatialRefinement F k) (m : ℕ) :
    C((CubePlus.restrictHocolim R.diagram (Cube.below n m)
      (Cube.isCofibreTriple_below n m).isConvex_left).right, ↥(R.skeleton m)) :=
  ⟨R.skeletonHomeomorph m, (R.skeletonHomeomorph m).continuous⟩

/-- The homeomorphism onto a stage respects the stage below. -/
theorem mapsTo_skeletonMap (R : SpatialRefinement F k) (m : ℕ) :
    Set.MapsTo (R.skeletonMap (m + 1)) (R.skeletonInclusion (m + 1) ⁻¹' R.skeleton m)
      (Subtype.val ⁻¹' R.skeleton m) :=
  fun _ h => h

/-- The homeomorphism onto a stage respects the base point. -/
theorem mapsTo_skeletonMap_pt (R : SpatialRefinement F k) (m : ℕ) :
    Set.MapsTo (R.skeletonMap m) {(CubePlus.restrictHocolim R.diagram (Cube.below n m)
      (Cube.isCofibreTriple_below n m).isConvex_left).pt}
      (Subtype.val ⁻¹' {R.realization.space.pt}) := by
  rintro _ rfl
  exact R.skeletonInclusion_pt m

/-- The homeomorphism onto a stage pulls back the classes relative to the stage below
bijectively. -/
theorem bijective_map_skeletonMap (R : SpatialRefinement F k) (m q : ℕ) :
    Function.Bijective (relativeCohomology.map (ZMod 2) (ZMod 2) q (R.skeletonMap (m + 1))
      (R.mapsTo_skeletonMap m)) :=
  relativeCohomology.bijective_map_of_inverse (ZMod 2) (ZMod 2) q _
    ⟨(R.skeletonHomeomorph (m + 1)).symm, (R.skeletonHomeomorph (m + 1)).symm.continuous⟩ _
    (fun y hy => by
      change (R.skeletonMap (m + 1) _).1 ∈ R.skeleton m
      change (R.skeletonHomeomorph (m + 1) ((R.skeletonHomeomorph (m + 1)).symm y)).1 ∈ _
      rwa [Homeomorph.apply_symm_apply])
    (ContinuousMap.ext (R.skeletonHomeomorph (m + 1)).symm_apply_apply)
    (ContinuousMap.ext (R.skeletonHomeomorph (m + 1)).apply_symm_apply)

/-- The homeomorphism onto a stage pulls back the classes relative to the base point
bijectively. -/
theorem bijective_map_skeletonMap_pt (R : SpatialRefinement F k) (m q : ℕ) :
    Function.Bijective (relativeCohomology.map (ZMod 2) (ZMod 2) q (R.skeletonMap m)
      (R.mapsTo_skeletonMap_pt m)) :=
  relativeCohomology.bijective_map_of_inverse (ZMod 2) (ZMod 2) q _
    ⟨(R.skeletonHomeomorph m).symm, (R.skeletonHomeomorph m).symm.continuous⟩ _
    (fun y hy => (R.isEmbedding_skeletonInclusion m).injective
      (((congrArg Subtype.val ((R.skeletonHomeomorph m).apply_symm_apply y)).trans hy).trans
        (R.skeletonInclusion_pt m).symm))
    (ContinuousMap.ext (R.skeletonHomeomorph m).symm_apply_apply)
    (ContinuousMap.ext (R.skeletonHomeomorph m).apply_symm_apply)

/-- The projection to the level sends the stage below to the base point. -/
theorem mapsTo_levelMap (R : SpatialRefinement F k) (m : ℕ) :
    Set.MapsTo (CubePlus.restrictHocolimMap R.diagram (Cube.isCofibreTriple_below n m).isConvex
        (Cube.isCofibreTriple_below n m).isConvex_right
        (Cube.isCofibreTriple_below n m).isRestrictable_right)
      (R.skeletonInclusion (m + 1) ⁻¹' R.skeleton m)
      {(CubePlus.restrictHocolim R.diagram (Cube.level n m)
        (Cube.isCofibreTriple_below n m).isConvex_right).pt} := by
  have hT := Cube.isCofibreTriple_below n m
  obtain ⟨-, -, hcol⟩ := R.hasCofibreSequences_diagram _ _ _ hT.isConvex_left hT.isConvex
    hT.isConvex_right hT.isRestrictable_left hT.isRestrictable_right hT.subset_left hT.eq_diff
  rw [R.range_restrictHocolimMap_below m] at hcol
  exact mapsTo_singleton_of_isCollapse hcol
    (show (CubePlus.restrictHocolim R.diagram (Cube.below n (m + 1)) hT.isConvex).pt ∈ _ from
      Or.inl (R.skeletonInclusion_pt (m + 1)))

/-- The projection to the level pulls back the classes bijectively to those of the pair of two
consecutive stages. -/
theorem bijective_map_levelMap (R : SpatialRefinement F k) (m q : ℕ) :
    Function.Bijective (relativeCohomology.map (ZMod 2) (ZMod 2) q
      (CubePlus.restrictHocolimMap R.diagram (Cube.isCofibreTriple_below n m).isConvex
        (Cube.isCofibreTriple_below n m).isConvex_right
        (Cube.isCofibreTriple_below n m).isRestrictable_right) (R.mapsTo_levelMap m)) := by
  have hT := Cube.isCofibreTriple_below n m
  obtain ⟨-, hcof, hcol⟩ := R.hasCofibreSequences_diagram _ _ _ hT.isConvex_left hT.isConvex
    hT.isConvex_right hT.isRestrictable_left hT.isRestrictable_right hT.subset_left hT.eq_diff
  rw [R.range_restrictHocolimMap_below m] at hcof hcol
  exact relativeCohomology.bijective_map_of_isCollapse (ZMod 2) (ZMod 2) hcof _ hcol
    (show (CubePlus.restrictHocolim R.diagram (Cube.below n (m + 1)) hT.isConvex).pt ∈ _ from
      Or.inl (R.skeletonInclusion_pt (m + 1))) q (R.mapsTo_levelMap m)

/-- Pulling back along two maps of pairs in turn is pulling back along their composite. -/
theorem map_map_eq {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {S : Set X} {T : Set Y} {U : Set Z} (q : ℕ) (g : C(Y, Z)) (f : C(X, Y)) (h : C(X, Z))
    (hg : Set.MapsTo g T U) (hf : Set.MapsTo f S T) (hh : Set.MapsTo h S U)
    (e : ∀ a, g (f a) = h a) (c : relativeCohomology (ZMod 2) Z (ZMod 2) U q) :
    relativeCohomology.map (ZMod 2) (ZMod 2) q f hf
        (relativeCohomology.map (ZMod 2) (ZMod 2) q g hg c) =
      relativeCohomology.map (ZMod 2) (ZMod 2) q h hh c := by
  have hgf : Set.MapsTo (g.comp f) S U := fun _ ha => hg (hf ha)
  rw [relativeCohomology.map_map (ZMod 2) (ZMod 2) q g f hg hf c hgf]
  exact congrArg (fun φ => φ c)
    (relativeCohomology.map_congr (ZMod 2) (ZMod 2) q hgf hh (ContinuousMap.ext e))

/-- A class of the pair of two stages and a class of the level with the same pull-back restrict
to the same class of the stage. -/
theorem restriction_eq_iff (R : SpatialRefinement F k) (m : ℕ)
    (z : relativeCohomology (ZMod 2) R.realization.space.right (ZMod 2)
      {R.realization.space.pt} (k + m))
    (w : relativeCohomology (ZMod 2) (R.skeleton (m + 1)) (ZMod 2)
      (Subtype.val ⁻¹' R.skeleton m) (k + m))
    (w' : CubePlus.restrictCohomology (ZMod 2) (ZMod 2) R.diagram (Cube.level n m)
      (Cube.isCofibreTriple_below n m).isConvex_right (k + m))
    (hw : relativeCohomology.map (ZMod 2) (ZMod 2) (k + m) (R.skeletonMap (m + 1))
        (R.mapsTo_skeletonMap m) w =
      relativeCohomology.map (ZMod 2) (ZMod 2) (k + m)
        (CubePlus.restrictHocolimMap R.diagram (Cube.isCofibreTriple_below n m).isConvex
          (Cube.isCofibreTriple_below n m).isConvex_right
          (Cube.isCofibreTriple_below n m).isRestrictable_right) (R.mapsTo_levelMap m) w') :
    relativeCohomology.map (ZMod 2) (ZMod 2) (k + m) (ContinuousMap.id (R.skeleton (m + 1)))
        (show Set.MapsTo (ContinuousMap.id (R.skeleton (m + 1)))
          (Subtype.val ⁻¹' {R.realization.space.pt}) (Subtype.val ⁻¹' R.skeleton m) from
          fun _ h => Or.inl h) w =
      relativeCohomology.map (ZMod 2) (ZMod 2) (k + m)
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(R.skeleton (m + 1), R.realization.space.right))
        (show Set.MapsTo (Subtype.val : R.skeleton (m + 1) → R.realization.space.right)
          (Subtype.val ⁻¹' {R.realization.space.pt}) {R.realization.space.pt} from
          fun _ h => h) z ↔
    CubePlus.restrictCohomologyMap (ZMod 2) (ZMod 2) R.diagram
        (Cube.isCofibreTriple_below n m).isConvex
        (Cube.isCofibreTriple_below n m).isConvex_right
        (Cube.isCofibreTriple_below n m).isRestrictable_right (k + m) w' =
      relativeCohomology.pointedMap (ZMod 2) (ZMod 2) (k + m)
        (R.skeletonInclusion (m + 1)) (R.skeletonInclusion_pt (m + 1)) z := by
  have hid : Set.MapsTo (ContinuousMap.id _)
      {(CubePlus.restrictHocolim R.diagram (Cube.below n (m + 1))
        (Cube.isCofibreTriple_below n m).isConvex).pt}
      (R.skeletonInclusion (m + 1) ⁻¹' R.skeleton m) := by
    rintro _ rfl
    exact Or.inl (R.skeletonInclusion_pt (m + 1))
  have h₁ := congrArg (relativeCohomology.map (ZMod 2) (ZMod 2) (k + m) (ContinuousMap.id _) hid) hw
  rw [map_map_eq _ _ _ (R.skeletonMap (m + 1)) _ _
      (fun a ha => R.mapsTo_skeletonMap m (hid ha)) (fun _ => rfl) w,
    map_map_eq _ _ _
      (CubePlus.restrictHocolimMap R.diagram (Cube.isCofibreTriple_below n m).isConvex
        (Cube.isCofibreTriple_below n m).isConvex_right
        (Cube.isCofibreTriple_below n m).isRestrictable_right) _ _
      (fun a ha => R.mapsTo_levelMap m (hid ha)) (fun _ => rfl) w'] at h₁
  rw [← (R.bijective_map_skeletonMap_pt (m + 1) (k + m)).1.eq_iff,
    map_map_eq _ _ _ (R.skeletonMap (m + 1)) _ _
      (fun a ha => R.mapsTo_skeletonMap m (hid ha)) (fun _ => rfl) w,
    map_map_eq _ _ _ (R.skeletonInclusion (m + 1)) _ _
      (mapsTo_singleton_of_eq (R.skeletonInclusion_pt (m + 1))) (fun _ => rfl) z, h₁]
  rfl

/-- A class of the pair of two stages and a class of the level with the same pull-back vanish
on the same cells. -/
theorem vanish_on_cell_iff (R : SpatialRefinement F k) (m : ℕ)
    (w : relativeCohomology (ZMod 2) (R.skeleton (m + 1)) (ZMod 2)
      (Subtype.val ⁻¹' R.skeleton m) (k + m))
    (w' : CubePlus.restrictCohomology (ZMod 2) (ZMod 2) R.diagram (Cube.level n m)
      (Cube.isCofibreTriple_below n m).isConvex_right (k + m))
    (hw : relativeCohomology.map (ZMod 2) (ZMod 2) (k + m) (R.skeletonMap (m + 1))
        (R.mapsTo_skeletonMap m) w =
      relativeCohomology.map (ZMod 2) (ZMod 2) (k + m)
        (CubePlus.restrictHocolimMap R.diagram (Cube.isCofibreTriple_below n m).isConvex
          (Cube.isCofibreTriple_below n m).isConvex_right
          (Cube.isCofibreTriple_below n m).isRestrictable_right) (R.mapsTo_levelMap m) w')
    (v : Cube n) (hv : v.weight = m) (x : (F.obj ⟨v⟩).carrier) :
    relativeCohomology.map (ZMod 2) (ZMod 2) (k + m)
        (⟨Set.inclusion (R.skeleton_union_cell_subset hv x), continuous_inclusion _⟩ :
          C(↥(R.skeleton m ∪ R.cell v x), R.skeleton (m + 1)))
        (show Set.MapsTo (Set.inclusion (R.skeleton_union_cell_subset hv x))
          (Subtype.val ⁻¹' R.skeleton m) (Subtype.val ⁻¹' R.skeleton m) from fun _ h => h)
        w = 0 ↔
      CubePlus.restrictCohomologyOfStrictMap (ZMod 2) (ZMod 2) (R.cellInclusion v x)
        (Cube.isConvex_singleton v) (k + m)
        (CubePlus.restrictCohomologyMap (ZMod 2) (ZMod 2) R.diagram
          (Cube.isConvex_singleton v) (Cube.isCofibreTriple_below n m).isConvex_right
          (Cube.isRestrictable_singleton_of_antichain (Cube.isAntichain_level n m)
            (Cube.mem_level.2 hv)) (k + m) w') = 0 := by
  let f : C((Hocolim (CubePlus.extend (R.cellSubdiagram hv x))).right,
      R.realization.space.right) := (R.skeletonInclusion (m + 1)).comp (R.cellStageMap hv x)
  have hf : IsEmbedding f := by
    have := compactSpace_wedge F k
    have hcl : ∀ c, IsClosed (R.cellStage m v x c) := fun c =>
      (isClosed_const.union (isCompact_range (cellFamily v x c).continuous).isClosed)
    have : ∀ c, CompactSpace ↥(R.cellStage m v x c) := fun c =>
      isCompact_iff_compactSpace.1 (hcl c).isCompact
    have := Hocolim.compactSpace (CubePlus.extend (R.cellSubdiagram hv x))
      (CubePlus.chainLengthLE n)
    have := Hocolim.t2Space (CubePlus.extend (R.diagram.restrict (Cube.below n (m + 1))
      (Cube.isCofibreTriple_below n m).isConvex)) CubePlus.eq_of_hom
    exact (R.isEmbedding_skeletonInclusion (m + 1)).comp
      ((R.cellStageMap hv x).continuous.isClosedEmbedding
        (R.injective_cellStageMap hv x)).isEmbedding
  let e := hf.toHomeomorph.trans
    (Homeomorph.setCongr (R.range_skeletonInclusion_cellStageMap hv x))
  let E : C(_, ↥(R.skeleton m ∪ R.cell v x)) := ⟨e, e.continuous⟩
  have hE : Set.MapsTo E (f ⁻¹' R.skeleton m) (Subtype.val ⁻¹' R.skeleton m) := fun _ h => h
  have hEb := relativeCohomology.bijective_map_of_inverse (ZMod 2) (ZMod 2) (k + m) E
    ⟨e.symm, e.symm.continuous⟩ hE (fun y hy => by
      change (e (e.symm y)).1 ∈ R.skeleton m
      rwa [e.apply_symm_apply])
    (ContinuousMap.ext e.symm_apply_apply) (ContinuousMap.ext e.apply_symm_apply)
  have hpt : (Hocolim (CubePlus.extend (R.cellSubdiagram hv x))).pt ∈ f ⁻¹' R.skeleton m :=
    Or.inl (R.skeletonInclusion_pt (m + 1))
  have hψ : Set.MapsTo (R.cellCollapse hv x) (f ⁻¹' R.skeleton m) {(CubePlus.restrictHocolim
      (Cube.constDiagram n (BoxMap.Wedge PUnit.{u + 1} k) BoxMap.Wedge.base) {v}
        (Cube.isConvex_singleton v)).pt} :=
    mapsTo_singleton_of_isCollapse (R.isCollapse_cellCollapse hv x) hpt
  have hψb : Function.Bijective
      (relativeCohomology.map (ZMod 2) (ZMod 2) (k + m) (R.cellCollapse hv x) hψ) :=
    relativeCohomology.bijective_map_of_isCollapse (ZMod 2) (ZMod 2)
      (R.cofibred_preimage_skeleton hv x) (R.cellCollapse hv x)
      (R.isCollapse_cellCollapse hv x) hpt (k + m) hψ
  have hS : Set.MapsTo (R.cellStageMap hv x) (f ⁻¹' R.skeleton m)
      (R.skeletonInclusion (m + 1) ⁻¹' R.skeleton m) := fun _ h => h
  have hg : Set.MapsTo (R.cellLevelMap hv x) {(CubePlus.restrictHocolim
      (Cube.constDiagram n (BoxMap.Wedge PUnit.{u + 1} k) BoxMap.Wedge.base) {v}
        (Cube.isConvex_singleton v)).pt}
      {(CubePlus.restrictHocolim R.diagram (Cube.level n m)
        (Cube.isCofibreTriple_below n m).isConvex_right).pt} := by
    rintro _ rfl
    rfl
  have h₁ := congrArg (relativeCohomology.map (ZMod 2) (ZMod 2) (k + m) (R.cellStageMap hv x) hS) hw
  rw [map_map_eq _ _ _ ((R.skeletonMap (m + 1)).comp (R.cellStageMap hv x)) _ _
      (fun a ha => R.mapsTo_skeletonMap m (hS ha)) (fun _ => rfl) w,
    map_map_eq _ _ _ ((R.cellLevelMap hv x).comp (R.cellCollapse hv x)) _ _
      (fun a ha => hg (hψ ha)) (fun a => (R.cellLevelMap_cellCollapse hv x a).symm) w'] at h₁
  have h₂ := h₁.trans (map_map_eq (k + m) (R.cellLevelMap hv x) (R.cellCollapse hv x) _ hg hψ _
    (fun _ => rfl) w').symm
  rw [← map_eq_zero_iff _ hEb.1,
    map_map_eq _ _ _ ((R.skeletonMap (m + 1)).comp (R.cellStageMap hv x)) _ _
      (fun a ha => R.mapsTo_skeletonMap m (hS ha)) (fun _ => rfl) w,
    h₂, map_eq_zero_iff _ hψb.1]
  refine iff_of_eq (congrArg (· = 0) ?_)
  exact (map_map_eq (k + m)
    (CubePlus.restrictHocolimMap R.diagram (Cube.isConvex_singleton v)
      (Cube.isCofibreTriple_below n m).isConvex_right
      (Cube.isRestrictable_singleton_of_antichain (Cube.isAntichain_level n m)
        (Cube.mem_level.2 hv)))
    (CubePlus.restrictHocolimOfStrictMap (R.cellInclusion v x) (Cube.isConvex_singleton v))
    (R.cellLevelMap hv x)
    (mapsTo_singleton_of_eq (CubePlus.restrictHocolimMap_pt R.diagram _ _ _))
    (mapsTo_singleton_of_eq (CubePlus.restrictHocolimOfStrictMap_pt _ _))
    hg (fun _ => rfl) w').symm

/-- **Cellular cochains in the cohomology of the levels.**  The cochain `c` represents the class
`z` exactly when some class of the level `m` restricts to the restriction of `z` to the part
over the vertices of weight less than `m + 1` and is nonzero on exactly the spheres of the
elements where `c` is `1`. -/
theorem representsCellular_iff_restrict (R : SpatialRefinement F k) (m : ℕ)
    (c : ∀ v : {v : Cube n // v.weight = m}, (F.obj ⟨v.1⟩).carrier → ZMod 2)
    (z : relativeCohomology (ZMod 2) R.realization.space.right (ZMod 2)
      {R.realization.space.pt} (k + m)) :
    R.RepresentsCellular m c z ↔
      ∃ w : CubePlus.restrictCohomology (ZMod 2) (ZMod 2) R.diagram (Cube.level n m)
          (Cube.isCofibreTriple_below n m).isConvex_right (k + m),
        CubePlus.restrictCohomologyMap (ZMod 2) (ZMod 2) R.diagram
            (Cube.isCofibreTriple_below n m).isConvex
            (Cube.isCofibreTriple_below n m).isConvex_right
            (Cube.isCofibreTriple_below n m).isRestrictable_right (k + m) w =
          relativeCohomology.pointedMap (ZMod 2) (ZMod 2) (k + m)
            (R.skeletonInclusion (m + 1)) (R.skeletonInclusion_pt (m + 1)) z ∧
        ∀ (v : {v : Cube n // v.weight = m}) (x : (F.obj ⟨v.1⟩).carrier),
          CubePlus.restrictCohomologyOfStrictMap (ZMod 2) (ZMod 2) (R.cellInclusion v.1 x)
              (Cube.isConvex_singleton v.1) (k + m)
              (CubePlus.restrictCohomologyMap (ZMod 2) (ZMod 2) R.diagram
                (Cube.isConvex_singleton v.1) (Cube.isCofibreTriple_below n m).isConvex_right
                (Cube.isRestrictable_singleton_of_antichain (Cube.isAntichain_level n m)
                  (Cube.mem_level.2 v.2)) (k + m) w) = 0 ↔
            c v x = 0 := by
  constructor
  · rintro ⟨w, hw, hwc⟩
    obtain ⟨w', hw'⟩ := (R.bijective_map_levelMap m (k + m)).2
      (relativeCohomology.map (ZMod 2) (ZMod 2) (k + m) (R.skeletonMap (m + 1))
        (R.mapsTo_skeletonMap m) w)
    exact ⟨w', (R.restriction_eq_iff m z w w' hw'.symm).1 hw, fun v x =>
      (R.vanish_on_cell_iff m w w' hw'.symm v.1 v.2 x).symm.trans (hwc v x)⟩
  · rintro ⟨w', hw', hwc⟩
    obtain ⟨w, hw⟩ := (R.bijective_map_skeletonMap m (k + m)).2
      (relativeCohomology.map (ZMod 2) (ZMod 2) (k + m) _ (R.mapsTo_levelMap m) w')
    exact ⟨w, (R.restriction_eq_iff m z w w' hw).2 hw', fun v x =>
      (R.vanish_on_cell_iff m w w' hw v.1 v.2 x).trans (hwc v x)⟩

end SpatialRefinement

end Burnside
