/-
Collars carried by identifications of parts of world sheets.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.Collar
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPart

/-!
# Collars of parts

A collar of the boundary which lies in an identified part gives one of the other sheet. Its depth,
projection and push are those of the first, read through the part; outside the part they are
trivial.  For a patch, which need not
hold the boundary, two given collars correspond when the depths, projections and pushes agree over
it and its two parts are unions of collar lines.

## Main definitions and results

* `DefectTQFT.FRS.SheetPatch.Follows`: collars which correspond over a patch.
* `DefectTQFT.FRS.SheetPart.mapCollar`: the collar of the other sheet.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

namespace BoundaryCollar

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X]

omit [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X] in
/-- Outside the collar the projection does nothing. -/
theorem proj_of_notMem_range (c : BoundaryCollar X) {x : X} (h : x ∉ range c.map) :
    c.proj x = x := by
  unfold proj
  exact dif_neg h

end BoundaryCollar

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X Y : WorldSheet k A}

/-- The collars correspond over the patch, whose two parts are unions of lines. -/
structure SheetPatch.Follows (P : SheetPatch X Y) (c : BoundaryCollar X.carrier)
    (c' : BoundaryCollar Y.carrier) : Prop where
  push_mem_iff : ∀ x, c.push x ∈ P.toPart.source ↔ x ∈ P.toPart.source
  push_target : ∀ y, c'.push y ∈ P.toPart.target → y ∈ P.toPart.target
  push_eq : ∀ x ∈ P.toPart.source, c'.push (P.toPart x) = P.toPart (c.push x)
  depth_eq : ∀ x ∈ P.toPart.source, c'.depth (P.toPart x) = c.depth x
  proj_eq : ∀ x ∈ P.toPart.source, c.depth x < 2 →
    c.proj x ∈ P.toPart.source ∧ c'.proj (P.toPart x) = P.toPart (c.proj x)
  mem_of_proj : ∀ x, c.depth x < 2 → c.proj x ∈ P.toPart.source → x ∈ P.toPart.source
  mem_target_of_proj : ∀ y, c'.depth y < 2 → c'.proj y ∈ P.toPart.target → y ∈ P.toPart.target

namespace SheetPatch

variable (P : SheetPatch X Y)

/-- A patch is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt {x : X.carrier} (hx : x ∈ P.toPart.source) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ P.toPart x :=
  ⟨⟨P.toPart.toPartialEquiv, P.toPart.open_source, P.toPart.open_target, P.isSmoothPart.smooth,
    P.isSmoothPart.smooth_symm⟩, hx, fun _ _ => rfl⟩

/-- What the second collar pushes into the image of a set in the patch comes from what the first
pushes into the set. -/
theorem preimage_push_image {c : BoundaryCollar X.carrier} {c' : BoundaryCollar Y.carrier}
    (hc : P.Follows c c') {S : Set X.carrier} (hS : S ⊆ P.toPart.source) :
    c'.push ⁻¹' (P.toPart '' S) = P.toPart '' (c.push ⁻¹' S) := by
  ext y
  constructor
  · rintro ⟨z, hz, hzy⟩
    have hy : y ∈ P.toPart.target := hc.push_target y (hzy ▸ P.toPart.map_source (hS hz))
    obtain ⟨x, hx, rfl⟩ : ∃ x ∈ P.toPart.source, P.toPart x = y :=
      ⟨_, P.toPart.map_target hy, P.toPart.right_inv hy⟩
    rw [hc.push_eq x hx] at hzy
    exact ⟨x, (P.toPart.injOn (hS hz) ((hc.push_mem_iff x).2 hx) hzy ▸ hz :), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c.push x, hx, (hc.push_eq x ((hc.push_mem_iff x).1 (hS hx))).symm⟩

end SheetPatch

namespace SheetPart

variable (P : SheetPart X Y)

/-- A part maps the boundary onto the boundary. -/
theorem image_boundary :
    P.toPart '' (𝓡∂ 2).boundary X.carrier = (𝓡∂ 2).boundary Y.carrier := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (P.boundary_iff x (P.boundary_source hx)).2 hx
  · have hs := P.toPart.map_target (P.boundary_target hy)
    have he := P.toPart.right_inv (P.boundary_target hy)
    exact ⟨_, (P.boundary_iff _ hs).1 (he.symm ▸ hy), he⟩

variable (c : BoundaryCollar X.carrier) (hc : range c.map ⊆ P.toPart.source)

/-- The collar of the other sheet. -/
def mapCollar : BoundaryCollar Y.carrier where
  base := c.base
  map := P.toPart ∘ c.map
  isLocalDiffeomorph p := IsLocalDiffeomorphAt.comp _ _ (c.isLocalDiffeomorph p)
    (P.isLocalDiffeomorphAt (hc (mem_range_self p)))
  injective p p' e :=
    c.injective (P.toPart.injOn (hc (mem_range_self p)) (hc (mem_range_self p')) e)
  boundary_eq := by
    rw [← P.image_boundary, c.boundary_eq, image_comp]

variable {c}

/-- A point of the part is in the new collar exactly if it is in the old one. -/
theorem notMem_range_mapCollar {x : X.carrier} (hx : x ∈ P.toPart.source)
    (hn : x ∉ range c.map) : P.toPart x ∉ range (P.mapCollar c hc).map := fun ⟨p, hp⟩ =>
  hn ⟨p, P.toPart.injOn (hc (mem_range_self p)) hx hp⟩

/-- The depth is read through the part. -/
theorem depth_mapCollar {x : X.carrier} (hx : x ∈ P.toPart.source) :
    (P.mapCollar c hc).depth (P.toPart x) = c.depth x := by
  by_cases h : x ∈ range c.map
  · obtain ⟨p, rfl⟩ := h
    exact ((P.mapCollar c hc).depth_map p).trans (c.depth_map p).symm
  · rw [c.depth_of_notMem_range h,
      (P.mapCollar c hc).depth_of_notMem_range (P.notMem_range_mapCollar hc hx h)]

/-- The projection of a collar in the part keeps the part. -/
theorem proj_mem (hc : range c.map ⊆ P.toPart.source) {x : X.carrier}
    (hx : x ∈ P.toPart.source) : c.proj x ∈ P.toPart.source := by
  by_cases h : x ∈ range c.map
  · obtain ⟨p, rfl⟩ := h
    exact (c.proj_map p).symm ▸ hc (mem_range_self _)
  · rwa [c.proj_of_notMem_range h]

/-- The projection is read through the part. -/
theorem proj_mapCollar {x : X.carrier} (hx : x ∈ P.toPart.source) :
    (P.mapCollar c hc).proj (P.toPart x) = P.toPart (c.proj x) := by
  by_cases h : x ∈ range c.map
  · obtain ⟨p, rfl⟩ := h
    rw [c.proj_map]
    exact (P.mapCollar c hc).proj_map p
  · rw [c.proj_of_notMem_range h,
      (P.mapCollar c hc).proj_of_notMem_range (P.notMem_range_mapCollar hc hx h)]

/-- The push of a collar in the part keeps the part and its complement. -/
theorem push_mem_iff (hc : range c.map ⊆ P.toPart.source) {x : X.carrier} :
    c.push x ∈ P.toPart.source ↔ x ∈ P.toPart.source := by
  by_cases h : x ∈ range c.map
  · obtain ⟨p, rfl⟩ := h
    refine iff_of_true ?_ (hc (mem_range_self p))
    rw [BoundaryCollar.push, collarTwist_apply c.injective]
    exact hc (mem_range_self _)
  · rw [BoundaryCollar.push, collarTwist_of_notMem_range h]

/-- The push is read through the part. -/
theorem push_mapCollar {x : X.carrier} (hx : x ∈ P.toPart.source) :
    (P.mapCollar c hc).push (P.toPart x) = P.toPart (c.push x) := by
  by_cases h : x ∈ range c.map
  · obtain ⟨p, rfl⟩ := h
    exact (collarTwist_apply (c := (P.mapCollar c hc).map) (P.mapCollar c hc).injective
      BoundaryCollar.shift p).trans
      (congrArg P.toPart (collarTwist_apply c.injective BoundaryCollar.shift p).symm)
  · simp only [BoundaryCollar.push]
    rw [collarTwist_of_notMem_range h,
      collarTwist_of_notMem_range (P.notMem_range_mapCollar hc hx h)]

/-- The push fixes what lies outside the part. -/
theorem push_mapCollar_of_notMem {y : Y.carrier} (hy : y ∉ P.toPart '' P.toPart.source) :
    (P.mapCollar c hc).push y = y :=
  collarTwist_of_notMem_range
    (fun ⟨p, hp⟩ => hy ⟨c.map p, hc (mem_range_self p), hp⟩) _

/-- What has depth less than `2` lies in the part. -/
theorem exists_eq_of_depth_lt {y : Y.carrier} (hy : (P.mapCollar c hc).depth y < 2) :
    ∃ x ∈ P.toPart.source, P.toPart x = y := by
  obtain ⟨t, -, m, rfl⟩ := (P.mapCollar c hc).exists_point_eq hy le_rfl
  exact ⟨_, hc (mem_range_self _), rfl⟩

/-- A collar in the part and the collar of the other sheet correspond. -/
theorem follows_mapCollar : P.toSheetPatch.Follows c (P.mapCollar c hc) where
  push_mem_iff _ := P.push_mem_iff hc
  push_target y h := by
    by_contra hy
    refine hy ?_
    rwa [P.push_mapCollar_of_notMem hc
      fun hy' => hy (P.toPart.image_source_eq_target.subset hy')] at h
  push_eq _ hx := P.push_mapCollar hc hx
  depth_eq _ hx := P.depth_mapCollar hc hx
  proj_eq _ hx _ := ⟨P.proj_mem hc hx, P.proj_mapCollar hc hx⟩
  mem_of_proj x hx _ := by
    obtain ⟨t, -, m, rfl⟩ := c.exists_point_eq hx le_rfl
    exact hc (mem_range_self _)
  mem_target_of_proj y hy _ := by
    obtain ⟨x, hx, rfl⟩ := P.exists_eq_of_depth_lt hc hy
    exact P.toPart.map_source hx

end SheetPart

end DefectTQFT.FRS

end
