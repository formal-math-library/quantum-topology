/-
Surfaces with corners which can be glued to smooth disoriented surfaces.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.CutMarks

/-!
# Patterns of disoriented surfaces

A pattern is a surface with corners together with names of the marks and of the parts of its free
boundary, such that the surface is a smooth disoriented surface when the two sides of every seam are
glued.

## Main definitions

* `ClarkMorrisonWalker.Pattern S T`: the patterns of surfaces from `S` to `T`.
* `ClarkMorrisonWalker.Pattern.Gluing P`: the surface with the sides of the seams glued.
-/

open Set Function Topology Module Manifold Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker

open OpenClosedTFT SmoothCobordism.Cut

variable (S T : DisorientedSmoothing)

/-- A **pattern** of a smooth disoriented surface from `S` to `T`: a surface with corners, whose
marks are the sides of the seams and the circles of the ends.  The free boundary is made of the
intervals of the ends, which lead from seam side to seam side as `S` and `T` prescribe. -/
structure Pattern where
  /-- The seams with end points. -/
  Arc : Type
  /-- The closed seams. -/
  Loop : Type
  [finite_arc : Finite Arc]
  [finite_loop : Finite Loop]
  /-- The surface with corners. -/
  surface : MarkedSurface (Loop × Bool ⊕ (S.Circle ⊕ T.Circle)) (Arc × Bool)
  /-- The entry mark `(a, true)` and the exit mark `(a, false)` of the seam arc `a`. -/
  endMark : Arc × Bool ≃ EndMark S T
  isEntry_endMark : ∀ k, (endMark k).isEntry = k.2
  /-- Collars of the intervals of the ends. -/
  freeCollar : EndInterval S T → EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 → surface.carrier
  isLocalDiffeomorph_freeCollar : ∀ i,
    IsLocalDiffeomorph quarterPlane quarterPlane ∞ (freeCollar i)
  injective_freeCollar : ∀ i, Injective (freeCollar i)
  disjoint_freeCollar : Pairwise fun i j => Disjoint (range (freeCollar i)) (range (freeCollar j))
  /-- The intervals of the source run against the orientation of the boundary. -/
  preserves_freeCollar : ∀ i, (BordismB.halfLine.prod (Manifold.Orientation.icc 0 1)).Preserves
    (if i.isRight then -surface.orientation else surface.orientation) (freeCollar i)
  freeCollar_start : ∀ i k, endMark k = i.start.1 →
    freeCollar i (halfLineMk 0, 0) = surface.intervalEnd (k.1, i.start.2) (time k.2)
  freeCollar_finish : ∀ i k, endMark k = i.finish.1 →
    freeCollar i (halfLineMk 0, 1) = surface.intervalEnd (k.1, i.finish.2) (time k.2)
  exists_freeCollar_eq : ∀ x ∈ surface.free, ∃ i s, freeCollar i (halfLineMk 0, s) = x
  exists_intervalEnd_eq_iff : ∀ i p,
    (∃ a s, surface.intervalEnd a s = freeCollar i p) ↔ p.2 = 0 ∨ p.2 = 1
  circleEnd_ne_freeCollar : ∀ i p c z, surface.circleEnd c z ≠ freeCollar i p

namespace Pattern

variable {S T} (P : Pattern S T)

instance : Finite P.Arc := P.finite_arc

instance : Finite P.Loop := P.finite_loop

/-- The surface of a pattern **with the two sides of every seam glued**. -/
structure Gluing where
  /-- The points of the surface. -/
  carrier : Type
  /-- The topology. -/
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  /-- The charts. -/
  [chartedSpace : ChartedSpace (EuclideanHalfSpace 2) carrier]
  [isManifold : IsManifold (𝓡∂ 2) ∞ carrier]
  /-- The seams, the orientations of the regions and the fringes. -/
  disorientation : Khovanov.DisorientedManifold (𝓡∂ 2) carrier
  /-- The gluing map. -/
  glue : P.surface.carrier → carrier
  surjective_glue : Surjective glue
  contMDiff_glue : ContMDiff quarterPlane (𝓡∂ 2) ∞ glue
  glue_arc : ∀ a b s,
    glue (P.surface.intervalEnd (a, b) s) = glue (P.surface.intervalEnd (a, !b) s)
  glue_loop : ∀ l b z,
    glue (P.surface.circleEnd (inl (l, b)) z) = glue (P.surface.circleEnd (inl (l, !b)) z)
  /-- Only the two sides of a seam are glued. -/
  eq_or_of_glue_eq : ∀ x y, glue x = glue y → x = y ∨
    (∃ a b s, x = P.surface.intervalEnd (a, b) s ∧ y = P.surface.intervalEnd (a, !b) s) ∨
      ∃ l b z, x = P.surface.circleEnd (inl (l, b)) z ∧ y = P.surface.circleEnd (inl (l, !b)) z
  /-- The sides of the seams are what lies over the seams. -/
  glue_mem_seam_iff : ∀ x, glue x ∈ disorientation.seam ↔
    (∃ a b s, x = P.surface.intervalEnd (a, b) s) ∨
      ∃ l b z, x = P.surface.circleEnd (inl (l, b)) z
  isLocalDiffeomorphAt_glue : ∀ x, glue x ∉ disorientation.seam →
    IsLocalDiffeomorphAt quarterPlane (𝓡∂ 2) ∞ glue x
  /-- Off the seams the gluing map preserves orientation. -/
  orient_glue : ∀ x (h : glue x ∉ disorientation.seam), ∃ A : TangentSpace quarterPlane x ≃ₗ[ℝ]
    TangentSpace (𝓡∂ 2) (glue x), (∀ v, A v = mfderiv quarterPlane (𝓡∂ 2) glue x v) ∧
      _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (glue x)) (finCongr A.finrank_eq)
        (_root_.Orientation.map _ A (P.surface.orientation.toFun x)) = disorientation.orient _ h
  /-- The height above the side `b` of a seam arc, with a sign, defines the seam. -/
  exists_height_arc : ∀ a b s, ∃ φ,
    IsDefiningFunction disorientation φ (glue (P.surface.intervalEnd (a, b) s)) ∧
      ∀ᶠ p in 𝓝 (halfLineMk 0, s), φ (glue (P.surface.intervalCollar (a, b) p)) =
        if b then halfLineCoord p.1 else -halfLineCoord p.1
  /-- The height above the side `b` of a closed seam, with a sign, defines the seam. -/
  exists_height_loop : ∀ l b z, ∃ φ,
    IsDefiningFunction disorientation φ (glue (P.surface.circleEnd (inl (l, b)) z)) ∧
      ∀ᶠ p in 𝓝 (halfLineMk 0, z), φ (glue (P.surface.circleCollar (inl (l, b)) p)) =
        if b then halfLineCoord p.1 else -halfLineCoord p.1
  /-- The seam arcs are neat. -/
  isBoundaryPoint_glue_arc : ∀ a s,
    (𝓡∂ 2).IsBoundaryPoint (glue (P.surface.intervalEnd a s)) ↔ s = 0 ∨ s = 1
  isInteriorPoint_glue_loop : ∀ l z,
    (𝓡∂ 2).IsInteriorPoint (glue (P.surface.circleEnd (inl l) z))

end Pattern

end ClarkMorrisonWalker
