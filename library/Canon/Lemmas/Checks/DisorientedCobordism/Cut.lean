/-
A smooth disoriented surface cut open along its seams.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Basic
import Canon.Lemmas.OpenClosedTFT.Marked.Datum

/-!
# Cutting a disoriented surface open along its seams

Cut open along its seams, a disoriented surface is a compact oriented surface with corners, in whose
boundary every seam has two copies, its sides.  These and the circles of the ends are the marks of a
marked surface; the free boundary is made of the intervals of the ends.

## Main definitions

* `ClarkMorrisonWalker.SmoothCobordism.Cut M`: the surface `M` cut open along its seams.
-/

open Set Function Topology Module Manifold Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

open OpenClosedTFT

variable {S T : DisorientedSmoothing} (M : SmoothCobordism S T)

/-- The surface `M` **cut open along its seams**, with the gluing map back to `M`.  The side
`(a, b)` of the seam arc `a`, and the side `(l, b)` of the closed seam `l`, is the side of the
fringe if `b` is true.  The two sides of a seam are parametrised alike, and against the boundary of
the regions; so a seam arc leads from an entry to an exit mark. -/
structure Cut where
  /-- The seams with end points. -/
  Arc : Type
  /-- The closed seams. -/
  Loop : Type
  [finite_arc : Finite Arc]
  [finite_loop : Finite Loop]
  /-- The surface with corners. -/
  surface : MarkedSurface (Loop × Bool ⊕ (S.Circle ⊕ T.Circle)) (Arc × Bool)
  /-- The gluing map. -/
  glue : surface.carrier → M.carrier
  continuous_glue : Continuous glue
  surjective_glue : Surjective glue
  glue_arc : ∀ a b s, glue (surface.intervalEnd (a, b) s) = glue (surface.intervalEnd (a, !b) s)
  glue_loop : ∀ l b z,
    glue (surface.circleEnd (inl (l, b)) z) = glue (surface.circleEnd (inl (l, !b)) z)
  /-- Only the two sides of a seam are glued. -/
  eq_or_of_glue_eq : ∀ x y, glue x = glue y → x = y ∨
    (∃ a b s, x = surface.intervalEnd (a, b) s ∧ y = surface.intervalEnd (a, !b) s) ∨
      ∃ l b z, x = surface.circleEnd (inl (l, b)) z ∧ y = surface.circleEnd (inl (l, !b)) z
  /-- The sides of the seams are what lies over the seams. -/
  glue_mem_seam_iff : ∀ x, glue x ∈ M.seam ↔
    (∃ a b s, x = surface.intervalEnd (a, b) s) ∨ ∃ l b z, x = surface.circleEnd (inl (l, b)) z
  isLocalDiffeomorphAt_glue : ∀ x, glue x ∉ M.seam →
    IsLocalDiffeomorphAt quarterPlane (𝓡∂ 2) ∞ glue x
  /-- Off the seams the gluing map preserves orientation. -/
  orient_glue : ∀ x (h : glue x ∉ M.seam), ∃ A : TangentSpace quarterPlane x ≃ₗ[ℝ]
    TangentSpace (𝓡∂ 2) (glue x), (∀ v, A v = mfderiv quarterPlane (𝓡∂ 2) glue x v) ∧
      _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) (glue x)) (finCongr A.finrank_eq)
        (_root_.Orientation.map _ A (surface.orientation.toFun x)) = M.disorientation.orient _ h
  side_arc : ∀ a b s φ,
    IsDefiningFunction M.disorientation φ (glue (surface.intervalEnd (a, b) s)) →
      ∀ᶠ x in 𝓝 (surface.intervalEnd (a, b) s), glue x ∉ M.seam → (0 < φ (glue x) ↔ b = true)
  side_loop : ∀ l b z φ,
    IsDefiningFunction M.disorientation φ (glue (surface.circleEnd (inl (l, b)) z)) →
      ∀ᶠ x in 𝓝 (surface.circleEnd (inl (l, b)) z), glue x ∉ M.seam → (0 < φ (glue x) ↔ b = true)
  /-- The mark at which a seam arc starts. -/
  start : Arc → EndMark S T
  /-- The mark at which a seam arc finishes. -/
  finish : Arc → EndMark S T
  glue_start : ∀ a b, glue (surface.intervalEnd (a, b) 0) = M.mark (start a)
  glue_finish : ∀ a b, glue (surface.intervalEnd (a, b) 1) = M.mark (finish a)
  isEntry_start : ∀ a, (start a).isEntry = true
  isEntry_finish : ∀ a, (finish a).isEntry = false
  /-- The circles of the source are parametrised as in `M`, those of the target backwards. -/
  glue_circle : ∀ c z, glue (surface.circleEnd (inr c) (OverHalfSpace.diffeomorph 1 Circle ∞ z)) =
    M.circle c (if c.isRight then z⁻¹ else z)
  /-- Collars of the intervals of the ends, between the sides of the seams. -/
  freeCollar : EndInterval S T → EuclideanHalfSpace 1 × Icc (0 : ℝ) 1 → surface.carrier
  isLocalDiffeomorph_freeCollar : ∀ i,
    IsLocalDiffeomorph quarterPlane quarterPlane ∞ (freeCollar i)
  injective_freeCollar : ∀ i, Injective (freeCollar i)
  disjoint_freeCollar : Pairwise fun i j => Disjoint (range (freeCollar i)) (range (freeCollar j))
  glue_freeCollar_zero : ∀ i s, glue (freeCollar i (halfLineMk 0, s)) = M.interval i s
  glue_freeCollar_mem_seam_iff : ∀ i p, glue (freeCollar i p) ∈ M.seam ↔ p.2 = 0 ∨ p.2 = 1

namespace Cut

variable {M} (C : M.Cut)

instance : Finite C.Arc := C.finite_arc

instance : Finite C.Loop := C.finite_loop

end Cut

end ClarkMorrisonWalker.SmoothCobordism
