/-
Foams with dots between webs in space.
-/
import Canon.InstantonFloer.Webs.Foam

/-!
# Foams with dots

A foam may carry dots: finitely many marked points on its facets.  When foams are stacked their
dots are kept together, and an isotopy of foams carries the dots along.

## Main definitions

* `DottedFoam K₀ K₁`: foams with dots.
* `DottedFoam.IsEdgeDot`: the cylinders with one dot over an edge.
* `DottedFoam.stack`: composition.
* `DottedFoam.IsIsotopic`: isotopy fixing the boundary.
-/

open scoped ContDiff
open Set

noncomputable section

namespace FurtherTheorems.DottedFoams

open InstantonWeb

/-- A **foam with dots** from the web `K₀` to the web `K₁`: a foam with finitely many marked
points, the dots, at inner times and on its facets, so that the foam is a smooth surface near each
of them.

See more: kronheimer-mrowka-tait-colorings-instanton p.3 ; kronheimer-mrowka-tait-colorings-instanton p.25
Convention: the dots are a set of points, so two dots are two points; none lies on the boundary. -/
@[ext]
structure DottedFoam (K₀ K₁ : Web) where
  /-- The foam. -/
  foam : Foam K₀ K₁
  /-- The dots. -/
  dots : Set SpaceTime
  /-- There are finitely many dots. -/
  finite_dots : dots.Finite
  /-- Each dot lies on a facet, at an inner time. -/
  isFacetPoint : ∀ q ∈ dots, 0 < q.1 ∧ q.1 < 1 ∧ HasLocalModel foam.carrier q facetModel

namespace DottedFoam

variable {K₀ K₁ K₂ : Web}

instance (F : DottedFoam K₀ K₁) : Finite F.dots :=
  F.finite_dots

/-- The foam `F` is the cylinder `[0, 1] × K` with a single dot, on the facet over the edge `e`.

See more: kronheimer-mrowka-tait-colorings-instanton p.26
Convention: this is only the cobordism that the definition of `u_e` names, the cylinder with a single dot, as a property of a foam with dots; the operator `u_e`, its map on the instanton homology, is a notion of its own, `IsEdgeOperator`. -/
def IsEdgeDot {K : Web} (F : DottedFoam K K) (e : K.Edge) : Prop :=
  F.foam = Foam.cylinder K ∧ ∃ q : SpaceTime, q.2 ∈ e.points ∧ F.dots = {q}

/-- The composite of foams with dots: the foams are stacked, and the dots of both are kept.

See more: kronheimer-mrowka-tait-colorings-instanton p.3 -/
def stack (G : DottedFoam K₁ K₂) (F : DottedFoam K₀ K₁) : DottedFoam K₀ K₂ where
  foam := Foam.stack G.foam F.foam
  dots := Foam.rescale 0 ⁻¹' F.dots ∪ Foam.rescale 1 ⁻¹' G.dots
  finite_dots := (F.finite_dots.preimage (Foam.rescale 0).injective.injOn).union
    (G.finite_dots.preimage (Foam.rescale 1).injective.injOn)
  isFacetPoint := by
    rintro q (hq | hq)
    · obtain ⟨h0, h1, h⟩ := F.isFacetPoint _ hq
      rw [Foam.rescale_apply] at h0 h1
      refine ⟨by linarith, by linarith, (h.rescale (c := 0) (p := q)).congr
        (isOpen_Iio.prod isOpen_univ) (V := Iio (1 / 2 : ℝ) ×ˢ univ)
        ⟨mem_Iio.2 (by linarith), mem_univ _⟩ fun x hx => ?_⟩
      refine ⟨Or.inl, fun h => h.resolve_right fun h' => ?_⟩
      have e := (G.foam.subset_slab h').1.1
      rw [Foam.rescale_apply] at e
      have : x.1 < 1 / 2 := hx.1
      linarith
    · obtain ⟨h0, h1, h⟩ := G.isFacetPoint _ hq
      rw [Foam.rescale_apply] at h0 h1
      refine ⟨by linarith, by linarith, (h.rescale (c := 1) (p := q)).congr
        (isOpen_Ioi.prod isOpen_univ) (V := Ioi (1 / 2 : ℝ) ×ˢ univ)
        ⟨mem_Ioi.2 (by linarith), mem_univ _⟩ fun x hx => ?_⟩
      refine ⟨Or.inr, fun h => h.resolve_left fun h' => ?_⟩
      have e := (F.foam.subset_slab h').1.2
      rw [Foam.rescale_apply] at e
      have : 1 / 2 < x.1 := hx.1
      linarith

/-- Two foams with dots between the same webs are isotopic: a smooth family of diffeomorphisms of
`[0, 1] × ℝ³`, each the identity on the boundary, starts at the identity and at time one carries
the first foam onto the second and the dots of the first onto those of the second.

See more: kronheimer-mrowka-tait-colorings-instanton p.27 ; standard -/
def IsIsotopic (F F' : DottedFoam K₀ K₁) : Prop :=
  ∃ h k : ℝ × SpaceTime → SpaceTime, ContDiffOn ℝ ∞ h (univ ×ˢ Foam.slab) ∧
    ContDiffOn ℝ ∞ k (univ ×ˢ Foam.slab) ∧
    (∀ s, MapsTo (fun q => h (s, q)) Foam.slab Foam.slab ∧
      MapsTo (fun q => k (s, q)) Foam.slab Foam.slab ∧
      ∀ q ∈ Foam.slab, k (s, h (s, q)) = q ∧ h (s, k (s, q)) = q ∧
        (q.1 = 0 ∨ q.1 = 1 → h (s, q) = q)) ∧
    (∀ q ∈ Foam.slab, h (0, q) = q) ∧
    (fun q => h (1, q)) '' F.foam.carrier = F'.foam.carrier ∧
    (fun q => h (1, q)) '' F.dots = F'.dots

end DottedFoam

end FurtherTheorems.DottedFoams
