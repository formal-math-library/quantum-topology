import Canon.AlgebraicTopology.Spectrum.EInfinityRing.Adic
import Mathlib.CategoryTheory.Category.Basic
/-!
# Filled `E∞` ring spaces

A filled `E∞` ring space over `A` is a map of `E∞` ring spaces `E → A` with chosen lifts of cubes
relative to their boundary. The maps that respect these choices make the filled ring spaces over `A`
a category.
-/

universe u

open scoped Topology Topology.Homotopy unitInterval

namespace ComplementaryLemmas.EInfinityRing

variable {P : Operad.EInfinityPair.{u}}

/-- A *filled `E∞` ring space* over `A`: a map `p : E → A` of `E∞` ring spaces with, for every cube
`c : Iⁿ → A` and every lift `b : ∂Iⁿ → E` of its boundary, a chosen lift `Iⁿ → E` of `c` that
extends `b`. So `p` has the right lifting property against all inclusions `∂Iⁿ → Iⁿ` (it is a
trivial fibration of spaces) and the lifts are part of the structure. -/
structure FilledRing (A : EInfinityRingSpace P) where
  /-- The `E∞` ring space `E`. -/
  ring : EInfinityRingSpace P
  /-- The map `p : E → A`. -/
  proj : EInfinityRingSpace.Hom ring A
  /-- The chosen lift of `c` that extends `b`. -/
  fill {n : ℕ} (b : C(Cube.boundary (Fin n), ring.carrier)) (c : C(I^(Fin n), A.carrier))
    (h : ∀ s, proj.toContinuousMap (b s) = c s) : C(I^(Fin n), ring.carrier)
  fill_boundary {n : ℕ} (b : C(Cube.boundary (Fin n), ring.carrier)) (c : C(I^(Fin n), A.carrier))
    (h : ∀ s, proj.toContinuousMap (b s) = c s) (s : Cube.boundary (Fin n)) : fill b c h s = b s
  proj_fill {n : ℕ} (b : C(Cube.boundary (Fin n), ring.carrier)) (c : C(I^(Fin n), A.carrier))
    (h : ∀ s, proj.toContinuousMap (b s) = c s) (t : I^(Fin n)) :
    proj.toContinuousMap (fill b c h t) = c t

namespace FilledRing

/-- A map of filled `E∞` ring spaces over a map `f : A → B`: a map `E → F` of `E∞` ring spaces over
`f` that sends the chosen lift of a cube `c` to the chosen lift of `f ∘ c`. -/
structure HomOver {A B : EInfinityRingSpace P} (f : EInfinityRingSpace.Hom A B) (E : FilledRing A)
    (F : FilledRing B) where
  /-- The map of `E∞` ring spaces. -/
  hom : EInfinityRingSpace.Hom E.ring F.ring
  proj_hom (x : E.ring.carrier) :
    F.proj.toContinuousMap (hom.toContinuousMap x) = f.toContinuousMap (E.proj.toContinuousMap x)
  hom_fill {n : ℕ} (b : C(Cube.boundary (Fin n), E.ring.carrier)) (c : C(I^(Fin n), A.carrier))
    (h : ∀ s, E.proj.toContinuousMap (b s) = c s) (t : I^(Fin n)) :
    hom.toContinuousMap (E.fill b c h t) =
      F.fill (hom.toContinuousMap.comp b) (f.toContinuousMap.comp c)
        (fun s => (proj_hom (b s)).trans (congrArg f.toContinuousMap (h s))) t

/-- A map of filled `E∞` ring spaces is determined by its values. -/
theorem HomOver.ext {A B : EInfinityRingSpace P} {f : EInfinityRingSpace.Hom A B}
    {E : FilledRing A} {F : FilledRing B} {g h : HomOver f E F}
    (hgh : ∀ x, g.hom.toContinuousMap x = h.hom.toContinuousMap x) : g = h := by
  obtain ⟨⟨g, _, _⟩, _, _⟩ := g
  obtain ⟨⟨h, _, _⟩, _, _⟩ := h
  obtain rfl : g = h := ContinuousMap.ext hgh
  rfl

/-- The category of filled `E∞` ring spaces over `A`, with the maps over the identity of `A`. -/
instance category (A : EInfinityRingSpace P) : CategoryTheory.LargeCategory (FilledRing A) where
  Hom := HomOver (.id A)
  id E :=
    { hom := .id E.ring
      proj_hom _ := rfl
      hom_fill _ _ _ _ := rfl }
  comp f g :=
    { hom := g.hom.comp f.hom
      proj_hom x := (g.proj_hom _).trans (f.proj_hom x)
      hom_fill b c h t := (congrArg g.hom.toContinuousMap (f.hom_fill b c h t)).trans
        (g.hom_fill _ c _ t) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

end FilledRing

end ComplementaryLemmas.EInfinityRing
