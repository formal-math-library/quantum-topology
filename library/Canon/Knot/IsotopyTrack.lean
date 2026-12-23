/-
Tracks of isotopies of links in Euclidean 3-space, and their isotopies in the 3-sphere.
-/
import Canon.Knot.AssociatedSphereLink
import Canon.Knot.Cobordism
import Canon.Knot.LinkIsotopy

/-!
# Tracks of isotopies, and isotopies carried to the 3-sphere

An isotopy of links of `ℝ³` sweeps out a surface in `ℝ³ × [0, 1]`, its track, whose level at each
time is the link that the isotopy has there.  The same isotopy, seen through the inverse
stereographic projection, is an isotopy of links in the 3-sphere.

## Main definitions

* `Knot.LinkCobordism.IsTrackOf`: a link cobordism is the track of an isotopy.
* `Knot.Link.Isotopy.toSphere`: the isotopy in the 3-sphere of an isotopy in `ℝ³`.

## Implementation notes

A track carries no condition on its orientation: a link cobordism is oriented by its first link
near the height `0`, and every piece of a track reaches down to there, so any two tracks of one
isotopy are oriented alike (`Knot.IsotopyTrack.Sanity.isotopic_of_isTrackOf`).  A cobordism does
not care how the components of its ends are numbered, so the isotopy may begin and end at links
with as many components as the ends, differently numbered.
-/

open scoped Manifold ContDiff

open Metric

namespace Knot

variable {n n₀ n₁ : ℕ} {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀} {K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The link cobordism `S` from `K` to `K'` is the track of the isotopy `f`: the isotopy begins at
the link `K`, with its components numbered in any way, and at every height `t` the level of `S` is
the link that `f` has at the time `t`.

See more: clark-morrison-walker-functoriality p.3
Convention: only the points of the levels are compared; the orientation of the track follows from the one that every link cobordism has at its first link. The components of the ends may be numbered differently from those of the isotopy. -/
def LinkCobordism.IsTrackOf (S : LinkCobordism K K') (f : Link.Isotopy L L') : Prop :=
  (∃ e : Fin n ≃ Fin n₀, ∀ i s, L i s = K (e i) s) ∧
    ∀ t x, (x, t) ∈ S.carrier ↔ x ∈ (f.toFun t).carrier

namespace Link.Isotopy

/-- A point of the link of the 3-sphere associated to a link is the inverse stereographic image
of the point of that link. -/
theorem associatedSphereLink_coe (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (s : ℝ) : K.associatedSphereLink i s = stereoInv (K i s) :=
  Subtype.ext ((Classical.choose_spec K.exists_sphere_apply_eq i s).trans
    (stereoInv_coe (K i s)).symm)

/-- The isotopy in the 3-sphere of an isotopy `f` in `ℝ³`: at every time it is the link of the
3-sphere associated to the link of `f` at that time.

See more: clark-morrison-walker-functoriality p.3
Convention: `ℝ³` lies in the 3-sphere through the inverse stereographic projection from `(0, 0, 0, 1)`, as for `Knot.Link.associatedSphereLink`. -/
noncomputable def toSphere (f : Isotopy L L') :
    Isotopy L.associatedSphereLink L'.associatedSphereLink where
  toFun t := (f.toFun t).associatedSphereLink
  contMDiff' i := by
    simp only [associatedSphereLink_coe]
    exact contMDiff_stereoInv.comp (f.contMDiff' i)
  start' := by
    obtain ⟨ε, hε, h⟩ := f.start'
    exact ⟨ε, hε, fun t ht => congrArg associatedSphereLink (h t ht)⟩
  finish' := by
    obtain ⟨ε, hε, h⟩ := f.finish'
    exact ⟨ε, hε, fun t ht => congrArg associatedSphereLink (h t ht)⟩
  isReparametrization' := by
    obtain ⟨σ, θ, h⟩ := f.isReparametrization'
    exact ⟨σ, θ, fun i => ⟨(h i).1, (h i).2.1, (h i).2.2.1, fun t => by
      rw [associatedSphereLink_coe, associatedSphereLink_coe, (h i).2.2.2 t]⟩⟩

end Link.Isotopy

end Knot
