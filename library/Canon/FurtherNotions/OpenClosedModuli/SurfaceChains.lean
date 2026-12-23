/-
Gluing of chains on the moduli spaces of surfaces with open and closed boundaries.
-/
import Canon.FurtherNotions.OpenClosedModuli.OutgoingLine
import Canon.StatementNotions.OpenModuli.SurfaceChains

/-!
# Gluing of chains on the moduli spaces of surfaces with open and closed boundaries

Surfaces are glued along their open and closed boundaries.  The determinant line of a glued surface
is the tensor product of the lines of the pieces, so sections over families of surfaces have
products, and chains too.

## Main definitions

* `FurtherNotions.OpenClosedModuli.renumber`: surfaces with other numbers for incoming boundaries.
* `FurtherNotions.OpenClosedModuli.IsComposite`, `IsUnion`, `IsThin`: simplices with sections that are
  glued, disjoint unions and the thinnest strips and annuli.
* `FurtherNotions.OpenClosedModuli.IsProductMap`: the products of chains that they give.
-/

open ChainFactorization ChainFactorization.EilenbergZilber Set StatementNotions.OpenModuli
open scoped TensorProduct

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

variable {L K : Type u} [CommRing K] {d e e' : ℤ} {α α' β β' γ γ' : OpenClosedBoundary L} {n : ℕ}

/-- The local system `det^d` on the moduli space of surfaces from `α` to `β`. -/
def det (K : Type u) [CommRing K] (d : ℤ) (α β : OpenClosedBoundary L) : LocalSystem K α β :=
  ⟨detSystem K d α β, bijective_detSystem_map⟩

/-- The section of a simplex as an element of the determinant line of its family. -/
abbrev sectionLine (x : TwistedSimplex (det K d α β) n e) : surfaceLine K d x.1.outgoingPart :=
  (x.2 : x.1.detSections K d e).1

/-- The simplex `z` is glued from `x` and the later `y`: its surfaces are composites of theirs, and
the natural isomorphism of determinant lines takes the tensor product of the two sections to its
section. -/
def IsComposite (y : TwistedSimplex (det K d β γ) n e) (x : TwistedSimplex (det K d α β) n e')
    (z : TwistedSimplex (det K d α γ) n (e + e')) : Prop :=
  ∃ i j φ, ∃ h : OpenClosedFamily.IsComposite x.1 y.1 z.1 i j, IsGluing h φ ∧
    φ (sectionLine y ⊗ₜ sectionLine x) = sectionLine z

/-- The simplex `z` is the disjoint union of `x` and `y`, and the natural isomorphism takes the
tensor product of the two sections to its section. -/
def IsUnion (x : TwistedSimplex (det K d α α') n e) (y : TwistedSimplex (det K d β β') n e')
    (z : TwistedSimplex (det K d (α.union β) (α'.union β')) n (e + e')) : Prop :=
  ∃ i j φ, ∃ h : OpenClosedFamily.IsUnion x.1 y.1 z.1 i j, IsUnionIso h φ ∧
    φ (sectionLine x ⊗ₜ sectionLine y) = sectionLine z

/-- The family `Y` with other numbers for its incoming boundaries. -/
def renumber (f : BoundaryIso α β) (Y : OpenClosedFamily β γ n) : OpenClosedFamily α γ n :=
  { Y with
    incoming := fun
      | .inl k => Y.incoming (.inl (f.closed k))
      | .inr k => Y.incoming (.inr (f.intervals k))
    isCollar_incoming := fun
      | .inl k => Y.isCollar_incoming (.inl (f.closed k))
      | .inr k => Y.isCollar_incoming (.inr (f.intervals k))
    tendsto_incoming := fun
      | .inl k => Y.tendsto_incoming (.inl (f.closed k))
      | .inr k => Y.tendsto_incoming (.inr (f.intervals k))
    incoming_ne := fun
      | .inl k, .inl l, h =>
        Y.incoming_ne (.inl (f.closed k)) (.inl (f.closed l)) (by simpa using h)
      | .inl _, .inr _, _ => Y.incoming_ne _ _ Sum.inl_ne_inr
      | .inr _, .inl _, _ => Y.incoming_ne _ _ Sum.inr_ne_inl
      | .inr k, .inr l, h =>
        Y.incoming_ne (.inr (f.intervals k)) (.inr (f.intervals l)) (by simpa using h)
    radius_le_radius := fun
      | .inl k => Y.radius_le_radius (.inl (f.closed k))
      | .inr k => Y.radius_le_radius (.inr (f.intervals k))
    isCompact_core := fun b => by
      have h := Y.isCompact_core b
      rw [iUnion_sum, ← f.closed.surjective.iUnion_comp, ← f.intervals.surjective.iUnion_comp] at h
      rwa [iUnion_sum]
    nonempty_boundary := fun b x => (Y.nonempty_boundary b x).imp_right fun ⟨k, z, h⟩ => by
      obtain ⟨k, rfl⟩ := f.closed.surjective k
      exact ⟨k, z, h⟩
    label_incoming := fun k b z x h =>
      (Y.label_incoming (f.intervals k) b z x h).trans (by rw [f.src_eq, f.tgt_eq]) }

/-- The surfaces of the simplex `x` act as the identity, and so they are unions of the thinnest
strips and annuli: if they are glued to surfaces `Y`, these only get other numbers for their
incoming boundaries, as `f` says, and the natural isomorphism of determinant lines takes the tensor
product of a section `s` and the section of `x` to `s`. -/
def IsThin (f : BoundaryIso α β) (x : TwistedSimplex (det K d α β) n 0) : Prop :=
  ∀ γ (Y : OpenClosedFamily β γ n), ∃ i φ,
    ∃ h : OpenClosedFamily.IsComposite x.1 Y (renumber f Y) i fun _ => id,
      IsGluing h φ ∧ ∀ s, φ (s ⊗ₜ sectionLine x) = s

/-- The product of chains that a way `R` of joining two simplices with sections to one gives.  The
product of the simplices under two families is cut into simplices, one for each of its shuffles: a
shuffle is the set `S` of the steps in the first simplex on a path through the vertices of the
product.  The first section and the second simplex change places. -/
def IsProductMap {E : LocalSystem K α α'} {E' : LocalSystem K β β'} {E'' : LocalSystem K γ γ'}
    (R : ∀ {n : ℕ} {e e' : ℤ}, TwistedSimplex E n e → TwistedSimplex E' n e' →
      TwistedSimplex E'' n (e + e') → Prop)
    (f : SurfaceChains E →ₗ[K] SurfaceChains E' →ₗ[K] SurfaceChains E'') : Prop :=
  ∀ {p q : ℕ} {e e' : ℤ} (x : TwistedSimplex E p e) (y : TwistedSimplex E' q e')
    (z : Finset ℕ → TwistedSimplex E'' (p + q) (e + e')),
    (∀ S ∈ (Finset.range (p + q)).powersetCard p, R (x.comap (pathVertex p S))
      (y.comap (pathVertex q (Finset.range (p + q) \ S))) (z S)) →
      f (surfaceChain x) (surfaceChain y) =
        (((e * q).negOnePow : ℤ) : K) • ∑ S ∈ (Finset.range (p + q)).powersetCard p,
          (EZ.sgn p S : K) • surfaceChain (z S)

end FurtherNotions.OpenClosedModuli
