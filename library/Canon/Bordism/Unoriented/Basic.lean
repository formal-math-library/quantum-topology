/-
Closed manifolds and collared bordisms between them, without orientations.
-/
import Canon.Lemmas.Manifold.ElimCollar
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Unoriented bordisms

The objects and the morphism representatives of the unoriented bordism category.

## Main definitions

* `Unoriented.BordismB.ClosedManifold m`: a closed smooth manifold of dimension `m`.
* `Unoriented.BordismB M N`: a bordism of dimension `m + 1` from `M` to `N`, with a collar of each
  end.
* `Unoriented.BordismB.Equiv W W'`: the bordisms `W` and `W'` are diffeomorphic, by a
  diffeomorphism which respects the collars near the boundary.

The unoriented bordism category of dimension `m + 1` has the closed `m`-manifolds as objects and
the classes of bordisms under `Unoriented.BordismB.Equiv` as morphisms.

## Implementation notes

Gluing two bordisms along a common end needs a smooth structure near the seam, so every bordism
carries collars of its ends, and the diffeomorphisms which identify bordisms respect the collars
near the boundary.  No manifold structure on the boundary is used; the collars carry the
identification of the ends.  By default the two collars are disjoint, which the constructions on
bordisms use; `BordismB M N false` is the form in which they may meet.  With disjoint collars this
is the oriented notion `BordismB` of `Canon.Bordism.Basic` with the orientations left out; the
declarations keep their names inside the namespace `Unoriented`.
-/

namespace Unoriented

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

/-- A closed smooth manifold of dimension `m`: a compact Hausdorff space with a smooth atlas
modelled on `ℝ^m`, so without boundary.  No orientation is chosen, and none need exist.  For
`m = 0` this is a finite set of points.

See more: calaque-scheimbauer-infinity-n-cobordisms p.66 -/
structure ClosedManifold (m : ℕ) where
  /-- The set of points of the manifold. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin m)) carrier]
  [isManifold : IsManifold (𝓡 m) ∞ carrier]

namespace ClosedManifold

variable {m : ℕ} (M : ClosedManifold m)

instance : TopologicalSpace M.carrier := M.topologicalSpace

instance : T2Space M.carrier := M.t2Space

instance : CompactSpace M.carrier := M.compactSpace

instance : ChartedSpace (EuclideanSpace ℝ (Fin m)) M.carrier := M.chartedSpace

instance : IsManifold (𝓡 m) ∞ M.carrier := M.isManifold

end ClosedManifold

end BordismB

/-- A bordism of dimension `m + 1` from the closed `m`-manifold `M` to `N`, without orientation:
a compact smooth manifold `W` whose boundary is identified with `M ⊔ N`, with a collar of each end.
The collars are open embeddings `inCollar` of `[0, ∞) × M` and `outCollar` of `[0, ∞) × N` into `W`.
Their values at coordinate `0` are the incoming and the outgoing part of the boundary, which are
disjoint and fill it.

The last argument says whether the whole collars are disjoint too.  For `apart = false` they may run
into each other away from the boundary.  For `apart = true`, the default, they make one collar of
the boundary, an open embedding of `[0, ∞) × (M ⊔ N)`.  Any collars become disjoint on the same
manifold once both are shortened.  Up to `Unoriented.BordismB.Equiv` only the identification of the
boundary with `M ⊔ N` matters: the classes are those of the compact manifolds `W` with a
diffeomorphism `∂W ≅ M ⊔ N`, up to the diffeomorphisms compatible with it.

See more: carqueville-runkel-introductory-lectures-tqft p.9
See more: freed-remarks-chern-simons p.11
See more: calaque-scheimbauer-infinity-n-cobordisms p.66
See more: bokstedt-madsen-cobordism-category-waldhausen p.34
Convention: unoriented. Sources differ on collars: in 2.2 of Carqueville–Runkel they may meet (`false`), on p.34 of Bökstedt–Madsen not. By default normalised to be disjoint: one open embedding of ℝ≥0 × (M ⊔ N), t = 0 at ∂W. Any collars shorten to such, every W has some: the classes are those of (2.15), (2.16). In full: Sources differ on the width of collars: in 2.2 of Carqueville–Runkel they may meet, on p.34 of Bökstedt–Madsen not. Normalised here to be disjoint, unless the last argument is `false`. -/
structure BordismB {m : ℕ} (M N : BordismB.ClosedManifold m) (apart : Bool := true) where
  /-- The set of points of the bordism. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [compactSpace : CompactSpace carrier]
  [chartedSpace : ChartedSpace (EuclideanHalfSpace (m + 1)) carrier]
  [isManifold : IsManifold (𝓡∂ (m + 1)) ∞ carrier]
  /-- The collar of the boundary over the incoming end; the first coordinate points into the
  bordism. -/
  inCollar : EuclideanHalfSpace 1 × M.carrier → carrier
  /-- The collar of the boundary over the outgoing end; the first coordinate points into the
  bordism. -/
  outCollar : EuclideanHalfSpace 1 × N.carrier → carrier
  isLocalDiffeomorph_collar : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
    (Manifold.elimCollar inCollar outCollar)
  injective_collar : match apart with
    | true => Function.Injective (Manifold.elimCollar inCollar outCollar)
    | false => Function.Injective inCollar ∧ Function.Injective outCollar ∧
        Set.InjOn (Manifold.elimCollar inCollar outCollar) {p | p.1.1 0 = 0}
  boundary_eq_image_collar : (𝓡∂ (m + 1)).boundary carrier =
    Manifold.elimCollar inCollar outCollar '' {p | p.1.1 0 = 0}

namespace BordismB

variable {m : ℕ} {M N : ClosedManifold m} {apart apart' : Bool} (W : BordismB M N apart)

instance : TopologicalSpace W.carrier := W.topologicalSpace

instance : T2Space W.carrier := W.t2Space

instance : CompactSpace W.carrier := W.compactSpace

instance : ChartedSpace (EuclideanHalfSpace (m + 1)) W.carrier := W.chartedSpace

instance : IsManifold (𝓡∂ (m + 1)) ∞ W.carrier := W.isManifold

/-- The collar of the incoming end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_inCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ W.inCollar :=
  (isLocalDiffeomorph_sum_iff.1 fun q =>
    ((Diffeomorph.prodSumDistrib (𝓡 m) (𝓡∂ 1) M.carrier N.carrier (EuclideanHalfSpace 1)
      ∞).symm.isLocalDiffeomorph q).comp (𝓡∂ (m + 1)) W.carrier
        (W.isLocalDiffeomorph_collar _)).1

/-- The collar of the outgoing end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_outCollar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ W.outCollar :=
  (isLocalDiffeomorph_sum_iff.1 fun q =>
    ((Diffeomorph.prodSumDistrib (𝓡 m) (𝓡∂ 1) M.carrier N.carrier (EuclideanHalfSpace 1)
      ∞).symm.isLocalDiffeomorph q).comp (𝓡∂ (m + 1)) W.carrier
        (W.isLocalDiffeomorph_collar _)).2

/-- The collar of the incoming end is injective. -/
theorem injective_inCollar : Function.Injective W.inCollar := by
  cases apart
  · exact W.injective_collar.1
  · exact W.injective_collar.comp (Function.injective_id.prodMap Sum.inl_injective)

/-- The collar of the outgoing end is injective. -/
theorem injective_outCollar : Function.Injective W.outCollar := by
  cases apart
  · exact W.injective_collar.2.1
  · exact W.injective_collar.comp (Function.injective_id.prodMap Sum.inr_injective)

/-- The two ends of the collar of the boundary do not meet. -/
theorem disjoint_range (W : BordismB M N) :
    Disjoint (Set.range W.inCollar) (Set.range W.outCollar) :=
  Set.disjoint_left.2 (by
    rintro _ ⟨⟨t, x⟩, rfl⟩ ⟨⟨u, y⟩, hq⟩
    exact Sum.inr_ne_inl (Prod.mk.inj (W.injective_collar (a₁ := (u, Sum.inr y))
      (a₂ := (t, Sum.inl x)) hq)).2)

/-- The boundary consists of the values at coordinate `0` of the collars of the two ends. -/
theorem boundary_eq : (𝓡∂ (m + 1)).boundary W.carrier =
    W.inCollar '' {p | p.1.1 0 = 0} ∪ W.outCollar '' {p | p.1.1 0 = 0} := by
  rw [W.boundary_eq_image_collar]
  exact Manifold.image_elimCollar W.inCollar W.outCollar {t : EuclideanHalfSpace 1 | t.1 0 = 0}

/-- The equation for the boundary of a bordism made from the collars `c`, `d` of its two
ends. -/
theorem boundary_eq_elimCollar {X A B : Type*} {b : Set X}
    {c : EuclideanHalfSpace 1 × A → X} {d : EuclideanHalfSpace 1 × B → X}
    (h : b = c '' {p | p.1.1 0 = 0} ∪ d '' {p | p.1.1 0 = 0}) :
    b = Manifold.elimCollar c d '' {p | p.1.1 0 = 0} :=
  h.trans (Manifold.image_elimCollar c d {t | t.1 0 = 0}).symm

/-- Two bordisms from `M` to `N` are equivalent when there is a diffeomorphism between them
which agrees with the collars near the boundary: it carries `W.inCollar (t, x)` to
`W'.inCollar (t, x)` and `W.outCollar (t, y)` to `W'.outCollar (t, y)` whenever `t < ε`, for
some `ε > 0`.  The collars of `W` may meet or not, and so may those of `W'`.

See more: freed-remarks-chern-simons p.11
See more: calaque-scheimbauer-infinity-n-cobordisms p.66
See more: bokstedt-madsen-cobordism-category-waldhausen p.34
Convention: with collars as data, a diffeomorphism of bordisms compatible with the identifications of the boundaries is asked to carry collar to collar where the half-line coordinate is small, as on p.34 of Bökstedt–Madsen (the limit of small collars). -/
def Equiv (W : BordismB M N apart) (W' : BordismB M N apart') : Prop :=
  ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (m + 1), 𝓡∂ (m + 1)⟯ W'.carrier,
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × M.carrier, p.1.1 0 < ε →
      ψ (W.inCollar p) = W'.inCollar p) ∧
    (∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < ε →
      ψ (W.outCollar p) = W'.outCollar p)

end BordismB

end

end Unoriented
