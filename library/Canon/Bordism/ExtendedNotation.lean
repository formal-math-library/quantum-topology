/-
Notation for extended objects: the Lagrangian subspace and the framing number of an extended
3-manifold, the framing number of an extended morphism, and the framing number `0` of an
extended object that is given without one.
-/
import Canon.Bordism.ExtendedThreeManifold
import Canon.Bordism.ExtendedMorphism

/-!
# Notation for extended objects

In Walker's account of the 3-manifold invariants of Witten, Reshetikhin and Turaev the surfaces,
the 3-manifolds and the mapping classes carry an additional structure, and are then called
*extended*, or *e-* for short: an e-surface is a surface with a Lagrangian subspace, an
e-3-manifold is a 3-manifold with a Lagrangian subspace for its boundary and an integer, and an
e-morphism is a mapping class with an integer.  The integer of an e-3-manifold or of an
e-morphism is its *framing number*, and an e-3-manifold or e-morphism which is written without
an integer has the framing number `0`.

An extended 3-manifold `M` is written `M = (M^♭, L_M, n_M)` and an extended surface `Y` is
written `Y = (Y^♭, L_Y)`.

## Main definitions

* `BordismB.ExtendedThreeManifold.lagrangian M`: the Lagrangian subspace `L_M`.
* `BordismB.ExtendedThreeManifold.framingNumber M`: the framing number `n_M`.
* `BordismB.ExtendedThreeManifold.ofManifold W L hL`: the extended 3-manifold `(W, L)`, written
  without a framing number: the triple `(W, L, 0)`.
* `BordismB.ExtendedMorphism.framingNumber f`: the framing number of an extended morphism.
* `BordismB.ExtendedMorphism.ofIsotopyClass c`: the extended morphism `c`, written without a
  framing number: the pair `(c, 0)`.
* `BordismB.extendedNotation`: the whole notation, as a tuple.

## Implementation notes

The underlying 3-manifold `M^♭` of an extended 3-manifold `M` is its field `manifold`, and the
underlying surface `Y^♭` and the Lagrangian subspace `L_Y` of an extended surface `Y` are its
fields `surface` and `lagrangian`: these have no second name, and appear as components of
`BordismB.extendedNotation`.
-/

open AlgebraicTopology

noncomputable section

namespace BordismB

namespace ExtendedThreeManifold

/-- The **Lagrangian subspace** `L_M` of an extended 3-manifold `M`: the Lagrangian subspace of
its boundary, the extended surface `∂M = (∂M^♭, L_M)`. -/
def lagrangian (M : ExtendedThreeManifold) :
    Submodule ℝ (singularCohomologyB ℝ M.boundary.surface.carrier ℝ 1) :=
  M.boundary.lagrangian

/-- The **framing number** `n_M` of an extended 3-manifold `M`: the integer attached to it. -/
def framingNumber (M : ExtendedThreeManifold) : ℤ :=
  M.weight

/-- The extended 3-manifold `(W, L)` **written without a framing number**: for a 3-manifold `W`
with boundary surface `S` and a Lagrangian subspace `L` for `S`, the extended 3-manifold with
the underlying 3-manifold `W`, the Lagrangian subspace `L` and the framing number `0`. -/
def ofManifold {S : ClosedOrientedManifold 2} (W : BordismB (ClosedOrientedManifold.empty 2) S)
    (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) (hL : S.IsLagrangianB L) :
    ExtendedThreeManifold :=
  ⟨⟨S, L, hL⟩, W, 0⟩

end ExtendedThreeManifold

namespace ExtendedMorphism

variable {Y₁ Y₂ : ExtendedSurface}

/-- The **framing number** of an extended morphism `(f, n)` of extended surfaces: the integer
`n` attached to it. -/
def framingNumber (f : ExtendedMorphism Y₁ Y₂) : ℤ :=
  f.2

/-- The extended morphism `c` **written without a framing number**: for an isotopy class `c` of
orientation-preserving diffeomorphisms from the surface of `Y₁` to the surface of `Y₂`, the
extended morphism with the class `c` and the framing number `0`. -/
def ofIsotopyClass (c : ClosedOrientedManifold.IsotopyClass Y₁.surface Y₂.surface) :
    ExtendedMorphism Y₁ Y₂ :=
  (c, 0)

end ExtendedMorphism

/-- The **notation for extended objects**: extended 3-manifolds `M`, extended surfaces `Y` and
extended morphisms, or e-3-manifolds, e-surfaces and e-morphisms for short.  The eight
components are, in this order:

1. `M ↦ M^♭`, the underlying 3-manifold of an extended 3-manifold `M`;
2. `M ↦ L_M`, its Lagrangian subspace, a subspace for the boundary surface of `M^♭`;
3. `M ↦ n_M`, the integer attached to it, its *framing number*, so that `M = (M^♭, L_M, n_M)`;
4. `Y ↦ Y^♭`, the underlying surface of an extended surface `Y`;
5. `Y ↦ L_Y`, its Lagrangian subspace, so that `Y = (Y^♭, L_Y)`;
6. the *framing number* of an extended morphism, the integer attached to it;
7. `(W, L) ↦ (W, L, 0)`: an extended 3-manifold which is written without a framing number, as a
   3-manifold `W` and a Lagrangian subspace `L` for its boundary surface, has the framing
   number `0`;
8. `c ↦ (c, 0)`: an extended morphism which is written without a framing number, as an isotopy
   class `c`, has the framing number `0`.

See more: standard textbooks
Convention: one declaration lists the notation as a tuple, in the order of the passage; the rule that a framing number which is not given is `0` is the last two components; Lagrangian subspaces consist of Poincaré dual classes, in the first real cohomology of a surface.
Convention: the extended objects are those of `BordismB.ExtendedSurface`, `BordismB.ExtendedThreeManifold` and `BordismB.ExtendedMorphism`: closed oriented smooth surfaces, 3-manifolds as bordisms from the empty surface to their boundary surface, and isotopy classes of orientation-preserving diffeomorphisms with an integer. -/
def extendedNotation :
    ((M : ExtendedThreeManifold) →
        BordismB (ClosedOrientedManifold.empty 2) M.boundary.surface) ×
      ((M : ExtendedThreeManifold) →
        Submodule ℝ (singularCohomologyB ℝ M.boundary.surface.carrier ℝ 1)) ×
      (ExtendedThreeManifold → ℤ) ×
      (ExtendedSurface → ClosedOrientedManifold 2) ×
      ((Y : ExtendedSurface) → Submodule ℝ (singularCohomologyB ℝ Y.surface.carrier ℝ 1)) ×
      ((Y₁ Y₂ : ExtendedSurface) → ExtendedMorphism Y₁ Y₂ → ℤ) ×
      ((S : ClosedOrientedManifold 2) → BordismB (ClosedOrientedManifold.empty 2) S →
        (L : Submodule ℝ (singularCohomologyB ℝ S.carrier ℝ 1)) → S.IsLagrangianB L →
          ExtendedThreeManifold) ×
      ((Y₁ Y₂ : ExtendedSurface) → ClosedOrientedManifold.IsotopyClass Y₁.surface Y₂.surface →
        ExtendedMorphism Y₁ Y₂) :=
  (fun M => M.manifold,
    fun M => M.lagrangian,
    fun M => M.framingNumber,
    fun Y => Y.surface,
    fun Y => Y.lagrangian,
    fun _ _ f => f.framingNumber,
    fun _ W L hL => ExtendedThreeManifold.ofManifold W L hL,
    fun _ _ c => ExtendedMorphism.ofIsotopyClass c)

end BordismB
