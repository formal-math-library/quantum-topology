import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.VectorBundle.Basic

/-- A vector bundle core `Z` (an open cover `Z.baseSet i` of the base `B` with transition
functions `Z.coordChange i j` into the continuous linear endomorphisms of the fibre `F`, obeying
the cocycle condition) is *flat* when every transition function is locally constant on the
overlap `Z.baseSet i ∩ Z.baseSet j`: each point of the overlap has a neighbourhood in it on which
`Z.coordChange i j` does not vary. The trivializations of the core are then the preferred ones.

The base is any topological space, the scalars any nontrivially normed field and the fibre any
normed space; the source's case is a real manifold with fibre `ℂⁿ`.

See more: frenkel-langlands-loop-groups p.25
See more: goldman-invariant-functions p.12 -/
noncomputable def VectorBundleCore.IsFlat {R B F ι : Type*} [NontriviallyNormedField R]
    [NormedAddCommGroup F] [NormedSpace R F] [TopologicalSpace B] (Z : VectorBundleCore R B F ι) :
    Prop :=
  ∀ i j, IsLocallyConstant fun x : ↥(Z.baseSet i ∩ Z.baseSet j) => Z.coordChange i j x
