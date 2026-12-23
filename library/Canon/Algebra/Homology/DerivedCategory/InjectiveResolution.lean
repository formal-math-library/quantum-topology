import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.TStructure

universe v u

open CategoryTheory Limits

namespace CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- An injective resolution of a bounded-below cochain complex `K` in an abelian category: a
bounded-below complex `I` whose components `I^n` are all injective objects, together with a
quasi-isomorphism `ι : K ⟶ I`.

The source (de Cataldo–Migliorini, §1.5, p. 10) defines injective resolutions of bounded-below
complexes as quasi-isomorphisms into bounded-below complexes of injectives, and in the same
section discusses the flabby and fine variants for sheaves.

Regime, and the two readings of "bounded below" taken here:
* for `K` the source's own gloss is used: `Hⁱ(K) = 0` for `i ≪ 0` (`K.IsGE a` for some `a`);
* for `I` the bound is on the components: `Iⁱ = 0` for `i ≪ 0` (`I.IsStrictlyGE a` for some
  `a`). This differs from the source's gloss: read cohomologically the bound on `I` would
  follow from the bound on `K` through the quasi-isomorphism and say nothing, and a complex of
  injectives that is only cohomologically bounded below need not compute derived functors. The
  componentwise bound is what makes `I` do so.

Not claimed: existence (a theorem for a category with enough injectives); the flabby and fine
variants of the source, which are notions about sheaves; the unbounded (K-injective) notion,
which is a different definition and is not covered.
Universes: `C : Type u` with morphisms in `Type v`.
See more: de Cataldo–Migliorini, *The decomposition theorem, perverse sheaves and the topology of
algebraic maps*, §1.5, item 2, p. 10.
Catalogue: rt-def-injective-resolution-2. -/
structure InjectiveResolution (K : CochainComplex C ℤ) where
  /-- The resolving complex. -/
  I : CochainComplex C ℤ
  /-- The resolution map `K ⟶ I`. -/
  ι : K ⟶ I
  /-- The resolution map is a quasi-isomorphism. -/
  quasiIso : QuasiIso ι := by infer_instance
  /-- Every component of `I` is injective. -/
  injective (n : ℤ) : Injective (I.X n) := by infer_instance
  /-- `K` is bounded below: `Hⁱ(K) = 0` for `i ≪ 0`. -/
  source_isGE : ∃ a : ℤ, K.IsGE a
  /-- `I` is bounded below: `Iⁱ = 0` for `i ≪ 0`. -/
  isStrictlyGE : ∃ a : ℤ, I.IsStrictlyGE a

attribute [instance] InjectiveResolution.quasiIso InjectiveResolution.injective

end CochainComplex
