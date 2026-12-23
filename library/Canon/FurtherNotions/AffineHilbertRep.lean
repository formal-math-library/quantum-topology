import Canon.PlanarAlgebra.AnnularTL.LowestWeight
import Canon.PlanarAlgebra.AnnularTL.CellModule

/-!
# Hilbert representations of the affine Temperley–Lieb category

The morphisms of the shaded affine Temperley–Lieb category are the combinations of shaded annular
diagrams up to isotopies that fix both boundary circles. So a whole turn of a circle is not the
identity; in a Hilbert representation it acts as a unitary operator. The representations in which
it acts as the identity are those of the annular category, `AnnularTL.ShadedRep`.

## Main definitions

* `FurtherNotions.AffineHilbertRep`: Hilbert representations of the shaded affine category.
* `FurtherNotions.AffineHilbertRep.IsIrreducible`, `FurtherNotions.AffineHilbertRep.UnitarilyEquivalent`.
* `FurtherNotions.AffineHilbertRep.HasInvariant`: the lowest weight and the scalar by which the
  rotation or the double loop acts there.
* `FurtherNotions.CarriesPositiveCellForm`: the cell modules `W_{t,z}` carry a positive semidefinite
  invariant form.
-/

universe u v

namespace FurtherNotions

open AnnularTL

/-- A Hilbert representation, at loop value `δ`, of the shaded affine Temperley–Lieb category: a
Hilbert space for each boundary circle and a bounded operator for each shaded annular diagram, up
to isotopy fixing both circles, such that the radial diagram acts as the identity, the product of
two diagrams is `δ` to the number of erased circles times their composite, and the reflected
diagram acts as the adjoint. These are the linear functors from the category to Hilbert spaces that
take reflection to adjoints (`FurtherNotions.AffineHilbertRep.exists_toFunctor_eq_iff`). A whole turn of
a circle may act as any unitary operator; the representations in which diagrams that differ by whole
turns act alike are, up to unitary equivalence, those of the annular category, `AnnularTL.ShadedRep`
(`FurtherNotions.AffineHilbertRep.exists_shadedRep_iff`).

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §2: representations of the category of affine diagrams)
See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §2)
Convention: given by values on diagrams, extended linearly; the objects are the shaded boundaries `0⁺`, `0⁻` and `[k]`, `1 ≤ k`, so the number of points on a circle is even. -/
structure AffineHilbertRep (δ : ℝ) where
  /-- The Hilbert space of a boundary circle. -/
  space : ShadedObj → Type u
  [normedAddCommGroup : ∀ x, NormedAddCommGroup (space x)]
  [innerProductSpace : ∀ x, InnerProductSpace ℂ (space x)]
  [completeSpace : ∀ x, CompleteSpace (space x)]
  /-- The operator of a diagram. -/
  map : ∀ {x y : ShadedObj}, ShadedDiagram x y → (space x →L[ℂ] space y)
  map_id : ∀ x : ShadedObj,
    map ⟨Diagram.id x.size, Diagram.isShaded_id x⟩ = ContinuousLinearMap.id ℂ (space x)
  map_comp : ∀ {x y z : ShadedObj} (E : ShadedDiagram y z) (D : ShadedDiagram x y),
    (map E).comp (map D) = (δ : ℂ) ^ E.1.circles D.1 • map ⟨E.1.comp D.1, E.2.comp D.2⟩
  inner_map : ∀ {x y : ShadedObj} (D : ShadedDiagram x y) (v : space x) (w : space y),
    inner ℂ (map D v) w = inner ℂ v (map ⟨D.1.adjoint, D.2.adjoint⟩ w)

namespace AffineHilbertRep

variable {δ : ℝ}

/-- The spaces of a Hilbert representation are normed groups. -/
instance instNormedAddCommGroup (V : AffineHilbertRep.{u} δ) (x : ShadedObj) :
    NormedAddCommGroup (V.space x) :=
  V.normedAddCommGroup x

/-- The spaces of a Hilbert representation are complex inner product spaces. -/
instance instInnerProductSpace (V : AffineHilbertRep.{u} δ) (x : ShadedObj) :
    InnerProductSpace ℂ (V.space x) :=
  V.innerProductSpace x

/-- The spaces of a Hilbert representation are complete. -/
instance instCompleteSpace (V : AffineHilbertRep.{u} δ) (x : ShadedObj) :
    CompleteSpace (V.space x) :=
  V.completeSpace x

/-- A Hilbert representation of the affine category is irreducible when it is not zero and zero and
the whole are the only families of closed subspaces that all diagrams map into themselves.
Equivalently, it is not zero and its only endomorphisms, the families of bounded operators that
commute with all diagrams, are the scalars
(`FurtherNotions.AffineHilbertRep.isIrreducible_iff_endomorphism`).

See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §2) -/
def IsIrreducible (V : AffineHilbertRep.{u} δ) : Prop :=
  (∃ x, Nontrivial (V.space x)) ∧
    ∀ W : ∀ x, Submodule ℂ (V.space x), (∀ x, IsClosed (W x : Set (V.space x))) →
      (∀ (x y : ShadedObj) (D : ShadedDiagram x y), ∀ v ∈ W x, V.map D v ∈ W y) →
        (∀ x, W x = ⊥) ∨ ∀ x, W x = ⊤

/-- Two Hilbert representations of the affine category are unitarily equivalent when a family of
unitaries between their spaces intertwines the operators of all diagrams.  Equivalently, they are
isomorphic as functors from the affine category to Hilbert spaces and bounded operators
(`FurtherNotions.AffineHilbertRep.unitarilyEquivalent_iff_nonempty_iso`).  Irreducible ones are
unitarily equivalent exactly when they have the same invariant
(`FurtherNotions.AffineHilbertRep.IsIrreducible.unitarilyEquivalent_iff`).

See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §2) -/
def UnitarilyEquivalent (V : AffineHilbertRep.{u} δ) (W : AffineHilbertRep.{v} δ) : Prop :=
  ∃ U : ∀ x, V.space x ≃ₗᵢ[ℂ] W.space x,
    ∀ (x y : ShadedObj) (D : ShadedDiagram x y) (a : V.space x), U y (V.map D a) = W.map D (U x a)

/-- The invariant of a Hilbert representation of the affine category. An irreducible representation
has exactly one, and it determines the representation up to unitary equivalence:
`FurtherNotions.AffineHilbertRep.IsIrreducible.existsUnique_hasInvariant`,
`FurtherNotions.AffineHilbertRep.IsIrreducible.unitarilyEquivalent_iff`. For `rotation k ω`: the spaces
at the circles with fewer than `2k` points are zero, the one at `[k]` is not, and the rotation by
two marked points multiplies it by `ω`. For `loop t`: an empty circle has a nonzero space, `t` is
positive and both double loops act as `t`. For `shading s`: both double loops act as zero, the space
at that empty circle is nonzero and the other one is zero.

See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §3)
Convention: the parameter `t` of `loop t` is the scalar of two concentric loops. -/
def HasInvariant (V : AffineHilbertRep.{u} δ) : Invariant → Prop
  | .rotation k ω => (∀ x : ShadedObj, x.weight < k → Subsingleton (V.space x)) ∧
      Nontrivial (V.space (.marked k)) ∧ ∀ v, V.map (ShadedDiagram.rho k) v = ω • v
  | .loop t => (∃ s, Nontrivial (V.space (.empty s))) ∧ 0 < t ∧
      ∀ s v, V.map (ShadedDiagram.doubleLoop s) v = (t : ℂ) • v
  | .shading s => Nontrivial (V.space (.empty s)) ∧ Subsingleton (V.space (.empty !s)) ∧
      ∀ s' v, V.map (ShadedDiagram.doubleLoop s') v = 0

end AffineHilbertRep

/-- The cell modules `W_{t,z}(n)` of Graham and Lehrer carry a positive semidefinite invariant form
at loop value `δ`: a family of sesquilinear forms, conjugate linear in the first variable, for which
the reflected diagram is adjoint to the diagram and which takes the value `1` on the class of the
radial diagram, the generator.  There is one such form at most (`FurtherNotions.eq_canonicalForm`), the
form of Graham and Lehrer, for which the product of two diagrams `D`, `D'` is the coefficient of
`D* ∘ D'` at the generator: `FurtherNotions.carriesPositiveCellForm_iff_grahamLehrer`.  It is the same
to say that the Hilbert module exists, the quotient of the cell modules by the null vectors:
`FurtherNotions.carriesPositiveCellForm_iff_exists_quotient` and, for `t = 0`,
`FurtherNotions.carriesPositiveCellForm_zero_iff_exists_quotient`.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §2)
See more: standard notion (Jones–Reznikoff, Hilbert space representations of the annular Temperley–Lieb algebra, §3)
Convention: the form is normalised at the generator, so that the zero form does not count; the cell modules are those without shading, which for `t = 2k` and `z ^ 2 = ω` are the modules `V^{k,ω}` of Jones and Reznikoff, and for `t = 0` and `z + z⁻¹ = μ` the modules `V^μ`. -/
def CarriesPositiveCellForm (t : ℕ) (z : ℂˣ) (δ : ℝ) : Prop :=
  ∃ B : ∀ n, CellModule t z n →ₗ⋆[ℂ] CellModule t z n →ₗ[ℂ] ℂ,
    (∀ (n p : ℕ) (a : Diagram n p) (v : CellModule t z n) (w : CellModule t z p),
      B p (CellModule.act δ z a v) w = B n v (CellModule.act δ z a.adjoint w)) ∧
    (∀ n v, 0 ≤ (B n v v).re ∧ (B n v v).im = 0) ∧
    B t (CellModule.value z (Diagram.id t)) (CellModule.value z (Diagram.id t)) = 1

end FurtherNotions
