import Canon.AlgebraicTopology.Quasicategory.Isomorphism
import Canon.AlgebraicTopology.Quasicategory.Morphism
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
/-!
# Isofibrations and correspondences

Isofibrations of categories and of simplicial sets, and correspondences of simplicial sets, which
are inner fibrations over the 1-simplex with given fibres over its ends.
-/

universe u v₁ v₂ u₁ u₂

open CategoryTheory Limits Simplicial

namespace CategoryTheory.Functor

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]

/-- A functor `F : A ⥤ B` is an *isofibration* if every isomorphism `e : F a ≅ b` of `B` lifts to
an isomorphism `e' : a ≅ a'` of `A` that starts at `a`, with `F a' = b` and `F e' = e`.
See more: Groth, A short course on ∞-categories, Perspective 1.33, unnumbered.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.1.17.
See more: Lurie, Kerodon, Definition 4.4.1.1; Riehl, Verity, The 2-category theory of
quasi-categories, arXiv:1306.5144.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.9.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
4.3.8, 6.2.7; Remark 6.2.8(ii); Lurie, Kerodon, Definition 4.4.1.1.
Original citation: Riehl, Categorical Homotopy Theory, Remark 17.7.4.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Recall 2.2.5 and
Definition 3.4.8; Lurie, Kerodon, Definition 4.4.1.1.
Catalogue: ht-def-isofibration-of-categories. -/
def IsIsofibration (F : A ⥤ B) : Prop :=
  ∀ (a : A) (b : B) (e : F.obj a ≅ b),
    ∃ (a' : A) (e' : a ≅ a') (h : F.obj a' = b), F.map e'.hom ≫ eqToHom h = e.hom

end CategoryTheory.Functor

namespace SSet

/-- The *isofibrations* of simplicial sets: the inner fibrations with the right lifting property
against the inclusion of the vertex `x₀` into the free isomorphism `J`.

Between quasi-categories this is `SSet.IsIsofibration`: an inner fibration along which invertible
edges lift.
See more: Groth, A short course on ∞-categories, Perspective 1.33, unnumbered.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition 1.1.17.
See more: Riehl, Verity, ∞-Cosmoi for Lean (blueprint), Definition 1.2.34; Joyal, Tierney,
Quasi-categories vs Segal spaces, arXiv:math/0607820, Definition 1.10.
Original citation: Cisinski, Higher Categories and Homotopical Algebra, Definition 3.3.9.
See more: Ramero, ∞-Categories and Homotopical Algebra (notes, version of April 17, 2024), Definitions
4.3.8, 6.2.7; Remark 6.2.8(ii); Lurie, Kerodon, Definition 4.4.1.1.
Original citation: Riehl, Categorical Homotopy Theory, Remark 17.7.4.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Recall 2.2.5 and
Definition 3.4.8; Lurie, Kerodon, Definition 4.4.1.1.
Catalogue: ht-def-isofibration-of-categories. -/
def isofibrations : MorphismProperty SSet.{u} := fun _ _ p ↦
  innerFibrations p ∧ HasLiftingProperty (const coherentIso.x₀ : Δ[0] ⟶ coherentIso.{u}) p

/-- A *correspondence* (distributor, profunctor, bimodule) from `C` to `D`: an inner fibration
`proj : total ⟶ Δ[1]` with identifications of its fibre over `0` (the pullback of `proj` along the
vertex `0 : Δ[0] ⟶ Δ[1]`) with `C` and of its fibre over `1` with `D`.
INFORMAL CONSEQUENCE: this is the sense in which the fibres of an inner fibration depend
functorially on the base point: an edge `s ⟶ t` of the base gives a correspondence from `X_s`
to `X_t`.
See more: Groth, A short course on ∞-categories, §1.2, unnumbered (p.18-19, after Definition 1.37).
Catalogue: ht-def-correspondence-distributor-profunctor-bimodule. -/
structure Quasicategory.Correspondence (C D : SSet.{u}) where
  /-- The total simplicial set `M`. -/
  total : SSet.{u}
  /-- The projection `M ⟶ Δ[1]`. -/
  proj : total ⟶ Δ[1]
  /-- The projection is an inner fibration. -/
  innerFibration : InnerFibration proj
  /-- The fibre over the vertex `0` is the source `C`. -/
  isoFiberZero : pullback proj (const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) ≅ C
  /-- The fibre over the vertex `1` is the target `D`. -/
  isoFiberOne : pullback proj (const (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) ≅ D

end SSet
