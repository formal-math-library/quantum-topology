import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory

/-!
# Modules over an associative algebra

The associative operad has one colour, the vertex `⟨1⟩`.  A module over an associative algebra
in `q : C ⟶ N(Assoc^⊗)` is a functor over `q` on the semi-inert arrows out of this colour that
keeps inert edges and restricts, on the null arrows, to the algebra at their targets.

* `SSet.assocModulePairs q` is the simplicial set `Mod^Assoc(C)` of algebras with a module, with
  the forgetful map `SSet.assocModulePairs.forget q` to the algebras.
* `SSet.assocModules q A` is its fibre `Mod^Assoc_A(C)` over the algebra `A`.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial

noncomputable section

namespace SSet

variable {C : SSet.{u}} (q : C ⟶ assNerve.{u})

/-- An algebra in `q`, seen as a functor on the null arrows out of `⟨1⟩`: its value at an arrow is
its value at the target. -/
def assocAlgebrasToNullArrows : (assocAlgebras q : SSet.{u}) ⟶
    (ihom (operadSemiInertArrowsToOne.null assProj (assVertex.{u} 1) : SSet.{u})).obj C :=
  (assocAlgebras q).ι ≫ pullback.fst _ _ ≫
    (pre ((operadSemiInertArrowsToOne.null assProj (assVertex.{u} 1)).ι ≫
      operadSemiInertArrowsToOne.target assProj (assVertex.{u} 1))).app C

/-- The ∞-category `Mod^Assoc(C)` of pairs of an associative algebra object and a module over it:
the fibre product, over the functors on null arrows out of `⟨1⟩`, of the functors on all
semi-inert arrows out of `⟨1⟩` that keep inert edges with the algebras in `q`.

See more: lurie-ha p.390; lurie-ha p.389; entries p.5237
Convention: `q` may be any map to `N(Assoc^⊗)`; a monoidal ∞-category is the source's case, and the construction does not use more. The underlying ∞-category is taken over the colour `⟨1⟩`, the only one. The algebra varies: its fibre over one algebra `A`, the modules over `A`, is `SSet.assocModules`. -/
def assocModulePairs : SSet.{u} :=
  pullback ((operadPremodules assProj (assVertex.{u} 1) q).ι ≫ pullback.fst _ _ ≫
      (pre (operadSemiInertArrowsToOne.null assProj (assVertex.{u} 1)).ι).app C)
    (assocAlgebrasToNullArrows q)

/-- The functor of a pair: a functor on the semi-inert arrows out of `⟨1⟩`. -/
def assocModulePairs.toPremodules :
    assocModulePairs q ⟶ (operadPremodules assProj (assVertex.{u} 1) q : SSet.{u}) :=
  pullback.fst _ _

/-- The forgetful map `Mod^Assoc(C) ⟶ Alg(C)`. -/
def assocModulePairs.forget : assocModulePairs q ⟶ (assocAlgebras q : SSet.{u}) :=
  pullback.snd _ _

/-- The ∞-category `Mod_A(C) = Mod^Assoc_A(C)` of modules over an associative algebra object `A`:
the fibre over `A` of the forgetful map from pairs of an algebra and a module to algebras.

See more: lurie-ha p.459
See more: lurie-ha p.449
Convention: `q` may be any map to `N(Assoc^⊗)`, as for `SSet.assocModulePairs`; the fibre is the strict one. -/
def assocModules (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  fiber (assocModulePairs.forget q) A

/-- The functor on semi-inert arrows of a module over `A`. -/
def assocModules.toPremodules (A : (assocAlgebras q : SSet.{u}) _⦋0⦌) :
    assocModules q A ⟶ (operadPremodules assProj (assVertex.{u} 1) q : SSet.{u}) :=
  pullback.fst _ _ ≫ assocModulePairs.toPremodules q

end SSet
