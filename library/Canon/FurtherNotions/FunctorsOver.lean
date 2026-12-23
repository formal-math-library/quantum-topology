/-
Maps over a base that are equivalent objects of the infinity-category of maps over it.
-/
import Canon.AlgebraicTopology.Quasicategory.EdgeEquivalence
import Canon.Export.Higher.LiftSpace
import Canon.Lemmas.ComparisonTheorems.EquivalentOver.RelativeFibre

/-!
# Equivalent objects among the maps over a base

For maps `p : C ⟶ S` and `q : D ⟶ S` of simplicial sets, the maps from `C` to `D` over `S` are the
objects of the simplicial set `Export.liftSpace p q`, here written `Fun_S(C, D)`.  It is the fibre
over `p` of the map `D ^ C ⟶ S ^ C` that composes with `q`, and an `n`-simplex of it is a map
`C ⊗ Δ[n] ⟶ D` over `S`.  For an inner fibration `q` it is an infinity-category.

If the maps are also held fixed on a simplicial set `A` that maps to `C`, they form a fibre of the
map `D ^ C ⟶ D ^ A ×_{S ^ A} S ^ C`.

## Main definitions

* `ComparisonTheorems.EquivalentOver.component h k`: the component at a vertex `k` of `C` of a morphism
  `h` of `Fun_S(C, D)`.
* `ComparisonTheorems.EquivalentOver.AreEquivalentOver i q F G`: the maps `F` and `G` from `C` to `D`
  agree on `A`, lie over the same map to `S`, and are equivalent objects of the infinity-category
  of such maps.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace ComparisonTheorems.EquivalentOver

variable {A C D S : SSet.{u}}

/-- The *component at a vertex `k`* of `C` of a morphism `h` of `Fun_S(C, D)`, where `h` is a map
`C ⊗ Δ[1] ⟶ D` over `S`: the restriction of `h` to `{k} × Δ[1]`, as an edge of the fibre
`D ×_S {p k}` of `q`.

See more: lurie-htt p.119 -/
noncomputable def component {p : C ⟶ S} {q : D ⟶ S} (h : (Export.liftSpace p q) _⦋1⦌)
    (k : C _⦋0⦌) : (SSet.fiber q (p.app _ k)) _⦋1⦌ :=
  SSet.yonedaEquiv (pullback.lift (lift (SSet.const k) (𝟙 Δ[1]) ≫ h.1)
    (SSet.stdSimplex.isTerminalObj₀.from _) (by
      rw [Category.assoc, h.2, lift_fst_assoc, SSet.const_comp, SSet.comp_const]))

/-- The map `D ^ C ⟶ D ^ A ×_{S ^ A} S ^ C` of simplicial sets that restricts along `i : A ⟶ C` and
composes with `q : D ⟶ S`. -/
noncomputable abbrev restrictCompose (i : A ⟶ C) (q : D ⟶ S) :
    (ihom C).obj D ⟶ pullback ((ihom A).map q) ((MonoidalClosed.pre i).app S) :=
  pullback.lift ((MonoidalClosed.pre i).app D) ((ihom C).map q)
    ((MonoidalClosed.pre i).naturality q).symm

/-- Let `i : A ⟶ C` be a map and `q : D ⟶ S` an inner fibration of simplicial sets.  Two maps `F`
and `G` from `C` to `D` are *equivalent over `S` relative to `A`*, or homotopic relative to `A` over
`S`, if they are equivalent objects of one fibre of the map `D ^ C ⟶ D ^ A ×_{S ^ A} S ^ C`.

A vertex `v` of the target is a pair of maps `A ⟶ D` and `C ⟶ S` that form a commutative square with
`i` and `q`.  The fibre over it is an infinity-category, whose objects are the diagonals of this
square.  So `F` and `G` agree on `A` and have the same composite with `q`, and some morphism
`h : F ⟶ G` of the fibre becomes an isomorphism in its homotopy category.  If `A` is empty, the
fibre is `Fun_S(C, D)`.

See more: lurie-htt p.119 -/
def AreEquivalentOver (i : A ⟶ C) (q : D ⟶ S) [SSet.InnerFibration q] (F G : C ⟶ D) : Prop :=
  ∃ (v : (pullback ((ihom A).map q) ((MonoidalClosed.pre i).app S)) _⦋0⦌)
    (x y : (SSet.fiber (restrictCompose i q) v) _⦋0⦌) (h : SSet.Edge x y),
    (pullback.fst (restrictCompose i q) _).app _ x = SSet.diagramVertex F ∧
      (pullback.fst (restrictCompose i q) _).app _ y = SSet.diagramVertex G ∧ h.IsEquivalence

end ComparisonTheorems.EquivalentOver
