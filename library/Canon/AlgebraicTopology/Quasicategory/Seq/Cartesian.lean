import Canon.AlgebraicTopology.Quasicategory.Seq

/-!
# Cartesian edges of a functor between simplicial spaces

An edge `α` is Cartesian over a map `F` when, for every object `x`, composing with `α` exhibits the
morphisms into its source as the homotopy pullback of those into its target along those of the base.

## Main definitions

* `CategoryTheory.SimplicialObject.CompSpace`: morphisms from `x` with a chosen composite with `α`.
* `CategoryTheory.SimplicialObject.IsCartesian`: the edge is Cartesian over the map.
-/

universe u

open CategoryTheory Opposite Simplicial SimplexCategory unitInterval

namespace CategoryTheory.SimplicialObject

variable {X Y : SimplicialObject TopCat.{u}}

/-- `P(x, α)`: 2-simplices `σ` with a path `(d₁d₁σ, d₀σ) ⇝ (x, α)`; by Segal,
`Maps(x, d₁α)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1, p. 20.
Catalogue: rt-def-cartesian-morphism. -/
abbrev CompSpace (X : SimplicialObject TopCat.{u}) (x : X _⦋0⦌) (α : X _⦋1⦌) : Type u :=
  ContinuousMap.HomotopyPullback (((X.δ 1).hom.comp (X.δ 1).hom).prodMk (X.δ 0).hom)
    (ContinuousMap.const PUnit.{u + 1} (x, α))

/-- Post-composition with `α`: `σ ↦ d₁σ`, a point of `Maps(x, y)` for `y = d₀α`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1, p. 20.
Catalogue: rt-def-cartesian-morphism. -/
def CompSpace.comp (x : X _⦋0⦌) (α : X _⦋1⦌) (y : X _⦋0⦌) (hy : X.δ 0 α = y) :
    C(X.CompSpace x α, X.maps x y) where
  toFun p :=
    have e0 : p.1.1 0 = (X.δ 1 (X.δ 1 p.1.2.1), X.δ 0 p.1.2.1) := p.2.1
    have e1 : p.1.1 1 = (x, α) := p.2.2
    have hδ : X.δ 0 (X.δ 0 p.1.2.1) = X.δ 0 (X.δ 1 p.1.2.1) :=
      (ConcreteCategory.congr_hom (X.δ_comp_δ (n := 0) (i := 0) (j := 0) le_rfl) p.1.2.1).symm
    ⟨(((ContinuousMap.id _).prodMap (X.δ 0).hom).comp p.1.1, X.δ 1 p.1.2.1, PUnit.unit),
      show ((p.1.1 0).1, X.δ 0 (p.1.1 0).2) = (X.δ 1 (X.δ 1 p.1.2.1), X.δ 0 (X.δ 1 p.1.2.1)) by
        rw [e0]; exact Prod.ext rfl hδ,
      show ((p.1.1 1).1, X.δ 0 (p.1.1 1).2) = (x, y) by rw [e1]; exact Prod.ext rfl hy⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ continuous_const)) _
    · exact (ContinuousMap.continuous_postcomp _).comp
        (continuous_fst.comp continuous_subtype_val)
    · exact (X.δ 1).hom.continuous.comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

/-- The map `P(x, α) → P(F x, F α)` induced by a functor `F`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1, p. 20.
Catalogue: rt-def-cartesian-morphism. -/
def CompSpace.map (F : X ⟶ Y) (x : X _⦋0⦌) (α : X _⦋1⦌) :
    C(X.CompSpace x α, Y.CompSpace (F.app _ x) (F.app _ α)) where
  toFun p :=
    have e0 : p.1.1 0 = (X.δ 1 (X.δ 1 p.1.2.1), X.δ 0 p.1.2.1) := p.2.1
    have e1 : p.1.1 1 = (x, α) := p.2.2
    have n1 : F.app _ (X.δ 1 (X.δ 1 p.1.2.1)) = Y.δ 1 (F.app _ (X.δ 1 p.1.2.1)) :=
      ConcreteCategory.congr_hom (δ_naturality F (n := 0) 1) _
    have n2 : F.app _ (X.δ 1 p.1.2.1) = Y.δ 1 (F.app _ p.1.2.1) :=
      ConcreteCategory.congr_hom (δ_naturality F (n := 1) 1) _
    have n0 : F.app _ (X.δ 0 p.1.2.1) = Y.δ 0 (F.app _ p.1.2.1) :=
      ConcreteCategory.congr_hom (δ_naturality F (n := 1) 0) _
    ⟨(((F.app _).hom.prodMap (F.app _).hom).comp p.1.1, F.app _ p.1.2.1, PUnit.unit),
      show (F.app _ (p.1.1 0).1, F.app _ (p.1.1 0).2) =
          (Y.δ 1 (Y.δ 1 (F.app _ p.1.2.1)), Y.δ 0 (F.app _ p.1.2.1)) by
        rw [e0]; exact Prod.ext (n1.trans (congrArg (Y.δ 1) n2)) n0,
      show (F.app _ (p.1.1 1).1, F.app _ (p.1.1 1).2) = (F.app _ x, F.app _ α) by rw [e1]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ (Continuous.prodMk ?_ continuous_const)) _
    · exact (ContinuousMap.continuous_postcomp _).comp
        (continuous_fst.comp continuous_subtype_val)
    · exact (F.app _).hom.continuous.comp
        (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))

/-- An edge `α` of `X`, from its source `d₁α = X.δ 1 α` to its target `d₀α = X.δ 0 α`,
is *Cartesian over `F : X → Y`* if for every `x` the square with rows
`Maps(x, d₁α) → Maps(x, d₀α)` and `Maps(F x, F d₁α) → Maps(F x, F d₀α)`
(composition with `α`, `F α`, read through `P(x, α) ≃ Maps(x, d₁α)`) and columns `F`
is a homotopy pullback: the comparison map
`P(x, α) → Maps(x, d₀α) ×ʰ_{Maps(F x, F d₀α)} P(F x, F α)` is a weak homotopy
equivalence. (GR write `α : d₀ → d₁`; their `d₀`, `d₁` are `X.δ 1 α`, `X.δ 0 α`
here.)
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.3.1, p. 20.
Catalogue: rt-def-cartesian-morphism. -/
def IsCartesian (F : X ⟶ Y) (α : X _⦋1⦌) : Prop :=
  ∀ x : X _⦋0⦌, DeltaGenerated.weakHomotopyEquivalences
    (TopCat.toDeltaGenerated.map (TopCat.ofHom
      ((ContinuousMap.toHomotopyPullback (mapsMap F x (X.δ 0 α))
        (CompSpace.comp (F.app _ x) (F.app _ α) (F.app _ (X.δ 0 α))
          (ConcreteCategory.congr_hom (δ_naturality F (n := 0) 0) α).symm)).comp
        ⟨fun p => ⟨(CompSpace.comp x α _ rfl p, CompSpace.map F x α p), Subtype.ext (Prod.ext
            (ContinuousMap.ext fun t => Prod.ext rfl
              (ConcreteCategory.congr_hom (δ_naturality F (n := 0) 0) (p.1.1 t).2))
            (Prod.ext (ConcreteCategory.congr_hom (δ_naturality F (n := 1) 1) p.1.2.1) rfl))⟩,
          ((CompSpace.comp x α _ rfl).continuous.prodMk
            (CompSpace.map F x α).continuous).subtype_mk _⟩)))

end CategoryTheory.SimplicialObject
