import Canon.DouglasReutter.Pentagon
import Canon.DouglasReutter.SimplexLabel

/-!
# The hom-spaces of a labelled pentagon

The five-vertex bracketings of the labels of a 4-simplex give four parallel 1-morphisms.  The
2-morphisms between the first and the last of them are the pentagon hom-spaces.

## Main definitions

* `DouglasReutter.SimplexLabel.pentagonLabels`: the four bracketings.
* `DouglasReutter.SimplexLabel.PentagonSpace`: the spaces `V⁺(ijklm)` and `V⁻(ijklm)`.
-/

namespace DouglasReutter.SimplexLabel

open CategoryTheory Bicategory SemistrictMonoidal

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B} (σ : SimplexLabel M 4)

/-- The *composite labels* of a labelled 4-simplex with vertices `0 < 1 < 2 < 3 < 4`: the four
1-morphisms from `[01] □ [12] □ [23] □ [34]` to `[04]`, listed with the factor that acts first
on the left,

* `[((012)3)4]`: `[012] □ [23] □ [34]`, `[023] □ [34]`, `[034]`;
* `[(0(123))4]`: `[01] □ [123] □ [34]`, `[013] □ [34]`, `[034]`;
* `[0((123)4)]`: `[01] □ [123] □ [34]`, `[01] □ [134]`, `[014]`;
* `[0(1(234))]`: `[01] □ [12] □ [234]`, `[01] □ [124]`, `[014]`,

where the product of a 1-morphism with an object is the semistrict one and the source is
bracketed as `([01] □ ([12] □ [23])) □ [34]`.

Convention: the part defined here is the four composites (1) to (4) only; the hom-spaces V± are a separate notion, the 2-morphisms between the first and the last of these composites.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.88 -/
def pentagonLabels : Fin 4 →
    (M.tensorObj (M.tensorObj (σ.obj 0 1 (by decide)).1
        (M.tensorObj (σ.obj 1 2 (by decide)).1 (σ.obj 2 3 (by decide)).1))
        (σ.obj 3 4 (by decide)).1 ⟶ (σ.obj 0 4 (by decide)).1) :=
  ![pentagonSource M (σ.hom 0 1 2 (by decide) (by decide)).1
      (σ.hom 0 2 3 (by decide) (by decide)).1 (σ.hom 0 3 4 (by decide) (by decide)).1,
    (M.tensorRight (σ.obj 3 4 (by decide)).1).obj
        (assocRight M (σ.hom 1 2 3 (by decide) (by decide)).1
          (σ.hom 0 1 3 (by decide) (by decide)).1) ≫
      (σ.hom 0 3 4 (by decide) (by decide)).1,
    eqToHom (pentagon_assoc M _ _ _ _) ≫
      (M.tensorLeft (σ.obj 0 1 (by decide)).1).obj
        (assocLeft M (σ.hom 1 2 3 (by decide) (by decide)).1
          (σ.hom 1 3 4 (by decide) (by decide)).1) ≫
      (σ.hom 0 1 4 (by decide) (by decide)).1,
    eqToHom (pentagon_assoc M _ _ _ _) ≫
      (M.tensorLeft (σ.obj 0 1 (by decide)).1).obj
        (assocRight M (σ.hom 2 3 4 (by decide) (by decide)).1
          (σ.hom 1 2 4 (by decide) (by decide)).1) ≫
      (σ.hom 0 1 4 (by decide) (by decide)).1]

/-- The *pentagon hom-spaces* of a labelled 4-simplex, as the space of a sign `s`: for
`s = true` the space `V⁺(01234)` of 2-morphisms from `[((012)3)4]` to `[0(1(234))]`, and for
`s = false` the space `V⁻(01234)` of 2-morphisms in the other direction.  When the categories of
1-morphisms are linear over a field these are vector spaces.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.88 -/
abbrev PentagonSpace (s : Bool) : Type w :=
  cond s (σ.pentagonLabels 0) (σ.pentagonLabels 3) ⟶
    cond s (σ.pentagonLabels 3) (σ.pentagonLabels 0)

end DouglasReutter.SimplexLabel
