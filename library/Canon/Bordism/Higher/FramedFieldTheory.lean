/-
The actions of the orthogonal group on the framed bordisms and on the framed field theories.
-/
import Canon.HigherCat.MonoidalFunAction
import Canon.Lemmas.HigherCat.MonoidalFunAction

/-!
# The actions of the orthogonal group on framed bordisms and on framed field theories

The orthogonal group `O(n)` acts on the `n`-framed bordisms by rotating the framings
(`HigherBord.PBordFrGamma.mod`).  Therefore it acts on the framed field theories with values in
a symmetric monoidal `(∞, n)`-category `C`, the symmetric monoidal functors from the framed
bordisms to `C`, which form an `n`-uple simplicial space: a group element sends a field theory
`Z` to `Z` composed with a rotation of the framings.

## Main definitions

* `HigherBord.framedActionPair n C`: the action of the simplicial group of `O(n)` on the
  `Γ`-object of `n`-framed bordisms, together with the action on the `n`-uple simplicial space
  of framed field theories with values in `C` that it induces.

The helper `HigherCat.symmMonoidalFun.mod G A B` is the general construction of the second
action: for a `Γ`-object `A` on which a simplicial group `G` acts, the `n`-uple simplicial space
of symmetric monoidal functors from `A` to `B` with the action of `G` on each of its levels.
-/

universe u

open CategoryTheory MonoidalCategory Opposite

namespace HigherCat

/-- The `n`-uple simplicial space of symmetric monoidal functors out of a `Γ`-object on which a
simplicial group `G` acts, with the induced action of `G`.  Here `A` is a functor from Segal's
category `Γ` to `n`-uple simplicial objects in the simplicial sets with an action of `G`, so
that `G` acts on every level of every value and all structure maps are equivariant; forgetting
the actions gives a functor `A₀` from `Γ` to `n`-uple simplicial spaces.  The value at the
multi-index `k` is the level `k` of the `n`-uple simplicial space of symmetric monoidal functors
from `A₀` to `B`, with the action `HigherCat.symmMonoidalFun.modObj`: a simplex `g` of `G` sends
a functor `Z` to `x ↦ Z (g⁻¹ • x)`.  The structure maps are those of the `n`-uple simplicial
space of symmetric monoidal functors, which are equivariant. -/
noncomputable def symmMonoidalFun.mod {n : ℕ} (G : SSet.{u}) [GrpObj G]
    (A : SegalGamma ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G)
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (Fin n → SimplexCategory)ᵒᵖ ⥤ Mod SSet.{u} G :=
  letI : ∀ (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ),
      ModObj G (((A ⋙ (Functor.whiskeringRight _ _ _).obj (Mod.forget G)).obj m).obj k) :=
    fun m k => ((A.obj m).obj k).mod
  letI : ∀ (m : SegalGamma) (k k' : (Fin n → SimplexCategory)ᵒᵖ) (g : k ⟶ k'),
      IsModHom G (((A ⋙ (Functor.whiskeringRight _ _ _).obj (Mod.forget G)).obj m).map g) :=
    fun m _ _ g => ((A.obj m).map g).isModHom
  letI : ∀ (m m' : SegalGamma) (f : m ⟶ m') (k : (Fin n → SimplexCategory)ᵒᵖ),
      IsModHom G (((A ⋙ (Functor.whiskeringRight _ _ _).obj (Mod.forget G)).map f).app k) :=
    fun _ _ f k => ((A.map f).app k).isModHom
  { obj := fun k =>
      { X := (symmMonoidalFun (A ⋙ (Functor.whiskeringRight _ _ _).obj (Mod.forget G)) B).obj k
        mod := symmMonoidalFun.modObj G
          (A ⋙ (Functor.whiskeringRight _ _ _).obj (Mod.forget G)) B k }
    map := fun f =>
      Mod.Hom.mk'
        ((symmMonoidalFun (A ⋙ (Functor.whiskeringRight _ _ _).obj (Mod.forget G)) B).map f)
        (symmMonoidalFun.isModHom_map G
          (A ⋙ (Functor.whiskeringRight _ _ _).obj (Mod.forget G)) B f).smul_hom
    map_id := fun k => Mod.hom_ext _ _
      ((symmMonoidalFun (A ⋙ (Functor.whiskeringRight _ _ _).obj (Mod.forget G)) B).map_id k)
    map_comp := fun f g => Mod.hom_ext _ _
      ((symmMonoidalFun (A ⋙ (Functor.whiskeringRight _ _ _).obj (Mod.forget G)) B).map_comp
        f g) }

end HigherCat

namespace HigherBord

open HigherCat

/-- The actions of the orthogonal group `O(n)` on the `n`-framed bordisms and on the `n`-framed
field theories with values in `C`, a functor from Segal's category `Γ` to `n`-uple simplicial
spaces such as a symmetric monoidal `(∞, n)`-category.  The group enters as the simplicial group
of its singular simplices.

The first component is its action on the `Γ`-object of `n`-framed bordisms of dimension `n`: a
simplex of the group, a family of orthogonal matrices, rotates the framing at every point of
every bordism, at every level.

The second component is the action that the first induces on the `n`-uple simplicial space of
framed field theories, the symmetric monoidal functors from the framed bordisms to `C`: on each
level, a simplex `g` of the group sends a field theory `Z` to `x ↦ Z (g⁻¹ • x)`, the composite
of `Z` with the first action of `g⁻¹`, and the structure maps are equivariant.  At level zero it
is the action `HigherBord.PBordFrGamma.symmMonoidalFunModObj` on the space of framed field
theories.

See more: dsps-dualizable-tensor-categories p.91
See more: dsps-dualizable-tensor-categories p.91
Convention: C may be any functor from Segal's category Γ, the source's being a symmetric monoidal (∞,n)-category; O(n) enters as the simplicial group of its singular simplices; both actions are left actions: g sends a field theory Z to Z precomposed with the rotation by g⁻¹ (with g itself, a right action). -/
noncomputable def framedActionPair (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (SegalGamma ⥤ (Fin n → SimplexCategory)ᵒᵖ ⥤
        Mod SSet.{0}
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))) ×
      ((Fin n → SimplexCategory)ᵒᵖ ⥤
        Mod SSet.{0}
          (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))) :=
  (PBordFrGamma.mod n n,
    symmMonoidalFun.mod
      (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (PBordFrGamma.mod n n) C)

end HigherBord
