import Canon.HigherCat.MonoidalFunAction
import Canon.Lemmas.HigherCat.SingularGroup

/-!
# The action of a structure group on framed field theories

The orthogonal group `O(n)` acts on the framed field theories of dimension `n` by changing the
framings. A topological group `G` with a continuous homomorphism `χ : G → O(n)`, the structure
group of a kind of manifolds, acts on them through `χ`; the cobordism hypothesis for manifolds
with structure group `G` is about the homotopy fixed points of this action.

## Main definitions

* `HigherBord.PBordFrGamma.symmMonoidalFunModObj.compHom n C χ`: the action of `G` on the space
  of framed field theories of dimension `n` with values in `C`, through `χ` and the action
  `HigherBord.PBordFrGamma.symmMonoidalFunModObj` of the orthogonal group.

The helper `HigherCat.extSing.compHom χ Y` is the general construction beneath it: the
restriction along `χ : G →ₜ* H` of an action of the simplicial group of singular simplices of
`H` on a simplicial set `Y` to the simplicial group of singular simplices of `G`.
-/

universe u

open CategoryTheory MonoidalCategory Opposite

namespace HigherCat

variable {G H : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [TopologicalSpace H] [Group H] [IsTopologicalGroup H]

/-- The action of a topological group `G` through a continuous homomorphism `χ : G → H` on a
simplicial set `Y` with an action of `H`, the groups acting by their simplicial groups of
singular simplices on extended simplices: a simplex `g` of `G` acts on a simplex of `Y` of the
same dimension as the simplex `χ ∘ g` of `H` does. -/
abbrev extSing.compHom (χ : G →ₜ* H) (Y : SSet.{u})
    [ModObj (ContinuousMap.yonedaPresheaf extSimplexTop H) Y] :
    ModObj (ContinuousMap.yonedaPresheaf extSimplexTop G) Y :=
  Mod.scalarRestriction (extSing.map (χ : C(G, H))) Y

end HigherCat

namespace HigherBord

open HigherCat

/-- The action of a topological group `G` with a continuous homomorphism `χ : G → O(n)` on the
space of framed field theories of dimension `n` with values in `C`: the group `G` acts through
`χ` and the action `HigherBord.PBordFrGamma.symmMonoidalFunModObj` of the orthogonal group,
which changes the framings. A simplex `g` of `G` acts on a simplex of field theories of the same
dimension as the simplex `χ ∘ g` of orthogonal matrices does.

The framed cobordism hypothesis identifies the space of framed field theories with the space of
fully dualizable objects of `C`, and the action of `O(n)` on the latter is the one on the former
moved along this identification; so this is the action of `G` whose homotopy fixed points the
cobordism hypothesis for manifolds with structure group `G` describes.

See more: freed-cobordism-hypothesis p.28
See more: lurie-classification-tft-cobordism-hypothesis p.44
See more: dsps-dualizable-tensor-categories p.17
Convention: the O(n)-action of Corollary 6.10 comes from the one on Hom(Bord_n^fr, C) by (6.9): an action on the ∞-groupoid (C^fd)~ is a space with an action identified with it (Lurie, Remark 2.4.11), here Hom(Bord_n^fr, C), where G acts; G is any topological group, C any functor from Segal's category. -/
noncomputable abbrev PBordFrGamma.symmMonoidalFunModObj.compHom (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) {G : Type} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (χ : G →ₜ* Matrix.orthogonalGroup (Fin n) ℝ) :
    ModObj (ContinuousMap.yonedaPresheaf extSimplexTop G)
      (symmMonoidalFun (PBordFrGamma n n) C).core :=
  letI : ModObj (ContinuousMap.yonedaPresheaf extSimplexTop (Matrix.orthogonalGroup (Fin n) ℝ))
      (symmMonoidalFun (PBordFrGamma n n) C).core :=
    PBordFrGamma.symmMonoidalFunModObj n C
  extSing.compHom χ (symmMonoidalFun (PBordFrGamma n n) C).core

end HigherBord
