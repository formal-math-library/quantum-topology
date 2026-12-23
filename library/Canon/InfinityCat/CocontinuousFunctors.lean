import Canon.InfinityCat.FullSubcomplex
import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations

/-!
# Functors that preserve small colimits

## Main definitions

* `InfinityCat.cocontinuousFunctors C E`: the functors from `C` to `E` that preserve small
  colimits, as a full subcategory of all functors.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace InfinityCat

/-- The infinity-category `Fun^L(C, E)`: the full subcategory of `Fun(C, E)` spanned by the
functors that preserve small colimits.

Original citation: Cisinski (2019), Higher Categories and Homotopical Algebra, p.308.
See more: Lurie, Higher Topos Theory (arXiv version), arXiv:math/0608040, Notation 5.1.5.1; Remark
5.5.3.9 ; lurie-htt p.342 ; lurie-htt p.486; Perrone, Notes on Category Theory, arXiv:1912.10642
Convention: small means w-small; C and E are any simplicial sets of one universe. -/
noncomputable def cocontinuousFunctors (C E : SSet.{u}) : ((ihom C).obj E).Subcomplex :=
  fullSubcomplex _ {g | SSet.PreservesSmallColimits.{w}
    (lift (𝟙 C) (SSet.stdSimplex.isTerminalObj₀.from C) ≫ uncurry (SSet.yonedaEquiv.symm g))}

end InfinityCat
