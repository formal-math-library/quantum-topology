import Canon.HigherCat.Adjoints
import Canon.HigherCat.KTuplyMonoidal

/-!
# Duals in E_k-monoidal higher categories

An `E_k`-monoidal `(∞, n)`-category is an `(∞, n)`-category `C` with `k` compatible monoidal
products. Its `k`-fold delooping `B^k C` is an `(∞, n + k)`-category with a single object, a single
1-morphism, and so on up to a single `(k - 1)`-morphism; its `k`-morphisms are the objects of `C`,
composed in each of the `k` collapsed directions by the monoidal product, and its higher
morphisms are the morphisms of `C`. A dual of an object of `C` is an adjoint of it among the
`k`-morphisms of `B^k C`.

## Main definitions

* `HigherCat.HasEkDuals S`: the `E_k`-monoidal `(∞, n)`-category with the monoidal structure
  `S` has duals: every `k`-morphism of its delooping has a left and a right adjoint.
-/

universe u

namespace HigherCat

variable {n k : ℕ}

/-- An `E_k`-monoidal `(∞, n)`-category has duals when every `k`-morphism of its `k`-fold
delooping has both a left adjoint and a right adjoint. The `(∞, n)`-category is the n-uple
simplicial space `C` and `S` is its `E_k`-monoidal structure: the delooping `B^k C`, an
`(∞, n + k)`-category in which the `j`-morphisms form a weakly contractible space for each
`j < k`, together with an identification of `C` with the levels `(1, …, 1, a_1, …, a_n)` of
the delooping. So the `k`-morphisms of the delooping are the objects of `C`, and the condition
says that every object of `C` has a left dual and a right dual for the monoidal product. An
adjunction between `k`-morphisms consists of a unit and a counit, `(k + 1)`-morphisms taken up
to paths in their space, that satisfy the two triangle identities; for `n = 0`, when `C` is an
`∞`-groupoid, the `(k + 1)`-morphisms are the paths themselves. Nothing is asked of the
morphisms of `C`, which are the `j`-morphisms of the delooping with `j > k`.

See more: ayala-francis-cobordism-hypothesis p.24
See more: ayala-francis-cobordism-hypothesis p.24
Convention: the `E_k`-monoidal `(∞, n)`-category is `C` with `S : KTuplyMonoidalStructure k C`, which gives the algebra over the little k-disks by its k-fold delooping `S.delooping`, the source's `B^k C`; default for `k = 0`, outside the source's range `k > 0`: true; adjoints are those of `AdmitsAdjoints`. -/
def HasEkDuals {C : NUpleSimplicialSpace.{u} n} (S : KTuplyMonoidalStructure k C) : Prop :=
  AdmitsAdjoints k S.delooping

end HigherCat
