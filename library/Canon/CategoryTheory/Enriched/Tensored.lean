import Mathlib.CategoryTheory.Enriched.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Tensored and cotensored enriched categories

Let `V` be a closed monoidal category and `M` a `V`-category. A tensor of `v : V` and `m : M` is
an object of `M` whose hom-objects into every `n` are the internal homs `[v, M(m, n)]`, by
composition with a given map from `v`; a cotensor of `v` and `n` is the dual notion, for symmetric
`V`. `M` is tensored, or cotensored, when all of these exist.

Convention: `[v, -]` is right adjoint to `v ⊗ -`, and composition of hom-objects is in diagram
order, `M(a, b) ⊗ M(b, c) ⟶ M(a, c)`.

## Main definitions

* `CategoryTheory.EnrichedTensor`, `CategoryTheory.EnrichedCategory.Tensored`
* `CategoryTheory.EnrichedCotensor`, `CategoryTheory.EnrichedCategory.Cotensored`
-/

universe w u u₁

open CategoryTheory MonoidalCategory

namespace CategoryTheory

variable (V : Type u) [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V]
  {M : Type u₁} [EnrichedCategory V M]

section Tensor

/-- The map `M(t, n) ⟶ [v, M(m, n)]` induced by `η : v ⟶ M(m, t)` and composition. -/
def tensorComparison {v : V} {m t : M} (η : v ⟶ (m ⟶[V] t)) (n : M) :
    (t ⟶[V] n) ⟶ (ihom v).obj (m ⟶[V] n) :=
  MonoidalClosed.curry (η ▷ (t ⟶[V] n) ≫ eComp V m t n)

/-- A tensor of `v : V` and `m : M`: an object `obj` with a map `unit : v ⟶ M(m, obj)` inducing,
through composition, an isomorphism `M(obj, n) ≅ [v, M(m, n)]` for every `n`.

Convention: the family of isomorphisms is given by the image `unit` of the identity of `obj`, as the Yoneda lemma allows; it is then natural in `n` because composition is associative.

Original citation: Riehl (2014), Categorical homotopy theory, p.53.
See more: Guillou, May, Enriched model categories and presheaf categories, arXiv:1110.3567, §4.1, (4.5);
Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503v4, Definition 2.3
See more: standard textbooks -/
structure EnrichedTensor (v : V) (m : M) where
  obj : M
  unit : v ⟶ (m ⟶[V] obj)
  isIso_comparison (n : M) : IsIso (tensorComparison V unit n)

variable {V} in
/-- The isomorphism `M(v ⊗ m, n) ≅ [v, M(m, n)]` of a tensor. -/
noncomputable def EnrichedTensor.homIso {v : V} {m : M} (T : EnrichedTensor V v m) (n : M) :
    (T.obj ⟶[V] n) ≅ (ihom v).obj (m ⟶[V] n) :=
  haveI := T.isIso_comparison n
  asIso (tensorComparison V T.unit n)

variable (M) in
/-- The `V`-category `M` is tensored when each `v : V` and `m : M` have a tensor.

Original citation: Riehl (2014), Categorical homotopy theory, p.53.
See more: Guillou, May, Enriched model categories and presheaf categories, arXiv:1110.3567, §4.1, (4.5);
Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503v4, Definition 2.3
See more: standard textbooks -/
class EnrichedCategory.Tensored : Prop where
  nonempty_tensor (v : V) (m : M) : Nonempty (EnrichedTensor V v m)

end Tensor

section Cotensor

variable [SymmetricCategory V]

/-- The map `M(m, p) ⟶ [v, M(m, n)]` induced by `ε : v ⟶ M(p, n)` and composition. -/
def cotensorComparison {v : V} {p n : M} (ε : v ⟶ (p ⟶[V] n)) (m : M) :
    (m ⟶[V] p) ⟶ (ihom v).obj (m ⟶[V] n) :=
  MonoidalClosed.curry ((β_ v (m ⟶[V] p)).hom ≫ (m ⟶[V] p) ◁ ε ≫ eComp V m p n)

/-- A cotensor of `v : V` and `n : M`: an object `obj` with a map `counit : v ⟶ M(obj, n)`
inducing, through composition, an isomorphism `M(m, obj) ≅ [v, M(m, n)]` for every `m`.

Convention: as for tensors, the isomorphisms are given by the image `counit` of the identity of `obj`; `V` is symmetric, the symmetry moving `v` past `M(m, obj)`.

Original citation: Riehl (2014), Categorical homotopy theory, p.53.
See more: Guillou, May, Enriched model categories and presheaf categories, arXiv:1110.3567, §4.1, (4.5);
Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503v4, Definition 2.3
See more: standard textbooks -/
structure EnrichedCotensor (v : V) (n : M) where
  obj : M
  counit : v ⟶ (obj ⟶[V] n)
  isIso_comparison (m : M) : IsIso (cotensorComparison V counit m)

variable {V} in
/-- The isomorphism `M(m, n^v) ≅ [v, M(m, n)]` of a cotensor. -/
noncomputable def EnrichedCotensor.homIso {v : V} {n : M} (P : EnrichedCotensor V v n) (m : M) :
    (m ⟶[V] P.obj) ≅ (ihom v).obj (m ⟶[V] n) :=
  haveI := P.isIso_comparison m
  asIso (cotensorComparison V P.counit m)

variable (M) in
/-- The `V`-category `M` is cotensored when each `v : V` and `n : M` have a cotensor.

Original citation: Riehl (2014), Categorical homotopy theory, p.53.
See more: Guillou, May, Enriched model categories and presheaf categories, arXiv:1110.3567, §4.1, (4.5);
Loregian, This is the (co)end, my only (co)friend, arXiv:1501.02503v4, Definition 2.3
See more: standard textbooks -/
class EnrichedCategory.Cotensored : Prop where
  nonempty_cotensor (v : V) (n : M) : Nonempty (EnrichedCotensor V v n)

variable {V}

/-- `M(v ⊗ m, n) ≅ M(m, n^v)`. -/
noncomputable def EnrichedTensor.homIsoCotensor {v : V} {m n : M} (T : EnrichedTensor V v m)
    (P : EnrichedCotensor V v n) : (T.obj ⟶[V] n) ≅ (m ⟶[V] P.obj) :=
  T.homIso n ≪≫ (P.homIso m).symm

end Cotensor

end CategoryTheory
