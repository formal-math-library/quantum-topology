import Canon.AlgebraicTopology.Quasicategory.Calculus.ExcisivePresheaf

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

namespace SSet

section

universe w

/-- The presheaf ∞-category `P(C)` with its Yoneda embedding `j : C ⟶ P(C)`, as the free
cocompletion of `C`: a cocomplete quasi-category such that every `f : C ⟶ D` into a cocomplete
quasi-category extends along `j` to a colimit-preserving functor, uniquely up to equivalence.
`C` is small (levels `w`-small) and `C`, `P(C)` and every `D` lie in `SSet.{w + 1}`, so that the
`w`-small colimits of `D` do not force `D` to be a preorder.
`P` is a model given by its universal property, not `Fun(Cᵒᵖ, S)` itself: the source's
`Fun(Cᵒᵖ, S)` is one such model by HTT Theorem 5.1.5.6, which is not proved here.
`C` is any simplicial set in `SSet.{w + 1}` (levels in `Type (w + 1)`; `w`-smallness of the levels
is the field `small_obj`, not a binder); the source's `C` is a small ∞-category.
`[C.Quasicategory]` is not assumed: users that need it carry it.
See more: Lurie, Higher Algebra, Notation 6.1.5.5.
Catalogue: ht-not-pc-c-compact-presheaves-and-the-yoneda-embedding-j-c-p-c. -/
structure PresheafCategory (C : SSet.{w + 1}) where
  /-- `C` is small: its levels are `w`-small. -/
  small_obj : ∀ n, Small.{w} (C.obj n)
  /-- The ∞-category `P(C)`. -/
  obj : SSet.{w + 1}
  isQuasicategory : obj.Quasicategory
  isCocomplete : IsCocomplete.{w} obj
  /-- The Yoneda embedding `j`. -/
  yoneda : C ⟶ obj
  extend (D : SSet.{w + 1}) [D.Quasicategory] (_ : IsCocomplete.{w} D) (f : C ⟶ D) :
    ∃ (F : obj ⟶ D) (e : ((ihom C).obj D) _⦋1⦌), PreservesSmallColimits.{w} F ∧
      IsEquivalenceEdge e ∧ ((ihom C).obj D).δ 1 e = diagramVertex (yoneda ≫ F) ∧
        ((ihom C).obj D).δ 0 e = diagramVertex f
  extend_unique (D : SSet.{w + 1}) [D.Quasicategory] (_ : IsCocomplete.{w} D) (F F' : obj ⟶ D)
    (_ : PreservesSmallColimits.{w} F) (_ : PreservesSmallColimits.{w} F')
    (e : ((ihom C).obj D) _⦋1⦌) : IsEquivalenceEdge e →
      ((ihom C).obj D).δ 1 e = diagramVertex (yoneda ≫ F) →
      ((ihom C).obj D).δ 0 e = diagramVertex (yoneda ≫ F') →
      ∃ e' : ((ihom obj).obj D) _⦋1⦌, IsEquivalenceEdge e' ∧
        ((ihom obj).obj D).δ 1 e' = diagramVertex F ∧ ((ihom obj).obj D).δ 0 e' = diagramVertex F'

end

/-- `P_c(C)`: the full subcategory of `P(C)` spanned by the compact objects.
Compactness is the comma-space form `SSet.IsCardinalCompact ℵ₀`: for a colimit cocone of a small
filtered diagram, with legs `q`, the fibre over `{0} × K` of the left fibration `x ↓ q` includes by
a weak equivalence: HTT Definition 5.3.4.5 read through total spaces of left fibrations.
Not claimed: that this form agrees with HTT 5.3.4.5, that `P_c(C)` is invariant under equivalence
of models, that it is essentially small, that `P(C) ≃ Ind(P_c(C))`, that `j` lands in it.
See more: Lurie, Higher Algebra, Notation 6.1.5.5.
Catalogue: ht-not-pc-c-compact-presheaves-and-the-yoneda-embedding-j-c-p-c. -/
def PresheafCategory.compact.{w} {C : SSet.{w + 1}} (P : PresheafCategory.{w} C) :
    P.obj.Subcomplex :=
  fullSubcomplex P.obj (IsCardinalCompact.{w} Cardinal.aleph0)

/-- `P_{≤n}(C)`: the full subcategory of `P(C)` spanned by the coproducts `∐_{i < m} j(X_i)`,
`m ≤ n`: apexes of colimit cocones under discrete diagrams of `m` representables.
See more: Lurie, Higher Algebra, Notation 6.1.5.5.
Catalogue: ht-not-p-n-c-presheaves-that-are-coproducts-of-at-most-n-representa. -/
noncomputable def PresheafCategory.boundedCoproducts.{w} {C : SSet.{w + 1}}
    (P : PresheafCategory.{w} C) (n : ℕ) : P.obj.Subcomplex :=
  boundedCoproductsAlong P.yoneda n

end SSet
