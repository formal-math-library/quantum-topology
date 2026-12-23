import Canon.HigherCat.HigherMorita
import Canon.HigherCat.MoritaDelta
import Canon.InfinityCat.RelativeTensor

/-!
# The higher Morita category of algebras with `n` compatible multiplications

For an infinity-category with `n ≥ 1` compatible tensor products and good relative tensor
products, the algebras with `n` compatible multiplications, their iterated bimodules and the
maps between these form an `(∞, n + 1)`-category, in which composition is the relative tensor
product; it inherits `m` compatible tensor products when the infinity-category has `n + m` of
them, and it is symmetric monoidal when the tensor products come from a symmetric monoidal
structure.
-/

universe u

open CategoryTheory Simplicial Opposite InfinityCat

namespace HigherCat

/-- Let `n ≥ 1`, let `p : C ⟶ N((Δⁿ)ᵒᵖ)` be an infinity-category with `n` compatible tensor
products, and let `r` be one of its underlying monoidal infinity-categories.  Suppose that `r`
has good relative tensor products: two-sided bar constructions of pairs of bimodules over a
common algebra have colimits, and tensoring with an object on either side preserves them.
Then the uple space of composite algebras of `p` is an `(n + 1)`-uple Segal space, and `p` has
a Morita category `X`: a complete `(n + 1)`-fold Segal space that is a completion of the
`(n + 1)`-fold Segal space underlying it.  Its objects are the algebras with `n` compatible multiplications, its
morphisms in the first `n` directions are iterated bimodules, composed by relative tensor
products, and its morphisms in the last direction are the maps of these.

Moreover, whenever `p` is the restriction to the first `n` tensor products of an
infinity-category `p'` with `n + m` compatible tensor products, the Morita category inherits
the remaining `m` tensor products: there is a `Δᵐ`-monoid `B` in `(n + 1)`-fold Segal spaces,
the value-by-value completion of the `Δᵐ`-object of composite algebras in the powers of `p'`,
with a Dwyer–Kan equivalence from its underlying space, the value at the corolla, to `X`.
Likewise, whenever `p` comes from a symmetric monoidal infinity-category `q`, there is a
symmetric monoidal `(n + 1)`-fold Segal space `B`, the value-by-value completion of the
`Γ`-object of composite algebras in the powers of `q`, with a Dwyer–Kan equivalence from its
underlying space `B⟨1⟩` to `X`.

Catalogue: qt-thm-newst-023

Convention: good relative tensor products are asked of one underlying monoidal infinity-category; the inherited tensor products are a monoid indexed by the m-fold product of the simplex category, or by pointed finite sets in the symmetric case, with underlying space Dwyer–Kan equivalent to the Morita category.
First proved or stated (we believe): Lurie (2009), On the Classification of Topological Field Theories [outline]; Scheimbauer (2014), Factorization Homology as a Fully Extended Topological Field Theory [pointed variant, via factorization algebras]; Haugseng (2017), The Higher Morita Category of E_n-Algebras [full construction]. -/
theorem exists_isMoritaCategory (n : ℕ) (hn : 1 ≤ n) {C : SSet.{u}}
    (p : C ⟶ nerve (DeltaCat.{u} n)ᵒᵖ) [IsDeltaMonoidal n p] (k : Fin n) {D : SSet.{u}}
    (r : D ⟶ nerve (DeltaCat.{u} 1)ᵒᵖ) (hr : IsUnderlyingMonoidal p k r)
    (hg : HasGoodRelativeTensorProducts r) :
    (∀ Y : NUpleSimplicialSpace.{u} (n + 1), IsAlgUple p Y → IsNUpleSegal Y) ∧
    ∃ X : NUpleSimplicialSpace.{u} (n + 1), IsCompleteNFoldSegal X ∧ IsHigherMoritaCategory p X ∧
      (∀ (m : ℕ) (C' : SSet.{u}) (p' : C' ⟶ nerve (DeltaCat.{u} (n + m))ᵒᵖ),
        IsDeltaMonoidal (n + m) p' → IsDeltaRestriction (Fin.castAddEmb m) p' p →
          ∃ (B : (Fin m → SimplexCategory)ᵒᵖ ⥤ NUpleSimplicialSpace.{u} (n + 1))
            (e : B.obj (op fun _ => ⦋1⦌) ⟶ X),
            IsDeltaMonoid B ∧ IsMoritaDelta n m p' B ∧ IsDwyerKanEquivalence e) ∧
      ∀ (V : SSet.{u}) (q : V ⟶ NFin.{u}), InfinityCat.IsSymmetricMonoidal q →
        IsDeltaOfSymmetric q p →
          ∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) (e : B.obj (1 : ℕ) ⟶ X),
            HigherCat.IsSymmetricMonoidal B ∧ IsMoritaGamma q n B ∧ IsDwyerKanEquivalence e :=
  sorry

end HigherCat
