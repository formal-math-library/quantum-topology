/-
Factorization homology of manifolds with a structure on their basics: statements.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.InfinityCat.Adjunction
import Canon.InfinityCat.SiftedComplete
import Canon.InfinityCat.TensorPresentable

/-!
# Factorization homology of stratified spaces: statements

For a category of basics `B` and a symmetric monoidal `∞`-category `V`, presented by a map
`q : V ⟶ N(Fin_*)`, the statements are the theorems of Ayala, Francis and Tanaka.  The first two
are about all singular manifolds with a `B`-structure (the property `⊤`), the third about those that
are second countable (the default).

* `BManifold.exists_symmetricMonoidal_leftKanExtension`: factorization homology exists and is a
  symmetric monoidal left Kan extension;
* `BManifold.exists_excisive_factorizationHomology`: it satisfies ⊗-excision;
* `BManifold.adjointEquivalence_algDisk_homologyTheory`: it identifies disk algebras with
  homology theories.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Opposite Simplicial SSet Topology InfinityCat

namespace BManifold

variable (B : CategoryOfBasics) {V : SSet.{1}} (q : V ⟶ NFin.{1}) [IsSymmetricMonoidal q]

/-- **Stratified factorization homology is a symmetric monoidal left Kan extension.**  Disjoint
union makes `Mfld(B)`, the `∞`-category of all singular manifolds with a `B`-structure, and
`Disk(B)` symmetric monoidal `∞`-categories and the inclusion of disks a symmetric monoidal
functor.  Let `V` be ⊗-presentable and `A` a `Disk(B)`-algebra in `V`.
Then `∫_M A`, the colimit of `A` over the disks over `M`, exists for every `B`-manifold `M`, and
there is a symmetric monoidal functor `F` on `B`-manifolds, so one that sends disjoint unions to
tensor products and the empty manifold to the unit, with the following properties: `F` is the
left Kan extension of its restriction to disks, `F(M)` is `∫_M A` for every `M`, and the
restriction of `F` to disks is equivalent to `A` as a symmetric monoidal functor.

Catalogue: qt-thm-w-stratified-factorization-homology-is-a-symmetric
Convention: B is any category of basics, with no bound on dimension (basics of dimension at most n are the case of B over those basics); small means small in the lower universe, and ⊗-presentable is relative to some cardinal.
First proved or stated (we believe): Ayala, Francis, Tanaka (2012), Structured singular manifolds and factorization homology; Ayala, Francis, Tanaka (2017), Factorization homology of stratified spaces. -/
theorem exists_symmetricMonoidal_leftKanExtension (κ : Cardinal.{0})
    (hV : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ ⟨V, q, inferInstance⟩) :
    IsSymmetricMonoidal (mfldTensor.proj B ⊤) ∧
      IsSymmetricMonoidal (Disk.inclusion B ⊤).left.hom ∧
      IsSymMonFunctor (Disk.inclusion B ⊤).left.hom (mfldTensor.proj B ⊤)
        (Disk.inclusion B ⊤).hom.left ∧
      ∀ A : (AlgDisk B q ⊤).obj _⦋0⦌,
        (∀ M, ∃ x, IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
        ∃ F : mfldTensor B ⊤ ⟶ V,
          IsSymMonFunctor (mfldTensor.proj B ⊤) q F ∧
          IsLeftKanExtendedFromDisks B q F ∧
          (∀ M, ∃ x : (underlying q : SSet.{1}) _⦋0⦌,
            x.1 = F.app _ M.1 ∧ IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
          RestrictsTo q F A :=
  sorry

/-- **⊗-excision for factorization homology of `B`-manifolds.**  Let `V` be ⊗-sifted cocomplete
and `A` a `Disk(B)`-algebra in `V`.  Then `M ↦ ∫_M A` underlies a symmetric monoidal functor
that restricts to `A` on disks and satisfies ⊗-excision: for every collar-gluing of a
`B`-manifold `M` the canonical map to `∫_M A` from the relative tensor product of the values on
the two pieces over the value on the collar is an equivalence.

Catalogue: qt-thm-w-excision-for-factorization-homology-of-stratifie
Convention: collar-gluings as in `BManifold.IsCollarGluing`: over the open interval M is the product of the line with a singular manifold M₀, without refining M, so that the collar is M₀ × ℝ as a B-manifold; weakly constructible maps without such an M₀ are not included.
First proved or stated (we believe): Ayala, Francis, Tanaka (2012), Structured singular manifolds and factorization homology; Ayala, Francis, Tanaka (2017), Factorization homology of stratified spaces. -/
theorem exists_excisive_factorizationHomology (hV : IsSiftedComplete q) :
    IsSymmetricMonoidal (mfldTensor.proj B ⊤) ∧
    ∀ A : (AlgDisk B q ⊤).obj _⦋0⦌,
      ∃ F : mfldTensor B ⊤ ⟶ V,
        IsLeftKanExtendedFromDisks B q F ∧
        (∀ M, ∃ x : (underlying q : SSet.{1}) _⦋0⦌,
          x.1 = F.app _ M.1 ∧ IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
        RestrictsTo q F A ∧
        IsExcisive B q F :=
  sorry

/-- **Factorization homology is characterised by ⊗-excision.**  Let `V` be ⊗-presentable.  Then
`∫_M A` exists for every `Disk(B)`-algebra `A` and every `B`-manifold `M`, and there are a
functor `int` from `Disk(B)`-algebras to homology theories for `B`-manifolds, whose value at `A`
has the value `∫_M A` at every `M` and is the left Kan extension of its restriction to disks,
and a functor `res`, which restricts along the inclusion of disks, with an adjoint equivalence
between them.

Catalogue: qt-thm-w-factorization-homology-of-stratified-spaces-is-c
Convention: homology theories are asked to be continuous on sequential unions besides being ⊗-excisive, without which the equivalence fails for manifolds that are not finitary; small means small in the lower universe.
First proved or stated (we believe): Ayala, Francis, Tanaka (2012), Structured singular manifolds and factorization homology; Ayala, Francis, Tanaka (2017), Factorization homology of stratified spaces. -/
theorem adjointEquivalence_algDisk_homologyTheory (κ : Cardinal.{0})
    (hV : SymmetricMonoidalInfinityCategory.IsTensorPresentable κ ⟨V, q, inferInstance⟩) :
    IsSymmetricMonoidal (mfldTensor.proj B) ∧
    ∃ (int : AlgDisk B q ⟶ HomologyTheory B q) (res : HomologyTheory B q ⟶ AlgDisk B q)
      (adj : InfinityCat.Adjunction int res),
      (∀ (A : (AlgDisk B q).obj _⦋0⦌) (F : mfldTensor B ⟶ V),
        F = HomologyTheory.toHom q (int.hom.app _ A) →
        IsLeftKanExtendedFromDisks B q F ∧
          ∀ M, ∃ x : (underlying q : SSet.{1}) _⦋0⦌, x.1 = F.app _ M.1 ∧
            IsDiskColimit M q (AlgDisk.toHom q A) x) ∧
      IsDiskRestriction q res ∧ adj.IsAdjointEquivalence :=
  sorry

end BManifold
