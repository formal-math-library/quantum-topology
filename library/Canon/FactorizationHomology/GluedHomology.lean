/-
Disk algebras, homology theories and factorization homology for finitary topological manifolds.
-/
import Canon.FactorizationHomology.Excision
import Canon.FactorizationHomology.GluedManifold
import Canon.FactorizationHomology.SurfaceHomology
import Canon.Lemmas.InfinityCat.OperadicNerveSingle
import Canon.Lemmas.InfinityCat.SymmetricMonoidal
import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory

/-!
# Homology theories for manifolds glued from disks

Let `Mfld_n` be the symmetric monoidal ∞-category of finitary topological `n`-manifolds, the
manifolds glued from disks, and `Disk_n` its full subcategory of finite disjoint unions of copies
of `ℝ^n`.  For a symmetric monoidal ∞-category `V`, presented by a map `q : V ⟶ N(Fin_*)`, this
file defines the two ∞-categories that the theorem of Ayala and Francis compares, and what its two
functors are.

## Main definitions

* `FurtherTheory.GluedAlgDisk n q`: the ∞-category of `n`-disk algebras in `V`, the symmetric
  monoidal functors from `Disk_n` to `V`.
* `FurtherTheory.IsGluedExcisive n q F`: the map `F` from `Mfld_n` to `V` is a symmetric monoidal
  functor that satisfies ⊗-excision.
* `FurtherTheory.GluedHomologyTheory n q`: the ∞-category of these functors, the homology theories
  for finitary `n`-manifolds with values in `V`; `FurtherTheory.GluedHomologyTheory.toHom n q F` is
  the functor that a homology theory `F` is.
* `FurtherTheory.IsGluedFactorizationHomology n q A F`: the functor `F` on finitary `n`-manifolds
  is the factorization homology `M ↦ ∫_M A` with coefficients in the disk algebra `A`.
* `FurtherTheory.IsGluedDiskRestriction n q ev`: the functor `ev` from homology theories to disk
  algebras is restriction to disks.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat FactorizationHomology

noncomputable section

namespace FurtherTheory

/-! ### Manifolds and embeddings in the ∞-category of finitary manifolds -/

/-- The map from the nerve of the ordinary category of finitary manifolds and embeddings to the
underlying ∞-category of `Mfld_n`: it sends a manifold to the family with this one member, an
embedding to its edge, and a chain of composable embeddings to the simplex whose homotopies are
constant. -/
def GluedMfldOp.ofNerve (n : ℕ) :
    nerve (GluedMfld.{u} n) ⟶ (underlying (GluedMfldOp.{u} n).2 : SSet.{u + 1}) :=
  OperadicNerve.ofNerveUnderlying GluedMfld.injective_forget_map

/-- The object of the underlying ∞-category of `Mfld_n` that a finitary manifold is. -/
def GluedMfldOp.pt {n : ℕ} (M : GluedMfld.{u} n) :
    (underlying (GluedMfldOp.{u} n).2 : SSet.{u + 1}) _⦋0⦌ :=
  (GluedMfldOp.ofNerve n).app _ (nerveEquiv.symm M)

/-! ### Excision -/

section Excision

variable (n : ℕ) {M : GluedMfld.{u} n} (f : C(M, ℝ))

/-- The disc-like open subsets of `[-1, 1]`, finite disjoint unions of intervals `[-1, a)`,
`(a, b)` and `(b, 1]`, whose preimage under the real function `f` on the manifold `M` is a
finitary manifold of dimension `n`; the type is lifted to the universe of the type of all such
manifolds. -/
def IsGluedExcisive.DiscLikeIndex : Type (u + 1) :=
  ULift.{u + 1} {U : Set ℝ // IsExcisive.IsDiscLike U ∧ IsGluedManifold n (f ⁻¹' U)}

/-- The disc-like open sets with finitary preimage form a category: the partial order by
inclusion, with one morphism from `U` to `U'` when `U ⊆ U'` and none otherwise. -/
instance IsGluedExcisive.DiscLikeIndex.instCategory :
    Category.{u} (IsGluedExcisive.DiscLikeIndex n f) where
  Hom X Y := ULift.{u} (PLift (X.down.1 ⊆ Y.down.1))
  id _ := ⟨⟨subset_rfl⟩⟩
  comp a b := ⟨⟨a.down.down.trans b.down.down⟩⟩

/-- The diagram of finitary manifolds `U ↦ f ⁻¹' U`, indexed by the disc-like open subsets `U`
of `[-1, 1]` with finitary preimage: an inclusion `U ⊆ U'` is sent to the inclusion of
`f ⁻¹' U` in `f ⁻¹' U'`, which is an embedding. -/
def IsGluedExcisive.preimageFunctor : IsGluedExcisive.DiscLikeIndex n f ⥤ GluedMfld.{u} n where
  obj X := ⟨TopCat.of (f ⁻¹' X.down.1), X.down.2.2⟩
  map a := ⟨⟨Set.inclusion (Set.preimage_mono a.down.down), by fun_prop⟩,
    Topology.IsEmbedding.inclusion (Set.preimage_mono a.down.down)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The cocone under the diagram `U ↦ f ⁻¹' U` with vertex `M`: its legs are the inclusions of
the open subsets `f ⁻¹' U` in `M`. -/
def IsGluedExcisive.preimageCocone :
    CategoryTheory.Limits.Cocone (IsGluedExcisive.preimageFunctor n f) where
  pt := M
  ι :=
    { app := fun _ => ⟨⟨Subtype.val, continuous_subtype_val⟩, Topology.IsEmbedding.subtypeVal⟩
      naturality := fun _ _ _ => rfl }

end Excision

variable (n : ℕ) {V : SSet.{u + 1}} (q : V ⟶ NFin.{u + 1})

/-- The map `F` from the symmetric monoidal ∞-category `Mfld_n` of finitary `n`-manifolds to the
symmetric monoidal ∞-category `V`, presented by `q : V ⟶ N(Fin_*)`, is a symmetric monoidal
functor that *satisfies ⊗-excision*.  By `FurtherTheory.isGluedExcisive_iff_isExcisionMorphism` this
is excision as Ayala and Francis define it, with the two-sided bar construction of the modules
`F(M')` and `F(M'')` over the algebra `F(M₀ × ℝ)` as the relative tensor product.

Convention: unframed manifolds, B = BTop(n), and finitary ones, glued from disks; the relative tensor product is the colimit of F(f⁻¹ U) over the ordinary category of disc-like open subsets U of [-1, 1], not its localisation; any V; F symmetric monoidal is part of the property. 

Let `f : M → [-1, 1]` be a collar-gluing of a finitary `n`-manifold `M` whose two pieces
`M' = f ⁻¹' [-1, 1)` and `M'' = f ⁻¹' (-1, 1]` are finitary, and so is the product `M₀ × ℝ` of the
level set `M₀ = f ⁻¹' {0}` with the line, which is homeomorphic to the collar `f ⁻¹' (-1, 1)`.
Excision asks that the canonical morphism from the relative tensor product
`F(M') ⊗_{F(M₀ × ℝ)} F(M'')` to `F(M)` is an equivalence.

The relative tensor product is formed over the interval, as the colimit of the values of `F` on
the preimages `f ⁻¹' U` of the disc-like open subsets `U` of `[-1, 1]`, the finite disjoint unions
of intervals `[-1, a)`, `(a, b)` and `(b, 1]`.  The colimit over the ∞-category of little intervals,
the localization of this ordered set at the isotopy equivalences, is the same
(`FurtherNotions.GluedExcision.isColimitCocone_iff_of_isLocalizationAt`).  The preimage of such a `U` is
a disjoint union of copies of `M'`, of `M''` and of the collar, so that the value of `F` on it is a
tensor product of copies of `F(M')`, `F(M'')` and `F(M₀ × ℝ)`.  The inclusions of the `f ⁻¹' U` in
one another and in `M` form a cocone with vertex `M`, and the condition is that its image under `F`
factors through the underlying ∞-category of `V` as a colimit cocone there.

See more: ayala-francis-factorization-homology p.18 ; ayala-francis-factorization-homology p.3 -/
def IsGluedExcisive [IsSymmetricMonoidal q] (F : (GluedMfldOp.{u} n).1 ⟶ V) : Prop :=
  IsSymMonFunctor (GluedMfldOp.{u} n).2 q F ∧
    ∀ (M : GluedMfld.{u} n) (f : C(M, ℝ)), IsCollarGluing n f →
      IsGluedManifold n (f ⁻¹' Set.Ico (-1 : ℝ) 1) →
      IsGluedManifold n (f ⁻¹' Set.Ioc (-1 : ℝ) 1) →
      IsGluedManifold n ((f ⁻¹' {(0 : ℝ)}) × ℝ) →
      ∃ (h : nerve (IsGluedExcisive.DiscLikeIndex n f) ⊗ Δ[1] ⟶ (underlying q : SSet.{u + 1}))
        (x : (underlying q : SSet.{u + 1}) _⦋0⦌),
        h ≫ (underlying q).ι = nerveCocone (IsGluedExcisive.preimageCocone n f) ≫
          GluedMfldOp.ofNerve n ≫ (underlying (GluedMfldOp n).2).ι ≫ F ∧
          IsColimitCocone h x

/-- The ∞-category `H(Mfld_n, V)` of *homology theories* for finitary `n`-manifolds with values in
the symmetric monoidal ∞-category `V`, presented by `q : V ⟶ N(Fin_*)`: the full simplicial subset
of the simplicial set of symmetric monoidal functors from `Mfld_n` to `V` spanned by the functors
that satisfy ⊗-excision.  By
`FurtherTheory.GluedHomologyTheory.exists_toHom_eq_iff_isExcisionMorphism` these are the homology
theories as Ayala and Francis define them: for every collar-gluing the canonical morphism from the
two-sided bar construction is an equivalence.

See more: ayala-francis-factorization-homology p.18 -/
def GluedHomologyTheory [IsSymmetricMonoidal q] : SSet.QCat.{u + 1} :=
  ⟨(fullSubcomplex (FunTensor (GluedMfldOp.{u} n).2 q : SSet.{u + 1})
      {F | IsGluedExcisive n q ((homVertexEquiv (GluedMfldOp.{u} n).1 V).symm F.1)} :
        SSet.{u + 1}), inferInstance⟩

/-- The symmetric monoidal functor from `Mfld_n` to `V` that a homology theory is.  The functors
that arise in this way are exactly the symmetric monoidal ones for which the morphism from the
two-sided bar construction of every collar-gluing is an equivalence
(`FurtherTheory.GluedHomologyTheory.exists_toHom_eq_iff_isExcisionMorphism`).  The objects of the
∞-category of homology theories are vertices of the simplicial set of all maps from `Mfld_n` to `V`,
whose `m`-simplices are the maps from `Mfld_n × Δ^m` to `V`; the functor of such a vertex is the map
of simplicial sets from `Mfld_n` to `V` that corresponds to it.

See more: standard textbooks -/
def GluedHomologyTheory.toHom [IsSymmetricMonoidal q]
    (F : (GluedHomologyTheory n q).obj _⦋0⦌) : (GluedMfldOp.{u} n).1 ⟶ V :=
  (homVertexEquiv _ V).symm F.1.1

/-! ### Disk algebras and factorization homology -/

/-- The ∞-category `AlgDisk_n(V)` of `n`-*disk algebras* in the symmetric monoidal ∞-category `V`,
presented by `q : V ⟶ N(Fin_*)`: the simplicial set of symmetric monoidal functors to `V` from the
∞-category `Disk_n` of finite disjoint unions of copies of `ℝ^n`, a full subcategory of `Mfld_n`.
Its objects are exactly these functors (`FurtherTheory.GluedAlgDisk.existsUnique_toHom_eq_iff`).
The disks among the manifolds with finite good covers give the same disk algebras
(`FurtherTheory.GluedAlgDisk.exists_iso_algDisk`).

See more: ayala-francis-factorization-homology p.14 ; ayala-francis-factorization-homology p.3
Convention: unframed disks, B = BTop(n) in Definition 3.1, as for the n-disk algebras of Theorem 1.2. -/
def GluedAlgDisk [IsSymmetricMonoidal q] : SSet.QCat.{u + 1} :=
  ⟨(FunTensor ((GluedDiskOp.{u} n).ι ≫ (GluedMfldOp n).2) q : SSet.{u + 1}), inferInstance⟩

/-- The functor underlying a disk algebra, a map from `Disk_n` to `V`. -/
def GluedAlgDisk.toHom [IsSymmetricMonoidal q] (A : (GluedAlgDisk n q).obj _⦋0⦌) :
    (GluedDiskOp.{u} n : SSet.{u + 1}) ⟶ V :=
  (homVertexEquiv _ V).symm A.1

/-- The functor `F` on finitary `n`-manifolds *is the factorization homology* `M ↦ ∫_M A` with
coefficients in the `n`-disk algebra `A`: a symmetric monoidal functor from `Mfld_n` to `V` that is
a left Kan extension of `A` along the inclusion of disks in manifolds. For every manifold `M` the
objects equivalent to `F(M)` are those that Ayala and Francis define as `∫_M A`, the colimits of `A`
over the disks in `M` (`Checks.isFactorizationHomologyOf_iff`). Where `V` has the sifted colimits of
their theorem, all of these arise in this way (`Checks.isFactorizationHomologyOf_iff_exists`), and
two such functors for one `A` are equivalent (`Checks.GluedUnique.areNaturallyEquivalentOver`).

In detail, `F` is `A` on the disks, and for every finitary `n`-manifold `M` the value `F(M) = ∫_M A`
is a colimit, in the underlying ∞-category of `V`, of the diagram `Disk_{n/M} → Disk_n → V` that
sends an embedding in `M` of a disjoint union `D` of copies of `ℝ^n` to `A(D)`, through the
morphisms `A(D) → F(M)` that `F` assigns to these embeddings.

See more: ayala-francis-factorization-homology p.14 ; lurie-htt p.289 ; lurie-htt p.290
Convention: unframed finitary manifolds, glued from disks; F symmetric monoidal is part of the property; the Kan extension is along a full subcategory, so F extends A on the nose; unique up to equivalence only, so a relation between A and F; disks over M in the fat slice, cones being maps out of a cylinder. -/
def IsGluedFactorizationHomology [IsSymmetricMonoidal q] (A : (GluedAlgDisk n q).obj _⦋0⦌)
    (F : (GluedMfldOp.{u} n).1 ⟶ V) : Prop :=
  (IsSymMonFunctor (GluedMfldOp.{u} n).2 q F ∧
      (GluedDiskOp.{u} n).ι ≫ F = GluedAlgDisk.toHom n q A) ∧
    ∀ M : GluedMfld.{u} n,
      IsLeftKanExtendedAt q (GluedMfldOp n).2 (GluedDiskOp n) F (GluedMfldOp.pt M)

/-- The functor `ev` from homology theories to `n`-disk algebras *is the evaluation on `ℝ^n`*, the
restriction of homology theories to disks: it sends a homology theory `F` to the disk algebra
formed by the values of `F` on the disjoint unions of copies of `ℝ^n`.  Precisely, every symmetric
monoidal functor from `Mfld_n` to `V` restricts to a disk algebra, and this is a functor `res` on
the ∞-category of all these functors: `res` followed by the inclusion of disk algebras in the
simplicial set of all maps from `Disk_n` to `V` is precomposition with the inclusion of `Disk_n` in
`Mfld_n`.  The functor `ev` is the restriction of `res` to the homology theories.  The restrictions
to disks of theories on manifolds with finite good covers and on manifolds with structure are cases
of the same notion: `SharedLemmasB.isRestrictionTo_disks_iff`.

See more: ayala-francis-factorization-homology p.23 ; ayala-francis-factorization-homology p.3
Convention: a property of a functor, which determines the functor; the functor is defined on homology theories, not on all symmetric monoidal functors on manifolds: it is the restriction to disks of all of these, taken on the homology theories. -/
def IsGluedDiskRestriction [IsSymmetricMonoidal q]
    (ev : GluedHomologyTheory n q ⟶ GluedAlgDisk n q) : Prop :=
  ∃ res : (FunTensor (GluedMfldOp.{u} n).2 q : SSet.{u + 1}) ⟶ (GluedAlgDisk n q).obj,
    res ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫ (MonoidalClosed.pre (GluedDiskOp.{u} n).ι).app V ∧
      ev.hom = (fullSubcomplex _ _).ι ≫ res

end FurtherTheory

end
