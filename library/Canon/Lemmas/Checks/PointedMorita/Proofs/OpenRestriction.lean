import Canon.FactorizationHomology.ConstructibleAlgebra
import Canon.Lemmas.Checks.PointedMorita.Proofs.Pushforward
import Canon.Lemmas.Topology.StratifiedExamples
import Canon.Lemmas.Topology.StratifiedModels

/-!
# The restriction of factorization algebras along open embeddings

The restriction of a factorization algebra `A` on `Y` along an open embedding `e : X → Y` has the
value `A(e(U))` at an open subset `U` of `X`.  It is a factorization algebra on `X`.  If `A` is
constructible and `X` is a manifold of dimension `n` that goes to the stratum of dimension `n`, the
restriction is locally constant.

## Main definitions and results

* `FactorizationHomology.OpenFam.image`: the images of a family of open subsets.
* `FactorizationHomology.IsFactorizationAlgebra.image`: restrictions are factorization algebras.
* `FactorizationHomology.IsConstructibleFactorizationAlgebra.image`: restrictions to a stratum are
  locally constant.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite TopologicalSpace Topology InfinityCat

noncomputable section

/-- An open subset of the stratum of dimension `n` that is homeomorphic to `ℝⁿ` is a basic
neighbourhood of any of its points. -/
theorem Topology.isStratifiedBasicNbhd_of_homeomorph {Y : Type u} [TopologicalSpace Y] {m n : ℕ}
    {s : Y → ℕ} {U : Opens Y} (φ : U ≃ₜ (Fin n → ℝ)) (hs : ∀ y ∈ U, s y = n) {x : Y} (hx : x ∈ U) :
    IsStratifiedBasicNbhd m s U x := by
  refine ⟨hx, PEmpty.{u + 1}, inferInstance, inferInstance, PEmpty.elim, ?_⟩
  rw [hs x hx]
  refine ⟨((φ.trans (Homeomorph.subRight (φ ⟨x, hx⟩))).trans
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph).trans
      (Homeomorph.prodUnique _ (OpenCone PEmpty.{u + 1})).symm,
    isFilteredStratification_isEmpty _ _, fun y => hs y.1 y.2, Prod.ext ?_ rfl⟩
  change (EuclideanSpace.equiv (Fin n) ℝ).symm (φ ⟨x, hx⟩ - φ ⟨x, hx⟩) = 0
  rw [sub_self]
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.map_zero

namespace FactorizationHomology

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {e : X → Y}

namespace OpenFam

/-- The functor that takes a family of open subsets of `X` to the family of their images under an
open embedding. -/
abbrev image (he : IsOpenEmbedding e) : OpenFam X ⥤ OpenFam Y :=
  mapOpens (imageOpens he.isOpenMap) fun _ _ => (Set.disjoint_image_iff he.injective).2

/-- The images of the opens of a sieve, in the sieve that the images of a cover generate. -/
def imageSieve (he : IsOpenEmbedding e) (S : Set (Opens X)) :
    Sieve S ⥤ Sieve ((fun W : Opens X => (⟨e '' W, he.isOpenMap _ W.isOpen⟩ : Opens Y)) '' S) where
  obj W := ⟨⟨e '' W.open', he.isOpenMap _ W.open'.isOpen⟩, W.exists_le.elim fun W' h =>
    ⟨_, Set.mem_image_of_mem _ h.1, Set.image_mono h.2⟩⟩
  map g := ⟨Set.image_mono g.down⟩

/-- The images of the opens of a sieve are cofinal in the sieve of the images. -/
theorem isCofinal_imageSieve (he : IsOpenEmbedding e) (S : Set (Opens X)) :
    InfinityCat.IsCofinal (nerveMap (imageSieve he S)) :=
  Checks.isCofinal_nerveMap_of_isCofiltered.{0, u} _ fun V =>
    { cone_objs := fun a b =>
        ⟨StructuredArrow.mk (Y := (⟨a.right.open' ⊓ b.right.open', a.right.exists_le.elim
            fun W' h => ⟨W', h.1, inf_le_left.trans h.2⟩⟩ : Sieve S))
            (PLift.up fun x hx => (Set.image_inter he.injective).ge ⟨a.hom.down hx, b.hom.down hx⟩),
          StructuredArrow.homMk (PLift.up inf_le_left) (Subsingleton.elim _ _),
          StructuredArrow.homMk (PLift.up inf_le_right) (Subsingleton.elim _ _), trivial⟩
      cone_maps := fun a _ _ _ => ⟨a, 𝟙 a, congrArg (𝟙 a ≫ ·) (StructuredArrow.ext _ _
        (Subsingleton.elim _ _))⟩
      nonempty := by
        obtain ⟨_, ⟨W, hW, rfl⟩, h⟩ := V.exists_le
        exact ⟨StructuredArrow.mk (Y := (⟨W, W, hW, le_rfl⟩ : Sieve S)) (PLift.up h)⟩ }

end OpenFam

/-- **The restriction of a factorization algebra along an open embedding is a factorization
algebra.** -/
theorem IsFactorizationAlgebra.image {C : SymmetricMonoidalInfinityCategory.{u}}
    {A : nerve (OpenFam Y) ⟶ C.total} (hA : IsFactorizationAlgebra C A) (he : IsOpenEmbedding e) :
    IsFactorizationAlgebra C (nerveMap (OpenFam.image he) ≫ A) := by
  refine ⟨OpenFam.isOperadMap_mapOpens _ _ hA.1, fun U hU => ?_, fun U S hS h => ?_⟩
  · have hU' : Pairwise fun a a' => Disjoint (((OpenFam.image he).obj U).mem a : Set Y)
        (((OpenFam.image he).obj U).mem a') := fun a a' hne =>
      (Set.disjoint_image_iff he.injective).2 (hU hne)
    have key : ∀ (V : Opens Y) (e : V = ⨆ a, ((OpenFam.image he).obj U).mem a)
        (g : (OpenFam.image he).obj U ⟶ OpenFam.single.obj V) (_ : g.1 = fun _ => some (0 : Fin 1)),
        ComposableArrows.mk₁ g = ComposableArrows.mk₁ (OpenFam.toUnion _ hU') := by
      rintro V rfl g hg
      exact congrArg _ (Subtype.ext hg)
    have := hA.2.1 _ hU'
    rw [← key ⟨e '' (⨆ a, U.mem a : Opens X), he.isOpenMap _ (Opens.isOpen _)⟩ (Opens.ext (by
      simp only [Opens.coe_mk, Opens.coe_iSup, Set.image_iUnion]
      rfl)) ((OpenFam.image he).map (U.toUnion hU)) rfl] at this
    change IsCoCartesianEdge _ (A.app _ ((nerveMap (OpenFam.image he)).app _ _))
    rw [nerveMap_app_mk₁]
    exact this
  · have hin := C.isSymmetricMonoidal.isCoCartesianFibration.1
    have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre C.proj _
    obtain ⟨k, c, h₁, h₂, h₃⟩ := hA.2.2 ⟨e '' U, he.isOpenMap _ U.isOpen⟩
      ((fun W : Opens X => (⟨e '' W, he.isOpenMap _ W.isOpen⟩ : Opens Y)) '' S)
      (Set.forall_mem_image.2 fun W hW => Set.image_mono (hS W hW)) fun t ht => by
        obtain ⟨W, hW, hW'⟩ := h (t.preimage e he.injective.injOn) (by
          rw [Finset.coe_preimage, ← Set.preimage_image_eq (U : Set X) he.injective]
          exact Set.preimage_mono ht)
        rw [Finset.coe_preimage] at hW'
        exact ⟨_, Set.mem_image_of_mem _ hW, (Set.image_preimage_eq_of_subset
          (ht.trans (Set.image_subset_range _ _))).ge.trans (Set.image_mono hW')⟩
    refine ⟨nerveMap (OpenFam.imageSieve he S) ▷ Δ[1] ≫ k, c, ?_, h₂.trans ?_,
      ((OpenFam.isCofinal_imageSieve he S).isColimitCocone_precomp_iff h₃.1).2 h₃⟩
    · rw [Category.assoc, h₁, ← Category.assoc, whiskerRight_nerveMap_comp_nerveHomotopy,
        ← Category.assoc, nerveHomotopy_comp_nerveMap_eq_whiskerRight]
      rfl
    · exact congrArg _ (ComposableArrows.ext₀ rfl)

/-- **The restriction of a constructible factorization algebra to a stratum of dimension `n`, along
an open embedding of a manifold of dimension `n`, is locally constant.** -/
theorem IsConstructibleFactorizationAlgebra.image {m n : ℕ} {s : Y → ℕ}
    [Fact (T2Space X ∧ SecondCountableTopology X ∧ Nonempty (ChartedSpace (Fin n → ℝ) X))]
    {C : SymmetricMonoidalInfinityCategory.{u}} {A : nerve (OpenFam Y) ⟶ C.total}
    (hA : IsConstructibleFactorizationAlgebra m s C A) (he : IsOpenEmbedding e)
    (hs : ∀ x, s (e x) = n) :
    IsLocallyConstantFactorizationAlgebra n C (nerveMap (OpenFam.image he) ≫ A) := by
  refine ⟨IsFactorizationAlgebra.image ⟨hA.2.1, hA.2.2.1, hA.2.2.2.1⟩ he,
    fun U W hUW ⟨φ⟩ ⟨ψ⟩ => ?_⟩
  have key (V : Opens X) (φ : V ≃ₜ (Fin n → ℝ)) :
      IsStratifiedBasicNbhd m s ⟨e '' V, he.isOpenMap _ V.isOpen⟩ (e (φ.symm 0)) :=
    isStratifiedBasicNbhd_of_homeomorph ((he.isEmbedding.homeomorphImage V).symm.trans φ)
      (Set.forall_mem_image.2 fun x _ => hs x) (Set.mem_image_of_mem e (φ.symm 0).2)
  change IsInvertibleEdge (Edge.mk' (A.app _ ((nerveMap (OpenFam.image he)).app _ _)))
  rw [nerveMap_app_mk₁]
  exact hA.2.2.2.2 _ _ _ _ (Set.image_mono hUW) ((hs _).trans (hs _).symm) (key U φ) (key W ψ)

end FactorizationHomology
