import Canon.Geometry.Manifold.Bordism.Structured.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The germy bordism category

The germy bordisms are the bordisms whose cut grid is compact and globular. They span a full
subgroupoid of the groupoid of bordisms and germs along cores, stable under base change, pointed
maps of labels and reindexing; its nerves form the simplicial presheaf `gBord_d`.

## Main definitions

* `Manifold.StructuredSite.germyBordism`
-/

open CategoryTheory Limits Opposite Set Topology Simplicial

noncomputable section

namespace Manifold

namespace StructuredSite

variable {S : StructuredSite} {d : ℕ}

namespace Bordism

variable {U U' : S.StCart} {l l' : ℕ} {m m' : Multisimplex d}

/-- Compact grids stay compact under a change of base of a trivial family. -/
theorem isCompact_comap {M : SmallSmoothManifoldCat} {h : M.dim = d}
    {G : (FEmb.trivial S M h U).CutGrid m} (hG : G.IsCompact) (g : U' ⟶ U) :
    (G.comap (FEmb.trivialBaseChange M h g)).IsCompact := by
  intro j j' hj
  have hp := isProperMap_preimage M g (hG j j' hj)
  refine hp.comp (g := fun x => S.reduction.map prod.snd x.1)
    (f := ⇑(Homeomorph.setCongr ?_)) (Homeomorph.isProperMap _)
  ext x
  simp only [FEmb.CutGrid.region, mem_preimage, mem_iInter]
  rfl

/-- With a compact grid, every locally constant labelling has proper cores. -/
theorem isProperMap_core_of_isCompact {M : SmallSmoothManifoldCat} {h : M.dim = d}
    {G : (FEmb.trivial S M h U).CutGrid m} (hG : G.IsCompact)
    {P : (FEmb.trivial S M h U).Tot → Option (Fin l)} (hP : IsLocallyConstant P)
    (j j' : ∀ i, Fin ((m i).len + 1)) (hj : ∀ i, j i ≤ j' i) :
    IsProperMap fun x : ↥(G.region j j' \ P ⁻¹' {none}) => (FEmb.trivial S M h U).redProj x := by
  have hcl : IsClosedEmbedding
      (Set.inclusion (sdiff_subset : G.region j j' \ P ⁻¹' {none} ⊆ G.region j j')) := by
    refine ⟨IsEmbedding.inclusion _, ?_⟩
    rw [range_inclusion]
    convert (hP {none}).isClosed_compl.preimage continuous_subtype_val using 1
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
  exact (hG j j' hj).comp hcl.isProperMap

/-- The bordisms with a compact globular grid. -/
def isGermy (S : StructuredSite) {d : ℕ} (U : S.StCart) (l : ℕ) (m : Multisimplex d) :
    ObjectProperty (Bordism S U l m) :=
  fun A => A.grid.IsCompact ∧ A.grid.IsGlobular

/-- Changes of base, labels and multisimplices preserve compact globular grids. -/
theorem isGermy_transform (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m)
    {A : Bordism S U l m} (hA : isGermy S U l m A) :
    isGermy S U' l' m' (A.transform g F f) :=
  ⟨(isCompact_comap hA.1 g).reindex f, (hA.2.comap _).reindex f⟩

/-- The groupoid of germy bordisms and germs. -/
abbrev Germy (S : StructuredSite) {d : ℕ} (U : S.StCart) (l : ℕ) (m : Multisimplex d) : Type :=
  (isGermy S U l m).FullSubcategory

/-- The change functors on germy bordisms. -/
def germyTransformFunctor (g : U' ⟶ U) (F : FinPointed.of l ⟶ FinPointed.of l') (f : m' ⟶ m) :
    Germy S U l m ⥤ Germy S U' l' m' :=
  (isGermy S U' l' m').lift ((isGermy S U l m).ι ⋙ transformFunctor g F f)
    fun A => isGermy_transform g F f A.property

/-- Germs of germy bordisms are equal when the germs of bordisms are. -/
theorem Germy.heq {A A' B B' : Germy S U l m} (hA : A = A') (hB : B = B') {φ : A ⟶ B}
    {ψ : A' ⟶ B'} (h : HEq φ.hom ψ.hom) : HEq φ ψ := by
  subst hA; subst hB
  exact heq_of_eq (InducedCategory.hom_ext (eq_of_heq h))

/-- The changes by identities give the identity functor on germy bordisms. -/
theorem germyTransformFunctor_id (U : S.StCart) (l : ℕ) (m : Multisimplex d) :
    germyTransformFunctor (𝟙 U) (𝟙 (FinPointed.of l)) (𝟙 m) = 𝟭 (Germy S U l m) :=
  Functor.hext (fun A => ObjectProperty.FullSubcategory.ext (transform_id A.obj)) fun A B φ =>
    Germy.heq (ObjectProperty.FullSubcategory.ext (transform_id A.obj))
      (ObjectProperty.FullSubcategory.ext (transform_id B.obj))
      (Functor.hcongr_hom (transformFunctor_id U l m) φ.hom)

/-- Successive changes of germy bordisms compose to the composite functor. -/
theorem germyTransformFunctor_comp {U'' : S.StCart} {l'' : ℕ} {m'' : Multisimplex d} (g : U' ⟶ U)
    (g' : U'' ⟶ U') (F : FinPointed.of l ⟶ FinPointed.of l')
    (F' : FinPointed.of l' ⟶ FinPointed.of l'') (f : m' ⟶ m) (f' : m'' ⟶ m') :
    germyTransformFunctor (g' ≫ g) (F ≫ F') (f' ≫ f) =
      germyTransformFunctor g F f ⋙ germyTransformFunctor g' F' f' :=
  Functor.hext (fun A => ObjectProperty.FullSubcategory.ext (transform_comp g g' F F' f f' A.obj))
    fun A B φ =>
      Germy.heq (ObjectProperty.FullSubcategory.ext (transform_comp g g' F F' f f' A.obj))
        (ObjectProperty.FullSubcategory.ext (transform_comp g g' F F' f f' B.obj))
        (Functor.hcongr_hom (transformFunctor_comp g g' F F' f f') φ.hom)

end Bordism

variable (S d) in
/-- The groupoids of germy bordisms as a functor to categories. -/
def germyBordismFunctor : BordismIndex S d ⥤ Cat.{0, 0} where
  obj x := Cat.of (Bordism.Germy S x.1.1.unop x.1.2 x.2.unop)
  map φ := (Bordism.germyTransformFunctor φ.1.1.unop φ.1.2 φ.2.unop).toCatHom
  map_id _ := Cat.Hom.ext (Bordism.germyTransformFunctor_id _ _ _)
  map_comp φ ψ := Cat.Hom.ext
    (Bordism.germyTransformFunctor_comp φ.1.1.unop ψ.1.1.unop φ.1.2 ψ.1.2 φ.2.unop ψ.2.unop)

variable (S d) in
/-- The germy bordism category `gBord_d`: the simplicial presheaf whose value at `(U, ⟨l⟩, m)` is
the nerve of the groupoid of bordisms with compact globular cut grid, a morphism being the germ
along the core of a cut-respecting embedding.

See more: grady-pavlov-extended-field-theories-local p.28

Convention: the middle of a span is any open part of the total space over `U` reaching the cores, which reads the spans as germs along cores; composition is by pullback. -/
def germyBordism : BordismIndex S d ⥤ SSet.{0} :=
  germyBordismFunctor S d ⋙ nerveFunctor

end StructuredSite

end Manifold

end
