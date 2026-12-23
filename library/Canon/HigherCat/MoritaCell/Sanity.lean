import Canon.HigherCat.HigherMorita.Sanity
import Canon.HigherCat.HigherMorita.Witnesses.BicyclicCompletion
import Canon.HigherCat.MoritaCell
import Canon.HigherCat.MoritaObject.Sanity
import Canon.Lemmas.HigherCat.AlgUpleOrderedMonoid
import Canon.Lemmas.HigherCat.AlgUpleTruthValues
import Canon.Lemmas.HigherCat.MoritaFreePathCell
import Canon.Lemmas.InfinityCat.CutAxis
import Canon.Lemmas.InfinityCat.GoodOfCompatible
import Canon.Lemmas.InfinityCat.PluralFamilies

/-!
# Tests of the cells of the higher Morita category

A space has a presentation exactly when it is a higher Morita category.  Only composite
algebras of the shape of a level give cells of that level, only the path component of a cell
matters, and faces of a cell are the cells given by the restricted algebras.  In shape
`([0], …, [0])` every algebra gives an object, one up to a path when the levels of the uple
space are Kan complexes, every object is given by an algebra, and these objects agree with the
objects given by algebras.  For a monoid in which a product is the unit only if the first
factor is, the cells given by the bimodules over the unit algebra are the elements, one each,
and the cell of a composable pair has their product as its composite.  For an additive commutative
monoid and any number `n` of tensor products the cells are the labellings, the composition in
each of the first `n` directions is the sum, and the morphisms between two objects have a
presentation with one tensor product less.  For the truth values
under disjunction each truth value gives an object, two objects in all.  For the identity of the
base only the projections give cells, and in the interval with no tensor products the algebra
with the value `0` does not give the object `1`.
-/

namespace HigherCat

namespace MoritaCellSanity

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat NUpleSimplicialSpace

variable {n : ℕ} {C : SSet.{u}} (p : C ⟶ NDelta.{u} n)

/-! ### Presentations and higher Morita categories -/

/-- A space has a presentation exactly when it is a higher Morita category. -/
theorem nonempty_moritaPresentation_iff (X : NUpleSimplicialSpace.{u} (n + 1)) :
    Nonempty (MoritaPresentation p X) ↔ IsHigherMoritaCategory p X :=
  ⟨fun ⟨P⟩ => ⟨P.isDeltaMonoidal, P.hasGoodRelativeTensorProducts, P.uple, P.toCategory,
      ⟨P.toMaps, P.isAlgEmbedding⟩, P.isCompletion⟩,
    fun ⟨hp, hg, Y, i, ⟨ι, hι⟩, hi⟩ => ⟨⟨Y, ι, i, hp, hg, hι, hi⟩⟩⟩

/-- A space has a presentation by an uple Segal space exactly when it is a higher Morita
category and the uple spaces of composite algebras are uple Segal spaces. -/
theorem exists_moritaPresentation_isNUpleSegal_iff (X : NUpleSimplicialSpace.{u} (n + 1)) :
    (∃ P : MoritaPresentation p X, IsNUpleSegal P.uple) ↔
      IsHigherMoritaCategory p X ∧ ∀ Y, IsAlgUple p Y → IsNUpleSegal Y := by
  constructor
  · rintro ⟨P, hY⟩
    refine ⟨(nonempty_moritaPresentation_iff p X).1 ⟨P⟩, fun Y' hY' => ?_⟩
    obtain ⟨e⟩ := AlgUpleSanity.isAlgUple_nonempty_iso p ⟨P.toMaps, P.isAlgEmbedding⟩ hY'
    exact IsNUpleSegal.of_iso e hY
  · rintro ⟨h, hS⟩
    obtain ⟨P⟩ := (nonempty_moritaPresentation_iff p X).2 h
    exact ⟨P, hS _ ⟨P.toMaps, P.isAlgEmbedding⟩⟩

/-- The condition asked of `p` is met when `p` comes from a symmetric monoidal infinity-category,
the nerve of a category over the pointed finite sets, whose tensor product preserves, in each variable, colimits of simplicial objects, all of which
exist: the part of Lurie's goodness that the composites of bimodules use, the nerve of the
opposite of `Δ` being small and sifted.  Then the completion of the fold Segal space underlying
the composite algebras has a presentation. -/
theorem nonempty_moritaPresentation_of_isCompatible {n : ℕ} {C : SSet.{u}}
    {E : Type u} [Category.{0} E] {P : E ⥤ FinPtd.{u}}
    (hq : InfinityCat.IsSymmetricMonoidal (nerveMap P))
    (h : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) (nerveMap P))
    {p : C ⟶ NDelta.{u} n} (hp : IsDeltaOfSymmetric (nerveMap P) p)
    {Y X : NUpleSimplicialSpace.{u} (n + 1)} (hY : IsAlgUple p Y)
    (i : (underlyingSegal (n + 1)).obj Y ⟶ X) (hi : IsCompletion i) :
    Nonempty (MoritaPresentation p X) :=
  (nonempty_moritaPresentation_iff p X).2
    ⟨hp.elim fun _ sq => isDeltaMonoidal_of_isPullback_cut sq hq,
      fun _ _ _ hr => (hp.of_isUnderlyingMonoidal hr).elim fun _ sq =>
        hasGoodRelativeTensorProducts_of_isCompatible_nerveMap sq hq h,
      Y, i, hY, hi⟩

/-- The uple space of a presentation is fixed by `p`: for two presentations, of the same space
or of different spaces, there is exactly one isomorphism of their uple spaces over the uple
space of all maps to `C`. -/
theorem existsUnique_iso_uple {X X' : NUpleSimplicialSpace.{u} (n + 1)}
    (P : MoritaPresentation p X) (Q : MoritaPresentation p X') :
    ∃! e : P.uple ≅ Q.uple, e.hom ≫ Q.toMaps = P.toMaps := by
  obtain ⟨e, he⟩ := P.isAlgEmbedding.exists_iso_comp_eq Q.isAlgEmbedding
  refine ⟨e, he, fun e' he' => Iso.ext (NatTrans.ext (funext fun K => ?_))⟩
  have := (Q.isAlgEmbedding K.unop).1
  have h := congrArg (fun φ => φ.app K) (he'.trans he.symm)
  exact (cancel_mono (Q.toMaps.app (op K.unop))).1 h

variable {p}

/-- A presented space is an `(∞, n + 1)`-category: a complete `(n + 1)`-fold Segal space. -/
theorem isCompleteNFoldSegal_of_moritaPresentation {X : NUpleSimplicialSpace.{u} (n + 1)}
    (P : MoritaPresentation p X) : IsCompleteNFoldSegal X :=
  P.isCompletion.2.1

/-! ### General properties of the cells -/

/-- The chain constant at `𝒜` gives the point of the uple space of all maps that is constant at
the vertex of `𝒜`. -/
theorem algCell_constantChain (K : Fin (n + 1) → SimplexCategory)
    (𝒜 : NDelta.over.{u} ((initFunctor n).obj K) ⟶ C) :
    algCell K (fst _ _ ≫ 𝒜) = homVertexEquiv _ _ (SSet.const (homVertexEquiv _ _ 𝒜)) := by
  rw [const_homVertexEquiv]
  rfl

/-- Every term of a chain that gives a cell of the level `(I, [j])` is a composite algebra of
shape `I`. -/
theorem isComposite_vertex_of_isFreePathCellOf {X : NUpleSimplicialSpace.{u} (n + 1)}
    (P : MoritaPresentation p X) {K : Fin (n + 1) → SimplexCategory}
    {c : NDelta.over.{u} ((initFunctor n).obj K) ⊗ stdSimplex.{u}.obj (K (Fin.last n)) ⟶ C}
    {z : (X.obj (op K)) _⦋0⦌} (hz : P.IsFreePathCellOf c z)
    (r : (stdSimplex.{u}.obj (K (Fin.last n))) _⦋0⦌) :
    DeltaAlg.IsComposite p ((initFunctor n).obj K) (lift (𝟙 _) (SSet.const r) ≫ c) := by
  obtain ⟨y, -, hy⟩ := hz
  have h1 := AlgUpleSanity.isComposite_of_app_eq_homVertexEquiv p P.isAlgEmbedding K
    ((((underlyingSegalCounit (n + 1)).app P.uple).app (op K)).app _ y)
    (MonoidalClosed.curry c) hy r
  rwa [homVertexEquiv_symm_app, MonoidalClosed.uncurry_curry] at h1

/-- A map whose constant chain gives a cell of the level `(I, [j])` is a composite algebra of
shape `I`. -/
theorem isComposite_of_isFreePathCellOf {X : NUpleSimplicialSpace.{u} (n + 1)}
    (P : MoritaPresentation p X) {K : Fin (n + 1) → SimplexCategory}
    {𝒜 : NDelta.over.{u} ((initFunctor n).obj K) ⟶ C} {z : (X.obj (op K)) _⦋0⦌}
    (hz : P.IsFreePathCellOf (fst _ _ ≫ 𝒜) z) :
    DeltaAlg.IsComposite p ((initFunctor n).obj K) 𝒜 := by
  have h1 := isComposite_vertex_of_isFreePathCellOf P hz
    (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ (K (Fin.last n)) 0))
  rwa [lift_fst_assoc, Category.id_comp] at h1

/-- Every point of the underlying fold Segal space of composite algebras gives a cell: the cell
of its own chain, in every direction. -/
theorem exists_isFreePathCellOf_toCategory {X : NUpleSimplicialSpace.{u} (n + 1)}
    (P : MoritaPresentation p X) (K : Fin (n + 1) → SimplexCategory)
    (y : (((underlyingSegal (n + 1)).obj P.uple).obj (op K)) _⦋0⦌) :
    ∃ c, P.IsFreePathCellOf (K := K) c ((P.toCategory.app (op K)).app _ y) := by
  obtain ⟨g, hg⟩ := (homVertexEquiv _ _).surjective
    ((((underlyingSegalCounit (n + 1)).app P.uple ≫ P.toMaps).app (op K)).app _ y)
  exact ⟨MonoidalClosed.uncurry g, y, rfl,
    hg.symm.trans (congrArg (homVertexEquiv _ _) (MonoidalClosed.curry_uncurry g).symm)⟩

/-- Only the path component of a point matters. -/
theorem of_π₀_mk_eq {X : NUpleSimplicialSpace.{u} (n + 1)} (P : MoritaPresentation p X)
    {K : Fin (n + 1) → SimplexCategory}
    {c : NDelta.over.{u} ((initFunctor n).obj K) ⊗ stdSimplex.{u}.obj (K (Fin.last n)) ⟶ C}
    {z z' : (X.obj (op K)) _⦋0⦌} (hz : P.IsFreePathCellOf c z)
    (hzz' : SSet.π₀.mk z = SSet.π₀.mk z') : P.IsFreePathCellOf c z' := by
  obtain ⟨y, hy, hy'⟩ := hz
  exact ⟨y, hy.trans hzz', hy'⟩

/-- The chain of two variables of a chain restricted in both variables. -/
theorem curry_map_map {A A' S S' Y : SSet.{u}} (F : A ⟶ A') (g : S ⟶ S') (c : A' ⊗ S' ⟶ Y) :
    g ≫ MonoidalClosed.curry c ≫ (MonoidalClosed.pre F).app Y =
      MonoidalClosed.curry ((F ⊗ₘ g) ≫ c) := by
  rw [MonoidalClosed.curry_pre_app, ← MonoidalClosed.curry_natural_left, ← Category.assoc,
    ← tensorHom_def']

/-- The faces and degeneracies of a cell given by a chain are cells given by the restricted
chains: the cell of a bimodule has the objects of the two algebras that act as its source and
target, and the cell of a map of bimodules has the cells of the two bimodules. -/
theorem isFreePathCellOf_map {X : NUpleSimplicialSpace.{u} (n + 1)} (P : MoritaPresentation p X)
    {K K' : Fin (n + 1) → SimplexCategory} (f : K ⟶ K')
    {c : NDelta.over.{u} ((initFunctor n).obj K') ⊗ stdSimplex.{u}.obj (K' (Fin.last n)) ⟶ C}
    {z : (X.obj (op K')) _⦋0⦌} (hz : P.IsFreePathCellOf c z) :
    P.IsFreePathCellOf (((NDelta.overFunctor.{u} n).map ((initFunctor n).map f) ⊗ₘ
        stdSimplex.{u}.map (f (Fin.last n))) ≫ c)
      ((X.map f.op).app _ z) := by
  obtain ⟨y, hy, hy'⟩ := hz
  refine ⟨(((underlyingSegal (n + 1)).obj P.uple).map f.op).app _ y, ?_, ?_⟩
  · exact (congrArg SSet.π₀.mk (congrArg (fun t : _ ⟶ X.obj (op K) =>
      (ConcreteCategory.hom (t.app (op ⦋0⦌))) y) (P.toCategory.naturality f.op))).trans
      (congrArg (SSet.mapπ₀ (X.map f.op)) hy)
  · refine (congrArg (fun t : _ ⟶ ((algAmbient n).obj C).obj (op K) =>
      (ConcreteCategory.hom (t.app (op ⦋0⦌))) y)
      (((underlyingSegalCounit (n + 1)).app P.uple ≫ P.toMaps).naturality f.op)).trans ?_
    refine (congrArg ((((algAmbient n).obj C).map f.op).app _) hy').trans ?_
    change homVertexEquiv _ _ (stdSimplex.{u}.map (f (Fin.last n)) ≫
      MonoidalClosed.curry c ≫
        (MonoidalClosed.pre ((NDelta.overFunctor.{u} n).map ((initFunctor n).map f))).app C) = _
    refine congrArg (homVertexEquiv _ _) ?_
    exact curry_map_map _ _ c

/-- The faces and degeneracies of a cell given by a constant chain are cells given by the
constant chains at the restricted algebras. -/
theorem isFreePathCellOf_map_fst {X : NUpleSimplicialSpace.{u} (n + 1)} (P : MoritaPresentation p X)
    {K K' : Fin (n + 1) → SimplexCategory} (f : K ⟶ K')
    {𝒜 : NDelta.over.{u} ((initFunctor n).obj K') ⟶ C} {z : (X.obj (op K')) _⦋0⦌}
    (hz : P.IsFreePathCellOf (fst _ _ ≫ 𝒜) z) :
    P.IsFreePathCellOf (fst _ _ ≫ (NDelta.overFunctor.{u} n).map ((initFunctor n).map f) ≫ 𝒜)
      ((X.map f.op).app _ z) := by
  exact (congrArg (P.IsFreePathCellOf (K := K) · ((X.map f.op).app _ z))
    (tensorHom_fst_assoc _ _ 𝒜)).mp (isFreePathCellOf_map P f hz)

/-! ### The objects -/

/-- Every composite algebra of the shape `([0], …, [0])` gives an object. -/
theorem exists_of_isComposite_zeroIndex {X : NUpleSimplicialSpace.{u} (n + 1)}
    (P : MoritaPresentation p X) (𝒜 : NDelta.over.{u} (zeroIndex n) ⟶ C)
    (h𝒜 : DeltaAlg.IsComposite p (zeroIndex n) 𝒜) :
    ∃ z : X.Obj, P.IsFreePathCellOf (K := zeroIndex (n + 1)) (fst _ _ ≫ 𝒜) z := by
  obtain ⟨y₀, hy₀⟩ := AlgUpleSanity.exists_app_eq_const_of_isComposite p P.isAlgEmbedding
    (zeroIndex (n + 1)) 𝒜 h𝒜
  obtain ⟨y, hy⟩ := objMap_underlyingSegalCounit_surjective (n + 1) P.uple y₀
  exact ⟨objMap P.toCategory y, y, rfl,
    ((congrArg (fun t => (P.toMaps.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌) t) hy).trans
      hy₀).trans (algCell_constantChain _ _).symm⟩

/-- Every object of a presented space is, up to a path, given by an algebra. -/
theorem exists_isFreePathCellOf_zeroIndex {X : NUpleSimplicialSpace.{u} (n + 1)}
    (P : MoritaPresentation p X) (z : X.Obj) :
    ∃ 𝒜 : NDelta.over.{u} (zeroIndex n) ⟶ C,
      P.IsFreePathCellOf (K := zeroIndex (n + 1)) (fst _ _ ≫ 𝒜) z := by
  obtain ⟨y, hy⟩ := P.isCompletion.exists_isEquivalentObj z
  obtain ⟨c, hc⟩ := (homVertexEquiv _ _).surjective
    (objMap ((underlyingSegalCounit (n + 1)).app P.uple ≫ P.toMaps) y)
  obtain ⟨M, hM⟩ := (homVertexEquiv _ _).surjective
    (c.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 _)))
  refine ⟨M, y, (isEquivalentObj_iff_of_isCompleteNFoldSegal P.isCompletion.2.1 _ z).1 hy, ?_⟩
  have hc2 : c = SSet.const (c.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 _))) :=
    (yonedaEquiv.symm_apply_apply c).symm.trans (yonedaEquiv_symm_zero _)
  exact (hc.symm.trans (congrArg (homVertexEquiv _ _) (hc2.trans (congrArg SSet.const hM.symm)))).trans
    (algCell_constantChain _ _).symm

/-- The object given by an algebra is unique up to a path when the levels of the uple space
of composite algebras are Kan complexes, as they are in an uple Segal space. -/
theorem π₀_mk_eq_of_isFreePathCellOf_zeroIndex {X : NUpleSimplicialSpace.{u} (n + 1)}
    (P : MoritaPresentation p X) (hK : ∀ k, SSet.KanComplex (P.uple.obj k))
    {𝒜 : NDelta.over.{u} (zeroIndex n) ⟶ C} {z z' : X.Obj}
    (hz : P.IsFreePathCellOf (K := zeroIndex (n + 1)) (fst _ _ ≫ 𝒜) z)
    (hz' : P.IsFreePathCellOf (K := zeroIndex (n + 1)) (fst _ _ ≫ 𝒜) z') :
    SSet.π₀.mk z = SSet.π₀.mk z' := by
  obtain ⟨y, hy, hy'⟩ := hz
  obtain ⟨w, hw, hw'⟩ := hz'
  have := (P.isAlgEmbedding (zeroIndex (n + 1))).1
  have hinj : Function.Injective ((P.toMaps.app (op (zeroIndex (n + 1)))).app (op ⦋0⦌)) :=
    (mono_iff_injective _).1 inferInstance
  have h1 := congrArg SSet.π₀.mk (hinj (hy'.trans hw'.symm))
  have h2 : SSet.π₀.mk y = SSet.π₀.mk w :=
    (bijective_mapπ₀_of_isWeakEquivalence
      (isWeakEquivalence_underlyingSegalCounit_app_zeroIndex (n + 1) P.uple hK)).1 h1
  exact hy.symm.trans
    ((congrArg (SSet.mapπ₀ (P.toCategory.app (op (zeroIndex (n + 1))))) h2).trans hw)

/-- The object given by an algebra in the sense of `IsAlgebraObject` is the cell given by that
algebra, for some presentation. -/
theorem exists_isFreePathCellOf_of_isAlgebraObject {X : NUpleSimplicialSpace.{u} (n + 1)}
    {A : NDelta.{u} n ⟶ C} {x : X.Obj} (h : IsAlgebraObject p X A x) :
    ∃ P : MoritaPresentation p X, IsNUpleSegal P.uple ∧
      P.IsFreePathCellOf (K := zeroIndex (n + 1))
        (fst _ _ ≫ NDelta.overProj.{u} (zeroIndex n) ≫ A) x := by
  obtain ⟨hp, hg, Y, i, ι, y, hι, hY, hi, hx, hy⟩ := h
  exact ⟨⟨Y, ι, i, hp, hg, hι, hi⟩, hY, y, congrArg SSet.π₀.mk hx,
    hy.trans (algCell_constantChain (zeroIndex (n + 1)) _).symm⟩

/-- A cell of shape `([0], …, [0])` given by an algebra, in a presentation by an uple Segal
space, is joined by a path to an object given by that algebra. -/
theorem exists_isAlgebraObject_of_isFreePathCellOf {X : NUpleSimplicialSpace.{u} (n + 1)}
    (P : MoritaPresentation p X) (hY : IsNUpleSegal P.uple) {A : NDelta.{u} n ⟶ C} {z : X.Obj}
    (hz : P.IsFreePathCellOf (K := zeroIndex (n + 1))
      (fst _ _ ≫ NDelta.overProj.{u} (zeroIndex n) ≫ A) z) :
    ∃ x : X.Obj, IsAlgebraObject p X A x ∧ SSet.π₀.mk x = SSet.π₀.mk z := by
  obtain ⟨y, hx, hy⟩ := hz
  exact ⟨objMap P.toCategory y, ⟨P.isDeltaMonoidal, P.hasGoodRelativeTensorProducts, P.uple,
    P.toCategory, P.toMaps, y, P.isAlgEmbedding, hY, P.isCompletion, rfl,
      hy.trans (algCell_constantChain (zeroIndex (n + 1)) _)⟩, hx⟩

/-! ### A set with tensor products: the delooping of a monoid -/

section Elements

variable (F : (DeltaN.{u} n)ᵒᵖ ⥤ Type u) (hF : IsDeltaMonoidal n (elementsDeltaProj F))
  (hg : ∀ (k : Fin n) (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
    IsUnderlyingMonoidal (elementsDeltaProj F) k r → HasGoodRelativeTensorProducts r)
  (hc : IsCompleteNFoldSegal (elementsLevels F ⋙ discrete))

/-- The presentation of the levels of `F`, when they are complete: the completion map is the
natural map from the underlying fold Segal space. -/
noncomputable def elementsPresentation :
    MoritaPresentation (elementsDeltaProj F) (elementsLevels F ⋙ discrete) :=
  ⟨elementsLevels F ⋙ discrete, elementsEmbedding F, (underlyingSegalCounit (n + 1)).app _,
    hF, hg, isAlgEmbedding_elementsEmbedding F hF hg,
    isCompletion_underlyingSegalCounit_of_isCompleteNFoldSegal hc⟩

/-- In the levels of `F`, the algebra of an element gives that element at every level, and
nothing else. -/
theorem isFreePathCellOf_elementsAlg_iff (K : Fin (n + 1) → SimplexCategory)
    (x z : (elementsLevels F).obj (op K)) :
    (elementsPresentation F hF hg hc).IsFreePathCellOf
      (fst _ _ ≫ elementsAlg F ((initFunctor n).obj K) x) z ↔
      z = x := by
  have hv : ∀ c : (elementsLevels F).obj (op K),
      ((elementsEmbedding F).app (op K)).app (op ⦋0⦌) c = elementsVertex F K c :=
    fun c => discreteVertexMap_app_zero _ _
  constructor
  · rintro ⟨y, hy, hy'⟩
    exact (congrArg (π₀DiscreteEquiv _) hy).symm.trans
      (elementsVertex_injective F K ((hv _).symm.trans (hy'.trans (algCell_constantChain _ _))))
  · rintro rfl
    obtain ⟨c, hc'⟩ := (bijective_mapπ₀_of_isWeakEquivalence
      (isWeakEquivalence_underlyingSegalCounit_app_app (n + 1) (elementsLevels F ⋙ discrete)
        (fun k => hc.2.1 k.unop) hc.1.2 (op K))).2 (SSet.π₀.mk z)
    induction c with
    | _ y =>
      exact ⟨y, hc', ((congrArg (((elementsEmbedding F).app (op K)).app (op ⦋0⦌))
        (congrArg (π₀DiscreteEquiv _) hc')).trans (hv z)).trans (algCell_constantChain _ _).symm⟩

end Elements

section Monoid

open InfinityCat.MonoidBar

variable (N : Type u) [Monoid N] (hN : ∀ x y : N, x * y = 1 → x = 1)

/-- The delooping of a monoid in which a product is the unit only if its first factor is,
presented as its higher Morita category. -/
noncomputable def monoidPresentation :
    MoritaPresentation (elementsDeltaProj (barFunctor N))
      (elementsLevels (barFunctor N) ⋙ discrete) :=
  elementsPresentation (barFunctor N) (DeltaMonoidalSanity.isDeltaMonoidal_monoid N)
    (fun k _ _ hr => hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_elements _ k hr)
    (isCompleteNFoldSegal_elementsLevels_comp_discrete
      (isCompleteSegalSpace_elementsNerve_barFunctor N hN))

/-- A real example.  At the level `([1], [0])` an element `a`, as a bimodule over the unit
algebra, gives the 1-morphism `a` and no other. -/
theorem isFreePathCellOf_bimodule_monoid_iff (a b : N) :
    (monoidPresentation N hN).IsFreePathCellOf (K := ![⦋1⦌, ⦋0⦌])
        (fst _ _ ≫ elementsAlg (barFunctor N) _ (fun _ => a)) (fun _ => b) ↔ b = a :=
  (isFreePathCellOf_elementsAlg_iff _ _ _ _ _ _ _).trans
    ⟨fun h => congrFun h (0 : Fin 1), fun h => h ▸ rfl⟩

/-- A failing example: a bimodule over the unit algebra does not give the 1-morphism of a
different element. -/
theorem not_isFreePathCellOf_bimodule_monoid {a b : N} (h : b ≠ a) :
    ¬ (monoidPresentation N hN).IsFreePathCellOf (K := ![⦋1⦌, ⦋0⦌])
        (fst _ _ ≫ elementsAlg (barFunctor N) _ (fun _ => a)) (fun _ => b) :=
  fun hz => h ((isFreePathCellOf_bimodule_monoid_iff N hN a b).1 hz)

/-- Composition is the relative tensor product: the middle face of the pair of bimodules `a`
and `b` is an algebra whose one cell is the product `a * b`. -/
theorem isFreePathCellOf_comp_monoid_iff (a b c : N) :
    (monoidPresentation N hN).IsFreePathCellOf (K := ![⦋1⦌, ⦋0⦌])
        (fst _ _ ≫ (NDelta.overFunctor.{u} 1).map ((initFunctor 1).map
          (show (![⦋1⦌, ⦋0⦌] : Fin 2 → SimplexCategory) ⟶ ![⦋2⦌, ⦋0⦌] from
            Fin.cases (SimplexCategory.δ 1) fun _ => 𝟙 _)) ≫
          elementsAlg (barFunctor N) _ ![a, b]) (fun _ => c) ↔ c = a * b := by
  refine (iff_of_eq (congrArg (fun 𝒜 => (monoidPresentation N hN).IsFreePathCellOf
    (K := ![⦋1⦌, ⦋0⦌]) (fst _ _ ≫ 𝒜) (fun _ => c)) ?_)).trans
      (isFreePathCellOf_bimodule_monoid_iff N hN _ _)
  exact (nerveMap_over_map_comp_elementsAlg (barFunctor N) _ _).trans
    (congrArg (elementsAlg (barFunctor N) _) (elementsNerve_barFunctor_δ_one ![a, b]))

end Monoid

/-! ### Every number of tensor products: an additive commutative monoid -/

section Bar

variable (n : ℕ) {A : Type u} [AddCommMonoid A] (hA : ∀ a b : A, a + b = 0 → a = 0)

/-- An additive commutative monoid in which a sum is zero only if its first summand is, with the
addition as each of `n` tensor products: its `n`-fold delooping, constant in the last direction,
presented as its higher Morita category. -/
noncomputable def barPresentation :
    MoritaPresentation (elementsDeltaProj (barDelta n A))
      ((extensionFunctor n).obj (bar n A)) :=
  elementsPresentation (barDelta n A) (isDeltaMonoidal_barDelta n A)
    (fun k _ _ hr => hasGoodRelativeTensorProducts_of_isUnderlyingMonoidal_elements _ k hr)
    (isCompleteNFoldSegal_extensionFunctor_obj (bar_isCompleteNFoldSegal (k := n) hA))

/-- With any number of tensor products the composite algebra of a labelling of the cells of a
shape gives that labelling as a cell, and no other. -/
theorem isFreePathCellOf_bar_iff (K : Fin (n + 1) → SimplexCategory)
    (x z : (barSet n A).obj (op ((initFunctor n).obj K))) :
    (barPresentation n hA).IsFreePathCellOf
        (fst _ _ ≫ elementsAlg (barDelta n A) ((initFunctor n).obj K) x) z ↔
      z = x :=
  isFreePathCellOf_elementsAlg_iff (barDelta n A) _ _ _ K x z

/-- The `n`-morphisms, the last index being any, are the elements of `A`: over the unit algebra
the bimodule `a` gives the `n`-morphism `a` and no other. -/
theorem isFreePathCellOf_cube_bar_iff (a b : A) :
    (barPresentation n hA).IsFreePathCellOf (K := fun _ => ⦋1⦌)
        (fst _ _ ≫ elementsAlg (barDelta n A) _ ((barSet.cubeEquiv A).symm a))
        ((barSet.cubeEquiv A).symm b) ↔ b = a :=
  (isFreePathCellOf_bar_iff n hA (fun _ => ⦋1⦌) _ _).trans
    ⟨fun h => (barSet.cubeEquiv A).symm.injective h, fun h => h ▸ rfl⟩

/-- Composition in each of the first `n` directions is the relative tensor product.  Let `τ`
label two adjacent cells in the direction `i`.  The cell given by the middle face of its algebra
has as label the sum of the labels of the cells given by the last and by the first face. -/
theorem isFreePathCellOf_comp_bar (i : Fin n)
    (τ : (barSet n A).obj (op ((initFunctor n).obj
      ((sliceFunctor i.castSucc fun _ => ⦋1⦌).obj ⦋2⦌))))
    (z : Fin 3 → (barSet n A).obj (op ((initFunctor n).obj
      ((sliceFunctor i.castSucc fun _ => ⦋1⦌).obj ⦋1⦌))))
    (hz : ∀ r : Fin 3, (barPresentation n hA).IsFreePathCellOf
      (K := (sliceFunctor i.castSucc fun _ => ⦋1⦌).obj ⦋1⦌)
      (fst _ _ ≫ (NDelta.overFunctor.{u} n).map ((initFunctor n).map
          ((sliceFunctor i.castSucc fun _ => ⦋1⦌).map (SimplexCategory.δ r))) ≫
        elementsAlg (barDelta n A) _ τ) (z r)) :
    (z 1).1 (GridVertex.low _) (GridVertex.high _) =
      (z 2).1 (GridVertex.low _) (GridVertex.high _) +
        (z 0).1 (GridVertex.low _) (GridVertex.high _) := by
  let S : SimplexCategory ⥤ (Fin (n + 1) → SimplexCategory) :=
    sliceFunctor i.castSucc fun _ => ⦋1⦌
  let θ : ∀ r : Fin 3, (initFunctor n).obj (S.obj ⦋1⦌) ⟶ (initFunctor n).obj (S.obj ⦋2⦌) :=
    fun r => (initFunctor n).map (S.map (SimplexCategory.δ r))
  have hzr : ∀ r, z r = (barSet n A).map (θ r).op τ := fun r =>
    (isFreePathCellOf_bar_iff n hA (S.obj ⦋1⦌) _ _).1
      ((congrArg (fun 𝒜 =>
          (barPresentation n hA).IsFreePathCellOf (K := S.obj ⦋1⦌) (fst _ _ ≫ 𝒜) (z r))
        (nerveMap_over_map_comp_elementsAlg (barDelta n A)
          ((DeltaN.lift.{u} n).map (θ r)) τ)).mp (hz r))
  have hlen : ∀ (x : SimplexCategory) (j : Fin n),
      ((initFunctor n).obj (S.obj x) j).len = if j = i then x.len else 1 := fun x j =>
    (sliceFunctor_len i.castSucc (fun _ => ⦋1⦌) x j.castSucc).trans
      (if_congr Fin.castSucc_inj rfl rfl)
  have hself : ∀ (r : Fin 3) (v : Fin (((initFunctor n).obj (S.obj ⦋1⦌) i).len + 1))
      (hv : (v : ℕ) < 2), ((θ r i).toOrderHom v : ℕ) =
        ((SimplexCategory.δ r).toOrderHom (⟨v, hv⟩ : Fin 2) : ℕ) := fun r v hv =>
    sliceFunctor_map_val_self i.castSucc (fun _ => ⦋1⦌) (SimplexCategory.δ r) v hv
  have hne : ∀ (r : Fin 3) (j : Fin n), j ≠ i →
      ∀ v : Fin (((initFunctor n).obj (S.obj ⦋1⦌) j).len + 1),
        ((θ r j).toOrderHom v : ℕ) = v := fun r j hj v =>
    sliceFunctor_map_val_of_ne i.castSucc (fun _ => ⦋1⦌) (SimplexCategory.δ r)
      (fun h => hj (Fin.castSucc_injective _ h)) v
  let M : Fin (((initFunctor n).obj (S.obj ⦋2⦌) i).len + 1) :=
    ⟨1, by rw [hlen, if_pos rfl]; exact Nat.lt_succ_of_lt Nat.one_lt_two⟩
  let lo : GridVertex ((initFunctor n).obj (S.obj ⦋1⦌)) := GridVertex.low _
  let hi : GridVertex ((initFunctor n).obj (S.obj ⦋1⦌)) := GridVertex.high _
  have hhi : ∀ j, (hi j : ℕ) = 1 := fun j =>
    (Fin.val_last _).trans ((hlen ⦋1⦌ j).trans (by split <;> rfl))
  have ext : ∀ {p q : GridVertex ((initFunctor n).obj (S.obj ⦋2⦌))},
      (∀ j, (p j : ℕ) = q j) → p = q := fun h => funext fun j => Fin.ext (h j)
  have h1 : GridVertex.map (θ 1) lo = GridVertex.low _ ∧
      GridVertex.map (θ 1) hi = GridVertex.high _ := by
    refine ⟨ext fun j => ?_, ext fun j => ?_⟩ <;> by_cases hj : j = i
    · subst hj
      exact (hself 1 _ Nat.two_pos).trans rfl
    · exact hne 1 j hj _
    · subst hj
      refine (hself 1 _ ?_).trans ?_
      · show ((initFunctor n).obj (S.obj ⦋1⦌) j).len < 2
        rw [hlen, if_pos rfl]; exact Nat.one_lt_two
      · rw [show (⟨(hi j : ℕ), _⟩ : Fin 2) = 1 from Fin.ext (hhi j)]
        exact ((Fin.val_last _).trans ((hlen ⦋2⦌ j).trans (if_pos rfl))).symm
    · refine (hne 1 j hj _).trans ?_
      simp only [hi, GridVertex.high, Fin.val_last, hlen, if_neg hj]
  have h2 : GridVertex.map (θ 2) lo = GridVertex.low _ ∧
      GridVertex.map (θ 2) hi = Function.update (GridVertex.high _) i M := by
    refine ⟨ext fun j => ?_, ext fun j => ?_⟩ <;> by_cases hj : j = i
    · subst hj
      exact (hself 2 _ Nat.two_pos).trans rfl
    · exact hne 2 j hj _
    · subst hj
      rw [Function.update_self]
      refine (hself 2 _ ?_).trans ?_
      · show ((initFunctor n).obj (S.obj ⦋1⦌) j).len < 2
        rw [hlen, if_pos rfl]; exact Nat.one_lt_two
      · rw [show (⟨(hi j : ℕ), _⟩ : Fin 2) = 1 from Fin.ext (hhi j)]
        rfl
    · rw [Function.update_of_ne hj]
      refine (hne 2 j hj _).trans ?_
      simp only [hi, GridVertex.high, Fin.val_last, hlen, if_neg hj]
  have h0 : GridVertex.map (θ 0) lo = Function.update (GridVertex.low _) i M ∧
      GridVertex.map (θ 0) hi = GridVertex.high _ := by
    refine ⟨ext fun j => ?_, ext fun j => ?_⟩ <;> by_cases hj : j = i
    · subst hj
      rw [Function.update_self]
      exact (hself 0 _ Nat.two_pos).trans rfl
    · rw [Function.update_of_ne hj]
      exact hne 0 j hj _
    · subst hj
      refine (hself 0 _ ?_).trans ?_
      · show ((initFunctor n).obj (S.obj ⦋1⦌) j).len < 2
        rw [hlen, if_pos rfl]; exact Nat.one_lt_two
      · rw [show (⟨(hi j : ℕ), _⟩ : Fin 2) = 1 from Fin.ext (hhi j)]
        exact ((Fin.val_last _).trans ((hlen ⦋2⦌ j).trans (if_pos rfl))).symm
    · refine (hne 0 j hj _).trans ?_
      simp only [hi, GridVertex.high, Fin.val_last, hlen, if_neg hj]
  have key : τ.1 (GridVertex.map (θ 1) lo) (GridVertex.map (θ 1) hi) =
      τ.1 (GridVertex.map (θ 2) lo) (GridVertex.map (θ 2) hi) +
        τ.1 (GridVertex.map (θ 0) lo) (GridVertex.map (θ 0) hi) := by
    rw [h1.1, h1.2, h2.1, h2.2, h0.1, h0.2]
    exact τ.2.2 i _ _ M (Fin.zero_le _) (Fin.le_last _)
  rw [hzr 0, hzr 1, hzr 2]
  exact key

include hA in
/-- The recursion.  With `n + 1` tensor products, the morphisms between two objects have as a
presentation the one with `n` tensor products of the bimodules over the unit algebra, the
elements of `A` with the other tensor products. -/
theorem nonempty_moritaPresentation_mappingSpace_bar
    (x y : Obj ((extensionFunctor (n + 1)).obj (bar (n + 1) A))) :
    Nonempty (MoritaPresentation (elementsDeltaProj (barDelta n A))
      (((extensionFunctor (n + 1)).obj (bar (n + 1) A)).mappingSpace x y)) :=
  (nonempty_moritaPresentation_iff _ _).2
    (HigherMoritaSanity.isHigherMoritaCategory_mappingSpace_bar n hA x y)

end Bar

/-- For at least one tensor product a total space without vertices has no presentation: it has
no unit object, so it is not monoidal. -/
theorem isEmpty_moritaPresentation_of_isEmpty (hn : 0 < n) [IsEmpty (C _⦋0⦌)]
    (X : NUpleSimplicialSpace.{u} (n + 1)) : IsEmpty (MoritaPresentation p X) :=
  ⟨fun P => HigherMoritaSanity.not_isHigherMoritaCategory_of_isEmpty p hn X
    ((nonempty_moritaPresentation_iff p X).1 ⟨P⟩)⟩

/-- The plural types under disjoint union are monoidal but do not have good relative tensor
products, so they have no presentation of a higher Morita category. -/
theorem isEmpty_moritaPresentation_pluralFam (X : NUpleSimplicialSpace.{1} 2) :
    IsEmpty (MoritaPresentation (PluralFam.deltaProj 1) X) :=
  ⟨fun P => PluralFam.not_hasGoodRelativeTensorProducts_deltaProj
    (P.hasGoodRelativeTensorProducts 0 _ _ PluralFam.isUnderlyingMonoidal_deltaProj)⟩

/-! ### Algebras other than the unit: the truth values under disjunction -/

/-- The truth values with one tensor product, disjunction, have a presented higher Morita
category. -/
theorem nonempty_moritaPresentation_truthValues :
    ∃ X : NUpleSimplicialSpace.{u} 2,
      Nonempty (MoritaPresentation (PropFam.deltaProj.{u} 1) X) := by
  obtain ⟨Y, -, hY⟩ := HigherMoritaSanity.exists_isHigherMoritaCategory_truthValues.{u}
  exact ⟨_, (nonempty_moritaPresentation_iff _ _).2 hY⟩

/-- Every truth value is an algebra and gives an object of every presented higher Morita
category of the truth values, and two truth values give objects joined by a path exactly when
they are equal: `False` and `True` give different objects. -/
theorem exists_isFreePathCellOf_π₀_mk_eq_iff_truthValues {X : NUpleSimplicialSpace.{u} 2}
    (P : MoritaPresentation (PropFam.deltaProj.{u} 1) X) :
    ∃ z : Prop → X.Obj,
      (∀ a : Prop, P.IsFreePathCellOf (K := zeroIndex 2)
        (fst _ _ ≫ NDelta.overProj.{u} (zeroIndex 1) ≫
        PropFam.constAlg (PropFam.isPullback_deltaProj 1) a) (z a)) ∧
      ∀ a b : Prop, SSet.π₀.mk (z a) = SSet.π₀.mk (z b) ↔ (a ↔ b) := by
  have sq := PropFam.isPullback_deltaProj.{u} 1
  have hY := HigherMoritaSanity.isNUpleSegal_of_isAlgUple_truthValues ⟨_, P.isAlgEmbedding⟩
  obtain ⟨e⟩ : Nonempty (P.uple ≅ PropFam.chainType.{u} 1 ⋙ discrete) :=
    AlgUpleSanity.isAlgUple_nonempty_iso _ ⟨_, P.isAlgEmbedding⟩ (isAlgUple_chainSpace sq)
  have hW : IsCompleteNFoldSegal ((underlyingSegal 2).obj P.uple) :=
    PropFam.isCompleteNFoldSegal_underlyingSegal_chainSpace_one.of_iso
      ((underlyingSegal 2).mapIso e.symm)
  choose z hz using fun a : Prop => exists_of_isComposite_zeroIndex P _
    (PropFam.isComposite_overProj_comp_constAlg sq (zeroIndex 1) a)
  refine ⟨z, hz, fun a b => ⟨fun h => ?_, fun h => by rw [propext h]⟩⟩
  obtain ⟨y, hy, hy'⟩ := hz a
  obtain ⟨w, hw, hw'⟩ := hz b
  have h1 := (isEquivalentObj_iff_of_isCompleteNFoldSegal P.isCompletion.2.1 _ _).2
    ((hy.trans h).trans hw.symm)
  have h2 := (HigherMoritaSanity.isEquivalentObj_underlyingSegal_iff_of_isAlgUple_truthValues
    ⟨_, P.isAlgEmbedding⟩ y w).1 (P.isCompletion.2.2.isEquivalentObj_of_map hW
      P.isCompletion.2.1 h1)
  have h3 : algObj (PropFam.constAlg sq a) = algObj (PropFam.constAlg sq b) :=
    (hy'.trans (algCell_constantChain (zeroIndex 2) _)).symm.trans
      ((congrArg (fun t => (P.toMaps.app (op (zeroIndex 2))).app (op ⦋0⦌) t) h2).trans
        (hw'.trans (algCell_constantChain (zeroIndex 2) _)))
  exact iff_of_eq (PropFam.constAlg_injective sq (MoritaObjectSanity.algObj_injective h3))

/-! ### The trivial model: the identity of the base -/

/-- For the identity of the base a map gives a cell only if it is the projection. -/
theorem eq_overProj_of_isFreePathCellOf_id {X : NUpleSimplicialSpace.{u} (n + 1)}
    (P : MoritaPresentation (𝟙 (NDelta.{u} n)) X) {K : Fin (n + 1) → SimplexCategory}
    {𝒜 : NDelta.over.{u} ((initFunctor n).obj K) ⟶ NDelta.{u} n} {z : (X.obj (op K)) _⦋0⦌}
    (hz : P.IsFreePathCellOf (fst _ _ ≫ 𝒜) z) : 𝒜 = NDelta.overProj _ :=
  (Category.comp_id 𝒜).symm.trans (isComposite_of_isFreePathCellOf P hz).2.2.1.1

/-- For the identity of the base the point has a presentation. -/
theorem nonempty_moritaPresentation_id_const_point :
    Nonempty (MoritaPresentation (𝟙 (NDelta.{u} n))
      (NUpleSimplicialSpace.const (n + 1) (Δ[0] : SSet.{u}))) :=
  (nonempty_moritaPresentation_iff _ _).2
    HigherMoritaSanity.isHigherMoritaCategory_id_const_point_and_not_const_bot.1

/-- A failing example: for the identity of the base with at least one tensor product, the
constant map at the corolla gives no cell of any level of any space. -/
theorem not_isFreePathCellOf_const_corolla_id {X : NUpleSimplicialSpace.{u} (n + 2)}
    (P : MoritaPresentation (𝟙 (NDelta.{u} (n + 1))) X)
    {K : Fin (n + 2) → SimplexCategory} {z : (X.obj (op K)) _⦋0⦌} :
    ¬ P.IsFreePathCellOf (fst _ _ ≫ SSet.const (NDelta.corolla (n + 1))) z := by
  intro hz
  let v : (NDelta.over.{u} ((initFunctor (n + 1)).obj K)) _⦋0⦌ := nerveEquiv.symm (op (Over.mk
    (show DeltaN.of.{u} (zeroIndex (n + 1)) ⟶ DeltaN.of ((initFunctor (n + 1)).obj K) from
      fun d => SimplexCategory.const ⦋0⦌ _ 0)))
  have h1 := congrArg
    (fun φ : NDelta.over.{u} ((initFunctor (n + 1)).obj K) ⟶ NDelta.{u} (n + 1) =>
      φ.app (op ⦋0⦌) v) (eq_overProj_of_isFreePathCellOf_id P hz)
  simp only [const_app_vertex] at h1
  have h2 : DeltaN.corolla.{u} (n + 1) = DeltaN.of (zeroIndex (n + 1)) :=
    Opposite.op_injective (nerveEquiv.symm.injective h1)
  have h3 : (⦋1⦌ : SimplexCategory) = ⦋0⦌ := congrFun (congrArg ULift.down h2) 0
  exact absurd (congrArg SimplexCategory.len h3) (by simp)

/-! ### No tensor products: the interval -/

/-- The interval with no tensor products has a presentation. -/
theorem nonempty_moritaPresentation_nerve_fin_two (p : nerve (Fin 2) ⟶ NDelta.{0} 0) :
    Nonempty (MoritaPresentation p (discreteSpace.obj (nerve (Fin 2)))) :=
  (nonempty_moritaPresentation_iff _ _).2
    (HigherMoritaSanity.isHigherMoritaCategory_nerve_partialOrder p)

/-- In the interval with no tensor products the algebra with the value `a` gives the object
`a` and no other, through every presentation. -/
theorem isFreePathCellOf_nerve_fin_two_iff (p : nerve (Fin 2) ⟶ NDelta.{0} 0)
    (P : MoritaPresentation p (discreteSpace.obj (nerve (Fin 2)))) (a : Fin 2)
    (z : (discreteSpace.obj (nerve (Fin 2))).Obj) :
    P.IsFreePathCellOf (K := zeroIndex (0 + 1)) (fst _ _ ≫ SSet.const (nerveEquiv.symm a)) z ↔
      nerveEquiv.symm a = z := by
  have hY : IsNUpleSegal P.uple :=
    IsNUpleSegal.of_iso (Classical.choice (AlgUpleSanity.isAlgUple_nonempty_iso p
      (isAlgUple_discreteSpace_nerve p) ⟨P.toMaps, P.isAlgEmbedding⟩))
      (isNFoldSegal_discreteSpace_nerve (Fin 2)).1
  have hA : (NDelta.overProj.{0} (zeroIndex 0) ≫ SSet.const (nerveEquiv.symm a) :
      NDelta.over.{0} ((initFunctor 0).obj (zeroIndex (0 + 1))) ⟶ nerve (Fin 2)) =
      SSet.const (nerveEquiv.symm a) := comp_const _ _
  have hA' := fun z' => congrArg
    (fun 𝒜 : NDelta.over.{0} ((initFunctor 0).obj (zeroIndex (0 + 1))) ⟶ nerve (Fin 2) =>
      P.IsFreePathCellOf (K := zeroIndex (0 + 1)) (fst _ _ ≫ 𝒜) z') hA
  have key : ∀ z', P.IsFreePathCellOf (K := zeroIndex (0 + 1))
      (fst _ _ ≫ SSet.const (nerveEquiv.symm a)) z' →
      nerveEquiv.symm a = z' := fun z' hz' => by
    obtain ⟨x, hx, hz⟩ := exists_isAlgebraObject_of_isFreePathCellOf P hY ((hA' z').mpr hz')
    have h1 := (MoritaObjectSanity.isAlgebraObject_nerve_fin_two_iff p _ x).1 hx
    have h2 : nerveEquiv.symm a = x := (const_app_pt_zero (C := nerve (Fin 2)) _).symm.trans h1
    exact h2.trans (congrArg (π₀DiscreteEquiv _) hz)
  refine ⟨key z, ?_⟩
  rintro rfl
  obtain ⟨P', -, hz⟩ := exists_isFreePathCellOf_of_isAlgebraObject
    ((MoritaObjectSanity.isAlgebraObject_nerve_fin_two_iff p
      (SSet.const (nerveEquiv.symm a)) (nerveEquiv.symm a)).2
      (const_app_pt_zero (C := nerve (Fin 2)) _))
  obtain ⟨z', hz'⟩ := exists_of_isComposite_zeroIndex P _ (isComposite_of_isFreePathCellOf P' hz)
  have hz'' := (hA' z').mp hz'
  rwa [← key z' hz''] at hz''

/-- A failing example: in the interval with no tensor products the algebra with the value `0`
does not give the object `1`. -/
theorem not_isFreePathCellOf_nerve_fin_two (p : nerve (Fin 2) ⟶ NDelta.{0} 0)
    (P : MoritaPresentation p (discreteSpace.obj (nerve (Fin 2)))) :
    ¬ P.IsFreePathCellOf (K := zeroIndex (0 + 1)) (fst _ _ ≫ SSet.const (nerveEquiv.symm 0))
      (nerveEquiv.symm 1) :=
  fun hz => absurd (nerveEquiv.symm.injective ((isFreePathCellOf_nerve_fin_two_iff p P _ _).1 hz))
    (by decide)

/-! ### The last direction: chains of maps -/

/-- The interval with no tensor products, presented by its simplices with discrete levels. -/
noncomputable def finTwoPresentation (p : nerve (Fin 2) ⟶ NDelta.{0} 0) :
    MoritaPresentation p (discreteSpace.obj (nerve (Fin 2))) :=
  ⟨discreteSpace.obj (nerve (Fin 2)), algChainMap (nerve (Fin 2)),
    (underlyingSegalCounit (0 + 1)).app _, isDeltaMonoidal_zero_nerve p, fun k => k.elim0,
    isAlgEmbedding_algChainMap p,
    isCompletion_underlyingSegalCounit_of_isCompleteNFoldSegal
      ((isCompleteNFoldSegal_ofSimplicial_iff (nerve (Fin 2) ⋙ discrete)).2
        (isCompleteSegalSpace_nerve_comp_discrete_of_partialOrder (Fin 2)))⟩

/-- With no tensor products a chain of `j` maps of algebras gives the `j`-simplex that it
classifies, and no other. -/
theorem isFreePathCellOf_snd_nerve_fin_two_iff (p : nerve (Fin 2) ⟶ NDelta.{0} 0)
    (K : Fin (0 + 1) → SimplexCategory) (σ z : (nerve (Fin 2)).obj (op (K (Fin.last 0)))) :
    (finTwoPresentation p).IsFreePathCellOf (K := K) (snd _ _ ≫ SSet.yonedaEquiv.symm σ) z ↔
      z = σ := by
  have hσ : algCell K (snd _ _ ≫ SSet.yonedaEquiv.symm σ) = algChainVertex (nerve (Fin 2)) K σ := by
    rw [algCell, ← whiskerLeft_snd, MonoidalClosed.curry_natural_left]
    rfl
  have hv : ∀ x, ((algChainMap (nerve (Fin 2))).app (op K)).app (op ⦋0⦌) x =
      algChainVertex (nerve (Fin 2)) K x := fun x => discreteVertexMap_app_zero _ _
  have hc : IsCompleteNFoldSegal (discreteSpace.obj (nerve (Fin 2))) :=
    (isCompleteNFoldSegal_ofSimplicial_iff (nerve (Fin 2) ⋙ discrete)).2
      (isCompleteSegalSpace_nerve_comp_discrete_of_partialOrder (Fin 2))
  constructor
  · rintro ⟨y, hy, hy'⟩
    exact (congrArg (π₀DiscreteEquiv _) hy).symm.trans
      ((algChainVertex_bijective (nerve (Fin 2)) K).1 ((hv _).symm.trans (hy'.trans hσ)))
  · rintro rfl
    obtain ⟨c, hc'⟩ := (bijective_mapπ₀_of_isWeakEquivalence
      (isWeakEquivalence_underlyingSegalCounit_app_app (0 + 1)
        (discreteSpace.obj (nerve (Fin 2))) (fun k => hc.2.1 k.unop) hc.1.2 (op K))).2
      (SSet.π₀.mk z)
    induction c with
    | _ y =>
      exact ⟨y, hc', (((congrArg (((algChainMap (nerve (Fin 2))).app (op K)).app (op ⦋0⦌))
        (congrArg (π₀DiscreteEquiv _) hc')).trans (hv z))).trans hσ.symm⟩

/-- In the interval with no tensor products the chain of the map from `0` to `1` gives a
morphism that no constant chain gives. -/
theorem exists_isFreePathCellOf_not_const_nerve_fin_two (p : nerve (Fin 2) ⟶ NDelta.{0} 0) :
    ∃ (P : MoritaPresentation p (discreteSpace.obj (nerve (Fin 2))))
      (c : NDelta.over.{0} ((initFunctor 0).obj (fun _ : Fin (0 + 1) => ⦋1⦌)) ⊗
        stdSimplex.{0}.obj ⦋1⦌ ⟶ nerve (Fin 2))
      (z : (nerve (Fin 2)) _⦋1⦌),
      P.IsFreePathCellOf (K := fun _ => ⦋1⦌) c z ∧
        ∀ 𝒜, ¬ P.IsFreePathCellOf (K := fun _ => ⦋1⦌) (fst _ _ ≫ 𝒜) z := by
  let K : Fin (0 + 1) → SimplexCategory := fun _ => ⦋1⦌
  let σ : (nerve (Fin 2)) _⦋1⦌ := ComposableArrows.mk₁ (homOfLE (Fin.zero_le (1 : Fin 2)))
  refine ⟨finTwoPresentation p, _, σ, (isFreePathCellOf_snd_nerve_fin_two_iff p K σ σ).2 rfl,
    fun 𝒜 h => ?_⟩
  obtain ⟨y, hy, hy'⟩ := h
  have h1 : algCell K (fst _ _ ≫ 𝒜) = algCell K (snd _ _ ≫ SSet.yonedaEquiv.symm σ) := by
    refine hy'.symm.trans ((congrArg (((algChainMap (nerve (Fin 2))).app (op K)).app (op ⦋0⦌))
      (congrArg (π₀DiscreteEquiv _) hy)).trans ((discreteVertexMap_app_zero _ _).trans ?_))
    rw [algCell, ← whiskerLeft_snd, MonoidalClosed.curry_natural_left]
    rfl
  have h2 : (fst _ _ ≫ 𝒜 : NDelta.over.{0} ((initFunctor 0).obj K) ⊗
      stdSimplex.{0}.obj ⦋1⦌ ⟶ nerve (Fin 2)) = snd _ _ ≫ SSet.yonedaEquiv.symm σ :=
    MonoidalClosed.curry_injective ((homVertexEquiv _ _).injective h1)
  let v : (NDelta.over.{0} ((initFunctor 0).obj K)) _⦋0⦌ :=
    nerveEquiv.symm (op (Over.mk (𝟙 _)))
  have h3 : ∀ r : Fin 2, 𝒜.app (op ⦋0⦌) v =
      (SSet.yonedaEquiv.symm σ).app (op ⦋0⦌)
        (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)) := fun r =>
    congrArg (fun φ => φ.app (op ⦋0⦌)
      ((v, stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ r)) :
        (NDelta.over.{0} ((initFunctor 0).obj K) ⊗ stdSimplex.{0}.obj ⦋1⦌) _⦋0⦌)) h2
  have h4 : σ.obj 0 = σ.obj 1 := congrArg (fun t : (nerve (Fin 2)) _⦋0⦌ => t.obj 0)
    ((h3 0).symm.trans (h3 1))
  exact absurd h4 (by decide)

/-! ### Morita equivalence: the bicyclic monoid -/

section Bicyclic

open InfinityCat.MonoidBar

/-- A constant chain of chains of bimodules gives the constant chain of its algebra. -/
theorem bimodulePairing_const {M : Type u} [Monoid M] [PartialOrder M] [MulLeftMono M]
    [MulRightMono M] {I : Fin 1 → SimplexCategory} {m : ℕ}
    (Q : BimoduleChain M (I 0).len) :
    bimodulePairing (m := m) (OrderHom.const _ Q) =
      fst _ _ ≫ orderedAlg I Q.1 Q.2.2.1 (mul_le_of_bimoduleChain Q) :=
  (congrArg nerveChain (OrderedElements.functor_ext (G' :=
    CategoryTheory.Prod.snd _ _ ⋙ chainFunctor I Q.1 Q.2.2.1 (mul_le_of_bimoduleChain Q))
      _ rfl fun _ => rfl)).trans (nerveChain_snd_comp _)

/-- The bicyclic monoid, as the monoidal infinity-category of an ordered monoid, has its
delooping as its higher Morita category. -/
noncomputable def bicyclicPresentation :
    MoritaPresentation (orderedBarProj Bicyclic.{u})
      (monoidNerveSet Bicyclic.{u} ⋙ discrete) :=
  ⟨_, bimoduleEmbedding _, Bicyclic.toDelooping, isDeltaMonoidal_orderedBarProj _,
    fun _ _ _ hr => hr.2.elim fun _ sq => hasGoodRelativeTensorProducts_of_isPullback_orderedBarProj
      sq (DeltaMonoidalSanity.isDeltaMonoidal_of_isUnderlyingMonoidal hr),
    isAlgEmbedding_bimoduleEmbedding _, Bicyclic.isCompletion_toDelooping⟩

/-- The delooping of the bicyclic monoid, with one object, has a presentation. -/
theorem nonempty_moritaPresentation_bicyclic :
    Nonempty (MoritaPresentation (orderedBarProj Bicyclic.{u})
      (monoidNerveSet Bicyclic.{u} ⋙ discrete)) :=
  ⟨bicyclicPresentation⟩

/-- The chains with degenerate corners: the algebra at each vertex does not change along the
chain of chains. -/
theorem hasDegenerateCorners_of_diag {K : Fin 2 → SimplexCategory}
    (c : Fin ((K 1).len + 1) →o BimoduleChain Bicyclic.{u} (K 0).len)
    (h : ∀ t i, (c t).1 i i = (c 0).1 i i) :
    HasDegenerateCorners (bimoduleChainSet Bicyclic.{u}) (k := K) c := fun a =>
  ⟨OrderHom.const _ (BimoduleChain.const ((c 0).1 a a) ((c 0).2.2.1 a)
      ((c 0).2.2.2 a a a le_rfl le_rfl) 0),
    OrderHom.ext _ _ (funext fun t => BimoduleChain.ext_of_le fun _ _ hij =>
      (BimoduleChain.reindex_apply _ _ hij).trans ((BimoduleChain.const_apply ((c 0).1 a a)
        ((c 0).2.2.1 a) ((c 0).2.2.2 a a a le_rfl le_rfl)
        (OrderHom.monotone _ hij)).trans ((h t a).symm.trans
          (BimoduleChain.reindex_apply (cornerMap K a 0).toOrderHom (c t) hij).symm)))⟩

/-- The composite algebra of a chain of bimodules, in the shape of the level `K`. -/
noncomputable def chainAlg (K : Fin 2 → SimplexCategory)
    (Q : BimoduleChain Bicyclic.{u} (K 0).len) : NDelta.over.{u} ((initFunctor 1).obj K) ⟶
      nerve (OrderedElements (orderedBarFunctor Bicyclic.{u})) :=
  orderedAlg ((initFunctor 1).obj K) Q.1 Q.2.2.1
    (mul_le_of_bimoduleChain (I := (initFunctor 1).obj K) Q)

/-- In the bicyclic monoid a chain of chains of bimodules gives the chain of chains of elements
got by conjugation, and no other; it gives none if the algebras at its vertices change along
it. -/
theorem isFreePathCellOf_bicyclic_iff (K : Fin 2 → SimplexCategory)
    (c : (bimoduleChainSet Bicyclic.{u}).obj (op K))
    (z : (monoidNerveSet Bicyclic.{u}).obj (op K)) :
    bicyclicPresentation.IsFreePathCellOf (K := K)
        (bimodulePairing (I := (initFunctor 1).obj K) (m := (K (Fin.last 1)).len) c) z ↔
      ∃ hc : HasDegenerateCorners (bimoduleChainSet Bicyclic.{u}) (k := K) c,
        Bicyclic.straightenSet.app (op K) ⟨c, hc⟩ = z := by
  constructor
  · rintro ⟨y, hy, hy'⟩
    obtain ⟨v, hv⟩ : ∃ v, ((toCorners (bimoduleChainSet Bicyclic.{u})).app (op K)).app
        (op ⦋0⦌) y = v := ⟨_, rfl⟩
    have h1 : v.1 = c := bimoduleVertex_injective K ((bimoduleEmbedding_app K v.1).symm.trans
      ((congrArg (((bimoduleEmbedding Bicyclic.{u}).app (op K)).app (op ⦋0⦌))
        ((congrArg Subtype.val hv).symm.trans (toCornersApp_val _ _ y))).trans hy'))
    subst h1
    exact ⟨v.2, (congrArg (Bicyclic.straightenSet.app (op K)) hv.symm).trans
      (congrArg (π₀DiscreteEquiv _) hy)⟩
  · rintro ⟨hc, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, ((toCorners (bimoduleChainSet Bicyclic.{u})).app (op K)).app
        (op ⦋0⦌) y = ⟨c, hc⟩ := ⟨_, ((asIso ((toCorners (bimoduleChainSet Bicyclic.{u})).app
          (op K))).app (op ⦋0⦌)).toEquiv.apply_symm_apply ⟨c, hc⟩⟩
    refine ⟨y, congrArg SSet.π₀.mk (congrArg (Bicyclic.straightenSet.app (op K)) hy), ?_⟩
    exact (congrArg (((bimoduleEmbedding Bicyclic.{u}).app (op K)).app (op ⦋0⦌))
      ((toCornersApp_val _ _ y).symm.trans (congrArg Subtype.val hy))).trans
        (bimoduleEmbedding_app K c)

/-- The algebra `(i, i)` of the bicyclic monoid. -/
noncomputable def bicyclicAlg (i : ℕ) :
    NDelta.over.{u} (zeroIndex 1) ⟶ nerve (OrderedElements (orderedBarFunctor Bicyclic.{u})) :=
  orderedAlg (zeroIndex 1) (fun _ _ => ⟨i, i⟩) (fun _ => Bicyclic.one_le_mk i)
    fun _ _ _ _ _ => (Bicyclic.mk_mul_self i).le

/-- Each pair `(i, i)` is a composite algebra. -/
theorem isComposite_bicyclicAlg (i : ℕ) :
    DeltaAlg.IsComposite (orderedBarProj Bicyclic.{u}) (zeroIndex 1) (bicyclicAlg i) :=
  isComposite_orderedAlg _ _ _ fun _ _ _ _ _ => Bicyclic.mk_mul_self i

/-- Different pairs are different algebras, and not equivalent ones: an invertible edge in the
composite algebras joins only equal algebras. -/
theorem eq_of_isInvertibleEdge_bicyclicAlg {i j : ℕ}
    {x y : (compositeAlg (orderedBarProj Bicyclic.{u}) (zeroIndex 1) : SSet.{u}) _⦋0⦌}
    (hx : x.1 = homVertexEquiv _ _ (bicyclicAlg i)) (hy : y.1 = homVertexEquiv _ _ (bicyclicAlg j))
    (e : Edge x y) (he : IsInvertibleEdge e) : i = j := by
  have h := (homVertexEquiv _ _).injective (hx.symm.trans
    ((congrArg Subtype.val (eq_of_isInvertibleEdge_compositeAlg_orderedBar e he)).trans hy))
  exact congrArg Bicyclic.left (eq_of_orderedAlg_eq h (r := 0) (t := 0) le_rfl)

/-- Completion at work: in every presented space of the bicyclic monoid all objects are in
one path component, as all algebras are Morita equivalent. -/
theorem π₀_mk_eq_bicyclic {X : NUpleSimplicialSpace.{u} 2}
    (P : MoritaPresentation (orderedBarProj Bicyclic.{u}) X) (z z' : X.Obj) :
    SSet.π₀.mk z = SSet.π₀.mk z' := by
  obtain ⟨e, -⟩ := (isAlgEmbedding_bimoduleEmbedding Bicyclic.{u}).exists_iso_comp_eq
    P.isAlgEmbedding
  obtain ⟨y, hy⟩ := P.isCompletion.exists_isEquivalentObj z
  obtain ⟨w, hw⟩ := P.isCompletion.exists_isEquivalentObj z'
  let E := (underlyingSegal 2).mapIso e
  have h1 : IsEquivalentObj ((underlyingSegal 2).obj (bimoduleChainSet Bicyclic.{u} ⋙ discrete))
      (objMap E.inv y) (objMap E.inv w) := by
    refine IsDwyerKanEquivalence.isEquivalentObj_of_map_of_isNFoldSegal
      Bicyclic.isCompletion_toDelooping.{u}.2.2 Bicyclic.isCompletion_toDelooping.1
      Bicyclic.isCompletion_toDelooping.2.1.1 ?_
    rw [show objMap Bicyclic.toDelooping.{u} (objMap E.inv y) =
      objMap Bicyclic.toDelooping.{u} (objMap E.inv w) from
        (monoidNerveSet_subsingleton Bicyclic.{u} (zeroIndex 2) rfl).elim _ _]
    exact IsEquivalentObj.refl _ _
  have h2 := IsEquivalentObj.map (E.hom ≫ P.toCategory) h1
  have h3 : ∀ v, objMap (E.hom ≫ P.toCategory) (objMap E.inv v) = objMap P.toCategory v :=
    fun v => congrArg (fun φ => objMap φ v) (E.inv_hom_id_assoc P.toCategory)
  rw [h3, h3] at h2
  have hX := P.isCompletion.2.1
  exact ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).1 hy).symm.trans
    (((isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).1 h2).trans
      ((isEquivalentObj_iff_of_isCompleteNFoldSegal hX _ _).1 hw))

/-- Two algebras that are not equal, not equivalent, but Morita equivalent give one object, in
every presentation. -/
theorem exists_isFreePathCellOf_π₀_mk_eq_bicyclic {X : NUpleSimplicialSpace.{u} 2}
    (P : MoritaPresentation (orderedBarProj Bicyclic.{u}) X) :
    ∃ z : ℕ → X.Obj, (∀ i, P.IsFreePathCellOf (K := zeroIndex 2) (fst _ _ ≫ bicyclicAlg i) (z i)) ∧
      (∀ i j, SSet.π₀.mk (z i) = SSet.π₀.mk (z j)) ∧
        bicyclicAlg.{u} 0 ≠ bicyclicAlg 1 := by
  choose z hz using fun i => exists_of_isComposite_zeroIndex P _ (isComposite_bicyclicAlg i)
  refine ⟨z, hz, fun i j => π₀_mk_eq_bicyclic P _ _, fun h => ?_⟩
  exact Nat.zero_ne_one (congrArg Bicyclic.left (eq_of_orderedAlg_eq h (r := 0) (t := 0) le_rfl))

/-- No presentation of the bicyclic monoid is a levelwise equivalence: the completion
identifies algebras. -/
theorem not_isWeakEquivalence_toCategory_bicyclic {X : NUpleSimplicialSpace.{u} 2}
    (P : MoritaPresentation (orderedBarProj Bicyclic.{u}) X) :
    ¬ IsWeakEquivalence (P.toCategory.app (op (zeroIndex 2))) := by
  intro h
  obtain ⟨z, hz, -, hne⟩ := exists_isFreePathCellOf_π₀_mk_eq_bicyclic P
  obtain ⟨y, -, hy'⟩ := hz 0
  obtain ⟨w, -, hw'⟩ := hz 1
  obtain ⟨e, he⟩ := P.isAlgEmbedding.exists_iso_comp_eq
    (isAlgEmbedding_bimoduleEmbedding Bicyclic.{u})
  let f := ((underlyingSegalCounit 2).app P.uple).app (op (zeroIndex 2)) ≫
    e.hom.app (op (zeroIndex 2))
  have h1 : SSet.π₀.mk y = SSet.π₀.mk w :=
    (bijective_mapπ₀_of_isWeakEquivalence h).1 (π₀_mk_eq_bicyclic P _ _)
  have h2 : f.app (op ⦋0⦌) y = f.app (op ⦋0⦌) w :=
    congrArg (π₀DiscreteEquiv _) (congrArg (SSet.mapπ₀ f) h1)
  replace hy' := hy'.trans (algCell_constantChain _ _)
  replace hw' := hw'.trans (algCell_constantChain _ _)
  have h3 : homVertexEquiv (stdSimplex.{u}.obj ((zeroIndex 2) (Fin.last 1))) _
      (SSet.const (homVertexEquiv _ _ (bicyclicAlg.{u} 0))) =
      homVertexEquiv (stdSimplex.{u}.obj ((zeroIndex 2) (Fin.last 1))) _
        (SSet.const (homVertexEquiv _ _ (bicyclicAlg.{u} 1))) := by
    have key : ∀ v, (((underlyingSegalCounit 2).app P.uple ≫ P.toMaps).app
        (op (zeroIndex 2))).app (op ⦋0⦌) v =
        ((bimoduleEmbedding Bicyclic.{u}).app (op (zeroIndex 2))).app (op ⦋0⦌)
          (f.app (op ⦋0⦌) v) := fun v => by
      rw [← he]
      rfl
    exact hy'.symm.trans ((key y).trans ((congrArg _ h2).trans ((key w).symm.trans hw')))
  refine hne ((homVertexEquiv _ _).injective ?_)
  have h4 := congrArg (fun φ : stdSimplex.{u}.obj ((zeroIndex 2) (Fin.last 1)) ⟶ _ =>
    φ.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 _))) ((homVertexEquiv _ _).injective h3)
  simpa only [const_app_vertex] using h4

/-- The chain of one bimodule between two algebras. -/
def bimoduleOne (a b m : Bicyclic.{u}) (ha : 1 ≤ a ∧ a * a = a) (hb : 1 ≤ b ∧ b * b = b)
    (hm : a * m = m ∧ m * b = m) : BimoduleChain Bicyclic.{u} 1 :=
  Bicyclic.arrowChain a b m ha.1 ha.2 hb.1 hb.2 hm.1 hm.2

/-- A composite algebra gives its conjugate chain of elements, constant in the last direction,
and no other cell. -/
theorem isFreePathCellOf_chainAlg_iff (K : Fin 2 → SimplexCategory)
    (Q : BimoduleChain Bicyclic.{u} (K 0).len) (z : (monoidNerveSet Bicyclic.{u}).obj (op K)) :
    bicyclicPresentation.IsFreePathCellOf (K := K) (fst _ _ ≫ chainAlg K Q) z ↔
      (show Fin ((K 1).len + 1) →o MonoidChain Bicyclic.{u} (K 0).len from z) =
        OrderHom.const _ (Bicyclic.straighten Q) := by
  have e : bimodulePairing (I := (initFunctor 1).obj K) (m := (K (Fin.last 1)).len)
      (OrderHom.const _ Q) = fst _ _ ≫ chainAlg K Q :=
    bimodulePairing_const (I := (initFunctor 1).obj K) Q
  have hc := hasDegenerateCorners_of_diag (K := K) (OrderHom.const _ Q) fun _ _ => rfl
  refine (iff_of_eq (congrArg (bicyclicPresentation.IsFreePathCellOf (K := K) · z) e)).symm.trans
    ((isFreePathCellOf_bicyclic_iff K (OrderHom.const _ Q) z).trans ⟨?_, fun h => ⟨hc, h.symm⟩⟩)
  rintro ⟨_, rfl⟩
  rfl

/-- A bimodule gives the element got by conjugation to the unit, and no other. -/
theorem isFreePathCellOf_bimodule_bicyclic_iff (Q : BimoduleChain Bicyclic.{u} 1)
    (x : Bicyclic.{u}) :
    (∃ z : (monoidNerveSet Bicyclic.{u}).obj (op ![⦋1⦌, ⦋0⦌]),
      bicyclicPresentation.IsFreePathCellOf (K := ![⦋1⦌, ⦋0⦌])
          (fst _ _ ≫ chainAlg ![⦋1⦌, ⦋0⦌] Q) z ∧
        ((show Fin 1 →o MonoidChain Bicyclic.{u} 1 from z) 0).1 0 1 = x) ↔
      x = Bicyclic.fromOne (Q.1 0 0) * Q.1 0 1 * Bicyclic.toOne (Q.1 1 1) := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (congrArg (fun w : Fin 1 →o MonoidChain Bicyclic.{u} 1 => (w 0).1 0 1)
      ((isFreePathCellOf_chainAlg_iff ![⦋1⦌, ⦋0⦌] Q z).1 hz)).trans
        (Bicyclic.straighten_apply Q (i := 0) (j := 1) (by decide))
  · rintro rfl
    exact ⟨_, (isFreePathCellOf_chainAlg_iff ![⦋1⦌, ⦋0⦌] Q
      (OrderHom.const _ (Bicyclic.straighten Q))).2 rfl,
      Bicyclic.straighten_apply Q (i := 0) (j := 1) (by decide)⟩

/-- The bimodule `(0, i)` from the unit algebra to `(i, i)`. -/
def moritaBimodule (i : ℕ) : BimoduleChain Bicyclic.{u} 1 :=
  bimoduleOne 1 ⟨i, i⟩ ⟨0, i⟩ ⟨le_rfl, one_mul 1⟩
    ⟨Bicyclic.one_le_mk i, Bicyclic.mk_mul_self i⟩ ⟨one_mul _, Bicyclic.zero_mk_mul_mk i⟩

/-- A Morita equivalence is the identity: the bimodule `(0, i)` from the unit to `(i, i)` gives
the 1-morphism `1`, and no other. -/
theorem isFreePathCellOf_moritaBimodule_iff (i : ℕ) (x : Bicyclic.{u}) :
    (∃ z : (monoidNerveSet Bicyclic.{u}).obj (op ![⦋1⦌, ⦋0⦌]),
      bicyclicPresentation.IsFreePathCellOf (K := ![⦋1⦌, ⦋0⦌])
          (fst _ _ ≫ chainAlg ![⦋1⦌, ⦋0⦌] (moritaBimodule i)) z ∧
        ((show Fin 1 →o MonoidChain Bicyclic.{u} 1 from z) 0).1 0 1 = x) ↔ x = 1 := by
  refine (isFreePathCellOf_bimodule_bicyclic_iff _ x).trans (iff_of_eq (congrArg (x = ·) ?_))
  show (⟨0, 0⟩ : Bicyclic.{u}) * ⟨0, i⟩ * ⟨i, 0⟩ = 1
  rw [mul_assoc, Bicyclic.zero_mk_mul_mk_zero]
  rfl

/-- A composite of bimodules over an algebra is their relative tensor product: the cells of
the faces of a chain of two bimodules multiply. -/
theorem isFreePathCellOf_comp_bicyclic (Q : BimoduleChain Bicyclic.{u} 2)
    (z : (monoidNerveSet Bicyclic.{u}).obj (op ![⦋2⦌, ⦋0⦌]))
    (hz : bicyclicPresentation.IsFreePathCellOf (K := ![⦋2⦌, ⦋0⦌])
      (fst _ _ ≫ chainAlg ![⦋2⦌, ⦋0⦌] Q) z) :
    let e := (show Fin 1 →o MonoidChain Bicyclic.{u} 2 from z) 0
    e.1 0 2 = e.1 0 1 * e.1 1 2 ∧
      e.1 0 1 = Bicyclic.fromOne (Q.1 0 0) * Q.1 0 1 * Bicyclic.toOne (Q.1 1 1) ∧
      e.1 0 2 = Bicyclic.fromOne (Q.1 0 0) * (Q.1 0 1 * Q.1 1 2) * Bicyclic.toOne (Q.1 2 2) := by
  intro e
  have he : e = Bicyclic.straighten Q :=
    congrArg (fun w : Fin 1 →o MonoidChain Bicyclic.{u} 2 => w 0)
      ((isFreePathCellOf_chainAlg_iff ![⦋2⦌, ⦋0⦌] Q z).1 hz)
  rw [he]
  refine ⟨((Bicyclic.straighten Q).2.2 0 1 2 (by decide) (by decide)).symm,
    Bicyclic.straighten_apply Q (i := 0) (j := 1) (by decide), ?_⟩
  rw [Q.2.2.2 0 1 2 (by decide) (by decide)]
  exact Bicyclic.straighten_apply Q (i := 0) (j := 2) (by decide)

/-- A map of bimodules over the algebra `(1, 1)`, from `(1, 1)` to `(2, 2)`, gives a cell of the
highest dimension that is not an identity, and that no constant chain gives. -/
theorem exists_isFreePathCellOf_not_const_bicyclic :
    ∃ (c : NDelta.over.{u} ((initFunctor 1).obj ![⦋1⦌, ⦋1⦌]) ⊗ stdSimplex.{u}.obj ⦋1⦌ ⟶
        nerve (OrderedElements (orderedBarFunctor Bicyclic.{u})))
      (z : (monoidNerveSet Bicyclic.{u}).obj (op ![⦋1⦌, ⦋1⦌])),
      bicyclicPresentation.IsFreePathCellOf (K := ![⦋1⦌, ⦋1⦌]) c z ∧
        (((show Fin 2 →o MonoidChain Bicyclic.{u} 1 from z) 0).1 0 1 = 1 ∧
          ((show Fin 2 →o MonoidChain Bicyclic.{u} 1 from z) 1).1 0 1 = ⟨1, 1⟩) ∧
        ∀ 𝒜, ¬ bicyclicPresentation.IsFreePathCellOf (K := ![⦋1⦌, ⦋1⦌]) (fst _ _ ≫ 𝒜) z := by
  let a : Bicyclic.{u} := ⟨1, 1⟩
  have ha : 1 ≤ a ∧ a * a = a := ⟨Bicyclic.one_le_mk 1, Bicyclic.mk_mul_self 1⟩
  let m : Fin 2 → Bicyclic.{u} := ![⟨1, 1⟩, ⟨2, 2⟩]
  have hm : ∀ t, a * m t = m t ∧ m t * a = m t := fun t => by
    fin_cases t <;> constructor <;> ext <;> simp [a, m]
  have h12 : m 0 ≤ m 1 := Bicyclic.le_iff.2 (by simp [m])
  let c : Fin 2 →o BimoduleChain Bicyclic.{u} 1 :=
    ⟨fun t => bimoduleOne a a (m t) ha ha (hm t), Fin.monotone_iff_le_succ.2 fun t => by
      obtain rfl : t = 0 := Subsingleton.elim _ _
      refine BimoduleChain.le_of_forall fun i j _ => ?_
      fin_cases i <;> fin_cases j <;> first | (exact le_rfl) | (exact h12)⟩
  have hc := hasDegenerateCorners_of_diag (K := ![⦋1⦌, ⦋1⦌]) c fun t i => by
    fin_cases i <;> rfl
  have hv0 : (Bicyclic.straighten (c 0)).1 0 1 = 1 := by
    refine (Bicyclic.straighten_apply (c 0) (i := 0) (j := 1) (by decide)).trans ?_
    show (⟨0, 1⟩ : Bicyclic.{u}) * ⟨1, 1⟩ * ⟨1, 0⟩ = 1
    ext <;> simp
  have hv1 : (Bicyclic.straighten (c 1)).1 0 1 = ⟨1, 1⟩ := by
    refine (Bicyclic.straighten_apply (c 1) (i := 0) (j := 1) (by decide)).trans ?_
    show (⟨0, 1⟩ : Bicyclic.{u}) * ⟨2, 2⟩ * ⟨1, 0⟩ = ⟨1, 1⟩
    ext <;> simp
  refine ⟨_, _, (isFreePathCellOf_bicyclic_iff ![⦋1⦌, ⦋1⦌] c _).2 ⟨hc, rfl⟩, ⟨hv0, hv1⟩, ?_⟩
  rintro 𝒜 ⟨y, hy, hy'⟩
  obtain ⟨v, hv⟩ : ∃ v, ((toCorners (bimoduleChainSet Bicyclic.{u})).app
      (op ![⦋1⦌, ⦋1⦌])).app (op ⦋0⦌) y = v := ⟨_, rfl⟩
  let c' : Fin 2 →o BimoduleChain Bicyclic.{u} 1 := v.1
  have h1 : bimoduleVertex ![⦋1⦌, ⦋1⦌] v.1 = algCell ![⦋1⦌, ⦋1⦌] (fst _ _ ≫ 𝒜) :=
    (bimoduleEmbedding_app _ v.1).symm.trans
      ((congrArg (((bimoduleEmbedding Bicyclic.{u}).app (op ![⦋1⦌, ⦋1⦌])).app (op ⦋0⦌))
        ((congrArg Subtype.val hv).symm.trans (toCornersApp_val _ _ y))).trans hy')
  have h2 := MonoidalClosed.curry_injective ((homVertexEquiv _ _).injective h1)
  have h3 : ∀ r, chainAlg ![⦋1⦌, ⦋1⦌] (c' r) = 𝒜 :=
    fun r => (lift_const_comp_bimodulePairing (I := (initFunctor 1).obj ![⦋1⦌, ⦋1⦌]) c' r).symm.trans
      ((congrArg (fun G => lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫ G) h2).trans
        ((lift_fst_assoc _ _ 𝒜).trans (Category.id_comp 𝒜)))
  have h4 : c' 0 = c' 1 := BimoduleChain.ext_of_le fun i j hij =>
    eq_of_orderedAlg_eq ((h3 0).trans (h3 1).symm) hij
  have h5 : Bicyclic.straightenSet.app (op ![⦋1⦌, ⦋1⦌]) ⟨c, hc⟩ =
      Bicyclic.straightenSet.app (op ![⦋1⦌, ⦋1⦌]) v :=
    ((congrArg (π₀DiscreteEquiv _) hy).symm.trans
      (congrArg (Bicyclic.straightenSet.app _) hv))
  have h6 : Bicyclic.straighten (c 0) = Bicyclic.straighten (c 1) :=
    (congrArg (fun w : Fin 2 →o MonoidChain Bicyclic.{u} 1 => w 0) h5).trans
      ((congrArg Bicyclic.straighten h4).trans
        (congrArg (fun w : Fin 2 →o MonoidChain Bicyclic.{u} 1 => w 1) h5).symm)
  have h7 := hv0.symm.trans ((congrArg (fun w : MonoidChain Bicyclic.{u} 1 => w.1 0 1) h6).trans hv1)
  exact Nat.zero_ne_one (congrArg Bicyclic.left h7)

end Bicyclic

end MoritaCellSanity

end HigherCat
