import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory.OverAlgebra
import Canon.AlgebraicTopology.Quasicategory.Operad.Module.Sanity
import Canon.Models.DiagonalNotCocartesian
import Canon.Lemmas.InfinityCat.ModuleColourSlice
import Canon.Lemmas.InfinityCat.DisjointCopies
import Canon.Lemmas.InfinityCat.LabelledBimodules
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.FinPointedArrows
import Canon.Lemmas.SSet.NerveCocartesianLift
import Canon.HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModuleOperad
import Canon.Lemmas.FoundationalLemmas.LabelledBimoduleBound
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.MonoidBimodule
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.ModuleEdges
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.AlgebraLiftInert
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.BimoduleEdges
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.BimoduleTwist
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.CentralEdges
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.LabelledBimoduleEdges
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.RestrictionFibration

/-!
# Tests for left modules over an algebra and right modules among them

* For the identity of `BM^⊗` the two algebras are the colours `a₋` and `a₊`; `LMod_A(BM_m)^⊗`
  has an object over every object of `RM^⊗`, and there is a right `B`-module among them.
* When the part of `BM^⊗` without the module colour is taken for `C^⊗`, both algebras exist and
  there is no bimodule, and no left module over the module colour.
* A left module over the module colour restricts to `A`, and a bimodule restricts to `B`; with
  two copies of the module colour, a module is one over the algebra of its own copy only.
* Words labelled in a preorder are a fibration of ∞-operads over `BM^⊗`, the case of the source.
  There a label `a` is an algebra, the left modules over it have just the labels above `a`, and
  there is a bimodule over `a` and `b` exactly when these have an upper bound.
* The permutations of three letters act on themselves from the two sides, the left action by `A`
  and the right one by `B`, neither by the opposite monoid.  A morphism of left modules over them
  commutes with the action: one that conjugates the algebra is no morphism over `A`.  A morphism
  of bimodules over them commutes with the right action.  `p3_words`, `p3_algebras` and
  `p3_opposites` spell out this model, and `p3_source_case` shows that it is a fibration of
  ∞-operads.
* Morphisms with both algebras fixed need be neither identities nor invertible: among the upper
  bounds of `2` and `3` there is one from `5` to `7` and none back, and for the natural numbers
  under multiplication `x ↦ 0` is one.  Bimodules over `A` and `B` are not a full part of the
  right modules among left `A`-modules: a morphism there may move `B`.
* For a fibration of ∞-operads `q` the map `A'` is a right module over `A` in `Alg(C₋)`, and
  `LMod_A(C_m)^⊗` is an inner fibration over `RM^⊗`.
* The objects of `Alg(C₋)^⊗` over the module colour are the algebras in `C₋`.
* `A'` lies over `RM^⊗` with value `A` at the module colour; for the identity it is a vertex of
  `RMod(Alg(C₋))`.
-/

noncomputable section

namespace SSet.OverAlgebraTests

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

/-- The object of `RM^⊗` of the module colour. -/
abbrev modX : RM := ⟨1, fun _ => .m⟩

/-- A constant map takes its value at every vertex. -/
theorem const_app_zero {X Y : SSet.{u}} (y : Y _⦋0⦌) (x : X _⦋0⦌) :
    (const y : X ⟶ Y).app _ x = y := by
  change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op y = y
  rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

/-- A subcomplex cut out by a condition on vertices holds every vertex with the condition. -/
theorem mem_largestWith_zero {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {s : X _⦋0⦌} (h : R s) :
    s ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  refine OverAlgebra.range_le_largestWith_zero (yonedaEquiv.symm s) (fun x => ?_) _
    ⟨yonedaEquiv (𝟙 _), by rw [← yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]⟩
  rwa [yonedaEquiv_symm_zero, const_app_zero]

/-- The vertex of `Fun_S(A, C)` of a map over `S`. -/
def vertexOf {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C) (hF : F ≫ q = f) :
    (relativeFunctorSpace f q) _⦋0⦌ :=
  yonedaEquiv (pullback.lift (curry (fst A Δ[0] ≫ F)) (𝟙 _) (by
    rw [Category.id_comp, ← yonedaEquiv_symm_zero (yonedaEquiv _), Equiv.symm_apply_apply,
      ← curry_natural_right, Category.assoc, hF]))

/-- The map of `vertexOf F` is `F`. -/
theorem toHom_vertexOf {A S C : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} (F : A ⟶ C) (hF : F ≫ q = f) :
    relativeFunctorSpace.toHom (vertexOf F hF) = F := by
  rw [relativeFunctorSpace.toHom, homOfVertex, vertexOf, ← yonedaEquiv_comp,
    Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- Composing with the image of an identity changes nothing. -/
theorem comp_ihom_map_id {K A S : SSet.{u}} (φ : K ⟶ (ihom A).obj S) :
    φ ≫ (ihom A).map (𝟙 S) = φ :=
  (congrArg (φ ≫ ·) ((ihom A).map_id S)).trans (Category.comp_id φ)

/-- The maps over the identity into `S` are the one map `f`. -/
theorem hom_relativeFunctorSpace_id_ext {K A S : SSet.{u}} {f : A ⟶ S}
    (a b : K ⟶ relativeFunctorSpace f (𝟙 S)) : a = b := by
  have key (c : K ⟶ relativeFunctorSpace f (𝟙 S)) : c ≫ pullback.fst _ _ =
      const (yonedaEquiv (curry (fst A Δ[0] ≫ f))) := by
    have h := congrArg (c ≫ ·) (pullback.condition (f := (ihom A).map (𝟙 S))
      (g := const (X := Δ[0]) (yonedaEquiv (curry (fst A Δ[0] ≫ f)))))
    simpa only [CategoryTheory.Functor.map_id, Category.comp_id, comp_const] using h
  exact pullback.hom_ext ((key a).trans (key b).symm) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The vertices of `Fun_S(A, S)` over the identity are one. -/
theorem vertex_relativeFunctorSpace_id_ext {A S : SSet.{u}} {f : A ⟶ S}
    (a b : (relativeFunctorSpace f (𝟙 S)) _⦋0⦌) : a = b :=
  yonedaEquiv.symm.injective (hom_relativeFunctorSpace_id_ext _ _)

/-- An edge of `BM^⊗` over an inert map is inert. -/
theorem isInertOver_bmProj (e : bmNerve.{u} _⦋1⦌)
    (he : FinPointed.inert (bmProj.app _ e).down.hom) : IsInertOver bmProj e := by
  obtain ⟨e⟩ := e
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact ⟨he, isCocartesianEdge_uliftFunctor_nerveMap (BM.toAss ⋙ Ass.toFinPointed) _
    (OperadModuleSanity.bm_isCoCartesian_of_inert _ he)⟩

/-- The algebra colours as algebras of `BM^⊗`. -/
def idAlgebra (c : Fin 2) : (bmSideAlgebras (𝟙 bmNerve.{u}) c : SSet.{u}) _⦋0⦌ :=
  ⟨vertexOf (bmAlgColour c) (Category.comp_id _), mem_largestWith_zero fun e he => by
    rw [toHom_vertexOf, Category.id_comp]
    exact isInertOver_bmProj _ he.1⟩

/-- `Pr(-, X)` is inert-preserving for every object `X` of `RM^⊗`. -/
theorem range_pr_le : Subcomplex.range (pullback.lift (curry prNerveMap.{u}) (𝟙 _) (by
      rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]) :
        rmNerve.{u} ⟶ leftModuleFamily (𝟙 bmNerve.{u})) ≤
    relativeLeftModuleOperad (𝟙 bmNerve.{u}) :=
  OverAlgebra.range_le_largestWith_zero _ fun x e he => by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, pullback.lift_fst,
      OverAlgebra.mapOfVertex_curry_app, Category.id_comp]
    obtain ⟨x⟩ := x
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    exact OperadModuleSanity.isInertOver_bmProj_pr X e he

/-- The left modules `Pr(-, X)` of `BM^⊗`, as a map out of `RM^⊗`. -/
def idModules : rmNerve.{u} ⟶ relativeLeftModuleOperad (𝟙 bmNerve.{u}) :=
  Subcomplex.lift _ range_pr_le

/-- `LMod_A(BM_m)^⊗` has a section over `RM^⊗`. -/
def idSection : rmNerve.{u} ⟶ leftModuleOperadOver (𝟙 bmNerve.{u}) (idAlgebra 0) :=
  pullback.lift idModules (𝟙 _) (by
    refine (cancel_mono (minusAlgebraOperad (𝟙 bmNerve.{u})).ι).1 (pullback.hom_ext ?_ ?_)
    · have h (φ : rmNerve.{u} ⟶ relativeAlgebraFamily minusBifunctor (𝟙 bmNerve.{u})) :
          φ ≫ pullback.fst _ _ = φ ≫ pullback.snd _ _ ≫ curry minusBifunctor := by
        rw [← pullback.condition, ← Category.assoc, comp_ihom_map_id]
      rw [h, h]
      simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift, idModules,
        Category.assoc, Category.id_comp, Subcomplex.lift_ι_assoc, pullback.lift_snd_assoc,
        relativeLeftModuleOperad.proj]
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift, idModules,
        Category.assoc, Category.id_comp, Subcomplex.lift_ι_assoc, pullback.lift_snd,
        relativeLeftModuleOperad.proj])

/-- The section lies over `RM^⊗`. -/
theorem idSection_proj :
    idSection.{u} ≫ leftModuleOperadOver.proj (𝟙 bmNerve.{u}) (idAlgebra 0) = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- For the identity of `BM^⊗` there is just one left module over each object of `RM^⊗`. -/
theorem proj_idSection :
    leftModuleOperadOver.proj (𝟙 bmNerve.{u}) (idAlgebra 0) ≫ idSection = 𝟙 _ := by
  refine pullback.hom_ext ((cancel_mono (relativeLeftModuleOperad (𝟙 bmNerve.{u})).ι).1 ?_) ?_
  · have hp := leftModuleOperadOver.fst_proj (𝟙 bmNerve.{u}) (idAlgebra 0)
    rw [relativeLeftModuleOperad.proj, leftModuleOperadOver.toLeftModule] at hp
    refine pullback.hom_ext ?_ ?_
    · simp only [idSection, Category.assoc, Category.id_comp, idModules, Subcomplex.lift_ι_assoc,
        pullback.lift_fst]
      rw [← hp, Category.assoc, Category.assoc, ← pullback.condition, comp_ihom_map_id]
    · simp only [idSection, Category.assoc, pullback.lift_fst_assoc, Category.id_comp, idModules,
        Subcomplex.lift_ι_assoc, pullback.lift_snd, Category.comp_id, hp]
  · rw [Category.assoc, idSection, pullback.lift_snd, Category.comp_id, Category.id_comp]
    rfl

/-- The section sends inert edges to inert edges: it is inverse to the projection. -/
theorem isInertOver_idSection (e : rmNerve.{u} _⦋1⦌) (he : IsInertOver rmProj e) :
    IsInertOver (leftModuleOperadOver.proj (𝟙 bmNerve.{u}) (idAlgebra 0) ≫ rmProj)
      (idSection.app _ e) := by
  have : IsIso (leftModuleOperadOver.proj (𝟙 bmNerve.{u}) (idAlgebra 0)) :=
    ⟨⟨idSection, proj_idSection, idSection_proj⟩⟩
  have hv : (leftModuleOperadOver.proj (𝟙 bmNerve.{u}) (idAlgebra 0)).app _ (idSection.app _ e) =
      e := congrArg (fun φ : rmNerve.{u} ⟶ rmNerve.{u} => φ.app _ e) idSection_proj
  refine ⟨?_, DiagonalNotCocartesian.isCocartesianEdge_iso_comp _ _ _ (by rw [hv]; exact he.2)⟩
  change FinPointed.inert (rmProj.app _ ((leftModuleOperadOver.proj _ _).app _ _)).down.hom
  rw [hv]
  exact he.1

/-- The right module of the section. -/
def idRightModule :
    (rightModuleObjects (leftModuleOperadOver.proj (𝟙 bmNerve.{u}) (idAlgebra 0)) : SSet.{u})
      _⦋0⦌ :=
  ⟨vertexOf idSection idSection_proj, mem_largestWith_zero fun e he => by
    rw [toHom_vertexOf]
    exact isInertOver_idSection e he⟩

/-- An example of the source's kind: for the identity of `BM^⊗` there is a left module over
every object, and a right `a₊`-module among the left `a₋`-modules. -/
theorem nonempty_bimoduleObjectsOver_id :
    Nonempty ((bimoduleObjectsOver (𝟙 bmNerve.{u}) (idAlgebra 0) (idAlgebra 1)) _⦋0⦌) :=
  ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm idRightModule) (𝟙 Δ[0])
    (hom_relativeFunctorSpace_id_ext _ _))⟩

/-! ### The map `A'` lifts `A` -/

/-- Over the identity of `BM^⊗` the map `A'` is inverse to the projection of `Alg(C₋)^⊗`. -/
theorem proj_algebraRightModuleLift_id :
    relativeAlgebraOperad.proj minusBifunctor.{u} (𝟙 bmNerve.{u}) assProj bmProj ≫
      algebraRightModuleLift (𝟙 bmNerve.{u}) (idAlgebra 0) = 𝟙 _ := by
  refine (cancel_mono (minusAlgebraOperad (𝟙 bmNerve.{u})).ι).1 (pullback.hom_ext ?_ ?_)
  · have h (φ : (minusAlgebraOperad (𝟙 bmNerve.{u}) : SSet.{u}) ⟶
        relativeAlgebraFamily minusBifunctor (𝟙 bmNerve.{u})) :
        φ ≫ pullback.fst _ _ = φ ≫ pullback.snd _ _ ≫ curry minusBifunctor := by
      rw [← pullback.condition, ← Category.assoc, comp_ihom_map_id]
    rw [h, h]
    simp only [algebraRightModuleLift, relativeAlgebraOperad.proj, Category.assoc,
      Category.id_comp, Subcomplex.lift_ι_assoc, pullback.lift_snd_assoc]
  · simp only [algebraRightModuleLift, relativeAlgebraOperad.proj, Category.assoc,
      Category.id_comp, Subcomplex.lift_ι_assoc, pullback.lift_snd, Category.comp_id]

/-- `A'` is a right module in `Alg(C₋)^⊗` lifting `A`: for the identity of `BM^⊗` it sends inert
edges to inert ones, so is a vertex of `RMod(Alg(C₋))`, and at the module colour it is `A`; and
`LMod_A(BM_m)^⊗` is `RM^⊗`. -/
theorem algebraRightModuleLift_id_mem_rightModuleObjects :
    ∃ M : (rightModuleObjects (relativeAlgebraOperad.proj minusBifunctor.{u} (𝟙 bmNerve.{u})
        assProj bmProj) : SSet.{u}) _⦋0⦌,
      relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ M) =
          algebraRightModuleLift (𝟙 bmNerve.{u}) (idAlgebra 0) ∧
        mapOfVertex (((relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ M)) ≫
          (minusAlgebraOperad (𝟙 bmNerve.{u})).ι ≫ pullback.fst _ _).app _ (rmVertex modX)) =
            bmAlgColour 0 ∧
        IsIso (leftModuleOperadOver.proj (𝟙 bmNerve.{u}) (idAlgebra 0)) := by
  have hp := algebraRightModuleLift_proj (𝟙 bmNerve.{u}) (idAlgebra 0)
  refine ⟨⟨vertexOf _ hp, mem_largestWith_zero fun e he => ?_⟩, toHom_vertexOf _ hp, ?_,
    ⟨⟨idSection, proj_idSection, idSection_proj⟩⟩⟩
  · rw [toHom_vertexOf]
    have : IsIso (relativeAlgebraOperad.proj minusBifunctor.{u} (𝟙 bmNerve.{u}) assProj bmProj) :=
      ⟨⟨_, proj_algebraRightModuleLift_id, hp⟩⟩
    have hv : (relativeAlgebraOperad.proj minusBifunctor.{u} (𝟙 bmNerve.{u}) assProj bmProj).app _
        ((algebraRightModuleLift (𝟙 bmNerve.{u}) (idAlgebra 0)).app _ e) = e :=
      congrArg (fun φ : rmNerve.{u} ⟶ rmNerve.{u} => φ.app _ e) hp
    refine ⟨?_, DiagonalNotCocartesian.isCocartesianEdge_iso_comp _ _ _ (by rw [hv]; exact he.2)⟩
    change FinPointed.inert (rmProj.app _ ((relativeAlgebraOperad.proj _ _ _ _).app _ _)).down.hom
    rw [hv]
    exact he.1
  · exact ((congrArg (fun φ : rmNerve.{u} ⟶ (minusAlgebraOperad (𝟙 bmNerve.{u}) : SSet.{u}) =>
      mapOfVertex ((φ ≫ (minusAlgebraOperad (𝟙 bmNerve.{u})).ι ≫ pullback.fst _ _).app _
        (rmVertex modX))) (toHom_vertexOf _ hp)).trans
      (algebraRightModuleLift_module _ _)).trans (toHom_vertexOf _ (Category.comp_id _))

/-! ### Values at the vertices -/

variable {C : SSet.{u}} (q : C ⟶ bmNerve.{u})

/-- A left module over the module colour restricts to `A` on the algebra letters. -/
theorem leftModuleOperadOver_restrict_eq (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌)
    (v : (leftModuleOperadOver q A) _⦋0⦌)
    (hv : (leftModuleOperadOver.proj q A).app _ v = rmVertex modX) :
    assToLM ≫ mapOfVertex ((pullback.fst _ _ : leftModuleFamily q ⟶ _).app _
        ((relativeLeftModuleOperad q).ι.app _ ((leftModuleOperadOver.toLeftModule q A).app _ v))) =
      relativeFunctorSpace.toHom ((bmSideAlgebras q 0).ι.app _ A) := by
  have h := congrArg (fun φ : leftModuleOperadOver q A ⟶ (ihom assNerve.{u}).obj C => φ.app _ v)
    (congrArg (· ≫ (minusAlgebraOperad q).ι ≫ pullback.fst _ _) (pullback.condition
      (f := relativeLeftModuleOperad.toMinusAlgebras q) (g := algebraRightModuleLift q A)))
  have ht : relativeLeftModuleOperad.toMinusAlgebras q ≫ (minusAlgebraOperad q).ι ≫
      pullback.fst _ _ =
        (relativeLeftModuleOperad q).ι ≫ pullback.fst _ _ ≫ (pre assToLM).app C := by
    rw [relativeLeftModuleOperad.toMinusAlgebras, Subcomplex.lift_ι_assoc, pullback.lift_fst]
  rw [← algebraRightModuleLift_module q A, ← hv, ← OverAlgebra.mapOfVertex_pre_app]
  simp only [Category.assoc, ht] at h
  exact congrArg mapOfVertex h

/-- Composing the functor of a vertex is the image of the vertex. -/
theorem mapOfVertex_comp {A D E : SSet.{u}} (φ : D ⟶ E) (w : ((ihom A).obj D) _⦋0⦌) :
    mapOfVertex w ≫ φ = mapOfVertex (((ihom A).map φ).app _ w) := by
  rw [mapOfVertex, mapOfVertex, Category.assoc, ← uncurry_natural_right, yonedaEquiv_symm_comp]

/-- Restricting the functor of a vertex of `Fun_S(A, D)` and composing it is the image of the
vertex. -/
theorem pre_toHom_comp {A A' S D E : SSet.{u}} {f : A ⟶ S} {p : D ⟶ S} (g : A' ⟶ A) (φ : D ⟶ E)
    (w : (relativeFunctorSpace f p) _⦋0⦌) :
    g ≫ relativeFunctorSpace.toHom w ≫ φ =
      mapOfVertex (((pullback.fst _ _ : relativeFunctorSpace f p ⟶ _) ≫ (pre g).app D ≫
        (ihom A').map φ).app _ w) := by
  rw [← Category.assoc]
  exact (congrArg (· ≫ φ) (OverAlgebra.mapOfVertex_pre_app g
    ((pullback.fst _ _ : relativeFunctorSpace f p ⟶ _).app _ w)).symm).trans (mapOfVertex_comp _ _)

/-- `A'` lifts `A`: for every algebra `A` in `C₋` it lies over `RM^⊗` and its value at the
module colour is `A`; the left modules over `A` restrict along it. -/
theorem algebraRightModuleLift_lifts (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌) :
    algebraRightModuleLift q A ≫ relativeAlgebraOperad.proj minusBifunctor q assProj bmProj = 𝟙 _ ∧
      mapOfVertex ((algebraRightModuleLift q A ≫ (minusAlgebraOperad q).ι ≫ pullback.fst _ _).app _
        (rmVertex modX)) = relativeFunctorSpace.toHom ((bmSideAlgebras q 0).ι.app _ A) ∧
      leftModuleOperadOver.toLeftModule q A ≫ relativeLeftModuleOperad.toMinusAlgebras q =
        leftModuleOperadOver.proj q A ≫ algebraRightModuleLift q A :=
  ⟨algebraRightModuleLift_proj q A, algebraRightModuleLift_module q A, pullback.condition⟩

/-- A bimodule restricts to `B` on the algebra of `C₊`: its underlying modules at the letters of
`Assoc^⊗` are those of `B`. -/
theorem bimoduleObjectsOver_restrict_eq (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌)
    (B : (bmSideAlgebras q 1 : SSet.{u}) _⦋0⦌) (v : (bimoduleObjectsOver q A B) _⦋0⦌) :
    assToRM ≫ relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ ((pullback.fst _ _ :
      bimoduleObjectsOver q A B ⟶ rightModuleObjects (leftModuleOperadOver.proj q A)).app _ v)) ≫
        leftModuleOperadOver.toModule q A =
      relativeFunctorSpace.toHom ((bmSideAlgebras q 1).ι.app _ B) := by
  have hv : (bimoduleAlgebraRestriction q A).app _ ((pullback.fst _ _ :
      bimoduleObjectsOver q A B ⟶ rightModuleObjects (leftModuleOperadOver.proj q A)).app _ v) =
        (bmSideAlgebras q 1).ι.app _ B := by
    rw [← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply, const_app_zero]
  rw [pre_toHom_comp, ← NatTrans.comp_app_apply, ← bimoduleAlgebraRestriction_fst,
      NatTrans.comp_app_apply, hv]
  rfl

/-- A vertex of a function complex is evaluated by its map. -/
theorem mapOfVertex_app_eq {A D : SSet.{u}} (v : ((ihom A).obj D) _⦋0⦌) (x : A _⦋0⦌) :
    (mapOfVertex v).app _ x = ((ihom.ev A).app D).app _ (x, v) := by
  have h : (uncurry (yonedaEquiv.symm v)).app (op ⦋0⦌)
      ((x, (stdSimplex.isTerminalObj₀.from A).app _ x) : A _⦋0⦌ × (Δ[0] : SSet.{u}) _⦋0⦌) =
        ((ihom.ev A).app D).app _ (x, (yonedaEquiv.symm v).app _
          ((stdSimplex.isTerminalObj₀.from A).app _ x)) := by
    rw [uncurry_eq]
    rfl
  refine h.trans (congrArg (fun t ↦ ((ihom.ev A).app D).app (op ⦋0⦌) (x, t)) ?_)
  rw [yonedaEquiv_symm_zero, const_app_zero]

/-- The functor from the algebra letters of `RM^⊗` underlying a simplex of bimodules. -/
abbrev restrictedDiagram (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌)
    (B : (bmSideAlgebras q 1 : SSet.{u}) _⦋0⦌) :
    bimoduleObjectsOver q A B ⟶ (ihom assNerve.{u}).obj C :=
  (pullback.fst _ _ :
      bimoduleObjectsOver q A B ⟶ rightModuleObjects (leftModuleOperadOver.proj q A)) ≫
    (rightModuleObjects (leftModuleOperadOver.proj q A)).ι ≫ pullback.fst _ _ ≫
      (pre assToRM.{u}).app (leftModuleOperadOver q A) ≫
        (ihom assNerve.{u}).map (leftModuleOperadOver.toModule q A)

/-- In every dimension the restriction of a bimodule to the algebra letters of `RM^⊗` is `B`
itself, so a morphism of bimodules moves `B` by the identity only. -/
theorem bimoduleObjectsOver_restrict_simplices (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌)
    (B : (bmSideAlgebras q 1 : SSet.{u}) _⦋0⦌) :
    restrictedDiagram q A B =
      const ((pullback.fst _ _ : relativeFunctorSpace (bmAlgColour 1) q ⟶ _).app _
        ((bmSideAlgebras q 1).ι.app _ B)) := by
  rw [restrictedDiagram, ← bimoduleAlgebraRestriction_fst, pullback.condition_assoc, const_comp,
    comp_const]

/-- In every dimension the restriction of a left module over `X` to the algebra letters is `A`
after `∧'`, so a morphism of left modules moves `A` by the identity only. -/
theorem leftModuleOperadOver_restrict_simplices (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌) :
    leftModuleOperadOver.toLeftModule q A ≫ (relativeLeftModuleOperad q).ι ≫ pullback.fst _ _ ≫
        (pre assToLM).app C =
      leftModuleOperadOver.proj q A ≫ curry (assNerve.{u} ◁ tauNerveMap ≫ wedgeNerveMap ≫
        relativeFunctorSpace.toHom ((bmSideAlgebras q 0).ι.app _ A)) := by
  have h := congrArg (· ≫ (minusAlgebraOperad q).ι ≫ pullback.fst _ _) (pullback.condition
    (f := relativeLeftModuleOperad.toMinusAlgebras q) (g := algebraRightModuleLift q A))
  simp only [Category.assoc, algebraRightModuleLift_comp_fst,
    relativeLeftModuleOperad.toMinusAlgebras, Subcomplex.lift_ι_assoc, pullback.lift_fst] at h
  exact h

/-- The functor of a bimodule sends inert edges of `RM^⊗` to inert edges. -/
theorem bimoduleObjectsOver_inert (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌)
    (B : (bmSideAlgebras q 1 : SSet.{u}) _⦋0⦌) (v : (bimoduleObjectsOver q A B) _⦋0⦌)
    (e : rmNerve.{u} _⦋1⦌) (he : IsInertOver rmProj e) :
    IsInertOver (leftModuleOperadOver.proj q A ≫ rmProj)
      ((relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ ((pullback.fst _ _ :
        bimoduleObjectsOver q A B ⟶ rightModuleObjects
            (leftModuleOperadOver.proj q A)).app _ v))).app
          _ e) :=
  OverAlgebra.of_mem_largestWith_zero ((pullback.fst _ _ :
    bimoduleObjectsOver q A B ⟶ rightModuleObjects (leftModuleOperadOver.proj q A)).app _ v).2 e he

/-- A left module over the module colour has an underlying object over the colour `m`. -/
theorem toModule_over (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌)
    (v : (leftModuleOperadOver q A) _⦋0⦌) :
    q.app _ ((leftModuleOperadOver.toModule q A).app _ v) =
      prModuleSlice.app _ ((leftModuleOperadOver.proj q A).app _ v) :=
  congrArg (fun φ : leftModuleOperadOver q A ⟶ bmNerve.{u} => φ.app _ v)
    (leftModuleOperadOver.toModule_comp q A)

/-- A vertex of a function complex is determined by its functor. -/
theorem mapOfVertex_injective {A D : SSet.{u}} {F G : ((ihom A).obj D) _⦋0⦌}
    (h : mapOfVertex F = mapOfVertex G) : F = G := by
  have key : ∀ H : ((ihom A).obj D) _⦋0⦌,
      uncurry (yonedaEquiv.symm H) = fst A Δ[0] ≫ mapOfVertex H := fun H => by
    rw [mapOfVertex, ← Category.assoc]
    conv_lhs => rw [← Category.id_comp (uncurry _)]
    congr 1
    exact CartesianMonoidalCategory.hom_ext _ _
      (by simp only [Category.id_comp, comp_lift, Category.comp_id, lift_fst])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply yonedaEquiv.symm.injective
  rw [← curry_uncurry (yonedaEquiv.symm F), ← curry_uncurry (yonedaEquiv.symm G), key, key, h]

/-- In the case of the source, `q` a fibration of ∞-operads: `A'` is a map of ∞-operads, so a
vertex of `RMod(Alg(C₋))` lifting `A`, and `LMod_A(C_m)^⊗` is an inner fibration over `RM^⊗`. -/
theorem algebraRightModuleLift_mem_rightModuleObjects (hq : IsFibrationOfOperads bmProj q)
    (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌) :
    (∃ M : (rightModuleObjects (relativeAlgebraOperad.proj minusBifunctor q assProj bmProj) :
        SSet.{u}) _⦋0⦌,
      relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ M) =
        algebraRightModuleLift q A) ∧
    InnerFibration (leftModuleOperadOver.proj q A) := by
  have : InnerFibration q := ⟨hq.1.1⟩
  have hp := algebraRightModuleLift_proj q A
  refine ⟨⟨⟨vertexOf _ hp, mem_largestWith_zero fun e he => ?_⟩, toHom_vertexOf _ hp⟩,
    FoundationalLemmas.OverAlgebra.innerFibration_leftModuleOperadOver_proj q A⟩
  rw [toHom_vertexOf]
  exact FoundationalLemmas.OverAlgebra.isInertOver_algebraRightModuleLift q A hq e he

/-! ### Objects of `Alg(C₋)^⊗` over the module colour -/

/-- The object of `Alg(C₋)^⊗` that `A'` takes at the module colour. -/
abbrev liftAtModule (A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌) :
    (minusAlgebraOperad q : SSet.{u}) _⦋0⦌ :=
  (algebraRightModuleLift q A).app _ (rmVertex modX)

/-- Over the module colour the bifunctor is the colour `a₋`. -/
theorem lift_const_modX_minusBifunctor :
    lift (𝟙 assNerve.{u}) (const (rmVertex modX)) ≫ minusBifunctor = bmAlgColour 0 := by
  rw [← Category.assoc, lift_whiskerLeft, const_comp, ← Category.assoc,
    show lift (𝟙 assNerve.{u}) (const (tauNerveMap.app _ (rmVertex modX))) ≫ wedgeNerveMap = 𝟙 _
      from ?_, Category.id_comp]
  refine SSet.hom_ext fun k => ?_
  ext s
  refine congrArg ULift.up (Eq.trans ?_ ((congrArg (fun G : Assoc ⥤ Assoc => s.down ⋙ G)
    Ass.prod'_one_wedge).trans (Functor.comp_id s.down)))
  refine Eq.trans ?_ (Functor.assoc _ _ _)
  refine congrArg (fun H : Fin _ ⥤ Assoc × FinPointed.Triv => H ⋙ Ass.wedge) ?_
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j g => ?_
  exact Eq.trans (b := (s.down ⋙ Functor.prod' (𝟭 Assoc) ((Functor.const Assoc).obj
      (show FinPointed.Triv from (1 : ℕ)))).map g)
    (Prod.ext rfl ((RM.reverse ⋙ LM.toTriv).map_id (RM.mk 1 fun _ => LM.Color.m)))
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- A vertex of a function complex over `S` is determined by its map. -/
theorem toHom_injective {A S D : SSet.{u}} {f : A ⟶ S} {p : D ⟶ S}
    {v w : (relativeFunctorSpace f p) _⦋0⦌}
    (h : relativeFunctorSpace.toHom v = relativeFunctorSpace.toHom w) : v = w := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
  rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
  exact congrArg _ (mapOfVertex_injective h)

/-- The algebras in `C₋` are the objects of `Alg(C₋)^⊗` over the module colour, each the value of
`A'` at that colour for exactly one `A`; the left modules over `A` are those restricting to it. -/
theorem algebras_eq_fibre_minusAlgebraOperad
    (w : (minusAlgebraOperad q : SSet.{u}) _⦋0⦌)
    (hw : (relativeAlgebraOperad.proj minusBifunctor q assProj bmProj).app _ w = rmVertex modX) :
    ∃! A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌, liftAtModule q A = w ∧
      ∀ v : (leftModuleOperadOver q A) _⦋0⦌,
        (leftModuleOperadOver.proj q A).app _ v = rmVertex modX →
        (relativeLeftModuleOperad.toMinusAlgebras q).app _
          ((leftModuleOperadOver.toLeftModule q A).app _ v) = w := by
  set F := mapOfVertex ((pullback.fst _ _ : relativeAlgebraFamily minusBifunctor q ⟶ _).app _
    ((minusAlgebraOperad q).ι.app _ w))
  have hF : F ≫ q = bmAlgColour 0 := by
    rw [mapOfVertex_comp, ← NatTrans.comp_app_apply, pullback.condition, NatTrans.comp_app_apply]
    rw [show (pullback.snd _ _ : relativeAlgebraFamily minusBifunctor q ⟶ _).app _
      ((minusAlgebraOperad q).ι.app _ w) = rmVertex modX from hw,
      OverAlgebra.mapOfVertex_curry_app, lift_const_modX_minusBifunctor]
  let A : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌ :=
    ⟨vertexOf F hF, mem_largestWith_zero fun e he => by
      rw [toHom_vertexOf]
      exact OverAlgebra.of_mem_largestWith_zero w.2 e he⟩
  have hfst : ∀ A' : (bmSideAlgebras q 0 : SSet.{u}) _⦋0⦌,
      mapOfVertex ((pullback.fst _ _ : relativeAlgebraFamily minusBifunctor q ⟶ _).app _
        ((minusAlgebraOperad q).ι.app _ (liftAtModule q A'))) =
      relativeFunctorSpace.toHom ((bmSideAlgebras q 0).ι.app _ A') := fun A' => by
    rw [← algebraRightModuleLift_module]
    rfl
  have hA : liftAtModule q A = w := by
    refine Subtype.ext ?_
    refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
      refine congrArg _ (mapOfVertex_injective ?_)
      exact (hfst A).trans (toHom_vertexOf F hF)
    · rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
      refine congrArg _ (Eq.trans ?_ hw.symm)
      exact congrArg (fun φ : rmNerve.{u} ⟶ rmNerve.{u} => φ.app (op ⦋0⦌) (rmVertex modX))
        (algebraRightModuleLift_proj q A)
  refine ⟨A, ⟨hA, fun v hv => ?_⟩, fun A' hA' => Subtype.ext (toHom_injective ?_)⟩
  · rw [← NatTrans.comp_app_apply, leftModuleOperadOver.toLeftModule, pullback.condition,
      NatTrans.comp_app_apply]
    exact (congrArg _ hv).trans hA
  · exact (hfst A').symm.trans ((congrArg (fun z => mapOfVertex ((pullback.fst _ _ :
      relativeAlgebraFamily minusBifunctor q ⟶ _).app _ ((minusAlgebraOperad q).ι.app _ z)))
        hA'.1).trans (toHom_vertexOf F hF).symm)

/-! ### The part without modules -/

/-- The objects of `BM^⊗` without a letter of the module colour. -/
def noModule : bmNerve.{u}.Subcomplex :=
  fullSubcomplex bmNerve fun v => ∀ i, (v.down.obj 0).lo i = (v.down.obj 0).hi i

/-- A map into `BM^⊗` with all vertices free of the module colour lands in `noModule`. -/
theorem range_le_noModule {X : SSet.{u}} (f : X ⟶ bmNerve.{u})
    (h : ∀ (x : X _⦋0⦌) (i), ((f.app _ x).down.obj 0).lo i = ((f.app _ x).down.obj 0).hi i) :
    Subcomplex.range f ≤ noModule := by
  rintro k _ ⟨x, rfl⟩ φ
  rw [← NatTrans.naturality_apply]
  exact h _

/-- The algebra colours as algebras of the part without modules. -/
def noModuleAlgebra (c : Fin 2) : (bmSideAlgebras noModule.{u}.ι c : SSet.{u}) _⦋0⦌ :=
  ⟨vertexOf (Subcomplex.lift (bmAlgColour c) (range_le_noModule _ fun _ _ => rfl))
      (Subcomplex.lift_ι _ _), mem_largestWith_zero fun e he => by
    rw [toHom_vertexOf]
    have h := isInertOver_bmProj ((bmAlgColour c).app _ e) he.1
    refine ⟨h.1, fun n σ τ hσ sq => ?_⟩
    obtain ⟨⟨l⟩⟩ := h.2 n (σ ≫ noModule.ι) τ (by rw [NatTrans.comp_app_apply, hσ]; rfl)
      ⟨by rw [Category.assoc, sq.w]⟩
    have hl : Subcomplex.range l.l ≤ noModule := range_le_noModule _ fun x => by
      have hx : x = (horn.const n 0 (x 0) (op ⦋0⦌)).1 :=
        stdSimplex.ext _ _ fun j => by fin_cases j; rfl
      rw [hx]
      have h' := congrArg (fun f => f.app (op ⦋0⦌) (horn.const n 0 (x 0) (op ⦋0⦌))) l.fac_left
      rw [show l.l.app (op ⦋0⦌) (horn.const n 0 (x 0) (op ⦋0⦌)).1 = _ from h']
      have hmem := (σ.app (op ⦋0⦌) (horn.const n 0 (x 0) (op ⦋0⦌))).2 (𝟙 _)
      rw [op_id, Functor.map_id_apply] at hmem
      exact hmem
    exact ⟨⟨{ l := Subcomplex.lift l.l hl
              fac_left := (cancel_mono noModule.ι).1 (by
                rw [Category.assoc, Subcomplex.lift_ι, l.fac_left])
              fac_right := by rw [← Category.assoc, Subcomplex.lift_ι, l.fac_right] }⟩⟩⟩

/-- The module colour is not free of itself. -/
theorem not_noModule_modX :
    ¬ ∀ i, ((prModuleSlice.{u}.app _ (rmVertex modX)).down.obj 0).lo i =
      ((prModuleSlice.{u}.app _ (rmVertex modX)).down.obj 0).hi i := fun h =>
  absurd (h ⟨0, by exact Nat.one_pos⟩) (by decide)

/-- Where there is no module colour there is no left module over it. -/
theorem isEmpty_leftModules_noModule (v : (leftModuleOperadOver noModule.{u}.ι
    (noModuleAlgebra 0)) _⦋0⦌) :
    (leftModuleOperadOver.proj noModule.ι (noModuleAlgebra 0)).app _ v ≠ rmVertex modX :=
        fun hv => by
  have hmem := ((leftModuleOperadOver.toModule noModule.ι (noModuleAlgebra 0)).app _ v).2 (𝟙 _)
  rw [op_id, Functor.map_id_apply] at hmem
  have h := toModule_over noModule.ι (noModuleAlgebra 0) v
  rw [hv] at h
  refine not_noModule_modX ?_
  rw [← h]
  exact hmem

/-- An example that fails: the two algebras exist and have no bimodule. -/
theorem isEmpty_bimoduleObjectsOver_noModule :
    IsEmpty ((bimoduleObjectsOver noModule.{u}.ι (noModuleAlgebra 0) (noModuleAlgebra 1))
      _⦋0⦌) := by
  refine ⟨fun v => ?_⟩
  have M := (rightModuleObjects _).ι.app _ ((pullback.fst _ _ :
    bimoduleObjectsOver noModule.{u}.ι (noModuleAlgebra 0) (noModuleAlgebra 1) ⟶
      rightModuleObjects (leftModuleOperadOver.proj noModule.ι (noModuleAlgebra 0))).app _ v)
  exact isEmpty_leftModules_noModule ((relativeFunctorSpace.toHom M).app _ (rmVertex modX))
    (congrArg (fun φ : rmNerve.{u} ⟶ rmNerve.{u} => φ.app _ (rmVertex modX))
      (relativeFunctorSpace.toHom_over_base M))

/-! ### Two copies of the module colour

`q` is the slice at the module colour, times the nerve of the codiscrete category on two points:
then there are algebras `A_b` for each point `b`, and the left module at the point `b'` is one
over `A_b` only when `b = b'`. -/

/-- The nerve of the codiscrete category on two points. -/
abbrev twoPts : SSet.{u} := nerve (Codiscrete (ULift.{u} Bool))

/-- The vertex of a point. -/
abbrev pt (b : Bool) : twoPts.{u} _⦋0⦌ := ComposableArrows.mk₀ ⟨⟨b⟩⟩

/-- Two copies of `LM^⊗` over `BM^⊗`. -/
abbrev twoQ : lmNerve.{u} ⊗ twoPts.{u} ⟶ bmNerve.{u} := fst _ _ ≫ lmModuleSlice

/-- The algebra letters of the slice have the colour `a₋`. -/
theorem assToLM_lmModuleSlice : assToLM.{u} ≫ lmModuleSlice = bmAlgColour 0 := by
  have h : Ass.toLM ⋙ lmModuleSliceFunctor = BM.algColour 0 := by
    have hobj (x : Assoc) : (Ass.toLM ⋙ lmModuleSliceFunctor).obj x = (BM.algColour 0).obj x :=
      BM.eq_of_colours (BM.length_prSupport_modWord _)
        (fun k => if_pos (c := (LM.Color.m = LM.Color.m)) (t := (0 : Fin 2)) (e := (1 : Fin 2)) rfl)
        (fun k => if_neg (c := (LM.Color.a = LM.Color.m)) (t := (1 : Fin 2)) (fun h => by cases h))
    exact CategoryTheory.Functor.hext hobj fun x y f =>
      BM.Hom.heq_of_val (hobj x) (hobj y) fun k => BM.prFibre_modWord (Ass.toLM.map f) k
  rw [lmModuleSlice_eq, assToLM, bmAlgColour, ← CategoryTheory.Functor.map_comp]
  exact congrArg (fun F : Assoc ⥤ BM => uliftFunctor.{u}.map (nerveMap F)) h

/-- Over pointed sets the two copies map as `LM^⊗` does. -/
theorem twoQ_bmProj : twoQ.{u} ≫ bmProj = fst _ _ ≫ lmProj := by
  rw [Category.assoc, lmModuleSlice_bmProj]

/-- The algebra letters at a point lie over `a₋`. -/
theorem pt_over (b : Bool) :
    (assToLM ≫ lift (𝟙 _) (const (pt b))) ≫ twoQ.{u} = bmAlgColour 0 := by
  rw [Category.assoc, lift_fst_assoc, Category.id_comp, assToLM_lmModuleSlice]

/-- The algebra at a point. -/
def ptAlgebra (b : Bool) : (bmSideAlgebras twoQ.{u} 0 : SSet.{u}) _⦋0⦌ :=
  ⟨vertexOf _ (pt_over b),
    mem_largestWith_zero fun e he => by
      rw [toHom_vertexOf, twoQ_bmProj]
      exact isInertOver_lift_id_const lmProj (pt b) _ (OverAlgebra.isInertOver_assToLM he)⟩

/-- The left module at a point, over the module colour. -/
def ptModule (b : Bool) : (relativeLeftModuleOperad twoQ.{u} : SSet.{u}) _⦋0⦌ :=
  ⟨yonedaEquiv (pullback.lift (curry (fst _ _ ≫ lift (𝟙 lmNerve.{u}) (const (pt b))))
      (yonedaEquiv.symm (rmVertex modX)) (by
        rw [← curry_natural_right, ← curry_natural_left, Category.assoc, lift_fst_assoc,
          Category.id_comp, ← Category.assoc, comp_lift, Category.comp_id, comp_const,
          yonedaEquiv_symm_zero]
        congr 2)),
    mem_largestWith_zero fun e he => by
      rw [← yonedaEquiv_comp, pullback.lift_fst, mapOfVertex, Equiv.symm_apply_apply,
        uncurry_curry, lift_fst_assoc, Category.id_comp, twoQ_bmProj]
      exact isInertOver_lift_id_const lmProj (pt b) e he⟩

/-- The functor of the module at `b`. -/
theorem mapOfVertex_ptModule (b : Bool) :
    mapOfVertex ((pullback.fst _ _ : leftModuleFamily twoQ.{u} ⟶ _).app _
      ((relativeLeftModuleOperad twoQ.{u}).ι.app _ (ptModule b))) = lift (𝟙 _) (const (pt b)) := by
  change mapOfVertex ((pullback.fst _ _ : leftModuleFamily twoQ.{u} ⟶ _).app _ (yonedaEquiv _)) = _
  rw [← yonedaEquiv_comp, pullback.lift_fst, mapOfVertex, Equiv.symm_apply_apply, uncurry_curry,
    lift_fst_assoc, Category.id_comp]

/-- The module at `b` lies over the module colour. -/
theorem proj_ptModule (b : Bool) :
    (relativeLeftModuleOperad.proj twoQ.{u}).app _ (ptModule b) = rmVertex modX := by
  change (pullback.snd _ _ : leftModuleFamily twoQ.{u} ⟶ _).app _ (yonedaEquiv _) = _
  rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- The module at `b` is a left module over the algebra at `b`, and over no other. -/
theorem leftModules_twoPts_iff (b b' : Bool) :
    (∃ v : (leftModuleOperadOver twoQ.{u} (ptAlgebra b)) _⦋0⦌,
      (leftModuleOperadOver.proj twoQ.{u} (ptAlgebra b)).app _ v = rmVertex modX ∧
        (leftModuleOperadOver.toLeftModule twoQ.{u} (ptAlgebra b)).app _ v = ptModule b') ↔
            b = b' := by
  constructor
  · rintro ⟨v, hv, hw⟩
    have h := leftModuleOperadOver_restrict_eq twoQ.{u} (ptAlgebra b) v hv
    rw [hw, mapOfVertex_ptModule] at h
    have h' := congrArg (fun φ : assNerve.{u} ⟶ lmNerve.{u} ⊗ twoPts.{u} =>
      ((φ ≫ snd _ _).app (op ⦋0⦌) (ULift.up
          (ComposableArrows.mk₀ (show Assoc from (0 : ℕ))))).obj 0)
      (h.trans (toHom_vertexOf _ (pt_over b)))
    simp only [Category.assoc, lift_snd] at h'
    exact (congrArg (fun c : Codiscrete (ULift.{u} Bool) => c.as.down) h').symm
  · rintro rfl
    refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm (ptModule b))
      (yonedaEquiv.symm (rmVertex modX)) (yonedaEquiv.injective ?_)), ?_, ?_⟩
    · rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine Subtype.ext (yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)) <;>
        rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
      · refine congrArg _ (mapOfVertex_injective ?_)
        refine Eq.trans ?_ (algebraRightModuleLift_module twoQ.{u} (ptAlgebra b)).symm
        change mapOfVertex (((relativeLeftModuleOperad.toMinusAlgebras twoQ.{u}) ≫
          (minusAlgebraOperad twoQ.{u}).ι ≫ pullback.fst _ _).app _ (ptModule b)) = _
        rw [relativeLeftModuleOperad.toMinusAlgebras, Subcomplex.lift_ι_assoc, pullback.lift_fst,
          NatTrans.comp_app_apply, NatTrans.comp_app_apply, OverAlgebra.mapOfVertex_pre_app,
          mapOfVertex_ptModule]
        exact (toHom_vertexOf _ (pt_over b)).symm
      · refine congrArg _ ?_
        change ((relativeLeftModuleOperad.toMinusAlgebras twoQ.{u}) ≫
          (minusAlgebraOperad twoQ.{u}).ι ≫ pullback.snd _ _).app _ (ptModule b) =
            (algebraRightModuleLift twoQ.{u} (ptAlgebra b) ≫
              relativeAlgebraOperad.proj minusBifunctor twoQ.{u} assProj bmProj).app _
                  (rmVertex modX)
        rw [relativeLeftModuleOperad.toMinusAlgebras, Subcomplex.lift_ι_assoc, pullback.lift_snd,
          algebraRightModuleLift_proj]
        exact proj_ptModule b
    · rw [leftModuleOperadOver.proj, ← yonedaEquiv_comp, pullback.lift_snd,
        Equiv.apply_symm_apply]
    · rw [leftModuleOperadOver.toLeftModule, ← yonedaEquiv_comp, pullback.lift_fst,
        Equiv.apply_symm_apply]


/-! ### Two disjoint copies of `BM^⊗`

Every edge stays in its copy, so a module stays in the copy of its algebras. -/

open DisjointCopies (apartPts apart copiesQ apart_map_edge hom_ext_apartPts isInertOver_copy
  dropLetters)

/-- The algebra of one copy at the colour `c`. -/
def copyAlgebra (c : Fin 2) (b : Bool) : (bmSideAlgebras copiesQ.{u} c : SSet.{u}) _⦋0⦌ :=
  ⟨vertexOf (lift (bmAlgColour c) (const (apart b))) (lift_fst _ _),
    mem_largestWith_zero fun e he => by
      rw [toHom_vertexOf, show lift (bmAlgColour c) (const (apart b)) =
          bmAlgColour c ≫ lift (𝟙 _) (const (apart b)) by rw
              [comp_lift, Category.comp_id, comp_const],
        NatTrans.comp_app_apply]
      exact isInertOver_copy b _ (isInertOver_bmProj _ he.1)⟩

/-- A left module over the algebra of a copy lies in that copy. -/
theorem copy_of_left_module {b : Bool}
    (v : (leftModuleOperadOver copiesQ.{u} (copyAlgebra 0 b)) _⦋0⦌) :
    mapOfVertex ((pullback.fst _ _ : leftModuleFamily copiesQ.{u} ⟶ _).app _
      ((relativeLeftModuleOperad copiesQ.{u}).ι.app _
        ((leftModuleOperadOver.toLeftModule copiesQ.{u} (copyAlgebra 0 b)).app _ v))) ≫ snd _ _ =
      const (apart b) := by
  set G := mapOfVertex ((pullback.fst _ _ : leftModuleFamily copiesQ.{u} ⟶ _).app _
    ((relativeLeftModuleOperad copiesQ.{u}).ι.app _
      ((leftModuleOperadOver.toLeftModule copiesQ.{u} (copyAlgebra 0 b)).app _ v)))
  have hG : assToLM ≫ G ≫ snd _ _ = const (apart b) := by
    have h := congrArg (fun φ : leftModuleOperadOver copiesQ.{u} (copyAlgebra 0 b) ⟶ _ => φ.app _ v)
      (congrArg (· ≫ (minusAlgebraOperad copiesQ.{u}).ι ≫ pullback.fst _ _) (pullback.condition
        (f := relativeLeftModuleOperad.toMinusAlgebras copiesQ.{u})
        (g := algebraRightModuleLift copiesQ.{u} (copyAlgebra 0 b))))
    have ht : relativeLeftModuleOperad.toMinusAlgebras copiesQ.{u} ≫
        (minusAlgebraOperad copiesQ.{u}).ι ≫ pullback.fst _ _ =
          (relativeLeftModuleOperad copiesQ.{u}).ι ≫ pullback.fst _ _ ≫ (pre assToLM).app _ := by
      rw [relativeLeftModuleOperad.toMinusAlgebras, Subcomplex.lift_ι_assoc, pullback.lift_fst]
    simp only [Category.assoc, ht, algebraRightModuleLift_comp_fst] at h
    have h' := congrArg mapOfVertex h
    simp only [NatTrans.comp_app_apply, OverAlgebra.mapOfVertex_pre_app,
      OverAlgebra.mapOfVertex_curry_app] at h'
    rw [← Category.assoc, show assToLM ≫ G = _ from h']
    rw [show relativeFunctorSpace.toHom ((bmSideAlgebras copiesQ.{u} 0).ι.app _ (copyAlgebra 0 b)) =
      lift (bmAlgColour 0) (const (apart b)) from toHom_vertexOf _ (lift_fst _ _)]
    simp only [Category.assoc, lift_snd, comp_const]
  refine hom_ext_apartPts fun x => ?_
  obtain ⟨x⟩ := x
  obtain ⟨x, rfl⟩ := ComposableArrows.mk₀_surjective x
  have h := apart_map_edge (G ≫ snd _ _)
    (ULift.up (ComposableArrows.mk₁ (dropLetters x)) : lmNerve.{u} _⦋1⦌)
  have h0 := congrArg (fun φ : assNerve.{u} ⟶ apartPts.{u} =>
    φ.app _ (ULift.up (ComposableArrows.mk₀ (show Assoc from (0 : ℕ))) : assNerve.{u} _⦋0⦌)) hG
  refine Eq.trans ?_ ((h.trans (Eq.trans ?_ (h0.trans (const_app_zero _ _)))).trans
    (const_app_zero _ _).symm)
  · exact congrArg _ (congrArg ULift.up (ComposableArrows.ext₀ rfl))
  · exact congrArg _ (congrArg ULift.up (ComposableArrows.ext₀ rfl))

/-- The underlying module of a left module over the algebra of a copy lies in that copy. -/
theorem copy_of_toModule (b : Bool) :
    leftModuleOperadOver.toModule copiesQ.{u} (copyAlgebra 0 b) ≫ snd _ _ = const (apart b) := by
  refine hom_ext_apartPts fun v => ?_
  rw [const_app_zero, ← congrArg (fun φ : lmNerve.{u} ⟶ apartPts.{u} => φ.app _ lmModuleVertex)
    (copy_of_left_module v) |>.trans (const_app_zero _ _), NatTrans.comp_app_apply,
    NatTrans.comp_app_apply]
  refine congrArg _ ?_
  rw [mapOfVertex_app_eq, leftModuleOperadOver.toModule, NatTrans.comp_app_apply,
    relativeLeftModuleOperad.forget, pullback.lift_fst]
  rfl


/-- The left modules `Pr(-, X)` in one copy, as maps. -/
theorem range_copy_le (b : Bool) : Subcomplex.range (pullback.lift
      (curry (lift prNerveMap.{u} (const (apart b)))) (𝟙 _) (by
        rw [← curry_natural_right, lift_fst, Category.id_comp]) :
        rmNerve.{u} ⟶ leftModuleFamily copiesQ.{u}) ≤
    relativeLeftModuleOperad copiesQ.{u} :=
  OverAlgebra.range_le_largestWith_zero _ fun x e he => by
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, pullback.lift_fst,
      OverAlgebra.mapOfVertex_curry_app,
      show lift prNerveMap.{u} (const (apart b)) = prNerveMap ≫ lift (𝟙 _) (const (apart b)) by
        rw [comp_lift, Category.comp_id, comp_const],
      ← Category.assoc, NatTrans.comp_app_apply]
    obtain ⟨x⟩ := x
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    exact isInertOver_copy b _ (OperadModuleSanity.isInertOver_bmProj_pr X e he)

/-- The left modules `Pr(-, X)` in one copy. -/
def copyModules (b : Bool) : rmNerve.{u} ⟶ relativeLeftModuleOperad copiesQ.{u} :=
  Subcomplex.lift _ (range_copy_le b)

/-- `LMod_A` of one copy has a section over `RM^⊗`. -/
def copySection (b : Bool) : rmNerve.{u} ⟶ leftModuleOperadOver copiesQ.{u} (copyAlgebra 0 b) :=
  pullback.lift (copyModules b) (𝟙 _) (by
    refine (cancel_mono (minusAlgebraOperad copiesQ.{u}).ι).1 (pullback.hom_ext ?_ ?_)
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift, copyModules,
        Category.assoc, Category.id_comp, Subcomplex.lift_ι_assoc, pullback.lift_fst]
      rw [pullback.lift_fst_assoc, curry_pre_app]
      refine congrArg curry ?_
      rw [show relativeFunctorSpace.toHom ((bmSideAlgebras copiesQ.{u} 0).ι.app _
          (copyAlgebra 0 b)) = lift (bmAlgColour 0) (const (apart b)) from
        toHom_vertexOf _ (lift_fst _ _)]
      simp only [comp_lift, comp_const]
      exact congrArg (lift · _) (by rw [assToLM_whiskerRight_prNerveMap])
    · simp only [relativeLeftModuleOperad.toMinusAlgebras, algebraRightModuleLift, copyModules,
        Category.assoc, Category.id_comp, Subcomplex.lift_ι_assoc, pullback.lift_snd,
        relativeLeftModuleOperad.proj])

/-- The section lies over `RM^⊗`. -/
theorem copySection_proj (b : Bool) :
    copySection.{u} b ≫ leftModuleOperadOver.proj copiesQ.{u} (copyAlgebra 0 b) = 𝟙 _ :=
  pullback.lift_snd _ _ _

/-- Over each object there is just one left module over the algebra of a copy. -/
theorem proj_copySection (b : Bool) :
    leftModuleOperadOver.proj copiesQ.{u} (copyAlgebra 0 b) ≫ copySection b = 𝟙 _ := by
  have hp := leftModuleOperadOver.fst_proj copiesQ.{u} (copyAlgebra 0 b)
  refine pullback.hom_ext ((cancel_mono (relativeLeftModuleOperad copiesQ.{u}).ι).1 ?_) ?_
  · rw [relativeLeftModuleOperad.proj, leftModuleOperadOver.toLeftModule] at hp
    refine pullback.hom_ext ?_ ?_
    · simp only [copySection, Category.assoc, Category.id_comp, copyModules,
        Subcomplex.lift_ι_assoc, pullback.lift_fst]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, ← uncurry_natural_right]
        apply curry_injective
        rw [curry_uncurry, curry_natural_left, ← hp]
        simp only [Category.assoc, pullback.condition]
      · refine hom_ext_apartPts fun x => ?_
        obtain ⟨l, v⟩ := x
        have h := congrArg (fun φ : lmNerve.{u} ⟶ apartPts.{u} => φ.app _ l) (copy_of_left_module v)
        rw [Category.assoc, lift_snd, comp_const]
        refine (const_app_zero _ _).trans ((h.trans (const_app_zero _ _)).symm.trans ?_)
        refine congrArg (fun t => (snd bmNerve.{u} apartPts.{u}).app _ t) ?_
        refine (mapOfVertex_app_eq _ l).trans ?_
        rw [uncurry_eq]
        rfl
    · simp only [copySection, Category.assoc, pullback.lift_fst_assoc, Category.id_comp,
        copyModules, Subcomplex.lift_ι_assoc, pullback.lift_snd, Category.comp_id, hp]
  · rw [Category.assoc, copySection, pullback.lift_snd, Category.comp_id, Category.id_comp]
    rfl

/-- The section sends inert edges to inert edges. -/
theorem isInertOver_copySection (b : Bool) (e : rmNerve.{u} _⦋1⦌) (he : IsInertOver rmProj e) :
    IsInertOver (leftModuleOperadOver.proj copiesQ.{u} (copyAlgebra 0 b) ≫ rmProj)
      ((copySection b).app _ e) := by
  have : IsIso (leftModuleOperadOver.proj copiesQ.{u} (copyAlgebra 0 b)) :=
    ⟨⟨copySection b, proj_copySection b, copySection_proj b⟩⟩
  have hv : (leftModuleOperadOver.proj copiesQ.{u} (copyAlgebra 0 b)).app _
      ((copySection b).app _ e) = e :=
    congrArg (fun φ : rmNerve.{u} ⟶ rmNerve.{u} => φ.app _ e) (copySection_proj b)
  refine ⟨?_, DiagonalNotCocartesian.isCocartesianEdge_iso_comp _ _ _ (by rw [hv]; exact he.2)⟩
  change FinPointed.inert (rmProj.app _ ((leftModuleOperadOver.proj _ _).app _ _)).down.hom
  rw [hv]
  exact he.1

/-- The right module of one copy. -/
def copyRightModule (b : Bool) :
    (rightModuleObjects (leftModuleOperadOver.proj copiesQ.{u} (copyAlgebra 0 b)) : SSet.{u})
      _⦋0⦌ :=
  ⟨vertexOf (copySection b) (copySection_proj b), mem_largestWith_zero fun e he => by
    rw [toHom_vertexOf]
    exact isInertOver_copySection b e he⟩

/-- An algebra is a bimodule over itself: there is an `A_b`-`B_b` bimodule. -/
theorem nonempty_bimoduleObjectsOver_copy (b : Bool) :
    Nonempty ((bimoduleObjectsOver copiesQ.{u} (copyAlgebra 0 b) (copyAlgebra 1 b)) _⦋0⦌) := by
  refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm (copyRightModule b)) (𝟙 Δ[0]) ?_)⟩
  refine yonedaEquiv.injective ?_
  rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, const_app_zero]
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _))
  rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp]
  refine congrArg _ ?_
  apply mapOfVertex_injective
  rw [← NatTrans.comp_app_apply, bimoduleAlgebraRestriction_fst]
  refine Eq.trans ?_ (toHom_vertexOf _ (lift_fst _ _)).symm
  refine (pre_toHom_comp assToRM (leftModuleOperadOver.toModule copiesQ.{u} (copyAlgebra 0 b))
    ((rightModuleObjects _).ι.app _ (copyRightModule b))).symm.trans ?_
  rw [show relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ (copyRightModule.{u} b)) =
    copySection b from toHom_vertexOf _ (copySection_proj b)]
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [lift_fst, Category.assoc, Category.assoc, leftModuleOperadOver.toModule_comp,
      reassoc_of% (copySection_proj.{u} b), assToRM_prModuleSlice]
  · rw [lift_snd, Category.assoc, Category.assoc, copy_of_toModule, comp_const, comp_const]

/-- The copies are told apart: a bimodule exists exactly when the two algebras share a copy. -/
theorem nonempty_bimoduleObjectsOver_copies_iff (a b : Bool) :
    Nonempty ((bimoduleObjectsOver copiesQ.{u} (copyAlgebra 0 a) (copyAlgebra 1 b)) _⦋0⦌) ↔
      a = b := by
  refine ⟨fun ⟨v⟩ => ?_, fun h => h ▸ nonempty_bimoduleObjectsOver_copy a⟩
  have h := bimoduleObjectsOver_restrict_eq copiesQ.{u} (copyAlgebra 0 a) (copyAlgebra 1 b) v
  rw [show relativeFunctorSpace.toHom ((bmSideAlgebras copiesQ.{u} 1).ι.app _ (copyAlgebra 1 b)) =
    lift (bmAlgColour 1) (const (apart b)) from toHom_vertexOf _ (lift_fst _ _)] at h
  have h2 := congrArg (fun φ => φ ≫ snd _ _) h
  simp only [Category.assoc, copy_of_toModule, comp_const, lift_snd] at h2
  have h3 := congrArg (fun φ : assNerve.{u} ⟶ apartPts.{u} => ((φ.app _
    (ULift.up (ComposableArrows.mk₀ (show Assoc from (0 : ℕ))) : assNerve.{u} _⦋0⦌)).obj
        0).as.down) h2
  exact h3

/-! ### Words with operations as a fibration of ∞-operads -/

section EndRegime

open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule
open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModuleOperad
  (isDiscreteRelativeLimit_down_comp innerFibrations_down_comp)
open FoundationalLemmas.OverAlgebra (EndWord endOver endTotal)

variable {V : Type}

variable (V) in
/-- The words with operations over pointed sets, as a functor. -/
abbrev ewProj : EndWord V ⥤ FinPointed := EndWord.forget V ⋙ BM.toAss ⋙ Ass.toFinPointed

/-- A map is standard over an inert map when each operation reads off the value at one letter. -/
def readOff {X Y : EndWord V} (α : X.word ⟶ Y.word) (s : Fin Y.word.n → Fin X.word.n)
    (hs : ∀ k, α.toAss.toFun (s k) = some k) : X ⟶ Y :=
  ⟨α, fun k v => v (s k) (hs k)⟩

/-- Reading off the one letter of each fibre is bijective. -/
theorem readOff_bijective {X Y : EndWord V} (α : X.word ⟶ Y.word)
    (s : Fin Y.word.n → Fin X.word.n)
    (hs : ∀ k, α.toAss.toFun (s k) = some k)
    (hu : ∀ l k, α.toAss.toFun l = some k → l = s k) (k : Fin Y.word.n) :
    Function.Bijective ((readOff α s hs).oper k) := by
  refine ⟨fun v w h => funext fun l => funext fun hl => ?_, fun a => ⟨fun _ _ => a, rfl⟩⟩
  obtain rfl := hu l k hl
  exact h

/-- An inert edge of the words with operations is coCartesian, with uniqueness. -/
theorem existsUnique_of_isCocartesianEdge {X Y : EndWord V} (f : X ⟶ Y)
    (h : IsCocartesianEdge (endOver.{0} V ≫ bmProj)
      (ULift.up (ComposableArrows.mk₁ f) : (endTotal.{0} V) _⦋1⦌)) ⦃Z : EndWord V⦄ (g : X ⟶ Z)
    (w : (ewProj V).obj Y ⟶ (ewProj V).obj Z) (hw : (ewProj V).map f ≫ w = (ewProj V).map g) :
    ∃! t : Y ⟶ Z, (ewProj V).map t = w ∧ f ≫ t = g := by
  have h' : IsCocartesianEdge (SSet.uliftFunctor.{0}.map (nerveMap (ewProj V)))
      (ULift.up (ComposableArrows.mk₁ f)) := h
  have hc : InfinityCat.IsCoCartesianEdge (nerveMap (ewProj V)) (ComposableArrows.mk₁ f) :=
    fun n σ₀ τ sq he => by
      obtain ⟨⟨l⟩⟩ := isCocartesianEdge_of_uliftFunctor_map _ _ h' n σ₀ τ he ⟨sq⟩
      exact ⟨l.l, l.fac_left, l.fac_right⟩
  exact (InfinityCat.isCoCartesianEdge_nerveMap_mk₁_iff (ewProj V) f).1 hc g w hw

/-- The operations of an inert edge of the words with operations are bijective. -/
theorem bijective_of_isCocartesianEdge {X Y : EndWord V} (f : X ⟶ Y)
    (hf : FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map f.map))
    (h : IsCocartesianEdge (endOver.{0} V ≫ bmProj)
      (ULift.up (ComposableArrows.mk₁ f) : (endTotal.{0} V) _⦋1⦌)) (k : Fin Y.word.n) :
    Function.Bijective (f.oper k) := by
  choose s hfib hs hlo hhi using fun j => BMInert.fibre_eq_singleton_of_inert f.map hf j
  have hu : ∀ l j, f.map.toAss.toFun l = some j → l = s j := fun l j hl =>
    List.mem_singleton.1 (hfib j ▸ (f.map.toAss.mem_fibre l j).2 hl)
  let g : X ⟶ Y := readOff f.map s hs
  have hg := readOff_bijective f.map s hs hu
  obtain ⟨φ, ⟨hφ, hfφ⟩, -⟩ := existsUnique_of_isCocartesianEdge f h g (𝟙 _) (Category.comp_id _)
  obtain ⟨ψ, ⟨hψ, hgψ⟩, -⟩ := EndWord.existsUnique_of_inert g hf hg f (𝟙 _) (Category.comp_id _)
  have h1 : φ ≫ ψ = 𝟙 Y := by
    obtain ⟨t, -, ht⟩ := existsUnique_of_isCocartesianEdge f h f (𝟙 _) (Category.comp_id _)
    rw [ht (φ ≫ ψ) ⟨(by rw [Functor.map_comp, hφ]; exact (Category.id_comp _).trans hψ),
      (by rw [← Category.assoc, hfφ, hgψ])⟩, ht (𝟙 Y) ⟨(ewProj V).map_id _, Category.comp_id _⟩]
  have h2 : ψ ≫ φ = 𝟙 Y := by
    obtain ⟨t, -, ht⟩ := EndWord.existsUnique_of_inert g hf hg g (𝟙 _) (Category.comp_id _)
    rw [ht (ψ ≫ φ) ⟨(by rw [Functor.map_comp]; exact
        (congrArg (· ≫ _) hψ).trans ((Category.id_comp _).trans hφ)),
        (by rw [← Category.assoc, hgψ, hfφ])⟩,
      ht (𝟙 Y) ⟨(ewProj V).map_id _, Category.comp_id _⟩]
  have hid : ∀ {t : Y ⟶ Y}, (ewProj V).map t = 𝟙 _ → ∀ j, t.map.toAss.toFun j = some j :=
    fun {t} ht j => congrArg (fun z : FinPointed.of Y.word.n ⟶ FinPointed.of Y.word.n =>
      z.hom.toFun (some j)) ht
  have hone : ∀ {t : Y ⟶ Y} (ht : (ewProj V).map t = 𝟙 _) (j : Fin Y.word.n)
      (y : ∀ l, t.map.toAss.toFun l = some j → V),
      t.oper j y = t.oper j fun _ _ => y j (hid ht j) := fun {t} ht j y => by
    refine congrArg (t.oper j) (funext fun l => funext fun hl => ?_)
    obtain rfl : l = j := Option.some_injective _ ((hid ht l).symm.trans hl)
    rfl
  let Φ : V → V := fun a => φ.oper k fun _ _ => a
  let Ψ : V → V := fun a => ψ.oper k fun _ _ => a
  have eΦΨ : ∀ a, Ψ (Φ a) = a := fun a => by
    have := congrArg (fun t : Y ⟶ Y => t.oper k fun _ _ => a) h1
    refine Eq.trans ?_ this
    refine (congrArg (ψ.oper k) (funext fun l => funext fun hl => ?_))
    obtain rfl : l = k := Option.some_injective _ ((hid hψ l).symm.trans hl)
    rfl
  have eΨΦ : ∀ a, Φ (Ψ a) = a := fun a => by
    have := congrArg (fun t : Y ⟶ Y => t.oper k fun _ _ => a) h2
    refine Eq.trans ?_ this
    refine (congrArg (φ.oper k) (funext fun l => funext fun hl => ?_))
    obtain rfl : l = k := Option.some_injective _ ((hid hφ l).symm.trans hl)
    rfl
  have hff : ∀ v, f.oper k v = Ψ (v (s k) (hs k)) := by
    have hev : ∀ u : X ⟶ Y, f = u → ∀ v, ∃ hh : ∀ l, u.map.toAss.toFun l = some k →
        f.map.toAss.toFun l = some k, f.oper k v = u.oper k fun l hl => v l (hh l hl) := by
      rintro u rfl v
      exact ⟨fun _ h => h, rfl⟩
    intro v
    obtain ⟨hh, e⟩ := hev _ hgψ.symm v
    exact e.trans (hone hψ k _)
  refine ⟨fun v w hvw => funext fun l => funext fun hl => ?_, fun a => ?_⟩
  · obtain rfl := hu l k hl
    rw [hff, hff] at hvw
    exact (eΨΦ _).symm.trans ((congrArg Φ hvw).trans (eΨΦ _))
  · exact ⟨fun _ _ => Φ a, (hff _).trans (eΦΨ a)⟩

/-- Edges over the projections out of a word with bijective operations exhibit it as a relative
product. -/
theorem relProd_of_bijective {X : EndWord V} {T : Fin X.word.n → EndWord V}
    (f : ∀ i, X ⟶ T i) (h1 : ∀ i, (T i).word.n = 1)
    (hf : ∀ i l, (f i).map.toAss.toFun l = if l = i then some (Fin.cast (h1 i).symm 0) else none)
    (hop : ∀ i j, Function.Bijective ((f i).oper j)) :
    IsRelProd (ewProj V) f := by
  intro y β g hg
  have hfib : ∀ i, (f i).map.toAss.fibre (Fin.cast (h1 i).symm 0) = [i] := fun i =>
    BMInert.eq_singleton_of_nodup ((f i).map.toAss.nodup _) i fun l => by
      rw [(f i).map.toAss.mem_fibre]
      change (f i).map.toAss.toFun l = _ ↔ _
      rw [hf]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · exact ⟨fun h' => (by cases h'), fun h' => absurd h' h⟩
  have hbd : ∀ i, (T i).word.lo (Fin.cast (h1 i).symm 0) = X.word.lo i ∧
      (T i).word.hi (Fin.cast (h1 i).symm 0) = X.word.hi i := fun i => by
    have hc := (f i).map.chain (Fin.cast (h1 i).symm 0)
    rw [hfib] at hc
    simp only [BM.chain, List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil] at hc
    split_ifs at hc with h
    · exact ⟨h, by simpa using hc.symm⟩
    · simp at hc
  have hsome : ∀ i, (f i).map.toAss.toFun i = some (Fin.cast (h1 i).symm 0) := fun i =>
    (hf i i).trans (if_pos rfl)
  have hgi : ∀ i l, (g i).map.toAss.toFun l =
      (β.hom.toFun (some l)).bind (f i).map.toAss.toFun := fun i l => by
    refine (congrArg (fun ψ : FinPointed.of y.word.n ⟶ FinPointed.of (T i).word.n =>
      ψ.hom.toFun (some l)) (hg i)).trans ?_
    change (f i).map.toAss.toFinPointed.hom.toFun (β.hom.toFun (some l)) = _
    cases β.hom.toFun (some l) with
    | none => exact (f i).map.toAss.toFinPointed.hom.map_point
    | some j => rfl
  have hmem : ∀ i l, l ∈ (g i).map.toAss.fibre (Fin.cast (h1 i).symm 0) ↔
      β.hom.toFun (some l) = some i := fun i l => by
    rw [(g i).map.toAss.mem_fibre]
    change (g i).map.toAss.toFun l = _ ↔ _
    rw [hgi]
    cases β.hom.toFun (some l) with
    | none => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | some j =>
      refine (Eq.congr_left (hf i j)).trans ?_
      split_ifs with h
      · exact ⟨fun _ => congrArg some h, fun _ => rfl⟩
      · exact ⟨fun h' => (by cases h'), fun h' => absurd (Option.some_injective _ h') h⟩
  have hg' : ∀ i l, (g i).map.toAss.toFun l = some (Fin.cast (h1 i).symm 0) →
      β.hom.toFun (some l) = some i := fun i l h =>
    (hmem i l).1 (((g i).map.toAss.mem_fibre _ _).2 h)
  let H : y.word ⟶ X.word :=
    ⟨⟨β, fun i => (g i).map.toAss.fibre (Fin.cast (h1 i).symm 0), fun i => (g i).map.toAss.nodup _,
      fun l i => hmem i l⟩, fun i => by
        have h := (g i).map.chain (Fin.cast (h1 i).symm 0)
        rw [(hbd i).1, (hbd i).2] at h
        exact h⟩
  let e := fun i => Equiv.ofBijective _ (hop i (Fin.cast (h1 i).symm 0))
  let op : ∀ i, (∀ l, H.toAss.toFun l = some i → V) → V := fun i v =>
    (e i).symm ((g i).oper (Fin.cast (h1 i).symm 0) fun l hl => v l (hg' i l hl)) i (hsome i)
  have hmap : ∀ i, H ≫ (f i).map = (g i).map := fun i => by
    refine BM.Hom.ext (Ass.Hom.ext_of_fibre (funext fun j => ?_))
    obtain rfl : j = Fin.cast (h1 i).symm 0 := Fin.cast_injective (h1 i) (Subsingleton.elim _ _)
    change List.flatMap _ _ = _
    rw [hfib i]
    exact List.flatMap_singleton _ _
  let h₀ : y ⟶ X := ⟨H, op⟩
  have hex : ∀ i, h₀ ≫ f i = g i := fun i => EndWord.Hom.ext_of_eq (hmap i) fun j x => by
    obtain rfl : j = Fin.cast (h1 i).symm 0 := Fin.cast_injective (h1 i) (Subsingleton.elim _ _)
    refine Eq.trans (congrArg ((f i).oper _) (funext fun l => funext fun hl => ?_))
      ((e i).apply_symm_apply _)
    obtain rfl : i = l := by
      have := ((f i).map.toAss.mem_fibre l _).2 hl
      rw [hfib i] at this
      exact (List.mem_singleton.1 this).symm
    rfl
  refine ⟨h₀, ⟨rfl, hex⟩, ?_⟩
  rintro ⟨h', op'⟩ ⟨hβ, hc⟩
  obtain rfl : h' = H := BM.Hom.ext (Ass.Hom.ext_of_fibre (funext fun i => by
    have := congrArg (fun φ : y ⟶ T i => φ.map.toAss.fibre (Fin.cast (h1 i).symm 0)) (hc i)
    change List.flatMap _ _ = _ at this
    rw [hfib i] at this
    exact (List.flatMap_singleton _ _).symm.trans this))
  refine congrArg (EndWord.Hom.mk H) (funext fun i => funext fun v => ?_)
  have hop' : (⟨H, op'⟩ ≫ f i : y ⟶ T i) = h₀ ≫ f i := (hc i).trans (hex i).symm
  change EndWord.Hom.mk _ _ = EndWord.Hom.mk _ _ at hop'
  injection hop' with _ hoper
  have hl : ∀ a, (H ≫ (f i).map).toAss.toFun a = some (Fin.cast (h1 i).symm 0) →
      H.toAss.toFun a = some i := fun a ha => hg' i a (hmap i ▸ ha)
  exact congrFun (congrFun
    ((hop i (Fin.cast (h1 i).symm 0)).1 (congrFun (congrFun hoper _) fun a ha => v a (hl a ha))) i)
    (hsome i)

/-- An edge over an inert map with bijective operations is inert. -/
theorem isCocartesianEdge_of_bijective {X Y : EndWord V} (f : X ⟶ Y)
    (hf : FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map f.map))
    (hop : ∀ j, Function.Bijective (f.oper j)) :
    IsCocartesianEdge (endOver.{0} V ≫ bmProj)
      (ULift.up (ComposableArrows.mk₁ f) : (endTotal.{0} V) _⦋1⦌) :=
  isCocartesianEdge_uliftFunctor_nerveMap (ewProj V) f (EndWord.existsUnique_of_inert f hf hop)

/-- The object of the letters of a word at given places. -/
abbrev placedEnd (X : EndWord V) {n : ℕ} (s : Fin n → Fin X.word.n) : EndWord V :=
  ⟨⟨n, fun j => X.word.lo (s j), fun j => X.word.hi (s j), fun j => X.word.lo_le_hi (s j)⟩⟩

/-- The inert map to the letters at given places. -/
def toPlacedEnd (X : EndWord V) {n : ℕ} (g : FinPointed.of X.word.n ⟶ FinPointed.of n)
    (s : Fin n → Fin X.word.n) (hs : ∀ a j, g.hom.toFun (some a) = some j ↔ a = s j) :
    X ⟶ placedEnd X s :=
  readOff (Y := placedEnd X s) ⟨inertLift g s hs, fun j => by simp [BM.chain, inertLift]⟩ s
    fun j => (hs (s j) j).2 rfl

/-- The inert map to given places is inert. -/
theorem isCocartesianEdge_toPlacedEnd (X : EndWord V) {n : ℕ}
    (g : FinPointed.of X.word.n ⟶ FinPointed.of n) (hg : FinPointed.inert g)
    (s : Fin n → Fin X.word.n) (hs : ∀ a j, g.hom.toFun (some a) = some j ↔ a = s j) :
    IsCocartesianEdge (endOver.{0} V ≫ bmProj)
      (ULift.up (ComposableArrows.mk₁ (toPlacedEnd X g s hs)) : (endTotal.{0} V) _⦋1⦌) :=
  isCocartesianEdge_of_bijective (toPlacedEnd X g s hs) hg
    (readOff_bijective (Y := placedEnd X s) _ s (fun j => (hs (s j) j).2 rfl)
      fun l j h => (hs l j).1 h)

/-- The projection of an edge of words with operations. -/
theorem endOver_bmProj_mk₁ {X Y : EndWord V} (f : X ⟶ Y) :
    (endOver.{0} V ≫ bmProj).app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f) :
        (endTotal.{0} V) _⦋1⦌) = ULift.up (ComposableArrows.mk₁ ((ewProj V).map f)) :=
  congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))

variable (V) in
/-- Words with operations over pointed sets form an ∞-operad. -/
theorem isInfinityOperad_endOver : IsInfinityOperad (endOver.{0} V ≫ bmProj) := by
  refine ⟨innerFibrations_down_comp _ (innerFibrations_nerveMap (ewProj V)), ?_, ?_, ?_⟩
  · intro x g hg hx
    obtain ⟨x⟩ := x
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain ⟨g⟩ := g
    obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective g
    obtain rfl : b = X.word.n :=
      congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    obtain ⟨s, hs⟩ := exists_inert_section φ hg
    exact ⟨ULift.up (ComposableArrows.mk₁ (toPlacedEnd X φ s hs)),
      congrArg ULift.up (ComposableArrows.ext₀ rfl), (endOver_bmProj_mk₁ _).trans rfl,
      isCocartesianEdge_toPlacedEnd X φ hg s hs⟩
  · intro m x e hx he
    obtain ⟨x⟩ := x
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain rfl : X.word.n = m :=
      congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    have key : ∀ i, ∃ (T : EndWord V) (φ : X ⟶ T) (h1 : T.word.n = 1),
        e i = ULift.up (ComposableArrows.mk₁ φ) ∧
        (∀ l, φ.map.toAss.toFun l = if l = i then some (Fin.cast h1.symm 0) else none) ∧
        ∀ j, Function.Bijective (φ.oper j) := by
      intro i
      obtain ⟨h1, h2, h3⟩ := he i
      obtain ⟨b, c, φ, hφ⟩ := ComposableArrows.mk₁_surjective (e i).down
      have hφ' : e i = ULift.up (ComposableArrows.mk₁ φ) := congrArg ULift.up hφ
      rw [hφ'] at h1 h2 h3
      obtain rfl : b = X := congrArg (fun z : (endTotal.{0} V) _⦋0⦌ => z.down.obj 0) h1
      replace h2 := (endOver_bmProj_mk₁ φ).symm.trans h2
      obtain ⟨⟨n, lo, hi, hle⟩⟩ := c
      obtain rfl : n = 1 :=
        congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => z.down.obj 1) h2
      have hα : φ.map.toAss.toFinPointed = FinPointed.proj b.word.n i :=
        arrow_eq (congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => Arrow.mk z.down.hom) h2)
      have hfun : ∀ l, φ.map.toAss.toFun l = if l = i then some (0 : Fin 1) else none := fun l =>
        congrArg (fun ψ : FinPointed.of b.word.n ⟶ FinPointed.of 1 => ψ.hom.toFun (some l)) hα
      refine ⟨_, φ, rfl, hφ', hfun, bijective_of_isCocartesianEdge φ ?_ h3⟩
      change FinPointed.inert φ.map.toAss.toFinPointed
      rw [hα]
      exact FinPointed.inert_proj _ i
    choose T φ h1 he' hf hop using key
    obtain rfl : e = fun i => ULift.up (ComposableArrows.mk₁ (φ i)) := funext he'
    exact isDiscreteRelativeLimit_down_comp _ _ _
      (isDiscreteRelativeLimit_nerve (ewProj V) φ (relProd_of_bijective φ h1 hf hop))
  · intro m c hc
    have hn : ∀ i, ((c i).down.obj 0).word.n = 1 := fun i =>
      congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) (hc i)
    let X : EndWord V :=
      ⟨⟨m, fun i => ((c i).down.obj 0).word.lo (Fin.cast (hn i).symm 0),
        fun i => ((c i).down.obj 0).word.hi (Fin.cast (hn i).symm 0),
        fun i => ((c i).down.obj 0).word.lo_le_hi _⟩⟩
    have hs : ∀ (i : Fin m) a j, (FinPointed.proj m i).hom.toFun (some a) = some j ↔
        a = (fun _ : Fin 1 => i) j := fun i a j => by
      change (if (show Fin m from a) = i then some (0 : Fin 1) else none) = some j ↔ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · exact ⟨fun h' => (by cases h'), fun h' => absurd h' h⟩
    have key : ∀ (Y : EndWord V) (h : Y.word.n = 1), Y = (⟨⟨1,
        fun _ => Y.word.lo (Fin.cast h.symm 0), fun _ => Y.word.hi (Fin.cast h.symm 0),
        fun _ => Y.word.lo_le_hi _⟩⟩ : EndWord V) := by
      rintro ⟨⟨n, lo, hi, hle⟩⟩ h
      obtain rfl : n = 1 := h
      have e : ∀ {β : Type} (u : Fin 1 → β), u = fun _ => u 0 := fun u =>
        funext fun j => by rw [Subsingleton.elim j 0]
      obtain ⟨p, rfl⟩ : ∃ p, lo = fun _ => p := ⟨_, e lo⟩
      obtain ⟨q, rfl⟩ : ∃ q, hi = fun _ => q := ⟨_, e hi⟩
      rfl
    have hpl : ∀ i, c i = ULift.up (ComposableArrows.mk₀ (placedEnd X fun _ : Fin 1 => i)) :=
      fun i => congrArg ULift.up (ComposableArrows.ext₀ (key _ (hn i)))
    refine ⟨ULift.up (ComposableArrows.mk₀ X), fun i => ULift.up (ComposableArrows.mk₁
      (toPlacedEnd X (FinPointed.proj m i) (fun _ => i) (hs i))), rfl, fun i =>
      ⟨congrArg ULift.up (ComposableArrows.ext₀ rfl),
        Eq.trans (congrArg ULift.up (ComposableArrows.ext₀ (F := (nerve (EndWord V)).δ 0
          (ComposableArrows.mk₁ (toPlacedEnd X (FinPointed.proj m i) (fun _ => i) (hs i))))
          (G := ComposableArrows.mk₀ (placedEnd X fun _ : Fin 1 => i)) rfl)) (hpl i).symm,
        (endOver_bmProj_mk₁ _).trans rfl,
        isCocartesianEdge_toPlacedEnd X _ (FinPointed.inert_proj _ i) _ (hs i)⟩⟩

variable (V) in
/-- Invertible edges of `BM^⊗` lift to words with operations. -/
theorem isIsofibration_endOver : IsIsofibration (endOver.{0} V) := by
  refine ⟨innerFibrations_down_comp _ (innerFibrations_nerveMap (EndWord.forget V)),
    fun x e he hinv => ?_⟩
  obtain ⟨x⟩ := x
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨e⟩ := e
  obtain ⟨b, c, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : b = X.word := congrArg (fun z : bmNerve.{0} _⦋0⦌ => z.down.obj 0) he
  obtain ⟨I⟩ := hinv
  have : IsIso α := isIso_of_invStruct α ((I.map (down (nerve BM))).ofEq rfl)
  have hiso : ∀ {a b : BM} (u : a ⟶ b) (w : b ⟶ a) (_ : u ≫ w = 𝟙 a) (i : Fin a.n),
      ∃ j, u.toAss.toFun i = some j ∧ w.toAss.toFun j = some i := fun {a b} u w huw i => by
    have h : (u ≫ w).toAss.toFun i = some i := by rw [huw]; rfl
    change w.toAss.toFinPointed.hom.toFun (u.toAss.toFun i) = some i at h
    cases hj : u.toAss.toFun i with
    | none => rw [hj] at h; cases w.toAss.toFinPointed.hom.map_point.symm.trans h
    | some j => rw [hj] at h; exact ⟨j, rfl, h⟩
  choose s hs hsα using hiso (inv α) α (IsIso.inv_hom_id α)
  choose t ht htα using hiso α (inv α) (IsIso.hom_inv_id α)
  let Y : EndWord V := ⟨c⟩
  let α' : X ⟶ Y := readOff α s hsα
  let β' : Y ⟶ X := readOff (inv α) t htα
  have hst : ∀ i, s (t i) = i := fun i => Option.some_injective _ ((hs _).symm.trans (htα i))
  have hts : ∀ j, t (s j) = j := fun j => Option.some_injective _ ((ht _).symm.trans (hsα j))
  have hαs : ∀ i j, α.toAss.toFun i = some j → i = s j := fun i j h => by
    obtain rfl : t i = j := Option.some_injective _ ((ht i).symm.trans h)
    exact (hst i).symm
  have hβt : ∀ j i, (inv α).toAss.toFun j = some i → j = t i := fun j i h => by
    obtain rfl : s j = i := Option.some_injective _ ((hs j).symm.trans h)
    exact (hts j).symm
  have : IsIso α' := ⟨⟨β', EndWord.Hom.ext_of_eq (IsIso.hom_inv_id α) fun i v => ?_,
    EndWord.Hom.ext_of_eq (IsIso.inv_hom_id α) fun j v => ?_⟩⟩
  rotate_left
  · change v (s (t i)) _ = v i _
    congr 1
    exact hst i
  · change v (t (s j)) _ = v j _
    congr 1
    exact hts j
  obtain ⟨I'⟩ := isInvertibleEdge_mk₁ α'
  exact ⟨ULift.up (ComposableArrows.mk₁ α'), congrArg ULift.up (ComposableArrows.ext₀ rfl),
    congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))),
    ⟨(I'.map (up (nerve (EndWord V)))).ofEq rfl⟩⟩

variable (V) in
/-- Words with operations over `BM^⊗` are a fibration of ∞-operads. -/
theorem isFibrationOfOperads_endOver : IsFibrationOfOperads bmProj (endOver.{0} V) := by
  refine ⟨isIsofibration_endOver V, isInfinityOperad_endOver V, fun e he => ⟨he.1, ?_⟩,
    inferInstanceAs (Quasicategory ((SSet.uliftFunctor.{0, 0}).obj (nerve BM)))⟩
  obtain ⟨e⟩ := e
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h : (endOver V).app _ (ULift.up (ComposableArrows.mk₁ f) : (endTotal.{0} V) _⦋1⦌) =
      (ULift.up (ComposableArrows.mk₁ f.map) : bmNerve.{0} _⦋1⦌) :=
    congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))
  rw [h]
  exact isCocartesianEdge_uliftFunctor_nerveMap (BM.toAss ⋙ Ass.toFinPointed) f.map
    (BMInert.bm_isCoCartesian_of_inert f.map he.1)

end EndRegime

/-! ### A monoid that does not commute

The operations on one set over `BM^⊗`: a monoid structure on the set is an algebra in either
algebra colour, and the permutations of three letters act on themselves from the two sides. -/

section Monoid

open FoundationalLemmas.OverAlgebra (EndWord endOver endTotal monoidAlgebra monoidSection
  oppositeMonoid sectionNerve value)

/-- The permutations of three letters. -/
abbrev P3 : Type := Equiv.Perm (Fin 3)

/-- Two transpositions do not commute. -/
theorem p3_not_comm :
    (Equiv.swap 0 1 : P3) * Equiv.swap 1 2 ≠ Equiv.swap 1 2 * Equiv.swap 0 1 := by decide

/-- The words of `BM^⊗` with operations on the permutations, over `BM^⊗`. -/
abbrev p3Q : SSet.uliftFunctor.{u}.obj (nerve (EndWord P3)) ⟶ bmNerve.{u} := endOver P3

/-- Multiplication in the order of the letters, as a section. -/
abbrev p3Mul : bmNerve.{u} ⟶ SSet.uliftFunctor.{u}.obj (nerve (EndWord P3)) :=
  sectionNerve (EndWord.multiplication P3)

/-- The permutations as an algebra in an algebra colour. -/
abbrev p3Alg (c : Fin 2) : (bmSideAlgebras p3Q.{u} c : SSet.{u}) _⦋0⦌ := monoidAlgebra P3 c

/-- Their opposite as an algebra in an algebra colour. -/
abbrev p3Op (c : Fin 2) : (bmSideAlgebras p3Q.{u} c : SSet.{u}) _⦋0⦌ :=
  FoundationalLemmas.OverAlgebra.oppositeAlgebra P3 c

/-- All left modules among these words. -/
abbrev p3LMod : SSet.{u} := relativeLeftModuleOperad p3Q.{u}

/-- The left modules over an algebra among these words. -/
abbrev p3Modules (A : (bmSideAlgebras p3Q.{u} 0 : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  leftModuleOperadOver p3Q A

/-- The left module of an object of these. -/
abbrev p3Forget (A : (bmSideAlgebras p3Q.{u} 0 : SSet.{u}) _⦋0⦌) : p3Modules A ⟶ p3LMod :=
  leftModuleOperadOver.toLeftModule p3Q A

/-- The object of `RM^⊗` below an object of these. -/
abbrev p3Proj (A : (bmSideAlgebras p3Q.{u} 0 : SSet.{u}) _⦋0⦌) : p3Modules A ⟶ rmNerve.{u} :=
  leftModuleOperadOver.proj p3Q A

/-- The morphism of left modules under a morphism of these. -/
abbrev p3Edge {A : (bmSideAlgebras p3Q.{u} 0 : SSet.{u}) _⦋0⦌} (e : (p3Modules A) _⦋1⦌) :
    p3LMod.{u} _⦋1⦌ :=
  (p3Forget A).app _ e

/-- The right `B`-modules among the left modules over the permutations. -/
abbrev p3Bimodules (B : (bmSideAlgebras p3Q.{u} 1 : SSet.{u}) _⦋0⦌) : SSet.{u} :=
  bimoduleObjectsOver p3Q (p3Alg 0) B

/-- The functors from `RM^⊗` of the bimodules. -/
abbrev p3Diagram (B : (bmSideAlgebras p3Q.{u} 1 : SSet.{u}) _⦋0⦌) :
    p3Bimodules B ⟶ (ihom rmNerve.{u}).obj (p3Modules (p3Alg 0)) :=
  (pullback.fst _ _ :
      p3Bimodules B ⟶ rightModuleObjects (leftModuleOperadOver.proj p3Q (p3Alg 0))) ≫
    (rightModuleObjects (leftModuleOperadOver.proj p3Q (p3Alg 0))).ι ≫ pullback.fst _ _

/-- A left module is regular when its functor is multiplication beside the module letter. -/
abbrev IsP3Regular (v : p3LMod.{u} _⦋0⦌) : Prop :=
  mapOfVertex ((pullback.fst _ _ : leftModuleFamily p3Q.{u} ⟶ _).app _
      ((relativeLeftModuleOperad p3Q).ι.app _ v)) =
    lift (𝟙 lmNerve.{u}) (const (rmVertex modX)) ≫ prNerveMap ≫ p3Mul

/-- A bimodule is regular when its underlying functor is multiplication. -/
abbrev IsP3RegularBimodule {B : (bmSideAlgebras p3Q.{u} 1 : SSet.{u}) _⦋0⦌}
    (v : (p3Bimodules B) _⦋0⦌) : Prop :=
  mapOfVertex ((p3Diagram B).app _ v) ≫ leftModuleOperadOver.toModule p3Q (p3Alg 0) =
    prModuleSlice ≫ p3Mul

/-- The functor of a left module. -/
abbrev p3Functor (v : p3LMod.{u} _⦋0⦌) :
    lmNerve.{u} ⟶ SSet.uliftFunctor.{u}.obj (nerve (EndWord P3)) :=
  mapOfVertex ((pullback.fst _ _ : leftModuleFamily p3Q.{u} ⟶ _).app _
    ((relativeLeftModuleOperad p3Q).ι.app _ v))

/-- The functor of an algebra in an algebra colour. -/
abbrev p3AlgFunctor {c : Fin 2} (a : (bmSideAlgebras p3Q.{u} c : SSet.{u}) _⦋0⦌) :
    assNerve.{u} ⟶ SSet.uliftFunctor.{u}.obj (nerve (EndWord P3)) :=
  relativeFunctorSpace.toHom ((bmSideAlgebras p3Q c).ι.app _ a)

/-- Multiplication by `(a, b) ↦ b * a`, as a functor on words. -/
abbrev p3OpMul : BM ⥤ EndWord P3 := @EndWord.multiplication P3 (oppositeMonoid P3)

/-- The functor on the algebra letters of an object of `LMod_A(C_m)^⊗`. -/
abbrev p3Restrict {A : (bmSideAlgebras p3Q.{u} 0 : SSet.{u}) _⦋0⦌} (v : (p3Modules A) _⦋0⦌) :
    assNerve.{u} ⟶ SSet.uliftFunctor.{u}.obj (nerve (EndWord P3)) :=
  assToLM ≫ p3Functor ((p3Forget A).app _ v)

/-- The component at the module colour of a morphism of left modules: the operation at the one
letter of the module colour, on the value `x`. -/
abbrev p3Component (e : p3LMod.{u} _⦋1⦌) (x : P3) : P3 :=
  value ((uncurry ((relativeLeftModuleOperad p3Q.{u}).ι ≫ pullback.fst _ _)).app _
      ((lmNerve.{u}.σ 0 (lmVertex (LM.ofColor .m)), e) :
          (lmNerve.{u} ⊗ p3LMod.{u} : SSet.{u}) _⦋1⦌))
    (fun i => if i = 0 then x else 1) 0

/-- The component at the module colour of a morphism of bimodules. -/
abbrev p3BimoduleComponent (e : (p3Bimodules (p3Alg.{u} 1)) _⦋1⦌) (x : P3) : P3 :=
  value ((uncurry (p3Diagram _) ≫ leftModuleOperadOver.toModule p3Q (p3Alg 0)).app _
      (rmNerve.{u}.σ 0 (rmVertex modX), e))
    (fun i => if i = 0 then x else 1) 0

/-- In the model of `LMod_A(C_m)` for the permutations a map of words is a map of words of `BM^⊗`
with one operation for each output letter, `p3Q` forgets the operations, `value` reads one off,
and the objects of `LMod_A(C_m)` lie over those of `RM^⊗` by the forgetful map. -/
theorem p3_words :
    (∀ X Y : EndWord P3, Function.Bijective fun f : X ⟶ Y =>
      (⟨f.map, f.oper⟩ : Σ f : X.word ⟶ Y.word, ∀ j, (∀ i, f.toAss.toFun i = some j → P3) → P3)) ∧
    p3Q.{u} = SSet.uliftFunctor.map (nerveMap (EndWord.forget P3)) ∧
    (∀ {X Y : EndWord P3} (f : X ⟶ Y), (EndWord.forget P3).map f = f.map) ∧
    (∀ {X Y : EndWord P3} (f : X ⟶ Y) (w : ℕ → P3) (hk : 0 < Y.word.n),
      value (ULift.up (ComposableArrows.mk₁ f) : (endTotal.{u} P3) _⦋1⦌) w 0 =
        f.oper ⟨0, hk⟩ fun i _ => w i.1) ∧
    leftModuleOperadOver.toModule p3Q.{u} (p3Alg 0) ≫ p3Q = p3Proj (p3Alg 0) ≫ prModuleSlice :=
  ⟨fun X Y => ⟨fun f g h => by cases f; cases g; cases h; rfl,
    fun p => ⟨⟨p.1, p.2⟩, rfl⟩⟩, rfl, fun _ => rfl, fun _ _ hk => dif_pos hk,
    leftModuleOperadOver.toModule_comp _ _⟩

/-- The algebras multiply in the order of each fibre, and so does every left module over the
permutations at the algebra letters. -/
theorem p3_algebras :
    (∀ c, p3AlgFunctor (p3Alg.{u} c) = bmAlgColour c ≫ p3Mul) ∧
      (∀ {x y : BM} (f : x ⟶ y) (j : Fin y.n) (w : ℕ → P3),
        ((EndWord.multiplication P3).map f).oper j (fun i _ => w i.1) =
          ((f.toAss.fibre j).map fun i => w i.1).prod) ∧
      ∀ v : (p3Modules (p3Alg.{u} 0)) _⦋0⦌, (p3Proj _).app _ v = rmVertex modX →
        p3Restrict v = bmAlgColour 0 ≫ p3Mul :=
  ⟨fun c => FoundationalLemmas.OverAlgebra.toHom_algebraOfSection (monoidSection P3) c,
    fun f j _ => congrArg List.prod
      (List.map_congr_left fun i hi => dif_pos ((f.toAss.mem_fibre i j).1 hi)),
    fun v hv => (leftModuleOperadOver_restrict_eq _ _ v hv).trans
      (FoundationalLemmas.OverAlgebra.toHom_algebraOfSection (monoidSection P3) 0)⟩

/-- The opposite algebras are `p3OpMul` on their colours, and so is every left module over one at
the algebra letters. -/
theorem p3_opposites :
    (∀ c, p3AlgFunctor (p3Op.{u} c) = bmAlgColour c ≫ sectionNerve p3OpMul) ∧
      ∀ v : (p3Modules (p3Op.{u} 0)) _⦋0⦌, (p3Proj _).app _ v = rmVertex modX →
        p3Restrict v = bmAlgColour 0 ≫ sectionNerve p3OpMul := by
  have hop : ∀ c : Fin 2, p3AlgFunctor (p3Op.{u} c) = bmAlgColour c ≫ sectionNerve p3OpMul :=
    fun c => @FoundationalLemmas.OverAlgebra.toHom_algebraOfSection _ _ _ _
      (@monoidSection P3 (oppositeMonoid P3)) c
  exact ⟨hop, fun v hv => (leftModuleOperadOver_restrict_eq _ _ v hv).trans (hop 0)⟩

/-- An algebra letter before a module letter, in `RM^⊗`. -/
abbrev p3Pair : RM := ⟨2, (LM.tuple 1).col⟩

/-- The right action of `RM^⊗`: the module letter comes first. -/
def p3RightAct : p3Pair ⟶ modX :=
  ⟨Ass.reverse.map (LM.act 1).toAss, LM.act 1,
    Ass.Hom.ext rfl (funext fun _ => (List.reverse_reverse _).symm)⟩

/-- The left action of `LM^⊗` beside the module letter. -/
abbrev p3LeftWord : BM.prFunctor.obj (LM.tuple 1, RM.reverse.obj modX) ⟶
    BM.prFunctor.obj (LM.ofColor .m, RM.reverse.obj modX) :=
  BM.prFunctor.map ((LM.act 1, 𝟙 (RM.reverse.obj modX)) :
    (LM.tuple 1, RM.reverse.obj modX) ⟶ (LM.ofColor .m, RM.reverse.obj modX))

/-- The right action of `RM^⊗` beside the module letter. -/
abbrev p3RightWord : BM.prFunctor.obj (LM.ofColor .m, RM.reverse.obj p3Pair) ⟶
    BM.prFunctor.obj (LM.ofColor .m, RM.reverse.obj modX) :=
  BM.prFunctor.map ((𝟙 (LM.ofColor .m), RM.reverse.map p3RightAct) :
    (LM.ofColor .m, RM.reverse.obj p3Pair) ⟶ (LM.ofColor .m, RM.reverse.obj modX))

/-- The permutations are a left module over themselves by multiplication, and this is
`(g, x) ↦ g * x` at the left action of `LM^⊗` beside the module letter. -/
theorem regular_leftAction :
    (∃ v : (p3Modules (p3Alg.{u} 0)) _⦋0⦌,
      (p3Proj _).app _ v = rmVertex modX ∧ IsP3Regular ((p3Forget _).app _ v)) ∧
    ∀ v : ℕ → P3, ((EndWord.multiplication P3).map p3LeftWord).oper
      ⟨0, Nat.one_pos⟩ (fun i _ => v i.1) = v 0 * v 1 := by
  refine ⟨⟨(FoundationalLemmas.OverAlgebra.modulesOfSection (monoidSection P3)).app _
    (rmVertex modX), ?_, ?_⟩, FoundationalLemmas.OverAlgebra.leftAction_value P3⟩
  · exact congrArg (fun φ : rmNerve.{u} ⟶ rmNerve.{u} => φ.app _ (rmVertex modX))
      (FoundationalLemmas.OverAlgebra.modulesOfSection_proj (monoidSection P3))
  · exact (congrArg (fun φ : rmNerve.{u} ⟶ _ => mapOfVertex (φ.app _ (rmVertex modX)))
      (FoundationalLemmas.OverAlgebra.modulesOfSection_fst (monoidSection P3))).trans
        (OverAlgebra.mapOfVertex_curry_app _ _)

/-- The permutations are a bimodule over themselves by multiplication, and this is
`(h, x) ↦ x * h` at the right action of `RM^⊗` beside the module letter. -/
theorem regular_rightAction :
    (∃ v : (p3Bimodules (p3Alg.{u} 1)) _⦋0⦌, IsP3RegularBimodule v) ∧
    ∀ v : ℕ → P3, ((EndWord.multiplication P3).map p3RightWord).oper
      ⟨0, Nat.one_pos⟩ (fun i _ => v i.1) = v 1 * v 0 :=
  ⟨FoundationalLemmas.OverAlgebra.exists_monoid_bimodule P3,
    FoundationalLemmas.OverAlgebra.rightAction_value P3⟩

/-- The noncommutative model is a fibration of ∞-operads, so it is in the setting of the source;
there the regular left module and the regular bimodule are objects over `A` and over `A` and
`B`. -/
theorem p3_source_case : IsFibrationOfOperads bmProj p3Q.{0} ∧
    (∃ v : (leftModuleOperadOver p3Q.{0} (p3Alg 0)) _⦋0⦌,
      (p3Proj _).app _ v = rmVertex modX ∧ IsP3Regular ((p3Forget _).app _ v)) ∧
    ∃ v : (bimoduleObjectsOver p3Q.{0} (p3Alg 0) (p3Alg 1)) _⦋0⦌, IsP3RegularBimodule v :=
  ⟨isFibrationOfOperads_endOver P3, regular_leftAction.1,
    regular_rightAction.1⟩

/-- The right action is by `B` and not by its opposite: the opposite multiplies in the reversed
order of each fibre, and multiplication is no bimodule over the permutations and their opposite. -/
theorem bimodule_regular_not_opposite :
    (∀ {x y : BM} (f : x ⟶ y) (j : Fin y.n) (w : ℕ → P3),
      (p3OpMul.map f).oper j (fun i _ => w i.1) =
        ((f.toAss.fibre j).map fun i => w i.1).reverse.prod) ∧
    ¬ ∃ v : (p3Bimodules (p3Op.{u} 1)) _⦋0⦌, IsP3RegularBimodule v := by
  refine ⟨fun f j w => ?_,
    FoundationalLemmas.OverAlgebra.not_exists_bimodule_opposite (G := P3) p3_not_comm⟩
  have hrev : ∀ l : List P3,
      @List.prod P3 (oppositeMonoid P3).toMul (oppositeMonoid P3).toOne l = l.reverse.prod :=
    fun l => by
      induction l with
      | nil => rfl
      | cons a l ih =>
        rw [List.reverse_cons, List.prod_append, List.prod_singleton, ← ih]
        rfl
  refine Eq.trans ?_ (hrev _)
  exact congrArg (@List.prod P3 (oppositeMonoid P3).toMul (oppositeMonoid P3).toOne)
    (List.map_congr_left fun i hi => dif_pos ((f.toAss.mem_fibre i j).1 hi))

/-- The left action is by `A` and not by its opposite: multiplication is no left module over the
opposite permutations. -/
theorem leftModule_regular_not_opposite :
    ¬ ∃ v : (p3Modules (p3Op.{u} 0)) _⦋0⦌,
      (p3Proj _).app _ v = rmVertex modX ∧
        IsP3Regular ((p3Forget _).app _ v) :=
  FoundationalLemmas.OverAlgebra.not_exists_leftModule_opposite (G := P3) p3_not_comm

/-- A morphism of left modules over the permutations commutes with the left action: between two
regular modules its component `f` at the module colour has `f (g * x) = g * f x`. -/
theorem leftModuleOperadOver_edge_equivariant
    (e : (p3Modules (p3Alg.{u} 0)) _⦋1⦌)
    (he : (p3Proj _).app _ e = rmNerve.{u}.σ 0 (rmVertex modX))
    (h1 : IsP3Regular (p3LMod.{u}.δ 1 (p3Edge e)))
    (h0 : IsP3Regular (p3LMod.{u}.δ 0 (p3Edge e))) (g x : P3) :
    p3Component (p3Edge e) (g * x) = g * p3Component (p3Edge e) x :=
  FoundationalLemmas.OverAlgebra.moduleEdge_equivariant e he h1 h0 g x

/-- Conjugation by a transposition is a morphism of left modules between two modules over the
permutations, and no morphism of left modules over them: `LMod_A(C_m)` is not full in `LMod(C_m)`.
-/
theorem exists_leftModule_edge_conjugation :
    ∃ e : p3LMod.{u} _⦋1⦌,
      (relativeLeftModuleOperad.proj p3Q.{u}).app _ e = rmNerve.{u}.σ 0 (rmVertex modX) ∧
      IsP3Regular (p3LMod.{u}.δ 1 e) ∧ IsP3Regular (p3LMod.{u}.δ 0 e) ∧
      ¬ ∃ e' : (p3Modules (p3Alg.{u} 0)) _⦋1⦌,
        (p3Proj _).app _ e' = rmNerve.{u}.σ 0 (rmVertex modX) ∧
          (p3Forget _).app _ e' = e :=
  FoundationalLemmas.OverAlgebra.exists_leftModule_edge_not_fixed
    (c := ⟨Equiv.swap 0 1, Equiv.swap 0 1, by decide, by decide⟩) p3_not_comm

/-- A morphism of bimodules over the permutations commutes with the right action: between two
regular bimodules its component `f` at the module colour has `f (x * h) = f x * h`. -/
theorem bimoduleObjectsOver_edge_equivariant
    (e : (p3Bimodules (p3Alg.{u} 1)) _⦋1⦌)
    (h1 : IsP3RegularBimodule ((p3Bimodules (p3Alg 1)).δ 1 e))
    (h0 : IsP3RegularBimodule ((p3Bimodules (p3Alg 1)).δ 0 e))
    (x h : P3) : p3BimoduleComponent e (x * h) = p3BimoduleComponent e x * h :=
  FoundationalLemmas.OverAlgebra.bimoduleEdge_equivariant e h1 h0 x h

/-- The right module among left modules under a bimodule over the permutations. -/
abbrev p3ToRight : p3Bimodules (p3Alg.{u} 1) ⟶
    (rightModuleObjects (p3Proj (p3Alg.{u} 0)) : SSet.{u}) :=
  pullback.fst _ _

/-- The bimodules are not full among the right modules in left modules: between two regular
bimodules over the permutations there is an edge of `RMod(LMod_A)` that moves `B`, conjugating it by
a transposition, and comes from no edge of bimodules over `A` and `B`. -/
theorem exists_rightModule_edge_conjugation :
    ∃ e : (rightModuleObjects (p3Proj (p3Alg.{u} 0)) : SSet.{u}) _⦋1⦌,
      (∀ i : Fin 2, ∃ v : (p3Bimodules (p3Alg.{u} 1)) _⦋0⦌,
        p3ToRight.app _ v = (rightModuleObjects (p3Proj (p3Alg.{u} 0)) : SSet.{u}).δ i e ∧
          IsP3RegularBimodule v) ∧
      ¬ ∃ e' : (bimoduleObjectsOver p3Q.{u} (p3Alg 0) (p3Alg 1)) _⦋1⦌, p3ToRight.app _ e' = e :=
  FoundationalLemmas.OverAlgebra.exists_rightModule_edge_not_fixed
    (c := ⟨Equiv.swap 0 1, Equiv.swap 0 1, by decide, by decide⟩) p3_not_comm

/-- Morphisms over fixed algebras need not be injective: for the natural numbers under
multiplication `x ↦ x * 0` is a morphism of the regular bimodule to itself. -/
theorem exists_bimodule_edge_zero :
    ∃ e : (bimoduleObjectsOver (endOver.{u} ℕ) (monoidAlgebra ℕ 0) (monoidAlgebra ℕ 1)) _⦋1⦌,
      FoundationalLemmas.OverAlgebra.IsRegularBimodule
        ((bimoduleObjectsOver (endOver.{u} ℕ) (monoidAlgebra ℕ 0) (monoidAlgebra ℕ 1)).δ 1 e) ∧
      FoundationalLemmas.OverAlgebra.IsRegularBimodule
        ((bimoduleObjectsOver (endOver.{u} ℕ) (monoidAlgebra ℕ 0) (monoidAlgebra ℕ 1)).δ 0 e) ∧
      ∀ x, FoundationalLemmas.OverAlgebra.bimoduleComponent e x = x * 0 :=
  FoundationalLemmas.OverAlgebra.exists_bimodule_edge_mul fun g => Nat.mul_comm g 0

/-- An edge of left modules over `ℕ` under multiplication, between regular modules. -/
abbrev IsNatRegularEdge (e : (relativeLeftModuleOperad (endOver.{u} ℕ) : SSet.{u}) _⦋1⦌) : Prop :=
  FoundationalLemmas.OverAlgebra.IsRegular
      ((relativeLeftModuleOperad (endOver ℕ) : SSet.{u}).δ 1 e) ∧
    FoundationalLemmas.OverAlgebra.IsRegular
      ((relativeLeftModuleOperad (endOver ℕ) : SSet.{u}).δ 0 e)

/-- The same for the regular left module: `x ↦ x * 0` is a morphism over the module colour. -/
theorem exists_leftModule_edge_zero :
    ∃ e : (leftModuleOperadOver (endOver.{u} ℕ) (monoidAlgebra ℕ 0)) _⦋1⦌,
      (leftModuleOperadOver.proj _ _).app _ e = rmNerve.{u}.σ 0 (rmVertex modX) ∧
      IsNatRegularEdge ((leftModuleOperadOver.toLeftModule _ _).app _ e) ∧
      ∀ x, FoundationalLemmas.OverAlgebra.component
        ((leftModuleOperadOver.toLeftModule _ _).app _ e) .m x = x * 0 := by
  obtain ⟨e, hp, h1, h0, hx⟩ :=
    FoundationalLemmas.OverAlgebra.exists_leftModule_edge_mul.{u} (G := ℕ) (c := 0)
      fun g => Nat.mul_comm g 0
  exact ⟨e, hp, ⟨h1, h0⟩, hx⟩

end Monoid

/-! ### Labelled words -/

section Labelled

open LabelledWord (over total vertexLab)

variable {L : Type} [Preorder L]

/-- The labels fall along an inert edge of labelled words; as they always grow, they are kept. -/
theorem labels_le_of_isInertOver (e : (total.{0} L) _⦋1⦌)
    (he : IsInertOver (over L ≫ bmProj) e) (i : Fin (((over L).app _ e).down.obj 0).n)
    (j : Fin (((over L).app _ e).down.obj 1).n)
    (h : (((over L).app _ e).down.map' 0 1).toAss.toFun i = some j) :
    ∃ x y, vertexLab ((total.{0} L).δ 1 e) i.1 = some x ∧
      vertexLab ((total.{0} L).δ 0 e) j.1 = some y ∧ y ≤ x := by
  obtain ⟨e⟩ := e
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain ⟨hin, hc⟩ := he
  change Fin X.word.n at i
  change Fin Y.word.n at j
  change f.1.toAss.toFun i = some j at h
  refine ⟨_, _, LabelledWord.labNat_val X i, LabelledWord.labNat_val Y j, ?_⟩
  have hin' : FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map f.1) := hin
  choose pre hfib hpre hlo hhi using fun k => BMInert.fibre_eq_singleton_of_inert f.1 hin' k
  have huniq : ∀ (l : Fin X.word.n) (k : Fin Y.word.n),
      f.1.toAss.toFun l = some k → l = pre k := fun l k hl =>
    List.mem_singleton.1 (hfib k ▸ (f.1.toAss.mem_fibre l k).2 hl)
  let g : X ⟶ (⟨Y.word, fun k => X.lab (pre k)⟩ : LabelledWord L) :=
    ⟨f.1, fun l k hl => le_of_eq (congrArg X.lab (huniq l k hl))⟩
  obtain ⟨φ, hφ, hβ⟩ := exists_lift_of_isCocartesianEdge_uliftFunctor_nerveMap
    (LabelledWord.forget L ⋙ BM.toAss ⋙ Ass.toFinPointed) f hc g (𝟙 _) (Category.comp_id _)
  have hj : φ.1.toAss.toFun j = some j :=
    congrArg (fun ψ : FinPointed.of Y.word.n ⟶ FinPointed.of Y.word.n => ψ.hom.toFun (some j)) hβ
  exact (φ.2 j j hj).trans (le_of_eq (congrArg X.lab (huniq i j h).symm))

/-- The words of `Pr(l, (m))` for the objects of `LM^⊗` used below. -/
abbrev prWord (l : LM) : BM := BM.prFunctor.obj (l, RM.reverse.obj modX)

/-- The maps of `Pr(-, (m))`. -/
abbrev prAct {x y : LM} (f : x ⟶ y) : prWord x ⟶ prWord y :=
  BM.prFunctor.map
    ((f, 𝟙 (RM.reverse.obj modX)) : (x, RM.reverse.obj modX) ⟶ (y, RM.reverse.obj modX))

/-- A left module over the algebra of `a` has an underlying label above `a`. -/
theorem le_of_leftModule {a : L}
    (v : (leftModuleOperadOver (over.{0} L) (LabelledBimodules.algebra 0 a)) _⦋0⦌)
    (hv : (leftModuleOperadOver.proj (over.{0} L) (LabelledBimodules.algebra 0 a)).app _ v =
      rmVertex modX) :
    ∃ m, a ≤ m ∧ vertexLab ((leftModuleOperadOver.toModule (over.{0} L)
      (LabelledBimodules.algebra 0 a)).app _ v) 0 = some m := by
  set w := (leftModuleOperadOver.toLeftModule (over.{0} L) (LabelledBimodules.algebra 0 a)).app _ v
  set G := mapOfVertex ((pullback.fst _ _ : leftModuleFamily (over.{0} L) ⟶ _).app _
    ((relativeLeftModuleOperad (over.{0} L)).ι.app _ w)) with hG
  have hsnd : (pullback.snd _ _ : leftModuleFamily (over.{0} L) ⟶ _).app _
      ((relativeLeftModuleOperad (over.{0} L)).ι.app _ w) = rmVertex modX := by
    rw [← hv, ← leftModuleOperadOver.fst_proj (over.{0} L) (LabelledBimodules.algebra 0 a),
      relativeLeftModuleOperad.proj]
    rfl
  have hover : G ≫ over L = lift (𝟙 _) (const (rmVertex modX)) ≫ prNerveMap := by
    rw [hG, OperadModuleSanity.mapOfVertex_comp, hsnd]
  have hres : assToLM ≫ G = LabelledBimodules.algebraMap 0 a :=
    (leftModuleOperadOver_restrict_eq (over.{0} L) (LabelledBimodules.algebra 0 a) v hv).trans
      (LabelledBimodules.toHom_algebra 0 a)
  have hinert : ∀ f : lmNerve.{0} _⦋1⦌, IsInertOver lmProj f →
      IsInertOver (over L ≫ bmProj) (G.app _ f) :=
    fun f hf => OverAlgebra.of_mem_largestWith_zero w.2 f hf
  -- the underlying object is the value at the module colour
  have hmod : (leftModuleOperadOver.toModule (over.{0} L) (LabelledBimodules.algebra 0 a)).app _ v =
      G.app _ (lmVertex (LM.ofColor .m)) := by
    rw [hG, mapOfVertex_app_eq, leftModuleOperadOver.toModule, NatTrans.comp_app_apply,
      relativeLeftModuleOperad.forget, pullback.lift_fst]
    rfl
  have hsrc : ∀ {x y : LM} (f : x ⟶ y),
      (total.{0} L).δ 1 (G.app _ (lmEdge f)) = G.app _ (lmVertex x) ∧
      (total.{0} L).δ 0 (G.app _ (lmEdge f)) = G.app _ (lmVertex y) := fun f =>
    ⟨(SSet.δ_naturality_apply G 1 _).symm.trans (congrArg (fun z => G.app _ z)
        (congrArg ULift.up (ComposableArrows.ext₀ rfl))),
      (SSet.δ_naturality_apply G 0 _).symm.trans (congrArg (fun z => G.app _ z)
        (congrArg ULift.up (ComposableArrows.ext₀ rfl)))⟩
  have hedge : ∀ {x y : LM} (f : x ⟶ y),
      ((over L).app _ (G.app _ (lmEdge f))) =
        ULift.up (ComposableArrows.mk₁ (prAct f)) := by
    intro x y f
    rw [← NatTrans.comp_app_apply, hover]
    refine congrArg ULift.up (ComposableArrows.ext₁ rfl rfl ?_)
    exact Eq.trans rfl ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
  have hact : ∀ {x y : LM} (f : x ⟶ y) (i j : ℕ),
      (∃ (hi : i < (prWord x).n) (hj : j < (prWord y).n), (prAct f).toAss.toFun
          ⟨i, hi⟩ = some ⟨j, hj⟩) →
      ∀ F : bmNerve.{0} _⦋1⦌, F = (over L).app _ (G.app _ (lmEdge f)) →
        ∃ (i' : Fin (F.down.obj 0).n) (j' : Fin (F.down.obj 1).n),
          (F.down.map' 0 1).toAss.toFun i' = some j' ∧ i'.1 = i ∧ j'.1 = j := by
    rintro x y f i j ⟨hi, hj, h⟩ F rfl
    rw [hedge f]
    exact ⟨⟨i, hi⟩, ⟨j, hj⟩, h, rfl, rfl⟩
  have hgrow : ∀ {x y : LM} (f : x ⟶ y) (i j : ℕ),
      (∃ (hi : i < (prWord x).n) (hj : j < (prWord y).n), (prAct f).toAss.toFun
          ⟨i, hi⟩ = some ⟨j, hj⟩) →
      ∃ p q, vertexLab (G.app _ (lmVertex x)) i = some p ∧
        vertexLab (G.app _ (lmVertex y)) j = some q ∧ p ≤ q ∧
        (IsInertOver lmProj (lmEdge f) → q ≤ p) := by
    intro x y f i j h
    obtain ⟨i', j', hij, rfl, rfl⟩ := hact f i j h _ rfl
    obtain ⟨p, q, hp, hq, hpq⟩ := LabelledBimodules.exists_le_of_edge _ i' j' hij
    rw [(hsrc f).1] at hp
    rw [(hsrc f).2] at hq
    refine ⟨p, q, hp, hq, hpq, fun hf => ?_⟩
    obtain ⟨p', q', hp', hq', hqp⟩ := labels_le_of_isInertOver _ (hinert _ hf) i' j' hij
    rw [(hsrc f).1] at hp'
    rw [(hsrc f).2] at hq'
    rwa [Option.some_injective _ (hp.symm.trans hp'), Option.some_injective _ (hq.symm.trans hq')]
  obtain ⟨p, q, hp, hq, hpq, hqp⟩ := hgrow (LM.inertA 0) 0 0 ⟨by decide, by decide, by decide⟩
  obtain ⟨p', m, hp', hm, hpm, -⟩ := hgrow (LM.act 1) 0 0 ⟨by decide, by decide, by decide⟩
  have hqa : q = a := by
    have h := congrArg (fun φ : assNerve.{0} ⟶ total.{0} L =>
      vertexLab (φ.app _ (ULift.up (ComposableArrows.mk₀ (show Assoc from (1 : ℕ))) :
        assNerve.{0} _⦋0⦌)) 0) hres
    have hv1 : assToLM.{0}.app _
        (ULift.up (ComposableArrows.mk₀ (show Assoc from (1 : ℕ))) : assNerve.{0} _⦋0⦌) =
        lmVertex (LM.ofColor .a) := congrArg ULift.up (ComposableArrows.ext₀ rfl)
    have h' : vertexLab (G.app _ (lmVertex (LM.ofColor .a))) 0 = some a :=
      ((congrArg (fun z => vertexLab (G.app _ z) 0) hv1).symm.trans h).trans rfl
    exact Option.some_injective _ (hq.symm.trans h')
  have hin : IsInertOver lmProj (lmEdge (LM.inertA 0)) := by
    rw [LMCocartesian.isInertOver_lmProj_iff_univ]
    intro j
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    exact ⟨some (0 : Fin 2), rfl, fun o ho => by
      revert o
      intro o ho
      change Option (Fin 2) at o
      rcases o with _ | i
      · cases (LM.inertA 0).toAss.toFinPointed.hom.map_point.symm.trans ho
      · have hi := ((LM.inertA 0).toAss.mem_fibre i (0 : Fin 1)).2 ho
        exact congrArg some (List.mem_singleton.1 hi)⟩
  refine ⟨m, ?_, (congrArg (fun z => vertexLab z 0) hmod).trans hm⟩
  rw [← hqa]
  refine (hqp hin).trans ?_
  rwa [Option.some_injective _ (hp.symm.trans hp')]

/-- Under a section by colours the underlying module at the module colour has the middle label. -/
theorem sectionMap_toModule {a b m : L} (ha : a ≤ m) (hb : b ≤ m) :
    LabelledBimodules.sectionMap.{0} ha hb ≫ leftModuleOperadOver.toModule _ _ =
      prModuleSlice ≫ LabelledWord.byColour ha hb := by
  rw [LabelledBimodules.sectionMap, leftModuleOperadOver.toModule,
    leftModuleOperadOver.toLeftModule, pullback.lift_fst_assoc, LabelledBimodules.modules,
    relativeLeftModuleOperad.forget, pullback.lift_fst, Subcomplex.lift_ι_assoc,
    pullback.lift_fst_assoc, ← Category.assoc (curry _), comp_lift, comp_const, Category.comp_id,
    ← Category.id_comp (curry _), ← lift_whiskerLeft, Category.assoc,
    whiskerLeft_curry_ihom_ev_app]
  rfl

/-- In labelled words the left modules over the algebra of `a` are the labels above `a`. -/
theorem leftModules_labelled_iff {a m : L} :
    (∃ v : (leftModuleOperadOver (over.{0} L) (LabelledBimodules.algebra 0 a)) _⦋0⦌,
      (leftModuleOperadOver.proj (over.{0} L) (LabelledBimodules.algebra 0 a)).app _ v =
          rmVertex modX ∧
        vertexLab ((leftModuleOperadOver.toModule (over.{0} L)
          (LabelledBimodules.algebra 0 a)).app _ v) 0 = some m) ↔ a ≤ m := by
  refine ⟨fun ⟨v, hv, hm⟩ => ?_, fun ha => ?_⟩
  · obtain ⟨m', ha, hm'⟩ := le_of_leftModule v hv
    rwa [Option.some_injective _ (hm.symm.trans hm')]
  · refine ⟨(LabelledBimodules.sectionMap ha (le_refl m)).app _ (rmVertex modX), ?_, ?_⟩
    · rw [← NatTrans.comp_app_apply, LabelledBimodules.sectionMap_proj]
      rfl
    · rw [← NatTrans.comp_app_apply, sectionMap_toModule]
      exact (LabelledWord.labNat_val ((LabelledWord.byColourFunctor ha (le_refl m)).obj
        (prWord (LM.ofColor .m))) ⟨0, (show 0 < (prWord (LM.ofColor .m)).n by decide)⟩).trans
          (congrArg some rfl)

/-- The bimodules exist as soon as `a` and `b` have an upper bound. -/
theorem nonempty_bimoduleObjectsOver_labelled {a b m : L} (ha : a ≤ m) (hb : b ≤ m) :
    Nonempty ((bimoduleObjectsOver (over.{0} L) (LabelledBimodules.algebra 0 a)
      (LabelledBimodules.algebra 1 b)) _⦋0⦌) :=
  LabelledBimodules.nonempty_of_le ha hb

/-- A bimodule over `a` and `b` has an underlying label above `a`. -/
theorem le_of_bimodule {a b : L} (v : (bimoduleObjectsOver (over.{0} L)
    (LabelledBimodules.algebra 0 a) (LabelledBimodules.algebra 1 b)) _⦋0⦌) :
    ∃ m, a ≤ m ∧ vertexLab ((relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _
      ((pullback.fst _ _ : bimoduleObjectsOver (over.{0} L) (LabelledBimodules.algebra 0 a)
        (LabelledBimodules.algebra 1 b) ⟶ _).app _ v)) ≫
          leftModuleOperadOver.toModule _ _).app _ (rmVertex modX)) 0 = some m := by
  rw [NatTrans.comp_app_apply]
  refine le_of_leftModule _ ?_
  rw [← NatTrans.comp_app_apply, relativeFunctorSpace.toHom_over_base]
  rfl

/-- Among natural numbers the left modules over `2` are the numbers from `2` on. -/
theorem leftModules_two :
    (¬ ∃ v : (leftModuleOperadOver (over.{0} ℕ) (LabelledBimodules.algebra 0 2)) _⦋0⦌,
      (leftModuleOperadOver.proj (over.{0} ℕ) (LabelledBimodules.algebra 0 2)).app _ v =
          rmVertex modX ∧
        vertexLab ((leftModuleOperadOver.toModule (over.{0} ℕ)
          (LabelledBimodules.algebra 0 2)).app _ v) 0 = some 1) ∧
    (∃ v : (leftModuleOperadOver (over.{0} ℕ) (LabelledBimodules.algebra 0 2)) _⦋0⦌,
      (leftModuleOperadOver.proj (over.{0} ℕ) (LabelledBimodules.algebra 0 2)).app _ v =
          rmVertex modX ∧
        vertexLab ((leftModuleOperadOver.toModule (over.{0} ℕ)
          (LabelledBimodules.algebra 0 2)).app _ v) 0 = some 5) :=
  ⟨fun h => absurd (leftModules_labelled_iff.1 h) (by decide),
    leftModules_labelled_iff.2 (by decide)⟩

/-- There is a right `3`-module among the left modules over `2`. -/
theorem nonempty_bimoduleObjectsOver_two_three :
    Nonempty ((bimoduleObjectsOver (over.{0} ℕ) (LabelledBimodules.algebra 0 2)
      (LabelledBimodules.algebra 1 3)) _⦋0⦌) :=
  nonempty_bimoduleObjectsOver_labelled (m := 5) (by decide) (by decide)

/-- The label of the module under a bimodule. -/
abbrev bimoduleLab {a b : L} (v : (bimoduleObjectsOver (over.{0} L)
    (LabelledBimodules.algebra 0 a) (LabelledBimodules.algebra 1 b)) _⦋0⦌) : Option L :=
  vertexLab ((relativeFunctorSpace.toHom ((rightModuleObjects _).ι.app _ ((pullback.fst _ _ :
      bimoduleObjectsOver (over.{0} L) (LabelledBimodules.algebra 0 a)
        (LabelledBimodules.algebra 1 b) ⟶ rightModuleObjects _).app _ v)) ≫
    leftModuleOperadOver.toModule _ _).app _ (rmVertex modX)) 0

/-- The labels at the source and at the target of a morphism of bimodules. -/
abbrev bimoduleEdgeLabs {a b : L} (e : (bimoduleObjectsOver (over.{0} L)
    (LabelledBimodules.algebra 0 a) (LabelledBimodules.algebra 1 b)) _⦋1⦌) : Option L × Option L :=
  (bimoduleLab ((bimoduleObjectsOver _ _ _).δ 1 e), bimoduleLab ((bimoduleObjectsOver _ _ _).δ 0 e))

/-- The labels at the source and at the target of a morphism of left modules. -/
abbrev leftModuleEdgeLabs {a : L} (e : (leftModuleOperadOver (over.{0} L)
    (LabelledBimodules.algebra 0 a)) _⦋1⦌) : Option L × Option L :=
  (vertexLab ((leftModuleOperadOver.toModule _ _).app _ ((leftModuleOperadOver _ _).δ 1 e)) 0,
    vertexLab ((leftModuleOperadOver.toModule _ _).app _ ((leftModuleOperadOver _ _).δ 0 e)) 0)

/-- The bimodules over `2` and `3` are neither discrete nor a groupoid: there is a morphism from
the one on `5` to the one on `7`, and none back. -/
theorem bimodule_edges_two_three :
    (∃ e : (bimoduleObjectsOver (over.{0} ℕ) (LabelledBimodules.algebra 0 2)
        (LabelledBimodules.algebra 1 3)) _⦋1⦌, bimoduleEdgeLabs e = (some 5, some 7)) ∧
    ¬ ∃ e : (bimoduleObjectsOver (over.{0} ℕ) (LabelledBimodules.algebra 0 2)
        (LabelledBimodules.algebra 1 3)) _⦋1⦌, bimoduleEdgeLabs e = (some 7, some 5) := by
  refine ⟨?_, fun ⟨e, he⟩ => ?_⟩
  · obtain ⟨e, h1, h0⟩ := (FoundationalLemmas.OverAlgebra.exists_bimodule_edge_iff.{0}
      (a := 2) (b := 3) (m := 5) (m' := 7) (by decide) (by decide)).2 (by decide)
    exact ⟨e, Prod.ext h1 h0⟩
  · exact absurd ((FoundationalLemmas.OverAlgebra.exists_bimodule_edge_iff.{0}
      (a := 2) (b := 3) (m := 7) (m' := 5) (by decide) (by decide)).1
        ⟨e, congrArg Prod.fst he, congrArg Prod.snd he⟩) (by decide)

/-- Morphisms of bimodules are no mere identities: in some case one has two different ends. -/
theorem exists_bimodule_edge_ne :
    ∃ (C : SSet.{0}) (q : C ⟶ bmNerve.{0}) (A : (bmSideAlgebras q 0 : SSet.{0}) _⦋0⦌)
      (B : (bmSideAlgebras q 1 : SSet.{0}) _⦋0⦌) (e : (bimoduleObjectsOver q A B) _⦋1⦌),
      (bimoduleObjectsOver q A B).δ 1 e ≠ (bimoduleObjectsOver q A B).δ 0 e := by
  obtain ⟨e, he⟩ := bimodule_edges_two_three.1
  refine ⟨_, over.{0} ℕ, _, _, e, fun h => ?_⟩
  have h1 := congrArg Prod.fst he
  rw [bimoduleEdgeLabs, h] at h1
  exact absurd (Option.some_injective _ (h1.symm.trans (congrArg Prod.snd he))) (by decide)

/-- Over the module colour there is a morphism of left modules over `2` from `5` to `7`. -/
theorem leftModule_edge_two :
    ∃ e : (leftModuleOperadOver (over.{0} ℕ) (LabelledBimodules.algebra 0 2)) _⦋1⦌,
      (leftModuleOperadOver.proj _ _).app _ e = rmNerve.{0}.σ 0 (rmVertex modX) ∧
        leftModuleEdgeLabs e = (some 5, some 7) := by
  obtain ⟨e, hp, h1, h0⟩ := FoundationalLemmas.OverAlgebra.exists_leftModule_edge_of_le.{0}
    (a := 2) (m := 5) (m' := 7) (by decide) (by decide)
  exact ⟨e, hp, Prod.ext h1 h0⟩

/-- Bimodules of labelled words are the common upper bounds: there is one over `a` and `b` exactly
when some label lies above both, the right bound `b ≤ m` being necessary as well as the left. -/
theorem nonempty_bimoduleObjectsOver_labelled_iff {L : Type} [Preorder L] (a b : L) :
    Nonempty ((bimoduleObjectsOver (over.{0} L) (LabelledBimodules.algebra 0 a)
      (LabelledBimodules.algebra 1 b)) _⦋0⦌) ↔ ∃ m, a ≤ m ∧ b ≤ m := by
  constructor
  · intro h
    obtain ⟨v⟩ := h
    obtain ⟨m, ha, hm⟩ := le_of_bimodule (a := a) (b := b) v
    refine ⟨m, ha, ?_⟩
    exact FoundationalLemmas.LabelledBimodules.le_of_bimodule_right (a := a) (b := b)
        (m := m) v ha hm
  · intro h
    obtain ⟨m, ha, hb⟩ := h
    exact nonempty_bimoduleObjectsOver_labelled (m := m) ha hb

/-- Two labels with no common upper bound have no bimodule. -/
theorem isEmpty_bimoduleObjectsOver_singletons :
    IsEmpty ((bimoduleObjectsOver (over.{0} {s : Finset Bool // s.card ≤ 1})
      (LabelledBimodules.algebra 0 ⟨{true}, le_rfl⟩)
      (LabelledBimodules.algebra 1 ⟨{false}, le_rfl⟩)) _⦋0⦌) := by
  refine not_nonempty_iff.1 fun h => ?_
  obtain ⟨⟨s, hs⟩, h1, h2⟩ := (nonempty_bimoduleObjectsOver_labelled_iff _ _).1 h
  exact Bool.noConfusion (Finset.card_le_one.1 hs true (h1 (Finset.mem_singleton_self true)) false
    (h2 (Finset.mem_singleton_self false)))

/-! ### The regime of the source -/

section Regime

open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModule
open HT.Witnesses.AlgebraicTopology.Quasicategory.Algebra.LeftModuleOperad
  (isDiscreteRelativeLimit_down_comp innerFibrations_down_comp)

variable (L) in
/-- Labelled words over pointed sets, as a functor. -/
abbrev lwProj : LabelledWord L ⥤ FinPointed := LabelledWord.forget L ⋙ BM.toAss ⋙ Ass.toFinPointed

/-- The letter and label of a one-letter target of an edge over a projection are those of its
letter, and the edge has one letter in its fibre. -/
theorem fibre_of_proj {X Y : LabelledWord L} (i : Fin X.word.n) (φ : X ⟶ Y) (h1 : Y.word.n = 1)
    (hφ : ∀ l, φ.1.toAss.toFun l = if l = i then some (Fin.cast h1.symm 0) else none) :
    φ.1.toAss.fibre (Fin.cast h1.symm 0) = [i] ∧ Y.word.lo (Fin.cast h1.symm 0) = X.word.lo i ∧
      Y.word.hi (Fin.cast h1.symm 0) = X.word.hi i := by
  have hfib : φ.1.toAss.fibre (Fin.cast h1.symm 0) = [i] :=
    BMInert.eq_singleton_of_nodup (φ.1.toAss.nodup _) i fun l => by
      rw [φ.1.toAss.mem_fibre]
      change φ.1.toAss.toFun l = _ ↔ _
      rw [hφ]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · exact ⟨fun h' => (by cases h'), fun h' => absurd h' h⟩
  have hc := φ.1.chain (Fin.cast h1.symm 0)
  rw [hfib] at hc
  simp only [BM.chain, List.map_cons, List.map_nil, List.foldlM_cons, List.foldlM_nil] at hc
  split_ifs at hc with h
  · exact ⟨hfib, h, by simpa using hc.symm⟩
  · simp at hc

/-- Edges over the projections out of a word, with equal labels, exhibit it as a relative
product. -/
theorem relProd_of_proj {X : LabelledWord L} {T : Fin X.word.n → LabelledWord L}
    (f : ∀ i, X ⟶ T i) (h1 : ∀ i, (T i).word.n = 1)
    (hf : ∀ i l, (f i).1.toAss.toFun l = if l = i then some (Fin.cast (h1 i).symm 0) else none)
    (hlab : ∀ i, (T i).lab (Fin.cast (h1 i).symm 0) ≤ X.lab i) :
    IsRelProd (lwProj L) f := by
  intro y β g hg
  have hfib := fun i => fibre_of_proj i (f i) (h1 i) (hf i)
  have hgi : ∀ i l, (g i).1.toAss.toFun l = (β.hom.toFun (some l)).bind (f i).1.toAss.toFun :=
    fun i l => by
      refine (congrArg (fun ψ : FinPointed.of y.word.n ⟶ FinPointed.of (T i).word.n =>
        ψ.hom.toFun (some l)) (hg i)).trans ?_
      change (f i).1.toAss.toFinPointed.hom.toFun (β.hom.toFun (some l)) = _
      cases β.hom.toFun (some l) with
      | none => exact (f i).1.toAss.toFinPointed.hom.map_point
      | some j => rfl
  have hmem : ∀ i l, l ∈ (g i).1.toAss.fibre (Fin.cast (h1 i).symm 0) ↔
      β.hom.toFun (some l) = some i := fun i l => by
    rw [(g i).1.toAss.mem_fibre]
    change (g i).1.toAss.toFun l = _ ↔ _
    rw [hgi]
    cases β.hom.toFun (some l) with
    | none => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | some j =>
      refine (Eq.congr_left (hf i j)).trans ?_
      split_ifs with h
      · exact ⟨fun _ => congrArg some h, fun _ => rfl⟩
      · exact ⟨fun h' => (by cases h'), fun h' => absurd (Option.some_injective _ h') h⟩
  let H : y.word ⟶ X.word :=
    ⟨⟨β, fun i => (g i).1.toAss.fibre (Fin.cast (h1 i).symm 0), fun i => (g i).1.toAss.nodup _,
      fun l i => hmem i l⟩, fun i => by
        have h := (g i).1.chain (Fin.cast (h1 i).symm 0)
        rw [(hfib i).2.1, (hfib i).2.2] at h
        exact h⟩
  refine ⟨⟨H, fun l i hl => ?_⟩, ⟨rfl, fun i => ?_⟩, ?_⟩
  · refine ((g i).2 l (Fin.cast (h1 i).symm 0) ?_).trans (hlab i)
    exact ((g i).1.toAss.mem_fibre _ _).1 ((hmem i l).2 hl)
  · refine Subtype.ext (BM.Hom.ext (Ass.Hom.ext_of_fibre (funext fun j => ?_)))
    obtain rfl : j = Fin.cast (h1 i).symm 0 :=
      Fin.cast_injective (h1 i) (Subsingleton.elim _ _)
    change List.flatMap _ _ = _
    rw [(hfib i).1]
    exact List.flatMap_singleton _ _
  · rintro h₁ ⟨-, hc⟩
    refine Subtype.ext (BM.Hom.ext (Ass.Hom.ext_of_fibre (funext fun i => ?_)))
    have := congrArg (fun φ : y ⟶ T i => φ.1.toAss.fibre (Fin.cast (h1 i).symm 0)) (hc i)
    change List.flatMap _ _ = _ at this
    rw [(hfib i).1] at this
    exact (List.flatMap_singleton _ _).symm.trans this

/-- An edge of labelled words over an inert map with the labels of the source is inert. -/
theorem isCocartesianEdge_of_labels {X Y : LabelledWord L} (f : X ⟶ Y)
    (hf : FinPointed.inert ((BM.toAss ⋙ Ass.toFinPointed).map f.1))
    (hlab : ∀ i j, f.1.toAss.toFun i = some j → Y.lab j ≤ X.lab i) :
    IsCocartesianEdge (over L ≫ bmProj)
      (ULift.up (ComposableArrows.mk₁ f) : (total.{0} L) _⦋1⦌) :=
  isCocartesianEdge_uliftFunctor_nerveMap (lwProj L) f
    (LabelledWord.existsUnique_of_inert f hf hlab)

/-- A word with the letters of another at given places. -/
abbrev placed (X : LabelledWord L) {n : ℕ} (s : Fin n → Fin X.word.n) : LabelledWord L :=
  ⟨⟨n, fun j => X.word.lo (s j), fun j => X.word.hi (s j), fun j => X.word.lo_le_hi (s j)⟩,
    fun j => X.lab (s j)⟩

/-- The inert map to the placed word. -/
def toPlaced (X : LabelledWord L) {n : ℕ} (g : FinPointed.of X.word.n ⟶ FinPointed.of n)
    (s : Fin n → Fin X.word.n) (hs : ∀ a j, g.hom.toFun (some a) = some j ↔ a = s j) :
    X ⟶ placed X s :=
  ⟨⟨inertLift g s hs, fun j => by
    simp [BM.chain, inertLift]⟩, fun a j h => le_of_eq (congrArg X.lab ((hs a j).1 h))⟩

/-- The projection of an edge of labelled words. -/
theorem over_bmProj_mk₁ {X Y : LabelledWord L} (f : X ⟶ Y) :
    (over L ≫ bmProj).app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f) : (total.{0} L) _⦋1⦌) =
      ULift.up (ComposableArrows.mk₁ ((lwProj L).map f)) :=
  congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))

/-- Labelled words over pointed sets form an ∞-operad. -/
theorem isInfinityOperad_labelled : IsInfinityOperad (over.{0} L ≫ bmProj) := by
  refine ⟨innerFibrations_down_comp _ (innerFibrations_nerveMap (lwProj L)), ?_, ?_, ?_⟩
  · intro x g hg hx
    obtain ⟨x⟩ := x
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain ⟨g⟩ := g
    obtain ⟨b, c, φ, rfl⟩ := ComposableArrows.mk₁_surjective g
    obtain rfl : b = X.word.n :=
      congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    obtain ⟨s, hs⟩ := exists_inert_section φ hg
    exact ⟨ULift.up (ComposableArrows.mk₁ (toPlaced X φ s hs)),
      congrArg ULift.up (ComposableArrows.ext₀ rfl), (over_bmProj_mk₁ _).trans rfl,
      isCocartesianEdge_of_labels (toPlaced X φ s hs) hg
        fun a j h => le_of_eq (congrArg X.lab ((hs a j).1 h).symm)⟩
  · intro m x e hx he
    obtain ⟨x⟩ := x
    obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
    obtain rfl : X.word.n = m :=
      congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) hx
    have key : ∀ i, ∃ (T : LabelledWord L) (φ : X ⟶ T) (h1 : T.word.n = 1),
        e i = ULift.up (ComposableArrows.mk₁ φ) ∧
        (∀ l, φ.1.toAss.toFun l = if l = i then some (Fin.cast h1.symm 0) else none) ∧
        T.lab (Fin.cast h1.symm 0) ≤ X.lab i := by
      intro i
      obtain ⟨h1, h2, h3⟩ := he i
      obtain ⟨b, c, φ, hφ⟩ := ComposableArrows.mk₁_surjective (e i).down
      have hφ' : e i = ULift.up (ComposableArrows.mk₁ φ) := congrArg ULift.up hφ
      rw [hφ'] at h1 h2 h3
      obtain rfl : b = X := congrArg (fun z : (total.{0} L) _⦋0⦌ => z.down.obj 0) h1
      replace h2 := (over_bmProj_mk₁ φ).symm.trans h2
      obtain ⟨⟨n, lo, hi, hle⟩, lab⟩ := c
      obtain rfl : n = 1 :=
        congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => z.down.obj 1) h2
      have hα : φ.1.toAss.toFinPointed = FinPointed.proj b.word.n i :=
        arrow_eq (congrArg (fun z : finPointedNerve.{0} _⦋1⦌ => Arrow.mk z.down.hom) h2)
      have hfun : ∀ l, φ.1.toAss.toFun l = if l = i then some (0 : Fin 1) else none := fun l =>
        congrArg (fun ψ : FinPointed.of b.word.n ⟶ FinPointed.of 1 => ψ.hom.toFun (some l)) hα
      refine ⟨_, φ, rfl, hφ', hfun, ?_⟩
      obtain ⟨p, q, hp, hq, hqp⟩ := labels_le_of_isInertOver
        (ULift.up (ComposableArrows.mk₁ φ) : (total.{0} L) _⦋1⦌)
        ⟨(show FinPointed.inert φ.1.toAss.toFinPointed by
          rw [hα]
          exact FinPointed.inert_proj _ i), h3⟩
        i (0 : Fin 1) ((hfun i).trans (if_pos rfl))
      refine le_trans (le_of_eq ?_) (hqp.trans (le_of_eq ?_))
      · exact Option.some_injective _
          ((LabelledWord.labNat_val
            (⟨⟨1, lo, hi, hle⟩, lab⟩ : LabelledWord L) (0 : Fin 1)).symm.trans
              ((congrArg (fun z => vertexLab z 0)
                (congrArg ULift.up (ComposableArrows.ext₀ rfl))).trans hq))
      · exact Option.some_injective _ (hp.symm.trans
          ((congrArg (fun z => vertexLab z i.1) h1).trans (LabelledWord.labNat_val b i)))
    choose T φ h1 he' hf hlab using key
    obtain rfl : e = fun i => ULift.up (ComposableArrows.mk₁ (φ i)) := funext he'
    exact isDiscreteRelativeLimit_down_comp _ _ _
      (isDiscreteRelativeLimit_nerve (lwProj L) φ (relProd_of_proj φ h1 hf hlab))
  · intro m c hc
    have hn : ∀ i, ((c i).down.obj 0).word.n = 1 := fun i =>
      congrArg (fun z : finPointedNerve.{0} _⦋0⦌ => z.down.obj 0) (hc i)
    let X : LabelledWord L :=
      ⟨⟨m, fun i => ((c i).down.obj 0).word.lo (Fin.cast (hn i).symm 0),
        fun i => ((c i).down.obj 0).word.hi (Fin.cast (hn i).symm 0),
        fun i => ((c i).down.obj 0).word.lo_le_hi _⟩,
        fun i => ((c i).down.obj 0).lab (Fin.cast (hn i).symm 0)⟩
    have hs : ∀ (i : Fin m) a j, (FinPointed.proj m i).hom.toFun (some a) = some j ↔
        a = (fun _ : Fin 1 => i) j := fun i a j => by
      change (if (show Fin m from a) = i then some (0 : Fin 1) else none) = some j ↔ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => rfl⟩
      · exact ⟨fun h' => (by cases h'), fun h' => absurd h' h⟩
    have key : ∀ (Y : LabelledWord L) (h : Y.word.n = 1), Y = (⟨⟨1,
        fun _ => Y.word.lo (Fin.cast h.symm 0), fun _ => Y.word.hi (Fin.cast h.symm 0),
        fun _ => Y.word.lo_le_hi _⟩, fun _ => Y.lab (Fin.cast h.symm 0)⟩ : LabelledWord L) := by
      rintro ⟨⟨n, lo, hi, hle⟩, lab⟩ h
      obtain rfl : n = 1 := h
      have e : ∀ {β : Type} (u : Fin 1 → β), u = fun _ => u 0 := fun u =>
        funext fun j => by rw [Subsingleton.elim j 0]
      obtain ⟨p, rfl⟩ : ∃ p, lo = fun _ => p := ⟨_, e lo⟩
      obtain ⟨q, rfl⟩ : ∃ q, hi = fun _ => q := ⟨_, e hi⟩
      obtain ⟨r, rfl⟩ : ∃ r, lab = fun _ => r := ⟨_, e lab⟩
      rfl
    have hpl : ∀ i, c i = ULift.up (ComposableArrows.mk₀ (placed X fun _ : Fin 1 => i)) := fun i =>
      congrArg ULift.up (ComposableArrows.ext₀ (key _ (hn i)))
    refine ⟨ULift.up (ComposableArrows.mk₀ X), fun i => ULift.up (ComposableArrows.mk₁
      (toPlaced X (FinPointed.proj m i) (fun _ => i) (hs i))), rfl, fun i =>
      ⟨congrArg ULift.up (ComposableArrows.ext₀ rfl),
        Eq.trans (congrArg ULift.up (ComposableArrows.ext₀ (F := (nerve (LabelledWord L)).δ 0
          (ComposableArrows.mk₁ (toPlaced X (FinPointed.proj m i) (fun _ => i) (hs i))))
          (G := ComposableArrows.mk₀ (placed X fun _ : Fin 1 => i)) rfl)) (hpl i).symm,
        (over_bmProj_mk₁ _).trans rfl,
        isCocartesianEdge_of_labels (toPlaced X _ _ (hs i)) (FinPointed.inert_proj _ i)
          fun a j h => le_of_eq (congrArg X.lab ((hs i a j).1 h).symm)⟩⟩

/-- Invertible edges of `BM^⊗` lift to labelled words. -/
theorem isIsofibration_labelled : IsIsofibration (over.{0} L) := by
  refine ⟨innerFibrations_down_comp _ (innerFibrations_nerveMap (LabelledWord.forget L)),
    fun x e he hinv => ?_⟩
  obtain ⟨x⟩ := x
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain ⟨e⟩ := e
  obtain ⟨b, c, α, rfl⟩ := ComposableArrows.mk₁_surjective e
  obtain rfl : b = X.word := congrArg (fun z : bmNerve.{0} _⦋0⦌ => z.down.obj 0) he
  obtain ⟨I⟩ := hinv
  have : IsIso α := isIso_of_invStruct α ((I.map (down (nerve BM))).ofEq rfl)
  have hinv : ∀ j : Fin c.n, ∃ i : Fin X.word.n, (inv α).toAss.toFun j = some i := fun j => by
    have h : (inv α ≫ α).toAss.toFun j = some j := by rw [IsIso.inv_hom_id]; rfl
    change α.toAss.toFinPointed.hom.toFun ((inv α).toAss.toFun j) = some j at h
    cases hj : (inv α).toAss.toFun j with
    | none => rw [hj] at h; cases α.toAss.toFinPointed.hom.map_point.symm.trans h
    | some i => exact ⟨i, rfl⟩
  choose s hs using hinv
  have hαs : ∀ i j, α.toAss.toFun i = some j → i = s j := fun i j h => by
    have h' : (α ≫ inv α).toAss.toFun i = some i := by rw [IsIso.hom_inv_id]; rfl
    change (inv α).toAss.toFinPointed.hom.toFun (α.toAss.toFun i) = some i at h'
    rw [h] at h'
    exact Option.some_injective _ (h'.symm.trans (hs j))
  let Y : LabelledWord L := ⟨c, fun j => X.lab (s j)⟩
  let α' : X ⟶ Y := ⟨α, fun i j h => le_of_eq (congrArg X.lab (hαs i j h))⟩
  let β' : Y ⟶ X := ⟨inv α, fun j i h => le_of_eq (congrArg X.lab
    (Option.some_injective _ ((hs j).symm.trans h)))⟩
  have : IsIso α' := ⟨⟨β', Subtype.ext (IsIso.hom_inv_id α), Subtype.ext (IsIso.inv_hom_id α)⟩⟩
  obtain ⟨I'⟩ := isInvertibleEdge_mk₁ α'
  exact ⟨ULift.up (ComposableArrows.mk₁ α'), congrArg ULift.up (ComposableArrows.ext₀ rfl),
    congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))),
    ⟨(I'.map (up (nerve (LabelledWord L)))).ofEq rfl⟩⟩

/-- **The regime of the source**: labelled words over `BM^⊗` are a fibration of ∞-operads. -/
theorem isFibrationOfOperads_labelled : IsFibrationOfOperads bmProj (over.{0} L) := by
  refine ⟨isIsofibration_labelled, isInfinityOperad_labelled, fun e he => ⟨he.1, ?_⟩,
    inferInstanceAs (Quasicategory ((SSet.uliftFunctor.{0, 0}).obj (nerve BM)))⟩
  obtain ⟨e⟩ := e
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have h : (over L).app _ (ULift.up (ComposableArrows.mk₁ f) : (total.{0} L) _⦋1⦌) =
      (ULift.up (ComposableArrows.mk₁ f.1) : bmNerve.{0} _⦋1⦌) :=
    congrArg ULift.up (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm)))
  rw [h]
  exact isCocartesianEdge_uliftFunctor_nerveMap (BM.toAss ⋙ Ass.toFinPointed) f.1
    (BMInert.bm_isCoCartesian_of_inert f.1 he.1)

/-- The two notions in the case of the source: over a fibration of ∞-operads there is a left
module over the algebra of a label just at the labels above it, and a bimodule over two labels
exactly when some label lies above both. -/
theorem labelled_source_case {a b m : L} :
    IsFibrationOfOperads bmProj (over.{0} L) ∧
      ((∃ v : (leftModuleOperadOver (over.{0} L) (LabelledBimodules.algebra 0 a)) _⦋0⦌,
        (leftModuleOperadOver.proj (over.{0} L) (LabelledBimodules.algebra 0 a)).app _ v =
            rmVertex modX ∧
          vertexLab ((leftModuleOperadOver.toModule (over.{0} L)
            (LabelledBimodules.algebra 0 a)).app _ v) 0 = some m) ↔ a ≤ m) ∧
      (Nonempty ((bimoduleObjectsOver (over.{0} L) (LabelledBimodules.algebra 0 a)
        (LabelledBimodules.algebra 1 b)) _⦋0⦌) ↔ ∃ m, a ≤ m ∧ b ≤ m) :=
  ⟨isFibrationOfOperads_labelled, leftModules_labelled_iff,
    nonempty_bimoduleObjectsOver_labelled_iff a b⟩

end Regime

end Labelled

end SSet.OverAlgebraTests

end
