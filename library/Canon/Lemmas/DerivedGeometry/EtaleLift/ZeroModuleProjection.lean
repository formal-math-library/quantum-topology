import Canon.DerivedGeometry.DiscreteAlgebras
import Canon.DerivedGeometry.ProjectiveModule
import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.DiscreteReflection
import Canon.Lemmas.DerivedGeometry.Cotangent.Components.ShapeMaps
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ProductInvariance
import Canon.Lemmas.DerivedGeometry.Cotangent.Formal.ZeroVertex
import Canon.Lemmas.DerivedGeometry.Cotangent.PairPresheaves
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.CoreflectionCoCartesian
import Canon.Lemmas.InfinityCat.Limits.StronglyFinalOp
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.InfinityCat.SpacesInvertible
import Canon.Lemmas.Quasicategory.CurryEvaluation

/-!
# The projection of a square-zero extension by a zero module

If the module of a pair `(B, M)` is zero, then its space is contractible, so every map from a pair
of a polynomial algebra and a free module to `(B, M)` is determined by its restriction to the
algebra, and the projection of `B ⊕ M` onto `B` is invertible.

## Main results

* `DerivedGeometry.animatedModules.IsZero.takesToPoint`: the space of a zero module is contractible.
* `DerivedGeometry.animatedModules.isHomotopyEquivalence_spaceMap_ofZero`.
* `DerivedGeometry.isInvertibleEdge_squareZeroTriangle_projection`: the projection is invertible.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory
  Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry

/-- An edge of spaces whose map is a homotopy equivalence is invertible. -/
theorem isInvertibleEdge_of_isHomotopyEquivalence_edgeMap
    (σ : SSet.infinityCategoryOfSpaces.{u} _⦋1⦌)
    (h : InfinityCat.IsHomotopyEquivalence (SSet.infinityCategoryOfSpaces.edgeMap σ)) :
    SSet.IsInvertibleEdge SSet.infinityCategoryOfSpaces.{u} σ := by
  rw [animatedAlgebras.edgeMap_eq] at h
  exact cast (congrArg (SSet.IsInvertibleEdge SSet.infinityCategoryOfSpaces.{u})
    (CoherentNerve.eq_ofOrderFunctor_mk₁ (C := InfinityCat.Kan.{u}) σ).symm)
    (InfinityCat.isInvertibleEdge_ofNerve _ h)

namespace animatedModules

open PolynomialModuleCat

variable {k : Type u} [CommRing k] {X : (animatedModules k) _⦋0⦌}

/-- The functor of the zero module over an algebra. -/
theorem homOfVertex_zeroSection (B : (animatedAlgebras k) _⦋0⦌) :
    SSet.homOfVertex ((Cotangent.zeroSection k).app _ B).1 =
      opIndexMap (Cotangent.algebraPart k) ≫ SSet.homOfVertex B.1 :=
  SSet.homOfVertex_pre_app_vertex (opIndexMap (Cotangent.algebraPart k)) B.1

/-- The space of the zero module over an algebra is contractible. -/
theorem takesToPoint_zeroSection (B : (animatedAlgebras k) _⦋0⦌) :
    TakesToPoint (SSet.homOfVertex ((Cotangent.zeroSection k).app _ B).1)
      (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k) := by
  rw [homOfVertex_zeroSection]
  exact takesToPoint_comp (Cotangent.algebraPart k) _ (a' := (⟨0⟩ : PolynomialAlgebraCat k)) rfl
    ((vertex_mem_fullSubcomplex_iff _).1 B.2).1

/-- **The space of a zero module is contractible.** -/
theorem IsZero.takesToPoint (hX : IsZero X) :
    TakesToPoint (SSet.homOfVertex X.1) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k) := by
  let B := (animatedModules.toAlgebra k).app _ X
  have := Cotangent.quasicategory_modulesOver B
  have h := (isStronglyFinal_iff_isHomTerminal (overSelf X)).2 hX.2
  have h₀ := (isStronglyFinal_iff_isHomTerminal (Cotangent.zeroObject B)).2
    (Cotangent.isZeroVertex_zeroObject B).2
  obtain ⟨e⟩ := h.nonempty_edge (Cotangent.zeroObject B)
  obtain ⟨I⟩ := (h₀.isInvertibleEdge h e).nonempty_invStruct
  have key : TakesToPoint
      (SSet.homOfVertex ((Cotangent.modulesOverInclusion B).app _ (Cotangent.zeroObject B)))
        (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k) := takesToPoint_zeroSection B
  exact takesToPoint_of_invertible (e.map (Cotangent.modulesOverInclusion B))
    (I.map (Cotangent.modulesOverInclusion B)) key

/-- If the space of the module is contractible, the value at a pair is equivalent to the value at
its algebra. -/
theorem isHomotopyEquivalence_spaceMap_ofZero
    (hX : TakesToPoint (SSet.homOfVertex X.1) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k))
    (P : PolynomialModuleCat k) :
    InfinityCat.IsHomotopyEquivalence (spaceMap (SSet.homOfVertex X.1) (ofZero P)) := by
  let p := SSet.homOfVertex X.1
  have hp : IsProductPreservingModule k p :=
    (InfinityCat.vertex_mem_fullSubcomplex_iff _).1 X.2
  have := kanComplex_spaceAt p
  refine isHomotopyEquivalence_of_bijective_classMap fun K => ?_
  let V := valuesFunctor (isConstantOnEdges_homotopyClassesFunctor K) p
  suffices h : Function.Bijective (V.map (ofZero P).op) from
    (funext fun x => valuesFunctor_map_apply K p (ofZero P) x) ▸ h
  obtain ⟨R, m⟩ := P
  induction m with
  | zero =>
    have e : ofZero (⟨R, 0⟩ : PolynomialModuleCat k) = 𝟙 _ :=
      hom_ext rfl (Matrix.ext fun i => i.elim0)
    rw [e, op_id, CategoryTheory.Functor.map_id]
    exact Function.bijective_id
  | succ m ih =>
    let P : PolynomialModuleCat k := ⟨R, m⟩
    let E : PolynomialModuleCat k := ⟨⟨0⟩, 1⟩
    have hid : (inl P E).algebraMap = AlgHom.id k R.Ring :=
      MvPolynomial.algHom_ext fun i => MvPolynomial.rename_X _ i
    have h₀ : ofZero P ≫ inl P E = ofZero (P.sum E) :=
      hom_ext (show (inl P E).algebraMap.comp (AlgHom.id k R.Ring) = AlgHom.id k R.Ring by
        rw [hid, AlgHom.comp_id]) (Matrix.ext fun i => i.elim0)
    obtain ⟨hu⟩ := (isProductInvariant_homotopyClassesFunctor K).2.1 (kanObj p (op E)) hX
    have hb : Function.Bijective fun x => (V.map (inl P E).op x, V.map (inr P E).op x) := by
      simp only [valuesFunctor_map_apply, V]
      exact bijective_classesOfProduct K (hp.2 P E)
    have hl : Function.Bijective (V.map (inl P E).op) := by
      refine ⟨fun x y e => hb.1 (Prod.ext e (@Subsingleton.elim _ ?_ _ _)), fun z => ?_⟩
      · exact @Unique.instSubsingleton _ hu
      · obtain ⟨x, hx⟩ := hb.2 (z, hu.default)
        exact ⟨x, congrArg Prod.fst hx⟩
    change Function.Bijective (V.map (ofZero (P.sum E)).op)
    rw [← h₀, op_comp, CategoryTheory.Functor.map_comp]
    exact ih.comp hl

/-- If the space of the module is contractible, restriction to the algebra of a pair is an
invertible edge of spaces. -/
theorem isInvertibleEdge_app_opEdge_ofZero
    (hX : TakesToPoint (SSet.homOfVertex X.1) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k))
    (P : PolynomialModuleCat k) :
    SSet.IsInvertibleEdge SSet.infinityCategoryOfSpaces.{u}
      ((SSet.homOfVertex X.1).app _ (opEdge (ofZero P))) := by
  refine isInvertibleEdge_of_isHomotopyEquivalence_edgeMap _ ?_
  have h := isHomotopyEquivalence_spaceMap_ofZero hX P
  have := isHomotopyEquivalence_eqToHom_comp (spaceAt_source _ (ofZero P)).symm
    (spaceAt_target _ (ofZero P)).symm h
  simpa [spaceMap] using this

end animatedModules

variable {k : Type u} [CommRing k]

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces in
/-- The projection of a square-zero extension by a zero module is invertible. -/
theorem isInvertibleEdge_squareZeroTriangle_projection {X : (animatedModules k) _⦋0⦌}
    (hX : animatedModules.IsZero X) :
    (algebraPresheaves k).IsInvertibleEdge ((SSet.homOfVertex ((squareZeroTriangle k).app _ X)).app _
      (SSet.stdSimplex.edge.{u + 1} 2 1 2 (by decide))) := by
  refine isInvertibleEdge_of_components (SSet.Edge.mk' _) fun v => ?_
  obtain ⟨a, rfl⟩ : ∃ a : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ,
      ComposableArrows.mk₀ a = v := ⟨(v : ComposableArrows _ 0).obj 0, ComposableArrows.ext₀ rfl⟩
  obtain ⟨⟨R⟩⟩ := a
  rw [homOfVertex_squareZeroTriangle]
  refine cast (congrArg SSet.infinityCategoryOfSpaces.IsInvertibleEdge ?_)
    (animatedModules.isInvertibleEdge_app_opEdge_ofZero hX.takesToPoint
      ((PolynomialModuleCat.differentials k).obj R))
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app (SSet.curry_comp_evalAt
    (squareZeroHomotopy k ≫ SSet.homOfVertex X.1) _) _) _).symm
  refine congrArg ((SSet.homOfVertex X.1).app _) ?_
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  let x : AsSmall.{u + 1} (PolynomialAlgebraCat k)ᵒᵖ := (AsSmall.up).obj (op R)
  change (AsSmall.up (C := (PolynomialModuleCat k)ᵒᵖ)).map
      ((PolynomialModuleCat.toDifferentials k).app R).op =
    ((squareZeroChain k).map (homOfLE (by decide : (1 : Fin 3) ≤ 2))).app x ≫
      ((squareZeroChain k).obj 2).map (𝟙 x)
  rw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

end DerivedGeometry

end
