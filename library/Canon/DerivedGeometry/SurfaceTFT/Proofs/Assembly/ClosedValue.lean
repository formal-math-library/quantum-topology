import Canon.Bridge.Proofs.InfinityCat.SpanDiagram.BackwardLegs
import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.ClosedStacks
import Canon.DerivedGeometry.SurfaceTFT.Proofs.Assembly.ModuleValues
import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.InvertibleValues

/-!
# The value of the descended map at a closed surface

Along the value cell of a closed morphism, conjugated so that the cell of the morphism of the
unit under it gives the identity, the descended map to modules over the sheaves on the base is
tensoring with the pushforward of the structure sheaf of the mapping stack out of the surface.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 6.

## Main results

* `FieldTheoryResults.SurfaceTFT.exists_rightAdjoint_sheaves_map`
* `FieldTheoryResults.SurfaceTFT.exists_actsAs_closed`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat InfinityCat.PointedTuple Bundle
open MonoidalCategory CartesianMonoidalCategory InfinityCat.SpanShape InfinityCat.SpanDescent
open CobordismGeneral.FirstVertex CobordismGeneral.Localisation HigherBord
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.SurfaceTFT
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace FieldTheoryResults.SurfaceTFT

/-- Isomorphic pointed sets are equal. -/
theorem eq_of_isIso_finPtd {a : FinPtd.{u}} (f : FinPtd.of.{u} 1 ⟶ a) (hf : IsIso f) :
    a = FinPtd.of 1 := by
  obtain ⟨j, hj⟩ := FinPtd.exists_image_of_isIso f 0
  have h : ∀ j', j' = j := fun j' => by
    obtain ⟨i, hi, -⟩ := FinPtd.isInert_of_isIso f j'
    rw [Subsingleton.elim (α := Fin 1) i 0] at hi
    exact Option.some.inj (hi.symm.trans hj)
  obtain ⟨n⟩ := a
  refine congrArg ULift.up ?_
  have : Subsingleton (Fin n) := ⟨fun x y => (h x).trans (h y).symm⟩
  exact le_antisymm (Fin.subsingleton_iff_le_one.1 this) (Fin.pos_iff_nonempty.2 ⟨j⟩)

/-- The values of a composite of three maps. -/
theorem app_eq_of_comp_eq {A B C D : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D} {k : A ⟶ D}
    (e : f ≫ g ≫ h = k) {n : SimplexCategoryᵒᵖ} (x : A.obj n) :
    h.app n (g.app n (f.app n x)) = k.app n x := by
  subst e
  rfl

/-- An edge of modules over one point with invertible value is invertible. -/
theorem isInvertibleEdge_of_forget_over {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]
    {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌}
    {z : (commutativeModulesOver q A : SSet.{u}) _⦋1⦌}
    (hp : (commutativeModulesOver.proj q A).app _ z = NFin.{u}.σ 0 (NFin.pt 1))
    (h : C.IsInvertibleEdge ((commutativeModules.forget q).app _ z.1)) :
    (commutativeModulesOver q A : SSet.{u}).IsInvertibleEdge z := by
  have : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have := commutativeModules.innerFibration_toAlgebras q
  have hza : (commutativeModules.toAlgebras q).app _ z.1 =
      (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).σ 0 A :=
    (ConcreteCategory.congr_hom (congr_app (fibre_ι_comp (commutativeModules.toAlgebras q) A) _)
      z).trans (congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ =>
        (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).map φ.op A) (Subsingleton.elim _ _))
  have hw : (commutativeModules q).IsInvertibleEdge z.1 := by
    rw [← SSet.yonedaEquiv.apply_symm_apply z.1]
    refine commutativeModules.isInvertibleEdge_of_forget (A := A) _ ?_ ?_ ?_
    · refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hza]
      exact (const_app_one (A := (Δ[1] : SSet.{u})) A (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm
    · refine SSet.yonedaEquiv.injective ?_
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact hp
    · rw [Equiv.apply_symm_apply]
      exact h
  have : Quasicategory C :=
    have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
    quasicategory_of_innerFibration q
  have := commutativeModules.innerFibration_proj q
  have : Quasicategory (commutativeModules q) :=
      commutativeModules.quasicategory_commutativeModules q
  obtain ⟨z', hz', hi⟩ := exists_invertible_fibre_edge
    (q := commutativeModules.toAlgebras q) (f := Edge.mk' z.1)
    ((isInvertibleEdge_iff_edge _).2 hw) hza
  obtain rfl : z' = z := Subtype.ext hz'
  exact (isInvertibleEdge_iff_edge _).1 hi

variable {k : Type u} [CommRing k]

/-- **Maps of tuples of perfect stacks that are invertible on positions have right adjoints.** -/
theorem exists_rightAdjoint_tupleSheaves {C : Type (u + 2)} [Category.{u + 1} C]
    {U : C ⥤ Prestack k} (hU : ∀ Y, IsPerfectQC (U.obj Y)) {X Y : PointedTuple C} (b : X ⟶ Y)
    (hb : IsIso (toFinPtd.map b)) (hex : HasTerminalArrows ((tupleSheavesOf U).map b)) :
    ∃ (G : (tupleSheavesOf U).obj Y ⟶ (tupleSheavesOf U).obj X)
      (ε : (tupleSheavesOf U).obj Y ⊗ Δ[1] ⟶ (tupleSheavesOf U).obj Y),
      ι₀ ≫ ε = G ≫ (tupleSheavesOf U).map b ∧ ι₁ ≫ ε = 𝟙 _ ∧
        ∀ d, IsTerminalArrow ((tupleSheavesOf U).map b) (G.app _ d) (homotopyTrace ε d) := by
  let hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨hc⟩ := nonempty_tupleComparison_tupleSheaves hq
  have hF : ∀ X, Quasicategory ((tupleSheavesOf U).obj X) := fun X =>
    quasicategory_tupleSheaves hq ((PointedTuple.mapFunctor U).obj X)
  let V : C → PresentableObj.{u, u + 1} := fun Y => sheavesObj (hU Y)
  let ev : ∀ Y : C, (tupleSheavesOf U).obj ((PointedTuple.constant 1).obj (op Y)) ⟶ (V Y).carrier :=
    fun Y => hc.eval (U.obj Y)
  have hψ := hc.isEquivalence_piSSetLift_mapFunctor U
  obtain ⟨G, ε, -, h₀, h₁, hε, -⟩ :=
    PointedTuple.exists_multilinear_rightAdjoint V ev hF hψ b hb hex fun i j h => by
      obtain ⟨G, ⟨adj⟩⟩ :=
        exists_adjunction_qcPullback hq (U.map (b.map i j h)) (hU (Y.obj j)) (hU (X.obj i))
      have e : (tupleSheavesOf U).map ((PointedTuple.constant 1).map (b.map i j h).op) ≫
          ev (Y.obj j) = ev (X.obj i) ≫ InfinityCat.underlyingMap
            (qcPullback (U.map (b.map i j h))) (qcPullback_proj _) :=
        hc.eval_natural (U.map (b.map i j h))
      exact ⟨_, G, ⟨adj⟩, preservesSmallColimits_of_qcAdjunction hq _ adj (hU _) (hU _),
        e ▸ areNaturallyEquivalent_refl _⟩
  exact ⟨G, ε, h₀, h₁, hε⟩

variable {S : Prestack k}

/-- Maps of tuples over `S` that are invertible on positions have right adjoints. -/
theorem exists_rightAdjoint_sheaves_map {X Y : PointedTuple (PerfectOver S)} (b : X ⟶ Y)
    (hb : IsIso (toFinPtd.map b)) (hex : HasTerminalArrows ((sheaves S).map b)) :
    ∃ (G : (sheaves S).obj Y ⟶ (sheaves S).obj X)
      (ε : (sheaves S).obj Y ⊗ Δ[1] ⟶ (sheaves S).obj Y), ι₀ ≫ ε = G ≫ (sheaves S).map b ∧
      ι₁ ≫ ε = 𝟙 _ ∧ ∀ d, IsTerminalArrow ((sheaves S).map b) (G.app _ d) (homotopyTrace ε d) :=
  exists_rightAdjoint_tupleSheaves PerfectOver.isPerfectQC b hb hex

/-- Invertibility of functors along equal maps. -/
theorem isEquivalence_functor_of_eq {K : SSet.{u + 2}}
    {Γ Γ' : K ⟶ CatInfty.{u + 1}} (h : Γ = Γ') {x y : K _⦋0⦌} (e : Edge x y)
    (he : InfinityCat.IsEquivalence (CatInfty.functor (e.map Γ)).hom) :
    InfinityCat.IsEquivalence (CatInfty.functor (e.map Γ')).hom := by
  subst h
  exact he

variable (hS : IsPerfectQC S) {X : Prestack k} (f : X ⟶ S) (hX : IsPerfectQC X)
  {T : Type} [TopologicalSpace T] {E : T → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- Where a closed morphism lies at one cut, units pull back by an equivalence. -/
theorem isEquivalence_map_units_closedChain
    {p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E}
    (hp : PBordStrGamma.IsClosedMorphism p) (θ : ⦋0⦌ ⟶ ⦋1⦌) (z : SpanShape.{u + 1} 1)
    (hz : (z.first = z.last ∨ θ.toOrderHom 0 = 0) ∨
      ∀ y, y ∉ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p.1.2 0))
    {c : (nerve (diagonalBordisms.{u} E).Elements) _⦋1⦌}
    (hc : c = closedChain E p θ) {P : PointedTuple (PerfectOver S)}
    (hP : P = ((chainMap hS f hX E).app _ c).1.1.1.obj z) (u : unitTuple hS ⟶ P)
    (hu : IsIso (toFinPtd.map u)) :
    InfinityCat.IsEquivalence ((sheaves S).map u) := by
  subst hc hP
  exact isEquivalence_map_units_of_entries hS (eq_of_isIso_finPtd (toFinPtd.map u) hu)
    (isEquivalenceOver_closedChain f hX hS hp θ z hz) u hu

variable (Φ : correspondences S ⟶ PrLTensor.{u, u + 1})
  (hΦ : Φ ≫ PrLTensor.proj = correspondencesProj S)
  (hpure : ∀ e : (correspondences S) _⦋1⦌,
    NFin.IsInertEdge ((correspondencesProj S).app _ e) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y), x.last = y.last →
      IsIso (e.1.1.1.map (homOfLE h))) →
    (∀ {x y : SpanShape.{u + 1} 1} (h : x ≤ y) (i : Fin (e.1.1.1.obj x).index.card)
      (j : Fin (e.1.1.1.obj y).index.card) (hij : (e.1.1.1.map (homOfLE h)).index i = some j),
      IsIso ((e.1.1.1.map (homOfLE h)).map i j hij)) →
    IsCoCartesianEdge PrLTensor.proj.{u, u + 1} (Φ.app _ e))

/-- The category underlying a module over the sheaves on the base. -/
abbrev baseForget :
    (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
      SSet.{u + 2}) ⟶ CatInfty.{u + 1} :=
  (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure)).ι ≫
    commutativeModules.forget PrLTensor.proj.{u, u + 1} ≫ PrLTensor.inclusion ≫
      CatInftyTimes.product

/-- The modules of correspondences lie over their positions. -/
theorem moduleMap_proj :
    moduleMap hS Φ hΦ hpure ≫ baseProj hS Φ hΦ hpure = correspondencesProj S :=
  spanDiagramsOver.toModules_proj _ _ _ _ _ _ _

/-- The modules of correspondences have their values. -/
theorem moduleMap_forget : moduleMap hS Φ hΦ hpure ≫
    (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure)).ι ≫
      commutativeModules.forget PrLTensor.proj.{u, u + 1} = Φ :=
  spanDiagramsOver.toModules_forget _ _ _ _ _ _ _

/-- The modules of correspondences have the categories of their values. -/
theorem moduleMap_baseForget : moduleMap hS Φ hΦ hpure ≫ baseForget hS Φ hΦ hpure =
    Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product :=
  congrArg (· ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) (moduleMap_forget hS Φ hΦ hpure)

/-- The units on one point, as a vertex of correspondences. -/
abbrev unitsPoint : (correspondences S) _⦋0⦌ :=
  (spanDiagramsOver.units (isTerminalBasePoint hS) (isAdmissible_units hS)).app _ (NFin.pt 1)

/-- The units are the regular module. -/
theorem regularModule_eq :
    (regularModule PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure)).1 =
      (moduleMap hS Φ hΦ hpure).app _ (forwardVertex (unitTuple hS)) := by
  have h : (spanDiagramsOver.units (isTerminalBasePoint hS) (isAdmissible_units hS) ≫
      moduleMap hS Φ hΦ hpure) = regularAlgebra PrLTensor.proj.{u, u + 1} _ :=
    spanDiagramsOver.units_toModules _ _ _ _ _ _ _
  refine Eq.trans ?_ (ConcreteCategory.congr_hom (congr_app h (op ⦋0⦌)) (NFin.pt 1)).symm
  refine Subtype.ext (congrArg (regularAlgebraSimplex _ _) ?_)
  exact ((Equiv.symm_apply_eq _).2 (yonedaEquiv_const _).symm).symm

/-- An edge of modules over one point with invertible underlying functor is invertible. -/
theorem isInvertibleEdge_moduleMap_of_functor {a b : (correspondences S) _⦋0⦌} (e : Edge a b)
    (he : e.edge.1.2 = NFin.{u + 2}.σ 0 (NFin.pt 1))
    (hf : InfinityCat.IsEquivalence
      (CatInfty.functor (e.map (moduleMap hS Φ hΦ hpure ≫ baseForget hS Φ hΦ hpure))).hom) :
    (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) :
      SSet.{u + 2}).IsInvertibleEdge ((moduleMap hS Φ hΦ hpure).app _ e.edge) := by
  have : IsSymmetricMonoidal PrLTensor.proj.{u, u + 1} :=
    PrLTensor.isSymmetricMonoidal_proj hasUniversalBilinearMaps.{u, u + 1} hasUniversalObject.{u}
  have hv : PrLTensor.{u, u + 1}.IsInvertibleEdge (Φ.app _ e.edge) := by
    refine PrLTensor.isInvertibleEdge_of_isEquivalence_functor (e.map Φ) ?_
      (isEquivalence_functor_of_eq (moduleMap_baseForget hS Φ hΦ hpure) e hf)
    refine (congrArg NFin.{u + 2}.IsInvertibleEdge
      ((spanDiagramsOver.app_eq_chain hΦ e.edge).trans he)).mpr ?_
    exact (isInvertibleEdge_iff_edge _).1 (isInvertibleEdge_id (NFin.pt 1))
  have hm := (spanDiagramsOver.app_eq_chain (moduleMap_proj hS Φ hΦ hpure) e.edge).trans he
  have hf' : (commutativeModules.forget PrLTensor.proj.{u, u + 1}).app _
      ((moduleMap hS Φ hΦ hpure).app _ e.edge).1 = Φ.app _ e.edge :=
    app_eq_of_comp_eq (moduleMap_forget hS Φ hΦ hpure) e.edge
  exact isInvertibleEdge_of_forget_over (q := PrLTensor.proj.{u, u + 1})
    (A := baseAlgebra hS Φ hΦ hpure) (z := (moduleMap hS Φ hΦ hpure).app _ e.edge) hm
    ((congrArg PrLTensor.{u, u + 1}.IsInvertibleEdge hf').mpr hv)

/-- The chain from a value cell, read as an edge, to its source. -/
theorem edgeMk_toSource_eq (q : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E)
    {y y' : (diagonalBordisms.{u} E) _⦋0⦌}
    (h₁ : (diagonalBordisms.{u} E).δ 1 (morphismCell E q) = y)
    (h₀ : (diagonalBordisms.{u} E).δ 0 (morphismCell E q) = y') :
    (nerve.edgeMk (toSource (Edge.mk (morphismCell E q) h₁ h₀))).edge =
      closedChain E q (SimplexCategory.δ 1) := by
  subst h₁ h₀
  rfl

/-- The chain from a value cell, read as an edge, to its target. -/
theorem edgeMk_toTarget_eq (q : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E)
    {y y' : (diagonalBordisms.{u} E) _⦋0⦌}
    (h₁ : (diagonalBordisms.{u} E).δ 1 (morphismCell E q) = y)
    (h₀ : (diagonalBordisms.{u} E).δ 0 (morphismCell E q) = y') :
    (nerve.edgeMk (toTarget (Edge.mk (morphismCell E q) h₁ h₀))).edge =
      closedChain E q (SimplexCategory.δ 0) := by
  subst h₁ h₀
  rfl

/-- The stack of the middle of the chain of a closed morphism is the mapping stack. -/
theorem exists_isEquivalenceOver_middle
    (p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E)
    {c : (nerve (diagonalBordisms.{u} E).Elements) _⦋1⦌}
    (hc : c = closedChain E p (SimplexCategory.δ 0)) {P : PointedTuple (PerfectOver S)}
    (hP : P = ((chainMap hS f hX E).app _ c).1.1.1.obj SpanShape.span) (r : Fin P.index.card) :
    ∃ φ : Over.mk (mappingStackOver.proj (SSet.uliftFunctor.{u + 1, 0}.obj
        (TopCat.toSSet.obj (PBordStrGamma.morphismSpace p))) f) ⟶ (P.obj r).obj,
      IsEquivalenceOver (mappingStackOver (SSet.uliftFunctor.{u + 1, 0}.obj
          (TopCat.toSSet.obj (PBordStrGamma.morphismSpace p))) f).obj.hom
        (P.obj r).obj.left.obj.hom φ.left.hom.left := by
  have h : closedChain E p (SimplexCategory.δ 0) = edgeChain E (ULift.up p) := by
    have e : (SimplexCategory.δ 0 : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by decide
    rw [closedChain, e]
    rfl
  obtain rfl := hc.trans h
  subst hP
  exact exists_isEquivalenceOver_edgeChain_closed f hX hS p SpanShape.span ⟨rfl, rfl⟩ r

/-- Acting, read at a module equal to the regular one through the values of the modules. -/
theorem actsAs_of_eq {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
      SSet.{u + 2}) _⦋0⦌}
    {Γ : (InfinityCat.underlying (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A) :
      SSet.{u + 2}) ⟶ CatInfty.{u + 1}}
    (hΓ : Γ = PrLTensor.forgetModule A)
    {r m : (InfinityCat.underlying (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A) :
      SSet.{u + 2}) _⦋0⦌}
    (hr : regularModule PrLTensor.proj.{u, u + 1} A = r) {e : Edge m m}
    (h : PrLTensor.moduleCategory A (regularModule PrLTensor.proj.{u, u + 1} A) =
      (CatInfty.obj (Γ.app _ r)).obj) {i : Edge r m} (hi : IsInvertibleEdge i)
    {x y : (PrLTensor.moduleCategory A (regularModule PrLTensor.proj.{u, u + 1} A)) _⦋0⦌}
    (hv : SSet.VertexIso (CatInfty.obj (Γ.app _ m)).obj
      ((CatInfty.functor (e.map Γ)).hom.app _ ((CatInfty.functor (i.map Γ)).hom.app _
        ((eqToHom h).app _ x))) ((CatInfty.functor (i.map Γ)).hom.app _ ((eqToHom h).app _ y))) :
    PrLTensor.ActsAs A e x y := by
  subst hΓ hr
  exact ⟨i, hi, hv⟩

/-- Acting, read at the image of a vertex that is the regular module. -/
theorem actsAs_of_image {A :
    (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2}) PrLTensor.proj.{u, u + 1} :
      SSet.{u + 2}) _⦋0⦌}
    {Γ' : (commutativeModulesOver PrLTensor.proj.{u, u + 1} A : SSet.{u + 2}) ⟶ CatInfty.{u + 1}}
    (hΓ : (InfinityCat.underlying (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A)).ι ≫
        Γ' =
      PrLTensor.forgetModule A)
    {K : SSet.{u + 2}} {M : K ⟶ (commutativeModulesOver PrLTensor.proj.{u, u + 1} A : SSet.{u + 2})}
    {U : K _⦋0⦌}
    {hmem : M.app _ U ∈ (InfinityCat.underlying
      (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A)).obj (op ⦋0⦌)}
    {m : (InfinityCat.underlying (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A) :
      SSet.{u + 2}) _⦋0⦌}
    (hr : regularModule PrLTensor.proj.{u, u + 1} A = ⟨M.app _ U, hmem⟩) {e : Edge m m}
    (h : PrLTensor.moduleCategory A (regularModule PrLTensor.proj.{u, u + 1} A) =
      (CatInfty.obj ((M ≫ Γ').app _ U)).obj)
    {i : Edge (X := (InfinityCat.underlying (commutativeModulesOver.proj
      PrLTensor.proj.{u, u + 1} A) : SSet.{u + 2})) ⟨M.app _ U, hmem⟩ m} (hi : IsInvertibleEdge i)
    {x y : (PrLTensor.moduleCategory A (regularModule PrLTensor.proj.{u, u + 1} A)) _⦋0⦌}
    (hv : SSet.VertexIso (CatInfty.obj (((InfinityCat.underlying
        (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A)).ι ≫ Γ').app _ m)).obj
      ((CatInfty.functor (e.map ((InfinityCat.underlying
          (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A)).ι ≫ Γ'))).hom.app _
        ((CatInfty.functor (i.map ((InfinityCat.underlying
            (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A)).ι ≫ Γ'))).hom.app _
          ((eqToHom h).app _ x)))
      ((CatInfty.functor (i.map ((InfinityCat.underlying
          (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A)).ι ≫ Γ'))).hom.app _
        ((eqToHom h).app _ y))) :
    PrLTensor.ActsAs A e x y :=
  actsAs_of_eq hΓ hr h hi hv

/-- The value cell of a closed morphism, as an edge between its vertices. -/
abbrev closedEdge (p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E) :
    Edge ((diagonalBordisms.{u} E).δ 1 (morphismCell E p))
      ((diagonalBordisms.{u} E).δ 0 (morphismCell E p)) :=
  Edge.mk' (morphismCell E p)

/-- The value cell of the morphism of the unit, as an edge between the same vertices. -/
abbrev unitEdge {p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E}
    (hp : PBordStrGamma.IsClosedMorphism p) :
    Edge ((diagonalBordisms.{u} E).δ 1 (morphismCell E p))
      ((diagonalBordisms.{u} E).δ 0 (morphismCell E p)) :=
  Edge.mk (morphismCell E (unitMorphism E p)) (morphismCell_δ hp 1) (morphismCell_δ hp 0)

variable {p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E}
  (hp : PBordStrGamma.IsClosedMorphism p)

include hp in
/-- At the source of the value cell units pull back by an equivalence. -/
theorem isEquivalence_map_units_source :
    ∀ u : unitTuple hS ⟶ ((chainMap hS f hX E).app _ (Pair.vertexElement
        ((diagonalBordisms.{u} E).δ 1 (morphismCell E p)))).1.1.1.obj firstPoint,
      IsIso (toFinPtd.map u) → InfinityCat.IsEquivalence ((sheaves S).map u) :=
  isEquivalence_map_units_closedChain hS f hX hp _ (point 1) (Or.inl (Or.inl rfl))
    (edgeMk_toSource_eq p rfl rfl)
    (spanDiagramsOver.tgt_point
      ((nerve.edgeMk (toSource (closedEdge p))).map (chainMap hS f hX E))).symm

include hp in
/-- At the target of the value cell units pull back by an equivalence. -/
theorem isEquivalence_map_units_target :
    ∀ u : unitTuple hS ⟶ ((chainMap hS f hX E).app _ (Pair.vertexElement
        ((diagonalBordisms.{u} E).δ 0 (morphismCell E p)))).1.1.1.obj firstPoint,
      IsIso (toFinPtd.map u) → InfinityCat.IsEquivalence ((sheaves S).map u) :=
  isEquivalence_map_units_closedChain hS f hX hp _ (point 1) (Or.inl (Or.inl rfl))
    (edgeMk_toTarget_eq p rfl rfl)
    (spanDiagramsOver.tgt_point
      ((nerve.edgeMk (toTarget (closedEdge p))).map (chainMap hS f hX E))).symm

include hp in
/-- Between the value cell and its source units pull back by an equivalence. -/
theorem isEquivalence_map_units_toSource :
    ∀ u : unitTuple hS ⟶ ((chainMap hS f hX E).app _
        (nerve.edgeMk (toSource (closedEdge p))).edge).1.1.1.obj SpanShape.span,
      IsIso (toFinPtd.map u) → InfinityCat.IsEquivalence ((sheaves S).map u) :=
  isEquivalence_map_units_closedChain hS f hX hp (SimplexCategory.δ 1) SpanShape.span
    (Or.inl (Or.inr rfl)) (edgeMk_toSource_eq p rfl rfl) rfl

/-- Between the value cell of the morphism of the unit and its source units pull back by an
equivalence. -/
theorem isEquivalence_map_units_toSource_unit :
    ∀ u : unitTuple hS ⟶ ((chainMap hS f hX E).app _
        (nerve.edgeMk (toSource (unitEdge hp))).edge).1.1.1.obj SpanShape.span,
      IsIso (toFinPtd.map u) → InfinityCat.IsEquivalence ((sheaves S).map u) :=
  isEquivalence_map_units_closedChain hS f hX (isClosedMorphism_unitMorphism p)
    (SimplexCategory.δ 1) SpanShape.span (Or.inl (Or.inr rfl))
    (edgeMk_toSource_eq _ (morphismCell_δ hp 1) (morphismCell_δ hp 0)) rfl

/-- Between the value cell of the morphism of the unit and its target units pull back by an
equivalence. -/
theorem isEquivalence_map_units_toTarget_unit :
    ∀ u : unitTuple hS ⟶ ((chainMap hS f hX E).app _
        (nerve.edgeMk (toTarget (unitEdge hp))).edge).1.1.1.obj SpanShape.span,
      IsIso (toFinPtd.map u) → InfinityCat.IsEquivalence ((sheaves S).map u) :=
  isEquivalence_map_units_closedChain hS f hX (isClosedMorphism_unitMorphism p)
    (SimplexCategory.δ 0) SpanShape.span (Or.inr (isEmpty_unitMorphism p))
    (edgeMk_toTarget_eq _ (morphismCell_δ hp 1) (morphismCell_δ hp 0)) rfl

/-- The middle of the value cell of a closed morphism is the mapping stack out of it. -/
theorem exists_middle (p : PBordStrGamma.Morphism (1 + 1) (EuclideanSpace ℝ (Fin 2)) E) :
    let P := ((chainMap hS f hX E).app _
      (nerve.edgeMk (toTarget (closedEdge p))).edge).1.1.1.obj SpanShape.span
    P.index = FinPtd.of.{u + 2} 1 ∧ ∃ (r : Fin P.index.card)
      (φ : Over.mk (mappingStackOver.proj (SSet.uliftFunctor.{u + 1, 0}.obj
        (TopCat.toSSet.obj (PBordStrGamma.morphismSpace p))) f) ⟶ (P.obj r).obj),
      IsEquivalenceOver (mappingStackOver (SSet.uliftFunctor.{u + 1, 0}.obj
          (TopCat.toSSet.obj (PBordStrGamma.morphismSpace p))) f).obj.hom
        (P.obj r).obj.left.obj.hom φ.left.hom.left := by
  intro P
  have hPi : P.index = FinPtd.of.{u + 2} 1 :=
    spanDiagramsOver.index_obj_eq _ (a := NFin.{u + 2}.σ 0 (NFin.pt 1))
      ((spanDiagramsOver.chain_eq_firstVertex (chainMap hS f hX E)
        (chainCorrespondences_proj f hX hS E (sheaves S) (isAdmissible_chains hS f hX E)) _).trans
        ((congrArg ((diagonalBordisms.base.{u} E).app _)
          (firstVertex_toTarget (closedEdge p))).trans (base_morphismCell E p))) SpanShape.span
  obtain ⟨r₀⟩ : Nonempty (Fin P.index.card) :=
    hPi.symm ▸ (inferInstanceAs (Nonempty (Fin 1)))
  exact ⟨hPi, r₀, exists_isEquivalenceOver_middle hS f hX p (edgeMk_toTarget_eq p rfl rfl) rfl r₀⟩

/-- The underlying categories of modules, read through the values of the modules. -/
theorem forget_eq_forgetModule {A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 2})
      PrLTensor.proj.{u, u + 1} : SSet.{u + 2}) _⦋0⦌} :
    (InfinityCat.underlying (commutativeModulesOver.proj PrLTensor.proj.{u, u + 1} A)).ι ≫
      (commutativeModulesOver PrLTensor.proj.{u, u + 1} A).ι ≫
        commutativeModules.forget PrLTensor.proj.{u, u + 1} ≫ PrLTensor.inclusion ≫
          CatInftyTimes.product = PrLTensor.forgetModule A :=
  rfl

/-- The units, as a module over themselves. -/
theorem regularModule_eq_mk :
    regularModule PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) =
      ⟨_, spanDiagramsOver.units_mem_underlying (isTerminalBasePoint hS) (isAdmissible_units hS)
        (moduleMap_proj hS Φ hΦ hpure)⟩ :=
  Subtype.ext (regularModule_eq hS Φ hΦ hpure)

/-- The category of the algebra of the units is that of the module of the units. -/
theorem moduleCategory_units :
    PrLTensor.moduleCategory (baseAlgebra hS Φ hΦ hpure)
      (regularModule PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure)) =
        (CatInfty.obj ((moduleMap hS Φ hΦ hpure ≫ baseForget hS Φ hΦ hpure).app _
          (unitsPoint hS))).obj :=
  congrArg (PrLTensor.moduleCategory _) (regularModule_eq_mk hS Φ hΦ hpure)

variable (htr : commutativeModules.HasTransports PrLTensor.proj.{u, u + 1})
  {Φ₀ : correspondences S ⟶ CatInfty.{u + 1}}
  (hΦ₀ : NatEquiv (firstVertex (correspondences S) ≫ Φ₀)
    (diagram (spanDiagramsOver.sectionsFunctor (sheaves S) PointedTuple.toFinPtd)
      fun _ => spanDiagrams.quasicategory_sectionsFunctor quasicategory_sheaves _))
  (hΦF : AreNaturallyEquivalent (Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product) Φ₀)
  {c₀ : catElements (PrLTensor.algebraDiagram (baseAlgebra hS Φ hΦ hpure)) ⟶
    (QCTensor S : SSet.{u + 1})}
  (hc₀ : IsClassifyingEquivalence (PrLTensor.algebraDiagram (baseAlgebra hS Φ hΦ hpure))
    (qcProj S) c₀)
  (hfwd : ∀ Y : PerfectOver S,
    ∃ c : catElements (PrLTensor.algebraDiagram (forwardAlgebra Φ hΦ hpure Y)) ⟶
        (QCTensor (stackOf Y) : SSet.{u + 1}),
      IsClassifyingEquivalence (PrLTensor.algebraDiagram (forwardAlgebra Φ hΦ hpure Y))
          (qcProj (stackOf Y)) c ∧
        AreNaturallyEquivalentOver (qcProj (stackOf Y))
          (PrLTensor.algebraFunctor (forwardEdge hS Φ hΦ hpure Y) ≫
            PrLTensor.regularComparison (forwardAlgebra Φ hΦ hpure Y) c)
          (PrLTensor.regularComparison (baseAlgebra hS Φ hΦ hpure) c₀ ≫
            qcPullback (Y.obj.hom : stackOf Y ⟶ S)))
  {H : diagonalBordisms.{u} E ⟶
    (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) : SSet.{u + 2})}
  {η : nerve (diagonalBordisms.{u} E).Elements ⊗ Δ[1] ⟶
    (commutativeModulesOver PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure) : SSet.{u + 2})}
  (η₀ : ι₀ ≫ η = firstVertex _ ≫ H)
  (η₁ : ι₁ ≫ η = chainMap hS f hX E ≫ moduleMap hS Φ hΦ hpure)
  (hη : IsInvertibleTransformation η)
  (hH : H ≫ baseProj hS Φ hΦ hpure = diagonalBordisms.base.{u} E)
  (hηq : η ≫ baseProj hS Φ hΦ hpure = fst _ _ ≫ firstVertex _ ≫ diagonalBordisms.base.{u} E)

include hΦ₀ hΦF hc₀ hfwd in
/-- Comparisons that make correspondences pull-push, with a unit and the pushforward of the
structure sheaf of a stack read through them. -/
theorem exists_pushPull_unitsPair {Γ : correspondences S ⟶ CatInfty.{u + 1}}
    (hΓ : Γ = Φ ≫ PrLTensor.inclusion ≫ CatInftyTimes.product)
    (hy : PrLTensor.moduleCategory (baseAlgebra hS Φ hΦ hpure)
        (regularModule PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure)) =
          (CatInfty.obj (Γ.app _ (unitsPoint hS))).obj)
    {M : Prestack k} (g : M ⟶ S) {P : PointedTuple (PerfectOver S)}
    (hP : P.index = FinPtd.of.{u + 2} 1) (r : Fin P.index.card)
    (φ : Over.mk g ⟶ (P.obj r).obj)
    (hφ : IsEquivalenceOver M.obj.hom (P.obj r).obj.left.obj.hom φ.left.hom.left)
    (u' : unitTuple hS ⟶ P) (hu' : IsIso (toFinPtd.map u')) :
    ∃ ν : ∀ x, (CatInfty.obj (Γ.app _ x)).obj ⟶ (sheaves S).obj (x.1.1.1.obj firstPoint),
      (∀ x, InfinityCat.IsEquivalence (ν x)) ∧
      (∀ {x y : (correspondences S) _⦋0⦌} (e : Edge x y)
        {G : (sheaves S).obj (e.edge.1.1.1.obj SpanShape.span) ⟶
          (sheaves S).obj (e.edge.1.1.1.obj (point 1))}
        {ε : (sheaves S).obj (e.edge.1.1.1.obj SpanShape.span) ⊗ Δ[1] ⟶
          (sheaves S).obj (e.edge.1.1.1.obj SpanShape.span)},
        ι₀ ≫ ε = G ≫ (sheaves S).map (e.edge.1.1.1.map (homOfLE point_one_le_span)) →
        ι₁ ≫ ε = 𝟙 _ →
        (∀ d, IsTerminalArrow ((sheaves S).map (e.edge.1.1.1.map (homOfLE point_one_le_span)))
          (G.app _ d) (homotopyTrace ε d)) →
        AreNaturallyEquivalent ((CatInfty.functor (e.map Γ)).hom ≫ ν y)
          (ν x ≫ (sheaves S).map (eqToHom (spanDiagramsOver.src_firstPoint e) ≫
            e.edge.1.1.1.map (homOfLE firstPoint_le_span)) ≫ G ≫
              (sheaves S).map (eqToHom (spanDiagramsOver.tgt_point e)))) ∧
      ∃ (x y : (PrLTensor.moduleCategory (baseAlgebra hS Φ hΦ hpure)
          (regularModule PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure))) _⦋0⦌)
        (s : (QC S : SSet.{u + 1}) _⦋0⦌),
        IsUnitVertex (qcProj S)
            ((PrLTensor.regularComparison (baseAlgebra hS Φ hΦ hpure) c₀).app _ x) ∧
          IsUnitAdjointValue (qcPullback g) (qcPullback_proj g) s ∧
          SSet.VertexIso (QCTensor S : SSet.{u + 1})
            ((PrLTensor.regularComparison (baseAlgebra hS Φ hΦ hpure) c₀).app _ y) s.1 ∧
          RepresentsImage ((sheaves S).map u')
            ((ν (unitsPoint hS)).app _ ((eqToHom hy).app _ x))
            ((ν (unitsPoint hS)).app _ ((eqToHom hy).app _ y)) := by
  subst hΓ
  have : Quasicategory CatInfty.{u + 1} := Straightening.quasicategory_catInfty
  obtain ⟨ν, hν, hval⟩ := spanDiagramsOver.exists_spanFunctor_pushPull quasicategory_sheaves
    (natEquiv_trans (natEquiv_comp_left (firstVertex (correspondences S))
      (areNaturallyEquivalent_iff_natEquiv.1 hΦF)) hΦ₀)
  exact ⟨ν, hν, hval, exists_unitsPair hS Φ hΦ hpure hc₀ hfwd ν hν hval g hP r φ hφ u' hu'⟩

include htr hΦ₀ hΦF hc₀ hfwd η₀ η₁ hη hH hηq hp in
/-- **The value of the descended map at a closed surface is tensoring with the pushforward of
the structure sheaf of the mapping stack**, if it is conjugated so that the value at the morphism
of the unit becomes the identity. -/
theorem exists_actsAs_closed
    {m x' y' : (InfinityCat.underlying (baseProj hS Φ hΦ hpure) : SSet.{u + 2}) _⦋0⦌}
    {e : Edge m m} {a a₀ : Edge x' y'} {l : Edge x' m} {r : Edge y' m}
    (hl : (InfinityCat.underlying (baseProj hS Φ hΦ hpure) : SSet.{u + 2}).IsInvertibleEdge l.edge)
    (hae : homMk a.toTruncated ≫ homMk r.toTruncated = homMk l.toTruncated ≫ homMk e.toTruncated)
    (ha₀r : homMk a₀.toTruncated ≫ homMk r.toTruncated = homMk l.toTruncated)
    (ha : a.edge.1 = H.app _ (morphismCell E p))
    (ha₀ : a₀.edge.1 = H.app _ (morphismCell E (unitMorphism E p))) :
    ∃ s : (QC S : SSet.{u + 1}) _⦋0⦌,
      IsUnitAdjointValue (qcPullback (mappingStackOver.proj (SSet.uliftFunctor.{u + 1, 0}.obj
        (TopCat.toSSet.obj (PBordStrGamma.morphismSpace p))) f)) (qcPullback_proj _) s ∧
      ∃ x y : (PrLTensor.moduleCategory (baseAlgebra hS Φ hΦ hpure)
          (regularModule PrLTensor.proj.{u, u + 1} (baseAlgebra hS Φ hΦ hpure))) _⦋0⦌,
        IsUnitVertex (qcProj S)
            ((PrLTensor.regularComparison (baseAlgebra hS Φ hΦ hpure) c₀).app _ x) ∧
          PrLTensor.ActsAs (baseAlgebra hS Φ hΦ hpure) e x y ∧
          SSet.VertexIso (QCTensor S : SSet.{u + 1})
            ((PrLTensor.regularComparison (baseAlgebra hS Φ hΦ hpure) c₀).app _ y) s.1 := by
  have hin : InnerFibration (baseProj hS Φ hΦ hpure) :=
    (isSymmetricMonoidal_baseProj hS Φ hΦ hpure htr).isCoCartesianFibration.1
  obtain ⟨hPi, r₀, φ, hφ⟩ := exists_middle hS f hX p
  obtain ⟨u', hu'⟩ := PointedTuple.exists_hom_units (isTerminalBasePoint hS) hPi
  obtain ⟨ν, hν, hval, x, y, s, hx, hs, hys, hrep⟩ :=
    exists_pushPull_unitsPair hS Φ hΦ hpure hΦ₀ hΦF hc₀ hfwd
      (moduleMap_baseForget hS Φ hΦ hpure) (moduleCategory_units hS Φ hΦ hpure) _ hPi r₀ φ hφ u' hu'
  obtain ⟨i, hi, hv⟩ := @spanDiagramsOver.exists_conjugate_pushPull _ _ _ (isTerminalBasePoint hS) _
    quasicategory_sheaves isAdmissible_forward
    (fun b => exists_rightAdjoint_sheaves_map b) _ _ (baseForget hS Φ hΦ hpure)
    (moduleMap hS Φ hΦ hpure) ν hν hval (diagonalBordisms.{u} E) _ (chainMap hS f hX E)
    (chainCorrespondences_proj f hX hS E (sheaves S) (isAdmissible_chains hS f hX E))
    H η η₀ η₁ hη (isInvertibleEdge_chainMap hS Φ hΦ hpure hΦ₀ hΦF f hX E) (isAdmissible_units hS)
    (moduleMap_proj hS Φ hΦ hpure)
    (fun {a b} e => isInvertibleEdge_moduleMap_of_functor hS Φ hΦ hpure e)
    hH hηq hin _ _ _ _ _ _ _ _ hl hae ha₀r _ _ (closedEdge p) (unitEdge hp) ha ha₀
    (isEquivalence_map_units_source hS f hX hp) (isEquivalence_map_units_target hS f hX hp)
    (isEquivalence_map_units_toSource hS f hX hp)
    (isEquivalence_map_units_toSource_unit hS f hX hp)
    (isEquivalence_map_units_toTarget_unit hS f hX hp)
    u' hu' _ _ hrep _ _ ⟨Iso.refl _⟩ ⟨Iso.refl _⟩
  have hA : PrLTensor.ActsAs (baseAlgebra hS Φ hΦ hpure) e x y :=
    actsAs_of_image (Γ' := baseForget hS Φ hΦ hpure) (M := moduleMap hS Φ hΦ hpure)
        (U := unitsPoint hS) forget_eq_forgetModule
        (regularModule_eq_mk hS Φ hΦ hpure)
        (moduleCategory_units hS Φ hΦ hpure) hi hv
  exact ⟨s, hs, x, y, hx, hA, hys⟩

end FieldTheoryResults.SurfaceTFT
