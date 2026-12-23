import Canon.Lemmas.DerivedGeometry.EtaleLift.ZeroModuleProjection
import Canon.Lemmas.FurtherTheory.RelativeTensor.ZeroFactor
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.Stable.IndOfRightExact

/-!
# Zero modules have contractible spaces

The module of a pair `(B, M)` is zero exactly when the space of `M` is contractible.  The map from
`(B, M)` to `(B, 0)` restricts the maps out of a pair to its algebra, so it is invertible when the
space of `M` is contractible.

## Main results

* `DerivedGeometry.animatedModules.isZero_iff_takesToPoint`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  SSet InfinityCat

noncomputable section

namespace DerivedGeometry.animatedModules

open Cotangent InfinityCat.HomInitial

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {k : Type u} [CommRing k]

/-- The value at an index of the component of a restriction homotopy at a functor. -/
theorem restrictHomotopy_evalAt
    (h : opIndex (PolynomialModuleCat k) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ opIndex (PolynomialModuleCat k))
    (F : ((ihom (opIndex (PolynomialModuleCat k))).obj SSet.infinityCategoryOfSpaces.{u}) _⦋0⦌)
    (v : (opIndex (PolynomialModuleCat k)) _⦋0⦌) :
    lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const F) ≫ restrictHomotopy h ≫ evalAt _ v =
      (lift (SSet.const v) (𝟙 _) ≫ h) ≫ homOfVertex F := by
  rw [restrictHomotopy, curry_comp_evalAt, homOfVertex_eq_lift_ev]
  have e₁ : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const F) ≫ lift (SSet.const v) (𝟙 _) ≫
      (α_ _ _ _).inv = lift (lift (SSet.const v) (𝟙 _)) (SSet.const F) :=
    CartesianMonoidalCategory.hom_ext _ _ (CartesianMonoidalCategory.hom_ext _ _
      (by simp) (by simp)) (by simp)
  rw [reassoc_of% e₁, lift_whiskerRight_assoc, ← Category.assoc _ (lift _ _), comp_lift,
    Category.comp_id, SSet.comp_const]

/-- The edge from a module over an algebra to the zero module whose value at a pair `P` is the
restriction to the algebra of `P`. -/
theorem exists_edge_zeroObject {B : (animatedAlgebras k) _⦋0⦌} (X : (modulesOver B) _⦋0⦌) :
    ∃ e : SSet.Edge X (zeroObject B), ∀ P : PolynomialModuleCat k,
      (evalAt SSet.infinityCategoryOfSpaces.{u} (opVertex P)).app _
          ((modulesOverInclusion B).app _ e.edge) =
        (SSet.homOfVertex X.1.1).app _ (opEdge (PolynomialModuleCat.ofZero P)) := by
  let h := unitHomotopy k
  obtain ⟨H, hH⟩ := exists_fibre_homotopy h homotopies_zeroModule.1
    (fun i => by fin_cases i <;> [exact Or.inl (unitHomotopy_zero k);
      exact Or.inr (unitHomotopy_one k)]) B
  have hend : ∀ i, endMap i _ ≫ Δ[1] ◁ modulesOverInclusion B ≫ restrictHomotopy h =
      modulesOverInclusion B ≫ endMap i _ ≫ restrictHomotopy h := fun _ => rfl
  have e₀ : endMap 0 _ ≫ H = 𝟙 _ := by
    rw [← cancel_mono (modulesOverInclusion B), Category.assoc, hH, hend,
      endMap_restrictHomotopy, unitHomotopy_zero, pre_id, NatTrans.id_app, Category.comp_id,
      Category.id_comp]
  have e₁ : endMap 1 _ ≫ H = SSet.const (zeroObject B) := by
    rw [← cancel_mono (modulesOverInclusion B), Category.assoc, hH, hend,
      endMap_restrictHomotopy, unitHomotopy_one, modulesOverInclusion_algebraPart,
      SSet.const_comp]
  let g : (Δ[1] : SSet.{u + 1}) ⟶ modulesOver B := lift (𝟙 _) (SSet.const X) ≫ H
  have hg : ∀ i : Fin 2, g.app _ (stdSimplex.obj₀Equiv.symm i) = (endMap i _ ≫ H).app _ X :=
    fun i => by
      rw [NatTrans.comp_app_apply, NatTrans.comp_app_apply]
      exact congrArg (H.app _) (Prod.ext
        (InfinityCat.const_app_vertex (stdSimplex.obj₀Equiv.symm i) X).symm
        (InfinityCat.const_app_vertex X (stdSimplex.obj₀Equiv.symm i)))
  have hδ : ∀ i : Fin 2, (modulesOver B).δ i (yonedaEquiv g) =
      g.app _ (stdSimplex.obj₀Equiv.symm i.rev) := fun i =>
    (NatTrans.naturality_apply g (SimplexCategory.δ i).op _).symm.trans
      (congrArg (g.app _) (SSet.stdSimplex.ext _ _ fun j => by
        obtain rfl := Subsingleton.elim (α := Fin 1) j 0
        fin_cases i <;> rfl))
  refine ⟨SSet.Edge.mk (yonedaEquiv g) ?_ ?_, fun P => ?_⟩
  · exact ((hδ 1).trans (hg 0)).trans
      (congrArg (fun f : (modulesOver B : SSet.{u + 1}) ⟶ _ => f.app _ X) e₀)
  · exact (((hδ 0).trans (hg 1)).trans
      (congrArg (fun f : (modulesOver B : SSet.{u + 1}) ⟶ _ => f.app _ X) e₁)).trans
        (InfinityCat.const_app_vertex _ _)
  · have e₂ : g ≫ modulesOverInclusion B ≫ evalAt _ (opVertex P) =
        (lift (SSet.const (opVertex P)) (𝟙 _) ≫ h) ≫ homOfVertex X.1.1 := by
      rw [← restrictHomotopy_evalAt]
      change (lift (𝟙 _) (SSet.const X) ≫ H) ≫ _ = _
      rw [Category.assoc, reassoc_of% hH, lift_whiskerLeft_assoc, SSet.const_comp]
      rfl
    have e₃ : yonedaEquiv (lift (SSet.const (opVertex P)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ h) =
        opEdge (PolynomialModuleCat.ofZero P) := by
      rw [SSet.yonedaEquiv_comp]
      let x : AsSmall.{u + 1} (PolynomialModuleCat k)ᵒᵖ := (AsSmall.up).obj (op P)
      have e₄ : yonedaEquiv (lift (SSet.const (opVertex P)) (𝟙 (Δ[1] : SSet.{u + 1}))) =
          (ComposableArrows.mk₁ (𝟙 x), SSet.stdSimplex.edge 1 0 1 (by decide)) :=
        Prod.ext (ComposableArrows.ext₁ rfl rfl
            ((Category.id_comp _).trans (Category.comp_id _)).symm)
          (SSet.stdSimplex.ext _ _ fun j => by fin_cases j <;> rfl)
      rw [e₄]
      refine (chainHomotopy_app_edge _ _ _ _ _).trans (ComposableArrows.ext₁ rfl rfl ?_)
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact (congrArg (((unitChain k).map (homOfLE _)).app x ≫ ·)
        (((unitChain k).obj 1).map_id x)).trans ((Category.comp_id _).trans rfl)
    exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv e₂).trans
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg ((homOfVertex X.1.1).app _) e₃)))

/-- The module of a pair is zero exactly when its space is contractible. -/
theorem isZero_iff_takesToPoint (X : (animatedModules k) _⦋0⦌) :
    IsZero X ↔ TakesToPoint (SSet.homOfVertex X.1) (⟨⟨0⟩, 1⟩ : PolynomialModuleCat k) := by
  refine ⟨fun hX => hX.takesToPoint, fun hX => ?_⟩
  let B := (animatedModules.toAlgebra k).app _ X
  have := quasicategory_modulesOver B
  have := quasicategory_animatedAlgebras k
  obtain ⟨e, he⟩ := exists_edge_zeroObject (overSelf X)
  have hz := isZeroVertex_zeroObject B
  have hi : InfinityCat.IsInvertibleEdge (Edge.mk' e.edge.1) := by
    obtain ⟨I⟩ := isInvertibleEdge_of_components (Edge.mk' e.edge.1.1) fun v => by
      obtain ⟨a, rfl⟩ : ∃ a : AsSmall.{u + 1} (PolynomialModuleCat k)ᵒᵖ,
          ComposableArrows.mk₀ a = v :=
        ⟨(v : ComposableArrows _ 0).obj 0, ComposableArrows.ext₀ rfl⟩
      obtain ⟨⟨P⟩⟩ := a
      exact (he P).symm ▸ isInvertibleEdge_app_opEdge_ofZero hX P
    exact isInvertibleEdge_fullSubcomplex _ (isInvertibleEdge_of_edge_eq
      (f := Edge.mk' e.edge.1.1) rfl ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩)
  have := innerFibration_toAlgebra (k := k)
  obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre e (isCoCartesianEdge_of_invStruct
    (animatedModules.toAlgebra k) hi.nonempty_invStruct)
  have hi' : InfinityCat.IsInvertibleEdge e := ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  exact ⟨FurtherTheory.isHomInitial_of_isInvertibleEdge hi' hz.1,
    (isStronglyFinal_iff_isHomTerminal _).1
      (((isStronglyFinal_iff_isHomTerminal _).2 hz.2).of_edge_to hi')⟩

end DerivedGeometry.animatedModules

end
