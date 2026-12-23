/-
Closed values of the theories of two equivalent categories.
-/
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant
import Canon.Bridge.Proofs.CGP.State.Value.ExistsModel
import Canon.DefectTQFT.Proofs.RT.Recolour.Invariant
import Canon.DefectTQFT.Proofs.RT.Recolour.Pullback
import Canon.DefectTQFT.Proofs.RT.Surgery.Transport
import Canon.DefectTQFT.Proofs.RT.Uniqueness.Theory
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.SelfFigureModel

/-!
# Closed values of the theories of two equivalent categories

Let `F : C ⥤ C'` be a braided linear equivalence that preserves twists.  A closed cobordism
coloured by the triples of `F` has an image in either category, and the Reshetikhin–Turaev
theories of the two give them one number.

## Main results

* `DefectTQFT.RT.closedValue_fst_snd`: the theories pulled back to the triples of `F` agree on
  closed cobordisms.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set
open scoped Manifold ContDiff
open LatticeConjectures.Skein (IsStrictOnObjects mapGraph mapFigure)

noncomputable section

universe w v u v' u'

namespace DefectTQFT.RT.Recolour

section Graphs

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]
  {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [RightRigidCategory C] {G : B ⥤ C}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M'] {o' : Manifold.Orientation I' M'}

/-- Carrying colours along commutes with diffeomorphisms. -/
theorem mapGraph_mapDiffeomorph (hG : IsStrictOnObjects G) (T : InManifold B o)
    (f : M ≃ₘ^∞⟮I, I'⟯ M') (hf : o.Preserves o' f) :
    mapGraph hG (T.mapDiffeomorph f hf) = (mapGraph hG T).mapDiffeomorph f hf := by
  refine InManifold.ext_figure ((LatticeConjectures.Skein.figure_mapGraph hG _).trans ?_)
  have h := LatticeConjectures.Skein.figure_mapGraph hG T
  obtain ⟨h₁, h₂⟩ := InManifold.carries_iff.1 (InManifold.carries_mapDiffeomorph T f hf)
  obtain ⟨h₁', h₂'⟩ :=
    InManifold.carries_iff.1 (InManifold.carries_mapDiffeomorph (mapGraph hG T) f hf)
  refine Prod.ext ?_ ?_
  · refine Eq.trans ?_ (h₁'.trans (congrArg _ (congrArg Prod.fst h))).symm
    show (fun z => _) '' (T.mapDiffeomorph f hf).strands = _
    rw [h₁]
    simp only [mapFigure, InManifold.figure, image_image]
  · refine Eq.trans ?_ (h₂'.trans (congrArg _ (congrArg Prod.snd h))).symm
    show (fun w => _) '' (T.mapDiffeomorph f hf).coupons = _
    rw [h₂]
    simp only [mapFigure, InManifold.figure, image_image]

end Graphs

end DefectTQFT.RT.Recolour

namespace DefectTQFT.RT

open Recolour

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]
  {C' : Type u'} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [BraidedCategory C'] [RigidCategory C'] {F : C ⥤ C'} [F.Braided] [F.Additive] [F.Linear k]
  [F.IsEquivalence] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 C' ≅ 𝟭 C'} {D : k}

/-- **The pulled back theories agree on closed cobordisms.** -/
theorem closedValue_fst_snd (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (h : TensorCat.PreservesTwist F θ θ')
    (Z : RTTheory k θ D) (Z' : RTTheory k θ' D)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (IsoGraph F))
      DecoratedSurface.empty) :
    (pullε (G := IsoGraph.fst) Z.unit).hom ≫
        pullMap (IsoGraph.isRecolouring_fst θ).toIsStrictOnObjects Z.map X ≫
          (pullε (G := IsoGraph.fst) Z.unit).inv =
      (pullε (G := IsoGraph.snd) Z'.unit).hom ≫
        pullMap (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects Z'.map X ≫
          (pullε (G := IsoGraph.snd) Z'.unit).inv := by
  let R₁ := (IsoGraph.isRecolouring_fst (F := F) θ).toIsStrictOnObjects
  let R₂ := (IsoGraph.isRecolouring_snd (F := F) h).toIsStrictOnObjects
  refine closed_eq_of_connected (isGraphFunctor R₁ Z.isGraphTQFT.1)
    (isGraphFunctor R₂ Z'.isGraphTQFT.1) (fun X hX => ?_) ?_ X
  · have : Nonempty X.toBordismB.carrier := hX.toNonempty
    obtain ⟨T, hT⟩ := X.exists_hasClosedGraph
    have e₁ := map_cobordism R₁ Z.map X (marks_empty _) (marks_empty _)
    have e₂ := map_cobordism R₂ Z'.map X (marks_empty _) (marks_empty _)
    obtain ⟨T₁, hT₁, -, hval₁⟩ :=
      SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT (cobordism R₁ X (marks_empty _) (marks_empty _)) hX
    obtain ⟨T₂, hT₂, -, hval₂⟩ :=
      SkeinStructure.IsGraphTQFT.closed_weightless Z'.isGraphTQFT (cobordism R₂ X (marks_empty _) (marks_empty _)) hX
    obtain rfl : T₁ = mapGraph R₁ T :=
      InManifold.ext_figure (Eq.trans hT₁ (hasClosedGraph R₁ hT).symm)
    obtain rfl : T₂ = mapGraph R₂ T :=
      InManifold.ext_figure (Eq.trans hT₂ (hasClosedGraph R₂ hT).symm)
    let U : TopologicalSpace.Opens X.toBordismB.carrier := ⊤
    obtain ⟨N, hN, f₀, hf₀⟩ := BordismB.exists_partModel X.toBordismB U isClosed_univ
      (connectedSpace_iff_univ.1 hX)
    have : Nonempty U := ⟨⟨Classical.arbitrary _, trivial⟩⟩
    let d : U ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ X.toBordismB.carrier :=
      IsLocalDiffeomorph.diffeomorphOfBijective (Manifold.isLocalDiffeomorph_subtype_val U)
        ⟨Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
    have hd : (X.toBordismB.orientation.restrictOpens U).Preserves X.toBordismB.orientation d :=
      X.toBordismB.orientation.restrictOpens_preserves U
    let f := d.symm.trans f₀
    have hf : X.toBordismB.orientation.Preserves N.orientation f := fun x =>
      (hf₀ (d.symm x)).comp (hd.diffeomorph_symm x) (f₀.mdifferentiable (by simp) _)
        (d.symm.mdifferentiable (by simp) _)
    obtain ⟨z, hz₁, hz₂⟩ := exists_isGraphInvariant_fst_snd hθ hD h (T.mapDiffeomorph f hf)
    rw [mapGraph_mapDiffeomorph, isGraphInvariant_mapDiffeomorph_iff] at hz₁ hz₂
    have v₁ := hval₁ z hz₁
    have v₂ := hval₂ z hz₂
    have hfac : ReshetikhinTuraev.anomalyFactor k θ' D X.weight =
        ReshetikhinTuraev.anomalyFactor k θ D X.weight := by
      rw [ReshetikhinTuraev.anomalyFactor, ReshetikhinTuraev.anomalyFactor,
        TensorCat.gaussSum_map k F h]
    have h₁ : (pullε (G := IsoGraph.fst) Z.unit).hom ≫ pullMap R₁ Z.map X ≫
        (pullε (G := IsoGraph.fst) Z.unit).inv =
        (ReshetikhinTuraev.anomalyFactor k θ D X.weight * z) • 𝟙 _ := by
      refine Eq.trans ?_ ((congrArg (fun f => Z.unit.hom ≫ f ≫ Z.unit.inv) e₁).symm.trans v₁)
      simp [pullε]
      exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm
    have h₂ : (pullε (G := IsoGraph.snd) Z'.unit).hom ≫ pullMap R₂ Z'.map X ≫
        (pullε (G := IsoGraph.snd) Z'.unit).inv =
        (ReshetikhinTuraev.anomalyFactor k θ' D X.weight * z) • 𝟙 _ := by
      refine Eq.trans ?_ ((congrArg (fun f => Z'.unit.hom ≫ f ≫ Z'.unit.inv) e₂).symm.trans v₂)
      simp [pullε]
      exact ((Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))).symm
    rw [h₁, h₂, hfac]
  · obtain ⟨Y, hY, hY0⟩ := exists_connected_map_ne_zero hθ hD Z
    obtain ⟨W, hW⟩ := exists_lift R₁ (fun c => ⟨IsoGraph.of F c, rfl⟩)
      (S := DecoratedSurface.empty) (T := DecoratedSurface.empty) (marks_empty _) (marks_empty _)
      rfl rfl Y
    obtain ⟨ψ, -⟩ := id hW
    refine ⟨W, ψ.symm.surjective.connectedSpace ψ.symm.continuous, fun h0 => hY0 ?_⟩
    have e := map_cobordism R₁ Z.map W (marks_empty _) (marks_empty _)
    replace e := (Z.isGraphTQFT.1.map_congr _ _ hW).symm.trans e
    refine Eq.trans ((congrArg (fun f => Z.unit.hom ≫ f ≫ Z.unit.inv) e).trans ?_) h0
    simp [pullε]
    exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))

end DefectTQFT.RT

end
