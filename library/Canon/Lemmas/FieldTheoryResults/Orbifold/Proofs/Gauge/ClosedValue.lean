/-
Closed values of a graph with automorphisms of the colours of its ribbons.
-/
import Canon.DefectTQFT.Proofs.RT.Recolour.Closed
import Canon.DefectTQFT.Proofs.RT.AnyUniverse.Theory

/-!
# Closed values under automorphisms of the colours

A graph coloured by the triples `(X, Y, X ≅ Y)` of a category has two images in it.  The two
differ by automorphisms of the colours of the ribbons, and every theory of the category gives
them one number.  The category may live in any universe.

## Main results

* `FieldTheoryResults.Orbifold.Gauge.exists_isGraphInvariant_fst_snd`: one invariant of the two images.
* `FieldTheoryResults.Orbifold.Gauge.closedValue_fst_eq_snd`: one closed value.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.RT DefectTQFT.RT.Recolour
open LatticeConjectures.Skein (mapGraph mapDiagram)

noncomputable section

universe v u w

namespace FieldTheoryResults.Orbifold.Gauge

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]

omit [Preadditive C] [RigidCategory C] in
/-- The identity functor keeps every twist. -/
theorem preservesTwist_id (θ : 𝟭 C ≅ 𝟭 C) : TensorCat.PreservesTwist (𝟭 C) θ θ :=
  fun _ => rfl

/-- The first projection is strict on objects. -/
abbrev leftStrict (θ : 𝟭 C ≅ 𝟭 C) :=
  (IsoGraph.isRecolouring_fst (F := 𝟭 C) θ).toIsStrictOnObjects

/-- The second projection is strict on objects. -/
abbrev rightStrict (θ : 𝟭 C ≅ 𝟭 C) :=
  (IsoGraph.isRecolouring_snd (F := 𝟭 C) (preservesTwist_id θ)).toIsStrictOnObjects

variable [IsAlgClosed k] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The two images of a graph have one invariant**: one presentation gives both. -/
theorem exists_isGraphInvariant_fst_snd {M : Type w} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    [CompactSpace M] [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (T : InManifold (IsoGraph (𝟭 C)) o) :
    ∃ z, ReshetikhinTuraev.IsGraphInvariant k θ D (mapGraph (leftStrict θ) T) 0 z ∧
      ReshetikhinTuraev.IsGraphInvariant k θ D (mapGraph (rightStrict θ) T) 0 z := by
  classical
  have := hθ.1.1
  obtain ⟨hfin, -⟩ := hθ.2
  let _ := Fintype.ofFinite (TensorCat.SimpleClass C)
  obtain ⟨m, L, Tb, φ, Λ, κ, hΛ⟩ := CGP.exists_isSurgeryPresentation T
  choose Λ' hΛ' using fun col : Fin m → TensorCat.SimpleClass C =>
    Λ.exists_isRecolouring_of_annular κ hΛ.2.1 (fun j => (hΛ.2.2.1 j).1) fun j =>
      IsoGraph.of (𝟭 C) (col j).out
  choose G hG using fun col => (Λ' col).exists_isPresentedBy_expression
  let R₁ := IsoGraph.isRecolouring_fst (F := 𝟭 C) θ
  let R₂ := IsoGraph.isRecolouring_snd (F := 𝟭 C) (preservesTwist_id θ)
  let f : (Fin m → TensorCat.SimpleClass C) → k := fun col =>
    TensorCat.endScalar k (IsoGraph.fst.map (RibbonDiagramB.eval (IsoGraph.twist θ) (G col)) :
      𝟙_ C ⟶ 𝟙_ C)
  have hu : Function.Bijective (algebraMap k (End (𝟙_ C))) := TensorCat.IsTensor.unit_end
  have hval : ∀ col, RibbonDiagramB.eval θ (mapDiagram R₁ (G col)) = f col • 𝟙 (𝟙_ C) := by
    intro col
    refine Eq.trans ?_ (TensorCat.endScalar_smul_id_eq hu _).symm
    refine (LatticeConjectures.Skein.eval_mapDiagram R₁ (G col)).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  have hval' : ∀ col, RibbonDiagramB.eval θ (mapDiagram R₂ (G col)) = f col • 𝟙 (𝟙_ C) := by
    intro col
    refine Eq.trans ?_ (TensorCat.endScalar_smul_id_eq hu _).symm
    refine (LatticeConjectures.Skein.eval_mapDiagram R₂ (G col)).trans ?_
    refine ((Category.id_comp _).trans (Category.comp_id _)).trans ?_
    exact (Category.id_comp _).trans (Category.comp_id _)
  exact ⟨_, ⟨⟨hθ, fun Y _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k Y⟩, hD,
      inferInstance, m, L, Tb, φ, Recolour.closed R₁.toIsStrictOnObjects Λ, κ, f,
      Recolour.isSurgeryPresentation _ hΛ (LatticeConjectures.Skein.figure_mapGraph _ T),
      fun col => ⟨Recolour.closed R₁.toIsStrictOnObjects (Λ' col), mapDiagram R₁ (G col),
        Recolour.isRecolouring R₁.toIsStrictOnObjects (hΛ' col) _ _,
        Recolour.isPresentedBy R₁ (hG col), hval col⟩,
      by rw [ReshetikhinTuraev.anomalyFactor, zpow_zero, _root_.one_mul]⟩,
    ⟨⟨hθ, fun Y _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k Y⟩, hD,
      inferInstance, m, L, Tb, φ, Recolour.closed R₂.toIsStrictOnObjects Λ, κ, f,
      Recolour.isSurgeryPresentation _ hΛ (LatticeConjectures.Skein.figure_mapGraph _ T),
      fun col => ⟨Recolour.closed R₂.toIsStrictOnObjects (Λ' col), mapDiagram R₂ (G col),
        Recolour.isRecolouring R₂.toIsStrictOnObjects (hΛ' col) _ _,
        Recolour.isPresentedBy R₂ (hG col), hval' col⟩,
      by rw [ReshetikhinTuraev.anomalyFactor, zpow_zero, _root_.one_mul]⟩⟩

/-- The numbers of every theory are non-zero somewhere on connected closed cobordisms. -/
theorem exists_connected_map_ne_zero (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) :
    ∃ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty,
      ConnectedSpace X.toBordismB.carrier ∧ Z.unit.hom ≫ Z.map X ≫ Z.unit.inv ≠ 0 := by
  obtain ⟨Z₀, -, X, hX, h0⟩ := exists_rtTheory_of_isModular hθ hD
  obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ := Z₀.isGraphTQFT.2.2 X hX
  obtain ⟨T', hT', -, hval'⟩ := Z.isGraphTQFT.2.2 X hX
  obtain rfl : T' = T := InManifold.ext_figure (Eq.trans hT' hT.symm)
  exact ⟨X, hX, ((hval' z hz).trans (hval z hz).symm).trans_ne h0⟩

/-- **The two images of a closed cobordism have one number.** -/
theorem closedValue_fst_eq_snd (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (IsoGraph (𝟭 C)))
      DecoratedSurface.empty) :
    Z.unit.hom ≫ Z.map (cobordism (leftStrict θ) X (marks_empty _) (marks_empty _)) ≫
        Z.unit.inv =
      Z.unit.hom ≫ Z.map (cobordism (rightStrict θ) X (marks_empty _) (marks_empty _)) ≫
        Z.unit.inv := by
  refine Eq.trans (pullε_pullMap (leftStrict θ) Z.map Z.unit X).symm
    (Eq.trans ?_ (pullε_pullMap (rightStrict θ) Z.map Z.unit X))
  refine closed_eq_of_connected (isGraphFunctor (leftStrict θ) Z.isGraphTQFT.1)
    (isGraphFunctor (rightStrict θ) Z.isGraphTQFT.1) (fun X hX => ?_) ?_ X
  · rw [pullε_pullMap, pullε_pullMap]
    have : Nonempty X.toBordismB.carrier := hX.toNonempty
    obtain ⟨T, hT⟩ := X.exists_hasClosedGraph
    obtain ⟨T₁, hT₁, -, hval₁⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT
      (cobordism (leftStrict θ) X (marks_empty _) (marks_empty _)) hX
    obtain ⟨T₂, hT₂, -, hval₂⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT
      (cobordism (rightStrict θ) X (marks_empty _) (marks_empty _)) hX
    obtain rfl : T₁ = mapGraph (leftStrict θ) T :=
      InManifold.ext_figure (Eq.trans hT₁ (hasClosedGraph (leftStrict θ) hT).symm)
    obtain rfl : T₂ = mapGraph (rightStrict θ) T :=
      InManifold.ext_figure (Eq.trans hT₂ (hasClosedGraph (rightStrict θ) hT).symm)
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
    obtain ⟨z, hz₁, hz₂⟩ := exists_isGraphInvariant_fst_snd hθ hD (T.mapDiffeomorph f hf)
    rw [Recolour.mapGraph_mapDiffeomorph, isGraphInvariant_mapDiffeomorph_iff] at hz₁ hz₂
    exact (hval₁ z hz₁).trans (hval₂ z hz₂).symm
  · obtain ⟨Y, hY, hY0⟩ := exists_connected_map_ne_zero hθ hD Z
    obtain ⟨W, hW⟩ := exists_lift (leftStrict θ) (fun c => ⟨IsoGraph.of (𝟭 C) c, rfl⟩)
      (S := DecoratedSurface.empty) (T := DecoratedSurface.empty) (marks_empty _) (marks_empty _)
      rfl rfl Y
    obtain ⟨ψ, -⟩ := id hW
    refine ⟨W, ψ.symm.surjective.connectedSpace ψ.symm.continuous, ?_⟩
    rw [pullε_pullMap]
    exact ((congrArg (fun f => Z.unit.hom ≫ f ≫ Z.unit.inv)
      (Z.isGraphTQFT.1.map_congr _ _ hW))).trans_ne hY0

end FieldTheoryResults.Orbifold.Gauge

end
