/-
Closed values in a modular category of any universe from those in a small model.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.WeightFactor
import Canon.DefectTQFT.Proofs.RT.Recolour.Closed
import Canon.DefectTQFT.Proofs.RT.Recolour.LiftPresentation
import Canon.DefectTQFT.Proofs.RT.Surgery.ClosedValue
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant

/-!
# Closed values across a ribbon equivalence

Let `F : K ⥤ C` be a braided linear equivalence that preserves the twists, with `K` small enough
to have a theory and `C` in any universe.  An invariant of a graph coloured by the triples of `F`
in `C` is one in `K`: a presentation used in `C` lifts.  So the number that a theory of `K` gives
a closed cobordism coloured by the triples is the product over its components of invariants in
`C`, and depends on the image in `C` only.

## Main results

* `DefectTQFT.RT.closedValue_eq_componentProduct`: closed values of a theory.
* `DefectTQFT.RT.graphPartValue_fst_eq`, `exists_isGraphPartValue_snd`: the values of components.
* `DefectTQFT.RT.isGraphInvariant_fst_of_snd`: invariants of the second image are those of the
  first.
* `DefectTQFT.RT.closedValue_fst_eq_componentProduct_snd`: closed values from the second image.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.ClosedInvariant RibbonGraphB Set TopologicalSpace
open scoped Manifold ContDiff
open LatticeConjectures.Skein (IsStrictOnObjects mapGraph mapFigure figure_mapGraph)

noncomputable section

universe v u u'

namespace DefectTQFT.RT

section Values

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

omit [IsAlgClosed k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] in
/-- An empty closed cobordism has no component. -/
theorem components_eq_empty {X : ClosedGraphCobordism C} (h : IsEmpty X.toBordismB.carrier) :
    components X = ∅ :=
  eq_empty_of_forall_notMem fun _ hU => isEmptyElim hU.2.nonempty.some

/-- The chosen value of a component is any value of it. -/
theorem graphPartValue_eq (hθ : TensorCat.IsModular k θ) {X : ClosedGraphCobordism C}
    {U : Opens X.toBordismB.carrier} {z : k} (hz : IsGraphPartValue θ D X U z) :
    graphPartValue θ D X U = z := by
  have hex : ∃ z, IsGraphPartValue θ D X U z := ⟨z, hz⟩
  rw [graphPartValue, dif_pos hex]
  exact hex.choose_spec.unique
    (fun N N' _ _ T T' f hf z z' => eq_of_isPairDiffeomorphism hθ hf) hz

/-- **The closed values of a theory**: `(D / Δ) ^ n` times the invariants of the components. -/
theorem closedValue_eq_componentProduct (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D) (X : ClosedGraphCobordism C) :
    Z.unit.hom ≫ Z.map X ≫ Z.unit.inv =
      componentProduct (D / TensorCat.gaussSum k θ (-1)) (graphPartValue θ D) X •
        𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  obtain ⟨d⟩ := nonempty_surgeryData k hθ
  have hδ : D / TensorCat.gaussSum k θ (-1) ≠ 0 :=
    div_ne_zero (d.ne_zero hD) (right_ne_zero_of_mul (d.hd ▸ d.hd0))
  refine closed_induction (motive := fun X : ClosedGraphCobordism C =>
      Z.unit.hom ≫ Z.map X ≫ Z.unit.inv =
        componentProduct (D / TensorCat.gaussSum k θ (-1)) (graphPartValue θ D) X •
          𝟙 (𝟙_ (ModuleCat.{v} k))) (fun Y hY => ?_) (fun Y hY => ?_)
    (fun P Q Y hg hP hQ => ?_) X
  · rw [map_of_isEmpty Z.isGraphTQFT.1 (c := Units.mk0 _ hδ)
      (fun M n => by rw [map_reweight hθ hD Z, Units.val_zpow_eq_zpow_val, Units.val_mk0]) Y hY,
      componentProduct, components_eq_empty hY, finprod_mem_empty, mul_one,
      Units.val_zpow_eq_zpow_val, Units.val_mk0]
  · obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ :=
      SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT Y hY
    obtain ⟨T', hT', hiff⟩ := exists_connected_graphPartValue (θ := θ) (D := D) Y
    obtain rfl : T' = T := InManifold.ext_figure (Eq.trans hT' hT.symm)
    rw [hval z hz, componentProduct_connected, graphPartValue_eq hθ ((hiff z).1 hz)]
    rfl
  · rw [show Z.map Y = Z.map P ≫ Z.map Q from Z.isGraphTQFT.1.map_comp P Q Y hg,
      componentProduct_mul isNaturalValue_graphPartValue hδ hg]
    calc Z.unit.hom ≫ (Z.map P ≫ Z.map Q) ≫ Z.unit.inv
        = (Z.unit.hom ≫ Z.map P ≫ Z.unit.inv) ≫ Z.unit.hom ≫ Z.map Q ≫ Z.unit.inv := by simp
      _ = _ := by rw [hP, hQ, Linear.smul_comp, Linear.comp_smul, smul_smul, Category.id_comp]

end Values

section Equivalence

variable {k : Type v} [Field k] [IsAlgClosed k] {K : Type (v + 1)} [Category.{v} K]
  [Preadditive K] [Linear k K] [MonoidalCategory K] [BraidedCategory K] [RigidCategory K]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {F : K ⥤ C} [F.Braided] [F.Additive] [F.Linear k]
  [F.IsEquivalence] {θ : 𝟭 K ≅ 𝟭 K} {θ' : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **An invariant of the second image is one of the first.** -/
theorem isGraphInvariant_fst_of_snd {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M]
    {o : Manifold.Orientation (𝓡 3) M} (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (h : TensorCat.PreservesTwist F θ θ')
    (T : InManifold (IsoGraph F) o) {z : k}
    (hz : ReshetikhinTuraev.IsGraphInvariant k θ' D
      (mapGraph (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects T) 0 z) :
    ReshetikhinTuraev.IsGraphInvariant k θ D
      (mapGraph (IsoGraph.isRecolouring_fst θ).toIsStrictOnObjects T) 0 z := by
  obtain ⟨hfin, m, L, Tb, φ, Λ, κ, f, hΛ, hf, rfl⟩ :=
    SkeinStructure.IsGraphInvariant.exists_presentation_zero hz
  let R₂ := (IsoGraph.isRecolouring_snd (F := F) h).toIsStrictOnObjects
  obtain ⟨col, hcol, hfree, hP⟩ := Recolour.exists_liftPresentation R₂ IsoGraph.surjective_snd T
    (figure_mapGraph R₂ T) hΛ
  obtain ⟨z, h₁, -, h₃⟩ := exists_isGraphInvariant_fst_snd_of_presentation hθ hD h hP
  have hfig : ∀ V : Fin m → C, Λ.IsRecolouring κ V = (Recolour.closed R₂ (Recolour.liftDiagram R₂ Λ col hcol
      (Recolour.empty_pts_eq_image (F := IsoGraph.snd))
      (Recolour.empty_pts_eq_image (F := IsoGraph.snd)) hfree)).IsRecolouring κ V := fun V => by
    funext Λ''
    simp only [Diagram.IsRecolouring, Recolour.figure_diagram,
      Recolour.mapSpaceFigure_liftDiagram]
    rfl
  convert h₁ using 1
  exact (h₃ f fun c => by
    obtain ⟨Λ', E, hr, hE, hv⟩ := hf c
    exact ⟨Λ', E, (congrFun (hfig _) Λ').mp hr, hE, hv⟩).symm

end Equivalence

section Parts

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [RightRigidCategory B]
  {C : Type u'} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {G : B ⥤ C}

omit [MonoidalCategory B] [RightRigidCategory B] [MonoidalCategory C] [RightRigidCategory C] in
/-- Carrying colours along commutes with parts of figures. -/
theorem Recolour.mapFigure_part {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (T : BordismFigure B X) (K : Set X) :
    mapFigure G (T.part K) = BordismFigure.part (mapFigure G T) K := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (Set.ext fun z => ⟨?_, ?_⟩)
  · rintro ⟨y, ⟨hy, hK⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hy, hK⟩
  · rintro ⟨⟨y, hy, rfl⟩, hK⟩
    exact ⟨y, ⟨hy, hK⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hK⟩, rfl⟩
    exact ⟨mem_image_of_mem _ hy, hK⟩
  · rintro ⟨⟨y, hy, rfl⟩, hK⟩
    exact ⟨y, ⟨hy, hK⟩, rfl⟩

/-- The carried graph of a part is the graph of the part of the carried cobordism. -/
theorem Recolour.isPartGraph (hG : IsStrictOnObjects G)
    {X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface B) DecoratedSurface.empty}
    {U : Opens X.toBordismB.carrier}
    {T : InManifold B (X.toBordismB.orientation.restrictOpens U)} (hT : X.IsPartGraph U T) :
    DecoratedCobordism.IsPartGraph
      (Recolour.cobordism hG X (Recolour.marks_empty G) (Recolour.marks_empty G)) U
      (mapGraph (o := X.toBordismB.orientation.restrictOpens U) hG T :) := by
  refine ((congrArg (BordismFigure.map (Subtype.val : U → X.toBordismB.carrier))
    (figure_mapGraph hG T)).trans (Recolour.mapFigure_map G _ _).symm).trans ?_
  rw [show BordismFigure.map (Subtype.val : U → X.toBordismB.carrier) T.figure = _ from hT,
    Recolour.mapFigure_part]
  exact congrArg (fun Φ => BordismFigure.part Φ (U : Set X.toBordismB.carrier))
    (Recolour.figure_graph hG X.graph).symm

end Parts

section Carried

variable {k : Type v} [Field k] [IsAlgClosed k] {K : Type (v + 1)} [Category.{v} K]
  [Preadditive K] [Linear k K] [MonoidalCategory K] [MonoidalPreadditive K] [MonoidalLinear k K]
  [BraidedCategory K] [RigidCategory K]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] {F : K ⥤ C} [F.Braided] [F.Additive] [F.Linear k]
  [F.IsEquivalence] {θ : 𝟭 K ≅ 𝟭 K} {θ' : 𝟭 C ≅ 𝟭 C} {D : k}

/-- A value of a component in the second image is the value in the first. -/
theorem graphPartValue_fst_eq (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (h : TensorCat.PreservesTwist F θ θ')
    (N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (IsoGraph F))
      DecoratedSurface.empty) {U : Opens N.toBordismB.carrier}
    (hU : IsClosed (U : Set N.toBordismB.carrier)) (hUc : IsConnected (U : Set N.toBordismB.carrier))
    {z : k} (hz : IsGraphPartValue θ' D
      (Recolour.cobordism (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects N
        (Recolour.marks_empty _) (Recolour.marks_empty _)) U z) :
    graphPartValue θ D (Recolour.cobordism (IsoGraph.isRecolouring_fst θ).toIsStrictOnObjects N
        (Recolour.marks_empty _) (Recolour.marks_empty _)) U = z := by
  have : IsEmpty (DecoratedSurface.empty (C := IsoGraph F)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  have : Nonempty U := hUc.nonempty.to_subtype
  let R₁ := (IsoGraph.isRecolouring_fst (F := F) θ).toIsStrictOnObjects
  let R₂ := (IsoGraph.isRecolouring_snd (F := F) h).toIsStrictOnObjects
  obtain ⟨T, hT⟩ := N.exists_isPartGraph U hU
  obtain ⟨N₀, hN₀, f, hf, T', hT', hz⟩ := hz
  obtain rfl := hT'.unique (Recolour.isPartGraph R₂ hT)
  have hz' := isGraphInvariant_fst_of_snd hθ hD h (T.mapDiffeomorph f hf) (z := z)
    ((congrArg (fun G => ReshetikhinTuraev.IsGraphInvariant k θ' D G 0 z)
      (Recolour.mapGraph_mapDiffeomorph R₂ T f hf)).mpr hz)
  exact graphPartValue_eq hθ ⟨N₀, hN₀, f, hf, _, Recolour.isPartGraph R₁ hT,
    (congrArg (fun G => ReshetikhinTuraev.IsGraphInvariant k θ D G 0 z)
      (Recolour.mapGraph_mapDiffeomorph R₁ T f hf)).mp hz'⟩

omit [MonoidalPreadditive K] [MonoidalLinear k K] in
/-- A component has a value in the second image. -/
theorem exists_isGraphPartValue_snd (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (h : TensorCat.PreservesTwist F θ θ')
    (N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (IsoGraph F))
      DecoratedSurface.empty) {U : Opens N.toBordismB.carrier}
    (hU : IsClosed (U : Set N.toBordismB.carrier))
    (hUc : IsConnected (U : Set N.toBordismB.carrier)) :
    ∃ z, IsGraphPartValue θ' D (Recolour.cobordism (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects
      N (Recolour.marks_empty _) (Recolour.marks_empty _)) U z := by
  have : IsEmpty (DecoratedSurface.empty (C := IsoGraph F)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  have : Nonempty U := hUc.nonempty.to_subtype
  let R₂ := (IsoGraph.isRecolouring_snd (F := F) h).toIsStrictOnObjects
  obtain ⟨T, hT⟩ := N.exists_isPartGraph U hU
  obtain ⟨N₀, hN₀, f, hf⟩ := N.toBordismB.exists_partModel U hU hUc
  obtain ⟨z, -, hz⟩ := exists_isGraphInvariant_fst_snd hθ hD h (T.mapDiffeomorph f hf)
  rw [Recolour.mapGraph_mapDiffeomorph] at hz
  exact ⟨z, N₀, hN₀, f, hf, _, Recolour.isPartGraph R₂ hT, hz⟩

/-- A component has one value in the two images. -/
theorem graphPartValue_fst_eq_snd (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (h : TensorCat.PreservesTwist F θ θ')
    (N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (IsoGraph F))
      DecoratedSurface.empty) {U : Opens N.toBordismB.carrier}
    (hU : IsClosed (U : Set N.toBordismB.carrier)) (hUc : IsConnected (U : Set N.toBordismB.carrier)) :
    graphPartValue θ D (Recolour.cobordism (IsoGraph.isRecolouring_fst θ).toIsStrictOnObjects N
        (Recolour.marks_empty _) (Recolour.marks_empty _)) U =
      graphPartValue θ' D (Recolour.cobordism (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects N
        (Recolour.marks_empty _) (Recolour.marks_empty _)) U := by
  have hex := exists_isGraphPartValue_snd hθ hD h N hU hUc
  exact (graphPartValue_fst_eq hθ hD h N hU hUc hex.choose_spec).trans (dif_pos hex).symm

/-- **Closed values from the second image.** -/
theorem closedValue_fst_eq_componentProduct_snd (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (h : TensorCat.PreservesTwist F θ θ')
    (Z : RTTheory k θ D)
    (N : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (IsoGraph F))
      DecoratedSurface.empty) :
    (Recolour.pullε (G := IsoGraph.fst) Z.unit).hom ≫
        Recolour.pullMap (IsoGraph.isRecolouring_fst θ).toIsStrictOnObjects Z.map N ≫
          (Recolour.pullε (G := IsoGraph.fst) Z.unit).inv =
      componentProduct (D / TensorCat.gaussSum k θ' (-1)) (graphPartValue θ' D)
        (Recolour.cobordism (IsoGraph.isRecolouring_snd h).toIsStrictOnObjects N
          (Recolour.marks_empty _) (Recolour.marks_empty _)) • 𝟙 (𝟙_ (ModuleCat.{v} k)) := by
  refine (Recolour.pullε_pullMap _ Z.map Z.unit N).trans
    ((closedValue_eq_componentProduct hθ hD Z
      (Recolour.cobordism (IsoGraph.isRecolouring_fst θ).toIsStrictOnObjects N
        (Recolour.marks_empty _) (Recolour.marks_empty _))).trans
      (congrArg (· • _) ?_))
  unfold componentProduct
  rw [TensorCat.gaussSum_map k F h]
  refine congrArg₂ (· * ·) rfl (finprod_mem_congr rfl fun U hU => ?_)
  exact graphPartValue_fst_eq_snd hθ hD h N hU.1 hU.2

end Carried

end DefectTQFT.RT

end
