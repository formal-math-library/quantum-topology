/-
Evaluation by graphs of closed walls in a region.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Clauses.BulkComparison
import Canon.DefectTQFT.RTDefect.Proofs.Clauses.SingleWall
import Canon.DefectTQFT.RTDefect.Proofs.Clauses.WallGraphTwins
import Canon.DefectTQFT.RTDefect.Proofs.Value.PlainSpace
import Canon.DefectTQFT.RTDefect.Proofs.Value.ThickWall

/-!
# Evaluation by graphs

A cobordism between surfaces of one region `i` with parametrised closed walls `A ⊠ 𝟙` has one class,
and there its walls are drawn as the middle of a tube with the image of `A` as colour, or not at all
when `A` is the unit.  Where the value of such a middle is the map of its graph, the comparison on
surfaces with one region carries the map of the cobordism to that of every graph of `A` dual to a
triangulation of the walls.

## Main definitions and results

* `FieldTheoryResults.RTDefect.EvaluatesThickWalls`: middles of tubes have the values of their graphs.
* `FieldTheoryResults.RTDefect.isFrobeniusHom_inv`: inverses of isomorphisms of Frobenius objects.
* `FieldTheoryResults.RTDefect.isCarried_thickenedMiddle`: the width of a tube does not matter.
* `FieldTheoryResults.RTDefect.wallMap_closedWalls`: the map of drawn walls.
* `FieldTheoryResults.RTDefect.mixedMap_evaluation`: the law.
-/

open Set Filter Function Topology AbstractSimplicialComplex CategoryTheory MonoidalCategory
open TensorCat BordismB DGGPR
open DefectTQFT DefectTQFT.RT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open DefectTQFT.RTDefect.IsEvaluatedByGraphs (IsWallGraph IsWallParametrisation)
open LatticeConjectures.Skein (mapFigure)
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

/-- The inverse of an isomorphism of Frobenius objects is one. -/
theorem isFrobeniusHom_inv {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : C}
    [FrobeniusObj A] [FrobeniusObj B] (φ : A ≅ B) [IsFrobeniusHom φ.hom] :
    IsFrobeniusHom φ.inv where
  one_hom := by rw [← cancel_mono φ.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    IsMonHom.one_hom]
  mul_hom := by
    rw [← cancel_mono φ.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, Iso.inv_hom_id, id_tensorHom_id,
      Category.id_comp]
  hom_counit := by rw [← IsComonHom.hom_counit φ.hom, Iso.inv_hom_id_assoc]
  hom_comul := by
    rw [← cancel_mono (φ.hom ⊗ₘ φ.hom), Category.assoc, Category.assoc,
      tensorHom_comp_tensorHom, Iso.inv_hom_id, id_tensorHom_id, Category.comp_id,
      ← IsComonHom.hom_comul, Iso.inv_hom_id_assoc]

section Circle

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Dim : k} {Z : RTTheory k θ Dim}

/-- Between surfaces without circles the middle of a thin tube has the value of every graph of
its colour dual to a triangulation. -/
def EvaluatesThickWalls (val : WallValues Z) : Prop :=
  ∀ {S S' : BordismB.ExtendedSurface} {Wᵢ : WallPattern θ S.surface.carrier}
    {Wₒ : WallPattern θ S'.surface.carrier} (V : ExtendedBordismB S S')
    {F : BordismB.ClosedOrientedManifold 2} {Φ : F.carrier × ℝ → V.toBordismB.carrier} {ε : ℝ}
    (A : WallAlgebra θ), IsThickening V.toBordismB.orientation Φ → 0 < ε →
    InjOn Φ ((univ : Set F.carrier) ×ˢ Ioo (-ε) ε) →
    (∀ z ∈ (univ : Set F.carrier) ×ˢ Ioo (-ε) ε,
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ Φ z) →
    IsWallBordism V.toBordismB (thickenedMiddle Φ ε A) Wᵢ Wₒ →
    Wᵢ.support = ∅ → Wₒ.support = ∅ →
    ∀ {T : TriangulationB F.carrier}, T.IsOfClass (𝓡 2) 1 →
    ∀ (a : CircleMarks Wᵢ) (b : CircleMarks Wₒ)
      (ha : a.model.marked true = DecoratedSurface.ofExtended S)
      (hb : b.model.marked true = DecoratedSurface.ofExtended S')
      (G : CobordismGraph (S := (DecoratedSurface.ofExtended S : DecoratedSurface C))
        (S' := DecoratedSurface.ofExtended S') V.toBordismB),
      IsWallGraph A.obj V.toBordismB.orientation Φ T G.figure →
      val V (thickenedMiddle Φ ε A) a b ≫ eqToHom (congrArg Z.obj hb) =
        eqToHom (congrArg Z.obj ha) ≫
          Z.map (S := DecoratedSurface.ofExtended S) (T := DecoratedSurface.ofExtended S')
            ⟨V.toBordismB, G, V.weight⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- **The width of a tube does not matter**: the middles are carried by the identity. -/
theorem isCarried_thickenedMiddle {S S' : BordismB.ExtendedSurface}
    {V : BordismB S.surface S'.surface} {F : BordismB.ClosedOrientedManifold 2}
    {Φ : F.carrier × ℝ → V.carrier} {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε')
    (hinj : InjOn Φ ((univ : Set F.carrier) ×ˢ Ioo (-ε) ε))
    (hinj' : InjOn Φ ((univ : Set F.carrier) ×ˢ Ioo (-ε') ε'))
    (hloc : ∀ z ∈ (univ : Set F.carrier) ×ˢ Ioo (-ε) ε,
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ (2 + 1)) ∞ Φ z) (A : WallAlgebra θ) :
    (thickenedMiddle Φ ε' A).IsCarried id (thickenedMiddle Φ ε A) := by
  refine ⟨fun _ => Iff.rfl, fun x hx => ?_, fun _ => rfl⟩
  obtain ⟨p, rfl⟩ := hx
  obtain ⟨d, hd, hdeq⟩ := hloc (p, 0) ⟨mem_univ _, neg_lt_zero.2 hε, hε⟩
  have hm := d.toOpenPartialHomeomorph.map_nhds_eq hd
  change map (d : F.carrier × ℝ → V.carrier) _ = 𝓝 (d (p, 0)) at hm
  show ∀ᶠ y in 𝓝 (Φ (p, 0)), _
  rw [hdeq hd, ← hm, eventually_map]
  filter_upwards [hdeq.eventuallyEq_of_mem (d.open_source.mem_nhds hd),
    ((isOpen_univ.prod isOpen_Ioo).inter (isOpen_univ.prod isOpen_Ioo)).mem_nhds
      (show ((p, 0) : F.carrier × ℝ) ∈ univ ×ˢ Ioo (-ε) ε ∩ univ ×ˢ Ioo (-ε') ε' from
        ⟨⟨mem_univ _, neg_lt_zero.2 hε, hε⟩, mem_univ _, neg_lt_zero.2 hε', hε'⟩)] with z hz hzt
  obtain ⟨q, t⟩ := z
  show d (q, t) ∈ _ ↔ d (q, t) ∈ _
  rw [← show Φ (q, t) = d (q, t) from hz, mem_front_thickenedMiddle hε hinj hzt.1.2,
    mem_front_thickenedMiddle hε' hinj' hzt.2.2]

variable {val : WallValues Z} (h : IsWallValue Z val) (hne : HasStates θ) {Dd : DefectData.{w} 3}
  {S T : DefectSurface Dd} {M : DefectCobordism S T} {x : Dd.Label 2}
  {r : Dd.Label 3} {F : BordismB.ClosedOrientedManifold 2}
  {Φ : F.carrier × ℝ → M.toExtendedBordismB.toBordismB.carrier}
  {col : Dd.Label 2 → Option (WallAlgebra θ)}

omit [Preadditive C] [MonoidalPreadditive C] [Field k] [Linear k C] [MonoidalLinear k C] in
/-- A surface with one region label has no circles and no front side. -/
theorem surfacePattern_eq_empty_of_isBulk (hS : S.IsBulk r) :
    (surfacePattern S col).support = ∅ ∧ (surfacePattern S col).front = ∅ := by
  constructor
  · refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨y, B, hy, -⟩ := hz
    exact absurd (congrArg Sigma.fst (hS _ _ hy)) (show ¬ (2 : Fin 4) = 3 by decide)
  · refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨v, -, -, ⟨y, la, lb, ⟨Mo⟩⟩, -⟩ := hz
    exact absurd (congrArg Sigma.fst (hS _ _ Mo.label)) (show ¬ (2 : Fin 4) = 3 by decide)

include h in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The map of drawn walls** is that of every graph of their colour. -/
theorem wallMap_closedWalls (ht : EvaluatesThickWalls val) (hD : HasTwoSidedWalls Dd)
    (hS : S.IsBulk r) (hT : T.IsBulk r)
    (hM : ∀ s y, M.shape.complex.label s = some y → y = ⟨2, x⟩ ∨ y = ⟨3, r⟩)
    (hΦ : IsWallParametrisation M F Φ) {A : WallAlgebra θ} (hA : col x = some A)
    (tS : (surfacePattern S col).IsTameOn 2 univ) (tT : (surfacePattern T col).IsTameOn 2 univ)
    {τ : TriangulationB F.carrier} (hτ : τ.IsOfClass (𝓡 2) 1)
    (G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toExtendedBordismB.toBordismB)
    (hG : IsWallGraph A.obj M.toExtendedBordismB.toBordismB.orientation Φ τ G.figure) :
    wallMap val hne (X := ⟨S.toExtendedSurface, surfacePattern S col, tS⟩)
        (Y := ⟨T.toExtendedSurface, surfacePattern T col, tT⟩)
        M.toExtendedBordismB (roomPattern M col) ≫
      (h.plainSpaceIso hne ⟨T.toExtendedSurface, surfacePattern T col, tT⟩
        (surfacePattern_eq_empty_of_isBulk hT).1).hom =
    (h.plainSpaceIso hne ⟨S.toExtendedSurface, surfacePattern S col, tS⟩
        (surfacePattern_eq_empty_of_isBulk hS).1).hom ≫
      Z.map (S := S.plain C) (T := T.plain C) ⟨M.toBordismB, G, M.weight⟩ := by
  have hS₀ := surfacePattern_eq_empty_of_isBulk (col := col) hS
  have hT₀ := surfacePattern_eq_empty_of_isBulk (col := col) hT
  obtain ⟨ε₀, hε₀, hinj₀, g, hg, hcar⟩ := exists_isCarried_thickenedMiddle hD hS hT hM hΦ hA
  obtain ⟨ε, hε, hinj, hloc, hwb⟩ := exists_thickenedWall
    (V := M.toExtendedBordismB.toBordismB) hΦ.1 A hS₀ hT₀
  refine (eq_whisker (h.wallMap_congr hne
    (X := ⟨S.toExtendedSurface, surfacePattern S col, tS⟩)
    (Y := ⟨T.toExtendedSurface, surfacePattern T col, tT⟩)
    M.toExtendedBordismB M.toExtendedBordismB (roomPattern M col) (thickenedMiddle Φ ε A) g
    (isWallBordism_roomPattern hD (hasNoLowerStrata_of_walls hM)) hwb hg
    (hcar.trans (isCarried_thickenedMiddle hε hε₀ hinj hinj₀ hloc A) g.continuous) rfl)
    _).trans ?_
  exact h.wallMap_plainSpaceIso_of_val hne
    (X := ⟨S.toExtendedSurface, surfacePattern S col, tS⟩)
    (Y := ⟨T.toExtendedSurface, surfacePattern T col, tT⟩) _ _ hwb hS₀.1 hT₀.1 _ _ _
    (ht M.toExtendedBordismB A hΦ.1 hε hinj hloc hwb hS₀.1 hT₀.1 hτ (hne ⟨_, _, tS⟩).some
      (hne ⟨_, _, tT⟩).some (CircleMarks.marked_eq_ofExtended hS₀.1 _)
      (CircleMarks.marked_eq_ofExtended hT₀.1 _) G hG)

include h in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **Walls that are not drawn** give the map of the bordism without ribbons. -/
theorem wallMap_undrawn (hD : HasTwoSidedWalls Dd) (hS : S.IsBulk r) (hT : T.IsBulk r)
    (hM : ∀ s y, M.shape.complex.label s = some y → y = ⟨2, x⟩ ∨ y = ⟨3, r⟩) (hA : col x = none)
    (tS : (surfacePattern S col).IsTameOn 2 univ) (tT : (surfacePattern T col).IsTameOn 2 univ)
    (G : CobordismGraph (S := S.plain C) (S' := T.plain C) M.toExtendedBordismB.toBordismB)
    (hG : G.figure = (∅, ∅)) :
    wallMap val hne (X := ⟨S.toExtendedSurface, surfacePattern S col, tS⟩)
        (Y := ⟨T.toExtendedSurface, surfacePattern T col, tT⟩)
        M.toExtendedBordismB (roomPattern M col) ≫
      (h.plainSpaceIso hne ⟨T.toExtendedSurface, surfacePattern T col, tT⟩
        (surfacePattern_eq_empty_of_isBulk hT).1).hom =
    (h.plainSpaceIso hne ⟨S.toExtendedSurface, surfacePattern S col, tS⟩
        (surfacePattern_eq_empty_of_isBulk hS).1).hom ≫
      Z.map (S := S.plain C) (T := T.plain C) ⟨M.toBordismB, G, M.weight⟩ := by
  have hsupp : (roomPattern M col).support = ∅ := by
    refine eq_empty_of_forall_notMem fun z hz => ?_
    obtain ⟨y, B, hy, hB⟩ := hz
    obtain rfl := eq_of_label_wall hM ((labelAt_collaredSpace M _).symm.trans hy)
    rw [hA] at hB
    exact Option.some_ne_none B hB.symm
  exact h.wallMap_plainSpaceIso hne
    (X := ⟨S.toExtendedSurface, surfacePattern S col, tS⟩)
    (Y := ⟨T.toExtendedSurface, surfacePattern T col, tT⟩) _ _
    (isWallBordism_roomPattern hD (hasNoLowerStrata_of_walls hM)) hsupp _ _ G hG

end Circle

section Mixed

variable {k : Type v} [Field k] [IsAlgClosed k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, MonoidalPreadditive (C i)]
  [∀ i, MonoidalLinear k (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RigidCategory (C i)]
  {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)} (hθ : ∀ i, IsModular k (θ i))
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}
  {S T : DefectSurface (rtDefectData P E)} {i : ι}

omit [IsAlgClosed k] [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- Every `C¹` triangulation of a parametrised wall has a graph. -/
theorem exists_isWallGraph_parametrisation {M : DefectCobordism S T}
    {F : BordismB.ClosedOrientedManifold 2} {Φ : F.carrier × ℝ → M.toBordismB.carrier}
    (hΦ : IsWallParametrisation M F Φ) {τ : TriangulationB F.carrier}
    (hτ : τ.IsOfClass (𝓡 2) 1) (A : C i) [FrobeniusObj A] :
    ∃ G : CobordismGraph (S := S.plain (C i)) (S' := T.plain (C i)) M.toBordismB,
      IsWallGraph A M.toBordismB.orientation Φ τ G.figure := by
  obtain ⟨square, core, hdr⟩ := exists_isDualGraphDrawing hτ
  exact exists_isWallGraph hτ rfl rfl hΦ.1 hdr A

omit [IsAlgClosed k] [∀ i, MonoidalPreadditive (C i)] [∀ i, MonoidalLinear k (C i)] in
/-- Where only walls of `A ⊠ 𝟙` and their region occur, the class is that of the region. -/
theorem cobordismClass_eq_of_walls {A : C i} [FrobeniusObj A]
    {hA : letI := twistPivotal (θ i) (hθ i).1.2.1; IsDeltaSeparableSymmetric A}
    {M : DefectCobordism S T} (hu : UsesOnly (allowedLabels P E) M.shape.complex)
    (hM : ∀ s y, M.shape.complex.label s = some y →
      y = ⟨2, i, i, sideLabel P i (hθ i).1.2.1 A hA⟩ ∨ y = ⟨3, bulkLabel P E i⟩)
    (z : M.toExtendedBordismB.toBordismB.carrier) : cobordismClass hθ hu z = classRep hθ i := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (mem_faces.1 ((bordismSpace M).symm z).2.2.2.1)
  have e := labelClass_labelAt_cobordism hθ hu hl
  rcases hM _ _ hl with rfl | rfl <;> exact (Option.some_injective _ e).symm

variable {Dim : ι → k} (hDim : ∀ r, Dim r ^ 2 = premodularDim k (θ r))
  (hg : ∀ i j, gaussSum k (θ i) 1 / Dim i = gaussSum k (θ j) 1 / Dim j)
  (Z : ∀ r, RTTheory k (θ r) (Dim r)) {val : ∀ r, WallValues (Z r)}
  {hne : ∀ r, HasStates (θ r)} (hv : ∀ r, IsWallValue (Z r) (val r)) (u : EmptyUnits val hne)

/-- **Evaluation by graphs.**  A cobordism between surfaces of the region `i` with parametrised closed
walls `A ⊠ 𝟙` has, through the comparison on surfaces with one region, the map of every graph of `A`
dual to a triangulation of the walls, as soon as middles of tubes have the values of their
graphs. -/
theorem mixedMap_evaluation {κ : k} (hw : IsWeightFactor val hne κ)
    (ht : ∀ r, EvaluatesThickWalls (val r)) (A : C i) [FrobeniusObj A]
    (hA : letI := twistPivotal (θ i) (hθ i).1.2.1; IsDeltaSeparableSymmetric A)
    (hS : S.IsBulk (bulkLabel P E i)) (hT : T.IsBulk (bulkLabel P E i))
    (M : DefectCobordism S T) (hM : UsesOnly (allowedLabels P E) M.shape.complex)
    (hrest : ∀ s y, M.shape.complex.label s = some y →
      y = ⟨2, i, i, sideLabel P i (hθ i).1.2.1 A hA⟩ ∨ y = ⟨3, bulkLabel P E i⟩)
    {F : BordismB.ClosedOrientedManifold 2} {Φ : F.carrier × ℝ → M.toBordismB.carrier}
    (hΦ : IsWallParametrisation M F Φ) {τ : TriangulationB F.carrier} (hτ : τ.IsOfClass (𝓡 2) 1)
    (G : CobordismGraph (S := S.plain (C i)) (S' := T.plain (C i)) M.toBordismB)
    (hG : IsWallGraph A M.toBordismB.orientation Φ τ G.figure) :
    mixedMap κ u (defectMixedBordism hθ (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hS)
        (usesOnly_of_isBulk (allowedLabels_bulkLabel i) hT) M hM) ≫
        (bulkApp hθ hDim hg Z i hv u T hT).hom =
      (bulkApp hθ hDim hg Z i hv u S hS).hom ≫
        (Z i).map (S := S.plain (C i)) (T := T.plain (C i)) ⟨M.toBordismB, G, M.weight⟩ := by
  set qS := usesOnly_of_isBulk (allowedLabels_bulkLabel i) hS
  set qT := usesOnly_of_isBulk (allowedLabels_bulkLabel i) hT
  have hD : HasTwoSidedWalls (rtDefectData P E) := hasTwoSidedWalls_rtDefectData P E
  have hq : IsRibbonEquivalent k (θ i) (θ (classRep hθ i)) := isRibbonEquivalent_classRep hθ i
  have h₂ := mixedMap_singleClassIso hv u hw (defectMixedBordism hθ qS qT M hM)
    (fun z => cobordismClass_eq_of_walls hθ hM hrest _)
    (total_chosenLagrangians (surfaceClass_eq_of_isBulk hθ qS hS))
    (total_chosenLagrangians (surfaceClass_eq_of_isBulk hθ qT hT))
  have tS := isTameOn_surfacePattern (col := classColour hθ P E (classRep hθ i)) hD
    (hasNoLowerStrata_of_usesOnly qS)
  have tT := isTameOn_surfacePattern (col := classColour hθ P E (classRep hθ i)) hD
    (hasNoLowerStrata_of_usesOnly qT)
  by_cases he : IsEssentialWall P ⟨i, i, sideLabel P i (hθ i).1.2.1 A hA⟩
  · -- the wall is drawn with the image of the algebra
    have hcol : classColour hθ P E (classRep hθ i)
        ⟨i, i, sideLabel P i (hθ i).1.2.1 A hA⟩ =
          some (wallColour hθ (classRep hθ i) _ he hq) := dif_pos ⟨he, hq⟩
    let := FrobeniusObj.map (equivFunctor hq) A
    obtain ⟨φ, hφ⟩ := wallColour_iso hθ (classRep hθ i) i A hA he hq
    have : IsFrobeniusHom φ.symm.hom := isFrobeniusHom_inv φ
    obtain ⟨N, G', hG', h₁, h₁'⟩ := exists_wallGraph_twin (equivFunctor hq) A
      (wallColour hθ (classRep hθ i) _ he hq).obj φ.symm (S := S.toExtendedSurface)
      (T := T.toExtendedSurface) (W := M.toBordismB) hτ G hG
    exact square_trans_trans_symm h₂
      (wallMap_closedWalls (hv _) (hne _) (ht _) hD hS hT hrest hΦ hcol tS tT hτ G' hG')
      (map_comp_classGraphIso hθ hDim hg Z i S.toExtendedSurface T.toExtendedSurface M.toBordismB
        M.weight N G G' h₁ h₁')
  · -- the algebra is the unit and the wall is not drawn
    obtain ⟨φ, hφ⟩ := not_not.1 (mt (isEssentialWall_sideLabel_iff hθ).2 he)
    have hempty : ∀ {B B' : Type (v + 1)} [Category.{v} B] [Category.{v} B'] (R : B ⥤ B'),
        mapFigure R ((∅, ∅) : BordismFigure B M.toBordismB.carrier) = (∅, ∅) := fun R => by
      simp [mapFigure]
    have hN := CobordismGraph.figure_withoutRibbons
      (S := (DecoratedSurface.ofExtended S.toExtendedSurface :
        DecoratedSurface (IsoGraph (equivFunctor hq))))
      (S' := DecoratedSurface.ofExtended T.toExtendedSurface) rfl rfl M.toBordismB
    have hG₀ := CobordismGraph.figure_withoutRibbons (S := S.plain (C i)) (S' := T.plain (C i))
      rfl rfl M.toBordismB
    have hG₁ := CobordismGraph.figure_withoutRibbons (S := S.plain (C (classRep hθ i)))
      (S' := T.plain (C (classRep hθ i))) rfl rfl M.toBordismB
    have hunit := map_eq_of_isWallGraph_of_iso_unit (hθ i) (hDim i) (Z i)
      (S := S.toExtendedSurface) (T := T.toExtendedSurface) M.toBordismB M.weight φ hτ G
      (CobordismGraph.withoutRibbons rfl rfl _) hG hG₀
    exact square_trans_trans_symm h₂
      (wallMap_undrawn (hv _) (hne _) hD hS hT hrest (classColour_eq_none hθ he) tS tT
        (CobordismGraph.withoutRibbons rfl rfl _) hG₁)
      ((eq_whisker hunit _).trans
        (map_comp_classGraphIso hθ hDim hg Z i S.toExtendedSurface T.toExtendedSurface
          M.toBordismB M.weight (CobordismGraph.withoutRibbons rfl rfl _) _
          (CobordismGraph.withoutRibbons rfl rfl _)
          (hG₀.trans ((hempty _).symm.trans (congrArg (mapFigure _) hN.symm)))
          (hG₁.trans ((hempty _).symm.trans (congrArg (mapFigure _) hN.symm)))))

end Mixed

end FieldTheoryResults.RTDefect

end
