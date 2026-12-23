import Canon.DerivedGeometry.PullbackHomotopy
import Canon.Lemmas.DerivedGeometry.AffineSheaves.InitialPoint
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.PullbackEquivalence
import Canon.Lemmas.DerivedGeometry.QCohInitialPoint
import Canon.Lemmas.DerivedGeometry.QCohPullback
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasPair
import Canon.Lemmas.DerivedGeometry.SmoothPoints.CommonRefinement
import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsQuasicategory
import Canon.Lemmas.InfinityCat.EdgeSubcomplexHomotopy
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# The affines smooth over equivalent prestacks

An equivalence of prestacks sends smooth points to smooth points and does not change their
algebras.  It has an inverse up to homotopies over animated algebras, which stay among the smooth
points, so it induces an equivalence of the affines smooth over the two prestacks.

## Main results

* `DerivedGeometry.Prestack.range_smoothPoints_dgPointsMap_le`: smooth points go to smooth points.
* `DerivedGeometry.Prestack.isEquivalence_smoothPointsMap`: the equivalence of smooth points.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {Y Y' : Prestack k}

/-- The point of the image of a dg point is the image of its point. -/
theorem dgPointsMap_point (G : Y' ⟶ Y) :
    dgPointsMap G ≫ dgPoints.point Y = dgPoints.point Y' ≫ Hom.points G := by
  rw [dgPointsMap, dgPoints.point, Subcomplex.lift_ι_assoc, Category.assoc, whiskerRight_fst]
  rfl

/-- The animated algebra of the point of a dg point is that of its algebra. -/
theorem point_proj_app {n : ℕ} (x : (dgPoints Y : SSet.{u + 1}) _⦋n⦌) :
    (dgPoints.point Y ≫ Y.proj).app _ x = (toAnimated k).app _ ((dgPoints.algebra Y).app _ x) :=
  x.2

/-- An equivalence of prestacks carries the affines smooth over the source to those smooth over
the target. -/
theorem range_smoothPoints_dgPointsMap_le (G : Y' ⟶ Y)
    (hG : InfinityCat.IsEquivalence (Hom.points G)) :
    Subcomplex.range ((smoothPoints Y').ι ≫ dgPointsMap G) ≤ smoothPoints Y := by
  refine range_le_edgeSubcomplex _ _ fun w => ?_
  obtain ⟨h₁, h₀, hs⟩ := edge_mem_of_mem_edgeSubcomplex w.2
  have hp : ∀ {n : ℕ} (x : (dgPoints Y' : SSet.{u + 1}) _⦋n⦌),
      (dgPoints.point Y).app _ ((dgPointsMap G).app _ x) =
        (Hom.points G).app _ ((dgPoints.point Y').app _ x) := fun x =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_point G) _) x
  have hv : ∀ i : Fin 2, (dgPoints Y : SSet.{u + 1}).δ i
      (((smoothPoints Y').ι ≫ dgPointsMap G).app _ w) =
        (dgPointsMap G).app _ ((dgPoints Y' : SSet.{u + 1}).δ i w.1) := fun i =>
    (SSet.δ_naturality_apply (dgPointsMap G) i w.1).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [hv, hp]
    exact IsSmoothPoint.app_of_isEquivalence G.hom hG h₁
  · rw [hv, hp]
    exact IsSmoothPoint.app_of_isEquivalence G.hom hG h₀
  · refine (congrArg animatedAlgebras.IsSmooth ?_).mpr hs
    rw [point_proj_app, point_proj_app]
    exact congrArg ((toAnimated k).app _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra G) _) w.1)

/-- The map of smooth points of an equivalence of prestacks. -/
abbrev smoothPointsMap (G : Y' ⟶ Y) (hG : InfinityCat.IsEquivalence (Hom.points G)) :
    (smoothPoints Y' : SSet.{u + 1}) ⟶ (smoothPoints Y : SSet.{u + 1}) :=
  Subcomplex.lift ((smoothPoints Y').ι ≫ dgPointsMap G) (range_smoothPoints_dgPointsMap_le G hG)

variable [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- An edge of dg points over a degenerate edge of algebras between smooth points is smooth. -/
theorem mem_smoothPoints_of_degenerate {n : ℕ} (a : (dgPoints Y : SSet.{u + 1}) _⦋n⦌)
    (s : (DGAlgebra k) _⦋0⦌)
    (ha : (dgPoints.algebra Y).app _ a =
      (DGAlgebra k).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op s)
    (hv : ∀ v : ⦋0⦌ ⟶ ⦋n⦌,
      IsSmoothPoint Y ((dgPoints.point Y).app _ ((dgPoints Y : SSet.{u + 1}).map v.op a))) :
    a ∈ (smoothPoints Y).obj _ := by
  intro r
  refine ⟨?_, ?_, ?_⟩
  · have h := hv (SimplexCategory.δ 1 ≫ r)
    rw [op_comp, Functor.map_comp_apply] at h
    exact h
  · have h := hv (SimplexCategory.δ 0 ≫ r)
    rw [op_comp, Functor.map_comp_apply] at h
    exact h
  · have h₁ : (dgPoints.algebra Y).app _ ((dgPoints Y : SSet.{u + 1}).map r.op a) =
        (DGAlgebra k).σ 0 s := by
      rw [NatTrans.naturality_apply, ha, ← Functor.map_comp_apply]
      exact congrArg (fun φ => (DGAlgebra k).map φ s)
        (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
    have h₂ : (dgPoints.point Y ≫ Y.proj).app _ ((dgPoints Y : SSet.{u + 1}).map r.op a) =
        (SSet.Edge.id ((toAnimated k).app _ s)).edge := by
      rw [point_proj_app, h₁]
      exact SSet.σ_naturality_apply (toAnimated k) 0 s
    exact (congrArg animatedAlgebras.IsSmooth h₂).mpr
      (animatedAlgebras.isSmooth_of_isInvertibleEdge _ (InfinityCat.isInvertibleEdge_id _))

/-- A homotopy over animated algebras between equivalences of a prestack with itself restricts to
a natural equivalence of the maps of smooth points. -/
theorem areNaturallyEquivalent_smoothPointsMap {W : Prestack k} (f₀ f₁ : W ⟶ W)
    (h₀ : InfinityCat.IsEquivalence (Hom.points f₀)) (h₁ : InfinityCat.IsEquivalence (Hom.points f₁))
    (H : W.points ⊗ Δ[1] ⟶ W.points) (hH : H ≫ W.proj = fst _ _ ≫ W.proj)
    (H₀ : ι₀ ≫ H = Hom.points f₀) (H₁ : ι₁ ≫ H = Hom.points f₁) :
    AreNaturallyEquivalent (smoothPointsMap f₀ h₀) (smoothPointsMap f₁ h₁) := by
  have := quasicategory_dgAlgebra k
  have hA : leftFibrations (dgPoints.algebra W) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) (isPullback_dgPoints W) W.2
  have := hA.innerFibration
  have := quasicategory_of_innerFibration (dgPoints.algebra W)
  have hqW := quasicategory_smoothPoints W
  obtain ⟨D, D₀, D₁, Da⟩ : ∃ D : (smoothPoints W : SSet.{u + 1}) ⊗ Δ[1] ⟶ dgPoints W,
      ι₀ ≫ D = (smoothPoints W).ι ≫ dgPointsMap f₀ ∧
        ι₁ ≫ D = (smoothPoints W).ι ≫ dgPointsMap f₁ ∧
          D ≫ dgPoints.algebra W = fst _ _ ≫ smoothPoints.algebra W := by
    refine ⟨(smoothPoints W).ι ▷ Δ[1] ≫ dgPointsHomotopy H hH, ?_, ?_, ?_⟩
    · rw [ι₀_comp_assoc, ι₀_dgPointsHomotopy H hH H₀]
    · rw [ι₁_comp_assoc, ι₁_dgPointsHomotopy H hH H₁]
    · rw [Category.assoc, dgPointsHomotopy_algebra, whiskerRight_fst_assoc]
  have hv : ∀ z : ((smoothPoints W : SSet.{u + 1}) ⊗ Δ[1]) _⦋0⦌,
      IsSmoothPoint W ((dgPoints.point W).app _ (D.app _ z)) := by
    rintro ⟨a, t⟩
    have hp : ∀ (f : W ⟶ W) (hf : InfinityCat.IsEquivalence (Hom.points f)),
        IsSmoothPoint W ((dgPoints.point W).app _ ((dgPointsMap f).app (op ⦋0⦌) a.1)) := by
      intro f hf
      rw [← NatTrans.comp_app_apply, dgPointsMap_point, NatTrans.comp_app_apply]
      exact IsSmoothPoint.app_of_isEquivalence f.hom hf (isSmoothPoint_of_mem_smoothPoints a)
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases j
    · have e : D.app _ (a, stdSimplex.obj₀Equiv.symm 0) = (dgPointsMap f₀).app _ a.1 := by
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app D₀ (op ⦋0⦌)) a)
        rw [NatTrans.comp_app_apply]
        refine congrArg (fun x => D.app _ x) (Prod.ext rfl ?_)
        ext i
        fin_cases i
        rfl
      exact (congrArg (fun x => IsSmoothPoint W ((dgPoints.point W).app _ x)) e).mpr (hp f₀ h₀)
    · have e : D.app _ (a, stdSimplex.obj₀Equiv.symm 1) = (dgPointsMap f₁).app _ a.1 := by
        refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app D₁ (op ⦋0⦌)) a)
        rw [NatTrans.comp_app_apply]
        refine congrArg (fun x => D.app _ x) (Prod.ext rfl ?_)
        ext i
        fin_cases i
        rfl
      exact (congrArg (fun x => IsSmoothPoint W ((dgPoints.point W).app _ x)) e).mpr (hp f₁ h₁)
  have hD : Subcomplex.range D ≤ smoothPoints W := by
    refine range_le_edgeSubcomplex _ _ fun w => ⟨?_, ?_, ?_⟩
    · rw [← SSet.δ_naturality_apply]
      exact hv _
    · rw [← SSet.δ_naturality_apply]
      exact hv _
    · have hw := (edge_mem_of_mem_edgeSubcomplex w.1.2).2.2
      have e : (dgPoints.point W ≫ W.proj).app _ (D.app _ w) =
          (dgPoints.point W ≫ W.proj).app _ w.1.1 := by
        rw [point_proj_app, point_proj_app]
        exact congrArg ((toAnimated k).app _)
          (ConcreteCategory.congr_hom (NatTrans.congr_app Da _) w)
      exact (congrArg animatedAlgebras.IsSmooth e).mpr hw
  refine ⟨Subcomplex.lift D hD, ?_, ?_, fun a => ?_⟩
  · rw [← cancel_mono (smoothPoints W).ι, Category.assoc, Subcomplex.lift_ι, D₀,
      Subcomplex.lift_ι]
  · rw [← cancel_mono (smoothPoints W).ι, Category.assoc, Subcomplex.lift_ι, D₁,
      Subcomplex.lift_ι]
  · let c := yonedaEquiv (lift (const a) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ Subcomplex.lift D hD)
    have hc : (dgPoints.algebra W).app _ c.1 =
        (DGAlgebra k).σ 0 ((smoothPoints.algebra W).app _ a) := by
      change (Subcomplex.ι (smoothPoints W) ≫ dgPoints.algebra W).app _ c = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, Subcomplex.lift_ι_assoc, Da, lift_fst_assoc,
        SSet.const_comp]
      exact congrArg (fun φ => (DGAlgebra k).map φ _) (Quiver.Hom.unop_inj
        (SimplexCategory.isTerminalZero.hom_ext _ _))
    refine isInvertibleEdge_subcomplex (dgPoints.algebra W) (smoothPoints W) (Edge.mk' c) hc
      (fun x hx hxv => mem_smoothPoints_of_degenerate x _ hx fun v => ?_) ?_
    · rcases hxv v with h | h <;> rw [h]
      · exact (edge_mem_of_mem_edgeSubcomplex c.2).1
      · exact (edge_mem_of_mem_edgeSubcomplex c.2).2.1
    · refine (InfinityCat.isInvertibleEdge_iff_edge _).2 (hA.isInvertibleEdge_of_map ?_)
      change (DGAlgebra k).IsInvertibleEdge ((dgPoints.algebra W).app _ c.1)
      rw [hc]
      exact ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

/-- **An equivalence of prestacks induces an equivalence of their smooth points.** -/
theorem isEquivalence_smoothPointsMap (G : Y' ⟶ Y)
    (hG : InfinityCat.IsEquivalence (Hom.points G)) :
    InfinityCat.IsEquivalence (smoothPointsMap G hG) := by
  have := animatedAlgebras.quasicategory k
  have hp : leftFibrations Y'.proj := Y'.property
  have hq : leftFibrations Y.proj := Y.property
  have := hp.innerFibration
  have := hq.innerFibration
  have := hG.1
  have := hG.2.1
  obtain ⟨-, g, hg, h1, h2⟩ := hG.isEquivalenceOver (isCoCartesianFibration_of_leftFibrations hp)
    (isCoCartesianFibration_of_leftFibrations hq) (Hom.points_proj G)
  let g' : Y ⟶ Y' := ObjectProperty.homMk (Over.homMk g hg)
  have hg' : InfinityCat.IsEquivalence (Hom.points g') := ⟨inferInstance, inferInstance,
    Hom.points G, h2.areNaturallyEquivalent.symm, h1.areNaturallyEquivalent.symm⟩
  have hid : ∀ {W : Prestack k}, InfinityCat.IsEquivalence (Hom.points (𝟙 W)) := fun {W} =>
    have : IsIso (Hom.points (𝟙 W)) := inferInstanceAs (IsIso (𝟙 W.points))
    have := (W.property : leftFibrations W.proj).innerFibration
    have := quasicategory_of_innerFibration W.proj
    InfinityCat.isEquivalence_of_isIso (Hom.points (𝟙 W))
  have hmap : ∀ {A B C : Prestack k} (f : A ⟶ B) (f' : B ⟶ C) (hf) (hf') (hff'),
      smoothPointsMap f hf ≫ smoothPointsMap f' hf' = smoothPointsMap (f ≫ f') hff' := by
    intro A B C f f' hf hf' hff'
    rw [← cancel_mono (smoothPoints C).ι, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, Subcomplex.lift_ι, Category.assoc, dgPointsMap_comp]
  have hone : ∀ {W : Prestack k}, smoothPointsMap (𝟙 W) hid = 𝟙 _ := by
    intro W
    rw [← cancel_mono (smoothPoints W).ι, Subcomplex.lift_ι, dgPointsMap_id, Category.comp_id,
      Category.id_comp]
  have h12 : InfinityCat.IsEquivalence (Hom.points (G ≫ g')) := hG.comp hg'
  have h21 : InfinityCat.IsEquivalence (Hom.points (g' ≫ G)) := hg'.comp hG
  obtain ⟨-, H, H₀, H₁, Hf, -⟩ := h1
  obtain ⟨-, K, K₀, K₁, Kf, -⟩ := h2
  refine ⟨quasicategory_smoothPoints Y', quasicategory_smoothPoints Y, smoothPointsMap g' hg',
    ?_, ?_⟩
  · rw [hmap G g' hG hg' h12, ← hone]
    exact areNaturallyEquivalent_smoothPointsMap (𝟙 Y') (G ≫ g') hid h12 H (by rw [Hf, Category.id_comp]) H₀ H₁
  · rw [hmap g' G hg' hG h21, ← hone]
    exact areNaturallyEquivalent_smoothPointsMap (g' ≫ G) (𝟙 Y) h21 hid K
      (by rw [Kf, Category.assoc, Hom.points_proj G, hg]) K₀ K₁

end DerivedGeometry.Prestack

end
