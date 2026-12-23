/-
The boundary tori of an oriented 3-manifold with their signs bound.
-/
import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.Duality.OrientationOfManifold
import Canon.Lemmas.Duality.OrientationPullback
import Canon.Lemmas.Duality.OrientationPush
import Canon.Lemmas.Duality.OrientationSign
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.RelativeCohomology.TriadCup
import Canon.Manifold3.BoundaryTori
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The classes of a 3-manifold are isotropic on its boundary tori

With a sign for each boundary torus of a compact oriented 3-manifold, the intersection forms of
the tori add up to zero on the restrictions of two classes of degree one: the boundary of a
fundamental cycle is the signed sum of the tori.

## Main results

* `Manifold3.BoundaryTori.exists_signs_sum_periodForm_eq_zero`
-/

noncomputable section

open Set Topology AlgebraicTopology Module
open scoped Manifold ContDiff

namespace AlgebraicTopology

/-- The push of a chain forward along the inclusion carries the pulled back orientation. -/
theorem mapsOrientation_pullbackOrientation {N M : Type} [TopologicalSpace N]
    [TopologicalSpace M] {n : ℕ} {O : singularChain M n → M → Prop} (hO : IsOrientation O)
    {p : C(N, M)} (hp : Function.Injective p) :
    MapsOrientation p (pullbackOrientation p O) O := by
  rintro z y ⟨-, -, -, -, z', -, hzz', hz'⟩
  have h := hzz'.singularChainPush_compl hp
  rw [Set.image_singleton] at h
  exact hO.of_homologousRel hz' h.symm

/-- Two fundamental chains of a compact manifold differ by a boundary. -/
theorem IsOrientedFundamentalChain.exists_boundary_eq_sub {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] {n : ℕ} {O : singularChain M n → M → Prop}
    (hO : IsOrientation O) {z z' : singularChain M n}
    (hz : IsOrientedFundamentalChain O univ z) (hz' : IsOrientedFundamentalChain O univ z') :
    ∃ b : singularChain M (n + 1), singularChainBoundary M (n + 1) b = z' - z := by
  obtain ⟨b, u, hu, hb⟩ := hz.homologousRel hO isCompact_univ hz'
  refine ⟨b, ?_⟩
  have h0 : u = 0 := by
    refine Finsupp.support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2 fun σ hσ => ?_)
    exact (mem_singularChainsIn_iff u).1 hu σ hσ (stdSimplex.vertex 0) (mem_univ _)
  rwa [h0, sub_zero] at hb

end AlgebraicTopology

namespace Manifold3

/-- The flat torus as a product of two circles. -/
def flatTorusCircles : Manifold.FlatTorus 2 ≃ₜ Circle × Circle :=
  (Homeomorph.finTwoArrow : Manifold.FlatTorus 2 ≃ₜ UnitAddCircle × UnitAddCircle).trans
    ((AddCircle.homeomorphCircle one_ne_zero).prodCongr (AddCircle.homeomorphCircle one_ne_zero))

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {k : ℕ}

/-- A boundary torus, read on the flat torus. -/
def BoundaryTori.flatMap (T : BoundaryTori M k) (i : Fin k) : C(Manifold.FlatTorus 2, M) :=
  ⟨T.torus i ∘ flatTorusCircles, (T.isEmbedding i).continuous.comp flatTorusCircles.continuous⟩

/-- **Isotropy.** For some signs of the boundary tori of a compact oriented 3-manifold, the
signed intersection forms of the tori cancel on the restrictions of any two classes. -/
theorem BoundaryTori.exists_signs_sum_periodForm_eq_zero (o : Manifold.Orientation (𝓡∂ 3) M)
    (T : BoundaryTori M k) :
    ∃ u : Fin k → ℤˣ, ∀ a b : singularCohomologyB ℚ M ℚ 1,
      ∑ i, ((u i : ℤ) : ℚ) * Manifold.FlatTorus.periodForm ℚ
        (singularCohomologyB.map ℚ ℚ 1 (T.flatMap i) a)
        (singularCohomologyB.map ℚ ℚ 1 (T.flatMap i) b) = 0 := by
  classical
  -- the boundary as a closed surface
  let Y := (𝓡∂ (2 + 1)).boundary M
  let : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y :=
    Manifold.BoundaryChart.boundaryChartedSpace (2 + 1) M
  have : IsManifold (𝓡 2) ∞ Y := Manifold.BoundaryChart.isManifold_boundary (2 + 1) M
  have : IsManifold (𝓡 2) 1 Y := IsManifold.of_le (n := ∞) (by simp)
  have : CompactSpace Y := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (2 + 1)) (M := M) (n := ∞) (by simp)).isCompact
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace (2 + 1) M
  have hj : ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ (Subtype.val : Y → M) :=
    Manifold.BoundaryChart.contMDiff_subtypeVal (n := 2 + 1) _ hcs
  obtain ⟨c, hc, -, hc0, -⟩ := Manifold.exists_collar_boundary_halfSpace (m := 2) (M := M)
  have hjd : ∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (Subtype.val : Y → M) x) :=
    fun x => by
    have hι : HasMFDerivAt (𝓡 2) ((𝓡∂ 1).prod (𝓡 2))
        (fun y : Y => (Manifold.halfLineMk 0, y)) x _ :=
      (hasMFDerivAt_const (I := 𝓡 2) (I' := 𝓡∂ 1) (Manifold.halfLineMk 0) x).prodMk
        (hasMFDerivAt_id (I := 𝓡 2) x)
    have hcomp := ((hc _).mdifferentiableAt (by simp)).hasMFDerivAt.comp x hι
    rw [show c ∘ (fun y => (Manifold.halfLineMk 0, y)) = (Subtype.val : Y → M) from funext hc0]
      at hcomp
    intro v w hvw
    rw [hcomp.mfderiv] at hvw
    exact congrArg Prod.snd (((hc _).mfderivToContinuousLinearEquiv (by simp)).injective hvw)
  obtain ⟨oY, hoY⟩ := o.exists_fundamentalCycle_boundary_of_embedding (m := 2) hj
    Subtype.val_injective hjd Subtype.range_coe
  obtain ⟨y, hy⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace oY (n := 2)
    finrank_euclideanSpace_fin
  obtain ⟨w, -, hw⟩ := hoY y hy
  -- the surface oriented on chains
  have hO : IsOrientation fun (z : singularChain Y 2) x => Manifold.IsLocalCycleAt oY z x :=
    Manifold.isOrientation_isLocalCycleAt oY finrank_euclideanSpace_fin two_ne_zero
      fun _ => BoundarylessManifold.isInteriorPoint
  have hyf : IsOrientedFundamentalChain
      (fun (z : singularChain Y 2) x => Manifold.IsLocalCycleAt oY z x) univ y := by
    refine ⟨?_, fun x _ => hy.2.2 x BoundarylessManifold.isInteriorPoint⟩
    rw [hy.boundary_eq_zero]
    exact Submodule.zero_mem _
  -- the tori in the surface
  have hmem : ∀ i p, T.torus i p ∈ Y := fun i p =>
    (T.iUnion_range.subset (mem_iUnion.2 ⟨i, mem_range_self p⟩) :)
  let ι : Fin k → C(Manifold.FlatTorus 2, Y) := fun i =>
    ⟨fun p => ⟨T.flatMap i p, hmem i _⟩, (T.flatMap i).continuous.subtype_mk _⟩
  have hιinj : ∀ i, Function.Injective (ι i) := fun i p q h =>
    flatTorusCircles.injective ((T.isEmbedding i).injective (congrArg Subtype.val h))
  have hιdisj : ∀ i j x, i ≠ j → x ∈ range (ι i) → x ∉ range (ι j) := by
    rintro i j _ hij ⟨p, rfl⟩ ⟨q, hq⟩
    exact Set.disjoint_left.1 (T.disjoint hij) ⟨_, rfl⟩ ⟨_, congrArg Subtype.val hq⟩
  have hιcov : ∀ x : Y, ∃ i, x ∈ range (ι i) := fun x => by
    obtain ⟨i, p, hp⟩ := mem_iUnion.1 (T.iUnion_range.symm.subset x.2)
    exact ⟨i, flatTorusCircles.symm p, Subtype.ext (by simp [ι, BoundaryTori.flatMap, hp])⟩
  have hιopen : ∀ i, IsOpenEmbedding (ι i) := fun i => by
    refine ⟨((ι i).continuous.isClosedEmbedding (hιinj i)).isEmbedding, ?_⟩
    have : range (ι i) = (⋃ j ∈ {j | j ≠ i}, range (ι j))ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_iUnion, exists_prop, mem_ofPred_eq, not_exists, not_and]
      exact ⟨fun hx j hj => hιdisj i j x (Ne.symm hj) hx, fun h => by
        obtain ⟨j, hj⟩ := hιcov x
        by_contra hx
        exact h j (fun e => hx (e ▸ hj)) hj⟩
    rw [this]
    exact (Set.Finite.isClosed_biUnion (Set.toFinite _) fun j _ =>
      (isCompact_range (ι j).continuous).isClosed).isOpen_compl
  -- the standard orientation, up to a sign on each torus
  have hT : IsOrientation fun (z : singularChain (Manifold.FlatTorus 2) 2) x =>
      Manifold.IsLocalCycleAt (Manifold.FlatTorus.orientation 2) z x :=
    Manifold.isOrientation_isLocalCycleAt _ finrank_euclideanSpace_fin two_ne_zero
      fun _ => BoundarylessManifold.isInteriorPoint
  have hid : ∀ {O : singularChain (Manifold.FlatTorus 2) 2 → Manifold.FlatTorus 2 → Prop},
      MapsOrientation (ContinuousMap.id _) O O := fun {O} z x hz => by
    rwa [show singularChainPush 2 (ContinuousMap.id (Manifold.FlatTorus 2)) z = z from
      Finsupp.mapDomain_id]
  have : PreconnectedSpace (Manifold.FlatTorus 2) :=
    ⟨image_univ_of_surjective flatTorusCircles.symm.surjective ▸
      (isPreconnected_univ (α := Circle × Circle)).image _
        flatTorusCircles.symm.continuous.continuousOn⟩
  have hsign : ∀ i, ∃ u : ℤˣ, pullbackOrientation (ι i)
      (fun (z : singularChain Y 2) x => Manifold.IsLocalCycleAt oY z x) =
      signedOrientation u fun (z : singularChain (Manifold.FlatTorus 2) 2) x =>
        Manifold.IsLocalCycleAt (Manifold.FlatTorus.orientation 2) z x := fun i =>
    exists_eq_signedOrientation (hO.pullback (hιopen i).isLocalHomeomorph) hT two_ne_zero
      isPreconnected_univ fun x => ⟨ContinuousMap.id _, mem_univ _, hid, hid⟩
  choose u hu using hsign
  set F := Manifold.FlatTorus.fundamentalCycle with hFdef
  have hF := Manifold.FlatTorus.isFundamentalCycle_fundamentalCycle
  let piece : Fin k → singularChain Y 2 := fun i => singularChainPush 2 (ι i) (u i • F)
  have hpiece : ∀ i x, (x : Y) ∈ range (ι i) →
      Manifold.IsLocalCycleAt oY (piece i) x := by
    rintro i _ ⟨p, rfl⟩
    refine mapsOrientation_pullbackOrientation hO (hιinj i) _ p ?_
    rw [hu i]
    show Manifold.IsLocalCycleAt _ (u i • u i • F) p
    rw [smul_smul, Int.units_mul_self, one_smul]
    exact hF.2.2 p BoundarylessManifold.isInteriorPoint
  have hsum : IsOrientedFundamentalChain
      (fun (z : singularChain Y 2) x => Manifold.IsLocalCycleAt oY z x) univ (∑ i, piece i) := by
    refine ⟨?_, fun x _ => ?_⟩
    · refine (map_sum (singularChainBoundary Y 2) piece Finset.univ).symm ▸
        Submodule.sum_mem _ fun i _ => ?_
      rw [show singularChainBoundary Y 2 (piece i) = 0 by
        rw [singularChainBoundary_singularChainPush, Units.smul_def, map_zsmul,
          hF.boundary_eq_zero, zsmul_zero, map_zero]]
      exact Submodule.zero_mem _
    obtain ⟨i, hi⟩ := hιcov x
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    refine hO.of_homologousRel (hpiece i x hi) ⟨0, ∑ j ∈ Finset.univ.erase i, piece j, ?_, ?_⟩
    · refine Submodule.sum_mem _ fun j hj => singularChainPush_mem_singularChainsIn_of_forall 2
        (ι j) (T := {x}ᶜ) (fun p hp => hιdisj i j x (Finset.ne_of_mem_erase hj).symm hi ⟨p, hp⟩) _
    · rw [map_zero]
      abel
  obtain ⟨b, hb⟩ := hyf.exists_boundary_eq_sub hO hsum
  refine ⟨u, fun a a' => ?_⟩
  obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
  obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq a'
  set Φ : singularChain M 2 → ℚ := fun z =>
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 1 1 φ.1 ψ.1) z
  have hcup : cochainCup (LinearMap.mul ℚ ℚ) 1 1 φ.1 ψ.1 ∈ singularCocyclesB ℚ M ℚ (1 + 1) :=
    cochainCup_mem_singularCocycles _ φ.2 ψ.2
  have hzero : ∀ d : singularChain M (2 + 1), Φ (singularChainBoundary M (2 + 1) d) = 0 :=
    fun d => by
    show Finsupp.linearCombination ℤ _ _ = 0
    rw [← linearCombination_singularCoboundary_eq (R := ℚ), LinearMap.mem_ker.1 hcup]
    simp
  have htotal : Φ (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ (∑ i, piece i)) =
      0 := by
    rw [show (∑ i, piece i) = y + singularChainBoundary Y (2 + 1) b by rw [hb]; abel, map_add]
    have h1 := hzero w
    have h2 := hzero (singularChainPush (2 + 1) ⟨Subtype.val, continuous_subtype_val⟩ b)
    rw [hw] at h1
    rw [singularChainBoundary_singularChainPush] at h2
    simp only [Φ] at h1 h2 ⊢
    rw [map_add, h1]
    exact (zero_add _).trans h2
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ((?_ : ∑ i,
    Φ (singularChainPush 2 ⟨Subtype.val, continuous_subtype_val⟩ (piece i)) = _).trans htotal)
  · rw [singularCohomologyB.map_mk, singularCohomologyB.map_mk,
      Manifold.FlatTorus.periodForm_mk_mk, coe_singularCocycleMap, coe_singularCocycleMap,
      ← singularCochainMap_cochainCup, linearCombination_singularCochainMap_eq]
    show _ = Φ _
    simp only [piece, Units.smul_def, map_zsmul, ← singularChainPush_comp]
    show _ = Finsupp.linearCombination ℤ _ (_ • _)
    rw [map_zsmul, zsmul_eq_mul]
    rfl
  · simp only [Φ, map_sum]

end Manifold3
