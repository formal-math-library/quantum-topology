/-
The curves inside a piece are essential in it.
-/
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PieceType
import Canon.Lemmas.Surface.PlaneCylinderType
import Canon.Surface.CurveGraph

/-!
# The curves inside a piece are essential

A disc or a punctured disc bounded by a curve inside a piece would be one of the pieces left by
that curve; but no piece is a plane or a punctured plane.  In the same way no piece is an open
annulus, so two curves inside a piece are not parallel.

## Main results

* `BordismPresentation.Markings.three_le_of_isOfType`
* `BordismPresentation.Markings.isEssentialCurve_of_mem_inner`
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Topology

noncomputable section

namespace BordismPresentation.Markings

open Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {X : ESurface I S} {M : Marking X} {U : Set S}

/-- **No piece is a sphere, a plane, an open annulus or a torus without boundary.** -/
theorem three_le_of_isOfType (hU : M.IsAdapted U) {h b : ℕ} (hT : IsOfType ↥U h 0 b) :
    3 ≤ 3 * h + b := by
  obtain ⟨h', b', hT', hb⟩ := exists_isOfType hU
  obtain ⟨rfl, rfl⟩ := eq_of_isOfType hT hT'
  omega

/-- The open disc of the plane is a plane. -/
theorem isOfType_unitDisc : IsOfType ↥(ball (0 : ℂ) 1) 0 0 1 :=
  isOfType_complex.of_homeomorph Homeomorph.unitBall

/-- The open disc without its centre is a punctured plane. -/
theorem isOfType_puncturedDisc : IsOfType ↥(ball (0 : ℂ) 1 \ {0}) 0 0 2 := by
  classical
  have h := isOfType_complex.compl_finset {0}
  rw [Finset.card_singleton] at h
  let φ : ℂ → ℂ := fun z => (Homeomorph.unitBall (E := ℂ) z : ℂ)
  have hφ : IsEmbedding φ := IsEmbedding.subtypeVal.comp Homeomorph.unitBall.isEmbedding
  have hφ0 : φ 0 = 0 := Homeomorph.coe_unitBall_apply_zero
  refine h.of_homeomorph (((hφ.comp IsEmbedding.subtypeVal).toHomeomorph).trans
    (Homeomorph.setCongr ?_))
  ext x
  constructor
  · rintro ⟨⟨z, hz⟩, rfl⟩
    exact ⟨(Homeomorph.unitBall z).2, fun e =>
      hz (Finset.mem_singleton.2 (hφ.injective (e.trans hφ0.symm)))⟩
  · rintro ⟨hx, hx0⟩
    refine ⟨⟨Homeomorph.unitBall.symm ⟨x, hx⟩, fun hz => hx0 ?_⟩, ?_⟩
    · rw [mem_singleton_iff, ← hφ0, ← Finset.mem_singleton.1 hz]
      exact (congrArg Subtype.val (Homeomorph.unitBall.apply_symm_apply ⟨x, hx⟩)).symm
    · exact congrArg Subtype.val (Homeomorph.unitBall.apply_symm_apply ⟨x, hx⟩)

/-- An embedded region of the plane bounded by a curve inside a piece is one of the pieces left
by the curve. -/
theorem exists_subpiece_homeomorph (hU : M.IsAdapted U) {c : Set S} (hc : c ∈ inner M U)
    {K O : Set ℂ} (hO : IsOpen O) (hOK : O ⊆ K) (hconn : IsConnected O) {f : ↥K → ↥U}
    (hf : IsClosedEmbedding f) (hfc : f '' {z | (z : ℂ) ∉ O} = Subtype.val ⁻¹' c) :
    ∃ V, M.IsAdapted V ∧ Nonempty (↥O ≃ₜ ↥V) := by
  classical
  have := X.t2Space
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  set G : ℂ → S := fun z => if h : z ∈ K then (f ⟨z, h⟩ : S) else f ⟨z₀, hOK hz₀⟩ with hGdef
  have hG : ∀ (z) (h : z ∈ K), G z = f ⟨z, h⟩ := fun z h => dif_pos h
  have hGc : ContinuousOn G O := by
    refine ContinuousOn.mono ?_ hOK
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp hf.continuous).congr fun z => (hG z z.2).symm
  have hGi : InjOn G O := fun a ha b hb e => by
    rw [hG a (hOK ha), hG b (hOK hb)] at e
    exact congrArg Subtype.val (hf.injective (Subtype.ext e))
  have hGU : G '' O ⊆ U := by
    rintro _ ⟨z, hz, rfl⟩
    rw [hG z (hOK hz)]
    exact Subtype.coe_prop _
  have hopen : IsOpen (G '' O) := isOpen_image_of_injOn hO hGc hGi fun z hz =>
    isPlanarAt_of_notMem_boundary X (notMem_boundary_of_isAdapted hU (hGU (mem_image_of_mem G hz)))
  have hmem : ∀ z : ↥K, (f z : S) ∈ c → (z : ℂ) ∉ O := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := (Set.ext_iff.1 hfc (f z)).2 hz
    exact hf.injective hwz ▸ hw
  have hoff : ∀ x ∈ G '' O, x ∉ c := by
    rintro _ ⟨z, hz, rfl⟩ hzc
    rw [hG z (hOK hz)] at hzc
    exact hmem _ hzc hz
  have hD : insert c (outer M U) ⊆ M.curves := insert_subset hc.1 fun d hd => hd.1
  have hreg : G '' O ⊆ region I (insert c (outer M U)) := fun x hx => mem_region.2
    ⟨notMem_boundary_of_isAdapted hU (hGU hx), forall_mem_insert.2
      ⟨hoff x hx, (mem_region.1 (subset_region (isCutComponent_outer hU) (hGU hx))).2⟩⟩
  set x₀ := G z₀ with hx₀
  have hx₀m : x₀ ∈ G '' O := mem_image_of_mem G hz₀
  set V := connectedComponentIn (region I (insert c (outer M U))) x₀ with hVdef
  have hV : IsCutComponent I (insert c (outer M U)) V := ⟨x₀, hreg hx₀m, rfl⟩
  have hVU : V ⊆ U := (subset_or_disjoint_of_subset (subset_insert _ _) (isCutComponent_outer hU)
    hV).resolve_right fun hd =>
      disjoint_left.1 hd (mem_connectedComponentIn (hreg hx₀m)) (hGU hx₀m)
  have heq : V = G '' O := by
    refine Subset.antisymm ?_ ((hconn.isPreconnected.image G hGc).subset_connectedComponentIn
      hx₀m hreg)
    refine (isConnected_of_isCutComponent hV).isPreconnected.subset_of_closure_inter_subset hopen
      ⟨x₀, mem_connectedComponentIn (hreg hx₀m), hx₀m⟩ fun x ⟨hx, hxV⟩ => ?_
    have hcl : (⟨x, hVU hxV⟩ : ↥U) ∈ range f := by
      rw [← hf.isClosed_range.closure_eq, closure_subtype]
      refine closure_mono ?_ hx
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨f ⟨z, hOK hz⟩, mem_range_self _, (hG z (hOK hz)).symm⟩
    obtain ⟨⟨z, hzK⟩, hz⟩ := hcl
    have hzx : (f ⟨z, hzK⟩ : S) = x := congrArg Subtype.val hz
    refine ⟨z, ?_, (hG z hzK).trans hzx⟩
    by_contra hzO
    refine (mem_region.1 (subset_region hV hxV)).2 c (mem_insert _ _) ?_
    rw [← hzx]
    exact (Set.ext_iff.1 hfc (f ⟨z, hzK⟩)).1 (mem_image_of_mem f hzO)
  refine ⟨V, ⟨_, hD, hV⟩, ?_⟩
  have hemb : IsEmbedding fun z : ↥O => (f ⟨z, hOK z.2⟩ : S) :=
    IsEmbedding.subtypeVal.comp (hf.isEmbedding.comp (IsEmbedding.inclusion hOK))
  exact ⟨hemb.toHomeomorph.trans (Homeomorph.setCongr (by
    rw [heq]
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z, z.2, hG z (hOK z.2)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hG z (hOK hz)).symm⟩))⟩

/-- **The curves inside a piece are essential in it.** -/
theorem isEssentialCurve_of_mem_inner (hU : M.IsAdapted U) {c : Set S} (hc : c ∈ inner M U) :
    IsEssentialCurve (Subtype.val ⁻¹' c : Set ↥U) := by
  have := X.t2Space
  obtain ⟨γ, hγ, hγc⟩ := M.isSimpleClosedCurve c hc.1
  have hγU : ∀ z, γ z ∈ U := fun z => hc.2 (hγc ▸ mem_range_self z)
  refine ⟨⟨_, hγ.codRestrict U hγU, ?_⟩, ?_, ?_⟩
  · ext x
    simp only [mem_range, mem_preimage, ← hγc]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg Subtype.val hz⟩, fun ⟨z, hz⟩ => ⟨z, Subtype.ext hz⟩⟩
  · rintro ⟨f, hf, hfc⟩
    have : CompactSpace ↥(closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
    have hset : {z : ↥(closedBall (0 : ℂ) 1) | (z : ℂ) ∉ ball (0 : ℂ) 1} =
        {z : ↥(closedBall (0 : ℂ) 1) | ‖(z : ℂ)‖ = 1} := by
      ext ⟨z, hz⟩
      rw [mem_closedBall_zero_iff] at hz
      simp only [mem_ofPred_eq, mem_ball_zero_iff, not_lt]
      exact ⟨fun h => le_antisymm hz h, fun h => h.ge⟩
    obtain ⟨V, hV, ⟨e⟩⟩ := exists_subpiece_homeomorph hU hc (O := ball (0 : ℂ) 1) isOpen_ball
      ball_subset_closedBall ((convex_ball _ _).isConnected ⟨0, by simp⟩)
      (hf.continuous.isClosedEmbedding hf.injective) (by rw [hset, hfc])
    have := three_le_of_isOfType hV (isOfType_unitDisc.of_homeomorph e)
    omega
  · rintro ⟨f, hf, hfc⟩
    have hset : {z : ↥(closedBall (0 : ℂ) 1 \ {0}) | (z : ℂ) ∉ ball (0 : ℂ) 1 \ {0}} =
        {z : ↥(closedBall (0 : ℂ) 1 \ {0}) | ‖(z : ℂ)‖ = 1} := by
      ext ⟨z, hz, hz0⟩
      rw [mem_closedBall_zero_iff] at hz
      simp only [mem_ofPred_eq, Set.mem_sdiff, mem_ball_zero_iff, hz0, not_false_iff, and_true,
          not_lt]
      exact ⟨fun h => le_antisymm hz h, fun h => h.ge⟩
    obtain ⟨V, hV, ⟨e⟩⟩ := exists_subpiece_homeomorph hU hc (O := ball (0 : ℂ) 1 \ {0})
      (isOpen_ball.sdiff isClosed_singleton) (sdiff_subset_sdiff_left ball_subset_closedBall)
      (isConnected_iff_connectedSpace.2 (IsOfType.connectedSpace isOfType_puncturedDisc)) hf
      (by rw [hset, hfc])
    have := three_le_of_isOfType hV (isOfType_puncturedDisc.of_homeomorph e)
    omega

end BordismPresentation.Markings
