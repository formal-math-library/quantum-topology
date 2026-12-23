/-
The sign of an injective continuous map from the plane to an oriented surface.
-/
import Canon.Surface.PieceChart
import Canon.Lemmas.Surface.PreservesOrientation
import Canon.Lemmas.Topology.LocalDegreeTransport
import Canon.Lemmas.Topology.PlanarSignConstant
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Orientations of planar charts of surfaces

Let `φ` be continuous and injective on an open set `U` of the plane, with values in an oriented
surface over any model with corners.  At each point exactly one of `φ` and `φ` after complex
conjugation preserves orientation, and which one does is constant on preconnected subsets.

## Main results

* `BordismPresentation.preservesOrientationAt_or_conj`: one of the two preserves orientation.
* `BordismPresentation.not_preservesOrientationAt_conj`: not both do.
* `BordismPresentation.preservesOrientationAt_of_isPreconnected`: the sign is constant.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Module Filter Set

noncomputable section

namespace BordismPresentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {φ : ℂ → S} {U : Set ℂ} {z : ℂ}

/-- The usual orientation of the plane carried along a linear isomorphism. -/
private def orientAlong (A : ℂ ≃ₗ[ℝ] E) : _root_.Orientation ℝ E (Fin (finrank ℝ E)) :=
  _root_.Orientation.reindex ℝ E
    ((finCongr Complex.finrank_real_complex.symm).trans (finCongr A.finrank_eq))
    (_root_.Orientation.map (Fin 2) A Complex.orientation)

omit [FiniteDimensional ℝ E] in
/-- Preserving orientation, with the tangent space read as the model space. -/
private theorem preservesOrientationAt_iff :
    Surface.PreservesOrientationAt o φ z ↔ ∃ A : ℂ ≃ₗ[ℝ] E, orientAlong A = o.toFun (φ z) ∧
      IsOrientationPreservingAt (fun w => A.symm (extChartAt I (φ z) (φ w))) z :=
  Iff.rfl

omit [FiniteDimensional ℝ E] in
/-- Carrying along a composite is carrying along in two steps. -/
private theorem orientAlong_trans (A : ℂ ≃ₗ[ℝ] E) (R : E ≃ₗ[ℝ] E) :
    orientAlong (A.trans R) = _root_.Orientation.map _ R (orientAlong A) := by
  simp only [orientAlong]
  induction Complex.orientation using Module.Ray.ind with | h v hv =>
  rfl

omit [FiniteDimensional ℝ E] in
private theorem card_index : Fintype.card (Fin (finrank ℝ E)) = finrank ℝ E :=
  Fintype.card_fin _

/-- Every orientation of a plane is the usual one carried along. -/
private theorem exists_orientAlong_eq (hE : finrank ℝ E = 2)
    (u : _root_.Orientation ℝ E (Fin (finrank ℝ E))) :
    ∃ A : ℂ ≃ₗ[ℝ] E, orientAlong A = u := by
  let A : ℂ ≃ₗ[ℝ] E := LinearEquiv.ofFinrankEq ℂ E (by rw [Complex.finrank_real_complex, hE])
  rcases _root_.Orientation.eq_or_eq_neg (orientAlong A) u card_index with h | h
  · exact ⟨A, h⟩
  · refine ⟨A.trans ((A.symm.trans Complex.conjAe.toLinearEquiv).trans A), ?_⟩
    rw [orientAlong_trans, (_root_.Orientation.map_eq_neg_iff_det_neg _ _ card_index).2, h]
    · exact _root_.neg_neg u
    · calc LinearMap.det (((A.symm.trans Complex.conjAe.toLinearEquiv).trans A : E ≃ₗ[ℝ] E)
              : E →ₗ[ℝ] E)
          = LinearMap.det (Complex.conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) := by
            rw [← LinearMap.det_conj (Complex.conjAe.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) A]
            rfl
        _ < 0 := by rw [Complex.det_conjAe]; norm_num

/-- Two isomorphisms carrying the orientation of the plane to one orientation differ by a map of
positive determinant. -/
private theorem det_pos_of_orientAlong_eq {A B : ℂ ≃ₗ[ℝ] E}
    (h : orientAlong A = orientAlong B) : 0 < LinearMap.det (A.trans B.symm).toLinearMap := by
  have e : B.trans (B.symm.trans A) = A := LinearEquiv.ext fun v => by simp
  rw [← e, orientAlong_trans] at h
  have hd := (_root_.Orientation.map_eq_iff_det_pos _ _ card_index).1 h
  calc (0 : ℝ) < LinearMap.det (B.symm.trans A : E ≃ₗ[ℝ] E).toLinearMap := hd
    _ = LinearMap.det (A.trans B.symm).toLinearMap := by
      rw [← LinearMap.det_conj (A.trans B.symm).toLinearMap B]
      congr 1
      ext v
      simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- The map read in the preferred chart at one of its values. -/
private theorem exists_chart_domain (hU : IsOpen U) (hc : ContinuousOn φ U) (hi : InjOn φ U)
    (hz : z ∈ U) :
    ∃ W, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ MapsTo φ W (extChartAt I (φ z)).source ∧
      ContinuousOn (extChartAt I (φ z) ∘ φ) W ∧ InjOn (extChartAt I (φ z) ∘ φ) W :=
  ⟨U ∩ φ ⁻¹' (extChartAt I (φ z)).source,
    hc.isOpen_inter_preimage hU (isOpen_extChartAt_source (φ z)),
    ⟨hz, mem_extChartAt_source (φ z)⟩, inter_subset_left, fun _ hw => hw.2,
    (continuousOn_extChartAt (φ z)).comp (hc.mono inter_subset_left) fun _ hw => hw.2,
    fun _ ha _ hb e => hi ha.1 hb.1 ((extChartAt I (φ z)).injOn ha.2 hb.2 e)⟩

/-- Complex conjugation is its own inverse. -/
private theorem conjCLE_symm_apply (w : ℂ) : Complex.conjCLE.symm w = conj w :=
  Complex.conjCLE.symm_apply_eq.2 (Complex.conj_conj w).symm

/-- An injective continuous map of an open set of the plane into an oriented surface preserves
orientation at a point, or its composite with conjugation does at the conjugate point. -/
theorem preservesOrientationAt_or_conj (hE : finrank ℝ E = 2) (o : Manifold.Orientation I S)
    (hU : IsOpen U) (hc : ContinuousOn φ U) (hi : InjOn φ U) (hz : z ∈ U) :
    Surface.PreservesOrientationAt o φ z ∨
      Surface.PreservesOrientationAt o (φ ∘ conj) (conj z) := by
  obtain ⟨W, hW, hzW, -, -, hGc, hGi⟩ := exists_chart_domain (I := I) hU hc hi hz
  obtain ⟨A, hA⟩ := exists_orientAlong_eq hE (o.toFun (φ z))
  let Λ : E ≃L[ℝ] ℂ := A.symm.toContinuousLinearEquiv
  rcases Complex.isOrientationPreservingAt_or_conj (g := Λ ∘ (extChartAt I (φ z) ∘ φ)) hW
      (Λ.continuous.comp_continuousOn hGc) (fun a ha b hb e => hGi ha hb (Λ.injective e)) hzW
    with h | h
  · exact Or.inl (preservesOrientationAt_iff.2 ⟨A, hA, h⟩)
  · refine Or.inr (preservesOrientationAt_iff.2 ⟨A, ?_, ?_⟩)
    · rw [Function.comp_apply, Complex.conj_conj]
      exact hA
    · refine ((h.conj Complex.conjCLE).congr (Eventually.of_forall fun w => ?_))
      simp [Λ, conjCLE_symm_apply]

/-- A map and its composite with conjugation do not both preserve orientation. -/
theorem not_preservesOrientationAt_conj (h : Surface.PreservesOrientationAt o φ z) :
    ¬ Surface.PreservesOrientationAt o (φ ∘ conj) (conj z) := by
  intro h'
  obtain ⟨A, hA, hd⟩ := preservesOrientationAt_iff.1 h
  obtain ⟨B, hB, hd'⟩ := preservesOrientationAt_iff.1 h'
  simp only [Function.comp_apply] at hB hd'
  rw [Complex.conj_conj] at hB hd'
  let R : ℂ ≃L[ℝ] ℂ := (A.trans B.symm).toContinuousLinearEquiv
  have hR : 0 < LinearMap.det (R.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) :=
    det_pos_of_orientAlong_eq (hA.trans hB.symm)
  let G : ℂ → ℂ := fun w => A.symm (extChartAt I (φ z) (φ w))
  have h1 : IsOrientationPreservingAt (R ∘ fun w => G (conj w)) (conj z) :=
    hd'.congr (Eventually.of_forall fun w => by simp [R, G])
  have h2 := ((isOrientationPreservingAt_linear_comp_iff R hR).1 h1).conj Complex.conjCLE
  refine Complex.not_isOrientationPreservingAt_conj (g := G) hd ?_
  simpa [Function.comp_def, G, conjCLE_symm_apply] using h2

/-- Preserving orientation is an open condition for injective continuous maps of open sets. -/
theorem eventually_preservesOrientationAt (hE : finrank ℝ E = 2) (hU : IsOpen U)
    (hc : ContinuousOn φ U) (hi : InjOn φ U) (hz : z ∈ U)
    (h : Surface.PreservesOrientationAt o φ z) :
    ∀ᶠ w in 𝓝 z, Surface.PreservesOrientationAt o φ w := by
  obtain ⟨A, hA, hop⟩ := preservesOrientationAt_iff.1 h
  obtain ⟨W, hW, hzW, hWU, hmaps, hGc, hGi⟩ := exists_chart_domain (I := I) hU hc hi hz
  let Λ : E ≃L[ℝ] ℂ := A.symm.toContinuousLinearEquiv
  have hop' : IsOrientationPreservingAt (Λ ∘ (extChartAt I (φ z) ∘ φ)) z := hop
  have h2 := Complex.eventually_isOrientationPreservingAt hW
    (Λ.continuous.comp_continuousOn hGc) (fun a ha b hb e => hGi ha hb (Λ.injective e)) hzW hop'
  have h3 : ∀ᶠ w in 𝓝 z, _ :=
    (hc.continuousAt (hU.mem_nhds hz)).eventually (o.locally_const (φ z))
  filter_upwards [hW.mem_nhds hzW, h2, h3] with w hw hopw hB
  obtain ⟨B, hB, hBo⟩ := hB
  let Bl : E ≃ₗ[ℝ] E := B
  refine preservesOrientationAt_iff.2 ⟨A.trans Bl.symm, ?_, ?_⟩
  · rw [orientAlong_trans, hA, ← _root_.Orientation.map_symm]
    exact (Equiv.symm_apply_eq _).2 hBo.symm
  · set x₀ := φ z with hx₀
    set x' := φ w with hx'
    let B' : E ≃L[ℝ] E := Bl.toContinuousLinearEquiv
    let T : E → E := fun v => extChartAt I x' ((extChartAt I x₀).symm v)
    have hx'₀ : x' ∈ (extChartAt I x₀).source := hmaps hw
    have hx'' : x' ∈ (extChartAt I x').source := mem_extChartAt_source x'
    set p := extChartAt I x₀ x' with hp
    have hopen : IsOpen ((extChartAt I x₀ ∘ φ) '' W) :=
      Brouwer.isOpen_image_of_injOn_of_finrank_eq (by rw [Complex.finrank_real_complex, hE])
        hW hGc hGi
    have hsub : (extChartAt I x₀ ∘ φ) '' W ⊆ (extChartAt I x₀).target := by
      rintro _ ⟨v, hv, rfl⟩
      exact (extChartAt I x₀).map_source (hmaps hv)
    have htarget : ∀ᶠ v in 𝓝 p, v ∈ (extChartAt I x₀).target :=
      mem_of_superset (hopen.mem_nhds (mem_image_of_mem _ hw)) hsub
    have hrange : range I ∈ 𝓝 p :=
      mem_of_superset htarget (extChartAt_target_subset_range x₀)
    have hT : HasFDerivAt T (tangentCoordChange I x₀ x' x') p :=
      (hasFDerivWithinAt_tangentCoordChange (I := I) ⟨hx'₀, hx''⟩).hasFDerivAt hrange
    have hd : HasFDerivAt (B' ∘ T) (ContinuousLinearMap.id ℝ E) p := by
      refine ((B' : E →L[ℝ] E).hasFDerivAt.comp p hT).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      exact (hB _).trans ((tangentCoordChange_comp (I := I) ⟨⟨hx'₀, hx''⟩, hx'₀⟩).trans
        (tangentCoordChange_self hx'₀))
    have hTc : ∀ᶠ v in 𝓝 p, ContinuousAt (B' ∘ T) v := by
      have hs : ContinuousAt (extChartAt I x₀).symm p :=
        (continuousOn_extChartAt_symm x₀).continuousAt htarget
      have hsrc : ∀ᶠ v in 𝓝 p, (extChartAt I x₀).symm v ∈ (extChartAt I x').source :=
        hs.eventually_mem ((isOpen_extChartAt_source x').mem_nhds
          (by rw [hp, (extChartAt I x₀).left_inv hx'₀]; exact hx''))
      filter_upwards [htarget.eventually_nhds, hsrc] with v hv hv'
      exact B'.continuous.continuousAt.comp
        (((continuousOn_extChartAt x').continuousAt
          ((isOpen_extChartAt_source x').mem_nhds hv')).comp
            ((continuousOn_extChartAt_symm x₀).continuousAt hv))
    have h6 := (isOrientationPreservingAt_of_hasFDerivAt_id hd hTc).conj Λ
    refine (IsOrientationPreservingAt.comp (g := Λ ∘ (extChartAt I x₀ ∘ φ)) h6 hopw).congr ?_
    filter_upwards [hW.mem_nhds hw] with v hv
    simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, B', T,
      (extChartAt I x₀).left_inv (hmaps hv)]
    simp only [Λ, LinearEquiv.coe_toContinuousLinearEquiv', LinearEquiv.trans_symm,
      LinearEquiv.trans_apply, Bl, hx']
    rfl

/-- The sign of an injective continuous map is constant on preconnected sets. -/
theorem preservesOrientationAt_of_isPreconnected (hE : finrank ℝ E = 2) (hU : IsOpen U)
    (hc : ContinuousOn φ U) (hi : InjOn φ U) {K : Set ℂ} (hK : IsPreconnected K) (hKU : K ⊆ U)
    (hz : z ∈ K) (h : Surface.PreservesOrientationAt o φ z) {w : ℂ} (hw : w ∈ K) :
    Surface.PreservesOrientationAt o φ w := by
  have hA : IsOpen {p | p ∈ U ∧ Surface.PreservesOrientationAt o φ p} :=
    isOpen_iff_mem_nhds.2 fun p hp => inter_mem (hU.mem_nhds hp.1)
      (eventually_preservesOrientationAt hE hU hc hi hp.1 hp.2)
  have hmaps : MapsTo conj (conj ⁻¹' U) U := fun _ hv => hv
  have hB : IsOpen {p | p ∈ U ∧ Surface.PreservesOrientationAt o (φ ∘ conj) (conj p)} :=
    isOpen_iff_mem_nhds.2 fun p hp => inter_mem (hU.mem_nhds hp.1)
      (Complex.continuous_conj.continuousAt.eventually
        (eventually_preservesOrientationAt hE (hU.preimage Complex.continuous_conj)
          (hc.comp Complex.continuous_conj.continuousOn hmaps)
          (hi.comp (starRingEnd ℂ).injective.injOn hmaps)
          (by rw [mem_preimage, Complex.conj_conj]; exact hp.1) hp.2))
  refine (hK.subset_left_of_subset_union hA hB ?_ ?_ ⟨z, hz, hKU hz, h⟩ hw).2
  · rw [Set.disjoint_left]
    exact fun p hp hp' => not_preservesOrientationAt_conj hp.2 hp'.2
  · intro p hp
    exact (preservesOrientationAt_or_conj hE o hU hc hi (hKU hp)).imp
      (fun h' => ⟨hKU hp, h'⟩) fun h' => ⟨hKU hp, h'⟩

end BordismPresentation
