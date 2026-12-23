/-
Smoothed coordinates and barycentric coordinates are joined by deformations.
-/
import Canon.Lemmas.Analysis.SubspaceCutoff
import Canon.Lemmas.DefectTQFT.SmoothBord.Smoothing.Growth
import Canon.Lemmas.Manifold.Largest.Linked

/-!
# From smoothed coordinates to barycentric coordinates

Two families that follow the barycentric coordinates of a `C¹` triangulation and agree near the
boundary are joined by a straight deformation.  So smoothed coordinates are joined to families that
are the barycentric coordinates near a given subcomplex inside the manifold.

## Main results

* `TriangulationB.IsOfClass.areLinked_of_followsAt`: the deformation.
* `TriangulationB.IsOfClass.exists_followsAt`: families which are the coordinates near a subcomplex.
-/

open Set Filter Topology Function AbstractSimplicialComplex
open DefectTQFT (coordinates)
open Manifold (IsLipschitzAt IsSteadyAt FollowsAt AreLinked append_zero_eq_extend)
open FieldTheoryResults.Orbifold (continuous_coordinates mem_simplex_iff)
open scoped Manifold ContDiff

namespace TriangulationB

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M} {ε : ℝ} {N : ℕ}
  {e : Fin T.numVertices → Fin N} {x : M}

/-- A union of closed simplices is closed. -/
theorem isClosed_biUnion_simplex (B : Set (Finset (Fin T.numVertices))) :
    IsClosed (⋃ s ∈ B, T.simplex s) := B.toFinite.isClosed_biUnion fun s _ => by
  rw [show T.simplex s = coordinates T ⁻¹' closedFace s from ext fun y => mem_simplex_iff]
  exact (isClosed_closedFace s).preimage continuous_coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I 1 M]

/-- **A cut-off function for a subcomplex**, which does not change in the directions of the large
coordinates. -/
theorem IsOfClass.exists_isSteadyAt (hT : T.IsOfClass I 1) (hε : 0 < ε)
    {B : Set (Finset (Fin T.numVertices))} {U : Set M} (hU : IsOpen U)
    (hBU : ⋃ s ∈ B, T.simplex s ⊆ U) :
    ∃ χ : M → ℝ, (∀ y, χ y ∈ Icc (0 : ℝ) 1) ∧ (∃ K ⊆ U, IsClosed K ∧ ∀ y ∉ K, χ y = 0) ∧
      (∀ y ∈ ⋃ s ∈ B, T.simplex s, ∀ᶠ z in 𝓝 y, χ z = 1) ∧
      ∀ y, IsSteadyAt (coordinates T) ε χ y ∧ (I.IsInteriorPoint y → IsLipschitzAt I χ y) := by
  classical
  have := T.compactSpace
  obtain ⟨d, hd, h⟩ := exists_forall_le_sum_compl hU hBU
  obtain ⟨δ, hδ, hδd, hδε⟩ : ∃ δ > 0, 2 * δ < d ∧ 2 * δ < ε :=
    ⟨min d ε / 4, by positivity, by linarith [min_le_left d ε], by linarith [min_le_right d ε]⟩
  obtain ⟨Ψ, hΨ, hΨI, hΨ0, hΨ1, hΨc⟩ := exists_contDiff_subspaceCutoff B hδ
  have hq (s : Finset (Fin T.numVertices)) : Continuous fun y => ∑ v ∈ s, coordinates T y v :=
    continuous_finsetSum _ fun v _ => (continuous_apply v).comp continuous_coordinates
  refine ⟨fun y => 1 - Ψ (coordinates T y), fun y => ⟨sub_nonneg.2 (hΨI _).2,
    sub_le_self _ (hΨI _).1⟩, ⟨⋃ s ∈ B, {y | ∑ v ∈ sᶜ, coordinates T y v ≤ 2 * δ},
      iUnion₂_subset fun s hs y hy => ?_, B.toFinite.isClosed_biUnion fun s _ =>
        isClosed_le (hq _) continuous_const, fun y hy => ?_⟩, fun y hy => ?_,
    fun y => ⟨fun c hc => ?_, fun hy => ?_⟩⟩
  · by_contra hyU
    exact (h s hs y hyU).not_gt (lt_of_le_of_lt hy hδd)
  · refine sub_eq_zero.2 (hΨ1 _ fun s hs => ?_).symm
    by_contra h
    exact hy (mem_biUnion hs (not_le.1 h).le)
  · obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
    have h0 : ∑ v ∈ sᶜ, coordinates T y v = 0 := Finset.sum_eq_zero fun v hv =>
      (mem_simplex_iff.1 hys).2 v (Finset.mem_compl.1 hv)
    filter_upwards [((hq sᶜ).tendsto y).eventually_lt_const (h0.trans_lt hδ)] with z hz
    rw [hΨ0 _ s hs hz.le, sub_zero]
  · have hev : ∀ᶠ z in 𝓝 (coordinates T y), fderiv ℝ Ψ z c = 0 := by
      have : ∀ᶠ z : Fin T.numVertices → ℝ in 𝓝 (coordinates T y), ∀ s, s ∈ B →
          (∀ v ∈ sᶜ, c v = 0) ∨ 2 * δ < ∑ v ∈ sᶜ, z v := eventually_all.2 fun s => by
        by_cases hs : ∀ v ∈ sᶜ, c v = 0
        · exact .of_forall fun _ _ => .inl hs
        · push Not at hs
          obtain ⟨v, hv, hcv⟩ := hs
          have h1 : coordinates T y v ≤ ∑ v ∈ sᶜ, coordinates T y v :=
            Finset.single_le_sum (f := coordinates T y) (fun v _ => coordinates_nonneg y v) hv
          have h2 : Continuous fun z : Fin T.numVertices → ℝ => ∑ v ∈ sᶜ, z v := by fun_prop
          exact ((h2.tendsto _).eventually_const_lt (by linarith [hc v hcv])).mono
            fun z hz _ => .inr hz
      exact this.mono fun z hz => hΨc z c hz
    obtain ⟨β, hβ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hb : ∀ᶠ z in 𝓝 y, coordinates T z ∈ Metric.ball (coordinates T y) β :=
      (continuous_coordinates.tendsto y).eventually (Metric.ball_mem_nhds _ hβ)
    filter_upwards [(continuous_fst.tendsto (y, y)).eventually hb,
      (continuous_snd.tendsto (y, y)).eventually hb] with p h1 h2 t ht hpt
    have h3 (a : ℝ) (ha : a ∈ Ico 0 t) :
        HasDerivWithinAt (fun a => Ψ (coordinates T p.1 + a • c)) 0 (Ici a) a := by
      have h4 : coordinates T p.1 + a • c ∈ Metric.ball (coordinates T y) β := by
        have := convex_ball (coordinates T y) β h1 h2 (sub_nonneg.2 ((div_le_one ht).2 ha.2.le))
          (div_nonneg ha.1 ht.le) (sub_add_cancel _ _)
        rwa [hpt, smul_add, smul_smul, div_mul_cancel₀ _ ht.ne', ← add_assoc, ← add_smul,
          sub_add_cancel, one_smul] at this
      have h5 : HasDerivAt (fun a : ℝ => coordinates T p.1 + a • c) c a := by
        simpa using ((hasDerivAt_id a).smul_const c).const_add (coordinates T p.1)
      have h6 := ((hΨ.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt a h5
      rw [hball _ h4] at h6
      exact h6.hasDerivWithinAt
    have h4 := constant_of_has_deriv_right_zero (hΨ.continuous.comp (by fun_prop)).continuousOn h3 t
      (right_mem_Icc.2 ht.le)
    rw [comp_apply, comp_apply, zero_smul, add_zero, ← hpt] at h4
    rw [h4]
  · exact (hT.isLipschitzAt_coordinates hy).comp_contDiffAt (g := fun z => 1 - Ψ z)
      (contDiff_const.sub (hΨ.of_le (by simp))).contDiffAt

/-- **A straight deformation** joins two families that follow the coordinates and agree near the
boundary, if no more than two vertices have the same number. -/
theorem IsOfClass.areLinked_of_followsAt (hT : T.IsOfClass I 1)
    (hTε : ∀ s ∈ T.complex.faces, 4 * ε * s.card ≤ 1)
    (he : ∀ i, (Finset.univ.filter fun v => e v = i).card ≤ 2) {F F' : M → Fin N → ℝ}
    (hF : ∀ x ∈ I.interior M, FollowsAt I (coordinates T) e ε F x)
    (hF' : ∀ x ∈ I.interior M, FollowsAt I (coordinates T) e ε F' x)
    (h : F' =ᶠ[𝓝ˢ (I.boundary M)] F) : AreLinked I (I.interior M) F F' := by
  have := T.compactSpace
  have hK : (interior {x | F' x = F x})ᶜ ⊆ I.interior M := fun x hx => by
    by_contra hxI
    exact hx (mem_interior_iff_mem_nhds.2 (eventually_nhdsSet_iff_forall.1 h x
      ((I.isInteriorPoint_or_isBoundaryPoint x).resolve_left hxI)))
  refine .of_forall fun k => .rel _ _ (.inl ⟨_, hK, isOpen_interior.isClosed_compl.isCompact,
    fun x hx => congrArg (Fin.append · _) (interior_subset (s := {x | F' x = F x}) (not_not.1 hx)),
    fun x hx => ?_⟩)
  have hk := Fin.castAdd_injective N k
  have h1 := (hF x (hK hx)).extend hk
  have h2 := (hF' x (hK hx)).extend hk
  simp only [append_zero_eq_extend]
  refine ⟨h1.isLipschitzAt, h2.isLipschitzAt, fun s hs => hT.isIndependentAt hTε (hK hx)
    (fun i => ?_) (h1.blend h2 (ψ := fun _ => s) (fun _ => hs)
      ⟨0, univ, univ_mem, (LipschitzWith.const s).lipschitzOnWith⟩
      fun _ _ => .of_forall fun _ _ _ _ => rfl)⟩
  by_cases hi : i ∈ range (Fin.castAdd k)
  · obtain ⟨i, rfl⟩ := hi
    simpa only [comp_apply, hk.eq_iff] using he i
  · exact (Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v _ h => hi ⟨e v, h⟩)).trans_le
      (Nat.zero_le _)

/-- **A family that follows the coordinates** can be replaced by the coordinates near a subcomplex
inside the manifold. -/
theorem IsOfClass.exists_followsAt (hT : T.IsOfClass I 1) (hε : 0 < ε)
    {B : Set (Finset (Fin T.numVertices))} (hB : ⋃ s ∈ B, T.simplex s ⊆ I.interior M)
    {F : M → Fin N → ℝ} (hF : ∀ x ∈ I.interior M, FollowsAt I (coordinates T) e ε F x) :
    ∃ F' : M → Fin N → ℝ, (∀ x ∈ I.interior M, FollowsAt I (coordinates T) e ε F' x) ∧
      F' =ᶠ[𝓝ˢ (I.boundary M)] F ∧ F' =ᶠ[𝓝ˢ (⋃ s ∈ B, T.simplex s)]
        fun y => FunOnFinite.linearMap ℝ ℝ e (coordinates T y) := by
  obtain ⟨χ, hχ, ⟨K, hKI, hK, hχ0⟩, hχ1, hχ'⟩ :=
    hT.exists_isSteadyAt hε (I.isOpen_interior one_ne_zero) hB
  refine ⟨fun y => (1 - χ y) • F y + χ y • FunOnFinite.linearMap ℝ ℝ e (coordinates T y),
    fun x hx => (hF x hx).blend (hT.followsAt_coordinates hε hx) hχ ((hχ' x).2 hx) (hχ' x).1,
    eventually_nhdsSet_iff_forall.2 fun x hx => ?_,
    eventually_nhdsSet_iff_forall.2 fun x hx => (hχ1 x hx).mono fun y hy => by simp [hy]⟩
  exact (hK.isOpen_compl.eventually_mem fun h => (ModelWithCorners.disjoint_interior_boundary
    (I := I)).le_bot ⟨hKI h, hx⟩).mono fun y hy => by simp [hχ0 y hy]

end TriangulationB
