/-
The lifts of an idealization, completed at the corners.
-/
import Canon.Hyperbolic.BlochInvariant
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.CuspBalls
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Topology.OrbitLimit
import Canon.Lemmas.Topology.SimplexCorners

/-!
# The completed lifts of an idealization

The lifts of the tetrahedra of an idealization are given away from the corners. If the map to the
cusp compactification is continuous, they extend to the corners, with values in hyperbolic space
completed by the parabolic fixed points: near a corner the lift comes near to one orbit, hence to
one point of it, since the horoballs at a parabolic fixed point are moved only by the elements that
fix the point, and these leave them as they are.

## Main definitions and results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.exists_tendsto_ofPoint`
* `Hyperbolic.CompleteStructure.IsCuspCoordinates.closedLift`
-/

noncomputable section

open Set Filter Topology CuspChains
open scoped MatrixGroups OnePoint

namespace Hyperbolic

/-- Points of hyperbolic space that tend to a parabolic fixed point in the horoball topology tend to
it as a point at infinity. -/
theorem CuspidalHalfSpace.tendsto_idealNhds {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    {p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}} {α : Type*} {l : Filter α}
    {s : α → UpperHalfSpace} (h : Tendsto (fun a => ofPoint (Γ := Γ) (s a)) l (𝓝 (ofCusp p))) :
    Tendsto s l (idealNhds p.1) := by
  obtain ⟨A, hA⟩ := exists_moebiusAtInfinity_infty_eq p.1
  have ht : Tendsto (fun a => (A⁻¹ • s a).t) l atTop := by
    refine tendsto_atTop.2 fun c => ?_
    have hc : 0 < max c 1 := by positivity
    filter_upwards [h ((isOpen_insert_horoball (A * dilationMatrix (max c 1) hc) p
      ((moebiusAtInfinity_mul_dilationMatrix _ _ _).trans hA)).mem_nhds (mem_insert _ _))] with a ha
    obtain ha | ⟨x, hx, hxa⟩ := ha
    · exact (Sum.inl_ne_inr ha).elim
    · rw [horoball_mul_dilationMatrix] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      rw [← Sum.inl_injective hxa, inv_smul_smul]
      exact (le_max_left c 1).trans (le_of_lt hq)
  rw [← hA]
  exact ((tendsto_smul_idealNhds A ∞).comp (tendsto_idealNhds_infty_of_t ht)).congr fun a =>
    smul_inv_smul A (s a)

namespace CompleteStructure.IsCuspCoordinates

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **Small neighbourhoods in the completed space.** Every point has arbitrarily small ones that
meet their translates only by the elements that fix the point, and these leave them as they are. -/
theorem exists_invariant_nhd (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) :
    letI := cuspAction hΓ
    ∀ y : (h.ballSystem hΓ).Hat, ∀ N ∈ 𝓝 y, ∃ U ⊆ N, IsOpen U ∧ y ∈ U ∧
      ∀ γ : S.Γ, ∀ x ∈ U, γ • x ∈ U → γ • y = y ∧ ∀ x ∈ U, γ • x ∈ U := by
  let _ := cuspAction hΓ
  rintro (y | p) N hN <;> obtain ⟨O, hON, hO, hyO⟩ := mem_nhds_iff.1 hN
  · obtain ⟨V, hV, hyV, hinj⟩ := S.proj_isCoveringMap.isLocalHomeomorph.isLocallyInjective y
    have hincl := (h.ballSystem hΓ).isOpenEmbedding_incl
    refine ⟨(h.ballSystem hΓ).incl '' (V ∩ (h.ballSystem hΓ).incl ⁻¹' O),
      (image_subset_iff.2 inter_subset_right).trans hON,
      hincl.isOpenMap _ (hV.inter (hO.preimage hincl.continuous)), ⟨y, ⟨hyV, hyO⟩, rfl⟩, ?_⟩
    rintro γ _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    obtain rfl : x' = γ • x := Sum.inl_injective e
    have hγ : γ = 1 := Subtype.ext (S.free γ.1 γ.2 x (hinj hx'.1 hx.1
      (S.proj_eq_iff_exists_apply_eq.2 ⟨γ.1, γ.2, rfl⟩)))
    subst hγ
    exact ⟨one_smul _ _, fun x hx => (one_smul S.Γ x).symm ▸ hx⟩
  · obtain ⟨A, hA, hAO⟩ := hO.2 p hyO
    obtain ⟨c, -, hAc⟩ := exists_horoball_eq_of_infty_eq (hA.trans (h.coord_infty hΓ p).symm)
    set T := max c 1
    have hT : 1 ≤ T := le_max_right c 1
    refine ⟨insert ((h.ballSystem hΓ).ideal p) ((h.ballSystem hΓ).incl '' h.above hΓ T p),
      insert_subset (hON hyO) ?_, ?_, mem_insert _ _, ?_⟩
    · rintro _ ⟨x, ⟨q, hq, rfl⟩, rfl⟩
      exact hON (hAO (hAc ▸ ⟨q, (le_max_left c 1).trans_lt hq, rfl⟩))
    · have := CuspidalHalfSpace.isOpen_insert_horoball
        (h.coord hΓ p * dilationMatrix T (one_pos.trans_le hT)) p
        ((moebiusAtInfinity_mul_dilationMatrix _ _ _).trans (h.coord_infty hΓ p))
      rw [horoball_mul_dilationMatrix] at this
      exact (h.hatHomeomorph hΓ).continuous.isOpen_preimage _ this
    · intro γ x hx hγx
      have hp : γ • p = p := by
        obtain rfl | ⟨x, hx, rfl⟩ := hx
        · obtain e | ⟨x, -, e⟩ := hγx
          exacts [Sum.inr_injective e, (Sum.inl_ne_inr e).elim]
        · obtain e | ⟨x', hx', e⟩ := hγx
          · exact (Sum.inl_ne_inr e).elim
          · obtain rfl : x' = γ • x := Sum.inl_injective e
            exact h.eq_of_mem_above hΓ hT hT ((h.smul_mem_above hΓ T γ p x).2 hx) hx'
      refine ⟨congrArg Sum.inr hp, ?_⟩
      rintro _ (rfl | ⟨x, hx, rfl⟩)
      · exact Or.inl (congrArg Sum.inr hp)
      · exact Or.inr ⟨γ • x, hp ▸ (h.smul_mem_above hΓ T γ p x).2 hx, rfl⟩

/-- **A lift whose image tends to a point tends to a point over it**, at a corner of a simplex. -/
theorem exists_tendsto_ofPoint (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    {L : stdSimplex ℝ (Fin 4) → UpperHalfSpace}
    (hL : ContinuousOn L {x | ∀ i, x ≠ stdSimplex.vertex i}) {i : Fin 4} {y : CuspidalHalfSpace S.Γ}
    (hy : Tendsto (fun x => CuspCompactification.mk (CuspidalHalfSpace.ofPoint (Γ := S.Γ) (L x)))
      (𝓝[≠] stdSimplex.vertex i) (𝓝 (CuspCompactification.mk y))) :
    ∃ z, CuspCompactification.mk z = CuspCompactification.mk y ∧
      Tendsto (fun x => CuspidalHalfSpace.ofPoint (L x)) (𝓝[≠] stdSimplex.vertex i) (𝓝 z) := by
  let _ := cuspAction hΓ
  let e := h.hatHomeomorph hΓ
  have hnear (U) (hU : U ∈ 𝓝 (e.symm y)) : ∀ᶠ x in 𝓝[≠] stdSimplex.vertex i,
      ∃ γ : S.Γ, γ • (h.ballSystem hΓ).incl (L x) ∈ U := by
    filter_upwards [hy ((CuspCompactification.isOpenMap_mk hΓ _ (e.isOpenMap _
      isOpen_interior)).mem_nhds (mem_image_of_mem _ ⟨_, mem_interior_iff_mem_nhds.2 hU,
        e.apply_symm_apply y⟩))] with x ⟨_, ⟨u, hu, rfl⟩, hux⟩
    obtain ⟨A, hA, hAu⟩ := (CuspCompactification.mk_eq_mk_iff hΓ).1 hux.symm
    have hu' : (⟨moebius A, hA⟩ : S.Γ) • (h.ballSystem hΓ).incl (L x) = u := e.injective hAu
    exact ⟨_, hu' ▸ interior_subset hu⟩
  obtain ⟨γ, hγ⟩ := exists_tendsto_smul_of_forall_eventually (h.exists_invariant_nhd hΓ (e.symm y))
    (fun A => stdSimplex.exists_isPreconnected_punctured) (stdSimplex.eventually_ne_vertex i)
    ((h.ballSystem hΓ).isOpenEmbedding_incl.continuous.comp_continuousOn hL) hnear
  exact ⟨e (γ • e.symm y), h.hatProj_smul hΓ γ (e.symm y), (e.continuous.tendsto _).comp hγ⟩

variable {K : OrderedGluing} {φ : K.Space → CuspCompactification S.Γ}

/-- The lifts of an idealization of a continuous map extend to the corners. -/
theorem exists_closedLift (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hφ : Continuous φ) (D : IdealizationData S.Γ K φ) (t : Fin K.numTet) :
    ∃ L : C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace S.Γ),
      (∀ x, (∀ i, x ≠ stdSimplex.vertex i) → L x = CuspidalHalfSpace.ofPoint (D.lift t x)) ∧
        ∀ x, CuspCompactification.mk (L x) = φ (K.toSpace t x) := by
  have ht : Continuous (K.toSpace t) := continuous_quot_mk.comp (Continuous.prodMk_right t)
  choose y hy using fun i =>
    CuspCompactification.surjective_mk (φ (K.toSpace t (stdSimplex.vertex i)))
  choose z hz hzt using fun i =>
    h.exists_tendsto_ofPoint hΓ (D.continuousOn_lift t) (i := i) (y := y i) <| by
      rw [hy]
      refine (((hφ.comp ht).tendsto _).mono_left nhdsWithin_le_nhds).congr' ?_
      exact (stdSimplex.eventually_ne_vertex i).mono fun x hx => (D.lift_spec t x hx).symm
  obtain ⟨L, hL, hLv⟩ := stdSimplex.exists_continuousMap_eq
    (CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous.comp_continuousOn (D.continuousOn_lift t))
    hzt
  refine ⟨L, hL, fun x => ?_⟩
  by_cases hx : ∀ i, x ≠ stdSimplex.vertex i
  · rw [hL x hx]
    exact D.lift_spec t x hx
  · push Not at hx
    obtain ⟨i, rfl⟩ := hx
    rw [hLv, hz, hy]

/-- The lifts of the closed tetrahedra of an idealization of a continuous map. -/
def closedLift (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (hφ : Continuous φ)
    (D : IdealizationData S.Γ K φ) (t : Fin K.numTet) :
    C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace S.Γ) :=
  (h.exists_closedLift hΓ hφ D t).choose

/-- They extend the lifts of the idealization. -/
theorem closedLift_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (hφ : Continuous φ)
    (D : IdealizationData S.Γ K φ) (t : Fin K.numTet) (x : stdSimplex ℝ (Fin 4))
    (hx : ∀ i, x ≠ stdSimplex.vertex i) :
    h.closedLift hΓ hφ D t x = CuspidalHalfSpace.ofPoint (D.lift t x) :=
  (h.exists_closedLift hΓ hφ D t).choose_spec.1 x hx

/-- They are lifts. -/
theorem mk_closedLift (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (hφ : Continuous φ)
    (D : IdealizationData S.Γ K φ) (t : Fin K.numTet) (x : stdSimplex ℝ (Fin 4)) :
    CuspCompactification.mk (h.closedLift hΓ hφ D t x) = φ (K.toSpace t x) :=
  (h.exists_closedLift hΓ hφ D t).choose_spec.2 x

/-- There is no other extension. -/
theorem eq_closedLift (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b) (hφ : Continuous φ)
    (D : IdealizationData S.Γ K φ) (t : Fin K.numTet)
    {L : C(stdSimplex ℝ (Fin 4), CuspidalHalfSpace S.Γ)}
    (hL : ∀ x, (∀ i, x ≠ stdSimplex.vertex i) → L x = CuspidalHalfSpace.ofPoint (D.lift t x)) :
    L = h.closedLift hΓ hφ D t :=
  DFunLike.coe_injective (Continuous.ext_on (stdSimplex.dense_ne_vertex 2) L.continuous
    (map_continuous _) fun x hx => (hL x hx).trans (h.closedLift_eq hΓ hφ D t x hx).symm)

/-- A corner that goes to a parabolic fixed point has it as its point at infinity. -/
theorem point_eq_of_closedLift_eq (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (hφ : Continuous φ) (D : IdealizationData S.Γ K φ) (t : Fin K.numTet) (i : Fin 4)
    (p : S.Cusp) (hp : h.closedLift hΓ hφ D t (stdSimplex.vertex i) = CuspidalHalfSpace.ofCusp p) :
    D.point t i = p.1 := by
  have hlim : Tendsto (fun x => CuspidalHalfSpace.ofPoint (Γ := S.Γ) (D.lift t x))
      (𝓝[≠] stdSimplex.vertex i) (𝓝 (CuspidalHalfSpace.ofCusp p)) := by
    rw [← hp]
    refine (((h.closedLift hΓ hφ D t).continuous.tendsto _).mono_left nhdsWithin_le_nhds).congr' ?_
    exact (stdSimplex.eventually_ne_vertex i).mono (h.closedLift_eq hΓ hφ D t)
  obtain hi | ⟨q, hq⟩ := D.tendsto_lift t i
  · exact eq_of_tendsto_idealNhds hi (CuspidalHalfSpace.tendsto_idealNhds hlim)
  · have := tendsto_nhds_unique hlim
      ((CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous.tendsto q).comp hq)
    exact (Sum.inr_ne_inl this).elim

end CompleteStructure.IsCuspCoordinates

end Hyperbolic

end
