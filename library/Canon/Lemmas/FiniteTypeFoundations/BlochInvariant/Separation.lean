/-
The cusp compactification of a structure with coordinates of its cusps is Hausdorff.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Centres
import Canon.Lemmas.Hyperbolic.CuspCompactificationSpace

/-!
# The cusp compactification is Hausdorff

Points of the manifold are separated as the group acts properly, a compact set avoids the
translates of high horoballs at a cusp, and the horoballs of different cusps are disjoint.

## Main results

* `Hyperbolic.CompleteStructure.IsCuspCoordinates.t2Space_cuspCompactification`
-/

noncomputable section

open Set Topology Matrix
open scoped MatrixGroups OnePoint

namespace Hyperbolic

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}
  {m l : Fin k → S.Γ} {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- **The cusp compactification is Hausdorff.** -/
theorem IsCuspCoordinates.t2Space_cuspCompactification (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) : T2Space (CuspCompactification S.Γ) := by
  have hsep : ∀ (x y : CuspidalHalfSpace S.Γ) (U V : Set (CuspidalHalfSpace S.Γ)), IsOpen U →
      IsOpen V → x ∈ U → y ∈ V →
      (∀ (A : SL(2, ℂ)) (hA : moebius A ∈ S.Γ), ∀ u ∈ U,
        CuspidalHalfSpace.translate A hA u ∉ V) →
      ∃ U' V' : Set (CuspCompactification S.Γ), IsOpen U' ∧ IsOpen V' ∧
        CuspCompactification.mk x ∈ U' ∧ CuspCompactification.mk y ∈ V' ∧ Disjoint U' V' := by
    intro x y U V hU hV hx hy hUV
    refine ⟨_, _, CuspCompactification.isOpenMap_mk hΓ U hU,
      CuspCompactification.isOpenMap_mk hΓ V hV, mem_image_of_mem _ hx, mem_image_of_mem _ hy,
      Set.disjoint_left.2 ?_⟩
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
    obtain ⟨A, hA, rfl⟩ := (CuspCompactification.mk_eq_mk_iff hΓ).1 he.symm
    exact hUV A hA u hu hv
  have hcusp : ∀ (x : UpperHalfSpace) (p : {p : OnePoint ℂ // IsParabolicFixedPoint S.Γ p}),
      ∃ U' V' : Set (CuspCompactification S.Γ), IsOpen U' ∧ IsOpen V' ∧
        CuspCompactification.mk (CuspidalHalfSpace.ofPoint x) ∈ U' ∧
        CuspCompactification.mk (CuspidalHalfSpace.ofCusp p) ∈ V' ∧ Disjoint U' V' := by
    intro x p
    obtain ⟨A, i, hA, hp⟩ := h.exists_centre_eq hΓ p.2
    obtain ⟨T, hT1, hT⟩ := S.exists_forall_lt_t_apply_notMem
      (by simpa using (h.linearIndependent i).ne_zero 0) (h.shift_meridian i)
      (isCompact_closedBall x 1)
    have hT0 : 0 < T := one_pos.trans_le hT1
    refine hsep _ _ (CuspidalHalfSpace.ofPoint '' Metric.ball x 1)
      (insert (CuspidalHalfSpace.ofCusp p)
        (CuspidalHalfSpace.ofPoint '' horoball (A * g i * dilationMatrix T hT0)))
      (CuspidalHalfSpace.isOpenEmbedding_ofPoint.isOpenMap _ Metric.isOpen_ball)
      (CuspidalHalfSpace.isOpen_insert_horoball _ p ?_) ⟨x, Metric.mem_ball_self one_pos, rfl⟩
      (mem_insert _ _) ?_
    · rw [moebiusAtInfinity_mul_dilationMatrix, hp]
    · rintro B hB _ ⟨u, hu, rfl⟩ (e | ⟨w, hw, e⟩)
      · exact Sum.inl_ne_inr e
      · rw [horoball_mul_dilationMatrix] at hw
        obtain ⟨q, hq, rfl⟩ := hw
        refine hT q hq ((moebius B)⁻¹ * moebius A) (S.Γ.mul_mem (S.Γ.inv_mem hB) hA) ?_
        have e' : (A * g i) • q = moebius B u := Sum.inl_injective e
        rw [mul_smul] at e'
        show (moebius B).symm (A • g i • q) ∈ _
        rw [e', IsometryEquiv.symm_apply_apply]
        exact Metric.ball_subset_closedBall hu
  refine ⟨fun z z' hne => ?_⟩
  obtain ⟨x, rfl⟩ := CuspCompactification.surjective_mk z
  obtain ⟨y, rfl⟩ := CuspCompactification.surjective_mk z'
  rcases x with x | p <;> rcases y with y | q
  · have hne' : S.proj x ≠ S.proj y := fun he => by
      obtain ⟨γ, hγ, hγy⟩ := S.proj_eq_iff_exists_apply_eq.1 he
      exact hne (((CuspCompactification.equivalence_orbitRel (Γ := S.Γ)).quot_mk_eq_iff
        _ _).2 ⟨γ⁻¹, S.Γ.inv_mem hγ, by rw [← hγy]; exact γ.symm_apply_apply y⟩)
    obtain ⟨d, hd, hle⟩ : ∃ d > 0, ∀ γ ∈ S.Γ, d ≤ dist (γ x) y := by
      obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.1
        (((S.finite_setOf_mem_dist_le y x 1).image fun γ => dist (γ x) y).isClosed.compl_mem_nhds
          (x := 0) fun ⟨γ, hγ, h0⟩ => hne' (S.proj_eq_iff_exists_apply_eq.2 ⟨γ⁻¹, S.Γ.inv_mem hγ.1,
            (congrArg (γ⁻¹ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (dist_eq_zero.1 h0).symm).trans
              (γ.symm_apply_apply x)⟩))
      refine ⟨min d 1, lt_min hd one_pos, fun γ hγ => le_of_not_gt fun hlt => ?_⟩
      exact hball (by rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg]
                      exact hlt.trans_le (min_le_left _ _))
        ⟨γ, ⟨hγ, (dist_comm _ _).trans_le (hlt.le.trans (min_le_right _ _))⟩, rfl⟩
    refine hsep _ _ (CuspidalHalfSpace.ofPoint '' Metric.ball x (d / 2))
      (CuspidalHalfSpace.ofPoint '' Metric.ball y (d / 2))
      (CuspidalHalfSpace.isOpenEmbedding_ofPoint.isOpenMap _ Metric.isOpen_ball)
      (CuspidalHalfSpace.isOpenEmbedding_ofPoint.isOpenMap _ Metric.isOpen_ball)
      ⟨x, Metric.mem_ball_self (half_pos hd), rfl⟩ ⟨y, Metric.mem_ball_self (half_pos hd), rfl⟩ ?_
    rintro B hB _ ⟨u, hu, rfl⟩ ⟨v, hv, e⟩
    have e' : v = moebius B u := Sum.inl_injective e
    have := hle _ hB
    rw [Metric.mem_ball] at hu hv
    have h1 : dist (moebius B x) (moebius B u) = dist x u := (moebius B).dist_eq x u
    have h2 := dist_triangle (moebius B x) (moebius B u) y
    rw [h1, ← e', dist_comm x u] at h2
    linarith
  · exact hcusp x q
  · obtain ⟨U, V, hU, hV, hy, hp, hUV⟩ := hcusp y p
    exact ⟨V, U, hV, hU, hp, hy, hUV.symm⟩
  · obtain ⟨A, i, hA, hp⟩ := h.exists_centre_eq hΓ p.2
    obtain ⟨B, j, hB, hq⟩ := h.exists_centre_eq hΓ q.2
    refine hsep _ _ (insert (CuspidalHalfSpace.ofCusp p)
      (CuspidalHalfSpace.ofPoint '' horoball (A * g i)))
      (insert (CuspidalHalfSpace.ofCusp q) (CuspidalHalfSpace.ofPoint '' horoball (B * g j)))
      (CuspidalHalfSpace.isOpen_insert_horoball _ p hp)
      (CuspidalHalfSpace.isOpen_insert_horoball _ q hq) (mem_insert _ _) (mem_insert _ _) ?_
    rintro C hC _ (rfl | ⟨u, hu, rfl⟩) (e | ⟨v, hv, e⟩)
    · exact hne ((CuspidalHalfSpace.mk_translate C hC _).symm.trans
        (congrArg CuspCompactification.mk e))
    · exact Sum.inl_ne_inr e
    · exact Sum.inl_ne_inr e
    · have e' : v = moebius C u := Sum.inl_injective e
      obtain ⟨q₀, hq₀, rfl⟩ := hu
      obtain ⟨q₁, hq₁, rfl⟩ := hv
      beta_reduce at e'
      have hm : moebius (B⁻¹ * C * A) ∈ S.Γ := by
        rw [map_mul, map_mul, map_inv]
        exact S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.inv_mem hB) hC) hA
      obtain ⟨rfl, -⟩ := h.eq_of_nonempty i j _ hm
        ⟨g j • q₁, ⟨g i • q₀, ⟨q₀, hq₀, rfl⟩, by
          show (B⁻¹ * C * A) • g i • q₀ = g j • q₁
          rw [mul_smul, mul_smul, ← mul_smul A]
          have e'' : (B * g j) • q₁ = C • (A * g i) • q₀ := e'
          rw [← e'', mul_smul B, inv_smul_smul]⟩, ⟨q₁, hq₁, rfl⟩⟩
      refine hne (((CuspCompactification.equivalence_orbitRel (Γ := S.Γ)).quot_mk_eq_iff
        _ _).2 ⟨B * A⁻¹, ?_, ?_⟩)
      · rw [map_mul, map_inv]
        exact S.Γ.mul_mem hB (S.Γ.inv_mem hA)
      · rw [← hp, ← hq, ← moebiusAtInfinity_mul, ← mul_assoc, inv_mul_cancel_right]

end CompleteStructure

end Hyperbolic

end
