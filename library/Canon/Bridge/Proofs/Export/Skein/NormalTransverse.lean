/-
Normal position of the shadow of a tangle, read on a triangulation with characteristic maps.
-/
import Canon.Bridge.Proofs.MullerSkein.Triangulation
import Canon.Export.Skein.NormalLink
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.BackPiece

/-!
# Transverse tangles without back pieces

The two conditions on the middle curves of a link in normal position give the conditions on the
shadow of a tangle that the trace needs: a shadow tangent to no curve inside an edge crosses the
edges transversally, and when no part of it runs through a triangle back to the side that it left,
the tangle has no back piece.

## Main results

* `Export.isTransverseTangle_of_forall_not_tangent`
* `Export.not_isBackPiece_of_forall_ne`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Export

variable {M : Canon.MarkedSurface}

/-- Through an inner point of an ideal arc there is a curve in the open arc with any prescribed
multiple of the velocity of the arc. -/
theorem exists_curve_inner_velocity (a : Canon.IdealArc M) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (r : ℝ) :
    ∃ γ : ℝ → M.carrier, γ 0 = a s ∧ (∀ u, γ u ∈ a.inner) ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ 0 ∧
      planeVelocity γ univ 0 =
        r • (Canon.curveVelocity (𝓡∂ 2) a.toFun s : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ∀ x, |x| ≤ ε → s + x ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨min s (1 - s) / 2, by linarith [lt_min hs.1 (sub_pos.2 hs.2)], fun x hx => ?_⟩
    have h := abs_le.1 hx
    constructor <;> linarith [min_le_left s (1 - s), min_le_right s (1 - s), hs.1, hs.2]
  let g : ℝ → ℝ := fun u => s + ε * Real.sin (r / ε * u)
  have hg0 : g 0 = s := by simp [g]
  have hg : HasDerivAt g r 0 := by
    have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (r / ε)).sin).const_mul ε).const_add s
    simp only [id, mul_zero, Real.cos_zero, one_mul, mul_one] at h
    rwa [mul_div_cancel₀ r hε.ne'] at h
  have hgm : ∀ u, g u ∈ Ioo (0 : ℝ) 1 := fun u => hε' _ (by
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _))
  have ha : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) a.toFun (g 0) := by
    rw [hg0]
    exact (a.contMDiffOn.contMDiffAt (Ioo_mem_nhds hs.1 hs.2)).mdifferentiableAt (by simp)
  have hgd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g 0 := hg.differentiableAt.mdifferentiableAt
  refine ⟨a.toFun ∘ g, congrArg a.toFun hg0, fun u => mem_image_of_mem _ (hgm u),
    ha.comp 0 hgd, ?_⟩
  rw [planeVelocity, mfderivWithin_univ, mfderiv_comp 0 ha hgd, mfderiv_eq_fderiv]
  show mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) a.toFun (g 0) (fderiv ℝ g 0 (1 : ℝ)) = _
  rw [show fderiv ℝ g 0 (1 : ℝ) = r • (1 : ℝ) by rw [hg.hasFDerivAt.fderiv]; simp]
  refine ((mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) a.toFun (g 0)).map_smul r (1 : ℝ)).trans ?_
  rw [hg0]
  rfl

/-- A tangle whose shadow has, at no time over an interior edge, the velocity of a curve inside
that edge crosses the edges transversally. -/
theorem isTransverseTangle_of_forall_not_tangent (T : Canon.IdealTriangulation M)
    (α : Canon.Skein.Tangle M.punctured)
    (h : ∀ c, ∀ t ∈ Canon.Skein.times c, ∀ e, (T.edge e).IsInterior →
      α.strandShadow c t ∈ (T.edge e).inner →
        ¬∃ γ : ℝ → M.carrier, γ 0 = α.strandShadow c t ∧ (∀ u, γ u ∈ (T.edge e).inner) ∧
          MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ 0 ∧
          planeVelocity γ univ 0 =
            planeVelocity (α.strandShadow c) (Canon.Skein.times c) t) :
    T.IsTransverseTangle α := by
  intro c t ht e he hm
  obtain ⟨s, hs, hse⟩ := hm
  by_contra hc
  obtain ⟨r, hr⟩ : ∃ r : ℝ,
      r • (Canon.curveVelocity (𝓡∂ 2) (T.edge e).toFun s : EuclideanSpace ℝ (Fin 2)) =
        Canon.curveVelocity (𝓡∂ 2) (α.strandShadow c) t := by
    by_contra hne
    push Not at hne
    exact hc ⟨s, hs, hse, (LinearIndependent.pair_iff' ((T.edge e).immersion s hs)).2 hne⟩
  obtain ⟨γ, h0, hγ, hd, hv⟩ := exists_curve_inner_velocity (T.edge e) hs r
  refine h c t ht e he ⟨s, hs, hse⟩ ⟨γ, h0.trans hse, hγ, hd, ?_⟩
  have hn : Canon.Skein.times c ∈ 𝓝 t :=
    mem_of_superset ((Canon.Skein.isOpen_innerTimes c).mem_nhds
      (Canon.IdealTriangulation.mem_innerTimes_of_isInterior ht he ⟨s, hs, hse⟩))
      (Canon.Skein.innerTimes_subset_times c)
  rw [hv, hr, planeVelocity, mfderivWithin_of_mem_nhds hn]
  rfl

variable {F E : Type*}

/-- On a triangulation whose faces are the characteristic maps of an ideal triangulation of the
complement of the marked points, a tangle without a part that runs through a triangle back to
the side that it left has no back piece. -/
theorem not_isBackPiece_of_forall_ne (Δ : Surface.IdealTriangulation M.punctured F E)
    (T : Canon.IdealTriangulation M) (eF : Fin T.numFaces → F)
    (hface : ∀ f, T.face f = Δ.markedFace (eF f)) (α : Canon.Skein.Tangle M.punctured)
    (h : ∀ g c (u v : ℝ) (η : unitInterval → Surface.idealTriangle) (k l : Fin 3),
      u < v → Icc u v ⊆ Canon.Skein.times c → Continuous η →
      (∀ τ, τ ≠ 0 → τ ≠ 1 → ∀ i, 0 < (η τ : Fin 3 → ℝ) i) →
      (∀ τ : unitInterval, (Δ.faceMap g (η τ) : M.carrier) =
        α.strandShadow c (u + τ * (v - u))) →
      (η 0 : Fin 3 → ℝ) (k + 2) = 0 → (η 1 : Fin 3 → ℝ) (l + 2) = 0 → k ≠ l) :
    ∀ c a b p z, ¬T.IsBackPiece α c a b p z := by
  rintro c a b ⟨f, k⟩ z hz
  let w : unitInterval → ℝ := fun τ => a + τ * (b - a)
  have hab := hz.lt
  have hw : ∀ τ, w τ ∈ Icc a b := fun τ => by
    constructor <;> nlinarith [τ.2.1, τ.2.2]
  have hwo : ∀ τ : unitInterval, τ ≠ 0 → τ ≠ 1 → w τ ∈ Ioo a b := fun τ h0 h1 => by
    have h0' : (0 : ℝ) < τ := lt_of_le_of_ne τ.2.1 fun h => h0 (Subtype.ext h.symm)
    have h1' : (τ : ℝ) < 1 := lt_of_le_of_ne τ.2.2 fun h => h1 (Subtype.ext h)
    constructor <;> nlinarith
  have hend : ∀ x ∈ Canon.stdTriangleSide k,
      Surface.planeToTriangle x ∈ Surface.idealTriangle ∧
        Surface.planeToTriangle x (k + 2) = 0 := by
    rw [← Surface.image_planeSide]
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨Surface.IdealTriangulation.planeSide_mem k ht, ?_⟩
    rw [Surface.planeToTriangle_planeSide, Surface.sideAt_add_two]
  have hw0 : w 0 = a := by simp [w]
  have hw1 : w 1 = b := by simp [w]
  have hmem : ∀ τ, Surface.planeToTriangle (z (w τ)) ∈ Surface.idealTriangle := fun τ => by
    by_cases h0 : τ = 0
    · rw [h0, hw0]
      exact (hend _ hz.left_side).1
    by_cases h1 : τ = 1
    · rw [h1, hw1]
      exact (hend _ hz.right_side).1
    exact Surface.planeToTriangle_mem_of_pos
      (Surface.mem_stdTriangleInterior_iff.1 (hz.mapsTo (hwo τ h0 h1)))
  have hwc : Continuous w := by fun_prop
  refine h (eF f) c a b (fun τ => ⟨_, hmem τ⟩) k k hab
    (Canon.IdealTriangulation.isPreconnected_times c |>.Icc_subset hz.left_mem hz.right_mem)
    ((Surface.continuous_planeToTriangle.comp
      (hz.continuousOn.comp_continuous hwc hw)).subtype_mk _)
    (fun τ h0 h1 => Surface.mem_stdTriangleInterior_iff.1 (hz.mapsTo (hwo τ h0 h1)))
    (fun τ => ?_) ?_ ?_ rfl
  · exact (Δ.markedFace_of_mem (eF f) (hmem τ)).symm.trans
      ((congrFun (hface f) _).symm.trans (hz.face_eq (w τ) (hw τ)))
  · show Surface.planeToTriangle (z (w 0)) (k + 2) = 0
    rw [hw0]
    exact (hend _ hz.left_side).2
  · show Surface.planeToTriangle (z (w 1)) (k + 2) = 0
    rw [hw1]
    exact (hend _ hz.right_side).2

end Export
