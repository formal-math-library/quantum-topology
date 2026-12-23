/-
The Seifert surfaces in space from which Seifert matrices are read are embedded oriented surfaces.
-/
import Canon.Lemmas.Knot.SpanBordism
import Canon.Lemmas.Manifold.HalfSpaceImmersion
import Canon.Topology.Knot.Seifert.ArfOfLink

/-!
# Seifert surfaces in space as embedded surfaces

The surfaces of a link in `ℝ³` for which Seifert matrices are defined are subsets of `ℝ³` with a
normal field.  They have the structure of a smooth surface with boundary and an orientation for
which the inclusion is a Seifert surface in the sense of the Arf invariant.

## Main result

* `Checks.ArfLink.exists_isOrientedSeifertSurface`
-/

open Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.ArfLink

/-- A vector that points inward at a point of a surface with boundary is the velocity of a curve in
the surface. -/
theorem exists_hasDerivWithinAt_of_isOutwardPointing {S V : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [NormedAddCommGroup V] [NormedSpace ℝ V] {f : S → V}
    {p : S} (hf : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, V) f p) {v : TangentSpace (𝓡∂ 2) p}
    (hv : Manifold.IsOutwardPointing (𝓡∂ 2) p v) :
    ∃ γ : ℝ → S, γ 0 = p ∧
      HasDerivWithinAt (f ∘ γ) (-(mfderiv (𝓡∂ 2) 𝓘(ℝ, V) f p v : V)) (Ici 0) 0 := by
  obtain ⟨-, ε, hε, h⟩ := hv
  let w : EuclideanSpace ℝ (Fin 2) := v
  let φ := extChartAt (𝓡∂ 2) p
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] V := mfderiv (𝓡∂ 2) 𝓘(ℝ, V) f p
  refine ⟨fun s => φ.symm (φ p - s • w), ?_, ?_⟩
  · show φ.symm (φ p - (0 : ℝ) • w) = p
    rw [zero_smul, sub_zero]
    exact extChartAt_to_inv p
  have h1 : HasFDerivWithinAt (f ∘ φ.symm) A (range (𝓡∂ 2)) (φ p) := hf.hasMFDerivAt.2
  have h2 : HasDerivWithinAt (fun s : ℝ => φ p - s • w) (-w) (Ico 0 ε) 0 := by
    simpa using ((hasDerivWithinAt_id (0 : ℝ) (Ico 0 ε)).smul_const w).const_sub (φ p)
  have h3 : MapsTo (fun s : ℝ => φ p - s • w) (Ico 0 ε) (range (𝓡∂ 2)) := by
    rintro s ⟨hs, hsε⟩
    rcases hs.eq_or_lt with rfl | hs
    · show φ p - (0 : ℝ) • w ∈ _
      rw [zero_smul, sub_zero]
      exact extChartAt_target_subset_range p (mem_extChartAt_target p)
    · exact interior_subset (h s hs hsε)
  have h4 := HasFDerivWithinAt.comp_hasDerivWithinAt_of_eq (x := (0 : ℝ)) (hst := h3) h1 h2
    (by simp)
  rw [show A (-w) = -A w from map_neg A w] at h4
  exact h4.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hε)

/-- The determinant of three vectors of space changes its sign when the first two are exchanged. -/
private theorem det_cons_eq {k : ℕ} (h : 3 = k + 1) (a c d : EuclideanSpace ℝ (Fin 3))
    {v : Fin k → EuclideanSpace ℝ (Fin 3)} (hc : ∀ j : Fin k, (j : ℕ) = 0 → v j = c)
    (hd : ∀ j : Fin k, (j : ℕ) = 1 → v j = d) :
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr h)).det (Fin.cons a v) =
      (Matrix.of ![(-c).ofLp, a.ofLp, d.ofLp]).det := by
  obtain rfl : k = 2 := by omega
  have h1 : (Fin.cons a v : Fin 3 → EuclideanSpace ℝ (Fin 3)) 1 = v 0 := rfl
  have h2 : (Fin.cons a v : Fin 3 → EuclideanSpace ℝ (Fin 3)) 2 = v 1 := rfl
  rw [← hc 0 rfl, ← hd 1 rfl, Basis.det_reindex, Basis.det_apply, Matrix.det_fin_three,
    Matrix.det_fin_three]
  simp [Basis.toMatrix_apply, h1, h2]
  ring

/-- **Seifert surfaces in space.**  A surface in `ℝ³` from which Seifert matrices of a link are read
has a smooth structure and an orientation with which its inclusion is a Seifert surface. -/
theorem exists_isOrientedSeifertSurface {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {F : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hF : Knot.IsSeifertMatrix.IsOrientedSurface L F ν) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F)
      (o : Manifold.Orientation (𝓡∂ 2) F),
      SeifertArf.IsOrientedSeifertSurface L o fun x : F => x.1 := by
  obtain ⟨⟨g, hg⟩, hF1, hF2, hν, hν1, hγ⟩ := hF
  have := hg.compactSpace
  have := hg.connectedSpace
  have hs : Knot.IsOrientedSpan L F ν := ⟨isCompact_iff_compactSpace.2 ‹_›,
    isConnected_iff_connectedSpace.2 ‹_›, hF1, hF2, hν.continuous.continuousOn, hν1,
    fun γ w h1 h2 => (hγ γ w h1 h2).1⟩
  obtain ⟨cs, hm, hsd, hinj, hbd⟩ := Knot.exists_chartedSpace_of_isSurfaceAt hF1 hF2
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)) + 1)) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr (by simp))
  refine ⟨cs, hm, Manifold.Orientation.ofTransverse b (hsd.contMDiff.of_le (by simp))
    (hν.continuous.comp continuous_subtype_val) hinj (hs.notMem_range_mfderiv hsd),
    inferInstance, inferInstance, Manifold.HalfSpace.isSmoothEmbedding_of_injective_mfderiv
      (by simp) hsd.contMDiff Subtype.val_injective hinj, ?_, ?_⟩
  · rw [hbd]
    exact (Subtype.image_preimage_coe _ _).trans (inter_eq_right.2 hs.carrier_subset)
  · intro x i t e hx ho hL
    obtain ⟨γ, hγ0, hγd⟩ := exists_hasDerivWithinAt_of_isOutwardPointing
      (hsd.contMDiff.mdifferentiable (by simp) x) ho
    have h1 := (hγ _ _ (fun s _ => (γ s).2) hγd).2 i t (by simpa [hγ0] using hx)
    rw [hγ0] at h1
    let r := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm
    have hr (j) : e.reindex r j = e (r.symm j) := e.reindex_apply r j
    have hne := Manifold.alternatingMap_apply_basis_ne_zero (e.reindex r)
      (Manifold.transverseForm_ne_zero (I := 𝓡∂ 2) b (N := fun y : F => ν y) (hinj x)
        (hs.notMem_range_mfderiv hsd x))
    refine Manifold.rayOfNeZero_eq_of_mul_pos (e.reindex r) _ _ ?_
    rw [Basis.det_self, one_mul]
    refine lt_of_le_of_ne (h1.trans_eq (det_cons_eq _ _ _ _ (fun j hj => ?_) fun j hj => ?_).symm)
      hne.symm
    · rw [hr, show r.symm j = 0 from Fin.ext hj]
      rfl
    · rw [hr, show r.symm j = 1 from Fin.ext hj]
      exact hL.trans (by rw [mfderiv_eq_fderiv]; rfl)

end Checks.ArfLink

end
