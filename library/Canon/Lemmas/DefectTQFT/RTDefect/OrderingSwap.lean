/-
Exchanging two vertices of a positive ordering.
-/
import Canon.Triangulation.PositiveOrdering
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.OpensDiffeomorph

/-!
# Exchanging two vertices of a positive ordering

## Main results

* `DefectTQFT.RTDefect.isPositiveOrdering_neg_of_comp_swap`: exchanging two vertices after the
  first turns a positive ordering into one that is positive for the opposite orientation.
-/

open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.RTDefect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I 1 X]

/-- An ordering whose exchange of two vertices after the first is positive is positive for the
opposite orientation. -/
theorem isPositiveOrdering_neg_of_comp_swap {T : TriangulationB X}
    {o : Manifold.Orientation I X} {d : ℕ} {s : Fin (d + 1) → Fin T.numVertices} {i j : Fin d}
    (hij : i ≠ j) (h : T.IsPositiveOrdering o (s ∘ Equiv.swap i.succ j.succ)) :
    T.IsPositiveOrdering (-o) s := by
  obtain ⟨hinj, hs', F, hF, hpres⟩ := h
  have hinj' : Function.Injective s := (Equiv.injective_comp _ _).1 hinj
  have hs : Finset.univ.image s ∈ T.faces := by
    rwa [← Finset.image_image, Finset.image_univ_equiv] at hs'
  let Λ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)).toContinuousLinearEquiv
  have hΛ : ∀ (y : EuclideanSpace ℝ (Fin d)) (a : Fin d), Λ y a = y (Equiv.swap i j a) :=
    fun y a => by simp [Λ, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  have hmem : ∀ y ∈ TriangulationB.openSimplex d, Λ y ∈ TriangulationB.openSimplex d :=
    fun y hy => ⟨fun a => hΛ y a ▸ hy.1 _, by
      simp only [hΛ, Equiv.sum_comp (Equiv.swap i j) fun a => y a]
      exact hy.2⟩
  let Λ' : TriangulationB.openSimplex d → TriangulationB.openSimplex d :=
    fun t => ⟨Λ t.1, hmem _ t.2⟩
  have hdet : LinearMap.det (Λ.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) < 0 := by
    rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis,
      show LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (Λ.toLinearEquiv : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) =
          (Equiv.swap i j).permMatrix ℝ from ?_]
    · simp [Matrix.det_permutation, Equiv.Perm.sign_swap hij]
    · ext a b
      simp [LinearMap.toMatrix_apply, hΛ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
        PiLp.single_apply, eq_comm]
  have hΛd : ∀ x, MDifferentiableAt (𝓡 d) (𝓡 d) Λ x := fun x => Λ.differentiableAt.mdifferentiableAt
  have hΛ'd : ∀ t, MDifferentiableAt (𝓡 d) (𝓡 d) Λ' t := fun t => by
    have hc : ContinuousAt Λ' t :=
      ((Λ.continuous.comp continuous_subtype_val).subtype_mk _).continuousAt
    have hv := Manifold.isLocalDiffeomorph_subtype_val (n := 1) (I := 𝓡 d)
      (TriangulationB.openSimplex d) (Λ' t)
    have he : Λ' =ᶠ[nhds t] fun u => hv.localInverse (Λ u.1) :=
      (hc.eventually hv.localInverse_eventuallyEq_left).mono fun u hu => hu.symm
    refine MDifferentiableAt.congr_of_eventuallyEq ?_ he
    exact (hv.localInverse_contMDiffAt.mdifferentiableAt one_ne_zero).comp t
      ((hΛd _).comp t ((contMDiff_subtype_val (n := 1) t).mdifferentiableAt one_ne_zero))
  have hΛo : ∀ t, ((Manifold.Orientation.euclidean d).restrictOpens _).PreservesAt
      ((-Manifold.Orientation.euclidean d).restrictOpens _) Λ' t :=
    Manifold.Orientation.preserves_restrictOpens_of_comp (j := Λ) (fun _ => rfl) hΛ'd
      (fun x _ => hΛd x)
      (fun x _ => (Manifold.Orientation.euclidean_reverses_continuousLinearEquiv_iff Λ).2 hdet x)
  refine ⟨hinj', hs, F ∘ Λ', fun t => ?_, fun t => ?_⟩
  · refine (hF (Λ' t)).trans (congrArg T.toHomeomorph (Subtype.ext ?_))
    refine congrArg (fun z : stdSimplex ℝ _ => (z : _ → ℝ))
      ((stdSimplex.map_comp_apply _ s _).symm.trans (congrArg (stdSimplex.map s) ?_))
    refine stdSimplex.ext (funext fun a => ?_)
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    rw [Finset.sum_eq_single (Equiv.swap i.succ j.succ a)]
    · refine Fin.cases ?_ (fun b => ?_) a
      · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm (Fin.succ_ne_zero j).symm]
        simp [Λ', TriangulationB.barycentric, hΛ,
          Equiv.sum_comp (Equiv.swap i j) fun a => t.1 a]
        rfl
      · rw [← (Fin.succ_injective d).map_swap]
        change (Fin.cons (1 - ∑ x, Λ t.1 x) (fun b => Λ t.1 b) : Fin (d + 1) → ℝ) (Fin.succ _) =
          (Fin.cons (1 - ∑ x, t.1 x) (fun b => t.1 b) : Fin (d + 1) → ℝ) (Fin.succ b)
        simp [hΛ]
    · intro b hb hne
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      exact absurd (by rw [← hb, Equiv.swap_apply_self]) hne
    · simp
  · have hg : ((-Manifold.Orientation.euclidean d).restrictOpens _).PreservesAt (-o) F (Λ' t) :=
      Manifold.Orientation.preservesAt_neg_neg_iff.2 (hpres (Λ' t))
    refine Manifold.Orientation.PreservesAt.comp hg (hΛo t) ?_ (hΛ'd t)
    by_contra hd
    obtain ⟨A, hA, -⟩ := hpres (Λ' t)
    have h0 : A (EuclideanSpace.single i (1 : ℝ)) = 0 :=
      (hA _).trans (by rw [mfderiv_zero_of_not_mdifferentiableAt hd]; rfl)
    have : (EuclideanSpace.single i (1 : ℝ)) = 0 := A.map_eq_zero_iff.1 h0
    simpa using congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) this

end DefectTQFT.RTDefect

end
