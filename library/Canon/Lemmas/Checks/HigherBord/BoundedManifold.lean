import Canon.Bordism.Higher.BoundedManifold
import Canon.Lemmas.Bordism.Higher.EmbeddingUnique
import Canon.Lemmas.Bordism.Higher.StructureOrientation
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Manifold.OrientedDiffeomorphic

/-!
# The manifold of a bordism with coloured boundary is unique

A vertex of the bordisms with coloured boundary is a compact oriented manifold with boundary in at
most one way, up to diffeomorphisms that preserve the orientations: two embeddings with one image
differ by a diffeomorphism, and the structure of the bordism gives both orientations.

## Main results

* `Checks.BoundedManifold.diffeomorphic`
* `Checks.BoundedManifold.isOrientedManifold_iff_diffeomorphic`: the bordism is exactly the oriented
  manifolds diffeomorphic to one of them.
-/

open CategoryTheory Opposite Bundle Module HigherBord
open scoped Manifold ContDiff Simplicial

namespace Checks.BoundedManifold

variable {n : ℕ} [NeZero n] {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
    (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌}
  {W W' : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W] [CompactSpace W]
  [TopologicalSpace W'] [T2Space W'] [SecondCountableTopology W']
  [ChartedSpace (EuclideanHalfSpace n) W'] [IsManifold (𝓡∂ n) ∞ W'] [CompactSpace W']
  {o : Manifold.Orientation (𝓡∂ n) W} {o' : Manifold.Orientation (𝓡∂ n) W'}

/-- A bordism with coloured boundary is one compact oriented manifold: two such manifolds are
diffeomorphic by a diffeomorphism that preserves the orientations. -/
theorem diffeomorphic (h : PBordStrBdryGamma.IsOrientedManifold pr φ p W o)
    (h' : PBordStrBdryGamma.IsOrientedManifold pr φ p W' o') : o.Diffeomorphic o' := by
  obtain ⟨hφ, r, j, hj, hinj, hd, hrange, -, -, hor⟩ := h
  obtain ⟨-, r', j', hj', hinj', hd', hrange', -, -, hor'⟩ := h'
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_range_toInf_eq (ExtSimplex.vertex 0) hj hinj hd hj' hinj'
    hd' (hrange.symm.trans hrange')
  refine ⟨Φ, (Manifold.Orientation.preserves_iff _ _ _).2 fun w => ?_⟩
  refine ⟨(Φ.mfderivToContinuousLinearEquiv (by simp) w).toLinearEquiv, fun v => rfl, ?_⟩
  obtain ⟨b, q, hb, hfr⟩ := hor w
  obtain ⟨b', q', hb', hfr'⟩ := hor' (Φ w)
  have hjd := (hj w).mdifferentiableAt (by simp)
  have hjd' := (hj' (Φ w)).mdifferentiableAt (by simp)
  have hΦd := (Φ.contMDiff w).mdifferentiableAt (by simp)
  have hΛ : ∀ v : TangentSpace (𝓡∂ n) w,
      extendZeroProd r n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j w v) =
        extendZeroProd r' n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' (Φ w)
          (mfderiv (𝓡∂ n) (𝓡∂ n) Φ w v)) := by
    intro v
    have hc : mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) (j' ∘ Φ) w v =
        mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' (Φ w)
          (mfderiv (𝓡∂ n) (𝓡∂ n) Φ w v) := by
      rw [mfderiv_comp w hjd' hΦd]
      rfl
    rcases le_total r r' with hr | hr
    · have h1 := mfderiv_padProd_comp r' hjd v
      rw [show padProd r r' n ∘ j = j' ∘ Φ from
        funext fun x => (eq_padProd_of_toInf_eq (hΦ x)).symm] at h1
      exact (extendZeroProd_padProd hr n _).symm.trans
        (congrArg (extendZeroProd r' n) (h1.symm.trans hc))
    · have h1 := mfderiv_padProd_comp r (hjd'.comp w hΦd) v
      rw [show padProd r' r n ∘ (j' ∘ Φ) = j from
        funext fun x => (eq_padProd_of_toInf_eq (hΦ x).symm).symm] at h1
      exact (congrArg (extendZeroProd r n) h1).trans ((extendZeroProd_padProd hr n _).trans
        (congrArg (extendZeroProd r' n) hc))
  have hrot : ∀ q q', OrthonormalFrameB.proj (φ q) = OrthonormalFrameB.proj (φ q') →
      ∃ g : Matrix.orthogonalGroup (Fin n) ℝ, (g : Matrix (Fin n) (Fin n) ℝ).det = 1 ∧
        φ q' = g • φ q := by
    intro q q' hq
    obtain ⟨g, hg⟩ := hφ.1.exists_smul_eq ((hφ.2.2.2.1 q).symm.trans (hq.trans (hφ.2.2.2.1 q')))
    exact ⟨g.1, MonoidHom.mem_ker.1 g.2, by rw [← hg, hφ.2.2.2.2 g q]; rfl⟩
  obtain ⟨q₀, -, -, hG⟩ := p.2
  obtain ⟨r₀, σ, hσ⟩ := PBordStrGamma.exists_strSimplex_graphInf_eq q₀
  have hσp : p.1.2 0 ⊆ σ.graphInf := by
    rw [hG 0, hσ]
    exact Set.inter_subset_left
  change Orientation.map _ (Φ.mfderivToContinuousLinearEquiv (by simp) w).toLinearEquiv
    (o.toFun w) = o'.toFun (Φ w)
  rw [← hb, ← hb', ← Basis.orientation_map]
  refine σ.orientation_map_eq_of_mem_graphInf hrot b b' _ ((extendZeroProd r' n).comp
    (show TangentSpace (𝓡∂ n) (Φ w) →ₗ[ℝ] (Fin r' → ℝ) × (Fin n → ℝ) from
      (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' (Φ w)).toLinearMap))
    (q := q) (fun i => hσp ?_) fun i => hσp (hfr' i)
  have h := hfr i
  rw [← hΦ w] at h
  exact (congrArg (fun t => ((_, t), _) ∈ p.1.2 0) (hΛ (b i))).mp h

/-- **The oriented manifolds that a bordism with coloured boundary is** are one of them and those
diffeomorphic to it by a diffeomorphism that preserves the orientations. -/
theorem isOrientedManifold_iff_diffeomorphic
    (h : PBordStrBdryGamma.IsOrientedManifold pr φ p W o) :
    PBordStrBdryGamma.IsOrientedManifold pr φ p W' o' ↔ o.Diffeomorphic o' := by
  refine ⟨diffeomorphic h, ?_⟩
  rintro ⟨Φ, hΦ⟩
  obtain ⟨hφ, r, j, hj, hinj, hd, hrange, hbd, hbtw, hor⟩ := h
  have hj' : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ (j ∘ Φ.symm) :=
    hj.comp Φ.symm.contMDiff
  have hc : (j ∘ Φ.symm) ∘ Φ = j := funext fun w => congrArg j (Φ.symm_apply_apply w)
  have hv (w : W) (v : TangentSpace (𝓡∂ n) w) :
      mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j w v =
        mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (j ∘ Φ.symm) (Φ w)
          (mfderiv (𝓡∂ n) (𝓡∂ n) Φ w v) := by
    have h1 := mfderiv_comp w ((hj' (Φ w)).mdifferentiableAt (by simp))
      ((Φ.contMDiff w).mdifferentiableAt (by simp))
    rw [hc] at h1
    rw [h1]
    rfl
  refine ⟨hφ, r, j ∘ Φ.symm, hj', hinj.comp Φ.symm.injective, fun w' => ?_, ?_, fun w' => ?_,
    fun w' => hbtw (Φ.symm w'), fun w' => ?_⟩
  · obtain ⟨w, rfl⟩ := Φ.surjective w'
    let A := (Φ.mfderivToContinuousLinearEquiv (by simp) w).toLinearEquiv
    intro u u' huu'
    obtain ⟨v, rfl⟩ := A.surjective u
    obtain ⟨v', rfl⟩ := A.surjective u'
    exact congrArg A (hd w ((hv w v).trans (huu'.trans (hv w v').symm)))
  · rw [hrange]
    exact (Φ.symm.surjective.range_comp fun w => Total.toInf ((j w).1, (j w).2, _)).symm
  · exact ((Φ.symm.isLocalDiffeomorph w').isBoundaryPoint_iff (by simp)).trans (hbd _)
  · obtain ⟨w, rfl⟩ := Φ.surjective w'
    obtain ⟨A, hA, hAo⟩ := (Manifold.Orientation.preserves_iff _ _ _).1 hΦ w
    obtain ⟨b, q, hb, hfr⟩ := hor w
    refine ⟨b.map A, q, ?_, fun i => ?_⟩
    · rw [Basis.orientation_map, hb]
      exact hAo
    · have h1 := hfr i
      rw [hv w (b i), ← hA (b i), ← congrFun hc w] at h1
      rw [Basis.map_apply]
      exact h1

end Checks.BoundedManifold
