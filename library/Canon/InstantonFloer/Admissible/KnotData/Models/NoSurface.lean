import Canon.InstantonFloer.Admissible.KnotData
import Canon.Lemmas.InstantonFloer.Admissible.OperatorLaws

/-!
# Knots that bound no surface

The instanton homology of a knot that bounds no surface is not split into summands: all of it has
the degree zero.
-/

noncomputable section

namespace Supplements

open scoped Manifold ContDiff
open Module InstantonFloer InstantonFloer.Admissible

/-- The operator of the empty surface, given by the constant map `-1`, is zero. -/
theorem mu_eq_zero_of_map_eq {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 3) M} {w : Set M} {a : FloerData o w} (d : OrientationData a)
    (e : Nonempty (Closed.OrientedFrame o)) {R : FibreSurface (𝓡 3) M} (hR : ∀ p, R.map p = -1) :
    d.mu R = 0 := by
  obtain ⟨S, hS⟩ : ∃ S : FibreSurface (𝓡 3) M, ∀ p, S.map p = Complex.I :=
    ⟨.ofMap (θ := fun _ => Complex.I) contMDiff_const (fun _ => by simp)
      fun _ h => absurd (congrArg Complex.re h) (by simp), fun _ => rfl⟩
  have h1 : d.mu R = d.mu S + d.mu S := d.mu_add e fun p => by
    rw [hR, hS, Complex.I_mul_I]
  have h2 : d.mu R = d.mu S := d.mu_eq_of_exp e (f := fun _ => Real.pi / 2) contMDiff_const
    fun p => by
      rw [hR, hS]
      push_cast
      rw [Complex.exp_pi_div_two_mul_I, Complex.I_mul_I]
  rw [h2] at h1 ⊢
  exact left_eq_add.1 h1

variable {Z : Type*} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {K : Knot.Link (𝓡 3) Z 1} {oZ : Manifold.Orientation (𝓡 3) Z}

/-- **The homology of a knot that bounds no surface** has one summand, in the degree zero. -/
theorem khi_of_forall_not_isSeifertSurface (D : KnotData K oZ)
    (e : Nonempty (Closed.OrientedFrame D.geometry.orientation))
    (h : ∀ F, ¬ Knot.IsSeifertSurface K F) :
    D.orientations.mu D.cappedSurface = 0 ∧ D.khi 0 = D.knotHomology ∧ ∀ i ≠ 0, D.khi i = ⊥ := by
  have h0 : D.orientations.mu D.cappedSurface = 0 :=
    mu_eq_zero_of_map_eq _ e (D.geometry.eq_empty h).2
  have h1 : End.maxGenEigenspace (0 : End ℂ D.orientations.homology) 0 = ⊤ :=
    eq_top_iff.2 fun x _ => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp⟩
  refine ⟨h0, ?_, fun i hi => ?_⟩ <;> rw [KnotData.khi, doubledEigenPart, h0]
  · rw [Int.cast_zero, mul_zero]
    exact inf_eq_left.2 (le_top.trans h1.ge)
  · have h2 := End.disjoint_genEigenspace (0 : End ℂ D.orientations.homology)
      (show 2 * (i : ℂ) ≠ 0 by simp [hi]) ⊤ ⊤
    exact eq_bot_iff.2 (inf_le_right.trans (disjoint_top.1 (h1 ▸ h2)).le)

end Supplements

end
