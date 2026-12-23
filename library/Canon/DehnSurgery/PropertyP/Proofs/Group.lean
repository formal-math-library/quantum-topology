/-
Representations of the fundamental group of a filling as representations of the knot group.
-/
import Canon.DehnSurgery.Knot
import Canon.Lemmas.DehnSurgery.KnotFillingAbelianization
import Canon.Lemmas.Gauge.KirkKlassen.ExteriorGroup
import Canon.Lemmas.Manifold3.SlamDunk.Basic

/-!
# Representations of Dehn fillings through the knot group

For a filling of slope `p / q` of the exterior of a knot the homomorphisms of its fundamental
group to a group `G` are those of the knot group that send `μ ^ p * λ ^ q` to `1`, and having a
non-commutative image is the same on both sides.

## Main results

* `LowDimensionalTopology.exists_map_eq_normalClosure`: the fundamental group of the filling is the knot
  group modulo the normal closure of `μ ^ p * λ ^ q`.
* `LowDimensionalTopology.exists_nonabelian_hom_filling_iff`: the translation of representations with
  non-commutative image.
* `LowDimensionalTopology.exists_isKnotFilling_pos`: a coefficient with `q ≠ 0` can be written with `q > 0`.
-/

open scoped Manifold ContDiff
open Metric FundamentalGroup

noncomputable section

namespace LowDimensionalTopology

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {p q : ℤ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

variable (T) in
/-- A tube of a knot has a meridian and a parallel loop at a common base point in the
complement, `s ↦ T (0, e^{2πis})` and `s ↦ T (2πs, 1)`. -/
theorem exists_meridian_parallel :
    ∃ (y : K.complement) (μ lam : Path y y),
      (∀ t : unitInterval, (μ t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T 0 (0, Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I))) ∧
      ∀ t : unitInterval, (lam t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        T 0 (2 * Real.pi * t, 1) := by
  refine ⟨T.torusMap 0 (0, 0),
    gridLoop (T.continuous_torusMap 0) (T.torusMap_add_one_left 0) (T.torusMap_add_one_right 0)
      rfl 0 1,
    gridLoop (T.continuous_torusMap 0) (T.torusMap_add_one_left 0) (T.torusMap_add_one_right 0)
      rfl 1 0, fun t => ?_, fun t => ?_⟩
  · rw [gridLoop_apply]
    show T 0 (2 * Real.pi * ((0 : ℝ) + t * (0 : ℤ)),
      Complex.exp (2 * Real.pi * (((0 : ℝ) + t * (1 : ℤ) : ℝ) : ℂ) * Complex.I)) = _
    simp
  · rw [gridLoop_apply]
    show T 0 (2 * Real.pi * ((0 : ℝ) + t * (1 : ℤ)),
      Complex.exp (2 * Real.pi * (((0 : ℝ) + t * (0 : ℤ) : ℝ) : ℂ) * Complex.I)) = _
    simp

/-- The fundamental group of the filling of slope `p / q` is, at some base point, the group of
the knot modulo the normal closure of `μ ^ p * λ ^ q`, for the meridian `μ` and the parallel `λ`
of the tube; the two commute. -/
theorem exists_map_eq_normalClosure (hM : DehnSurgery.IsKnotFilling T p q M)
    {y : K.complement} (μ lam : Path y y)
    (hμ : ∀ t : unitInterval, (μ t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I)))
    (hlam : ∀ t : unitInterval, (lam t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (2 * Real.pi * t, 1)) :
    Commute (fromPath (Path.Homotopic.Quotient.mk μ)) (fromPath (Path.Homotopic.Quotient.mk lam)) ∧
      ∃ e : C(K.complement, M), Function.Surjective (FundamentalGroup.map e y) ∧
        (FundamentalGroup.map e y).ker = Subgroup.normalClosure
          {fromPath (Path.Homotopic.Quotient.mk μ) ^ p *
            fromPath (Path.Homotopic.Quotient.mk lam) ^ q} := by
  obtain ⟨-, oM, hT2, -, e, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue⟩ := hM
  have := K.pathConnectedSpace_complement_knot
  have hy : T.torusMap 0 (0, 0) = y := by
    apply Subtype.ext
    have h0 := hμ 0
    rw [μ.source] at h0
    rw [h0]
    show T 0 (2 * Real.pi * (0 : ℝ), Complex.exp (2 * Real.pi * ((0 : ℝ) : ℂ) * Complex.I)) = _
    simp
  let c : ℤ → ℤ → Path y y := fun a b => gridLoop (T.continuous_torusMap 0)
    (T.torusMap_add_one_left 0) (T.torusMap_add_one_right 0) hy b a
  have hc : ∀ (a b : ℤ) (t : unitInterval), (c a b t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (b * (2 * Real.pi * t), Complex.exp (a * (2 * Real.pi * t) * Complex.I)) := by
    intro a b t
    simp only [c, gridLoop_apply]
    show T 0 (2 * Real.pi * ((0 : ℝ) + t * b),
      Complex.exp (2 * Real.pi * (((0 : ℝ) + t * a : ℝ) : ℂ) * Complex.I)) = _
    congr 2
    · ring
    · push_cast
      ring_nf
  have hμc : μ = c 1 0 := by
    ext t
    rw [hμ, hc]
    simp
  have hlc : lam = c 0 1 := by
    ext t
    rw [hlam, hc]
    simp
  refine ⟨hμc ▸ hlc ▸ T.torus_commute 0 c hc 1 0 0 1, ?_⟩
  obtain ⟨E, hE⟩ := Manifold3.SurgeryData.exists_mulEquiv_quotient_normalClosure he.isEmbedding
    hhs (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet
    hglue (c p q) (hc p q)
  refine ⟨⟨e, he.continuous⟩, fun g => ?_, ?_⟩
  · obtain ⟨g', hg'⟩ := QuotientGroup.mk_surjective (E g)
    exact ⟨g', E.injective ((hE g').trans hg')⟩
  · rw [hμc, hlc, ← T.torus_eq_zpow_mul_zpow 0 c hc p q]
    ext g
    rw [MonoidHom.mem_ker, ← QuotientGroup.eq_one_iff (N := Subgroup.normalClosure _)]
    exact E.map_eq_one_iff.symm.trans (Eq.congr_left (hE g))

/-- The fundamental group of the filling of slope `p / q` has a homomorphism to `G` with
non-commutative image if and only if the knot group has one that sends `μ ^ p * λ ^ q` to `1`. -/
theorem exists_nonabelian_hom_filling_iff (hM : DehnSurgery.IsKnotFilling T p q M)
    {y : K.complement} (μ lam : Path y y)
    (hμ : ∀ t : unitInterval, (μ t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (2 * Real.pi * (t : ℝ) * Complex.I)))
    (hlam : ∀ t : unitInterval, (lam t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (2 * Real.pi * t, 1))
    (G : Type*) [Group G] (x : M) :
    (∃ ρ : FundamentalGroup M x →* G, ∃ a b, ρ a * ρ b ≠ ρ b * ρ a) ↔
      ∃ σ : FundamentalGroup K.complement y →* G,
        σ (fromPath (Path.Homotopic.Quotient.mk μ)) ^ p *
            σ (fromPath (Path.Homotopic.Quotient.mk lam)) ^ q = 1 ∧
          ∃ a b, σ a * σ b ≠ σ b * σ a := by
  have := hM.pathConnectedSpace
  obtain ⟨-, e, hsurj, hker⟩ := exists_map_eq_normalClosure hM μ lam hμ hlam
  let γ : FundamentalGroup M (e y) ≃* FundamentalGroup M x :=
    fundamentalGroupMulEquivOfPathConnected _ _
  constructor
  · rintro ⟨ρ, a, b, hab⟩
    refine ⟨(ρ.comp γ.toMonoidHom).comp (FundamentalGroup.map e y), ?_, ?_⟩
    · rw [← map_zpow, ← map_zpow, ← map_mul]
      have h : fromPath (Path.Homotopic.Quotient.mk μ) ^ p *
          fromPath (Path.Homotopic.Quotient.mk lam) ^ q ∈ (FundamentalGroup.map e y).ker := by
        rw [hker]
        exact Subgroup.subset_normalClosure (Set.mem_singleton _)
      rw [MonoidHom.comp_apply, MonoidHom.mem_ker.1 h, map_one]
    · obtain ⟨a', ha⟩ := hsurj (γ.symm a)
      obtain ⟨b', hb⟩ := hsurj (γ.symm b)
      exact ⟨a', b', by simpa [ha, hb] using hab⟩
  · rintro ⟨σ, hσ, a, b, hab⟩
    have hle : (FundamentalGroup.map e y).ker ≤ σ.ker := by
      rw [hker]
      refine Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 ?_)
      rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, map_zpow, map_zpow, hσ]
    let ρ := (FundamentalGroup.map e y).liftOfSurjective hsurj ⟨σ, hle⟩
    refine ⟨ρ.comp γ.symm.toMonoidHom, γ (FundamentalGroup.map e y a),
      γ (FundamentalGroup.map e y b), ?_⟩
    have hρ : ∀ g, ρ (FundamentalGroup.map e y g) = σ g := fun g =>
      MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ g
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply, hρ, hρ]
    exact hab

/-- A filling of slope `p / q` with `q ≠ 0` is the filling of the same slope written with a
positive denominator. -/
theorem exists_isKnotFilling_pos (hM : DehnSurgery.IsKnotFilling T p q M) (hq : q ≠ 0) :
    ∃ p' q' : ℤ, 0 < q' ∧ (p' : ℚ) / q' = (p : ℚ) / q ∧
      DehnSurgery.IsKnotFilling T p' q' M := by
  rcases hq.lt_or_gt with h | h
  · obtain ⟨hT, oM, hs⟩ := hM
    exact ⟨-p, -q, neg_pos.2 h, by push_cast; exact neg_div_neg_eq _ _, hT, oM,
      hs.neg_coefficients fun _ => Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨p, q, h, rfl, hM⟩

end LowDimensionalTopology
