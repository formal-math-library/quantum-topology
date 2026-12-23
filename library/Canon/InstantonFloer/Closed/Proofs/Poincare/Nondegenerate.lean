/-
Irreducible flat connections of manifolds with three exceptional fibres are non-degenerate.
-/
import Canon.InstantonFloer.Closed.Proofs.Compact.CriticalOrbit
import Canon.InstantonFloer.Closed.Proofs.Spectral.Shift
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.GaugeRow
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Poincare.AffineTransport
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.SliceLaplacian
import Canon.Lemmas.Gauge.SeifertLeadingTerm.Classification
import Canon.Lemmas.InstantonFloer.Closed.ZeroPerturbation

/-!
# Non-degeneracy of irreducible flat connections with three exceptional fibres

Where the fundamental group has the presentation of three exceptional fibres, an irreducible flat
connection has a holonomy which is not abelian, its cocycles are coboundaries, so every form `b`
with `*d_A b = 0` is some `d_A φ`, and with `d_A^* b = 0` it vanishes: the unperturbed extended
Hessian is injective.

* `FarTopology.InstantonClosed.Poincare.exists_covDeriv_eq`: closed twisted forms are exact.
* `FarTopology.InstantonClosed.Poincare.isNondegenerate_zero`: non-degeneracy.
* `FarTopology.InstantonClosed.Poincare.isNondegenerate_zero_of_isPresentation`: for Seifert
  blocks.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory InstantonFloer.Closed

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed.Poincare

/-- Of three commuting quaternions and their centraliser there is a pure non-zero one which
commutes with all three. -/
theorem exists_pure_commute {a b c : ℍ[ℝ]} (hab : Commute a b) (hac : Commute a c)
    (hbc : Commute b c) :
    ∃ v : ℍ[ℝ], v.re = 0 ∧ v ≠ 0 ∧ Commute v a ∧ Commute v b ∧ Commute v c := by
  have hreal : ∀ {p : ℍ[ℝ]}, p = (p.re : ℍ[ℝ]) → ∀ v, Commute v p := fun h v => by
    rw [h]
    exact (Quaternion.coe_commutes _ v).symm
  have hsub : ∀ {p w : ℍ[ℝ]}, Commute p w → Commute (p - (p.re : ℍ[ℝ])) w := fun h =>
    h.sub_left (Quaternion.coe_commutes _ _)
  have hre : ∀ p : ℍ[ℝ], (p - (p.re : ℍ[ℝ])).re = 0 := fun p => by simp
  by_cases ha : a = (a.re : ℍ[ℝ])
  · by_cases hb : b = (b.re : ℍ[ℝ])
    · by_cases hc : c = (c.re : ℍ[ℝ])
      · obtain ⟨v, hv⟩ : ∃ v : ℍ[ℝ], v = ⟨0, 1, 0, 0⟩ := ⟨_, rfl⟩
        refine ⟨v, by rw [hv], fun h => ?_, hreal ha v, hreal hb v, hreal hc v⟩
        have := congrArg QuaternionAlgebra.imI (hv ▸ h)
        simp at this
      · exact ⟨_, hre c, sub_ne_zero.2 hc, hsub hac.symm, hsub hbc.symm, hsub (Commute.refl c)⟩
    · exact ⟨_, hre b, sub_ne_zero.2 hb, hsub hab.symm, hsub (Commute.refl b), hsub hbc⟩
  · exact ⟨_, hre a, sub_ne_zero.2 ha, hsub (Commute.refl a), hsub hab, hsub hac⟩

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {A b : Form M} {x₀ : M}
  {α β : Fin 3 → ℤ} {h : FundamentalGroup M x₀} {x : Fin 3 → FundamentalGroup M x₀}

/-- **Twisted closed forms are exact** at an irreducible flat connection when the fundamental
group has three exceptional fibres. -/
theorem exists_covDeriv_eq (hrel : ∀ i, Commute h (x i) ∧ x i ^ β i * h ^ α i = 1)
    (hprod : x 0 * x 1 * x 2 = 1) (hgen : Subgroup.closure (insert h (Set.range x)) = ⊤)
    (hβ : ∀ i, β i ≠ 0) (hA : IsConnection A) (hflat : starCurvature e A = 0)
    (hirr : IsIrreducible e A) (hb : IsConnection b) (hcl : starCovCurl e A b = 0) :
    ∃ φ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ ∧ (∀ y, (φ y).re = 0) ∧
      covDeriv e A φ = b := by
  obtain ⟨Φ, hre, hsec⟩ := exists_affineHolonomy hA hflat hb hcl x₀
  set g : FundamentalGroup M x₀ →* ℍ[ℝ] := linearPart.comp Φ with hg
  have hg1 : ∀ γ, Quaternion.normSq (g γ) = 1 := fun γ => normSq_linearPart (Φ γ)
  have hne : ¬ Commute (g (x 0)) (g (x 1)) := by
    intro hc
    -- an abelian holonomy leaves a parallel function
    obtain ⟨v, hv0, hv, hv₀, hv₁, hvh⟩ :=
      exists_pure_commute hc ((hrel 0).1.map g).symm ((hrel 1).1.map g).symm
    have hall : ∀ γ, Commute v (g γ) := fun γ => by
      induction (hgen ▸ Subgroup.mem_top γ : γ ∈ Subgroup.closure (insert h (Set.range x)))
        using Subgroup.closure_induction with
      | mem γ hγ =>
        rcases hγ with rfl | ⟨i, rfl⟩
        · exact hvh
        · fin_cases i
          · exact hv₀
          · exact hv₁
          · show Commute v (g (x 2))
            rw [eq_inv_of_mul_eq_one_right hprod, map_inv, map_mul]
            exact (hv₀.mul_right hv₁).inv_right₀
      | one =>
        rw [show g _ = 1 from map_one g]
        exact Commute.one_right v
      | mul γ δ _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul_right h₂
      | inv γ _ h₁ => rw [map_inv]; exact h₁.inv_right₀
    obtain ⟨φ, hφ, hφ0, hd, hval⟩ := hsec v 0 hv0 fun γ => by
      show (0 : ℝ) • translation (Φ γ) = v - g γ * v * star (g γ)
      rw [zero_smul, ← (hall γ).eq, mul_assoc, Quaternion.self_mul_star, hg1, Quaternion.coe_one,
        mul_one, sub_self]
    rw [zero_smul] at hd
    have h0 := congrFun (eq_zero_of_covDeriv_eq_zero hirr hφ hφ0 hd) x₀
    rw [hval, Pi.zero_apply, neg_eq_zero] at h0
    exact hv h0
  obtain ⟨u, hu, ht⟩ := exists_coboundary (t := fun γ => translation (Φ γ)) hrel hprod hgen hβ
    hg1 hre (fun γ δ => by rw [map_mul, translation_mul]; rfl) hne
  obtain ⟨φ, hφ, hφ0, hd, -⟩ := hsec u 1 hu fun γ => by rw [one_smul]; exact ht γ
  exact ⟨φ, hφ, hφ0, by rwa [one_smul] at hd⟩

variable [MeasurableSpace M] [BorelSpace M]

omit [ConnectedSpace M] in
/-- A function whose covariant derivative is coclosed is parallel. -/
theorem covDeriv_eq_zero_of_covAdjoint (hA : IsConnection A) {f : M → ℍ[ℝ]}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (h : covAdjoint e A (covDeriv e A f) = 0) :
    covDeriv e A f = 0 := by
  have := Manifold.isLocallyFiniteMeasure_frameVolume e.isFrame
  have hI := Cylinder.integral_inner_covAdjoint_covDeriv e hA hf hf
  simp only [h, Pi.zero_apply, inner_zero_left, integral_zero] at hI
  have hc : Continuous fun y => ∑ a, ⟪covDeriv e A f a y, covDeriv e A f a y⟫ :=
    continuous_finsetSum _ fun a _ =>
      (contMDiff_covDeriv e hA hf a).continuous.inner
        (contMDiff_covDeriv e hA hf a).continuous
  have hz := eq_zero_of_integral_eq_zero (e := e) hc
    (fun y => Finset.sum_nonneg fun a _ => real_inner_self_nonneg)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hI.symm
  funext a y
  have hy := congrFun hz y
  simp only [Pi.zero_apply] at hy
  rw [Finset.sum_eq_zero_iff_of_nonneg fun a _ => real_inner_self_nonneg] at hy
  exact inner_self_eq_zero.1 (hy a (Finset.mem_univ a))

/-- **Irreducible flat connections are non-degenerate** when the fundamental group has three
exceptional fibres. -/
theorem isNondegenerate_zero (hrel : ∀ i, Commute h (x i) ∧ x i ^ β i * h ^ α i = 1)
    (hprod : x 0 * x 1 * x 2 = 1) (hgen : Subgroup.closure (insert h (Set.range x)) = ⊤)
    (hβ : ∀ i, β i ≠ 0) (P : PerturbationFamily e) (hA : A ∈ criticalSet P P.zero)
    (hirr : IsIrreducible e A) : IsNondegenerate P P.zero A := by
  intro u hu hhess
  have hflat : starCurvature e A = 0 := by
    have h := hA
    rw [criticalSet_zero_eq_flat] at h
    exact h.2
  have h1 : covAdjoint e A u.2 = 0 := by
    rw [← hessian_fst (P := P) (π := P.zero), hhess]
    rfl
  have h0 : covAdjoint e A (0 : Form M) = 0 := by
    funext y
    simp [covAdjoint, OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const,
      Ring.lie_def]
    exact Finset.sum_eq_zero fun _ _ => add_zero 0
  have hγ : covDeriv e A u.1 = 0 := covDeriv_eq_zero_of_covAdjoint hA.1 hu.1 (by
    rw [← covAdjoint_hessian_snd hA hu, hhess]
    exact h0)
  refine ⟨?_, hγ⟩
  have hcurl : starCovCurl e A u.2 = 0 := by
    funext a y
    have h := congrFun (congrFun (congrArg Prod.snd hhess) a) y
    have hgd : P.gradientDeriv P.zero A u.2 = 0 := by
      funext a y
      simp [PerturbationFamily.gradientDeriv, P.gradient_zero_eq]
    simpa [hessian, extendedHessian, hgd, hγ] using h
  obtain ⟨φ, hφ, -, hd⟩ := exists_covDeriv_eq hrel hprod hgen hβ hA.1 hflat hirr hu.2.2 hcurl
  rw [← hd]
  exact covDeriv_eq_zero_of_covAdjoint hA.1 hφ (by rw [hd]; exact h1)

/-- **Irreducible flat connections on Seifert blocks are non-degenerate.** -/
theorem isNondegenerate_zero_of_isPresentation {o' : Manifold.Orientation (𝓡 3) M}
    {a c : Fin 3 → ℤ} {B : Manifold3.SeifertBlocks o' α β a c}
    (hP : B.IsPresentation x₀ h x) (hβ : ∀ i, 0 < β i) (P : PerturbationFamily e)
    (hA : A ∈ criticalSet P P.zero) (hirr : IsIrreducible e A) : IsNondegenerate P P.zero A :=
  isNondegenerate_zero hP.relation hP.prod_eq_one hP.closure_eq_top (fun i => (hβ i).ne') P hA
    hirr

end FarTopology.InstantonClosed.Poincare
