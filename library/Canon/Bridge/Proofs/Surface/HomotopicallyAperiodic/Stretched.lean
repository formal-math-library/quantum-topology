/-
Maps stretching a pair of foliations are homotopically aperiodic.
-/
import Canon.Bridge.Proofs.Surface.FlatCover.Unkept
import Canon.Lemmas.Covering.LoopLines
import Canon.Lemmas.Surface.HomotopicallyAperiodic.Basic
import Canon.Lemmas.Surface.HomotopicallyAperiodic.PuncturedDiscs

/-!
# Pseudo-Anosov maps are homotopically aperiodic

A closed curve whose deck transformation fixes a cusp of the flat cover is freely homotopic into a
punctured disc.  The deck transformations of the others are kept by no power of the lift of the
square of the stretched map, so no power of the map keeps such a curve up to free homotopy.

## Main results

* `Surface.IsPuncturedSurface.isHomotopicallyAperiodic_of_isStretchedBy`
-/

open Set Function Topology

namespace Surface

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {ι : S → Sbar} {g n : ℕ}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] in
/-- The closed curve under a line. -/
private theorem exists_circleMap_of_line {X G : Type} [TopologicalSpace X] [Group G]
    [MulAction G X] {p : X → S} (hp : IsQuotientCoveringMap p G) {L : ℝ → X} {γ : G}
    (hL : Continuous L) (hγ : ∀ t, L (t + 1) = γ • L t) :
    ∃ c : C(Circle, S), (∀ t, p (L t) = c (Circle.exp (2 * Real.pi * t))) ∧
      ∀ z, ∃ t, c z = p (L t) := by
  have hper : Periodic (fun t => p (L t)) 1 := fun t => by simp only [hγ, hp.map_smul]
  let ℓ : Path (p (L 0)) (p (L 0)) :=
    { toFun := fun t => p (L t)
      continuous_toFun := hp.isCoveringMap.continuous.comp (hL.comp continuous_subtype_val)
      source' := rfl
      target' := by simpa using hper 0 }
  obtain ⟨c, hc⟩ := FundamentalGroup.exists_circleMap ℓ
  have hc' : ∀ t : unitInterval, c (Circle.exp (2 * Real.pi * (t : ℝ))) = p (L t) := hc
  refine ⟨c, fun t => ?_, fun z => ?_⟩
  · have h0 := hc' ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    have e : Circle.exp (2 * Real.pi * t) = Circle.exp (2 * Real.pi * Int.fract t) :=
      Circle.exp_eq_exp.2 ⟨⌊t⌋, by
        conv_lhs => rw [← Int.fract_add_floor t]
        ring⟩
    rw [e, h0]
    exact ((hper.sub_int_mul_eq ⌊t⌋ : p (L (t - ⌊t⌋ * 1)) = p (L t)).symm.trans
      (by simp [Int.self_sub_floor]))
  · obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq z
    exact ⟨t, hc' t⟩

/-- **Stretched maps are homotopically aperiodic.**  On a surface with punctures of negative Euler
characteristic a map which stretches a pair of measured foliations by `c > 1` is homotopically
aperiodic. -/
theorem IsPuncturedSurface.isHomotopicallyAperiodic_of_isStretchedBy
    (hS : IsPuncturedSurface ι g n) (hgn : 2 < 2 * g + n)
    {F : TransverseMeasuredFoliations ι} {φ : S ≃ₜ S} {c : ℝ} (hc : 1 < c)
    (hφ : F.IsStretchedBy φ c) : φ.IsHomotopicallyAperiodic := by
  obtain ⟨X, tX, G, gG, act, p, hp, hsc, hlpc, ht2, htf, D, Φ, θ, hΦ, hst, hst', hns, hns', hnl,
    hnl', -, hcusp⟩ := hS.exists_flatCover_stretch_of_ne_plane (by omega) hc hφ
  have := hp.toContinuousConstSMul
  have P : D.IsIrreducible := ⟨hns, hnl, FlatCover.isMinimal_of_noSaddle hns hnl, hns', hnl',
    FlatCover.isMinimal_of_noSaddle hns' hnl'⟩
  obtain ⟨K, hK, hKdisc⟩ := hS.exists_isCompact_isClosedEmbedding
  rw [Homeomorph.isHomotopicallyAperiodic_iff_forall_circle]
  intro k hk c₀ hnull hper hhom
  obtain ⟨L, γ, hL, hγ, hLp⟩ := hp.exists_loopLine c₀
  -- the deck transformation is not trivial and fixes no cusp
  have hγ1 : γ ≠ 1 := by
    intro h1
    refine hnull ⟨p (L 0), ?_⟩
    exact hp.homotopic_of_loopLines hL hγ hLp continuous_const
      (fun t => by rw [h1, one_smul]) fun t => rfl
  have hfix : ∀ q, D.point q = none → ¬ D.Fixes γ q := by
    intro q hq hfix
    obtain ⟨s, hs, hout⟩ := hcusp q hq K hK
    have hr : 0 < min (s / 2) (D.radius / 2) := lt_min (half_pos hs) (half_pos D.radius_pos)
    obtain ⟨M, hM, hMγ, hval⟩ := hfix.exists_line hr
      ((min_le_right _ _).trans_lt (half_lt_self D.radius_pos))
    obtain ⟨c₁, hc₁, hc₁'⟩ := exists_circleMap_of_line hp hM hMγ
    obtain ⟨f, hf, hfc⟩ := hKdisc c₁ fun z => by
      obtain ⟨t, ht⟩ := hc₁' z
      obtain ⟨j, w, hw, hnorm, e⟩ := hval t
      rw [ht, e]
      exact hout j w ⟨hw.1, hw.2.1, hw.2.2.1,
        hnorm.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hs))⟩
    exact hper ⟨f, hf, c₁, hfc, hp.homotopic_of_loopLines hL hγ hLp hM hMγ hc₁⟩
  -- twice the power keeps the curve too
  have h2 : (((φ * φ) ^ k : S ≃ₜ S) : C(S, S)).comp c₀ |>.Homotopic c₀ := by
    have e : ((φ * φ) ^ k : S ≃ₜ S) = φ ^ k * φ ^ k := by rw [← pow_add, ← sq, ← pow_mul, two_mul]
    rw [e]
    exact ((ContinuousMap.Homotopic.refl ((φ ^ k : S ≃ₜ S) : C(S, S))).comp hhom).trans hhom
  obtain ⟨a, ha⟩ := hp.exists_conj_of_homotopic h2.symm hL hγ hLp
    (L' := fun t => (Φ ^ k) (L t)) (γ' := (θ ^ k : MulAut G) γ)
    ((Φ ^ k).continuous.comp hL) (fun t => by rw [hγ]; exact (hst.pow k).1 γ (L t))
    fun t => by
      rw [Homeomorph.map_pow_apply (ψ := φ * φ) hΦ k, hLp]
      rfl
  have hst'' : D.IsStretch (Φ ^ k).symm (θ ^ k : MulAut G).symm ((c ^ 2) ^ k)⁻¹ := by
    have h := hst'.pow k
    rw [inv_pow] at h
    convert h using 1
    · exact (inv_pow Φ k).symm
    · exact (inv_pow (θ : MulAut G) k).symm
  exact hγ1 (FlatCover.eq_one_of_conj P (fun δ hδ => not_isOfFinOrder_of_isMulTorsionFree hδ)
    (hst.pow k) hst'' (one_lt_pow₀ (one_lt_pow₀ hc two_ne_zero) (by omega)) hfix a (Or.inl ha))

end Surface
