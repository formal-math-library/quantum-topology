/-
Integrals of Green's functions over finitely many points tell curves apart.
-/
import Canon.Lemmas.BareCurves.ImmersedArea
import Canon.Lemmas.BareCurves.Sheets.Conformal
import Canon.Lemmas.BareCurves.Sheets.DoubleKernel
import Canon.Lemmas.BareCurves.Sheets.PointIntegral
import Canon.Lemmas.Manifold.DifferentiableFactor

/-!
# Curves with the same integrals over finitely many points

The values of a curve at finitely many points, and Green's functions of its double for these points,
have integrals over the area of the curve.  Two curves with the same integrals are isomorphic, as
Green's functions determine the complex structure.

## Main result

* `BareCurves.Sheets.exists_isomorphism_of_forall_pointIntegral_eq`: the isomorphism, which
  also keeps given functions on the domains.
-/

open Filter Function Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves.Sheets

section Kernel

variable {X : Type} [TopologicalSpace X] {L : Set X} {a κ : X → ℝ} (ha : IsWeight a κ)
  {v : BareMap L} {p z : v.carrier}

include ha

/-- The inverse of Green's function is zero at its pole. -/
theorem IsWeight.doubleKernel_self : doubleKernel a κ v z z = 0 := by
  rw [doubleKernel]
  split_ifs with hv
  · by_cases hz : κ (v.toFun z) = 0
    · rw [hz, zero_mul]
    · have h1 := isGreen_green (S := Unbordered (Double v.carrier)) hv (q := Double.upper z)
        ((ha.le _ hz).trans_lt (by norm_num))
      rw [h1.self, inv_zero, mul_zero]
  · rfl

/-- The inverse of Green's function is zero at its pole only. -/
theorem IsWeight.doubleKernel_eq_zero_iff
    (hv : IsWindow fun x : Unbordered (Double v.carrier) => a (v.toFun (Double.fold x)))
    (hz : κ (v.toFun z) ≠ 0) : doubleKernel a κ v p z = 0 ↔ p = z := by
  refine ⟨fun h => ?_, fun h => h ▸ ha.doubleKernel_self⟩
  rw [doubleKernel, if_pos hv, mul_eq_zero_iff_left hz, inv_eq_zero] at h
  by_contra hne
  have h1 := isGreen_green (S := Unbordered (Double v.carrier)) hv (q := Double.upper z)
    ((ha.le _ hz).trans_lt (by norm_num))
  have h2 := (h1.off (Double.upper p) (Double.isClosedEmbedding_upper.injective.ne hne)).one_le
  rw [h] at h2
  exact absurd h2 (by norm_num)

end Kernel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}

/-- **Curves with the same integrals over finitely many points are isomorphic.**  The integrands are
functions of the values of the curve, of given functions `f` and `g` on the domains and of Green's
functions; the isomorphism carries `g` to `f`. -/
theorem exists_isomorphism_of_forall_pointIntegral_eq
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {σ : SymplecticForm 𝓘(ℝ, E) X}
    {J : EndoField E X} (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) {m : ℕ}
    {a κ : Fin m → X → ℝ} (ha : ∀ l, IsWeight (a l) (κ l)) {u v : BareMap L}
    (hκ : ∀ p, ∃ l, κ l (u.toFun p) ≠ 0) (hκ' : ∀ p, ∃ l, κ l (v.toFun p) ≠ 0)
    (hu : IsNearlyHolomorphic σ J u) (hv : IsNearlyHolomorphic σ J v)
    (hu' : ∀ p ∈ (𝓡∂ 2).interior u.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) u.toFun q))
    (hv' : ∀ p ∈ (𝓡∂ 2).interior v.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) v.toFun q))
    (hwu : ∀ l, IsWindow fun x : Unbordered (Double u.carrier) => a l (u.toFun (Double.fold x)))
    (hwv : ∀ l, IsWindow fun x : Unbordered (Double v.carrier) => a l (v.toFun (Double.fold x)))
    {μ : Measure u.carrier} {ν : Measure v.carrier} (hμ : IsAreaMeasure u σ μ)
    (hν : IsAreaMeasure v σ ν) {N : ℕ} {f : u.carrier → Fin N → ℝ} {g : v.carrier → Fin N → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hI : ∀ (n : ℕ) (Φ : (Fin n → V × (Fin N → ℝ) × (Fin n → Fin m → ℝ)) → ℝ), Continuous Φ →
      pointIntegral μ n (fun p => Φ fun i =>
        (w (u.toFun (p i)), f (p i), fun j l => doubleKernel (a l) (κ l) u (p i) (p j))) =
      pointIntegral ν n fun p => Φ fun i =>
        (w (v.toFun (p i)), g (p i), fun j l => doubleKernel (a l) (κ l) v (p i) (p j))) :
    ∃ e : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, BorderedRiemannSurface.IsBiholomorphism e ∧
      v.toFun ∘ e = u.toFun ∧ g ∘ e = f := by
  have := hμ.isOpenPosMeasure hu hJ hσ hu'
  have := hν.isOpenPosMeasure hv hJ hσ hv'
  have := hμ.1
  have := hν.1
  -- the kernels
  let T := V × (Fin N → ℝ) × (Fin m → ℝ)
  let Λ : T ≃L[ℝ] (Fin (Module.finrank ℝ T) → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  let D : Set (Fin (Module.finrank ℝ T) → ℝ) := {y | (Λ.symm y).2.2 = 0}
  let k (z : BareMap L) (f : z.carrier → Fin N → ℝ) (p q : z.carrier) : T :=
    (w (z.toFun p), f p, fun l => doubleKernel (a l) (κ l) z p q)
  have hk (z : BareMap L) {f : z.carrier → Fin N → ℝ} (hf : Continuous f) :
      Continuous fun x : z.carrier × z.carrier => Λ (k z f x.1 x.2) :=
    Λ.continuous.comp ((hw.contMDiff.continuous.comp
      (z.continuous_toFun.comp continuous_fst)).prodMk ((hf.comp continuous_fst).prodMk
        (continuous_pi fun l => (ha l).continuous_doubleKernel z)))
  have hD {z : BareMap L} (hκ : ∀ p, ∃ l, κ l (z.toFun p) ≠ 0)
      (hwz : ∀ l, IsWindow fun x : Unbordered (Double z.carrier) => a l (z.toFun (Double.fold x)))
      (f : z.carrier → Fin N → ℝ) (p q : z.carrier) : Λ (k z f p q) ∈ D ↔ p = q := by
    obtain ⟨l, hl⟩ := hκ q
    simp only [D, mem_ofPred_eq, Λ.symm_apply_apply, k, funext_iff]
    exact ⟨fun h => ((ha l).doubleKernel_eq_zero_iff (hwz l) hl).1 (h l), fun h l =>
      h ▸ (ha l).doubleKernel_self⟩
  have : SecondCountableTopology (EuclideanHalfSpace 2) := inferInstanceAs
    (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) u.carrier
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) v.carrier
  obtain ⟨φ, hφ⟩ := exists_homeomorph_of_forall_pointIntegral_eq (μ := μ) (μ' := ν) (hk u hf)
    (hk v hg) (hD hκ hwu f) (hD hκ' hwv g) fun n Φ hΦ => hI n
      (fun x => Φ fun i j => Λ ((x i).1, (x i).2.1, (x i).2.2 j)) (by fun_prop)
  have hk' (p q) : k v g (φ p) (φ q) = k u f p q := Λ.injective (hφ p q)
  have h1 : v.toFun ∘ φ = u.toFun :=
    funext fun p => hw.isEmbedding.injective (congrArg Prod.fst (hk' p p))
  have h2 : g ∘ φ = f := funext fun p => congrArg (fun x : T => x.2.1) (hk' p p)
  let F : Set u.carrier := {p | ¬Injective (curveDeriv (E := E) u.toFun p)} ∪
    φ ⁻¹' {p | ¬Injective (curveDeriv (E := E) v.toFun p)}
  have h3 (p) (hp : p ∉ F) :
      MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ p ∧ 0 < (surfaceDeriv φ p).det := by
    simp only [F, mem_union, mem_preimage, mem_ofPred_eq, not_or, not_not] at hp
    have h4 : MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) φ p := mdifferentiableAt_of_comp
      φ.continuous.continuousAt ((hv.1 (φ p)).mdifferentiableAt (by simp)) hp.2
      ((hu.1 p).mdifferentiableAt (by simp)) (.of_forall (congrFun h1))
    exact ⟨h4, hu.det_surfaceDeriv_pos hv hJ hσ h1 hp.1 h4⟩
  have h4 (p) (hp : p ∈ (𝓡∂ 2).interior u.carrier) : ∀ᶠ q in 𝓝[≠] p, q ∉ F := by
    have h5 : Tendsto φ (𝓝[≠] p) (𝓝[≠] φ p) := tendsto_nhdsWithin_iff.2
      ⟨φ.continuous.continuousAt.mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun q hq => φ.injective.ne hq⟩
    filter_upwards [hu' p hp, h5.eventually (hv' _ ((apply_mem_interior_iff φ p).2 hp))]
      with q h6 h7
    exact not_or.2 ⟨not_not.2 h6, not_not.2 h7⟩
  obtain ⟨e, he, heφ⟩ := exists_isBiholomorphism_of_green φ h4 (fun p _ hp => h3 p hp)
    fun p _ _ => by
      obtain ⟨l, hl⟩ := hκ p
      have hl' : κ l (v.toFun (φ p)) = κ l (u.toFun p) := congrArg (κ l) (congrFun h1 p)
      have h5 := (ha l).le _ hl
      refine ⟨_, _, hwu l, hwv l, h5.trans_lt (by norm_num), ?_, .of_forall fun q => ?_⟩
      · exact ((ha l).le _ (hl' ▸ hl)).trans_lt (by norm_num)
      · have h6 := congrFun (congrArg (fun x : T => x.2.2) (hk' q p)) l
        simp only [k, doubleKernel, if_pos (hwu l), if_pos (hwv l), hl'] at h6
        exact (inv_injective (mul_left_cancel₀ hl h6)).symm
  exact ⟨e, he, by rw [heφ, h1], by rw [heφ, h2]⟩

end BareCurves.Sheets
