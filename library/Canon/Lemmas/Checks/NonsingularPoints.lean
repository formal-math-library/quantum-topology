/-
A point of a complex algebraic set is nonsingular exactly when the set is a submanifold near it.
-/
import Canon.Lemmas.Checks.SmoothPoints.Dimension
import Canon.Lemmas.Checks.SmoothPoints.Germs
import Canon.Lemmas.Checks.SmoothPoints.LocalRing
import Canon.Lemmas.Checks.SmoothPoints.Tangent
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Nonsingular points and submanifolds

The local ring of a complex algebraic set at a point is regular exactly when the set is a complex
submanifold near the point.  The set need only be algebraic near the point: there it is given by the
polynomials that vanish on all of it.

## Main results

* `Checks.SmoothPoints.isRegularLocalRing_iff_isSubmanifoldAt`.
-/

open MvPolynomial Topology Filter IsLocalRing FurtherNotions.WeightFiltration

namespace Checks.SmoothPoints

/-- Independent linear forms take all values together. -/
theorem pi_surjective {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι]
    {b : ι → Module.Dual ℂ V} (hb : LinearIndependent ℂ b) :
    Function.Surjective (LinearMap.pi b) := by
  classical
  rw [← LinearMap.dualMap_injective_iff, injective_iff_map_eq_zero]
  intro φ hφ
  refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
  refine Fintype.linearIndependent_iff.1 hb (fun i => φ (Pi.single i 1))
    (LinearMap.ext fun v => ?_) i
  have h := DFunLike.congr_fun hφ v
  rw [LinearMap.dualMap_apply, ← Finset.univ_sum_single (LinearMap.pi b v), map_sum] at h
  rw [LinearMap.sum_apply, LinearMap.zero_apply]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h
  rw [LinearMap.smul_apply, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul,
    smul_eq_mul, mul_one]
  rfl

variable {σ : Type*} [Fintype σ] {Z : Set (σ → ℂ)} {w : σ → ℂ}
  {m : Ideal (MvPolynomial σ ℂ ⧸ vanishingIdeal ℂ Z)} [m.IsPrime]

/-- At a point of a submanifold the local ring is regular. -/
theorem isRegularLocalRing (hw : w ∈ Z)
    (hZ : ∀ᶠ x in 𝓝 w, (∀ p ∈ vanishingIdeal ℂ Z, eval x p = 0) → x ∈ Z)
    (hm : m.comap (Ideal.Quotient.mk _) = RingHom.ker (eval w)) (h : IsSubmanifoldAt Z w) :
    IsRegularLocalRing (Localization.AtPrime m) := by
  have hK := isPrime_germIdeal h hw
  obtain ⟨r, g, hg, hs, hgZ⟩ := h
  have hKw : ∀ p ∈ germIdeal Z w, eval w p = 0 := fun p hp =>
    (mem_germIdeal.1 hp).self_of_nhdsWithin hw
  have hKg : ∀ᶠ x in 𝓝 w, (∀ p ∈ germIdeal Z w, eval x p = 0) ↔ g x = 0 := by
    filter_upwards [hZ, hgZ, eventually_nhdsWithin_iff.1 eventually_forall_mem_germIdeal]
      with x h1 h2 h3
    exact ⟨fun h => h2.1 (h1 fun p hp => h p (vanishingIdeal_le_germIdeal hp)),
      fun h => h3 (h2.2 h)⟩
  have hgA := hg.hasStrictFDerivAt one_ne_zero
  obtain ⟨d, φ, hinj, hint⟩ := exists_integral_inj_algHom_of_fg ℂ (MvPolynomial σ ℂ ⧸ germIdeal Z w)
  have h1 := finrank_ker_le hgA hKg hKw hinj hint hs
  obtain ⟨m', hm'p, hm'⟩ := exists_pointIdeal hKw
  have h2 := (le_height hm' hinj hint).trans
    (height_le_height vanishingIdeal_le_germIdeal (hm.trans hm'.symm))
  have h3 : (differentials (vanishingIdeal ℂ Z) w).dualCoannihilator ≤ (fderiv ℂ g w).ker :=
    fun v hv => by
      by_contra h0
      obtain ⟨f, hf, hfv⟩ := exists_mem_differential_ne_zero_of_equation hgA hKg hKw hs h0
      obtain ⟨s, hs, hsf⟩ := exists_mul_mem_vanishingIdeal hZ hf
      have := (Submodule.mem_dualCoannihilator _).1 hv _ ⟨s * f, hsf, rfl⟩
      rw [differential_mul, hKw f hf, zero_smul, zero_add] at this
      exact mul_ne_zero hs hfv this
  have h4 := Subspace.finrank_add_finrank_dualCoannihilator_eq
    (differentials (vanishingIdeal ℂ Z) w)
  have h5 := spanFinrank_add_finrank_le (O := Localization.AtPrime m) hm
  have := IsLocalization.isNoetherianRing m.primeCompl (Localization.AtPrime m) inferInstance
  refine .of_spanFinrank_maximalIdeal_le _ ?_
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m]
  have h6 := Submodule.finrank_mono h3
  rw [Module.finrank_fintype_fun_eq_card] at h4
  have h7 : (maximalIdeal (Localization.AtPrime m)).spanFinrank ≤ d := by omega
  exact_mod_cast (Nat.cast_le.2 h7).trans h2

/-- At a point with a regular local ring, equations with independent differentials that are as many
as possible give all equations near the point. -/
theorem vanishingIdeal_le_germIdeal_of_isRegularLocalRing {ι : Type*} [Fintype ι] (hw : w ∈ Z)
    (hZ : ∀ᶠ x in 𝓝 w, (∀ p ∈ vanishingIdeal ℂ Z, eval x p = 0) → x ∈ Z)
    (hm : m.comap (Ideal.Quotient.mk _) = RingHom.ker (eval w))
    (h : IsRegularLocalRing (Localization.AtPrime m)) {f : ι → MvPolynomial σ ℂ}
    (hf : ∀ i, f i ∈ vanishingIdeal ℂ Z) (hfi : LinearIndependent ℂ fun i => differential w (f i))
    (hι : Module.finrank ℂ (differentials (vanishingIdeal ℂ Z) w) ≤ Fintype.card ι)
    {N : Set (σ → ℂ)} (hN : ∀ x, x ∈ N ↔ ∀ i, eval x (f i) = 0) (hNw : (germIdeal N w).IsPrime) :
    vanishingIdeal ℂ Z ≤ germIdeal N w := by
  by_contra h0
  obtain ⟨q, hq, hqN⟩ := SetLike.not_le_iff_exists.1 h0
  have hZN : Z ⊆ N := fun x hx => (hN x).2 fun i => by simpa [aeval_eq_eval] using hf i x hx
  have hNw' : germIdeal N w ≤ RingHom.ker (eval w) := fun p hp =>
    (mem_germIdeal.1 hp).self_of_nhdsWithin (hZN hw)
  obtain ⟨m', hm'p, hm'⟩ := exists_pointIdeal hNw'
  have hlift : ∀ p ∈ germIdeal N w,
      germ (vanishingIdeal ℂ Z) (Localization.AtPrime m) p = 0 := fun p hp => by
    obtain ⟨s, hs, hsp⟩ := exists_mul_mem_vanishingIdeal hZ
      (mem_germIdeal.2 (nhdsWithin_mono w hZN (mem_germIdeal.1 hp)))
    have h1 : germ (vanishingIdeal ℂ Z) (Localization.AtPrime m) (s * p) = 0 := by
      rw [germ, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hsp, map_zero]
    rwa [map_mul, (isUnit_germ hm hs).mul_right_eq_zero] at h1
  have hdim := ringKrullDim_add_one_le (O' := Localization.AtPrime m') hm hm' hlift hq hqN
  have hrank : Fintype.card ι ≤ Module.finrank ℂ (differentials (germIdeal N w) w) := by
    have hfN : ∀ i, f i ∈ germIdeal N w := fun i => by
      rw [mem_germIdeal]
      filter_upwards [self_mem_nhdsWithin] with x hx using (hN x).1 hx i
    have hli : LinearIndependent ℂ fun i =>
        (⟨_, f i, hfN i, rfl⟩ : differentials (germIdeal N w) w) :=
      .of_comp (Submodule.subtype _) hfi
    exact hli.fintype_card_le_finrank
  have h1 := card_le_spanFinrank_add_finrank (O := Localization.AtPrime m) hm
  have h2 := spanFinrank_add_finrank_le (O := Localization.AtPrime m') hm'
  have h3 := hdim.trans (ringKrullDim_le_spanFinrank_maximalIdeal _)
  rw [← h.spanFinrank_maximalIdeal] at h3
  have h4 : (maximalIdeal (Localization.AtPrime m)).spanFinrank + 1 ≤
    (maximalIdeal (Localization.AtPrime m')).spanFinrank := by exact_mod_cast h3
  omega

/-- At a point with a regular local ring the set is a submanifold. -/
theorem isSubmanifoldAt (hw : w ∈ Z)
    (hZ : ∀ᶠ x in 𝓝 w, (∀ p ∈ vanishingIdeal ℂ Z, eval x p = 0) → x ∈ Z)
    (hm : m.comap (Ideal.Quotient.mk _) = RingHom.ker (eval w))
    (h : IsRegularLocalRing (Localization.AtPrime m)) : IsSubmanifoldAt Z w := by
  -- equations with independent differentials
  let b := Module.finBasis ℂ (differentials (vanishingIdeal ℂ Z) w)
  choose f hf hfb using fun i => mem_differentials.1 (b i).2
  have hfi : LinearIndependent ℂ fun i => differential w (f i) := by
    simp only [hfb]
    exact b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
  let g : (σ → ℂ) → Fin _ → ℂ := fun x i => eval x (f i)
  have hg : ContDiffAt ℂ 1 g w := contDiffAt_pi.2 fun i =>
    (AnalyticOnNhd.eval_mvPolynomial (f i) w (Set.mem_univ w)).contDiffAt
  have hg' : HasFDerivAt g (LinearMap.pi fun i => differential w (f i)).toContinuousLinearMap w :=
    hasFDerivAt_pi'.2 fun i => (hasStrictFDerivAt_eval w (f i)).hasFDerivAt
  have hgs : Function.Surjective (fderiv ℂ g w) := hg'.fderiv ▸ pi_surjective hfi
  have hgZ : ∀ x ∈ Z, g x = 0 := fun x hx => funext fun i => by
    simpa [aeval_eq_eval] using hf i x hx
  let N := {x | g x = 0}
  have hN : IsSubmanifoldAt N w := ⟨_, g, hg, hgs, Eventually.of_forall fun x => Iff.rfl⟩
  have hle := vanishingIdeal_le_germIdeal_of_isRegularLocalRing hw hZ hm h hf hfi
    (Fintype.card_fin _).ge (N := N) (fun x => funext_iff) (isPrime_germIdeal hN (hgZ w hw))
  refine ⟨_, g, hg, hgs, ?_⟩
  filter_upwards [hZ, eventually_nhdsWithin_iff.1 (eventually_forall_mem_germIdeal (Z := N))]
    with x h1 h2
  exact ⟨hgZ x, fun hx => h1 fun p hp => h2 hx p (hle hp)⟩

/-- **A point of a complex algebraic set is nonsingular exactly when the set is a complex
submanifold near it.** -/
theorem isRegularLocalRing_iff_isSubmanifoldAt (hw : w ∈ Z)
    (hZ : ∀ᶠ x in 𝓝 w, (∀ p ∈ vanishingIdeal ℂ Z, eval x p = 0) → x ∈ Z)
    (hm : m.comap (Ideal.Quotient.mk _) = RingHom.ker (eval w)) :
    IsRegularLocalRing (Localization.AtPrime m) ↔ IsSubmanifoldAt Z w :=
  ⟨isSubmanifoldAt hw hZ hm, isRegularLocalRing hw hZ hm⟩

end Checks.SmoothPoints
