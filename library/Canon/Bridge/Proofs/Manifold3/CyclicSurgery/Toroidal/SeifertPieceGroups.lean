/-
Slopes of the first torus which keep a torus of a split piece injective.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Toroidal.SeifertBandSplitting
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.LinearCombination

/-!
# Slopes which keep a torus injective

In the group of a piece split along bands a slope of the first torus meets the fibre as often as
it crosses the band.  Killing it leaves the other torus of the band injective if it crosses more
than once, or if it crosses once and there is a further band, and otherwise kills a class of that
torus which crosses at least twice.  The excluded case is that the complement adds nothing to the
two tori of the band, which then have equal groups.

## Main results

* `Manifold3.CyclicSurgery.IsBandSplitting.exists_injective_of_two_le`
* `Manifold3.CyclicSurgery.IsBandSplitting.exists_injective_of_hom`
* `Manifold3.CyclicSurgery.IsBandSplitting.two_le_slopeDistance_of_retraction`
* `Manifold3.CyclicSurgery.range_eq_range_of_mem_zpowers`
-/

open Function Multiplicative
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

noncomputable section

namespace Manifold3.CyclicSurgery

/-- A class in a basis: the exponent of the second vector is the distance from the first. -/
theorem exists_zpow_mul_zpow_eq {K : Type*} [Group K] (U : Multiplicative (ℤ × ℤ) →* K)
    {v w : ℤ × ℤ} (hvw : slopeDistance v w = 1) (s : ℤ × ℤ) :
    ∃ a n : ℤ, n.natAbs = slopeDistance v s ∧
      U (ofAdd s) = U (ofAdd v) ^ a * U (ofAdd w) ^ n ∧ s = a • v + n • w := by
  set D := v.1 * w.2 - v.2 * w.1 with hD
  have hDD : D * D = 1 := by
    rcases Int.natAbs_eq D with e | e <;> rw [e, show D.natAbs = 1 from hvw] <;> rfl
  have hsum : s = (D * (s.1 * w.2 - s.2 * w.1)) • v + (D * (v.1 * s.2 - v.2 * s.1)) • w := by
    refine Prod.ext ?_ ?_ <;>
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    · linear_combination -s.1 * hDD + D * s.1 * hD
    · linear_combination -s.2 * hDD + D * s.2 * hD
  refine ⟨_, _, ?_, ?_, hsum⟩
  · show _ = (v.1 * s.2 - v.2 * s.1).natAbs
    rw [Int.natAbs_mul, show D.natAbs = 1 from hvw, one_mul]
  · conv_lhs => rw [hsum]
    rw [ofAdd_add, ofAdd_zsmul, ofAdd_zsmul, map_mul, map_zpow, map_zpow]

/-- Injectivity on a torus read off any basis. -/
theorem injective_of_slopeDistance_eq_one {K : Type*} [Group K]
    (U : Multiplicative (ℤ × ℤ) →* K) {v w : ℤ × ℤ} (hvw : slopeDistance v w = 1)
    (hfree : ∀ a n : ℤ, U (ofAdd v) ^ a * U (ofAdd w) ^ n = 1 → a = 0 ∧ n = 0) : Injective U := by
  refine (injective_iff_map_eq_one U).2 fun s hs => ?_
  obtain ⟨s, rfl⟩ := Multiplicative.ofAdd.surjective s
  obtain ⟨a, n, -, hU, rfl⟩ := exists_zpow_mul_zpow_eq U hvw s
  obtain ⟨rfl, rfl⟩ := hfree a n (hU.symm.trans hs)
  simp

namespace IsBandSplitting

variable {GA G : Type} [Group GA] [Group G] {ι : GA →* G} {t : G} {h : GA}
  {U₀ U₁ : Multiplicative (ℤ × ℤ) →* G} {g : GA} {v₀ w₀ v w r : ℤ × ℤ}

/-- **A slope crossing more often** keeps the other torus injective. -/
theorem exists_injective_of_two_le (hs : IsBandSplitting ι t h) (hg : g ∉ Subgroup.zpowers h)
    (hb₀ : slopeDistance v₀ w₀ = 1) (hv₀ : U₀ (ofAdd v₀) = ι h) (hw₀ : U₀ (ofAdd w₀) = t)
    (hb : slopeDistance v w = 1) (hv : U₁ (ofAdd v) = ι h) (hw : U₁ (ofAdd w) = ι g * t)
    (hr : IsCoprime r.1 r.2) (hd : 2 ≤ slopeDistance v₀ r) :
    ∃ (K : Type) (_ : Group K) (Φ : G →* K),
      Φ (U₀ (ofAdd r)) = 1 ∧ Injective (Φ.comp U₁) := by
  obtain ⟨x, d, hd', hU, hrd⟩ := exists_zpow_mul_zpow_eq U₀ hb₀ r
  have hxd : IsCoprime x d := by
    obtain ⟨a, b, hab⟩ := hr
    refine ⟨a * v₀.1 + b * v₀.2, a * w₀.1 + b * w₀.2, ?_⟩
    rw [hrd] at hab
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hab
    linear_combination hab
  obtain ⟨K, _, Φ, hΦr, -, hΦfree⟩ := hs.exists_amalgamHom hxd (hd'.symm ▸ hd)
  refine ⟨K, inferInstance, Φ, by rwa [hU, hv₀, hw₀], ?_⟩
  refine injective_of_slopeDistance_eq_one _ hb fun a n he => hΦfree g hg a n ?_
  rwa [MonoidHom.comp_apply, MonoidHom.comp_apply, hv, hw] at he

/-- **A slope crossing once** keeps the other torus injective when some homomorphism to `ℤ` kills
it and the fibre but not the second class of that torus. -/
theorem exists_injective_of_hom (hs : IsBandSplitting ι t h)
    (hb₀ : slopeDistance v₀ w₀ = 1) (hv₀ : U₀ (ofAdd v₀) = ι h) (hw₀ : U₀ (ofAdd w₀) = t)
    (hb : slopeDistance v w = 1) (hv : U₁ (ofAdd v) = ι h) (hw : U₁ (ofAdd w) = ι g * t)
    (hd : slopeDistance v₀ r = 1) (ζ : G →* Multiplicative ℤ) (hζh : ζ (ι h) = 1)
    (hζr : ζ (U₀ (ofAdd r)) = 1) (hζw : ζ (ι g * t) ≠ 1) :
    ∃ (K : Type) (_ : Group K) (Φ : G →* K),
      Φ (U₀ (ofAdd r)) = 1 ∧ Injective (Φ.comp U₁) := by
  obtain ⟨x, d, hd', hU, -⟩ := exists_zpow_mul_zpow_eq U₀ hb₀ r
  obtain ⟨Φ, hΦι, -, hΦr⟩ := hs.exists_retraction x (hd'.trans hd)
  refine ⟨GA × Multiplicative ℤ, inferInstance, Φ.prod ζ,
    Prod.ext (by rwa [MonoidHom.prod_apply, hU, hv₀, hw₀]) hζr, ?_⟩
  refine injective_of_slopeDistance_eq_one _ hb fun a n he => ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hv, hw] at he
  have h2 := congrArg Prod.snd he
  simp only [Prod.snd_mul, Prod.pow_snd, MonoidHom.prod_apply, hζh, one_zpow, one_mul,
    Prod.snd_one] at h2
  have hn : n = 0 := by
    have h3 := congrArg Multiplicative.toAdd h2
    rw [toAdd_zpow, toAdd_one, smul_eq_mul] at h3
    exact (mul_eq_zero.1 h3).resolve_right fun h0 =>
      hζw (Multiplicative.toAdd.injective (h0.trans toAdd_one.symm))
  subst hn
  have h1 := congrArg Prod.fst he
  simp only [zpow_zero, mul_one, Prod.pow_fst, MonoidHom.prod_apply, Prod.fst_one,
    show Φ (ι h) = h from DFunLike.congr_fun hΦι h] at h1
  refine ⟨?_, rfl⟩
  by_contra ha
  exact hs.not_isOfFinOrder (isOfFinOrder_iff_zpow_eq_one.2 ⟨a, ha, h1⟩)

/-- A slope crossing once is killed by a homomorphism to the group of the complement in which the
fibre has infinite order, and it kills only classes of the other torus crossing at least twice. -/
theorem two_le_slopeDistance_of_retraction (hs : IsBandSplitting ι t h)
    (hg : g ∉ Subgroup.zpowers h) (hb₀ : slopeDistance v₀ w₀ = 1) (hv₀ : U₀ (ofAdd v₀) = ι h)
    (hw₀ : U₀ (ofAdd w₀) = t) (hb : slopeDistance v w = 1) (hv : U₁ (ofAdd v) = ι h)
    (hw : U₁ (ofAdd w) = ι g * t) (hd : slopeDistance v₀ r = 1) :
    ∃ Φ : G →* GA, Φ (U₀ (ofAdd r)) = 1 ∧ (∀ n : ℤ, Φ (U₁ (ofAdd v)) ^ n = 1 → n = 0) ∧
      ∀ c : ℤ × ℤ, IsCoprime c.1 c.2 → Φ (U₁ (ofAdd c)) = 1 → 2 ≤ slopeDistance v c := by
  obtain ⟨x, d, hd', hU, -⟩ := exists_zpow_mul_zpow_eq U₀ hb₀ r
  obtain ⟨Φ, hΦι, hΦt, hΦr⟩ := hs.exists_retraction x (hd'.trans hd)
  have hΦh : Φ (ι h) = h := DFunLike.congr_fun hΦι h
  have hinf : ∀ n : ℤ, h ^ n = 1 → n = 0 := fun n hn => by
    by_contra ha
    exact hs.not_isOfFinOrder (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, ha, hn⟩)
  refine ⟨Φ, by rwa [hU, hv₀, hw₀], fun n hn => hinf n (by rwa [hv, hΦh] at hn),
    fun c hc hΦc => ?_⟩
  obtain ⟨a, n, hn, hUc, hcn⟩ := exists_zpow_mul_zpow_eq U₁ hb c
  rw [hUc, hv, hw, map_mul, map_zpow, map_zpow, hΦh, map_mul, hΦt,
    show Φ (ι g) = g from DFunLike.congr_fun hΦι g] at hΦc
  rw [← hn]
  by_contra hlt
  rcases (show n = 0 ∨ n * n = 1 from by
    rcases Int.natAbs_eq n with e | e <;> rcases (show n.natAbs = 0 ∨ n.natAbs = 1 by omega)
      with e' | e' <;> rw [e, e'] <;> simp) with rfl | hnn
  · rw [zpow_zero, mul_one] at hΦc
    rw [hcn, hinf a hΦc] at hc
    simp [isCoprime_zero_left] at hc
  · have hm : (g * h ^ (-(x * d))) ^ n ∈ Subgroup.zpowers h := by
      rw [eq_inv_of_mul_eq_one_right hΦc]
      exact inv_mem (zpow_mem (Subgroup.mem_zpowers h) a)
    have hm' := zpow_mem hm n
    rw [← zpow_mul, hnn, zpow_one] at hm'
    exact hg ((Subgroup.mul_mem_cancel_right _ (zpow_mem (Subgroup.mem_zpowers h) _)).1 hm')

end IsBandSplitting

/-- If the class of the complement is a power of the fibre, the two tori have one group. -/
theorem range_eq_range_of_mem_zpowers {GA G : Type} [Group GA] [Group G] {ι : GA →* G} {t : G}
    {h g : GA} {U₀ U₁ : Multiplicative (ℤ × ℤ) →* G} {v₀ w₀ v w : ℤ × ℤ}
    (hg : g ∈ Subgroup.zpowers h) (hb₀ : slopeDistance v₀ w₀ = 1) (hv₀ : U₀ (ofAdd v₀) = ι h)
    (hw₀ : U₀ (ofAdd w₀) = t) (hb : slopeDistance v w = 1) (hv : U₁ (ofAdd v) = ι h)
    (hw : U₁ (ofAdd w) = ι g * t) : U₁.range = U₀.range := by
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 hg
  have hh : ι h ∈ U₀.range := ⟨_, hv₀⟩
  have ht : t ∈ U₀.range := ⟨_, hw₀⟩
  have hh' : ι h ∈ U₁.range := ⟨_, hv⟩
  have hgh : ι g = ι h ^ m := by rw [← map_zpow, hm]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨s, rfl⟩
    obtain ⟨s, rfl⟩ := Multiplicative.ofAdd.surjective s
    obtain ⟨a, n, -, hU, -⟩ := exists_zpow_mul_zpow_eq U₁ hb s
    rw [hU, hv, hw, hgh]
    exact mul_mem (zpow_mem hh a) (zpow_mem (mul_mem (zpow_mem hh m) ht) n)
  · rintro _ ⟨s, rfl⟩
    obtain ⟨s, rfl⟩ := Multiplicative.ofAdd.surjective s
    obtain ⟨a, n, -, hU, -⟩ := exists_zpow_mul_zpow_eq U₀ hb₀ s
    have ht' : t ∈ U₁.range := by
      rw [show t = (ι h ^ m)⁻¹ * U₁ (ofAdd w) by rw [hw, hgh, inv_mul_cancel_left]]
      exact mul_mem (inv_mem (zpow_mem hh' m)) ⟨_, rfl⟩
    rw [hU, hv₀, hw₀]
    exact mul_mem (zpow_mem hh' a) (zpow_mem ht' n)

variable {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 3) P] {k : ℕ}

/-- A homomorphism to `ℤ` does not see the path along which a torus is carried to the base
point. -/
theorem map_boundaryClassHom_eq (T : BoundaryTori P k) (i : Fin k) {x₀ : P}
    (γ δ : Path x₀ (boundaryTorusMap T i (1, 1))) (φ : FundamentalGroup P x₀ →* Multiplicative ℤ)
    (s : Multiplicative (ℤ × ℤ)) :
    φ (boundaryClassHom T i γ s) = φ (boundaryClassHom T i δ s) := by
  set a := boundaryClassHom T i γ s with ha
  have hγ : fundamentalGroupMulEquivOfPath γ a = torusClassHom (boundaryTorusMap T i) s :=
    MulEquiv.apply_symm_apply _ _
  have h1 : boundaryClassHom T i δ s = fundamentalGroupMulEquivOfPath (γ.trans δ.symm) a := by
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, hγ]
    refine (fundamentalGroupMulEquivOfPath δ).symm_apply_eq.2 ?_
    have h := FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply δ.symm
      (torusClassHom (boundaryTorusMap T i) s)
    rw [Path.symm_symm] at h
    exact h.symm
  rw [h1, FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, MulAut.conj_apply, map_mul,
    map_mul, map_inv, mul_comm, inv_mul_cancel_left]

end Manifold3.CyclicSurgery
