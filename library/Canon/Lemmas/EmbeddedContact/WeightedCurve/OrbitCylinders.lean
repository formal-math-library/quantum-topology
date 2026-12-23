/-
Limits of curves near closed Reeb orbits are cylinders.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Cylinders
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LimitPoints
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LocalLimits
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OrbitLimits

/-!
# Curves near closed orbits

A holomorphic curve with multiplicities that lies in the cylinders over finitely many closed Reeb
orbits consists of such cylinders.  So thick curves that approach these cylinders converge to them,
with the multiplicities that one sees on discs across the cylinders.

## Main results

* `EmbeddedContact.IsWeightedCurve.exists_eq_cylinderWeight_of_mem`: curves over closed orbits.
* `EmbeddedContact.TendstoCurve.eventually_eq_mul`: discs across a cylinder see its multiplicity.
* `EmbeddedContact.tendstoCurve_cylinders`: thick curves near closed orbits tend to cylinders.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric FarFloer.Taubes Manifold3 Manifold3.Reeb

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {C : Set M} {S : Set (Set M)}

/-- Near a point of a closed orbit there are no other ones, out of finitely many. -/
theorem eventually_mem_of_mem_reebOrbits (hα : IsContactForm o α) (hS : S.Finite)
    (hSr : S ⊆ reebOrbits α) (hC : C ∈ reebOrbits α) {x : M} (hx : x ∈ C) :
    ∀ᶠ y in 𝓝 x, ∀ C' ∈ S, y ∈ C' → C' = C := by
  refine (eventually_all_finite hS).2 fun C' hC' => ?_
  by_cases h : C' = C
  · exact .of_forall fun _ _ => h
  · filter_upwards [(isCompact_of_mem_reebOrbits hα (hSr hC')).isClosed.isOpen_compl.mem_nhds
      fun h' => h (eq_of_mem_reebOrbits hα (hSr hC') hC h' hx)] with y hy hy'
    exact (hy hy').elim

variable [CompactSpace M]

/-- **Holomorphic discs over closed orbits** have no energy. -/
theorem IsHolomorphicMap.extDeriv_projDeriv_eq_zero (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) (hS : S.Finite) (hSr : S ⊆ reebOrbits α) {φ : ℂ → ℝ × M} {U : Set ℂ}
    (hφ : IsHolomorphicMap X U φ) (hU : IsOpen U) (h : ∀ z ∈ U, ∃ C ∈ S, (φ z).2 ∈ C) {z : ℂ}
    (hz : z ∈ U) (v w : ℂ) : Manifold.extDeriv (𝓡 3) α (φ z).2
      ![(planeMap ∅ φ).projDeriv z v, (planeMap ∅ φ).projDeriv z w] = 0 := by
  obtain ⟨ϕ, hϕ⟩ := exists_isReebFlow hα
  obtain ⟨C, hC, hzC⟩ := h z hz
  have h1 := (hφ.1.contMDiffAt (hU.mem_nhds hz)).continuousAt
  have h2 {W : Set ℂ} (hW : W ∈ 𝓝 0) : ∀ᶠ z' in 𝓝 z, ∃ w ∈ W, leafMap ϕ (φ z) w = φ z' := by
    have h3 := eventually_exists_leafMap_eq hα hϕ (hSr hC) hzC 0 hW
    rw [leafMap_zero hϕ] at h3
    filter_upwards [h1.eventually h3,
      h1.eventually (continuous_snd.continuousAt.eventually
        (eventually_mem_of_mem_reebOrbits hα hS hSr (hSr hC) hzC)), hU.mem_nhds hz] with z' h3 h4 h5
    obtain ⟨C', hC', h6⟩ := h z' h5
    exact h3 (h4 C' hC' h6 ▸ h6)
  obtain ⟨R, hR, hl⟩ := exists_curveDeriv_leafMap hϕ (φ z) 0
  rcases hφ.exists_factor hX.toIsInvariantStructure hU (isHolomorphicMap_leafMap hα hX hϕ (φ z))
    isOpen_univ hz (mem_univ 0) (leafMap_zero hϕ _).symm (fun h3 => by
      simpa [h3] using congrArg Prod.fst (hl 1)) with ⟨N, hN, N', hN', h3⟩ | ⟨θ, hθ, hθ0, h3⟩
  · obtain ⟨z', hz', h4, w, hw, h5⟩ := ((eventually_mem_nhdsWithin (a := z) (s := {z}ᶜ)).and
      (eventually_nhdsWithin_of_eventually_nhds ((eventually_mem_set.2 hN).and (h2 hN')))).exists
    exact (hz' (h3 z' h4 w hw h5.symm)).elim
  · have h4 (v : ℂ) : (planeMap ∅ φ).projDeriv z v = (deriv θ z * v).im • R := by
      have h5 := congrArg Prod.snd ((congrFun (pairDeriv_congr h3) v).trans
        ((isHolomorphicMap_leafMap hα hX hϕ (φ z)).curveDeriv_comp isOpen_univ
          hθ.differentiableAt (mem_univ _) v))
      rw [hθ0, hl] at h5
      exact h5
    rw [Complex.zero_im, hϕ.2.1] at hR
    let η : Space [⋀^Fin 2]→L[ℝ] ℝ := Manifold.extDeriv (𝓡 3) α (φ z).2
    rw [h4, h4]
    refine (η.toAlternatingMap.map_vecCons_smul ![(deriv θ z * w).im • R] _ R).trans ?_
    exact (congrArg ((deriv θ z * v).im • ·) (hR.2 _)).trans (smul_zero _)

/-- **Curves over closed orbits** are cylinders. -/
theorem IsWeightedCurve.exists_eq_cylinderWeight_of_mem (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) {m : ℝ × M → ℕ} (hm : IsWeightedCurve X univ m) (hS : S.Finite)
    (hSr : S ⊆ reebOrbits α) (h : ∀ p, m p ≠ 0 → ∃ C ∈ S, p.2 ∈ C) :
    ∃ q, IsOrbitSet α q ∧ (∀ C ∈ q.support, C ∈ S) ∧ m = cylinderWeight q := by
  obtain ⟨q, hq, h1⟩ := IsWeightedCurve.exists_eq_cylinderWeight (T := ⊥) hα hX
    (fun p _ => hm p (mem_univ p)) fun φ hφ h1 z hz v w =>
      hφ.extDeriv_projDeriv_eq_zero hα hX hS hSr isOpen_ball (fun z hz => h _ (h1 z hz).2) hz v w
  have h2 : m = cylinderWeight q := funext fun p => h1 p (EReal.bot_lt_coe _)
  refine ⟨q, hq, fun C hC => ?_, h2⟩
  obtain ⟨γ, T, -, hγ⟩ := hq C hC
  have h3 : γ 0 ∈ C := hγ ▸ mem_range_self 0
  obtain ⟨C', hC', h4⟩ := h (0, γ 0) (h2 ▸ cylinderWeight_ne_zero_iff.2 ⟨C, hC, h3⟩)
  rwa [eq_of_mem_reebOrbits hα (hq C hC) (hSr hC') h3 h4]

variable {ϕ : ℝ → M → M} {q : Set M →₀ ℕ} {Z : ℕ → Set (ℝ × M)} {c : ℕ → (ℂ → ℝ × M) → ℤ}
  {a : ℕ → ℝ}

omit [CompactSpace M] in
/-- **Discs across the cylinder** over a closed orbit see its multiplicity. -/
theorem TendstoCurve.eventually_eq_mul (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (hϕ : IsReebFlow α ϕ) (hc : ∀ n, IsDiscCount (Z n) (c n)) (hq : IsOrbitSet α q)
    (hZ : TendstoCurve α X univ Z c a (cylinderWeight q)) (hC : C ∈ reebOrbits α) {D : ℂ → ℝ × M}
    (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D) (hD0 : (D 0).2 ∈ C)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ C' ∈ q.support, (D z).2 ∈ C' → z = 0)
    (hs : intersectionSign α (leafMap ϕ (D 0)) D 0 0 ≠ 0) :
    ∀ᶠ n in atTop, c n (fun z => raise (a n) (D z)) =
      intersectionSign α (leafMap ϕ (D 0)) D 0 0 * q C := by
  by_cases hqC : q C = 0
  · filter_upwards [hZ.eventually_notMem (D '' closedBall 0 1)
      ((isCompact_closedBall _ _).image hD.continuous) (subset_univ _) (by
        rintro - ⟨z, hz, rfl⟩
        by_contra hm
        obtain ⟨C', hC', h1⟩ := cylinderWeight_ne_zero_iff.1 hm
        obtain rfl := h z hz C' hC' h1
        obtain rfl := eq_of_mem_reebOrbits hα (hq C' hC') hC h1 hD0
        exact Finsupp.mem_support_iff.1 hC' hqC)] with n hn
    rw [hqC, Nat.cast_zero, mul_zero]
    have h1 : ContDiff ℝ ∞ fun t : ℝ => t + a n := contDiff_id.add contDiff_const
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × M => p.1 + a n :=
      h1.contMDiff.comp contMDiff_fst
    have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (raise (a n) : ℝ × M → ℝ × M) := h2.prodMk contMDiff_snd
    have h4 := h3.comp hD
    exact (hc n).eq_zero h4 fun z hz => hn _ ⟨z, hz, rfl⟩
  · have h0 := leafMap_zero hϕ (D 0)
    have h1 : cylinderWeight q (D 0) = q C := cylinderWeight_eq hα hq hC hD0
    have h2 := isHolomorphicMap_leafMap hα hX hϕ (D 0)
    have h3 := hZ.eventually_eq (leafMap ϕ (D 0)) D ⟨h2.1.mono (subset_univ _), fun z _ =>
      h2.2 z (mem_univ z)⟩ hD (fun _ _ => mem_univ _) h0.symm (fun U hU => ?_) (fun z hz =>
        ⟨fun hm => ?_, ?_⟩) hs
    · rwa [h0, h1] at h3
    · have h4 := eventually_exists_leafMap_eq_of_cylinderWeight hα hϕ hq
        (Finsupp.mem_support_iff.2 hqC) hD0 0 hU
      rw [h0] at h4
      rwa [h0, h1]
    · obtain ⟨C', hC', h1⟩ := cylinderWeight_ne_zero_iff.1 hm
      exact h z hz C' hC' h1
    · rintro rfl
      rwa [h1]

/-- **Thick curves near closed orbits** tend to cylinders, if they have the right numbers of
intersections with discs across these cylinders. -/
theorem tendstoCurve_cylinders (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (hϕ : IsReebFlow α ϕ) (hc : ∀ n, IsDiscCount (Z n) (c n)) (h : ∀ x, IsThickAt X Z c a x)
    (hS : S.Finite) (hSr : S ⊆ reebOrbits α) (hq : ∀ C ∈ q.support, C ∈ S)
    (h0 : ∀ K : Set (ℝ × M), IsCompact K → (∀ p ∈ K, ∀ C ∈ S, p.2 ∉ C) →
      ∀ᶠ n in atTop, ∀ p ∈ K, raise (a n) p ∉ Z n)
    (hD : ∀ C ∈ S, ∃ D : ℂ → ℝ × M, ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D ∧ (D 0).2 ∈ C ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, ∀ C' ∈ S, (D z).2 ∈ C' → z = 0) ∧
        intersectionSign α (leafMap ϕ (D 0)) D 0 0 = 1 ∧
          ∀ᶠ n in atTop, c n (fun z => raise (a n) (D z)) = q C) :
    TendstoCurve α X univ Z c a (cylinderWeight q) := by
  refine tendstoCurve_of_subseq fun φ hφ => ?_
  obtain ⟨ψ, hψ, w, hw, h1⟩ := exists_tendstoCurve_of_isThickAt hX (fun n => hc (φ n)) isOpen_univ
    fun x _ => (h x).comp hφ
  have hφψ := hφ.comp hψ
  obtain ⟨q', hq', hqS, rfl⟩ := hw.exists_eq_cylinderWeight_of_mem hα hX hS hSr fun p hp => by
    by_contra! h2
    have h3 : {q : ℝ × M | ∀ C ∈ S, q.2 ∉ C} ∈ 𝓝 p := (eventually_all_finite hS).2 fun C hC =>
      continuous_snd.continuousAt.eventually_mem
        ((isCompact_of_mem_reebOrbits hα (hSr hC)).isClosed.isOpen_compl.mem_nhds (h2 C hC))
    obtain ⟨K, hK, hKS, hKc⟩ := local_compact_nhds h3
    obtain ⟨n, ⟨p', hp', h4⟩, h5⟩ := ((h1.eventually_exists_mem hX (fun n => hc (φ (ψ n))) hw hp
      hK).and (hφψ.tendsto_atTop.eventually (h0 K hKc hKS))).exists
    exact h5 p' hp' h4
  suffices h2 : q' = q from ⟨ψ, hψ, h2 ▸ h1⟩
  refine Finsupp.ext fun C => ?_
  by_cases hC : C ∈ S
  · obtain ⟨D, hD, hD0, h2, h3, h4⟩ := hD C hC
    have h5 := h1.eventually_eq_mul hα hX hϕ (fun n => hc (φ (ψ n))) hq' (hSr hC) hD hD0
      (fun z hz C' hC' => h2 z hz C' (hqS C' hC')) (by simp [h3])
    obtain ⟨n, h6, h7⟩ := (h5.and (hφψ.tendsto_atTop.eventually h4)).exists
    rw [h3, one_mul] at h6
    exact_mod_cast h6.symm.trans h7
  · rw [Finsupp.notMem_support_iff.1 fun h => hC (hqS C h),
      Finsupp.notMem_support_iff.1 fun h => hC (hq C h)]

end EmbeddedContact
