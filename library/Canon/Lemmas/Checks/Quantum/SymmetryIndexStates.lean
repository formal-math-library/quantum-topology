/-
The states that have an index, and the number of their indices.
-/
import Canon.Lemmas.Analysis.CStarAlgebra.CommonVector
import Canon.Lemmas.Quantum.Lattice.ProductState
import Canon.Lemmas.Quantum.Lattice.ProjectiveImplementers

/-!
# Which states have an index

A symmetry that maps the algebra of a region onto itself gives every state at most one index.  A
state with long range order in the region has none: if projections `p 0, p 1, …` that leave every
finite volume have one value other than `0` and `1`, and `p 0` has this value together with each of
them, then no irreducible representation is quasi-equivalent to the restricted state.

* `Checks.Quantum.isSymmetryIndex_unique`: at most one index.
* `Checks.Quantum.not_isSymmetryIndex_of_order`: long range order excludes an index.
* `Checks.Quantum.exists_not_isSymmetryIndex`: the even mixture of the two product states of a
  qubit chain has no index on the half chain.
-/

open Filter Topology groupCohomology
open Quantum.Lattice Quantum.Lattice.IsQuasiLocalAlgebra
open scoped InnerProductSpace ComplexOrder

universe u v

namespace Checks.Quantum

variable {V : Type v} [DecidableEq V] {A : Type u} [CStarAlgebra A] {d : V → ℕ}
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι} {Γ : Set V}
  {G : Type} [Group G] {β : G → A ≃⋆ₐ[ℂ] A} {ω : A →ₗ[ℂ] ℂ}

/-- **At most one index.** When the symmetry maps the algebra of the region onto itself, no
functional has two indices. -/
theorem isSymmetryIndex_unique
    (hβ : ∀ g, β g '' (hι.regionAlgebra Γ : Set A) = hι.regionAlgebra Γ)
    {κ κ' : H2 (Rep.trivial ℤ G (Additive Circle))} (h : hι.IsSymmetryIndex Γ β ω κ)
    (h' : hι.IsSymmetryIndex Γ β ω κ') : κ = κ' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hπ, hρ, he, hw, hκ⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hπ', hρ', he', hw', hκ'⟩ := h'
  exact eq_of_hasProjectiveClass hβ hπ hρ he hw hκ hπ' hρ' he' hw' hκ'

/-- A vector fixed by a family of elements has a counterpart in every quasi-equivalent
representation. -/
theorem exists_fixed_of_isQuasiEquivalent {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {ρ : B →⋆ₐ[ℂ] (K →L[ℂ] K)} (he : ρ.IsQuasiEquivalent π)
    {p : ℕ → B} {v : H} (hv : v ≠ 0) (hp : ∀ m, π (p m) v = v) :
    ∃ w : K, w ≠ 0 ∧ ∀ m, ρ (p m) w = w := by
  obtain ⟨e, he⟩ := he
  let S : Submodule ℂ H := ⨅ m, LinearMap.ker ((π (p m) - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H)
  have hS : IsClosed (S : Set H) := by
    simp only [S, Submodule.coe_iInf]
    exact isClosed_iInter fun m => (π (p m) - 1).isClosed_ker
  have : CompleteSpace S := hS.completeSpace_coe
  have hmemS : ∀ x, x ∈ S ↔ ∀ m, π (p m) x = x := fun x => by simp [S, sub_eq_zero]
  have hq : S.starProjection ∈ π.generatedVonNeumannAlgebra := by
    refine (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection _).2
      fun y hy => ?_
    rw [Submodule.range_starProjection, Module.End.mem_invtSubmodule]
    intro x hx
    refine (hmemS _).2 fun m => ?_
    have hc := (VonNeumannAlgebra.mem_commutant_iff.1 hy) _
      (π.apply_mem_generatedVonNeumannAlgebra (p m))
    have := congrArg (fun T => T x) hc
    simpa [(hmemS x).1 hx m] using this
  obtain ⟨r, hr⟩ := e.surjective ⟨S.starProjection, hq⟩
  have hfix : ∀ m, ρ (p m) * (r : K →L[ℂ] K) = r := fun m => by
    refine congrArg Subtype.val (a₁ := ⟨ρ (p m), ρ.apply_mem_generatedVonNeumannAlgebra _⟩ * r)
      (e.injective (Subtype.ext ?_))
    rw [map_mul, hr]
    show (e ⟨ρ (p m), _⟩ : H →L[ℂ] H) * S.starProjection = S.starProjection
    rw [he (p m) _ rfl]
    exact ContinuousLinearMap.ext fun x =>
      (hmemS _).1 (Submodule.starProjection_apply_mem S x) m
  have hr0 : (r : K →L[ℂ] K) ≠ 0 := fun h0 => hv (by
    rw [← Submodule.starProjection_eq_self_iff.2 ((hmemS v).2 hp)]
    have h1 := congrArg Subtype.val hr
    rw [show r = 0 from Subtype.ext h0, map_zero] at h1
    exact (DFunLike.congr_fun h1 v).symm)
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hr0
  exact ⟨(r : K →L[ℂ] K) x, hx, fun m => DFunLike.congr_fun (hfix m) x⟩

/-- Bounded elements that leave every finite volume commute with every element in the limit. -/
theorem tendsto_commutator_zero (hι : IsQuasiLocalAlgebra d ι) {p : ℕ → A} (hp : ∀ m, ‖p m‖ ≤ 1)
    (hfar : ∀ (X : Finset V) (a : VolumeOp d X), ∀ᶠ m in atTop, Commute (p m) (ι X a)) (a : A) :
    Tendsto (fun m => p m * a - a * p m) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨b, hb, hmem⟩ := Metric.dense_iff.1 hι.dense a (ε / 2) (half_pos hε)
  obtain ⟨X, c, rfl⟩ := Set.mem_iUnion.1 hmem
  filter_upwards [hfar X c] with m hm
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hb
  have h1 : p m * a - a * p m = p m * (a - ι X c) - (a - ι X c) * p m := by
    rw [mul_sub, sub_mul, hm.eq]
    abel
  rw [dist_zero_right, h1]
  refine (norm_sub_le _ _).trans_lt ?_
  have h2 := (norm_mul_le (p m) (a - ι X c)).trans
    (mul_le_of_le_one_left (norm_nonneg _) (hp m))
  have h3 := (norm_mul_le (a - ι X c) (p m)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (hp m))
  linarith

/-- If a functional has one value on a projection `q` and on its product with `r`, then `r` fixes
the vector of `q` in the GNS representation. -/
theorem apply_apply_eq_of_isStarProjection {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {φ : B →ₗ[ℂ] ℂ} {π : B →⋆ₐ[ℂ] (H →L[ℂ] H)} {Ω : H} (hπ : π.IsGNSTriple φ Ω) {q r : B}
    (hq : IsStarProjection q) (hr : IsStarProjection r) (h : Commute q r) (he : φ (q * r) = φ q) :
    π r (π q Ω) = π q Ω := by
  have h1 : star (r * q - q) * (r * q - q) = q - q * r := by
    have h2 : r * q - q = -(q * (1 - r)) := by rw [mul_sub, mul_one, h.eq, neg_sub]
    have h3 : (1 - r) * q = q * (1 - r) := by rw [mul_sub, sub_mul, one_mul, mul_one, h.eq]
    have h4 : (1 - r) * (1 - r) = 1 - r := hr.one_sub.isIdempotentElem.eq
    rw [h2, star_neg, neg_mul_neg, star_mul, hq.isSelfAdjoint.star_eq,
      hr.one_sub.isSelfAdjoint.star_eq, h3, ← mul_assoc, mul_assoc q (1 - r) q, h3, ← mul_assoc,
      hq.isIdempotentElem.eq, mul_assoc, h4, mul_sub, mul_one]
  have h5 : π (r * q - q) Ω = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), hπ.inner_apply_apply, h1, map_sub, he, sub_self]
  rw [map_sub, map_mul] at h5
  exact sub_eq_zero.1 h5

/-- **Long range order excludes an index.** Let `p 0, p 1, …` be projections of the region that
leave every finite volume.  If a state gives all of them one value, neither `0` nor `1`, and gives
it to the products `p 0 * p m` too, it has no index. -/
theorem not_isSymmetryIndex_of_order {p : ℕ → hι.regionAlgebra Γ}
    (hp : ∀ m, IsStarProjection (p m))
    (hfar : ∀ (X : Finset V) (a : VolumeOp d X), ∀ᶠ m in atTop, Commute (p m : A) (ι X a))
    (hcomm : ∀ m, Commute (p 0) (p m)) (hω : ω 1 = 1) {c : ℂ} (h0 : c ≠ 0) (h1 : c ≠ 1)
    (hc : ∀ m, ω (p m) = c ∧ ω (p 0 * p m) = c) (κ : H2 (Rep.trivial ℤ G (Additive Circle))) :
    ¬ hι.IsSymmetryIndex Γ β ω κ := by
  rintro ⟨H, _, _, _, π, Ω, K, _, _, _, ρ, w, hπ, hρ, he, -, -⟩
  let φ := hι.restrictRegion Γ ω
  have hφ : ∀ m, φ (p m) = c ∧ φ (p 0 * p m) = c := hc
  have hφ1 : φ 1 = 1 := hω
  -- a vector on which all the projections are one, and one on which they vanish
  obtain ⟨x, hx0, hx⟩ := exists_fixed_of_isQuasiEquivalent he (p := p) (v := π (p 0) Ω)
    (fun h => h0 (by rw [← (hφ 0).1, ← hπ.inner_apply, h, inner_zero_right]))
    fun m => apply_apply_eq_of_isStarProjection hπ (hp 0) (hp m) (hcomm m)
      ((hφ m).2.trans (hφ 0).1.symm)
  obtain ⟨y, hy0, hy⟩ := exists_fixed_of_isQuasiEquivalent he (p := fun m => 1 - p m)
    (v := π (1 - p 0) Ω)
    (fun h => h1 (by
      have h2 := hπ.inner_apply (1 - p 0)
      rw [h, inner_zero_right, map_sub] at h2
      rw [hφ1, (hφ 0).1] at h2
      exact (sub_eq_zero.1 h2.symm).symm))
    fun m => apply_apply_eq_of_isStarProjection hπ (hp 0).one_sub (hp m).one_sub
      (((Commute.one_left _).sub_left ((Commute.one_right _).sub_right (hcomm m)))) (by
        rw [sub_mul, one_mul, mul_sub, mul_one, map_sub, map_sub, map_sub, map_sub, (hφ m).2,
          (hφ m).1, (hφ 0).1]
        ring)
  -- the second vector is close to the images of the first
  obtain ⟨b, hb⟩ := (hρ.denseRange_apply hx0).exists_dist_lt y
    (half_pos (norm_pos_iff.2 hy0))
  have : IsClosed (hι.regionAlgebra Γ : Set A) := hι.isClosed_regionAlgebra Γ
  let _ : CStarAlgebra (hι.regionAlgebra Γ) := StarSubalgebra.cstarAlgebra (hι.regionAlgebra Γ)
  have hnorm : ∀ a, ‖ρ a‖ ≤ ‖a‖ := NonUnitalStarAlgHom.norm_apply_le ρ
  have hpn : ∀ m, ‖p m‖ ≤ 1 := fun m => (hp m).norm_le
  have ht : Tendsto (fun m => ρ (p m * b - b * p m) x) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ((ρ _).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hnorm _) (norm_nonneg _))) ?_
    simpa using (tendsto_commutator_zero hι hpn hfar b).norm.mul_const ‖x‖
  have hf : Tendsto (fun m => ρ (p m) (ρ b x - y)) atTop (𝓝 (ρ b x)) := by
    refine tendsto_sub_nhds_zero_iff.1 (ht.congr fun m => ?_)
    have hym : ρ (p m) y = 0 := by simpa using hy m
    simp [hx m, hym]
  have hle : ‖ρ b x‖ ≤ ‖ρ b x - y‖ := le_of_tendsto hf.norm (.of_forall fun m =>
    ((ρ (p m)).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) ((hnorm _).trans (hpn m))))
  rw [dist_comm, dist_eq_norm] at hb
  have := norm_sub_norm_le y (ρ b x)
  rw [norm_sub_rev] at this
  linarith

/-- The even mixture of the product state with all sites in the first basis vector and the one with
all sites in the second has no index on the half chain, whatever the symmetry. -/
theorem exists_not_isSymmetryIndex {A : Type u} [CStarAlgebra A]
    {ι : ∀ X : Finset ℤ, VolumeOp (fun _ => 2) X →⋆ₐ[ℂ] A}
    (hι : IsQuasiLocalAlgebra (fun _ => 2) ι) :
    ∃ ω : A →ₗ[ℂ] ℂ, CStarAlgebra.IsState ω ∧ ∀ (G : Type) [Group G] (β : G → A ≃⋆ₐ[ℂ] A)
      (κ : H2 (Rep.trivial ℤ G (Additive Circle))), ¬ hι.IsSymmetryIndex (Set.Ici 0) β ω κ := by
  obtain ⟨v, hv⟩ := exists_isVacuum hι
  have hflip : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ∈
      unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  obtain ⟨α, hα⟩ := hι.exists_siteAut (fun _ => ⟨_, hflip⟩)
  let P : ℕ → A := fun m => ι {(m : ℤ)} (vacuumProj 2 {(m : ℤ)})
  have hP : ∀ m, IsStarProjection (P m) := fun m => (isStarProjection_vacuumProj _).map _
  have hv0 : ∀ m, v (α (P m)) = 0 := fun m => by
    rw [hα, hv.apply_local, vacuumProj, star_productOp, productOp_mul, productOp_mul,
      opMatrix_productOp]
    refine Finset.prod_eq_zero (Finset.mem_univ ⟨(m : ℤ), Finset.mem_singleton_self _⟩) ?_
    simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.single_apply, Matrix.vecMul,
      dotProduct]
  have hvP : ∀ m, v (P 0 * P m) = 1 := fun m =>
    (hv.isState.apply_compress (hP m) (hv.apply_proj _) (P 0)).2.trans (hv.apply_proj _)
  have hvα : ∀ m, v (α (P 0 * P m)) = 0 := fun m => by
    have h := (hv.isState.apply_compress ((hP m).map α).one_sub (by
      rw [map_sub, hv.isState.apply_one, hv0, sub_zero]) (α (P 0))).2
    rw [mul_sub, mul_one, map_sub, sub_eq_self] at h
    rwa [map_mul]
  let ω : A →ₗ[ℂ] ℂ := (1 / 2 : ℂ) • (v + v.comp α.toAlgEquiv.toLinearMap)
  have hω : ∀ a, ω a = 1 / 2 * (v a + v (α a)) := fun a => rfl
  have hω1 : ω 1 = 1 := by
    rw [hω, map_one α, hv.isState.apply_one]
    norm_num
  refine ⟨ω, ⟨fun a => ?_, hω1⟩, fun G _ β κ => ?_⟩
  · rw [hω, map_mul α, map_star α]
    exact mul_nonneg (by simp) (add_nonneg (hv.isState.apply_star_mul_self_nonneg _)
      (hv.isState.apply_star_mul_self_nonneg _))
  · refine not_isSymmetryIndex_of_order
      (p := fun m => ⟨P m, hι.apply_mem_regionAlgebra (by simp) _⟩)
      (fun m => ⟨Subtype.ext (hP m).isIdempotentElem.eq, Subtype.ext (hP m).isSelfAdjoint.star_eq⟩)
      (fun X a => ?_) (fun m => ?_) hω1 (c := 1 / 2) (by norm_num) (by norm_num)
      (fun m => ⟨?_, ?_⟩) κ
    · have h := (Nat.cast_injective (R := ℤ)).tendsto_cofinite.eventually
        X.finite_toSet.compl_mem_cofinite
      rw [Nat.cofinite_eq_atTop] at h
      exact h.mono fun m hm => hι.commute_apply (Finset.disjoint_singleton_left.2 hm) _ _
    · rcases eq_or_ne m 0 with rfl | hm
      · exact Commute.refl _
      · exact Subtype.ext (hι.commute_apply (Finset.disjoint_singleton.2 (by
          exact_mod_cast hm.symm)) _ _)
    · show ω (P m) = _
      rw [hω, hv0, hv.apply_proj, add_zero, mul_one]
    · show ω (P 0 * P m) = _
      rw [hω, hvα, hvP, add_zero, mul_one]

end Checks.Quantum
