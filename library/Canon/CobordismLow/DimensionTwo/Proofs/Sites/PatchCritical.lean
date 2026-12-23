import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Classes
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Slot
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibrewiseCalculus
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.TotalTangent
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Critical points in parts with a form

The tangent planes along a patch are the images of its derivative.  So a point of a patch is
critical for the last time exactly when the derivative of that time along the patch vanishes: in a
fold form on the fold over a critical value, in an extremum form at the minimum or maximum of the
function.  A part with an extremum form, or with a concave fold form, has at most one critical point
in each member.

## Main results

* `CobordismLow.Sites.IsPatchOf.verticalTangent_eq`: the tangent planes.
* `CobordismLow.Sites.IsPatchOf.surjects_iff`: critical points.
* `CobordismLow.Sites.fold_critical_iff`, `eq_of_fold_critical`: fold forms.
* `CobordismLow.Sites.eq_of_extremum_critical`: extremum forms.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open scoped Topology

namespace CobordismLow.Sites

variable {m N : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory} {σ : BordismFamily 2 m k a.len}
  {W : Set (Point 2 a.len)} {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
  {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}

/-- The points of a patch lie in the part. -/
theorem IsPatchOf.mem_inter (h : IsPatchOf σ.total W dom φ)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom) :
    inclPoint N (φ q, q.2) ∈ W ∩ σ.total := by
  rw [← h.image_eq]
  exact mem_image_of_mem _ hq

/-- The tangent planes along a patch are the images of its derivative. -/
theorem IsPatchOf.verticalTangent_eq (h : IsPatchOf σ.total W dom φ)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom) :
    verticalTangent σ.total (inclPoint N (φ q, q.2)) =
      (LinearMap.range (fibreDeriv φ q).toLinearMap).map (inclLinear 2 N).toLinearMap := by
  obtain ⟨u, s⟩ := q
  set p := inclPoint N (φ (u, s), s)
  have hU : {x : Fin 2 → ℝ | (x, s) ∈ dom} ∈ 𝓝 u :=
    (h.isOpen.preimage (Continuous.prodMk_left s)).mem_nhds hq
  have hle : (LinearMap.range (fibreDeriv φ (u, s)).toLinearMap).map
      (inclLinear 2 N).toLinearMap ≤ verticalTangent σ.total p := by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    refine Submodule.subset_span ?_
    have h₁ : v ∈ tangentConeAt ℝ {x : Fin 2 → ℝ | (x, s) ∈ dom} u := by
      rw [← univ_inter {x : Fin 2 → ℝ | (x, s) ∈ dom}, tangentConeAt_inter_nhds hU,
        tangentConeAt_univ]
      trivial
    have h₂ := (h.smooth.hasFDerivAt hq).hasFDerivWithinAt.mapsTo_tangent_cone h₁
    have h₃ : inclLinear 2 N '' ((fun x ↦ φ (x, s)) '' {x | (x, s) ∈ dom}) ⊆
        fibre σ.total p.2 := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hmem := (h.mem_inter hx).2
      simp only [p, inclPoint_eq] at hmem ⊢
      exact hmem
    refine tangentConeAt_mono h₃ ?_
    rw [show p.1 = inclLinear 2 N (φ (u, s)) by simp [p, inclPoint_eq],
      tangentConeAt_image _ _ projLinear_inclLinear]
    exact mem_image_of_mem _ h₂
  obtain ⟨hd, hfin⟩ := σ.finrank_verticalTangent_total (h.mem_inter hq).2
  refine (Submodule.eq_of_le_of_finrank_eq hle ?_).symm
  rw [← (Submodule.equivMapOfInjective (inclLinear 2 N).toLinearMap
    (Function.LeftInverse.injective projLinear_inclLinear) _).finrank_eq, hd]
  exact (LinearMap.finrank_range_of_inj (h.injective_fibreDeriv _ hq)).trans
    (Module.finrank_fin_fun ℝ)

/-- A point of a patch submerses onto the last time exactly when the derivative of that time along
the patch does not vanish. -/
theorem IsPatchOf.surjects_iff (h : IsPatchOf σ.total W dom φ)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom) :
    SurjectsOntoTimesFrom (verticalTangent σ.total (inclPoint N (φ q, q.2))) 1 ↔
      ∃ v, (fibreDeriv φ q v).2 1 ≠ 0 := by
  rw [h.verticalTangent_eq hq]
  refine ⟨fun hs ↦ ?_, fun ⟨v, hv⟩ w ↦ ?_⟩
  · obtain ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, hv⟩ := hs 1
    exact ⟨v, (hv 1 le_rfl).trans_ne one_ne_zero⟩
  · refine ⟨_, Submodule.mem_map_of_mem
      (LinearMap.mem_range_self _ ((w 1 / (fibreDeriv φ q v).2 1) • v)), fun j hj ↦ ?_⟩
    obtain rfl : j = 1 := le_antisymm (Fin.le_last j) hj
    change (fibreDeriv φ q ((w 1 / (fibreDeriv φ q v).2 1) • v)).2 1 = w 1
    rw [map_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv]

/-- A point of a patch is critical for the last time exactly when the derivative of that time
vanishes. -/
theorem IsPatchOf.not_surjects_iff (h : IsPatchOf σ.total W dom φ)
    {f : (Fin 2 → ℝ) → ℝ} {f' : (Fin 2 → ℝ) →L[ℝ] ℝ}
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom)
    (hf : ∀ x, (x, q.2) ∈ dom → (φ (x, q.2)).2 1 = f x) (hf' : HasFDerivAt f f' q.1) :
    ¬ SurjectsOntoTimesFrom (verticalTangent σ.total (inclPoint N (φ q, q.2))) 1 ↔ f' = 0 := by
  have h₁ : HasFDerivAt (fun x ↦ (φ (x, q.2)).2 1)
      (((ContinuousLinearMap.proj 1).comp (ContinuousLinearMap.snd ℝ _ _)).comp
        (fibreDeriv φ q)) q.1 :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin 2 → ℝ))).hasFDerivAt.comp q.1
      (h.smooth.hasFDerivAt (q := q) hq)
  have h₂ : HasFDerivAt (fun x ↦ (φ (x, q.2)).2 1) f' q.1 :=
    hf'.congr_of_eventuallyEq (eventuallyEq_of_mem
      ((h.isOpen.preimage (Continuous.prodMk_left q.2)).mem_nhds hq) hf)
  rw [h.surjects_iff hq, ← h₁.unique h₂]
  simp [ContinuousLinearMap.ext_iff]

/-- In a fold form the critical points are the points of the fold over critical values. -/
theorem fold_critical_iff {ε : ℝ} (hε : ε ≠ 0) {μ : ℝ × Canon.TopologicalSimplex a.len → ℝ}
    (h : IsPatchOf σ.total W dom φ) (hμ : IsSmoothAlongFibres μ univ)
    (ht : ∀ q ∈ dom, (φ q).2 1 = μ (q.1 0, q.2) + ε * q.1 1 ^ 2)
    {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len} (hq : q ∈ dom) :
    ¬ SurjectsOntoTimesFrom (verticalTangent σ.total (inclPoint N (φ q, q.2))) 1 ↔
      q.1 1 = 0 ∧ deriv (fun x ↦ μ (x, q.2)) (q.1 0) = 0 := by
  have hd : HasDerivAt (fun x ↦ μ (x, q.2)) (deriv (fun x ↦ μ (x, q.2)) (q.1 0)) (q.1 0) :=
    ((hμ.1 (q.1 0, q.2) trivial).differentiableAt (by simp)).hasDerivAt
  have hf : HasFDerivAt (fun x : Fin 2 → ℝ ↦ μ (x 0, q.2) + ε * x 1 ^ 2)
      (deriv (fun x ↦ μ (x, q.2)) (q.1 0) • ContinuousLinearMap.proj (R := ℝ) 0 +
        ε • ((2 * q.1 1) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1)) q.1 := by
    have h₀ : HasFDerivAt (fun x : Fin 2 → ℝ ↦ μ (x 0, q.2))
        (deriv (fun x ↦ μ (x, q.2)) (q.1 0) • ContinuousLinearMap.proj (R := ℝ) 0) q.1 :=
      hd.comp_hasFDerivAt (f := fun x : Fin 2 → ℝ ↦ x 0) q.1 (hasFDerivAt_apply 0 q.1)
    refine h₀.add ?_
    have h₁ : HasFDerivAt (fun f : Fin 2 → ℝ ↦ f 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) q.1 :=
      hasFDerivAt_apply 1 q.1
    simpa using (h₁.pow 2).const_mul ε
  rw [h.not_surjects_iff hq (fun x hx ↦ ht _ hx) hf]
  refine ⟨fun he ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by simp [h₁, h₂]⟩
  have h₀ := DFunLike.congr_fun he (Pi.single 0 1)
  have h₁ := DFunLike.congr_fun he (Pi.single 1 1)
  simp [hε] at h₀ h₁
  exact ⟨h₁, h₀⟩

/-- A concave fold has at most one critical point in each member. -/
theorem eq_of_fold_critical {m : ℝ → ℝ} (hm : IsConcave m) {x y : ℝ} (hx : deriv m x = 0)
    (hy : deriv m y = 0) : x = y := by
  have h : StrictAnti (deriv m) := strictAnti_of_deriv_neg fun z ↦ by
    have := hm z
    rwa [iteratedDeriv_succ, iteratedDeriv_one] at this
  exact h.injective (hx.trans hy.symm)

/-- A function of the plane whose second derivative has a sign has at most one critical point. -/
theorem eq_of_extremum_critical {ε : ℝ} {F : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → ℝ}
    (hF : IsSmoothAlongFibres F univ)
    (hsign : ∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F) q v v) {s}
    {x y : Fin 2 → ℝ} (hx : fibreDeriv F (x, s) = 0) (hy : fibreDeriv F (y, s) = 0) : x = y := by
  by_contra hxy
  have hv : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hxy)
  have hD := hF.fibreDeriv isOpen_univ
  have key : ∀ r : ℝ, HasDerivAt (fun r : ℝ ↦ ε * fibreDeriv F (x + r • (y - x), s) (y - x))
      (ε * fibreDeriv (fibreDeriv F) (x + r • (y - x), s) (y - x) (y - x)) r := fun r ↦ by
    have hline : HasDerivAt (fun r : ℝ ↦ x + r • (y - x)) (y - x) r := by
      simpa using ((hasDerivAt_id r).smul_const (y - x)).const_add x
    have h₂ : HasFDerivAt (fun z : Fin 2 → ℝ ↦ fibreDeriv F (z, s))
        (fibreDeriv (fibreDeriv F) (x + r • (y - x), s)) (x + r • (y - x)) :=
      hD.hasFDerivAt (q := (x + r • (y - x), s)) trivial
    have h₃ : HasDerivAt (fun r : ℝ ↦ fibreDeriv F (x + r • (y - x), s))
        (fibreDeriv (fibreDeriv F) (x + r • (y - x), s) (y - x)) r :=
      HasFDerivAt.comp_hasDerivAt (l := fun z : Fin 2 → ℝ ↦ fibreDeriv F (z, s)) r h₂ hline
    have h₄ : HasDerivAt (fun r : ℝ ↦ fibreDeriv F (x + r • (y - x), s) (y - x))
        (fibreDeriv (fibreDeriv F) (x + r • (y - x), s) (y - x) (y - x)) r := by
      simpa using h₃.clm_apply (hasDerivAt_const r (y - x))
    exact h₄.const_mul ε
  have hmono : StrictMono fun r : ℝ ↦ ε * fibreDeriv F (x + r • (y - x), s) (y - x) :=
    strictMono_of_hasDerivAt_pos key fun r ↦ hsign _ _ hv
  exact absurd (hmono zero_lt_one) (by simp [hx, hy])

end CobordismLow.Sites
