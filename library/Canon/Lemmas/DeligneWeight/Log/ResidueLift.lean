/-
Logarithmic forms on a complex manifold with given residues.
-/
import Canon.Lemmas.DeligneWeight.Forms.Germ
import Canon.Lemmas.DeligneWeight.Log.HolomorphicForm
import Canon.Lemmas.DeligneWeight.Log.ResidueExact
import Canon.Lemmas.DeligneWeight.Log.ResidueGlue
import Canon.Lemmas.DeligneWeight.Purity.HodgeNear

/-!
# Logarithmic forms with given residues

Let a form on the multiple points of a normal crossings divisor of a complex manifold be holomorphic
near the points over a point `x` and change by the sign when the branches are permuted.  Near `x` it
is the residue of a logarithmic form.

## Main results

* `FurtherNotions.DeligneWeight.exists_form_of_mem_signForms`
-/

open Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open FurtherNotions.WeightFiltration (complexStructure)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

open MultiplePoint

variable {d m k : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] [IsManifold (𝓡 (2 * d)) ∞ M] {D : Set M}
  {x : M}

/-- A holomorphic form on the multiple points over `x` that changes by the sign when the branches
are permuted is the residue of a logarithmic form. -/
theorem exists_isResidue_of_mem_signForms (hD : IsNormalCrossings d D)
    {α : openForms (𝓡 (2 * (d - m))) (⊤ : Opens (MultiplePoint d D m))}
    (hα : α ∈ signForms (N := MultiplePoint d D m) (d - m) (Equiv.Perm.sign (α := Fin m)))
    (h : α ∈ hodgeNear {p | p.point = x} fun k => k)
    (h' : openForms.deriv ⊤ α ∈ hodgeNear {p | p.point = x} fun k => k) :
    ∃ η ∈ openForms.ofDegree (𝓡 (2 * d)) hD.compl (m + k : ℕ), IsLogFormAt D m (η.1 (m + k)) x ∧
      ∀ p : MultiplePoint d D m, p.point = x → IsResidue (η.1 (m + k)) (α.1 k) p := by
  classical
  obtain ⟨e, T, he, hx⟩ := hD x
  obtain ⟨L, hL⟩ := exists_restrictForm_apply_eq (d - m) k
  -- the sheets through `x` and the points on them
  let S (J : Fin m ↪ Fin d) (hJ : ∀ i, J i ∈ T) : Sheet d D m := ⟨e, T, he, J, hJ⟩
  let P (J : Fin m ↪ Fin d) (hJ : ∀ i, J i ∈ T) (hJ0 : ∀ i, e x (J i) = 0) : MultiplePoint d D m :=
    (S J hJ).pointAt (e.map_source hx) hJ0
  have hP J hJ hJ0 : (S J hJ).Contains (P J hJ hJ0).point (P J hJ hJ0).germ :=
    (S J hJ).contains_pointAt _ _
  have hPx J hJ hJ0 : (P J hJ hJ0).point = x := e.left_inv hx
  let c J hJ hJ0 := complexSheetChart (S J hJ) (P J hJ hJ0)
  have hc J hJ hJ0 : c J hJ hJ0 (P J hJ hJ0) = restrictCoord J (e x) := by
    rw [complexSheetChart_apply, hPx]
  let a J hJ hJ0 := inChart (c J hJ hJ0) (α.1 k)
  let b (J : Fin m ↪ Fin d) : (Fin (d - m) → ℂ) → (Fin (d - m) → ℂ) [⋀^Fin k]→L[ℂ] ℂ :=
    if hJ : (∀ i, J i ∈ T) ∧ ∀ i, e x (J i) = 0 then fun u => L (a J hJ.1 hJ.2 u) else 0
  have hb J hJ hJ0 : b J = fun u => L (a J hJ hJ0 u) := dif_pos ⟨hJ, hJ0⟩
  have key J hJ hJ0 : ∀ᶠ u in 𝓝 (restrictCoord J (e x)), DifferentiableAt ℂ (a J hJ hJ0) u ∧
      a J hJ hJ0 u ∈ antiLT (.lsmul ℝ ℂ Complex.I) 1 k := by
    have h1 := (isComplexChart_complexSheetChart (S J hJ) (P J hJ hJ0)).eventually_differentiableAt
      (hP J hJ hJ0) (.of_forall fun q => (α.2 k q).1 trivial) (h k _ (hPx J hJ hJ0)) <| by
        filter_upwards [h' (k + 1) _ (hPx J hJ hJ0)] with q hq
        rwa [openForms.deriv_apply α (Opens.mem_top q)] at hq
    rwa [show complexSheetChart (S J hJ) (P J hJ hJ0) (P J hJ hJ0) = _ from hc J hJ hJ0] at h1
  have hb1 : ∀ J : Fin m ↪ Fin d, (∀ i, J i ∈ T) → (∀ i, e x (J i) = 0) →
      ∀ᶠ u in 𝓝 (restrictCoord J (e x)), DifferentiableAt ℂ (b J) u := fun J hJ hJ0 => by
    filter_upwards [key J hJ hJ0] with u hu
    rw [hb J hJ hJ0]
    exact L.differentiableAt.comp u hu.1
  have hb2 : ∀ J : Fin m ↪ Fin d, (∀ i, J i ∈ T) → (∀ i, e x (J i) = 0) → ∀ σ : Equiv.Perm (Fin m),
      ∀ᶠ u in 𝓝 (restrictCoord J (e x)),
        b (σ.toEmbedding.trans J) u = (Equiv.Perm.sign σ : ℤ) • b J u := fun J hJ hJ0 σ => by
    have hut : (c J hJ hJ0).target ∈ 𝓝 (restrictCoord J (e x)) := by
      rw [← hc J hJ hJ0]
      exact (c J hJ hJ0).open_target.mem_nhds ((c J hJ hJ0).map_source (hP J hJ hJ0))
    filter_upwards [hut] with u hu
    rw [hb J hJ hJ0, hb (σ.toEmbedding.trans J) (fun i => hJ _) fun i => hJ0 _]
    have h1 : Manifold.pullback (𝓡 (2 * (d - m))) (𝓡 (2 * (d - m))) (σ⁻¹ • ·) (α.1 k) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) • α.1 k := by
      rw [← Equiv.Perm.sign_inv]
      exact congrArg (fun β => β.1 k) (hα σ⁻¹)
    have h2 := inChart_permute (S := S J hJ) (p₁ := P (σ.toEmbedding.trans J) (fun i => hJ _)
      fun i => hJ0 _) σ⁻¹ hu (α.1 k)
    rw [h1] at h2
    exact (congrArg L h2).trans ((L.map_smul ((Equiv.Perm.sign σ : ℤ) : ℂ) (a J hJ hJ0 u)).trans
      (Int.cast_smul_eq_zsmul ℂ (Equiv.Perm.sign σ : ℤ) (L (a J hJ hJ0 u))))
  obtain ⟨η, hη, hres⟩ := exists_isLogAt_isResidueAt (T := T) (x := e x) b hb1 hb2
  obtain ⟨θ, hθ, hθη⟩ := he.exists_openForms hD hx hη.eventually_contDiffAt
  have hθη' := (he.eventually_eq_ofChart_iff hx).1 hθη
  refine ⟨θ, hθ, (he.isLogFormAt_iff hx).2
    (hη.congr (hθη'.mono fun z hz h0 => (hz h0).symm)), fun p hp => ?_⟩
  obtain ⟨J, hJ, hp'⟩ := exists_contains he p (hp ▸ hx)
  have hJ0 : ∀ i, e x (J i) = 0 := hp ▸ hp'.apply_column
  refine (isResidue_iff hp' (P J hJ hJ0)).2 ?_
  rw [complexSheetChart_apply, hp]
  refine (hres J hJ hJ0).congr ?_ ?_
  · rw [extendCoord_restrictCoord J hJ0]
    exact hθη'.mono fun z hz h0 => (hz h0).symm
  · filter_upwards [key J hJ hJ0] with u hu
    rw [hb J hJ hJ0]
    exact hL _ hu.2

omit [T2Space M] [IsManifold (𝓡 (2 * d)) ∞ M] in
/-- A logarithmic form near a point is one near the points nearby. -/
theorem IsLogFormAt.eventually {l : ℤ} {η : (x : M) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ}
    (h : IsLogFormAt D l η x) : ∀ᶠ y in 𝓝 x, IsLogFormAt D l η y := by
  obtain ⟨e, T, he, hx, h⟩ := h
  filter_upwards [(e.continuousAt hx).eventually h.eventually, e.open_source.mem_nhds hx]
    with y hy hye
  exact ⟨e, T, he, hye, hy⟩

/-- **Existence of logarithmic forms with given residues**: near a point of a compact complex
manifold, a form on the multiple points that is holomorphic there and changes by the sign when the
branches are permuted is the residue of a logarithmic form. -/
theorem exists_form_of_mem_signForms [CompactSpace M] {hD : IsNormalCrossings d D} {N : Set M}
    (hN : N ∈ 𝓝 x) {n : ℤ} {α : openForms (𝓡 (2 * (d - m))) (⊤ : Opens (MultiplePoint d D m))}
    (hα : α ∈ signForms (N := MultiplePoint d D m) (d - m) (Equiv.Perm.sign (α := Fin m)))
    (hn : α ∈ openForms.ofDegree (𝓡 (2 * (d - m))) ⊤ (n - m))
    (h : α ∈ hodgeNear (point ⁻¹' N) fun k => k)
    (h' : openForms.deriv ⊤ α ∈ hodgeNear (point ⁻¹' N) fun k => k) :
    ∃ N' ∈ 𝓝 x, ∃ η ∈ (logForms hD).P N' n m,
      ∀ p : MultiplePoint d D m, p.point ∈ N' → ∀ k, IsResidue (η.1 (m + k)) (α.1 k) p := by
  have h0 {η : openForms (𝓡 (2 * d)) hD.compl} {j : ℕ} (hη : η.1 (m + j) = 0) (hj : α.1 j = 0)
      (p : MultiplePoint d D m) : IsResidue (η.1 (m + j)) (α.1 j) p := by
    rw [hη, hj]
    exact .of_isLogFormAt (zero_mem (logFormsOver hD univ (m - 1)) p.point trivial (m + j))
  by_cases hk : ∃ k : ℕ, (k : ℤ) = n - m
  · obtain ⟨k, hk⟩ := hk
    have hx : {p : MultiplePoint d D m | p.point = x} ⊆ point ⁻¹' N := fun p hp => by
      rw [mem_preimage, show p.point = x from hp]
      exact mem_of_mem_nhds hN
    obtain ⟨η, hη, hlog, hres⟩ := exists_isResidue_of_mem_signForms (k := k) hD hα
      (hodgeNear_anti hx h) (hodgeNear_anti hx h')
    have := compactSpace (m := m) hD
    have h1 := (continuous_point (D := D) (m := m)).isClosedMap.eventually_nhds_fiber x
      fun p hp => (hres p hp).eventually
    have hη' (j : ℕ) (hj : j ≠ m + k) : η.1 j = 0 := hη j (by exact_mod_cast hj)
    refine ⟨_, hlog.eventually.and h1, η, ⟨?_, fun y hy j => ?_⟩, fun p hp j => ?_⟩
    · rwa [show n = (m + k : ℕ) by push_cast; omega]
    · by_cases hj : j = m + k
      · exact hj ▸ hy.1
      · rw [hη' j hj]
        exact zero_mem (logFormsOver hD univ m) y trivial j
    · by_cases hj : j = k
      · exact hj ▸ hp.2 p rfl
      · exact h0 (hη' _ (by omega)) (hn j (by omega)) p
  · exact ⟨univ, univ_mem, 0, zero_mem _, fun p _ j => h0 rfl (hn j fun h => hk ⟨j, h⟩) p⟩

end FurtherNotions.DeligneWeight
