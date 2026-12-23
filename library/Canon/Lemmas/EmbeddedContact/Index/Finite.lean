/-
Transverse intersections of surfaces in the symplectisation are isolated.
-/
import Canon.Lemmas.EmbeddedContact.Index.Basic
import Canon.Lemmas.EmbeddedContact.Index.Volume
import Canon.Lemmas.Manifold.ImmersionInjOn

/-!
# Transverse intersections are isolated

## Main results

* `EmbeddedContact.eventually_eq_of_intersectionSign_ne_zero`: a transverse intersection is the only
  one near it.
* `EmbeddedContact.TransverseOn.finite`: there are finitely many in a compact set.
-/

open Filter Function Manifold3 Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M}
  {D D' : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [TopologicalSpace D'] [ChartedSpace ℂ D']
  {g : D → ℝ × M} {g' : D' → ℝ × M}

/-- A transverse intersection is the only intersection near it. -/
theorem eventually_eq_of_intersectionSign_ne_zero (hα : IsContactForm o α) {r : D × D'}
    (hg : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g r.1)
    (hg' : ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g' r.2) (hr : g r.1 = g' r.2)
    (h : intersectionSign α g g' r.1 r.2 ≠ 0) : ∀ᶠ x in 𝓝 r, g x.1 = g' x.2 → x = r := by
  have hgd := hg.mdifferentiableAt one_ne_zero
  have hgd' := hg'.mdifferentiableAt one_ne_zero
  let I := 𝓘(ℝ, ℝ).prod (𝓡 3)
  let φ := extChartAt I (g r.1)
  let δ : D × D' → ℝ × EuclideanSpace ℝ (Fin 3) := fun x => φ (g x.1) - φ (g' x.2)
  have hφ : ContMDiffAt I 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 1 φ (g r.1) := contMDiffAt_extChartAt
  have hδ : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) 1 δ r :=
    (hφ.comp r (hg.comp r contMDiffAt_fst)).sub
      (ContMDiffAt.comp r (hr ▸ hφ) (hg'.comp r contMDiffAt_snd))
  have hinj : Injective (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      δ r) := by
    let E := ℝ × EuclideanSpace ℝ (Fin 3)
    let Φ (y : ℝ × M) : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) φ y
    let A : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I g r.1
    let B : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I g' r.2
    have h1 := ((hφ.mdifferentiableAt one_ne_zero).hasMFDerivAt.comp r
      (hgd.hasMFDerivAt.comp r (hasMFDerivAt_fst (x := r)))).sub
      (((hr ▸ hφ : ContMDiffAt I 𝓘(ℝ, E) 1 φ (g' r.2)).mdifferentiableAt
        one_ne_zero).hasMFDerivAt.comp r (hgd'.hasMFDerivAt.comp r (hasMFDerivAt_snd (x := r))))
    let L : ℂ × ℂ →L[ℝ] E := mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) δ r
    have h2 : ∀ q : ℂ × ℂ, L q = Φ (g r.1) (A q.1) - Φ (g' r.2) (B q.2) := fun q =>
      congrArg (fun L : ℂ × ℂ →L[ℝ] E => L q) h1.mfderiv
    have h3 : Injective (Φ (g r.1)) :=
      (isInvertible_mfderiv_extChartAt (mem_extChartAt_source (g r.1))).injective
    have h4 : Injective (Manifold.sumDeriv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) I g g' r.1 r.2) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2
        ((intersectionSign_ne_zero_iff hα hgd hgd').1 h)
    refine (injective_iff_map_eq_zero L).2 fun q hq => ?_
    rw [h2, ← hr, ← map_sub] at hq
    have h5 : A q.1 - B q.2 = 0 := (map_eq_zero_iff _ h3).1 hq
    have h6 := h4 (a₁ := (q.1, -q.2)) (a₂ := 0) (by
      refine Eq.trans ?_ (h5.trans (map_zero _).symm)
      exact (congrArg (A q.1 + ·) (map_neg B q.2)).trans (sub_eq_add_neg _ _).symm)
    obtain ⟨h7, h8⟩ := Prod.ext_iff.1 h6
    exact Prod.ext h7 (neg_eq_zero.1 h8)
  obtain ⟨U, hU, hi⟩ := Manifold.exists_mem_nhds_injOn_of_injective_mfderiv hδ hinj
  filter_upwards [hU] with x hx he
  refine hi hx (mem_of_mem_nhds hU) ?_
  simp only [δ, he, hr, sub_self]

/-- Transverse surfaces meet in finitely many pairs of a compact set. -/
theorem TransverseOn.finite [T2Space M] [T2Space D] [T2Space D'] (hα : IsContactForm o α)
    {U : Set D} {U' : Set D'} (hU : IsOpen U) (hU' : IsOpen U')
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g U)
    (hg' : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) 1 g' U') {C : Set (D × D')}
    (hC : IsCompact C) (hCU : C ⊆ U ×ˢ U') (h : TransverseOn α g g' C) :
    (C ∩ {r | g r.1 = g' r.2}).Finite := by
  have hK : IsCompact (C ∩ {r | g r.1 = g' r.2}) := by
    refine hC.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed
      (f := fun r : D × D' => (g r.1, g' r.2)) (t := diagonal (ℝ × M)) ?_ hC.isClosed
        isClosed_diagonal) inter_subset_left
    exact (hg.continuousOn.comp continuousOn_fst fun r hr => (hCU hr).1).prodMk
      (hg'.continuousOn.comp continuousOn_snd fun r hr => (hCU hr).2)
  choose! W hW using fun (r : D × D') (hr : r ∈ C ∩ {r | g r.1 = g' r.2}) =>
    eventually_iff_exists_mem.1 (eventually_eq_of_intersectionSign_ne_zero hα
      (hg.contMDiffAt (hU.mem_nhds (hCU hr.1).1)) (hg'.contMDiffAt (hU'.mem_nhds (hCU hr.1).2))
      hr.2 (h r hr.1 hr.2))
  obtain ⟨t, htC, ht⟩ := hK.elim_nhds_subcover W fun r hr => (hW r hr).1
  refine t.finite_toSet.subset fun x hx => ?_
  obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 (ht hx)
  rw [(hW r (htC r hr)).2 x hxr hx.2]
  exact hr

end EmbeddedContact
