/-
Derivatives along a manifold and along a vector space commute.
-/
import Canon.Lemmas.BareCurves.Linear.FamilyEquation

/-!
# Mixed derivatives on a manifold

## Main result

* `BareCurves.fderiv_mfderiv_comm`: derivatives along a manifold, possibly with boundary, and along
  a vector space commute.
-/

open Filter Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

variable {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace H]
  {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N] [IsManifold K ∞ N]
  {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Derivatives in two directions commute, also at the boundary. -/
private theorem fderivWithin_comm {f : G × V → E} {R : Set G} (hR : UniqueDiffOn ℝ R) {x₀ : G}
    (hx : x₀ ∈ R) (hx' : x₀ ∈ closure (interior R)) {z₀ : V}
    (hf : ContDiffWithinAt ℝ ∞ f (R ×ˢ univ) (x₀, z₀)) (v : G) (c : V) :
    fderiv ℝ (fun z => fderivWithin ℝ (fun x => f (x, z)) R x₀ v) z₀ c =
      fderivWithin ℝ (fun x => fderiv ℝ (fun z => f (x, z)) z₀ c) R x₀ v := by
  have hU : UniqueDiffOn ℝ (R ×ˢ (univ : Set V)) := hR.prod uniqueDiffOn_univ
  have hxz : (x₀, z₀) ∈ R ×ˢ (univ : Set V) := ⟨hx, mem_univ _⟩
  set D := fderivWithin ℝ f (R ×ˢ univ) with hD
  have h1 : ContDiffWithinAt ℝ 1 D (R ×ˢ univ) (x₀, z₀) :=
    hf.fderivWithin_right hU (by norm_cast) hxz
  have h2 := (h1.differentiableWithinAt (by simp)).hasFDerivWithinAt
  set D' := fderivWithin ℝ D (R ×ˢ univ) (x₀, z₀)
  have h3 : ∀ᶠ q in 𝓝[R ×ˢ univ] (x₀, z₀), HasFDerivWithinAt f (D q) (R ×ˢ univ) q := by
    have h4 := (hf.of_le (m := 1) (by norm_cast)).eventually (by simp)
    rw [insert_eq_of_mem hxz] at h4
    filter_upwards [h4] with q hq
    exact (hq.differentiableWithinAt (by simp)).hasFDerivWithinAt
  have h4 (z : V) : HasFDerivWithinAt (fun x : G => (x, z)) (.inl ℝ G V) R x₀ :=
    (hasFDerivWithinAt_id x₀ R).prodMk (hasFDerivWithinAt_const z x₀ R)
  have h5 (x : G) (z : V) : HasFDerivAt (fun z : V => (x, z)) (.inr ℝ G V) z :=
    (hasFDerivAt_const x z).prodMk (hasFDerivAt_id z)
  have h6 (z : V) : MapsTo (fun x : G => (x, z)) R (R ×ˢ univ) := fun x hx => ⟨hx, mem_univ _⟩
  have h7 {x : G} (hx : x ∈ R) : MapsTo (fun z : V => (x, z)) univ (R ×ˢ univ) :=
    fun z _ => ⟨hx, mem_univ _⟩
  have h8 : (fun z => fderivWithin ℝ (fun x => f (x, z)) R x₀ v) =ᶠ[𝓝 z₀]
      fun z => D (x₀, z) (v, 0) := by
    have h9 : Tendsto (fun z : V => (x₀, z)) (𝓝 z₀) (𝓝[R ×ˢ univ] (x₀, z₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Continuous.prodMk_right x₀).tendsto z₀,
        .of_forall fun z => h7 hx (mem_univ z)⟩
    filter_upwards [h9.eventually h3] with z hz
    exact congrArg (fun L : G →L[ℝ] E => L v)
      ((hz.comp x₀ (h4 z) (h6 z)).fderivWithin (hR x₀ hx))
  have h9 : (fun x => fderiv ℝ (fun z => f (x, z)) z₀ c) =ᶠ[𝓝[R] x₀] fun x => D (x, z₀) (0, c) := by
    have h10 : Tendsto (fun x : G => (x, z₀)) (𝓝[R] x₀) (𝓝[R ×ˢ univ] (x₀, z₀)) :=
      tendsto_nhdsWithin_iff.2 ⟨((Continuous.prodMk_left z₀).tendsto x₀).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx => h6 z₀ hx⟩
    filter_upwards [h10.eventually h3, eventually_mem_nhdsWithin] with x hx hxR
    have h11 := hx.comp z₀ (h5 x z₀).hasFDerivWithinAt (h7 hxR)
    rw [hasFDerivWithinAt_univ] at h11
    exact congrArg (fun L : V →L[ℝ] E => L c) h11.fderiv
  have h10 := h2.comp z₀ (h5 x₀ z₀).hasFDerivWithinAt (h7 hx)
  rw [hasFDerivWithinAt_univ] at h10
  have h11 := (h2.comp x₀ (h4 z₀) (h6 z₀)).clm_apply (hasFDerivWithinAt_const ((0 : G), c) x₀ R)
  have e1 : fderiv ℝ (fun z => fderivWithin ℝ (fun x => f (x, z)) R x₀ v) z₀ c =
      D' (0, c) (v, 0) := by
    rw [h8.fderiv_eq]
    refine (congrArg (fun L : V →L[ℝ] E => L c)
      (h10.clm_apply (hasFDerivAt_const (v, (0 : V)) z₀)).fderiv).trans ?_
    simp
  have e2 : fderivWithin ℝ (fun x => fderiv ℝ (fun z => f (x, z)) z₀ c) R x₀ v =
      D' (v, 0) (0, c) := by
    rw [h9.fderivWithin_eq (h9.self_of_nhdsWithin hx)]
    refine (congrArg (fun L : G →L[ℝ] E => L v) (h11.fderivWithin (hR x₀ hx))).trans ?_
    simp
  have h0 : (2 : WithTop ℕ∞) ≤ ∞ := by norm_cast
  have h12 := hf.isSymmSndFDerivWithinAt (by simpa [minSmoothness_of_isRCLikeNormedField] using h0)
    hU (by
      rw [interior_prod_eq, closure_prod_eq, interior_univ, closure_univ]
      exact ⟨hx', mem_univ _⟩) hxz
  rw [e1, e2]
  exact h12.eq (0, c) (v, 0)

/-- **Derivatives along a manifold and along a vector space commute**, also at the boundary. -/
theorem fderiv_mfderiv_comm {f : N → V → E} {p : N} {z₀ : V}
    (hf : ContMDiffAt (K.prod 𝓘(ℝ, V)) 𝓘(ℝ, E) ∞ (fun q : N × V => f q.1 q.2) (p, z₀)) (v : G)
    (c : V) : fderiv ℝ (fun z => (mfderiv K 𝓘(ℝ, E) (fun q => f q z) p v : E)) z₀ c =
      (mfderiv K 𝓘(ℝ, E) (fun q => fderiv ℝ (f q) z₀ c) p v : E) := by
  set e := extChartAt K p
  have h1 : ContDiffWithinAt ℝ ∞ (fun x : G × V => f (e.symm x.1) x.2) (range K ×ˢ univ)
      (e p, z₀) := by
    have h2 := (contMDiffAt_iff.1 hf).2
    have h3 : range (K.prod 𝓘(ℝ, V)) = range K ×ˢ univ :=
      range_prodMap.trans (congrArg (range K ×ˢ ·) range_id)
    rw [h3, extChartAt_prod] at h2
    exact h2
  have h2 : ∀ᶠ z in 𝓝 z₀, MDifferentiableAt K 𝓘(ℝ, E) (fun q => f q z) p := by
    filter_upwards [((Continuous.prodMk_right p).tendsto z₀).eventually
      ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1 (hf.of_le (by simp)))] with z hz
    exact (hz.comp p (f := fun q => (q, z))
      (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt K 𝓘(ℝ, E) (fun q => fderiv ℝ (f q) z₀ c) p := by
    have h4 := (contMDiffAt_mfderiv_family (K := 𝓘(ℝ, V)) (v := (p, ⟨z₀, c⟩)) hf).comp p
      (f := fun q => (q, (⟨z₀, c⟩ : TangentBundle 𝓘(ℝ, V) V)))
      (contMDiffAt_id.prodMk contMDiffAt_const)
    refine (h4.mdifferentiableAt (by simp)).congr_of_eventuallyEq (.of_forall fun q => ?_)
    exact congrArg (fun L : V →L[ℝ] E => L c) mfderiv_eq_fderiv.symm
  have h4 : (fun z => (mfderiv K 𝓘(ℝ, E) (fun q => f q z) p v : E)) =ᶠ[𝓝 z₀]
      fun z => fderivWithin ℝ (fun x => f (e.symm x) z) (range K) (e p) v := by
    filter_upwards [h2] with z hz
    exact congrArg (fun L : G →L[ℝ] E => L v) hz.mfderiv
  rw [h4.fderiv_eq]
  refine (fderivWithin_comm K.uniqueDiffOn (mem_range_self _)
    (K.range_subset_closure_interior (mem_range_self _)) h1 v c).trans ?_
  exact (congrArg (fun L : G →L[ℝ] E => L v) h3.mfderiv).symm

end BareCurves
