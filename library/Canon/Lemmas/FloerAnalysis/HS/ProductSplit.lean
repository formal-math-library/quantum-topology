/-
Maps into the symmetric product that stay in a product of disjoint pieces of the surface.
-/
import Canon.Lemmas.SymmetricProduct.ContinuouslyDifferentiable
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# The splitting of a polygon into the factors of disjoint pieces

Let `U 1, …, U d` be disjoint open sets of a surface `S`.  On the box `U 1 × ⋯ × U d` the quotient
map to the symmetric product is injective and open.  So a connected family of unordered tuples of
points of the union that has one point in each piece at one parameter is the image of `d`
continuous families, one in each piece, and these are holomorphic where the family is.  This is
how a polygon for `Sym^d(j)` whose domain lies in disjoint small regions becomes a product of
polygons of the surface.

## Main results

* `FloerAnalysis.exists_boxSplit`: the splitting of a continuous family.
* `FloerAnalysis.mdifferentiableAt_of_mk_comp`: a continuous lift of a holomorphic family through
  tuples of distinct points is holomorphic.
-/

open Set Filter Topology SymmetricProductSpace
open scoped Manifold ContDiff

namespace FloerAnalysis

section Topology

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-- The quotient map to the symmetric product is injective on a box of disjoint sets. -/
theorem injOn_mk_box {U : Fin d → Set S} (hdisj : Pairwise (Function.onFun Disjoint U)) :
    InjOn (mk : (Fin d → S) → SymmetricProductSpace S d) {p | ∀ k, p k ∈ U k} := by
  intro p hp q hq h
  obtain ⟨σ, rfl⟩ := (mk_eq_mk_iff p q).1 h
  have hσ : ∀ k, σ k = k := fun k => by
    by_contra hne
    exact disjoint_left.1 (hdisj hne) (hp (σ k)) (hq k)
  exact funext fun k => by simp [hσ k]

/-- **Splitting over disjoint pieces.**  A continuous family, over a preconnected space, of
unordered tuples of points of the union of disjoint open sets that has one point in each of them
at one parameter has exactly one point in each everywhere, and these points depend continuously
on the parameter. -/
theorem exists_boxSplit {U : Fin d → Set S} (hU : ∀ k, IsOpen (U k))
    (hdisj : Pairwise (Function.onFun Disjoint U)) {Z : Type*} [TopologicalSpace Z]
    [PreconnectedSpace Z] {u : Z → SymmetricProductSpace S d} (hu : Continuous u)
    (hmem : ∀ z, ∀ x ∈ points (u z), ∃ k, x ∈ U k) {z₀ : Z} {p₀ : Fin d → S}
    (hp₀ : ∀ k, p₀ k ∈ U k) (hz₀ : u z₀ = mk p₀) :
    ∃ f : Fin d → Z → S, (∀ k, Continuous (f k)) ∧ (∀ k z, f k z ∈ U k) ∧
      ∀ z, u z = mk fun k => f k z := by
  set box : (Fin d → Fin d) → Set (Fin d → S) := fun τ => {p | ∀ k, p k ∈ U (τ k)} with hbox
  have hboxo : ∀ τ, IsOpen (box τ) := fun τ => by
    simpa [hbox, Set.pi] using isOpen_set_pi (s := fun k => U (τ k)) finite_univ fun k _ => hU (τ k)
  set Ω : Set Z := u ⁻¹' (mk '' box id) with hΩ
  have hΩo : IsOpen Ω := (isOpenMap_mk _ (hboxo id)).preimage hu
  have hΩc : IsOpen Ωᶜ := by
    refine isOpen_iff_forall_mem_open.2 fun z hz => ?_
    obtain ⟨p, hp⟩ := mk_surjective (u z)
    choose τ hτ using fun k => hmem z (p k) (by rw [← hp]; exact mem_points_mk.2 ⟨k, rfl⟩)
    refine ⟨u ⁻¹' (mk '' box τ), fun z' hz' hzΩ => hz ?_, (isOpenMap_mk _ (hboxo τ)).preimage hu,
      ⟨p, hτ, hp⟩⟩
    obtain ⟨q, hq, hqu⟩ := hz'
    obtain ⟨q', hq', hqu'⟩ := hzΩ
    obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff q' q).1 (hqu'.trans hqu.symm)
    have hστ : ∀ k, τ k = σ k := fun k => by
      by_contra hne
      have h1 : q k = q' (σ k) := congrFun hσ k
      exact disjoint_left.1 (hdisj hne) (hq k) (h1 ▸ hq' (σ k))
    refine ⟨p ∘ σ.symm, fun k => ?_, (((mk_eq_mk_iff p _).2 ⟨σ.symm, rfl⟩).symm.trans hp)⟩
    have := hτ (σ.symm k)
    rwa [hστ, Equiv.apply_symm_apply] at this
  have hall : ∀ z, z ∈ Ω := fun z => by
    rw [(IsClopen.eq_univ ⟨⟨hΩc⟩, hΩo⟩ ⟨z₀, p₀, hp₀, hz₀.symm⟩ : Ω = univ)]
    trivial
  choose F hF hFu using hall
  refine ⟨fun k z => F z k, fun k => (continuous_apply k).comp ?_, fun k z => hF z k,
    fun z => (hFu z).symm⟩
  refine continuous_def.2 fun W hW => ?_
  have : F ⁻¹' W = u ⁻¹' (mk '' (W ∩ box id)) := by
    ext z
    refine ⟨fun hz => ⟨F z, ⟨hz, hF z⟩, hFu z⟩, fun ⟨q, ⟨hqW, hqb⟩, hq⟩ => ?_⟩
    have : q = F z := injOn_mk_box hdisj hqb (hF z) (hq.trans (hFu z).symm)
    exact show F z ∈ W from this ▸ hqW
  rw [this]
  exact (isOpenMap_mk _ (hW.inter (hboxo id))).preimage hu

end Topology

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- A continuous lift to ordered tuples of a holomorphic family of unordered tuples is holomorphic
at the parameters at which its points are distinct. -/
theorem mdifferentiableAt_of_mk_comp {u : ℂ → SymmetricProductSpace S d} {F : ℂ → Fin d → S}
    {z₀ : ℂ} (hu : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u z₀) (hF : ContinuousAt F z₀)
    (hev : ∀ᶠ z in 𝓝 z₀, u z = mk (F z)) (hinj : Function.Injective (F z₀)) (k : Fin d) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => F z k) z₀ := by
  set p := F z₀ with hp
  set c : (Fin d → ℂ) := fun k => chartAt ℂ (p k) (p k) with hc
  have hat : u z₀ = mk p := hev.self_of_nhds
  set G := writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) p
    (mk : (Fin d → S) → SymmetricProductSpace S d) with hG
  have hrange : range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = univ :=
    eq_univ_of_forall fun y => ⟨y, rfl⟩
  have hext : extChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) p p = c := rfl
  have hC1 : ContDiffAt ℂ 1 G c := by
    have h := (contMDiffAt_iff.1 (contMDiff_mk (S := S) p)).2
    rw [hrange, contDiffWithinAt_univ] at h
    exact h
  have hbij : Function.Bijective (fderiv ℂ G c) := by
    have h := bijective_mfderiv_mk (S := S) hinj
    rw [(mdifferentiable_mk (S := S) p).mfderiv, hrange, fderivWithin_univ] at h
    exact h
  set e : (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) := (LinearEquiv.ofBijective
    (fderiv ℂ G c).toLinearMap hbij).toContinuousLinearEquiv with he
  have hstrict : HasStrictFDerivAt G (e : (Fin d → ℂ) →L[ℂ] Fin d → ℂ) c := by
    have h := hC1.hasStrictFDerivAt one_ne_zero
    rwa [show (e : (Fin d → ℂ) →L[ℂ] Fin d → ℂ) = fderiv ℂ G c from
      ContinuousLinearMap.ext fun v => rfl]
  set L := hstrict.localInverse G e c with hL
  set h : ℂ → Fin d → ℂ := fun z k => chartAt ℂ (p k) (F z k) with hh
  have hFk : ∀ k, ContinuousAt (fun z => F z k) z₀ := fun k =>
    (continuous_apply k).continuousAt.comp hF
  have hhc : ContinuousAt h z₀ := continuousAt_pi.2 fun k =>
    ((chartAt ℂ (p k)).continuousAt (mem_chart_source ℂ (p k))).comp
      (f := fun z => F z k) (x := z₀) (hFk k)
  have hφd : DifferentiableAt ℂ (fun z => extChartAt 𝓘(ℂ, Fin d → ℂ) (mk p) (u z)) z₀ := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    exact (mdifferentiableAt_extChartAt (by rw [hat]; exact mem_chart_source _ _)).comp z₀ hu
  have hGh : ∀ᶠ z in 𝓝 z₀, G (h z) = extChartAt 𝓘(ℂ, Fin d → ℂ) (mk p) (u z) := by
    filter_upwards [hev, eventually_all.2 fun k => (hFk k).eventually_mem
      ((chartAt ℂ (p k)).open_source.mem_nhds (mem_chart_source ℂ (p k)))] with z hz hzs
    rw [hG, hz]
    refine congrArg (fun q => extChartAt 𝓘(ℂ, Fin d → ℂ) (mk p) (mk q)) (funext fun k => ?_)
    exact (chartAt ℂ (p k)).left_inv (hzs k)
  have hLh : ∀ᶠ z in 𝓝 z₀, L (G (h z)) = h z :=
    hhc.eventually hstrict.eventually_left_inverse
  have hd : DifferentiableAt ℂ h z₀ := by
    have hLd : DifferentiableAt ℂ L (extChartAt 𝓘(ℂ, Fin d → ℂ) (mk p) (u z₀)) := by
      rw [← hGh.self_of_nhds]
      exact (hstrict.to_localInverse).hasFDerivAt.differentiableAt
    refine (hLd.comp z₀ hφd).congr_of_eventuallyEq ?_
    filter_upwards [hGh, hLh] with z h1 h2
    rw [Function.comp_apply, ← h1, h2]
  have hk : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      ((chartAt ℂ (p k)).symm ∘ fun z => h z k) z₀ :=
    (mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ (p k))
      ((chartAt ℂ (p k)).map_source (mem_chart_source ℂ (p k)))).comp z₀
      (mdifferentiableAt_iff_differentiableAt.2
        (differentiableAt_pi.1 hd k))
  refine hk.congr_of_eventuallyEq ?_
  filter_upwards [(hFk k).eventually_mem
    ((chartAt ℂ (p k)).open_source.mem_nhds (mem_chart_source ℂ (p k)))] with z hz
  exact ((chartAt ℂ (p k)).left_inv hz).symm

end FloerAnalysis
