import Canon.CobordismSingularities.Structured.Bord
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold

/-!
# Extending smooth families given piecewise on sets of vectors

Over finitely many closed pieces of a space of parameters let smooth families of maps be given
which, on a set of points and vectors over each parameter, have one and the same value.  When
local projections onto those points, smooth along the fibres, change the value by linear maps, one
smooth family over the whole space has that value: a sum over cut-off functions of the families
composed with the projections.  The pieces agree there, so they paste.

## Main results

* `CobordismSingularities.isSmoothFamily_iff`: smooth families are maps smooth along fibres.
* `Canon.Bordism.IsSmoothAlongFibres.of_closedPieces`: pasting along finitely many closed pieces
  of the parameters.
* `CobordismSingularities.exists_isSmoothFamily_of_projections`: the extension.
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace Canon.Bordism.IsSmoothAlongFibres

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {P : Type*} [TopologicalSpace P] {U : Set (E × P)}

/-- The zero map. -/
theorem const_zero : IsSmoothAlongFibres (fun _ : E × P ↦ (0 : F)) U :=
  IsSmoothAlongFibres.of_contDiff (g := fun _ ↦ (0 : F)) contDiff_const

/-- Sums of maps smooth along fibres. -/
theorem finsetSum {ι : Type*} (s : Finset ι) {f : ι → E × P → F}
    (hf : ∀ t ∈ s, IsSmoothAlongFibres (f t) U) :
    IsSmoothAlongFibres (fun q ↦ ∑ t ∈ s, f t q) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const_zero (E := E) (F := F) (U := U)
  | insert t s ht ih =>
    simp only [Finset.sum_insert ht]
    exact (hf t (Finset.mem_insert_self _ _)).add
      (ih fun t' ht' ↦ hf t' (Finset.mem_insert_of_mem ht'))

/-- Maps smooth along fibres over each of finitely many closed pieces of the parameters are so
over their union. -/
theorem of_closedPieces {ι : Type*} [Finite ι] {f : E × P → F} {C : ι → Set P}
    (hC : ∀ c, IsClosed (C c)) (hcov : ∀ q ∈ U, ∃ c, q.2 ∈ C c)
    (h : ∀ c, IsSmoothAlongFibres (fun q : E × C c ↦ f (q.1, q.2)) {q | (q.1, ↑q.2) ∈ U}) :
    IsSmoothAlongFibres f U := by
  refine ⟨fun q hq ↦ ?_, fun i q hq ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hcov q hq
    exact (h c).1 (q.1, ⟨q.2, hc⟩) hq
  · have hsub : U ⊆ ⋃ c, U ∩ Prod.snd ⁻¹' C c := fun q hq ↦
      let ⟨c, hc⟩ := hcov q hq
      mem_iUnion.2 ⟨c, hq, hc⟩
    refine ContinuousWithinAt.mono ?_ hsub
    rw [ContinuousWithinAt, nhdsWithin_iUnion, tendsto_iSup]
    intro c
    by_cases hc : q.2 ∈ C c
    · have hmem : (q.1, (⟨q.2, hc⟩ : C c)) ∈ {q : E × C c | (q.1, ↑q.2) ∈ U} := hq
      have hf : Topology.IsInducing (Prod.map id Subtype.val : E × C c → E × P) :=
        Topology.IsInducing.id.prodMap Topology.IsInducing.subtypeVal
      have himage : U ∩ Prod.snd ⁻¹' C c = Prod.map id Subtype.val ''
          {q : E × C c | (q.1, ↑q.2) ∈ U} := by
        ext z
        exact ⟨fun hz ↦ ⟨(z.1, ⟨z.2, hz.2⟩), hz.1, rfl⟩, by rintro ⟨z, hz, rfl⟩; exact ⟨hz, z.2.2⟩⟩
      rw [himage, show q = Prod.map id Subtype.val (q.1, (⟨q.2, hc⟩ : C c)) from rfl,
        ← hf.map_nhdsWithin_eq, tendsto_map'_iff]
      exact ((h c).2 i _ hmem).tendsto
    · exact continuousWithinAt_of_notMem_closure (fun hcl ↦ hc
        (((hC c).preimage continuous_snd).closure_subset
          (closure_mono inter_subset_right hcl)))

end Canon.Bordism.IsSmoothAlongFibres

namespace CobordismSingularities

variable {A : Type} [TopologicalSpace A] {r r' : ℕ}

/-- A family of smooth maps is smooth exactly when it is smooth along the fibres. -/
theorem isSmoothFamily_iff {U : Set A} {Ψ : A → (Fin r → ℝ) → (Fin r' → ℝ)} :
    IsSmoothFamily U Ψ ↔
      IsSmoothAlongFibres (fun q : (Fin r → ℝ) × A ↦ Ψ q.2 q.1) (univ ×ˢ U) := by
  refine ⟨fun h ↦ ⟨fun q hq ↦ (h.1 q.2 hq.2).contDiffAt, fun i ↦ ?_⟩,
    fun h ↦ ⟨fun a ha ↦ contDiff_iff_contDiffAt.2 fun x ↦ h.1 (x, a) ⟨mem_univ _, ha⟩,
      fun i ↦ ?_⟩⟩
  · exact (h.2 i).comp continuous_swap.continuousOn fun q hq ↦ ⟨hq.2, hq.1⟩
  · exact (h.2 i).comp continuous_swap.continuousOn fun q hq ↦ ⟨hq.2, hq.1⟩

/-- **Extension of smooth families given piecewise.**  Over the finitely many closed pieces `C`
the families `Ψ` give, at each parameter of `D` and each point with a vector in `L`, the value
`o`.  A continuous map `π` takes every parameter into `D` and fixes `D`; cut-off functions `θ`
with supports in the open sets `W` sum to one near the points, and on `W t` the projection `p t`
takes into the points and changes the value by the linear map `a t`.  Then one smooth family over
all parameters has the value `o`. -/
theorem exists_isSmoothFamily_of_projections {ι T : Type} [Finite ι] [Fintype T] {D : Set A}
    {L : A → Set ((Fin r → ℝ) × (Fin r → ℝ))}
    {o : A → (Fin r → ℝ) × (Fin r → ℝ) → (Fin r' → ℝ) × (Fin r' → ℝ)}
    {C : ι → Set A} (hC : ∀ c, IsClosed (C c)) {π : A → A} (hπ : Continuous π)
    (hπD : ∀ x, π x ∈ D) (hfix : ∀ x ∈ D, π x = x) (hcov : ∀ x ∈ D, ∃ c, x ∈ C c)
    {Ψ : ι → A → (Fin r → ℝ) → (Fin r' → ℝ)} (hΨ : ∀ c, IsSmoothFamily (C c) (Ψ c))
    (hrep : ∀ c, ∀ x ∈ D, x ∈ C c → ∀ z ∈ L x,
      (Ψ c x z.1, fderiv ℝ (Ψ c x) z.1 z.2) = o x z)
    {W : T → Set (Fin r → ℝ)} (hW : ∀ t, IsOpen (W t)) {θ : T → (Fin r → ℝ) → ℝ}
    (hθ : ∀ t, ContDiff ℝ ∞ (θ t)) (hsupp : ∀ t, tsupport (θ t) ⊆ W t)
    {p : T → A → (Fin r → ℝ) → (Fin r → ℝ)}
    (hp : ∀ t, IsSmoothAlongFibres (fun q : (Fin r → ℝ) × A ↦ p t q.2 q.1) (W t ×ˢ univ))
    (hmem : ∀ t, ∀ x ∈ D, ∀ y ∈ W t, ∃ u, (p t x y, u) ∈ L x)
    (hone : ∀ x ∈ D, ∀ z ∈ L x, ∀ᶠ y in 𝓝 z.1, ∑ t, θ t y = 1)
    (a : T → (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ))
    (hcorr : ∀ x ∈ D, ∀ z ∈ L x, ∀ t, z.1 ∈ W t →
      (p t x z.1, fderiv ℝ (p t x) z.1 z.2) ∈ L x ∧
        o x z = o x (p t x z.1, fderiv ℝ (p t x) z.1 z.2) + (a t z.1, a t z.2)) :
    ∃ Φ : A → (Fin r → ℝ) → (Fin r' → ℝ), IsSmoothFamily univ Φ ∧
      ∀ x ∈ D, ∀ z ∈ L x, (Φ x z.1, fderiv ℝ (Φ x) z.1 z.2) = o x z := by
  classical
  choose sel hsel using fun x ↦ hcov (π x) (hπD x)
  let F : T → (Fin r → ℝ) × A → (Fin r' → ℝ) :=
    fun t q ↦ Ψ (sel q.2) (π q.2) (p t (π q.2) q.1) + a t q.1
  -- over each piece the projected families are given by one formula
  have hval : ∀ c x, π x ∈ C c → ∀ t, ∀ y ∈ W t,
      F t (y, x) = Ψ c (π x) (p t (π x) y) + a t y := by
    intro c x hc t y hy
    obtain ⟨u, hu⟩ := hmem t (π x) (hπD x) y hy
    show Ψ (sel x) (π x) (p t (π x) y) + a t y = _
    have h : Ψ (sel x) (π x) (p t (π x) y) = Ψ c (π x) (p t (π x) y) :=
      congrArg Prod.fst ((hrep _ _ (hπD x) (hsel x) _ hu).trans (hrep c _ (hπD x) hc _ hu).symm)
    rw [h]
  have hF : ∀ t, IsSmoothAlongFibres (F t) (W t ×ˢ univ) := by
    intro t
    refine IsSmoothAlongFibres.of_closedPieces (C := fun c ↦ π ⁻¹' C c)
      (fun c ↦ (hC c).preimage hπ) (fun q _ ↦ ⟨sel q.2, hsel q.2⟩) fun c ↦ ?_
    have hop : IsOpen {q : (Fin r → ℝ) × ↥(π ⁻¹' C c) | (q.1, (q.2 : A)) ∈ W t ×ˢ univ} :=
      ((hW t).prod isOpen_univ).preimage
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hg := (hp t).pullback (P' := ↥(π ⁻¹' C c)) (g := fun x ↦ π x)
      (hπ.comp continuous_subtype_val)
    have hh := ((isSmoothFamily_iff.1 (hΨ c)).pullback (P' := ↥(π ⁻¹' C c)) (g := fun x ↦ π x)
      (hπ.comp continuous_subtype_val)).mono (V := univ) fun q _ ↦ ⟨mem_univ _, q.2.2⟩
    refine (((hh.comp (hg.mono fun q hq ↦ ⟨hq.1, mem_univ _⟩) hop isOpen_univ
      (mapsTo_univ _ _)).add (IsSmoothAlongFibres.of_contDiff (a t).contDiff))).congr hop ?_
    exact fun q hq ↦ hval c q.2 q.2.2 t q.1 hq.1
  let G : (Fin r → ℝ) × A → (Fin r' → ℝ) := fun q ↦ ∑ t, θ t q.1 • F t q
  have hzero : ∀ t y, y ∉ W t → θ t y = 0 := fun t y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (hsupp t h)
  have hG : IsSmoothAlongFibres G univ := by
    refine IsSmoothAlongFibres.finsetSum _ fun t _ ↦
      IsSmoothAlongFibres.of_local fun q _ ↦ ?_
    by_cases hq : q.1 ∈ W t
    · refine ⟨W t ×ˢ univ, (hW t).prod isOpen_univ, ⟨hq, mem_univ _⟩, ?_⟩
      exact IsSmoothAlongFibres.comp_contDiff (g := fun z : ℝ × (Fin r' → ℝ) ↦ z.1 • z.2)
        (contDiff_fst.smul contDiff_snd)
        ((IsSmoothAlongFibres.of_contDiff (hθ t)).prodMk (hF t)) ((hW t).prod isOpen_univ)
    · refine ⟨(tsupport (θ t))ᶜ ×ˢ univ, (isClosed_tsupport _).isOpen_compl.prod isOpen_univ,
        ⟨fun h ↦ hq (hsupp t h), mem_univ _⟩,
        IsSmoothAlongFibres.const_zero.congr
          ((isClosed_tsupport _).isOpen_compl.prod isOpen_univ) fun z hz ↦ ?_⟩
      simp [image_eq_zero_of_notMem_tsupport hz.1]
  refine ⟨fun x y ↦ G (y, x), isSmoothFamily_iff.2 (hG.mono (subset_univ _)), ?_⟩
  intro x hx z hz
  have hπx := hfix x hx
  have hFz : ∀ t, z.1 ∈ W t → F t (z.1, x) = (o x z).1 ∧
      HasFDerivAt (fun y ↦ F t (y, x)) (fibreDeriv (F t) (z.1, x)) z.1 ∧
        fibreDeriv (F t) (z.1, x) z.2 = (o x z).2 := by
    intro t ht
    obtain ⟨hz', ho⟩ := hcorr x hx z hz t ht
    have hc : x ∈ C (sel x) := by
      have h := hsel x
      rwa [hπx] at h
    have h₁ := hrep (sel x) x hx hc _ hz'
    have hd : HasFDerivAt (fun y ↦ F t (y, x))
        ((fderiv ℝ (Ψ (sel x) x) (p t x z.1)).comp (fderiv ℝ (p t x) z.1) + a t) z.1 := by
      show HasFDerivAt (fun y ↦ Ψ (sel x) (π x) (p t (π x) y) + a t y) _ _
      rw [hπx]
      exact ((((hΨ (sel x)).1 x hc).differentiable (by simp)).differentiableAt.hasFDerivAt
        |>.comp z.1 (((hp t).1 (z.1, x) ⟨ht, mem_univ _⟩).differentiableAt
          (by simp)).hasFDerivAt).add (a t).hasFDerivAt
    refine ⟨?_, hd.differentiableAt.hasFDerivAt, ?_⟩
    · show Ψ (sel x) (π x) (p t (π x) z.1) + a t z.1 = _
      rw [hπx, ho, ← h₁]
      rfl
    · rw [fibreDeriv, hd.fderiv, ho, ← h₁]
      rfl
  have hd : ∀ t, HasFDerivAt (fun y ↦ θ t y • F t (y, x))
      (fderiv ℝ (fun y ↦ θ t y • F t (y, x)) z.1) z.1 ∧
      fderiv ℝ (fun y ↦ θ t y • F t (y, x)) z.1 z.2 =
        θ t z.1 • (o x z).2 + fderiv ℝ (θ t) z.1 z.2 • (o x z).1 ∧
      θ t z.1 • F t (z.1, x) = θ t z.1 • (o x z).1 := by
    intro t
    have hθd := ((hθ t).differentiable (by simp) z.1).hasFDerivAt
    by_cases ht : z.1 ∈ W t
    · obtain ⟨h₀, h₁, h₂⟩ := hFz t ht
      have h := hθd.smul h₁
      refine ⟨h.differentiableAt.hasFDerivAt, ?_, by rw [h₀]⟩
      rw [show (fun y ↦ θ t y • F t (y, x)) = θ t • fun y ↦ F t (y, x) from rfl, h.fderiv]
      simp [h₀, h₂]
    · have hev : θ t =ᶠ[𝓝 z.1] 0 := notMem_tsupport_iff_eventuallyEq.1 fun h ↦ ht (hsupp t h)
      have h : HasFDerivAt (fun y ↦ θ t y • F t (y, x))
          (0 : (Fin r → ℝ) →L[ℝ] (Fin r' → ℝ)) z.1 :=
        (hasFDerivAt_const (0 : Fin r' → ℝ) z.1).congr_of_eventuallyEq
          (hev.mono fun y hy ↦ by simp [hy])
      refine ⟨h.differentiableAt.hasFDerivAt, ?_, by simp [hzero t _ ht]⟩
      rw [h.fderiv, hzero t _ ht, hev.fderiv_eq]
      simp
  have hsum : ∑ t, θ t z.1 = 1 := (hone x hx z hz).self_of_nhds
  have hdsum : ∑ t, fderiv ℝ (θ t) z.1 = 0 := by
    rw [← fderiv_fun_sum fun t _ ↦ (hθ t).differentiable (by simp) z.1,
      Filter.EventuallyEq.fderiv_eq (f := fun _ ↦ (1 : ℝ)) (hone x hx z hz)]
    simp
  refine Prod.ext ?_ ?_
  · show ∑ t, θ t z.1 • F t (z.1, x) = _
    rw [Finset.sum_congr rfl fun t _ ↦ (hd t).2.2, ← Finset.sum_smul, hsum, one_smul]
  · show fderiv ℝ (fun y ↦ ∑ t, θ t y • F t (y, x)) z.1 z.2 = _
    rw [fderiv_fun_sum fun t _ ↦ (hd t).1.differentiableAt, FunLike.coe_sum, Finset.sum_apply,
      Finset.sum_congr rfl fun t _ ↦ (hd t).2.1, Finset.sum_add_distrib, ← Finset.sum_smul, hsum,
      ← Finset.sum_smul]
    have h0 : ∑ t, fderiv ℝ (θ t) z.1 z.2 = 0 := by
      rw [← Finset.sum_apply, ← FunLike.coe_sum, hdsum]
      rfl
    simp [h0]

end CobordismSingularities
