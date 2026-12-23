import Canon.CobordismProgram.CobordismCategory.Proofs.Smoothing.SubmersionEquations
import Canon.CobordismSingularities.Proofs.Excision.AffineSlice
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreDouble
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.MoveValue
import Canon.CobordismSingularities.Structured.Smoothing
import Canon.Other.Proofs.Lemmas.HigherCategory.Tangle.AffineImage

/-!
# The slice of a slab is a smooth family

A family of bordisms over the box of a link that lies at the times `1/2` of the looped directions
and does not depend on the other times is, at one time and put into a larger coordinate space, a
smooth family of smaller dimension: the converse of
`CobordismSingularities.StrataSmoothing.exists_slabSimplex`.

## Main results

* `CobordismSingularities.StrataSmoothing.isSmoothFamilyOn_slice`
-/

open Set Filter HigherBord Canon.Bordism Module
open scoped ContDiff Topology

noncomputable section

namespace CobordismSingularities.StrataSmoothing

variable {n k l : ℕ}

/-- **The slice of a slab.** A family of bordisms at the times `1/2` of the looped directions,
independent of the other times of the box of a link, is at each time a smooth family. -/
theorem isSmoothFamilyOn_slice {r N d' d : ℕ} (hk : k ≤ n) (hd : d' = d + (n - k)) (hrN : r ≤ N)
    (τ : PBordSimplex r d' n (fun i ↦ (morphismIndex n k i).len) l)
    (hI : τ.I = StructuredSingularityDatum.linkIntervalsOver n k l)
    (hhalf : ∀ x ∈ τ.M, ∀ i : Fin n, (i : ℕ) < k → x.2.1 i = 1 / 2)
    (htr : ∀ x ∈ τ.M, ∀ t : Fin n → ℝ, (∀ i : Fin n, (i : ℕ) < k → t i = x.2.1 i) →
      ((t, x.2.2) : (Fin n → ℝ) × ExtSimplex l) ∈ boxFamily τ.I →
        ((x.1, t, x.2.2) : Total r n l) ∈ τ.M)
    {t : Fin n → ℝ}
    (ht : ∀ s : ExtSimplex l,
      (t, s) ∈ boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l)) :
    IsSmoothFamilyOn d {q : (Fin N → ℝ) × (Fin l → ℝ) |
      ∃ y, ((y, t, (ExtSimplex.chart l).symm q.2) : Total r n l) ∈ τ.M ∧ q.1 = padTo r N y}
      Set.univ := by
  by_cases hth : ∀ i : Fin n, (i : ℕ) < k → t i = 1 / 2
  swap
  · rintro p ⟨y, hy, -⟩
    exact absurd (hhalf _ hy) hth
  have hS : IsFibrewiseSubmanifold d' (CobordismProgram.Smoothing.chartSet τ.M) :=
    (isFibrewiseSubmanifold_of_submersion τ.submersion).preimage
      (ExtSimplex.chart l).symm.continuous
  have hZ := CobordismProgram.Smoothing.isSmoothFamilyOn_of_submersion τ.submersion
  -- the directions that are not looped
  let free : (Fin (n - k) → ℝ) →L[ℝ] (Fin n → ℝ) := ContinuousLinearMap.pi fun i : Fin n ↦
    if h : k ≤ (i : ℕ) then ContinuousLinearMap.proj ⟨(i : ℕ) - k, by omega⟩ else 0
  let sel : (Fin n → ℝ) →L[ℝ] (Fin (n - k) → ℝ) := ContinuousLinearMap.pi fun j : Fin (n - k) ↦
    ContinuousLinearMap.proj ⟨k + (j : ℕ), by omega⟩
  have hfree : ∀ u (i : Fin n), (i : ℕ) < k → free u i = 0 := fun u i hi ↦ by
    simp [free, hi.not_ge]
  have hsel : ∀ u, sel (free u) = u := fun u ↦ funext fun j ↦ by simp [sel, free]
  have hsegment : ∀ y s, ((y, t, s) : Total r n l) ∈ τ.M → ∀ u,
      ∀ᶠ δ : ℝ in 𝓝 0, ((y, t + δ • free u, s) : Total r n l) ∈ τ.M := fun y s hy u ↦ by
    have hbox : ∀ᶠ δ : ℝ in 𝓝 0, (t + δ • free u, s) ∈
        boxFamily (StructuredSingularityDatum.linkIntervalsOver n k l) :=
      eventually_all.2 fun i ↦ by
        show ∀ᶠ δ : ℝ in 𝓝 0, (t + δ • free u) i ∈
          Ioo ((StructuredSingularityDatum.linkIntervalsOver n k l i).a 0 s)
            ((StructuredSingularityDatum.linkIntervalsOver n k l i).b (Fin.last _) s)
        refine ((show Continuous fun δ : ℝ ↦ (t + δ • free u) i by fun_prop).continuousAt
          (x := (0 : ℝ))).eventually_mem (isOpen_Ioo.mem_nhds ?_)
        simpa using ht s i
    filter_upwards [hbox] with δ hδ
    exact htr _ hy _ (fun i hi ↦ by simp [hfree u i hi]) (hI ▸ hδ)
  -- the slice is a fibrewise submanifold
  have hW : IsFibrewiseSubmanifold d {q : (Fin r → ℝ) × (Fin l → ℝ) |
      ((q.1, t, (ExtSimplex.chart l).symm q.2) : Total r n l) ∈ τ.M} := by
    let ι := ContinuousLinearMap.inl ℝ (Fin r → ℝ) (Fin n → ℝ)
    refine (congrArg (IsFibrewiseSubmanifold d) (Set.ext fun q ↦ ?_)).mp
      (Excision.isFibrewiseSubmanifold_affineSlice (d' := d)
        (hS.preimage_add (0, t)) 0 ι (ContinuousLinearMap.fst ℝ _ _) (fun e ↦ rfl)
        (sel.comp (ContinuousLinearMap.snd ℝ _ _)) (map_zero _) (fun e ↦ map_zero sel)
        isOpen_univ (fun q hq _ h0 ↦ ?_) (fun _ _ _ ↦ trivial) (fun e s he w ↦ ?_)
        (by rw [finrank_fin_fun]; omega)).1
    · simp [CobordismProgram.Smoothing.chartSet, ι]
    · have hq' : ((q.1.1 + 0, q.1.2 + t, (ExtSimplex.chart l).symm q.2) : Total r n l) ∈ τ.M := hq
      refine Prod.ext (by simp [ι]) (funext fun i ↦ ?_)
      rcases lt_or_ge (i : ℕ) k with hi | hi
      · have := hhalf _ hq' i hi
        simp only [Pi.add_apply, hth i hi] at this
        simp [ι]; linarith
      · have : q.1.2 ⟨k + ((i : ℕ) - k), by omega⟩ = 0 := congrFun h0 ⟨(i : ℕ) - k, by omega⟩
        simp only [Nat.add_sub_cancel' hi] at this
        simp [ι, this]
    · refine ⟨(0, free w), ?_, hsel w⟩
      have he' : ((e, t, (ExtSimplex.chart l).symm s) : Total r n l) ∈ τ.M := by
        simpa [CobordismProgram.Smoothing.chartSet, ι] using he
      have hγ : HasDerivAt
          (fun δ : ℝ ↦ 0 + ι e + δ • ((0, free w) : (Fin r → ℝ) × (Fin n → ℝ))) (0, free w) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          ((0, free w) : (Fin r → ℝ) × (Fin n → ℝ))).const_add (0 + ι e)
      have hone : (1 : ℝ) ∈ Submodule.span ℝ (tangentConeAt ℝ (univ : Set ℝ) 0) :=
        Submodule.subset_span (by rw [tangentConeAt_univ]; trivial)
      simpa using apply_mem_tangent_of_mapsTo (A := (univ : Set ℝ))
        (B := {x | (x, s) ∈ {q | (q.1 + (0, t), q.2) ∈ CobordismProgram.Smoothing.chartSet τ.M}})
        hγ.hasFDerivAt ((hsegment e _ he' w).mono fun δ hδ _ ↦ by
          simpa [CobordismProgram.Smoothing.chartSet, ι, add_comm t] using hδ) hone
  -- equations in the larger space
  refine isSmoothFamilyOn_of_equations
    ((congrArg (IsFibrewiseSubmanifold d) (Set.ext fun q ↦ ?_)).mp
    (hW.image_of_retraction (padTo r N) (padTo N r) (padTo_padTo hrN))) fun p hp ↦ ?_
  · exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨x.1, hx, rfl⟩,
      fun ⟨y, hy, h⟩ ↦ ⟨(y, q.2), hy, Prod.ext h.symm rfl⟩⟩
  obtain ⟨y, hy, hpy⟩ := hp
  have hp₁ : ((y, t), p.2) ∈ CobordismProgram.Smoothing.chartSet τ.M := hy
  obtain ⟨c, f, W, hWo, hpW, hc, hf, hsurj, hfW⟩ := hZ _ hp₁ trivial
  set A := fibreDeriv f ((y, t), p.2)
  have hA : HasFDerivAt (fun e ↦ f (e, p.2)) A (y, t) :=
    (isSmoothAlongFibres_of_contDiffOn hWo hf).hasFDerivAt hpW
  have hAfree : ∀ u, A (0, free u) = 0 := fun u ↦ by
    have h1 : HasDerivAt (fun δ : ℝ ↦ f ((y, t + δ • free u), p.2)) (A (0, free u)) 0 := by
      refine HasFDerivAt.comp_hasDerivAt (l := fun e ↦ f (e, p.2)) (l' := A)
        (f := fun δ : ℝ ↦ (y, t + δ • free u)) (0 : ℝ) (by simpa using hA) ?_
      exact (hasDerivAt_const _ _).prodMk
        (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (free u)).const_add t)
    refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : Fin c → ℝ)).congr_of_eventuallyEq ?_)
    have hc0 : Continuous fun δ : ℝ ↦
        ((((y, t + δ • free u), p.2)) : ((Fin r → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ)) := by
      fun_prop
    filter_upwards [hsegment y _ hy u,
      hc0.continuousAt.eventually_mem (hWo.mem_nhds (by simpa using hpW))] with δ hM hδW
    exact (hfW _ hδW).1 hM
  -- the map of the equation
  let φ : (Fin N → ℝ) × (Fin l → ℝ) → ((Fin r → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) :=
    fun q ↦ ((padTo N r q.1, t), q.2)
  have hφ : ContDiff ℝ ∞ φ :=
    (((padTo N r).contDiff.comp contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd
  have hpy' : padTo N r p.1 = y := by rw [hpy, padTo_padTo hrN]
  have hφp : φ p = ((y, t), p.2) := by simp [φ, hpy']
  let out : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
    ContinuousLinearMap.id ℝ _ - (padTo r N).comp (padTo N r)
  let G : (Fin N → ℝ) × (Fin l → ℝ) → (Fin c → ℝ) × (Fin N → ℝ) := fun q ↦ (f (φ q), out q.1)
  refine ⟨_, inferInstance, inferInstance, inferInstance, G, φ ⁻¹' W,
    hWo.preimage hφ.continuous, show φ p ∈ W from hφp ▸ hpW,
    (hf.comp hφ.contDiffOn fun _ h ↦ h).prodMk (out.contDiff.comp contDiff_fst).contDiffOn,
    fun q hq ↦ ?_, ?_⟩
  · rintro ⟨z, hz, hqz⟩
    refine Prod.ext ((hfW _ hq).1 ?_) (show out q.1 = 0 by simp [out, hqz, padTo_padTo hrN])
    simpa [φ, hqz, padTo_padTo hrN, CobordismProgram.Smoothing.chartSet] using hz
  have hG : HasFDerivAt (fun e ↦ G (e, p.2))
      ((A.comp ((ContinuousLinearMap.inl ℝ _ _).comp (padTo N r))).prod out) p.1 := by
    refine (HasFDerivAt.comp (g := fun e ↦ f (e, p.2)) (f := fun e ↦ (padTo N r e, t)) p.1
      (show HasFDerivAt (fun e ↦ f (e, p.2)) A (padTo N r p.1, t) by rwa [hpy'])
      ?_).prodMk out.hasFDerivAt
    exact (padTo N r).hasFDerivAt.prodMk (hasFDerivAt_const t p.1)
  rw [show fibreDeriv G p = _ from hG.fderiv]
  set K := LinearMap.ker
    ((A.comp ((ContinuousLinearMap.inl ℝ _ _).comp (padTo N r))).prod out).toLinearMap
  -- its kernel and the free directions fill the kernel of the equation of the slab
  let Φ : K × (Fin (n - k) → ℝ) →ₗ[ℝ] LinearMap.ker A.toLinearMap :=
    (((padTo N r).toLinearMap.comp K.subtype).prodMap free.toLinearMap).codRestrict _ fun v ↦ by
      have h1 : A (padTo N r (v.1 : Fin N → ℝ), 0) = 0 := congrArg Prod.fst v.1.2
      show A (padTo N r (v.1 : Fin N → ℝ), free v.2) = 0
      rw [show ((padTo N r (v.1 : Fin N → ℝ), free v.2) : (Fin r → ℝ) × (Fin n → ℝ)) =
        (padTo N r (v.1 : Fin N → ℝ), 0) + (0, free v.2) by simp, map_add, h1, hAfree, add_zero]
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨⟨v, hv⟩, u⟩ hvu
    have h1 : ((padTo N r v, free u) : (Fin r → ℝ) × (Fin n → ℝ)) = 0 :=
      congrArg Subtype.val hvu
    have h2 : v - padTo r N (padTo N r v) = 0 := congrArg Prod.snd hv
    rw [(Prod.mk_eq_zero.1 h1).1, map_zero, sub_zero] at h2
    have h3 : u = 0 := by rw [← hsel u, (Prod.mk_eq_zero.1 h1).2, map_zero]
    exact Prod.ext (Subtype.ext h2) h3
  have hdim := LinearMap.finrank_le_finrank_of_injective hΦ
  have hkerA := A.toLinearMap.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (hsurj _ hpW), finrank_top, finrank_fin_fun] at hkerA
  rw [Module.finrank_prod, finrank_fin_fun] at hdim
  omega

end CobordismSingularities.StrataSmoothing
