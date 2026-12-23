import Canon.Lemmas.RibbonGraph.Tail.Cross
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth left inverses of embedded squares

A smooth map of the plane into space that embeds the unit square has a smooth left inverse on all
of space: the square is thickened along a normal and the thickening is inverted.

## Main results

* `RibbonGraphB.exists_leftInverse_square`, `RibbonGraphB.exists_leftInverse_squareFamily`
-/

noncomputable section

open Set Filter Topology Function
open scoped ContDiff Manifold

namespace RibbonGraphB

/-- A smooth map between spaces of one dimension that is injective on a compact set and immersed
there has a smooth left inverse on the set. -/
theorem exists_leftInverse_of_isCompact {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hEF : Module.finrank ℝ E = Module.finrank ℝ F) {f : E → F} (hf : ContDiff ℝ ∞ f) {s : Set E}
    (hs : IsCompact s) (hi : InjOn f s) (hd : ∀ p ∈ s, Injective (fderiv ℝ f p)) :
    ∃ k : F → E, ContDiff ℝ ∞ k ∧ ∀ p ∈ s, k (f p) = p := by
  have hbij : ∀ p, Injective (fderiv ℝ f p) → Bijective (fderiv ℝ f p) := fun p h =>
    ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hEF).1 h⟩
  have hloc : ∀ p, Injective (fderiv ℝ f p) → ∃ O ∈ 𝓝 p, InjOn f O := fun p hp => by
    let D : E ≃L[ℝ] F :=
      (LinearEquiv.ofBijective (fderiv ℝ f p).toLinearMap (hbij p hp)).toContinuousLinearEquiv
    have h' : HasFDerivAt f (D : E →L[ℝ] F) p := ((hf.differentiable (by simp)) p).hasFDerivAt
    exact ⟨_, (hf.contDiffAt.toOpenPartialHomeomorph f h' (by simp)).open_source.mem_nhds
      (hf.contDiffAt.mem_toOpenPartialHomeomorph_source h' (by simp)),
      hf.contDiffAt.toOpenPartialHomeomorph_coe h' (by simp) ▸
        (hf.contDiffAt.toOpenPartialHomeomorph f h' (by simp)).injOn⟩
  obtain ⟨U, hU, hUi⟩ := hi.exists_mem_nhdsSet hs (fun p _ => hf.continuous.continuousAt)
    fun p hp => hloc p (hd p hp)
  obtain ⟨V₀, hV₀, hsV₀, hV₀U⟩ := mem_nhdsSet_iff_exists.1 hU
  let V := V₀ ∩ {p | Injective (fderiv ℝ f p)}
  have hVo : IsOpen V := hV₀.inter
    (ContinuousLinearMap.isOpen_injective.preimage (hf.continuous_fderiv (by simp)))
  have hsV : s ⊆ V := fun p hp => ⟨hsV₀ hp, hd p hp⟩
  have hVi : InjOn f V := hUi.mono fun p hp => hV₀U hp.1
  have hmf : ∀ p ∈ V, Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f p) := fun p hp => by
    rw [mfderiv_eq_fderiv]
    exact hbij p hp.2
  have hinv : ∀ p ∈ V, map f (𝓝 p) = 𝓝 (f p) ∧
      ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (invFunOn f V) (f p) := fun p hp =>
    Canon.map_nhds_and_contMDiffAt_invFunOn hVo hf.contMDiff.contMDiffOn hVi hp (hmf p hp)
  have hopen : IsOpen (f '' V) := isOpen_iff_mem_nhds.2 <| by
    rintro _ ⟨p, hp, rfl⟩
    rw [← (hinv p hp).1]
    exact image_mem_map (hVo.mem_nhds hp)
  obtain ⟨W, hW, hsW, hWV⟩ := exists_compact_between (hs.image hf.continuous) hopen
    (image_mono hsV)
  obtain ⟨χ, hone, hzero, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, F) (n := (⊤ : ℕ∞)) (hs.image hf.continuous).isClosed hsW
  refine ⟨fun y => χ y • invFunOn f V y, contDiff_iff_contDiffAt.2 fun y => ?_, fun p hp => ?_⟩
  · by_cases hy : y ∈ W
    · obtain ⟨p, hp, rfl⟩ := hWV hy
      exact (contMDiff_iff_contDiff.1 χ.contMDiff).contDiffAt.smul
        (contMDiffAt_iff_contDiffAt.1 (hinv p hp).2)
    · exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq
        (eventually_of_mem (hW.isClosed.isOpen_compl.mem_nhds hy) fun z hz => by
          simp [hzero z hz])
  · show χ (f p) • invFunOn f V (f p) = p
    rw [hone.self_of_nhdsSet _ ⟨p, hp, rfl⟩, one_smul, hVi.leftInvOn_invFunOn (hsV hp)]

/-- The normal of a square. -/
def squareNormal (K : ℝ × ℝ → ℝ × ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cross3 (fderiv ℝ K p (1, 0)) (fderiv ℝ K p (0, 1))

/-- A square pushed along its normal. -/
def thickening (K : ℝ × ℝ → ℝ × ℝ × ℝ) (x : (ℝ × ℝ) × ℝ) : ℝ × ℝ × ℝ :=
  K x.1 + x.2 • squareNormal K x.1

/-- The normal of a smooth square is smooth. -/
theorem contDiff_squareNormal {K : ℝ × ℝ → ℝ × ℝ × ℝ} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (squareNormal K) := by
  have hd : ∀ v, ContDiff ℝ ∞ fun p => fderiv ℝ K p v := fun v =>
    (hK.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h1 := hd (1, 0)
  have h2 := hd (0, 1)
  unfold squareNormal cross3
  fun_prop

/-- The thickening of a smooth square is smooth. -/
theorem contDiff_thickening {K : ℝ × ℝ → ℝ × ℝ × ℝ} (hK : ContDiff ℝ ∞ K) :
    ContDiff ℝ ∞ (thickening K) :=
  (hK.comp contDiff_fst).add (contDiff_snd.smul ((contDiff_squareNormal hK).comp contDiff_fst))

/-- The differential of the thickening is injective on an immersed square. -/
theorem injective_fderiv_thickening {K : ℝ × ℝ → ℝ × ℝ × ℝ} (hK : ContDiff ℝ ∞ K)
    {p : ℝ × ℝ} (hd : Injective (fderiv ℝ K p)) :
    Injective (fderiv ℝ (thickening K) (p, 0)) := by
  have h1 : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => K x.1)
      ((fderiv ℝ K p).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) (p, 0) :=
    ((hK.differentiable (by simp)) p).hasFDerivAt.comp (p, (0 : ℝ)) hasFDerivAt_fst
  have hn : HasFDerivAt (squareNormal K) (fderiv ℝ (squareNormal K) p) p :=
    ((contDiff_squareNormal hK).differentiable (by simp) p).hasFDerivAt
  have h2 : HasFDerivAt (fun x : (ℝ × ℝ) × ℝ => squareNormal K x.1)
      ((fderiv ℝ (squareNormal K) p).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) (p, 0) :=
    HasFDerivAt.comp (g := squareNormal K) (p, (0 : ℝ)) hn hasFDerivAt_fst
  have h3 := h1.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := (p, (0 : ℝ)))).smul h2)
  rw [show fderiv ℝ (thickening K) (p, 0) = _ from h3.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  replace hv : fderiv ℝ K p v.1 + v.2 • squareNormal K p = 0 := by simpa using hv
  have hpos : 0 < det3 (fderiv ℝ K p (1, 0)) (fderiv ℝ K p (0, 1)) (squareNormal K p) :=
    det3_cross3_pos (LinearIndependent.pair_iff.2 fun a b hab => by
      have := (injective_iff_map_eq_zero _).1 hd (a, b) (by
        rw [show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by simp, map_add, map_smul, map_smul]
        exact hab)
      exact Prod.mk_eq_zero.1 this)
  set U := fderiv ℝ K p (1, 0)
  set W := fderiv ℝ K p (0, 1)
  have e : fderiv ℝ K p v.1 = v.1.1 • U + v.1.2 • W := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have h3 : v.2 = 0 := by
    have h4 := congrArg (fun z => det3 U W z) hv
    rw [e] at h4
    simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.fst_zero, Prod.snd_zero] at h4 hpos
    by_contra hne
    exact mul_ne_zero hne hpos.ne' (by linear_combination h4)
  rw [h3, zero_smul, add_zero] at hv
  exact Prod.ext ((injective_iff_map_eq_zero _).1 hd _ hv) h3

/-- **A smooth left inverse of an embedded square.** -/
theorem exists_leftInverse_square {K : ℝ × ℝ → ℝ × ℝ × ℝ} (hK : ContDiff ℝ ∞ K)
    (hi : InjOn K unitSquare) (hd : ∀ p ∈ unitSquare, Injective (fderiv ℝ K p)) :
    ∃ L : ℝ × ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ L ∧ ∀ p ∈ unitSquare, L (K p) = p := by
  obtain ⟨k, hk, hkf⟩ := exists_leftInverse_of_isCompact (by simp [Module.finrank_prod])
    (contDiff_thickening hK)
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_singleton (x := (0 : ℝ))))
      (fun x hx y hy hxy => by
      obtain ⟨hx1, hx2 : x.2 = 0⟩ := hx
      obtain ⟨hy1, hy2 : y.2 = 0⟩ := hy
      refine Prod.ext (hi hx1 hy1 ?_) (hx2.trans hy2.symm)
      simpa [thickening, hx2, hy2] using hxy) (fun x hx => by
      obtain ⟨hx1, hx2 : x.2 = 0⟩ := hx
      rw [show x = (x.1, 0) from Prod.ext rfl hx2]
      exact injective_fderiv_thickening hK (hd _ hx1))
  exact ⟨fun y => (k y).1, contDiff_fst.comp hk, fun p hp => by
    have h := congrArg Prod.fst (hkf (p, 0) ⟨hp, rfl⟩)
    simpa [thickening] using h⟩

/-- **A smooth left inverse of a smooth family of embedded squares.** -/
theorem exists_leftInverse_squareFamily {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hK : ContDiff ℝ ∞ K)
    (a b : ℝ) (hi : ∀ t ∈ Icc a b, InjOn (fun q => K (t, q)) unitSquare)
    (hd : ∀ t ∈ Icc a b, ∀ q ∈ unitSquare, Injective (fderiv ℝ (fun q => K (t, q)) q)) :
    ∃ L : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ, ContDiff ℝ ∞ L ∧
      ∀ t ∈ Icc a b, ∀ q ∈ unitSquare, L (t, K (t, q)) = q := by
  let f : ℝ × (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ × ℝ := fun x =>
    (x.1, thickening (fun q => K (x.1, q)) x.2)
  have hsl : ∀ t, ContDiff ℝ ∞ fun q => K (t, q) := fun t => hK.comp (contDiff_prodMk_right t)
  have hf : ContDiff ℝ ∞ f := by
    have hd : ∀ v : ℝ × ℝ, ContDiff ℝ ∞ fun x : ℝ × (ℝ × ℝ) × ℝ =>
        fderiv ℝ (fun q => K (x.1, q)) x.2.1 v := fun v => by
      have e : (fun x : ℝ × (ℝ × ℝ) × ℝ => fderiv ℝ (fun q => K (x.1, q)) x.2.1 v) =
          fun x => fderiv ℝ K (x.1, x.2.1) (0, v) := funext fun x => by
        have hg : HasFDerivAt K (fderiv ℝ K (x.1, x.2.1)) ((fun q : ℝ × ℝ => (x.1, q)) x.2.1) :=
          (hK.differentiable (by simp) _).hasFDerivAt
        have h := HasFDerivAt.comp (g := K) x.2.1 hg (hasFDerivAt_prodMk_right x.1 x.2.1)
        rw [show fderiv ℝ (fun q => K (x.1, q)) x.2.1 = _ from h.fderiv]
        rfl
      rw [e]
      exact ((hK.fderiv_right (m := ∞) (by simp)).comp
        (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))).clm_apply contDiff_const
    have h1 := hd (1, 0)
    have h2 := hd (0, 1)
    refine contDiff_fst.prodMk (ContDiff.add ?_ ((contDiff_snd.comp contDiff_snd).smul ?_))
    · exact hK.comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    · simp only [squareNormal, cross3]
      fun_prop
  have hinj : ∀ x ∈ Icc a b ×ˢ (unitSquare ×ˢ ({0} : Set ℝ)), Injective (fderiv ℝ f x) := by
    rintro ⟨t, q, w⟩ ⟨ht, hq, rfl : w = 0⟩
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h1 : HasFDerivAt (fun x => (f x).1)
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).comp (fderiv ℝ f (t, q, 0))) (t, q, 0) :=
      hasFDerivAt_fst.comp _ (hf.differentiable (by simp) _).hasFDerivAt
    have hv1 : v.1 = 0 := by
      have e := DFunLike.congr_fun (h1.unique hasFDerivAt_fst) v
      simp only [ContinuousLinearMap.comp_apply, hv] at e
      exact e.symm
    have hg : HasFDerivAt f (fderiv ℝ f (t, q, 0)) ((fun y : (ℝ × ℝ) × ℝ => (t, y)) (q, 0)) :=
      (hf.differentiable (by simp) _).hasFDerivAt
    have hr := hasFDerivAt_snd.comp (q, (0 : ℝ))
      (HasFDerivAt.comp (g := f) (q, (0 : ℝ)) hg (hasFDerivAt_prodMk_right t (q, (0 : ℝ))))
    refine Prod.ext hv1 ((injective_iff_map_eq_zero _).1
      (injective_fderiv_thickening (hsl t) (hd t ht q hq)) v.2 ?_)
    rw [show fderiv ℝ (thickening fun q => K (t, q)) (q, 0) = _ from hr.fderiv]
    show (fderiv ℝ f (t, q, 0) (0, v.2)).2 = 0
    rw [show ((0 : ℝ), v.2) = v from Prod.ext hv1.symm rfl, hv]
    rfl
  obtain ⟨k, hk, hkf⟩ := exists_leftInverse_of_isCompact (by simp [Module.finrank_prod]) hf
    (isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_singleton (x := (0 : ℝ))))) (fun x hx y hy hxy => by
      obtain ⟨hx0, hx1, hx2 : x.2.2 = 0⟩ := hx
      obtain ⟨hy0, hy1, hy2 : y.2.2 = 0⟩ := hy
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      refine Prod.ext h1 (Prod.ext (hi _ hy0 hx1 hy1 ?_) (hx2.trans hy2.symm))
      simpa [thickening, hx2, hy2, h1] using h2) hinj
  exact ⟨fun y => (k y).2.1, contDiff_fst.comp (contDiff_snd.comp hk), fun t ht q hq => by
    have h := congrArg (fun z => z.2.1) (hkf (t, q, 0) ⟨ht, hq, rfl⟩)
    simpa [f, thickening] using h⟩

end RibbonGraphB

end
