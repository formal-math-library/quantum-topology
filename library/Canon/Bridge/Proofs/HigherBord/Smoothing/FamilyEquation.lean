import Canon.Bridge.Proofs.HigherBord.Families.FramedSmooth
import Canon.Bridge.Proofs.HigherBord.Smoothing.Equation
import Canon.Bridge.Proofs.HigherBord.Smoothing.Hyperplanes
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BlendMap
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Equations of smooth tuples of bordisms

A fibrewise submanifold with, near each point, a jointly smooth map which vanishes on it and whose
derivative along the fibre has a small kernel is a smooth family.  So a smooth tuple of bordisms,
in the coordinates of some `ℝ^N × ℝ^d` and along a smooth map of parameters, is a smooth family;
conversely a tuple of families which is a smooth family in coordinates is a smooth tuple.

## Main results

* `HigherBord.isSmoothFamilyOn_of_equations`
* `HigherBord.StablePBordTuple.exists_isSmoothFamilyOn_comp`
* `HigherBord.ParamFamily.isSmooth_of_isSmoothFamilyOn`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

namespace HigherBord

section Equations

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {n : ℕ} {S : Set (E × V)}

/-- A fibrewise submanifold is a smooth family when near each of its points a jointly smooth map
vanishes on it and has there a derivative along the fibre with kernel of dimension at most `n`. -/
theorem isSmoothFamilyOn_of_equations (hS : IsFibrewiseSubmanifold n S)
    (h : ∀ p ∈ S, ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : FiniteDimensional ℝ X) (G : E × V → X) (W : Set (E × V)), IsOpen W ∧ p ∈ W ∧
        ContDiffOn ℝ ∞ G W ∧ (∀ q ∈ W, q ∈ S → G q = 0) ∧
        Module.finrank ℝ (LinearMap.ker (fibreDeriv G p).toLinearMap) ≤ n) :
    IsSmoothFamilyOn n S univ := by
  intro p hp _
  obtain ⟨X, _, _, _, G, W, hW, hpW, hG, hG0, hker⟩ := h p hp
  have hGs := isSmoothAlongFibres_of_contDiffOn hW hG
  set A := fibreDeriv G p with hA
  have hkerA : Module.finrank ℝ (LinearMap.ker A.toLinearMap) = n := by
    rw [← span_tangentConeAt_eq_ker hS hp (hGs.hasFDerivAt hpW)
      (eventually_of_mem (hW.mem_nhds hpW) hG0) hker]
    exact hS.finrank_span_tangentConeAt hp
  -- coordinates on the image of the derivative
  let R := LinearMap.range A.toLinearMap
  obtain ⟨pr, hpr⟩ := LinearMap.exists_leftInverse_of_injective R.subtype R.ker_subtype
  let c := Module.finrank ℝ R
  let φ : R ≃L[ℝ] (Fin c → ℝ) := (Module.finBasis ℝ R).equivFun.toContinuousLinearEquiv
  let K : X →L[ℝ] (Fin c → ℝ) := (φ : R →L[ℝ] _).comp pr.toContinuousLinearMap
  let f : E × V → Fin c → ℝ := fun q ↦ K (G q)
  have hf : ContDiffOn ℝ ∞ f W := K.contDiff.comp_contDiffOn hG
  have hfd : ∀ q ∈ W, fibreDeriv f q = K.comp (fibreDeriv G q) := fun q hq ↦
    (K.hasFDerivAt.comp q.1 (hGs.hasFDerivAt hq)).fderiv
  have hKA : ∀ x, K (A x) = φ ⟨A x, LinearMap.mem_range_self _ _⟩ := fun x ↦
    congrArg φ (DFunLike.congr_fun hpr ⟨A x, LinearMap.mem_range_self _ _⟩)
  have hsurj : Function.Surjective (K.comp A) := fun y ↦ by
    obtain ⟨x, hx⟩ := (φ.symm y).2
    exact ⟨x, (hKA x).trans ((congrArg φ (Subtype.ext hx)).trans (φ.apply_symm_apply y))⟩
  have hker' : LinearMap.ker (K.comp A).toLinearMap = LinearMap.ker A.toLinearMap := by
    refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
    · have h0 : φ ⟨A x, LinearMap.mem_range_self _ _⟩ = 0 := (hKA x).symm.trans hx
      exact congrArg Subtype.val (φ.map_eq_zero_iff.1 h0)
    · show K (A x) = 0
      rw [show A x = 0 from hx, map_zero]
  -- the equation, valued in the fibre space
  obtain ⟨r₀, hr₀⟩ := (K.comp A).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hsurj)
  let r : (Fin c → ℝ) →L[ℝ] E := r₀.toContinuousLinearMap
  have hr : ∀ y, K (A (r y)) = y := fun y ↦ DFunLike.congr_fun hr₀ y
  let Pr : E →L[ℝ] E := r.comp (K.comp A)
  let F : E × V → E →L[ℝ] E := fun q ↦ r.comp (fibreDeriv f q) + (1 - Pr)
  let N : Set (E × V) := W ∩ F ⁻¹' {M | IsUnit M}
  have hN : IsOpen N := ((continuousOn_const.clm_comp
    ((isSmoothAlongFibres_of_contDiffOn hW hf).fibreDeriv hW).continuousOn).add
      continuousOn_const).isOpen_inter_preimage hW Units.isOpen
  have hpN : p ∈ N := ⟨hpW, by
    show IsUnit (F p)
    rw [show F p = 1 by simp [F, Pr, hfd p hpW, ← hA]]
    exact isUnit_one⟩
  have hidem : IsIdempotentElem Pr := ContinuousLinearMap.ext fun x ↦ congrArg r (hr _)
  have hkerPr : LinearMap.ker Pr.toLinearMap = LinearMap.ker A.toLinearMap := by
    rw [← hker']
    refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
    · have h0 : r (K (A x)) = 0 := hx
      show K (A x) = 0
      rw [← hr (K (A x)), h0, map_zero, map_zero]
    · show r (K (A x)) = 0
      rw [show K (A x) = 0 from hx, map_zero]
  have hGd : ∀ q ∈ N, fibreDeriv (fun x ↦ r (f x)) q = r.comp (fibreDeriv f q) := fun q hq ↦
    (r.hasFDerivAt.comp q.1
      ((isSmoothAlongFibres_of_contDiffOn hW hf).hasFDerivAt hq.1)).fderiv
  obtain ⟨hZ, -⟩ := isFibrewiseSubmanifold_zeroSet (n := n) (G := fun x ↦ r (f x))
    (Qf := fun _ ↦ Pr) hN
    ((isSmoothAlongFibres_of_contDiffOn hW hf).mono inter_subset_left |>.comp_left r)
    continuousOn_const (fun _ _ ↦ hidem) (fun q _ ↦ congrArg r (hr (f q)))
    fun q hq _ ↦ by
      rw [hGd q hq]
      exact ⟨ContinuousLinearMap.ext fun x ↦ congrArg r (hr _), hq.2, hkerPr ▸ hkerA⟩
  have hSN : IsFibrewiseSubmanifold n (S ∩ N) :=
    .of_local fun q hq ↦ ⟨S, N, hS, hq.1, hN, hq.2, fun x hx ↦ and_iff_left hx⟩
  have hev := hZ.eventually_mem_of_subset hSN (fun q hq ↦ ⟨hq.2, by
    show r (K (G q)) = 0
    rw [hG0 q hq.2.1 hq.1, map_zero, map_zero]⟩) ⟨hp, hpN⟩
  obtain ⟨U, hUev, hU, hpU⟩ := eventually_nhds_iff.1 hev
  refine ⟨c, f, N ∩ U, hN.inter hU, ⟨hpN, hpU⟩, ?_, hf.mono fun q hq ↦ hq.1.1,
    fun q hq y ↦ ?_, fun q hq ↦ ⟨fun h ↦ ?_, fun h ↦ (hUev q hq.2 ⟨hq.1, ?_⟩).1⟩⟩
  · rw [← hkerA]
    exact LinearMap.finrank_range_add_finrank_ker _
  · obtain ⟨x, hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hq.1.2).2 (r y)
    refine ⟨x, ?_⟩
    have h1 : K (A (F q x)) = fibreDeriv f q x := by
      show K (A (r (fibreDeriv f q x) + (x - r (K (A x))))) = _
      rw [map_add, map_sub, map_add, map_sub, hr, hr, sub_self, add_zero]
    rw [← h1, hx, hr]
  · show K (G q) = 0
    rw [hG0 q hq.1.1 h, map_zero]
  · show r (f q) = 0
    rw [h, map_zero]

end Equations

variable {n d m l l' N : ℕ} {k : Fin d → ℕ} {P : Type} [TopologicalSpace P]

/-- The union of a tuple with heights in the first `N` coordinates is a fibrewise submanifold
there. -/
theorem ParamFamily.isFibrewiseSubmanifold_total (F : ParamFamily n d m k P)
    (hN : ∀ β, IsParamFamilyIn n N F.grid (F.part β)) :
    IsFibrewiseSubmanifold n (paramIncl N ⁻¹' F.total) := by
  refine .of_local fun q hq ↦ ?_
  obtain ⟨β, hβ⟩ := mem_iUnion.1 hq
  obtain ⟨U, hUev, hU, hqU⟩ := eventually_nhds_iff.1 (F.eventually_mem_total_iff hβ)
  exact ⟨paramIncl N ⁻¹' F.part β, paramIncl N ⁻¹' U, (hN β).isFibrewiseSubmanifold, hβ,
    hU.preimage (continuous_paramIncl N), hqU, fun x hx ↦ hUev _ hx⟩

/-- A smooth tuple of bordisms, in enough coordinates and along a smooth map of parameters, is a
smooth family. -/
theorem StablePBordTuple.exists_isSmoothFamilyOn_comp (p : StablePBordTuple n d m k l') :
    ∃ r, ∀ N, r ≤ N → ∀ γ : (Fin l → ℝ) → ExtSimplex l', ContDiff ℝ ∞ (fun v ↦ (γ v).1) →
      IsSmoothFamilyOn n {x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) |
        paramIncl N (x.1, γ x.2) ∈ p.toFamily.total} univ := by
  obtain ⟨r, hr⟩ := p.2.1
  refine ⟨r, fun N hN γ hγ ↦ ?_⟩
  have hfam : ∀ β, IsParamFamilyIn n r p.toFamily.grid (p.toFamily.part β) := fun β ↦ by
    obtain ⟨σ, hI, hM⟩ := hr β
    show IsParamFamilyIn n r (ParamGrid.ofIntSimplex p.1.1) (paramBundle (p.1.2 β))
    rw [← hI, ← hM]
    exact isParamFamilyIn_paramBundle σ
  have hγc : Continuous γ := Continuous.subtype_mk hγ.continuous _
  refine isSmoothFamilyOn_of_equations ((p.toFamily.isFibrewiseSubmanifold_total
    fun β ↦ (hfam β).mono hN).preimage hγc) fun x hx ↦ ?_
  obtain ⟨β, hβ⟩ := mem_iUnion.1 (show paramIncl N (x.1, γ x.2) ∈ p.toFamily.total from hx)
  obtain ⟨σ, hI, hM⟩ := hr β
  have hmem : ∀ z : ((Fin N → ℝ) × (Fin d → ℝ)) × ExtSimplex l',
      paramIncl N z ∈ p.toFamily.part β →
        ((fun i ↦ z.1.1 (Fin.castLE hN i), z.1.2, z.2) : Total r d l') ∈ σ.M ∧
          ∀ i : Fin N, r ≤ (i : ℕ) → z.1.1 i = 0 := by
    intro z hz
    have hz' : paramIncl N z ∈ paramBundle (Total.toInf '' σ.M) :=
      (congrArg paramBundle hM).symm ▸ hz
    refine ⟨?_, fun i hi ↦ ?_⟩
    · obtain ⟨y, hy, hyz⟩ := hz'
      obtain rfl : y = (fun i ↦ z.1.1 (Fin.castLE hN i), z.1.2, z.2) := by
        refine Prod.ext (funext fun i ↦ ?_)
          ((congrArg Prod.snd hyz).trans (Prod.ext rfl rfl))
        have h1 : extendZero r y.1 (i : ℕ) = (paramIncl N z).1.1 i :=
          congrFun (congrArg Prod.fst hyz) i
        simp [extendZero, paramIncl, i.2, i.2.trans_le hN] at h1
        exact h1
      exact hy
    · simpa [paramIncl] using eq_zero_of_mem_paramBundle hz' hi
  set z₀ : ((Fin N → ℝ) × (Fin d → ℝ)) × ExtSimplex l' := (x.1, γ x.2)
  set y₀ : Total r d l' := (fun i ↦ z₀.1.1 (Fin.castLE hN i), z₀.1.2, z₀.2)
  have hy₀ : y₀ ∈ σ.M := (hmem z₀ hβ).1
  obtain ⟨-, c, F, -, hF, -⟩ := σ.submersion y₀ hy₀
  obtain ⟨U, hU, hxU, hMU⟩ := hF.2.2
  obtain ⟨T, hTev, hT, hxT⟩ := eventually_nhds_iff.1 (p.toFamily.eventually_mem_total_iff hβ)
  -- the equation of the member and the remaining coordinates
  let res : ((Fin N → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin r → ℝ) × (Fin d → ℝ) :=
    ((ContinuousLinearMap.pi fun i : Fin r ↦ ContinuousLinearMap.proj (Fin.castLE hN i)).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  let tail : ((Fin N → ℝ) × (Fin d → ℝ)) →L[ℝ] (Fin N → ℝ) :=
    (ContinuousLinearMap.pi fun i : Fin N ↦
      if (i : ℕ) < r then 0 else ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.fst ℝ _ _)
  let a : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) → Ambient r d l' :=
    fun q ↦ ((res q.1).1, (res q.1).2, (γ q.2).1)
  have ha : ContDiff ℝ ∞ a := ((res.contDiff.comp contDiff_fst).fst).prodMk
    (((res.contDiff.comp contDiff_fst).snd).prodMk (hγ.comp contDiff_snd))
  let G : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) → (Fin c → ℝ) × (Fin N → ℝ) :=
    fun q ↦ (F (a q), tail q.1)
  let W : Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ)) :=
    a ⁻¹' U ∩ (fun q ↦ paramIncl N (q.1, γ q.2)) ⁻¹' T
  refine ⟨(Fin c → ℝ) × (Fin N → ℝ), inferInstance, inferInstance, inferInstance, G, W,
    (hU.preimage ha.continuous).inter (hT.preimage ((continuous_paramIncl N).comp
      (continuous_fst.prodMk (hγc.comp continuous_snd)))), ⟨hxU, hxT⟩,
    ((hF.1.comp ha).prodMk (tail.contDiff.comp contDiff_fst)).contDiffOn,
    fun q hq hqS ↦ ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hmem (q.1, γ q.2) ((hTev _ hq.2).1 hqS)
    refine Prod.ext ((hMU ▸ (⟨⟨_, h1, rfl⟩, hq.1⟩ :
      a q ∈ Total.toAmbient '' σ.M ∩ U) : a q ∈ F ⁻¹' {0} ∩ U).1) (funext fun i ↦ ?_)
    show tail q.1 i = 0
    by_cases hi : (i : ℕ) < r
    · simp [tail, hi]
    · simpa [tail, hi] using h2 i (not_lt.1 hi)
  · have hd : HasFDerivAt (fun e ↦ G (e, x.2))
        (((fderiv ℝ F (a x)).comp ((fibreIncl r d l').comp res)).prod tail) x.1 := by
      have hin : HasFDerivAt (fun e ↦ a (e, x.2)) ((fibreIncl r d l').comp res) x.1 := by
        have h1 : HasFDerivAt (fun e : (Fin N → ℝ) × (Fin d → ℝ) ↦
            ((res e).1, (res e).2, (γ x.2).1)) ((ContinuousLinearMap.fst ℝ _ _).comp res |>.prod
              (((ContinuousLinearMap.snd ℝ _ _).comp res).prod 0)) x.1 :=
          (hasFDerivAt_fst.comp x.1 res.hasFDerivAt).prodMk
            ((hasFDerivAt_snd.comp x.1 res.hasFDerivAt).prodMk (hasFDerivAt_const _ _))
        exact h1
      exact (((hF.1.differentiable (by simp)) (a x)).hasFDerivAt.comp x.1 hin).prodMk
        tail.hasFDerivAt
    rw [show fibreDeriv G x = _ from hd.fderiv]
    set K := LinearMap.ker
      (((fderiv ℝ F (a x)).comp ((fibreIncl r d l').comp res)).prod tail).toLinearMap
    have hK : ∀ e ∈ K, res e ∈ verticalSpace σ.M y₀ := by
      intro e he
      show _ ∈ Submodule.comap _ _
      rw [Submodule.mem_comap, tangentSpace_eq_ker hF ⟨_, hy₀, rfl⟩]
      exact congrArg Prod.fst he
    let j : K →ₗ[ℝ] verticalSpace σ.M y₀ :=
      (res.toLinearMap.comp K.subtype).codRestrict _ fun e ↦ hK _ e.2
    refine (LinearMap.finrank_le_finrank_of_injective (f := j) ?_).trans_eq ?_
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨e, he⟩ hje
      have h1 : res e = 0 := congrArg Subtype.val (show j ⟨e, he⟩ = 0 from hje)
      have h2 : tail e = 0 := congrArg Prod.snd he
      refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) (congrArg Prod.snd h1 : _))
      by_cases hi : (i : ℕ) < r
      · exact congrFun (congrArg Prod.fst h1) ⟨i, hi⟩
      · simpa [tail, hi] using congrFun h2 i
    · rw [← span_tangentConeAt_eq_verticalSpace hy₀ (σ.submersion y₀ hy₀)]
      exact (isFibrewiseSubmanifold_of_submersion σ.submersion).finrank_span_tangentConeAt
        (p := ((y₀.1, y₀.2.1), y₀.2.2)) hy₀

/-- A tuple of families over an extended simplex with smooth intervals which is a smooth family in
coordinates is smooth. -/
theorem ParamFamily.isSmooth_of_isSmoothFamilyOn (F : ParamFamily n d m k (ExtSimplex l))
    (hlo : ∀ i j, ExtSimplex.IsSmooth (F.grid.lo i j))
    (hhi : ∀ i j, ExtSimplex.IsSmooth (F.grid.hi i j))
    (hN : ∀ β, ∀ p ∈ F.part β, ∀ j, N ≤ j → p.1.1 j = 0)
    (h : IsSmoothFamilyOn n {x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) |
      paramIncl N (x.1, (ExtSimplex.chart l).symm x.2) ∈ F.total} univ) : F.IsSmooth := by
  classical
  refine F.isSmooth_of_submersion hlo hhi hN fun β y hy ↦ ?_
  have hcast : ∀ z : Total N d l,
      (((extendZero N z.1, z.2.1), z.2.2) : Canon.Bordism.Ambient d × ExtSimplex l) =
        paramIncl N ((z.1, z.2.1), z.2.2) := fun z ↦ rfl
  set x : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) :=
    ((y.1, y.2.1), ExtSimplex.chart l y.2.2) with hx
  have hxpart : paramIncl N (x.1, (ExtSimplex.chart l).symm x.2) ∈ F.part β := by
    rw [hx, Homeomorph.symm_apply_apply]
    exact hy
  obtain ⟨c, f, W, hW, hxW, hc, hf, hsurj, hfW⟩ :=
    h x (mem_iUnion.2 ⟨β, hxpart⟩) trivial
  obtain ⟨T, hTev, hT, hxT⟩ := eventually_nhds_iff.1 (F.eventually_mem_total_iff hxpart)
  let W' := W ∩ (fun q ↦ paramIncl N (q.1, (ExtSimplex.chart l).symm q.2)) ⁻¹' T
  have hW' : IsOpen W' := hW.inter (hT.preimage ((continuous_paramIncl N).comp
    (continuous_fst.prodMk ((ExtSimplex.chart l).symm.continuous.comp continuous_snd))))
  obtain ⟨χ₀, hχs, -, hχ₀, -, hχx⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hW'.mem_nhds ⟨hxW, hxT⟩)
  let χ : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) → ℝ :=
    fun q ↦ Real.smoothTransition (2 * χ₀ q)
  let g : ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) → Fin c → ℝ := fun q ↦ χ q • f q
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun q ↦ by
    by_cases hq : q ∈ tsupport χ₀
    · exact ((Real.smoothTransition.contDiff.comp (contDiff_const.mul hχ₀)).contDiffAt).smul
        (hf.contDiffAt (hW.mem_nhds (hχs hq).1))
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ₀).isOpen_compl.mem_nhds hq] with z hz
      simp [g, χ, image_eq_zero_of_notMem_tsupport hz, Real.smoothTransition.zero]
  let O : Set (((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ)) := W' ∩ χ₀ ⁻¹' Ioi (1 / 2)
  have hO : IsOpen O := hW'.inter (isOpen_Ioi.preimage hχ₀.continuous)
  have hxO : x ∈ O := ⟨⟨hxW, hxT⟩, by show 1 / 2 < χ₀ x; rw [hχx]; norm_num⟩
  have hgf : EqOn g f O := fun q hq ↦ by
    have h1 : 1 / 2 < χ₀ q := hq.2
    simp [g, χ, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * χ₀ q by linarith)]
  -- the equation on the ambient space
  let τ : Ambient N d l →L[ℝ] ((Fin N → ℝ) × (Fin d → ℝ)) × (Fin l → ℝ) :=
    (fibrePart N d l).prod (ContinuousLinearMap.pi fun i : Fin l ↦
      (ContinuousLinearMap.proj i.succ).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let σ : Ambient N d l →L[ℝ] ℝ := (∑ i : Fin (l + 1), ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let G : Ambient N d l → Fin (c + 1) → ℝ := fun a ↦ Fin.cons (σ a - 1) (g (τ a))
  have hG : ContDiff ℝ ∞ G := contDiff_pi.2 (Fin.cases
    (by simpa [G] using σ.contDiff.sub contDiff_const)
    fun i ↦ by
      simp only [G, Fin.cons_succ]
      exact (contDiff_apply ℝ ℝ i).comp (hg.comp τ.contDiff))
  have hτy : τ y.toAmbient = x := rfl
  set D := fderiv ℝ g x with hD
  have hfib : ∀ z, ∃ e, D (e, (0 : Fin l → ℝ)) = z := fun z ↦ by
    obtain ⟨e, he⟩ := hsurj x hxW z
    refine ⟨e, ?_⟩
    have h1 : fibreDeriv g x = fibreDeriv f x :=
      (eventuallyEq_slice_of_eqOn hO hgf hxO).fderiv_eq
    have h2 : fibreDeriv g x = D.comp (ContinuousLinearMap.inl ℝ _ _) :=
      (HasFDerivAt.comp (g := g) x.1 ((hg.differentiable (by simp)) x).hasFDerivAt
        (hasFDerivAt_prodMk_left x.1 x.2)).fderiv
    rw [← he, ← h1, h2]
    rfl
  have hGd : ∀ v, fderiv ℝ G y.toAmbient v = Fin.cons (σ v) (D (τ v)) := by
    intro v
    have hd : ∀ i, HasFDerivAt (fun a ↦ G a i)
        ((Fin.cons σ (fun i ↦ (ContinuousLinearMap.proj i).comp (D.comp τ)) :
          Fin (c + 1) → Ambient N d l →L[ℝ] ℝ) i) y.toAmbient := by
      refine Fin.cases ?_ fun i ↦ ?_
      · simpa [G] using σ.hasFDerivAt.sub_const (1 : ℝ) (x := y.toAmbient)
      · simp only [G, Fin.cons_succ]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) i).hasFDerivAt.comp
          y.toAmbient (((hg.differentiable (by simp)) x).hasFDerivAt.comp y.toAmbient τ.hasFDerivAt)
    rw [(hasFDerivAt_pi.2 hd).fderiv]
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
  refine ⟨⟨y, hy, rfl⟩, c + 1, G, ?_,
    ⟨hG, fun w ↦ ?_, τ ⁻¹' O, hO.preimage τ.continuous, hxO, ?_⟩,
    fun v hv ↦ (mem_simplexDirection _).2 (by
      rw [hGd] at hv
      simpa [σ, simplexProj] using congrFun hv 0), fun w hw ↦ ?_⟩
  · simp only [finrank_ambient]
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at hc
    omega
  · obtain ⟨e, he⟩ := hfib (Fin.tail w)
    refine ⟨(e.1, e.2, Pi.single 0 (w 0)), ?_⟩
    rw [hGd]
    have h1 : τ (e.1, e.2, Pi.single 0 (w 0)) = (e, (0 : Fin l → ℝ)) :=
      Prod.ext rfl (funext fun i ↦ by simp [τ])
    rw [h1, he]
    refine funext (Fin.cases ?_ fun i ↦ rfl)
    simp [σ]
  · ext a
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, ha⟩
      refine ⟨?_, ha⟩
      have h1 : ∑ i, z.toAmbient.2.2 i = 1 := z.2.2.2
      have h2 : (ExtSimplex.chart l).symm (τ z.toAmbient).2 = z.2.2 :=
        (ExtSimplex.chart l).symm_apply_apply z.2.2
      have hz' : f (τ z.toAmbient) = 0 := by
        refine (hfW _ ha.1.1).1 ?_
        show paramIncl N _ ∈ F.total
        rw [h2]
        exact mem_iUnion.2 ⟨β, hz⟩
      refine funext (Fin.cases ?_ fun i ↦ ?_)
      · simp [G, σ, h1]
      · simp [G, hgf ha, hz']
    · rintro ⟨ha0, ha⟩
      refine ⟨?_, ha⟩
      have ha0' : G a = 0 := ha0
      have h1 : ∑ i, a.2.2 i = 1 := by
        simpa [G, σ, sub_eq_zero] using congrFun ha0' 0
      let z : Total N d l := (a.1, a.2.1, ⟨a.2.2, h1⟩)
      refine ⟨z, ?_, rfl⟩
      have hf0 : f (τ a) = 0 := funext fun i ↦ by
        simpa [G, hgf ha] using congrFun ha0' i.succ
      have h2 : (ExtSimplex.chart l).symm (τ a).2 = z.2.2 :=
        (ExtSimplex.chart l).symm_apply_apply z.2.2
      have hmem : paramIncl N ((τ a).1, z.2.2) ∈ F.part β := h2 ▸
        (hTev _ ha.1.2).1 ((hfW _ ha.1.1).2 hf0)
      exact hmem
  · obtain ⟨e, he⟩ := hfib (-(D (τ ((0, 0, w) : Ambient N d l))))
    refine ⟨((0, 0, w) : Ambient N d l) + fibreIncl N d l e, ?_, by simp [simplexProj]⟩
    rw [hGd, map_add τ]
    have h1 : τ (fibreIncl N d l e) = (e, (0 : Fin l → ℝ)) :=
      Prod.ext rfl (funext fun i ↦ by simp [τ])
    rw [h1, map_add D, he, add_neg_cancel]
    refine funext (Fin.cases ?_ fun i ↦ rfl)
    simpa [σ] using (mem_simplexDirection w).1 hw

end HigherBord
