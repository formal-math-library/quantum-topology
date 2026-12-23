import Canon.Bridge.Proofs.HigherBord.Smoothing.Perturbation
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.Banded

/-!
# Families smooth along some of their parameters

A family over `V₁ × P` is smooth along `V₁` when it is, as a family in `E × V₁` over `P` alone, a
fibrewise submanifold of the dimension of its members and of `V₁`, submerged onto `V₁`.  The zeros
of a projected equation which is smooth along the fibres and `V₁` together form such a family.

## Main definitions

* `CobordismSingularities.StrataSmoothing.overSnd S`: the family over `P` alone.
* `CobordismSingularities.StrataSmoothing.IsSmoothAlongFst n S`.

## Main results

* `isSmoothAlongFst_zeroSet`, `isSmoothAlongFst_eqMap`
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {E V₁ P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V₁]
  [NormedSpace ℝ V₁] [TopologicalSpace P]

/-- The family with the parameters in `V₁` put into the fibres. -/
def overSnd (S : Set (E × (V₁ × P))) : Set ((E × V₁) × P) :=
  {q | (q.1.1, (q.1.2, q.2)) ∈ S}

omit [NormedSpace ℝ E] [NormedSpace ℝ V₁] in
/-- An open family stays open. -/
theorem isOpen_overSnd {S : Set (E × (V₁ × P))} (hS : IsOpen S) : IsOpen (overSnd S) :=
  hS.preimage (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd))

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V₁]

/-- A family over `V₁ × P` is smooth along `V₁`: in `E × V₁` it is a fibrewise submanifold over
`P`, submerged onto `V₁`. -/
structure IsSmoothAlongFst (n : ℕ) (S : Set (E × (V₁ × P))) : Prop where
  submanifold : IsFibrewiseSubmanifold (n + Module.finrank ℝ V₁) (overSnd S)
  submersive : ∀ q ∈ overSnd S,
    (StrataCoords.tangent (overSnd S) q).map (LinearMap.snd ℝ E V₁) = ⊤

variable {n : ℕ} {G : E × (V₁ × P) → E} {Qf : E × (V₁ × P) → E →L[ℝ] E}
  {M : Set (E × (V₁ × P))}

/-- The zeros of an equation which is smooth along `E × V₁` and regular along `E` form a family
smooth along `V₁`. -/
theorem isSmoothAlongFst_zeroSet (hM : IsOpen M)
    (hG : IsSmoothAlongFibres (fun q : (E × V₁) × P ↦ G (q.1.1, (q.1.2, q.2))) (overSnd M))
    (hQc : ContinuousOn Qf M) (hidem : ∀ q ∈ M, IsIdempotentElem (Qf q))
    (hfix : ∀ q ∈ M, Qf q (G q) = G q)
    {D' : E × (V₁ × P) → (E × V₁) →L[ℝ] E →L[ℝ] E}
    (hD' : ∀ q ∈ M, HasFDerivAt (fun y : E × V₁ ↦ Qf (y.1, (y.2, q.2.2))) (D' q) (q.1, q.2.1))
    (hzero : ∀ q ∈ M, G q = 0 → IsUnit (fibreDeriv G q + (1 - Qf q)) ∧
      Module.finrank ℝ (LinearMap.ker (Qf q).toLinearMap) = n) :
    IsSmoothAlongFst n {q ∈ M | G q = 0} := by
  let π : (E × V₁) × P → E × (V₁ × P) := fun q ↦ (q.1.1, (q.1.2, q.2))
  have hπ : Continuous π :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  let U := overSnd M
  have hU : IsOpen U := isOpen_overSnd hM
  let G' : (E × V₁) × P → E × V₁ := fun q ↦ (G (π q), 0)
  let Qf' : (E × V₁) × P → (E × V₁) →L[ℝ] E × V₁ := fun q ↦
    (Qf (π q)).prodMap (0 : V₁ →L[ℝ] V₁)
  have hG' : IsSmoothAlongFibres G' U := hG.comp_left (ContinuousLinearMap.inl ℝ E V₁)
  have hQc' : ContinuousOn Qf' U :=
    (ContinuousLinearMap.prodMapL ℝ E E V₁ V₁).continuous.comp_continuousOn
      ((hQc.comp hπ.continuousOn fun q hq ↦ hq).prodMk continuousOn_const)
  have hidem' : ∀ q ∈ U, IsIdempotentElem (Qf' q) := fun q hq ↦
    ContinuousLinearMap.ext fun x ↦
      Prod.ext (DFunLike.congr_fun (hidem _ hq).eq x.1 :) (by simp [Qf'])
  have hfix' : ∀ q ∈ U, Qf' q (G' q) = G' q := fun q hq ↦
    Prod.ext (hfix _ hq :) (by simp [Qf', G'])
  -- the derivative in both directions
  have key : ∀ q ∈ U, G' q = 0 → ∃ L : E × V₁ →L[ℝ] E,
      fibreDeriv G' q = L.prod 0 ∧ (∀ a, L (a, 0) = fibreDeriv G (π q) a) ∧
      ∀ y, Qf (π q) (L y) = L y := by
    intro q hq hq0
    let g : (E × V₁) × P → E := fun z ↦ G (π z)
    have hd : HasFDerivAt (fun y ↦ g (y, q.2)) (fibreDeriv g q) q.1 := hG.hasFDerivAt hq
    refine ⟨fibreDeriv g q, (hd.prodMk (hasFDerivAt_const 0 _)).fderiv, fun a ↦ ?_, fun y ↦ ?_⟩
    · have h1 : HasFDerivAt (fun e ↦ G (e, (π q).2))
          ((fibreDeriv g q).comp (ContinuousLinearMap.inl ℝ E V₁)) q.1.1 :=
        HasFDerivAt.comp (g := fun y ↦ g (y, q.2)) q.1.1 hd
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1.1 q.1.2)
      exact (DFunLike.congr_fun h1.fderiv a).symm
    · have h0 : G (π q) = 0 := congrArg Prod.fst hq0
      have h1 : HasFDerivAt (fun z ↦ Qf (π (z, q.2)) (g (z, q.2)))
          ((Qf (π q)).comp (fibreDeriv g q)) q.1 := by
        refine ((hD' _ hq).clm_apply hd).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
        simp [g, π, h0]
      have hev : (fun z ↦ Qf (π (z, q.2)) (g (z, q.2))) =ᶠ[𝓝 q.1] fun z ↦ g (z, q.2) :=
        eventually_of_mem ((hU.preimage (Continuous.prodMk_left q.2)).mem_nhds hq)
          fun z hz ↦ hfix _ hz
      exact DFunLike.congr_fun (((hev.hasFDerivAt_iff).1 h1).unique hd) y
  have hzero' : ∀ q ∈ U, G' q = 0 → (Qf' q).comp (fibreDeriv G' q) = fibreDeriv G' q ∧
      IsUnit (fibreDeriv G' q + (1 - Qf' q)) ∧
      Module.finrank ℝ (LinearMap.ker (Qf' q).toLinearMap) = n + Module.finrank ℝ V₁ := by
    intro q hq hq0
    obtain ⟨L, hL, hLa, hLfix⟩ := key q hq hq0
    obtain ⟨hunit, hn⟩ := hzero _ hq (congrArg Prod.fst hq0)
    refine ⟨?_, ?_, ?_⟩
    · rw [hL]
      exact ContinuousLinearMap.ext fun y ↦ Prod.ext (hLfix y :) (by simp [Qf'])
    · rw [hL, ContinuousLinearMap.isUnit_iff_bijective]
      have hinj : Function.Injective (L.prod 0 + (1 - Qf' q)).toLinearMap := by
        refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
        have h2 : y.2 = 0 := by simpa [Qf'] using congrArg Prod.snd hy
        have h1 : (fibreDeriv G (π q) + (1 - Qf (π q))) y.1 = 0 := by
          have := congrArg Prod.fst hy
          rw [show y = (y.1, 0) from Prod.ext rfl h2] at this
          simpa [Qf', hLa] using this
        exact Prod.ext ((ContinuousLinearMap.isUnit_iff_bijective.1 hunit).1
          (h1.trans (map_zero _).symm)) h2
      exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    · have hk : LinearMap.ker (Qf' q).toLinearMap =
          LinearMap.ker ((Qf (π q)).toLinearMap.comp (LinearMap.fst ℝ E V₁)) := by
        ext y
        simp [Qf']
      have h1 := LinearMap.finrank_range_add_finrank_ker
        ((Qf (π q)).toLinearMap.comp (LinearMap.fst ℝ E V₁))
      rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 Prod.fst_surjective),
        Module.finrank_prod,
        ← LinearMap.finrank_range_add_finrank_ker (Qf (π q)).toLinearMap, hn] at h1
      rw [hk]
      omega
  obtain ⟨hsub, hT⟩ := isFibrewiseSubmanifold_zeroSet hU hG' hQc' hidem' hfix' hzero'
  have hset : overSnd {q ∈ M | G q = 0} = {q ∈ U | G' q = 0} :=
    Set.ext fun q ↦ and_congr_right fun _ ↦
      ⟨fun h ↦ Prod.ext h rfl, fun h ↦ congrArg Prod.fst h⟩
  refine ⟨hset ▸ hsub, fun q hq ↦ ?_⟩
  rw [hset] at hq ⊢
  obtain ⟨hcomp, hu, -⟩ := hzero' q hq.1 hq.2
  obtain ⟨L, hL, hLa, hLfix⟩ := key q hq.1 hq.2
  obtain ⟨hunit, -⟩ := hzero _ hq.1 (congrArg Prod.fst hq.2)
  refine eq_top_iff.2 fun b _ ↦ ?_
  -- a tangent vector over `b`
  obtain ⟨a, ha⟩ := (ContinuousLinearMap.isUnit_iff_bijective.1 hunit).2 (-L (0, b))
  have ha0 : L (a, 0) = -L (0, b) := by
    have h := congrArg (Qf (π q)) ha
    rw [map_neg, hLfix, add_apply, map_add, ← hLa, hLfix] at h
    have hz : Qf (π q) ((1 - Qf (π q)) a) = 0 := by
      show Qf (π q) (a - Qf (π q) a) = 0
      rw [map_sub, show Qf (π q) (Qf (π q) a) = Qf (π q) a from
        DFunLike.congr_fun (hidem _ hq.1).eq a, sub_self]
    rwa [hz, add_zero] at h
  refine ⟨(a, b), ?_, rfl⟩
  show (a, b) ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ {q ∈ U | G' q = 0}} q.1)
  rw [hT q hq.1 hq.2, (proj_spec (hidem' q hq.1) hcomp hu).2, hL]
  refine Prod.ext ?_ rfl
  show L (a, b) = 0
  rw [show (a, b) = ((a, 0) : E × V₁) + (0, b) by simp, map_add, ha0, neg_add_cancel]

/-- The zeros of the projected equation of a map smooth along `E × V₁`, with regular jets, form a
family smooth along `V₁`. -/
theorem isSmoothAlongFst_eqMap {O : Set (E →L[ℝ] E)} {Q : (E →L[ℝ] E) → E →L[ℝ] E}
    (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O) (hidem : ∀ A ∈ O, IsIdempotentElem (Q A))
    {f : E × (V₁ × P) → E} (hM : IsOpen M) (hf : IsSmoothAlongFibres f M)
    (hf' : IsSmoothAlongFibres (fun q : (E × V₁) × P ↦ f (q.1.1, (q.1.2, q.2))) (overSnd M))
    (hreg : ∀ q ∈ M, fibreJet f q ∈ regularJets n O Q) :
    IsSmoothAlongFst n {q ∈ M | eqMap Q (fibreJet f q) = 0} := by
  let f' : (E × V₁) × P → E := fun q ↦ f (q.1.1, (q.1.2, q.2))
  let r : ((E × V₁) →L[ℝ] E) →L[ℝ] E →L[ℝ] E :=
    (ContinuousLinearMap.compL ℝ E (E × V₁) E).flip (ContinuousLinearMap.inl ℝ E V₁)
  have hU := isOpen_overSnd hM
  have hder : ∀ q ∈ overSnd M, fibreDeriv f (q.1.1, (q.1.2, q.2)) = r (fibreDeriv f' q) :=
    fun q hq ↦ (HasFDerivAt.comp (g := fun y ↦ f' (y, q.2)) q.1.1 (hf'.hasFDerivAt hq)
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1.1 q.1.2)).fderiv
  have hA : IsSmoothAlongFibres (fun q : (E × V₁) × P ↦ fibreDeriv f (q.1.1, (q.1.2, q.2)))
      (overSnd M) := ((hf'.fibreDeriv hU).comp_left r).congr hU hder
  have hQA : IsSmoothAlongFibres
      (fun q : (E × V₁) × P ↦ Q (fibreDeriv f (q.1.1, (q.1.2, q.2)))) (overSnd M) :=
    (IsSmoothAlongFibres.of_contDiffOn_fst (P := P) (W := O ×ˢ univ) hO hQ fun z hz ↦ hz.1).comp
      hA hU (hO.prod isOpen_univ) fun q hq ↦ ⟨(hreg _ hq).1, trivial⟩
  refine isSmoothAlongFst_zeroSet (Qf := fun q ↦ Q (fibreDeriv f q))
    (D' := fun q ↦ fibreDeriv (fun z : (E × V₁) × P ↦ Q (fibreDeriv f (z.1.1, (z.1.2, z.2))))
      ((q.1, q.2.1), q.2.2)) hM
    ((IsSmoothAlongFibres.of_contDiff (P := P) (U := univ)
      (g := fun x : (E →L[ℝ] E) × E ↦ x.1 x.2) (contDiff_fst.clm_apply contDiff_snd)).comp
        (hQA.prodMk hf') hU isOpen_univ fun _ _ ↦ trivial)
    (hQ.continuousOn.comp (hf.fibreDeriv hM).continuousOn fun x hx ↦ (hreg x hx).1)
    (fun x hx ↦ hidem _ (hreg x hx).1)
    (fun x hx ↦ DFunLike.congr_fun (hidem _ (hreg x hx).1).eq (f x))
    (fun q hq ↦ hQA.hasFDerivAt (q := ((q.1, q.2.1), q.2.2)) hq)
    fun q hq h0 ↦ (eqMap_zero_spec hO hQ hidem hM hf hreg hq h0).2

end CobordismSingularities.StrataSmoothing
