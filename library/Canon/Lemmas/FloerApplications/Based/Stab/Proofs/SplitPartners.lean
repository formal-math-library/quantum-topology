/-
Lemmas only: split stabilisations of based diagrams keep the hat groups.
-/
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.HasDomainSigns
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.RegularPair
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.SplitCounts
import Canon.Lemmas.FloerApplications.Based.Stab.Proofs.SplitSystems
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.SplitSign
import Canon.Lemmas.FloerAnalysis.Orientation.DiskSign

/-!
# Split stabilisations keep the hat groups

For a regular path of suitable data and its split path, one pair of systems gives the orbit of a
hat class and the glued orbit one sign, so every system on either side has a partner with the
same signed groups (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 10.1).

## Main results

* `FarFloer.Based.IsSplitStabilisation.exists_agreeAlongSplit`: the pair of systems.
* `FarFloer.Based.IsSplitStabilisation.hasSameHatGroups`: split stabilisations keep the groups.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis FloerAnalysis.Stab

noncomputable section

namespace FarFloer.Based.IsSplitStabilisation

variable {B B' : BasedDiagram} {f : OpenPartialHomeomorph B.Surface B'.Surface}
  {W : Set B'.Surface} {σ τ : Option (Fin B.d) ≃ Fin B'.d} {c : B'.Surface} {K : Set B.Surface}
  (h : IsSplitStabilisation B B' f W σ τ c K)

include h

/-- **A pair of systems with one sign along the split.** -/
theorem exists_agreeAlongSplit {A : AnalyticData B} {A' : AnalyticData (B'.recount (d_eq σ))}
    {χ : B'.Surface → ℝ} (hχ1 : ∀ᶠ e in 𝓝 c, χ e = 1)
    {J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d)}
    (hJ : A.IsPath J) (hJ' : A'.IsPath (splitPath f h.isOpen h.disjoint χ J))
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hr : B.IsHatRegular p J) :
    ∃ (o : Systems A) (o' : Systems A'),
      h.AgreeAlongSplit J (splitPath f h.isOpen h.disjoint χ J) o o' := by
  obtain ⟨ξ, hξ⟩ := h.exists_crossingCoord
  obtain ⟨o, o', ho⟩ := Signs.exists_splitOrientations B.d_pos hp hp' h.contMDiffOn
    h.contMDiffOn_symm h.isOpen h.disjoint B.isCurveFamily_lower B.isCurveFamily_upper B.crosses
    (fun k => contMDiff_circle_angle (B.lower_isSmoothEmbedding k))
    (fun k => contMDiff_circle_angle (B.upper_isSmoothEmbedding k))
    (fun k => (h.circles_source k).1) (fun k => (h.circles_source k).2)
    (contMDiff_circle_angle (B'.lower_isSmoothEmbedding (σ none)))
    (contMDiff_circle_angle (B'.upper_isSmoothEmbedding (τ none)))
    (B'.lower_isSmoothEmbedding (σ none)).isEmbedding.injective
    (B'.upper_isSmoothEmbedding (τ none)).isEmbedding.injective
    (B'.isCurveFamily_lower.velocity_ne_zero _) (B'.isCurveFamily_upper.velocity_ne_zero _)
    h.lower_new h.upper_new h.inter_eq hξ h.torus_lower h.torus_upper
    (𝒥 := {K | A.IsPath K}) (𝒥' := {K | A'.IsPath K})
    (fun _ h => isTamedPath_of_isPath h) fun _ h => isTamedPath_of_isPath h
  refine ⟨o, o', fun x y φ φ' O hφ hO hs hO' => ?_⟩
  obtain ⟨u, hu, hOu⟩ := id hO
  have huO : u ∈ O := hOu ▸ IsTranslate.refl u
  obtain ⟨v, hv, hvO⟩ := id hO'
  obtain ⟨r, hr'⟩ := GLUB.exists_translate_eq (hvO.le (mem_image_of_mem _ huO))
  have hμ := (hφ.1 1).2 rfl
  have hreg : ∀ w ∈ moduliSpace 𝓘(ℝ, Fin B.d → ℂ) J (torus (range ∘ B.lower))
      (torus (range ∘ B.upper)) (x : SymmetricProductSpace B.Surface B.d) y φ,
      TR.IsRegularDisc p J (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
        (x : SymmetricProductSpace B.Surface B.d) y w := fun w hw => hr x y φ hφ.2 w hw (by
    obtain ⟨z, z', hz⟩ := GLUA.exists_ne_of_isMaslovIndex B.isCurveFamily_lower
      B.isCurveFamily_upper B.crosses x.2 hμ one_ne_zero hw.2.choose hw.2.choose_spec.1
    by_contra! hall
    exact hz (by rw [hall z, hall z']))
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x y ⟨J, hJ⟩ u
    ((TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu).1
  have hunit := diskSign_eq_one_or_of_isRegularDisc A hp hp' (fun _ hK => hK) o hJ hμ hreg hO
  have hsg : ∀ ε : ℤ, o.diskSign J φ O = ε → (ε = 1 ∨ ε = -1) → o.HasDiskSign J φ O ε := by
    rintro ε hd (rfl | rfl) <;> unfold CoherentOrientation.diskSign at hd <;>
      split_ifs at hd with h1 h2 <;> first | assumption | norm_num at hd
  obtain ⟨J₀, ⟨-, -, -, hVd, -, -, hg⟩, -⟩ := A.exists_isNearlySymmetric
  refine Orientation.diskSign_eq o' (ho J _
    (fun s e z => Scaling.scaleToI (χ e) (Scaling.modelMap (J s z))) 0 0 {e | χ e = 1} hJ'
    (isStraightJoining_const A.toNearlySymmetricData hJ 0)
    (isStraightJoining_const A'.toNearlySymmetricData hJ' 0) ?_ hχ1 ?_ x y φ _ _ φ' u O
    (glueDisk f c '' O) _ hu hsm hends (hreg u hu) (hs u huO) rfl rfl
    (hr' ▸ translate_mem_moduliSpace hv r) (hsg _ rfl hunit) huO hO' (mem_image_of_mem _ huO))
  · intro s _ q hq w t
    exact splitPath_apply f h.isOpen h.disjoint h.contMDiffOn h.contMDiffOn_symm (χ := χ)
      (J := J) s (x := q.1) (e := q.2) ((mem_splitChart_source _ _ _).2 hq) w t
  · intro s hs q hq z
    show Scaling.scaleToI (χ q) (Scaling.modelMap (J s z)) = J s z
    rw [show χ q = 1 from hq]
    exact Scaling.scaleToI_one (ContinuousLinearMap.ext fun w => hJ.1.1 s hs z w)
      (isUnit_scaling hVd hg hJ hs (t := 1) ⟨zero_le_one, le_rfl⟩ z).1

/-- **Split stabilisations keep the hat groups.** -/
theorem hasSameHatGroups (hB : B.IsAdmissible) (hB' : B'.IsAdmissible) :
    HasSameHatGroups B B' := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hone : HasDomainSigns B := hasDomainSigns B
  have hD' : (B'.recount (d_eq σ)).IsAdmissible := by rwa [B'.recount_eq]
  obtain ⟨A, A', χ, K₁, hVK, hK₁, hK₁W, hχ, hχI, hχ0, hχ1, hsplit⟩ := h.exists_splitData
  have hgen := NearlySymmetricData.HoldsForGenericPath.and_isPath
    (A.holdsForGenericPath_isHatRegular (p := 3) hp hp')
  obtain ⟨J, ⟨hr, hJ⟩, -⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath hgen hgen
  have hr' := h.isHatRegular_splitPath hVK hK₁ hK₁W hχ hχI hχ0 hχ1 hJ hp hp' hr
  obtain ⟨o₀, o₀', h₀⟩ := h.exists_agreeAlongSplit hχ1 hJ (hsplit J hJ) hp hp' hr
  have e : ∀ {o : Systems A} {o' : Systems A'},
      h.AgreeAlongSplit J (splitPath f h.isOpen h.disjoint χ J) o o' →
      Nonempty (hatGroup o J ≃+ hatGroup o' (splitPath f h.isOpen h.disjoint χ J)) :=
    fun hag => h.nonempty_hatGroup_addEquiv hVK hK₁ hK₁W hχ hχI hχ0 hχ1 hJ hp hp' hB hr hag
  have key : HasSameHatGroups B (B'.recount (d_eq σ)) := by
    refine ⟨hasHatPartners_of_regular_pair hB hD' hp hp' hJ (hsplit J hJ) hr hr' fun o' => ?_,
      hasHatPartners_of_regular_pair hD' hB hp hp' (hsplit J hJ) hJ hr' hr fun o => ?_⟩
    · obtain ⟨o, ho⟩ := h.exists_system_left h₀ o'
      exact ⟨o, (e ho).map AddEquiv.symm⟩
    · obtain ⟨o', ho'⟩ := h.exists_system_right h₀ hone hJ o
      exact ⟨o', e ho'⟩
  rwa [B'.recount_eq] at key

end FarFloer.Based.IsSplitStabilisation

end
