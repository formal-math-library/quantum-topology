/-
Making fields along pieces of bands: crosses, blends, images and vertical fields.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.RunningField
import Canon.Bridge.Proofs.Skein.CrossingField

/-!
# Ways to make fields along pieces

A field which near a parameter is the cross product of velocity and width, or a mean of it and
another field on its side, is a field along the piece there; so is the image of a field along a
piece by an immersion of equal dimension, and the vertical field of coordinates of space in whose
plane the piece lies.

## Main results

* `Canon.Skein.BoxAlgebra.isFieldAlong_blend`, `Canon.Skein.BoxAlgebra.IsFieldAlong.map`,
  `Canon.Skein.BoxAlgebra.isFieldAlong_vertical`.
-/

noncomputable section

open Set Function Filter Module
open scoped Manifold ContDiff Topology

namespace Canon.Skein.BoxAlgebra

open LineKink (Space)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {r : ℝ × ℝ → M} {σ : ℝ} {W : M → E}

/-- Combinations of two smooth fields along a curve are smooth. -/
lemma contMDiffAt_combination {γ : ℝ → M} {X Y : ℝ → E} {a b : ℝ → ℝ}
    (hX : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s => (⟨γ s, X s⟩ : TangentBundle I M)) σ)
    (hY : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s => (⟨γ s, Y s⟩ : TangentBundle I M)) σ)
    (ha : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ a σ) (hb : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ b σ) :
    ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun s => (⟨γ s, a s • X s + b s • Y s⟩ : TangentBundle I M)) σ := by
  rw [Bundle.contMDiffAt_totalSpace] at hX hY ⊢
  refine ⟨hX.1, ((ha.smul hX.2).add (hb.smul hY.2)).congr_of_eventuallyEq ?_⟩
  filter_upwards [hX.1.continuousAt.preimage_mem_nhds ((trivializationAt E (TangentSpace I
    (M := M)) (γ σ)).open_baseSet.mem_nhds (mem_baseSet_trivializationAt E _ (γ σ)))] with s hs
  have hlin := (trivializationAt E (TangentSpace I (M := M)) (γ σ)).linear ℝ hs
  refine (hlin.map_add _ _).trans ?_
  exact congrArg₂ (· + ·) (hlin.map_smul _ _) (hlin.map_smul _ _)

/-- The derivatives of a smooth piece are smooth along its middle line. -/
lemma contMDiffAt_pieceVel_pieceWidth (hr : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ r (σ, 0)) :
    ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun s => (⟨r (s, 0), pieceVel (E := E) I r s⟩ : TangentBundle I M)) σ ∧
      ContMDiffAt 𝓘(ℝ) I.tangent ∞
        (fun s => (⟨r (s, 0), pieceWidth (E := E) I r s⟩ : TangentBundle I M)) σ := by
  have key : ∀ v : ℝ × ℝ, ContMDiffAt 𝓘(ℝ) I.tangent ∞
      (fun s : ℝ => (⟨r (s, 0), mfderiv 𝓘(ℝ, ℝ × ℝ) I r (s, 0) v⟩ : TangentBundle I M)) σ := by
    intro v
    have hline : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun s : ℝ => ((s, 0) : ℝ × ℝ)) σ :=
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt
    have hd := (ContMDiffAt.mfderiv_const hr (m := ∞) le_rfl).comp σ hline
    refine ContMDiffAt.clm_apply_of_inCoordinates (IB₁ := 𝓘(ℝ, ℝ × ℝ))
      (b₁ := fun s : ℝ => ((s, 0) : ℝ × ℝ)) (b₂ := fun s : ℝ => r (s, 0))
      (v := fun _ => v) (ϕ := fun s => mfderiv 𝓘(ℝ, ℝ × ℝ) I r (s, 0)) hd ?_ (hr.comp σ hline)
    rw [Bundle.contMDiffAt_totalSpace]
    exact ⟨hline, (contMDiffAt_const (c := v)).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp)⟩
  exact ⟨key (1, 0), key (0, 1)⟩

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A vector completing two to a positive frame, scaled by a sign and averaged with their cross
product, is independent of them. -/
lemma linearIndependent_blend (h3 : finrank ℝ E = 3)
    {o : _root_.Orientation ℝ E (Fin (finrank ℝ E))} {a b c z : E}
    (hc : IsPositiveFrame o (frameTriple h3 a b c)) {ε : ℝ} (hε : ε * ε = 1) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hz : θ ≠ 0 → IsPositiveFrame o (frameTriple h3 a b (ε • z))) :
    LinearIndependent ℝ ![a, b, (1 - θ) • ε • c + θ • z] := by
  have hd : IsPositiveFrame o (frameTriple h3 a b ((1 - θ) • c + θ • (ε • z))) := by
    rcases eq_or_ne θ 0 with rfl | h0
    · rwa [sub_zero, one_smul, zero_smul, add_zero]
    · exact convex_setOf_isPositiveFrame h3 o a b hc (hz h0) (sub_nonneg.2 hθ.2) hθ.1
        (sub_add_cancel 1 θ)
  have hne : ε ≠ 0 := fun h => by simp [h] at hε
  have hli := (_root_.Skein.OtherBridge.linearIndependent_of_isPositiveFrame h3 hd).units_smul
    ![1, 1, Units.mk0 ε hne]
  have e : ε • ((1 - θ) • c + θ • ε • z) = (1 - θ) • ε • c + θ • z := by
    rw [smul_add, smul_comm ε (1 - θ) c, smul_comm ε θ (ε • z), smul_smul ε ε z, hε, one_smul]
  convert hli using 1
  funext i
  fin_cases i
  exacts [(one_smul _ _).symm, (one_smul _ _).symm, e.symm]

/-- **Blending the cross product with a field on its side.** -/
theorem isFieldAlong_blend {h3 : finrank ℝ E = 3} {o : ManifoldOrientation I M}
    {C : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] TangentSpace I x}
    (hC : IsCrossField I h3 o C) (hr : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ r (σ, 0))
    (hli : LinearIndependent ℝ ![pieceVel I r σ, pieceWidth I r σ]) {ε : ℝ} (hε : ε * ε = 1)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθI : θ σ ∈ Icc (0 : ℝ) 1) {Z : ℝ → E}
    (hZ : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s => (⟨r (s, 0), Z s⟩ : TangentBundle I M)) σ ∨
      θ =ᶠ[𝓝 σ] 0)
    (hZp : θ σ ≠ 0 → IsPositiveFrame (o.orient (r (σ, 0)))
      (frameTriple h3 (pieceVel I r σ) (pieceWidth I r σ) (ε • Z σ)))
    (hW : ∀ᶠ s in 𝓝 σ, W (r (s, 0)) = (1 - θ s) • ε •
      (show E from C (r (s, 0)) (pieceVel (E := E) I r s) (pieceWidth (E := E) I r s)) + θ s • Z s) :
    IsFieldAlong I r σ W := by
  obtain ⟨hv, hw⟩ := contMDiffAt_pieceVel_pieceWidth hr
  refine ⟨hr, ?_, ?_⟩
  · have hcr := hC.contMDiffAt_apply hv hw
    have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun s => (1 - θ s) * ε) σ :=
      ((contDiff_const.sub hθ).mul contDiff_const).contMDiff.contMDiffAt
    have hsum : ContMDiffAt 𝓘(ℝ) I.tangent ∞ (fun s => (⟨r (s, 0), ((1 - θ s) * ε) •
        (show E from C (r (s, 0)) (pieceVel (E := E) I r s) (pieceWidth (E := E) I r s)) + θ s • Z s⟩ :
          TangentBundle I M)) σ := by
      rcases hZ with hZ | hZ
      · exact contMDiffAt_combination hcr hZ h1 hθ.contMDiff.contMDiffAt
      · refine (contMDiffAt_combination hcr hcr h1 (b := fun _ => (0 : ℝ))
          contMDiffAt_const).congr_of_eventuallyEq ?_
        filter_upwards [hZ] with s hs
        simp only [Pi.zero_apply] at hs
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        refine congrArg₂ (fun u w : E => u + w) rfl ?_
        show θ s • Z s = (0 : ℝ) • (_ : E)
        rw [hs, zero_smul]
        exact (zero_smul ℝ _).symm
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [hW] with s hs
    rw [hs, mul_smul]
  · rw [hW.self_of_nhds]
    exact linearIndependent_blend h3 (hC.positive _ _ _ hli) hε hθI hZp

omit [FiniteDimensional ℝ E] in
/-- **The image of a field along a piece by an immersion.** -/
theorem IsFieldAlong.map {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold J ∞ M']
    (h : IsFieldAlong I r σ W) {f : M → M'} (hf : ContMDiff I J ∞ f)
    (hinj : Injective (mfderiv I J f (r (σ, 0)))) {W' : M' → E'}
    (hW : ∀ᶠ s in 𝓝 σ, W' (f (r (s, 0))) = mfderiv I J f (r (s, 0)) (W (r (s, 0)))) :
    IsFieldAlong J (f ∘ r) σ W' := by
  refine ⟨(hf _).comp _ h.piece_smooth, ?_, ?_⟩
  · refine ((hf.contMDiff_tangentMap le_rfl _).comp σ h.smooth).congr_of_eventuallyEq ?_
    filter_upwards [hW] with s hs
    simp only [comp_apply, tangentMap]
    rw [hs]
  · have key : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) J (f ∘ r) (σ, 0) v : E') =
        mfderiv I J f (r (σ, 0)) (mfderiv 𝓘(ℝ, ℝ × ℝ) I r (σ, 0) v) := fun v => by
      rw [mfderiv_comp _ ((hf _).mdifferentiableAt (by simp))
        (h.piece_smooth.mdifferentiableAt (by simp))]
      rfl
    obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] E', L = mfderiv I J f (r (σ, 0)) := ⟨_, rfl⟩
    have hLi : Injective L := hL ▸ hinj
    have h1 : pieceVel J (f ∘ r) σ = L (pieceVel I r σ) := hL ▸ key (1, 0)
    have h2 : pieceWidth J (f ∘ r) σ = L (pieceWidth I r σ) := hL ▸ key (0, 1)
    have h3 : W' ((f ∘ r) (σ, 0)) = L (W (r (σ, 0))) := hL ▸ hW.self_of_nhds
    rw [h1, h2, h3]
    have h4 := h.independent.map' L.toLinearMap (LinearMap.ker_eq_bot.2 hLi)
    rwa [show (L.toLinearMap ∘ ![pieceVel I r σ, pieceWidth I r σ, W (r (σ, 0))] : Fin 3 → E') =
      ![L (pieceVel I r σ), L (pieceWidth I r σ), L (W (r (σ, 0)))] from
        funext fun i => by fin_cases i <;> rfl] at h4

omit [FiniteDimensional ℝ E] in
/-- **The vertical field of coordinates along a piece in their plane.** -/
theorem isFieldAlong_vertical {φ : Space → M} (hφ : IsLocalDiffeomorph (𝓡 3) I ∞ φ)
    (hφi : Injective φ) (hr : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ r (σ, 0))
    (hli : LinearIndependent ℝ ![pieceVel I r σ, pieceWidth I r σ])
    (hflat : ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ), r q ∈ φ '' {z | z 2 = 0})
    (hW : ∀ z, W (φ z) = mfderiv (𝓡 3) I φ z vertical) : IsFieldAlong I r σ W := by
  obtain ⟨z₀, hz₀, hz₀r⟩ := hflat.self_of_nhds
  obtain ⟨Φ, hzΦ, hΦ⟩ := hφ z₀
  set g : ℝ × ℝ → Space := fun q => Φ.symm (r q) with hg
  have hinv : ∀ q, r q ∈ Φ.target → φ (g q) = r q := fun q hq =>
    (hΦ (Φ.toPartialEquiv.map_target hq)).trans (Φ.toPartialEquiv.right_inv hq)
  have hrT : r (σ, 0) ∈ Φ.target := by
    rw [← hz₀r, hΦ hzΦ]
    exact Φ.toPartialEquiv.map_source hzΦ
  have hev : ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ), r q ∈ Φ.target :=
    hr.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hrT)
  have hgs : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ g (σ, 0) :=
    ((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hrT))).comp _ hr
  have hcomp : r =ᶠ[𝓝 ((σ, 0) : ℝ × ℝ)] φ ∘ g := hev.mono fun q hq => (hinv q hq).symm
  have hz : ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ), g q 2 = 0 := by
    filter_upwards [hev, hflat] with q hq hqf
    obtain ⟨z, hz, hzr⟩ := hqf
    rwa [hφi ((hinv q hq).trans hzr.symm)]
  refine ⟨hr, ?_, ?_⟩
  · have hline : Tendsto (fun s : ℝ => ((s, 0) : ℝ × ℝ)) (𝓝 σ) (𝓝 (σ, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto σ
    have hv : ContMDiffAt 𝓘(ℝ) (𝓡 3).tangent ∞
        (fun s : ℝ => (⟨g (s, 0), vertical⟩ : TangentBundle (𝓡 3) Space)) σ :=
      (Bundle.contMDiffAt_totalSpace
        (f := fun s : ℝ => (⟨g (s, 0), vertical⟩ : TangentBundle (𝓡 3) Space))).2
        ⟨hgs.comp σ (g := g) (f := fun s : ℝ => ((s, 0) : ℝ × ℝ))
          (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffAt,
          (contMDiffAt_const (c := (vertical : Space))).congr_of_eventuallyEq
            (Eventually.of_forall fun s => by simp)⟩
    refine ((hφ.contMDiff.contMDiff_tangentMap le_rfl _).comp σ hv).congr_of_eventuallyEq ?_
    filter_upwards [hline.eventually hev] with s hs
    simp only [comp_apply, tangentMap]
    rw [← hinv _ hs, hW]
  · obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ →L[ℝ] Space, D = fderiv ℝ g (σ, 0) := ⟨_, rfl⟩
    obtain ⟨L, hL⟩ : ∃ L : Space →L[ℝ] E, L = mfderiv (𝓡 3) I φ (g (σ, 0)) := ⟨_, rfl⟩
    have hLi : Injective L := hL ▸
      ((hφ (g (σ, 0))).mfderivToContinuousLinearEquiv (by simp)).injective
    have key : ∀ v : ℝ × ℝ, (mfderiv 𝓘(ℝ, ℝ × ℝ) I r (σ, 0) v : E) = L (D v) := fun v => by
      rw [hcomp.mfderiv_eq, mfderiv_comp _ ((hφ _).mdifferentiableAt (by simp))
        (hgs.mdifferentiableAt (by simp)), hD, hL, mfderiv_eq_fderiv]
      rfl
    have hD2 : ∀ v, D v 2 = 0 := by
      intro v
      have h0 : fderiv ℝ (fun q => g q 2) (σ, 0) = 0 := by
        rw [Filter.EventuallyEq.fderiv_eq (f := fun _ => (0 : ℝ)) hz]
        simp
      have h1 := ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp _
        (hgs.contDiffAt.differentiableAt (by simp)).hasFDerivAt).fderiv
      rw [show (⇑(EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ) ∘ g) = fun q => g q 2 from rfl,
        h0] at h1
      rw [hD]
      exact (DFunLike.congr_fun h1 v).symm
    have hW0 : W (r (σ, 0)) = L vertical := by
      rw [← hinv _ hrT, hW]
      subst hL
      rfl
    rw [show pieceVel I r σ = L (D (1, 0)) from key _,
      show pieceWidth I r σ = L (D (0, 1)) from key _] at hli ⊢
    rw [hW0]
    have hli2 : LinearIndependent ℝ ![D (1, 0), D (0, 1)] := by
      refine LinearIndependent.of_comp L.toLinearMap ?_
      rwa [show (L.toLinearMap ∘ ![D (1, 0), D (0, 1)] : Fin 2 → E) = ![L (D (1, 0)), L (D (0, 1))]
        from funext fun i => by fin_cases i <;> rfl]
    have h3 : LinearIndependent ℝ ![D (1, 0), D (0, 1), vertical] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      rw [Fin.sum_univ_three] at hc
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hc
      have h2 : c 2 = 0 := by
        have := congrArg (fun v : Space => v 2) hc
        simpa [hD2, vertical] using this
      rw [h2, zero_smul, add_zero] at hc
      obtain ⟨e0, e1⟩ := LinearIndependent.pair_iff.1 hli2 _ _ hc
      intro i
      fin_cases i <;> assumption
    have h4 := h3.map' L.toLinearMap (LinearMap.ker_eq_bot.2 hLi)
    rwa [show (L.toLinearMap ∘ ![D (1, 0), D (0, 1), vertical] : Fin 3 → E) =
      ![L (D (1, 0)), L (D (0, 1)), L vertical] from funext fun i => by fin_cases i <;> rfl] at h4

end Canon.Skein.BoxAlgebra

end
