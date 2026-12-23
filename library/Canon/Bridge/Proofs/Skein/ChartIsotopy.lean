/-
Moving a link inside a chart.
-/
import Canon.Other.Proofs.Lemmas.Skein.Grading
import Canon.Other.Proofs.Lemmas.Skein.IsotopyFamily
import Canon.Other.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy

/-!
# Moving the model of a link inside a chart

If a link agrees in the cube of a positive embedding with a model, vertically framed, and a family
of maps of space moves the model inside the cube, resting near the sides, without making two
points meet and without making a strand vertical, then the link is isotopic to one agreeing with
the moved model and with the same outside.

## Main results

* `Skein.OtherBridge.exists_isIsotopic_agreesWith`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

open Canon.Skein (modelBox vertical AgreesWith IsPositiveEmbedding)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The velocity of a curve read through a map of space. -/
theorem curveVelocity_comp_space {φ : EuclideanSpace ℝ (Fin 3) → M} {c : ℝ → EuclideanSpace ℝ (Fin 3)}
    {c' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (hφ : MDifferentiableAt (𝓡 3) I φ (c t))
    (hc : HasDerivAt c c' t) :
    (Canon.curveVelocity I (φ ∘ c) t : E) = Canon.differential (𝓡 3) I φ (c t) c' := by
  rw [Canon.curveVelocity, (hφ.hasMFDerivAt.comp t hc.hasFDerivAt.hasMFDerivAt).mfderiv]
  show Canon.differential (𝓡 3) I φ (c t) ((1 : ℝ) • c') = _
  rw [one_smul]

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M]

/-- **Moving a model.** -/
theorem exists_isIsotopic_agreesWith {o : Canon.ManifoldOrientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsPositiveEmbedding o φ) {L : Canon.FramedLink I M}
    {K : Set (TangentBundle I M)} {S S' : Set (EuclideanSpace ℝ (Fin 3))}
    (h : AgreesWith φ K S L) {G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hG : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => G z.1 z.2)
    (h0 : ∀ q ∈ S ∩ modelBox, G 0 q = q) {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C)
    (hCbox : C ⊆ modelBox) (hfix : ∀ u, ∀ q ∈ S ∩ modelBox, q ∉ C → G u q = q)
    (hbox : ∀ u, MapsTo (G u) (S ∩ modelBox) modelBox) (hinj : ∀ u, InjOn (G u) (S ∩ modelBox))
    (hvel : ∀ u (c : ℝ → EuclideanSpace ℝ (Fin 3)) c' d t, HasDerivAt c c' t →
      (∀ᶠ r in 𝓝 t, c r ∈ S) → LinearIndependent ℝ ![c', vertical] →
      HasDerivAt (fun r => G u (c r)) d t → LinearIndependent ℝ ![d, vertical])
    (hS' : G 1 '' (S ∩ modelBox) = S' ∩ modelBox) :
    ∃ L' : Canon.FramedLink I M, AgreesWith φ K S' L' ∧ L.IsIsotopic L' := by
  classical
  set ψ := invFun φ
  have hψ : ∀ q, ψ (φ q) = q := leftInverse_invFun hφ.1.injective
  have hψsm : ∀ q, ContMDiffAt I (𝓡 3) ∞ ψ (φ q) := fun q =>
    Canon.contMDiffAt_invFun hφ.2.1 hφ.1 (hφ.bijective_mfderiv q)
  set B := φ '' modelBox
  have hopen : IsOpen modelBox := by
    rw [show modelBox = ⋂ k : Fin 3, {q : EuclideanSpace ℝ (Fin 3) | |q k| < 1} by
      ext q; simp [modelBox]]
    exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const
  have hB : IsOpen B := hφ.1.isOpenMap _ hopen
  have hCc : IsClosed (φ '' C) := (hC.image hφ.2.1.continuous).isClosed
  -- in the cube the link is the vertically framed model
  have hin : ∀ i t, L.curve i t ∈ B → ψ (L.curve i t) ∈ S ∩ modelBox ∧
      L.band i t = tangentMap (𝓡 3) I φ ⟨ψ (L.curve i t), vertical⟩ := by
    intro i t hB'
    have hmem : L.band i t ∈ L.support := mem_iUnion.2 ⟨i, t, rfl⟩
    rw [h.2] at hmem
    rcases hmem with hm | ⟨q, hq, hqb⟩
    · exact absurd hB' (h.1.notMem_of_mem_left ⟨_, hm, rfl⟩)
    · have hp : φ q = L.curve i t := congrArg Bundle.TotalSpace.proj hqb
      rw [← hp, hψ]
      exact ⟨hq, hqb.symm⟩
  let T : EuclideanSpace ℝ (Fin 3) → TangentBundle I M := fun q =>
    tangentMap (𝓡 3) I φ ⟨q, vertical⟩
  let Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle I M := fun i p =>
    if L.curve i p.2 ∈ B then T (G p.1 (ψ (L.curve i p.2))) else L.band i p.2
  have hout : ∀ i p, L.curve i p.2 ∉ φ '' C → Φ i p = L.band i p.2 := by
    intro i p hp
    by_cases hb : L.curve i p.2 ∈ B
    · obtain ⟨hq, hband⟩ := hin i p.2 hb
      obtain ⟨q, -, hqe⟩ := id hb
      have hqC : ψ (L.curve i p.2) ∉ C := fun hc => hp ⟨_, hc, by rw [← hqe, hψ]⟩
      simp only [Φ, if_pos hb]
      rw [hfix p.1 _ hq hqC, hband]
    · exact if_neg hb
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i) := by
    intro i p
    have hγ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ => L.curve i z.2) p :=
      ((L.contMDiff_curve i).comp contDiff_snd.contMDiff) p
    by_cases hb : L.curve i p.2 ∈ B
    · obtain ⟨q, -, hq⟩ := id hb
      have hc : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun z : ℝ × ℝ => ψ (L.curve i z.2)) p :=
        (hq ▸ hψsm q).comp p hγ
      have hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞
          (fun z : ℝ × ℝ => G z.1 (ψ (L.curve i z.2))) p :=
        hG.contMDiff.contMDiffAt.comp p (contDiff_fst.contMDiff.contMDiffAt.prodMk_space hc)
      have hpt : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3).tangent ∞ (fun z : ℝ × ℝ =>
          (⟨G z.1 (ψ (L.curve i z.2)), vertical⟩ :
            TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)))) p := by
        rw [Bundle.contMDiffAt_totalSpace]
        exact ⟨hg, by simpa using contMDiffAt_const⟩
      refine (((hφ.2.1.contMDiff_tangentMap (m := ∞) le_rfl).contMDiffAt).comp p
        hpt).congr_of_eventuallyEq ?_
      filter_upwards [hγ.continuousAt.preimage_mem_nhds (hB.mem_nhds hb)] with z hz
      exact if_pos hz
    · refine ((L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff p).congr_of_eventuallyEq ?_
      have hp : L.curve i p.2 ∉ φ '' C := fun hc => hb (image_mono hCbox hc)
      filter_upwards [hγ.continuousAt.preimage_mem_nhds (hCc.isOpen_compl.mem_nhds hp)] with z hz
      exact hout i z hz
  have hproj : ∀ i p, (Φ i p).proj ∈ B ↔ L.curve i p.2 ∈ B := by
    intro i p
    by_cases hb : L.curve i p.2 ∈ B
    · simp only [Φ, if_pos hb, iff_true_intro hb, iff_true]
      exact ⟨_, hbox _ (hin i p.2 hb).1, rfl⟩
    · simp only [Φ, if_neg hb]
      exact Iff.rfl
  have hfam : Canon.FramedLink.IsSmoothFamily Φ := by
    refine ⟨hsm, fun s => ⟨fun i => (hsm i).comp
      (contDiff_const.prodMk contDiff_id).contMDiff, fun i t => ?_, fun i j a b hab => ?_,
      fun i t => ?_⟩⟩
    · show Φ i (s, t + 1) = Φ i (s, t)
      simp only [Φ]
      rw [L.periodic_curve i t, L.isFramedLinkBand.periodic i t]
    · by_cases ha : L.curve i a ∈ B
      · have hb : L.curve j b ∈ B := (hproj j (s, b)).1 (hab ▸ (hproj i (s, a)).2 ha)
        simp only [Φ, if_pos ha, if_pos hb] at hab
        have he := hinj s (hin i a ha).1 (hin j b hb).1 (hφ.1.injective hab)
        obtain ⟨q, -, hq⟩ := ha
        obtain ⟨q', -, hq'⟩ := hb
        rw [← hq, ← hq', hψ, hψ] at he
        exact L.isFramedLinkBand.injective i j a b (hq.symm.trans ((congrArg φ he).trans hq'))
      · have hb : L.curve j b ∉ B := fun hb =>
          ha ((hproj i (s, a)).1 (hab.symm ▸ (hproj j (s, b)).2 hb))
        simp only [Φ, if_neg ha, if_neg hb] at hab
        exact L.isFramedLinkBand.injective i j a b hab
    · by_cases hb : L.curve i t ∈ B
      · obtain ⟨hq, hband⟩ := hin i t hb
        have hnear : ∀ᶠ r in 𝓝 t, L.curve i r ∈ B :=
          (L.contMDiff_curve i).continuous.continuousAt.eventually (hB.mem_nhds hb)
        obtain ⟨q, -, hqe⟩ := id hb
        set c := fun r => ψ (L.curve i r) with hc_def
        have hct : φ (c t) = L.curve i t := by rw [hc_def]; simp only [← hqe, hψ]
        have hc : HasDerivAt c (deriv c t) t :=
          ((contMDiffAt_iff_contDiffAt.1 ((hqe ▸ hψsm q).comp t
            (L.contMDiff_curve i t))).differentiableAt (by simp)).hasDerivAt
        have hd : HasDerivAt (fun r => G s (c r)) (deriv (fun r => G s (c r)) t) t :=
          ((hG.differentiable (by simp) _).comp t
            ((differentiableAt_const s).prodMk hc.differentiableAt)).hasDerivAt
        have hind := L.isFramedLinkBand.independent i t
        have e1 : (Canon.curveVelocity I (L.curve i) t : E) =
            Canon.differential (𝓡 3) I φ (c t) (deriv c t) := by
          rw [← curveVelocity_comp_space (hφ.2.1.mdifferentiableAt (by simp)) hc]
          have he : L.curve i =ᶠ[𝓝 t] φ ∘ c := by
            filter_upwards [hnear] with r hr
            obtain ⟨p, -, hp⟩ := hr
            simp only [hc_def, comp_apply, ← hp, hψ]
          exact congrArg (fun D : ℝ →L[ℝ] E => D 1) he.mfderiv_eq
        have e2 : ((L.band i t).2 : E) = Canon.differential (𝓡 3) I φ (c t) vertical :=
          congrArg (fun z : TangentBundle I M => (z.2 : E)) hband
        let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := Canon.differential (𝓡 3) I φ (c t)
        have hli : LinearIndependent ℝ ![deriv c t, vertical] := by
          refine LinearIndependent.of_comp D.toLinearMap ?_
          have e : (D.toLinearMap ∘ ![deriv c t, vertical] : Fin 2 → E) =
              ![(Canon.curveVelocity I (L.curve i) t : E), ((L.band i t).2 : E)] := by
            rw [e1, e2]
            funext j
            fin_cases j <;> rfl
          rw [e]
          exact hind
        have hnew := hvel s c _ _ t hc (by
          filter_upwards [hnear] with r hr using (hin i r hr).1.1) hli hd
        have hev : (fun r => (Φ i (s, r)).proj) =ᶠ[𝓝 t] φ ∘ fun r => G s (c r) := by
          filter_upwards [hnear] with r hr
          simp only [Φ, if_pos hr, comp_apply, hc_def]
          rfl
        have e3 : (Canon.curveVelocity I (fun r => (Φ i (s, r)).proj) t : E) =
            Canon.differential (𝓡 3) I φ (G s (c t)) (deriv (fun r => G s (c r)) t) := by
          rw [← curveVelocity_comp_space (hφ.2.1.mdifferentiableAt (by simp)) hd]
          exact congrArg (fun D : ℝ →L[ℝ] E => D 1) hev.mfderiv_eq
        have e4 : ((Φ i (s, t)).2 : E) =
            Canon.differential (𝓡 3) I φ (G s (c t)) vertical :=
          congrArg (fun z : TangentBundle I M => (z.2 : E))
            (show Φ i (s, t) = T (G s (c t)) from if_pos hb)
        let D' : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := Canon.differential (𝓡 3) I φ (G s (c t))
        show LinearIndependent ℝ (M := E)
          ![(Canon.curveVelocity I (fun r => (Φ i (s, r)).proj) t : E), ((Φ i (s, t)).2 : E)]
        rw [e3, e4]
        have e : (D'.toLinearMap ∘ ![deriv (fun r => G s (c r)) t, vertical] : Fin 2 → E) =
            ![D' (deriv (fun r => G s (c r)) t), D' vertical] := by
          funext j
          fin_cases j <;> rfl
        exact e ▸ hnew.map' D'.toLinearMap
          (LinearMap.ker_eq_bot.2 (hφ.bijective_mfderiv _).1)
      · have hp : L.curve i t ∉ φ '' C := fun hc => hb (image_mono hCbox hc)
        have hev : (fun r => Φ i (s, r)) =ᶠ[𝓝 t] L.band i := by
          filter_upwards [(L.contMDiff_curve i).continuous.continuousAt.preimage_mem_nhds
            (hCc.isOpen_compl.mem_nhds hp)] with r hr
          exact hout i (s, r) hr
        show LinearIndependent ℝ (M := E)
          ![(Canon.curveVelocity I (fun r => (Φ i (s, r)).proj) t : E), ((Φ i (s, t)).2 : E)]
        have e3 : (Canon.curveVelocity I (fun r => (Φ i (s, r)).proj) t : E) =
            (Canon.curveVelocity I (L.curve i) t : E) :=
          congrArg (fun D : ℝ →L[ℝ] E => D 1)
            (hev.fun_comp (Bundle.TotalSpace.proj)).mfderiv_eq
        rw [e3, show Φ i (s, t) = L.band i t from if_neg hb]
        exact L.isFramedLinkBand.independent i t
  refine ⟨hfam.member 1, ⟨h.1, Subset.antisymm ?_ ?_⟩, ?_⟩
  · intro z hz
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
    show Φ i (1, t) ∈ _
    by_cases hb : L.curve i t ∈ B
    · refine .inr ⟨G 1 (ψ (L.curve i t)), ?_, ?_⟩
      · rw [← hS']
        exact mem_image_of_mem _ (hin i t hb).1
      · simp only [Φ, if_pos hb]
        rfl
    · have e : Φ i (1, t) = L.band i t := if_neg hb
      rw [e]
      have hmem : L.band i t ∈ L.support := mem_iUnion.2 ⟨i, t, rfl⟩
      rw [h.2] at hmem
      rcases hmem with hm | ⟨q, hq, hqb⟩
      · exact .inl hm
      · exact absurd ⟨q, hq.2, congrArg Bundle.TotalSpace.proj hqb⟩ hb
  · rintro z (hz | ⟨q', hq', rfl⟩)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (h.2 ▸ Or.inl hz : z ∈ L.support)
      exact mem_iUnion.2 ⟨i, t, if_neg (h.1.notMem_of_mem_left ⟨_, hz, rfl⟩)⟩
    · rw [← hS'] at hq'
      obtain ⟨q, hq, rfl⟩ := hq'
      obtain ⟨i, t, hit⟩ := mem_iUnion.1
        (h.2 ▸ Or.inr ⟨q, hq, rfl⟩ : tangentMap (𝓡 3) I φ ⟨q, vertical⟩ ∈ L.support)
      have hp : L.curve i t = φ q := congrArg Bundle.TotalSpace.proj hit
      refine mem_iUnion.2 ⟨i, t, ?_⟩
      show Φ i (1, t) = _
      simp only [Φ, if_pos (show L.curve i t ∈ B from ⟨q, hq.2, hp.symm⟩)]
      rw [hp, hψ]
  · refine Relation.EqvGen.trans _ (hfam.member 0) _ (Canon.FramedLink.isIsotopic_of_band_eq
      (Equiv.refl _) fun i => funext fun t => ?_) hfam.isIsotopic
    show Φ i (0, t) = L.band i t
    by_cases hb : L.curve i t ∈ B
    · obtain ⟨hq, hband⟩ := hin i t hb
      simp only [Φ, if_pos hb]
      rw [h0 _ hq, hband]
    · exact if_neg hb

end Skein.OtherBridge
