/-
Framed links with the same underlying curves and nowhere antipodal framings.
-/
import Canon.Bridge.Proofs.Skein.SameImage
import Canon.Bridge.Proofs.Skein.Retraction
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.UnionIsotopy

/-!
# Links with the same image

Two links given by curves and vector fields, with the same image in the interior and with fields
that are joined linearly without meeting the velocity, are isotopic: the field of the first is
written as a function of the point, carried to the parameters of the second and interpolated.

## Main results

* `Skein.OtherBridge.isIsotopic_of_image_interpolation`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A smooth map into a normed space and a smooth field along it give a smooth map into the
tangent bundle of the space. -/
theorem contMDiff_tangentBundle_mk {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {c g : X → V} (hc : ContDiff ℝ ∞ c) (hg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, X) 𝓘(ℝ, V).tangent ∞ fun p =>
      (⟨c p, g p⟩ : TangentBundle 𝓘(ℝ, V) V) := fun p => by
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hc.contMDiff p, ?_⟩
  simpa using hg.contMDiff p

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- **Links with the same image.**  If two links run through the same interior points and the
framings are joined linearly by vectors independent of the velocity, they are isotopic. -/
theorem isIsotopic_of_image_interpolation {L L' : Canon.FramedLink I M}
    (hint : ∀ x ∈ L.image, I.IsInteriorPoint x) (himg : L.image = L'.image)
    (h : ∀ i s k t, L'.curve i s = L.curve k t → ∀ u ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      (M := E) ![(Canon.curveVelocity I (L'.curve i) s : E),
        (1 - u) • framingVec L k t + u • framingVec L' i s]) :
    L.IsIsotopic L' := by
  rcases Nat.eq_zero_or_pos L.numComponents with h0 | hpos
  · refine Canon.FramedLink.isIsotopic_of_support_eq ?_
    have h0' : L'.numComponents = 0 := by
      by_contra hne
      have : L'.curve ⟨0, Nat.pos_of_ne_zero hne⟩ 0 ∈ L.image :=
        himg ▸ L'.proj_band_mem_image _ _
      obtain ⟨i, -⟩ := Canon.FramedLink.mem_image.1 this
      exact (Fin.cast h0 i).elim0
    rw [Canon.FramedLink.eq_emptyLink h0, Canon.FramedLink.eq_emptyLink h0']
  have : Nonempty M := ⟨(L.band ⟨0, hpos⟩ 0).proj⟩
  obtain ⟨N, j, π, W, U, hj, hU, hKU, hW, hjW, hjinj, hjimm, hπ, hπj⟩ :=
    exists_embedding_retraction L.isCompact_image hint
  let V' := Fin N → E × ℝ
  have hγU : ∀ i t, L.curve i t ∈ U := fun i t => hKU (L.proj_band_mem_image i t)
  have hγ'U : ∀ i t, L'.curve i t ∈ U := fun i t =>
    hKU (himg ▸ L'.proj_band_mem_image i t)
  have hon : ∀ i s, ∃ k t, L.curve k t = L'.curve i s := fun i s =>
    Canon.FramedLink.mem_image.1 (himg ▸ L'.proj_band_mem_image i s)
  -- framings pushed into the normed space
  let f : ∀ (K : Canon.FramedLink I M), Fin K.numComponents → ℝ → V' := fun K i t =>
    (tangentMap I 𝓘(ℝ, Fin N → E × ℝ) j (K.band i t)).2
  have hf : ∀ (K : Canon.FramedLink I M) i, ContDiff ℝ ∞ (f K i) := fun K i =>
    ((contMDiff_snd_tangentBundle_modelSpace (Fin N → E × ℝ)
      𝓘(ℝ, Fin N → E × ℝ)).comp ((hj.contMDiff_tangentMap (by simp)).comp
        (K.isFramedLinkBand.smooth i))).contDiff
  have hfper : ∀ (K : Canon.FramedLink I M) i, Periodic (f K i) 1 := fun K i t =>
    congrArg (fun p : TangentBundle I M =>
      ((tangentMap I 𝓘(ℝ, Fin N → E × ℝ) j p).2 : Fin N → E × ℝ))
      (K.isFramedLinkBand.periodic i t)
  have hjγ : ∀ (K : Canon.FramedLink I M) i, ContDiff ℝ ∞ fun t => j (K.curve i t) := fun K i =>
    (hj.comp (K.contMDiff_curve i)).contDiff
  obtain ⟨G, hG, hGf⟩ := exists_contDiff_along (c := fun i t => j (L.curve i t)) (f := f L)
    (hjγ L) (fun i t => congrArg j (L.periodic_curve i t))
    (fun i k s t hst => L.isFramedLinkBand.injective i k s t (hjinj (hγU i s) (hγU k t) hst))
    (fun i t h => L.curveVelocity_ne_zero i t (hjimm _ (hγU i t) (by
      rw [map_zero]
      exact (hasDerivAt_comp_curve hj (L.contMDiff_curve i) t).deriv.symm.trans h)))
    (hf L) (hfper L)
  let c : ℝ → ℝ := Real.smoothTransition
  have hc01 : ∀ u, c u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  -- the family, in the tangent bundle of the normed space and then in that of `M`
  let g : Fin L'.numComponents → ℝ × ℝ → V' := fun i p =>
    (1 - c p.1) • G (j (L'.curve i p.2)) + c p.1 • f L' i p.2
  let Φ : Fin L'.numComponents → ℝ × ℝ → TangentBundle I M := fun i p =>
    tangentMap 𝓘(ℝ, Fin N → E × ℝ) I π ⟨j (L'.curve i p.2), g i p⟩
  have hproj : ∀ i p, (Φ i p).proj = L'.curve i p.2 := fun i p => hπj _ (hγ'U i p.2)
  have hvec : ∀ i (p : ℝ × ℝ) k t, L'.curve i p.2 = L.curve k t →
      (show E from (Φ i p).2) = (1 - c p.1) • framingVec L k t + c p.1 • framingVec L' i p.2 := by
    intro i p k t hkt
    let J : E →L[ℝ] V' := mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j (L'.curve i p.2)
    have e1 : G (j (L'.curve i p.2)) = J (framingVec L k t) := by
      show G _ = mfderiv I 𝓘(ℝ, Fin N → E × ℝ) j (L'.curve i p.2) _
      rw [hkt, hGf]
      rfl
    show mfderiv 𝓘(ℝ, Fin N → E × ℝ) I π (j (L'.curve i p.2))
        ((1 - c p.1) • G (j (L'.curve i p.2)) + c p.1 • f L' i p.2) = _
    rw [show f L' i p.2 = J (framingVec L' i p.2) from rfl, e1, ← map_smul, ← map_smul,
      ← map_add]
    exact mfderiv_leftInverse_apply hj hU hW hπ hjW hπj (hγ'U i p.2) _
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (Φ i) := by
    intro i
    have hg : ContDiff ℝ ∞ (g i) := by
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => c p.1 :=
        Real.smoothTransition.contDiff.comp contDiff_fst
      exact ((contDiff_const.sub h1).smul (hG.comp ((hjγ L' i).comp contDiff_snd))).add
        (h1.smul ((hf L' i).comp contDiff_snd))
    have hsub := contMDiff_tangentBundle_mk ((hjγ L' i).comp contDiff_snd) hg
    intro p
    have hmem : j (L'.curve i p.2) ∈ W := hjW ⟨_, hγ'U i p.2, rfl⟩
    have hopen : IsOpen (Bundle.TotalSpace.proj ⁻¹' W :
        Set (TangentBundle 𝓘(ℝ, Fin N → E × ℝ) (Fin N → E × ℝ))) :=
      hW.preimage (FiberBundle.continuous_proj _ _)
    have ht := hπ.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hW.uniqueMDiffOn
    refine ContMDiffAt.comp (g := tangentMap 𝓘(ℝ, Fin N → E × ℝ) I π) p
      ((ht.contMDiffAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq ?_) (hsub p)
    filter_upwards [hopen.mem_nhds hmem] with q hq
    exact (tangentMapWithin_eq_tangentMap (hW.uniqueMDiffWithinAt hq)
      ((hπ.contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt (by simp))).symm
  have hband : ∀ u, Canon.IsFramedLinkBand fun i t => Φ i (u, t) := fun u => by
    refine ⟨fun i => (hsm i).comp (ContDiff.contMDiff (by fun_prop)), fun i t => ?_,
      fun i k s t hst => L'.isFramedLinkBand.injective i k s t (by rwa [hproj, hproj] at hst),
      fun i t => ?_⟩
    · show Φ i (u, t + 1) = Φ i (u, t)
      simp only [Φ, g]
      rw [L'.periodic_curve i t, hfper L' i t]
    · obtain ⟨k, r, hkr⟩ := hon i t
      have hfun : (fun s => (Φ i (u, s)).proj) = L'.curve i := funext fun s => hproj i (u, s)
      have h1 : (Canon.curveVelocity I (fun s => (Φ i (u, s)).proj) t : E) =
        (Canon.curveVelocity I (L'.curve i) t : E) :=
          congrArg (fun γ : ℝ → M => (Canon.curveVelocity I γ t : E)) hfun
      show LinearIndependent ℝ (M := E) ![(Canon.curveVelocity I (fun s => (Φ i (u, s)).proj) t : E),
        (show E from (Φ i (u, t)).2)]
      simp only [h1, hvec i (u, t) k r hkr.symm]
      exact h i t k r hkr.symm _ (hc01 u)
  let L'' : Canon.FramedLink I M := ⟨_, _, hband 0⟩
  have hsupp : L.support = L''.support := by
    have key : ∀ i s k t, L'.curve i s = L.curve k t → Φ i (0, s) = L.band k t := by
      intro i s k t hkt
      refine Bundle.TotalSpace.ext ((hproj i (0, s)).trans hkt) (heq_of_eq ?_)
      refine (hvec i (0, s) k t hkt).trans ?_
      simp only [c, Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero]
      rfl
    ext p
    simp only [Canon.FramedLink.support, mem_iUnion, mem_range, L'']
    constructor
    · rintro ⟨k, t, rfl⟩
      obtain ⟨i, s, his⟩ := Canon.FramedLink.mem_image.1 (himg ▸ L.proj_band_mem_image k t)
      exact ⟨i, s, key i s k t his⟩
    · rintro ⟨i, s, rfl⟩
      obtain ⟨k, t, hkt⟩ := hon i s
      exact ⟨k, t, (key i s k t hkt.symm).symm⟩
  refine (Canon.FramedLink.isIsotopic_of_support_eq hsupp).trans _ _ _
    (.rel _ _ ⟨Equiv.refl _, fun _ => false, Φ, hsm, hband, fun i t => rfl, fun i t => ?_⟩)
  obtain ⟨k, r, hkr⟩ := hon i t
  refine Bundle.TotalSpace.ext (hproj i (1, t)) (heq_of_eq ?_)
  refine (hvec i (1, t) k r hkr.symm).trans ?_
  simp only [c, Real.smoothTransition.one, sub_self, one_smul, zero_smul, zero_add]
  rfl

end Skein.OtherBridge
