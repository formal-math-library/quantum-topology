/-
Moving a link inside an embedded copy of space.
-/
import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.Lemmas.Skein.Homotopy.SupportedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.InteriorTriples

/-!
# Moving a link inside a chart

A link which inside the image of the open cube is a model `S` with vertical framing is moved by a
displacement with compact support in the cube. If along the way the model stays embedded in the
cube and vertical vectors stay vertical, the moved link has the same class.

## Main results

* `Skein.OtherBridge.linkClass_eq_of_support_eq`: the class depends only on the framed points.
* `Skein.OtherBridge.exists_move`: moving inside the cube.
-/

noncomputable section

open Set Function Filter
open Canon.Skein (modelBox vertical AgreesWith localPiece)
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Links in the interior with the same framed points have the same class. -/
theorem linkClass_eq_of_support_eq {L L' : Canon.FramedLink I M} (hL' : IsInterior L')
    (h : L.support = L'.support) : linkClass L = linkClass L' := by
  obtain ⟨e, r, Φ, hΦ, hb, h0, h1, hmem⟩ := Canon.FramedLink.exists_family_of_support_eq h
  exact linkClass_eq_of_family e r Φ hΦ (fun u _ => hb u)
    (fun i u _ t => hL' _ ⟨_, hmem i (u, t), rfl⟩) h0 h1

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A band pushed forward by a map which is injective on it and immersive along it. -/
theorem isFramedLinkBand_map {f : M → M} (hf : ContMDiff I I ∞ f) {n : ℕ}
    {band : Fin n → ℝ → TangentBundle I M} (h : Canon.IsFramedLinkBand band)
    (hinj : ∀ i j s t, f (band i s).proj = f (band j t).proj →
      (band i s).proj = (band j t).proj)
    (himm : ∀ i t, Injective (mfderiv I I f (band i t).proj)) :
    Canon.IsFramedLinkBand fun i t => tangentMap I I f (band i t) := by
  refine ⟨fun i => (hf.contMDiff_tangentMap (by simp)).comp (h.smooth i),
    fun i t => congrArg (tangentMap I I f) (h.periodic i t),
    fun i j s t hst => h.injective i j s t (hinj i j s t hst), fun i t => ?_⟩
  let γ : ℝ → M := fun u => (band i u).proj
  let vel : E := Canon.curveVelocity I γ t
  let w : E := (band i t).2
  let D : E →L[ℝ] E := mfderiv I I f (γ t)
  have hv : (Canon.curveVelocity I (f ∘ γ) t : E) = D vel := by
    rw [Canon.curveVelocity, mfderiv_comp t (hf.mdifferentiableAt (by simp))
      ((h.contMDiff_proj i).mdifferentiableAt (by simp))]
    rfl
  have hli : LinearIndependent ℝ (D.toLinearMap ∘ ![vel, w]) :=
    (show LinearIndependent ℝ ![vel, w] from h.independent i t).map' _
      (LinearMap.ker_eq_bot.2 (himm i t))
  show LinearIndependent ℝ (M := E) ![(Canon.curveVelocity I (f ∘ γ) t : E), D w]
  rw [hv]
  convert hli using 1
  funext k
  fin_cases k <;> rfl

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
/-- The image of a smooth map of space with bijective differentials lies in the interior. -/
theorem isInteriorPoint_of_bijective {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hφ : ContMDiff (𝓡 3) I ∞ φ) {q : EuclideanSpace ℝ (Fin 3)}
    (hbij : Bijective (mfderiv (𝓡 3) I φ q)) : I.IsInteriorPoint (φ q) :=
  (hφ.mdifferentiableAt (x := q) (by simp)).isInteriorPoint_of_surjective_mfderiv hbij.2
    BoundarylessManifold.isInteriorPoint

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- The points of a link which agrees with a model. -/
theorem image_eq_of_agreesWith {φ : EuclideanSpace ℝ (Fin 3) → M}
    {K : Set (TangentBundle I M)} {S : Set (EuclideanSpace ℝ (Fin 3))}
    {L : Canon.FramedLink I M} (h : AgreesWith φ K S L) :
    L.image = Bundle.TotalSpace.proj '' K ∪ φ '' (S ∩ modelBox) := by
  rw [Canon.FramedLink.image, h.2, image_union, localPiece, image_image]
  rfl

/-- **Moving inside the cube.** -/
theorem exists_move {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : ContMDiff (𝓡 3) I ∞ φ)
    (hemb : Topology.IsOpenEmbedding φ) (hbij : ∀ q, Bijective (mfderiv (𝓡 3) I φ q))
    {K : Set (TangentBundle I M)} {S : Set (EuclideanSpace ℝ (Fin 3))}
    {L : Canon.FramedLink I M} (hL : AgreesWith φ K S L) (hint : IsInterior L)
    {D : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hD : ContDiff ℝ ∞ D)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C) (hCbox : C ⊆ modelBox)
    (hDC : ∀ q, q ∉ C → D q = 0)
    (hbox : ∀ q ∈ S ∩ modelBox, ∀ u ∈ Icc (0 : ℝ) 1, q + u • D q ∈ modelBox)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (fun q => q + u • D q) (S ∩ modelBox))
    (himm : ∀ q ∈ S ∩ modelBox, ∀ u ∈ Icc (0 : ℝ) 1,
      Injective fun v => v + u • fderiv ℝ D q v)
    (hvert : ∀ q ∈ S ∩ modelBox, fderiv ℝ D q vertical = 0) :
    ∃ L' : Canon.FramedLink I M, AgreesWith φ K ((fun q => q + D q) '' (S ∩ modelBox)) L' ∧
      IsInterior L' ∧ linkClass L = linkClass L' := by
  let g : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u q => q + u • D q
  have hg : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 3) => g p.1 p.2 :=
    contDiff_snd.add (contDiff_fst.smul (hD.comp contDiff_snd))
  have hgC : ∀ u q, q ∉ C → g u q = q := fun u q hq => by simp [g, hDC q hq]
  let F : ℝ → M → M := fun u => Canon.extendById φ (g u)
  have hF : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => F p.1 p.2 :=
    Canon.contMDiff_extendById hφ hemb hbij hg hC hgC
  have hFu : ∀ u, ContMDiff I I ∞ (F u) := fun u =>
    hF.comp (f := fun x : M => ((u, x) : ℝ × M)) (contMDiff_const.prodMk contMDiff_id)
  have hout : ∀ x, x ∉ φ '' modelBox → ∀ u, F u x = x := fun x hx u =>
    Canon.extendById_of_notMem hemb hgC fun h => hx (image_mono hCbox h)
  have hin : ∀ u q, F u (φ q) = φ (g u q) := fun u q =>
    Canon.extendById_apply hemb.injective _ q
  have himgL := image_eq_of_agreesWith hL
  have hcases : ∀ i t, (L.band i t).proj ∉ φ '' modelBox ∨
      ∃ q ∈ S ∩ modelBox, φ q = (L.band i t).proj := fun i t => by
    have hm := L.proj_band_mem_image i t
    rw [himgL] at hm
    rcases hm with hm | hm
    · exact .inl (disjoint_left.1 hL.1 hm)
    · exact .inr hm
  have hband : ∀ u ∈ Icc (0 : ℝ) 1,
      Canon.IsFramedLinkBand fun i t => tangentMap I I (F u) (L.band i t) := by
    intro u hu
    refine isFramedLinkBand_map (hFu u) L.isFramedLinkBand (fun i j s t h => ?_) fun i t => ?_
    · rcases hcases i s with hx | ⟨p, hp, hpx⟩ <;> rcases hcases j t with hy | ⟨q, hq, hqy⟩
      · rwa [hout _ hx, hout _ hy] at h
      · rw [hout _ hx, ← hqy, hin] at h
        exact absurd ⟨_, hbox q hq u hu, h.symm⟩ hx
      · rw [hout _ hy, ← hpx, hin] at h
        exact absurd ⟨_, hbox p hp u hu, h⟩ hy
      · rw [← hpx, ← hqy, hin, hin] at h
        rw [← hpx, ← hqy, hinj u hu hp hq (hemb.injective h)]
    · rcases hcases i t with hx | ⟨q, hq, hqx⟩
      · have he : F u =ᶠ[𝓝 (L.band i t).proj] id := by
          filter_upwards [(hC.image hemb.continuous).isClosed.isOpen_compl.mem_nhds
            (fun h => hx (image_mono hCbox h))] with y hy
          exact Canon.extendById_of_notMem hemb hgC hy
        rw [he.mfderiv_eq, mfderiv_id]
        exact injective_id
      · rw [← hqx]
        intro a b hab
        obtain ⟨a, rfl⟩ := (hbij q).2 a
        obtain ⟨b, rfl⟩ := (hbij q).2 b
        have ha := Canon.tangentMap_extendById hφ hemb hbij hg hC hgC u ⟨q, a⟩
        have hb := Canon.tangentMap_extendById hφ hemb hbij hg hC hgC u ⟨q, b⟩
        have e : tangentMap (𝓡 3) I φ (tangentMap (𝓡 3) (𝓡 3) (g u) ⟨q, a⟩) =
            tangentMap (𝓡 3) I φ (tangentMap (𝓡 3) (𝓡 3) (g u) ⟨q, b⟩) := by
          rw [← ha, ← hb]
          exact congrArg (fun v => (⟨_, v⟩ : TangentBundle I M)) hab
        have e' := (hbij (g u q)).1 (eq_of_heq (Bundle.TotalSpace.mk.inj e).2)
        replace e' : fderiv ℝ (g u) q a = fderiv ℝ (g u) q b := by
          rw [← mfderiv_eq_fderiv]
          exact e'
        have hd : HasFDerivAt (g u)
            (ContinuousLinearMap.id ℝ _ + u • fderiv ℝ D q) q :=
          (hasFDerivAt_id q).add (((hD.differentiable (by simp)) q).hasFDerivAt.const_smul u)
        rw [hd.fderiv] at e'
        exact congrArg _ (himm q hq u hu e')
  let L' : Canon.FramedLink I M :=
    ⟨_, _, hband 1 (right_mem_Icc.2 zero_le_one)⟩
  have hK : ∀ p ∈ K, tangentMap I I (F 1) p = p := fun p hp =>
    Canon.tangentMap_extendById_of_notMem hemb hC hgC fun h =>
      disjoint_left.1 hL.1 ⟨p, hp, rfl⟩ (image_mono hCbox h)
  have hloc : ∀ q ∈ S ∩ modelBox, tangentMap I I (F 1) (tangentMap (𝓡 3) I φ ⟨q, vertical⟩) =
      tangentMap (𝓡 3) I φ ⟨q + D q, vertical⟩ := fun q hq => by
    rw [Canon.tangentMap_extendById hφ hemb hbij hg hC hgC 1 ⟨q, vertical⟩]
    have hd : HasFDerivAt (g 1) (ContinuousLinearMap.id ℝ _ + (1 : ℝ) • fderiv ℝ D q) q :=
      (hasFDerivAt_id q).add (((hD.differentiable (by simp)) q).hasFDerivAt.const_smul (1 : ℝ))
    refine congrArg (tangentMap (𝓡 3) I φ) (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))
    · exact congrArg (q + ·) (one_smul ℝ (D q))
    · show mfderiv (𝓡 3) (𝓡 3) (g 1) q vertical = vertical
      rw [mfderiv_eq_fderiv, hd.fderiv]
      show vertical + (1 : ℝ) • fderiv ℝ D q vertical = vertical
      rw [hvert q hq, smul_zero, add_zero]
  have hS' : (fun q => q + D q) '' (S ∩ modelBox) ⊆ modelBox := by
    rintro _ ⟨q, hq, rfl⟩
    simpa using hbox q hq 1 (right_mem_Icc.2 zero_le_one)
  have hagree : AgreesWith φ K ((fun q => q + D q) '' (S ∩ modelBox)) L' := by
    refine ⟨hL.1, ?_⟩
    have e : L'.support = tangentMap I I (F 1) '' L.support := by
      simp only [Canon.FramedLink.support, image_iUnion, ← range_comp]
      rfl
    rw [e, hL.2, image_union, localPiece, localPiece, inter_eq_left.2 hS', image_image,
      image_image, image_congr hK, image_id', image_congr hloc]
  have hint' : ∀ i t (u : ℝ), I.IsInteriorPoint (F u (L.band i t).proj) := fun i t u => by
    rcases hcases i t with hx | ⟨q, -, hqx⟩
    · rw [hout _ hx]
      exact hint _ (L.proj_band_mem_image i t)
    · rw [← hqx, hin]
      exact isInteriorPoint_of_bijective hφ (hbij _)
  refine ⟨L', hagree, fun x hx => ?_, ?_⟩
  · obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    exact hint' i t 1
  refine linkClass_eq_of_family (Equiv.refl _) (fun _ => false)
    (fun i p => tangentMap I I (F p.1) (L.band i p.2)) (fun i => ?_) hband
    (fun i u _ t => hint' i t u) (fun i t => ?_) fun i t => rfl
  · exact (Canon.contMDiff_tangentMap_family hF).comp (f := fun p : ℝ × ℝ => (p.1, L.band i p.2))
      (contDiff_fst.contMDiff.prodMk
        ((L.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff))
  · have he : F 0 = id := funext fun x => by
      by_cases h : x ∈ range φ
      · obtain ⟨q, rfl⟩ := h
        rw [hin]
        simp [g]
      · exact hout x (fun h' => h (image_subset_range φ _ h')) 0
    show tangentMap I I (F 0) (L.band i t) = L.band i t
    rw [he, tangentMap_id, id]

end Skein.OtherBridge
