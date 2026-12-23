/-
Kauffman triples of the other part of the library thicken to skein triples.
-/
import Canon.Bridge.Proofs.Skein.CrossingBands
import Canon.Bridge.Proofs.Skein.ChartMove
import Canon.Bridge.Proofs.Skein.SameImage
import Canon.Lemmas.Skein.SmoothingTransfer
import Canon.Lemmas.Skein.Kauffman.SlideStandard

/-!
# Kauffman triples and skein triples

The thickenings of a Kauffman triple of the other part of the library are, up to isotopy, a skein triple of
this library with the same order of the smoothings: the crossing is thickened to bands with an
exact crossing, its smoothings are taken with the bands, and each is compared with the model
smoothing after this is moved inside the cube onto the cores.

## Main results

* `Skein.OtherBridge.exists_isSkeinTriple_of_isKauffmanTriple`: the triple.
-/

noncomputable section

open Set Function Filter
open Canon.Skein (modelBox vertical crossingModel AgreesWith)
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

/-- The chart of a crossing takes the vertical to a positive multiple of itself. -/
theorem fderiv_crossChart_vertical (ε : ℝ) (P : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (crossChart ε) P vertical = crossScale ε (P 0) (P 1) • vertical := by
  have hd : HasDerivAt (fun r : ℝ => crossChart ε (P + r • vertical))
      (crossScale ε (P 0) (P 1) • vertical) 0 := by
    have e : (fun r : ℝ => crossChart ε (P + r • vertical)) =
        fun r => crossChart ε P + r • (crossScale ε (P 0) (P 1) • vertical) := by
      funext r
      ext i
      fin_cases i <;> simp [crossChart, Canon.Skein.vertical]; ring
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (crossScale ε (P 0) (P 1) • vertical)).const_add (crossChart ε P)
  exact HasDerivAt.unique
    (((contDiff_crossChart ε).differentiable (by simp) P).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const vertical).const_add P) (by simp)) hd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The bands of a smoothing of an exact crossing sweep out the class of the model smoothing. -/
theorem exists_bands_linkClass_eq (o : Manifold.Orientation I M)
    {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : Canon.Skein.IsPositiveEmbedding o.toOther φ)
    {K : Set (TangentBundle I M)} {L L₁ : Canon.FramedLink I M}
    (hL : AgreesWith φ K crossingModel L) (hL₁ : IsInterior L₁) {κ : ℝ} (hκ : κ = 1 ∨ κ = -1)
    (h₁ : AgreesWith φ K (smoothingModel κ) L₁) {ε : ℝ} (hε : 0 < ε) (hε12 : ε ≤ 1 / 12)
    {b : Fin L.numComponents → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hball : IsOrientedBall o (φ ∘ crossChart ε)) {i₁ i₂ : Fin L.numComponents}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hside : c₁ * e₁ * (c₂ * e₂) < 0)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₁ (t₁ + c₁ * x, e₁ * s) = φ (crossChart ε (overStrip (x, s))))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i₂ (t₂ + c₂ * y, e₂ * s) = φ (crossChart ε (underStrip (y, s))))
    (hinter : bandSet b ∩ (φ ∘ crossChart ε) '' standardBall =
      (φ ∘ crossChart ε) '' (crossingTangle ∩ standardBall))
    (hcores : {x | ∃ i s, b i (s, 0) = x} = L.image)
    (hli : ∀ i s j t, b i (s, 0) = (L.band j t).proj → LinearIndependent ℝ
      ![coreVel (I := I) b i s, framingVec L j t, coreWidth (I := I) b i s])
    {T C : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : (T = zeroSmoothing ∧ C = KauffmanSphere.zeroArcs) ∨
      (T = inftySmoothing ∧ C = KauffmanSphere.inftyArcs))
    (hC : C = smoothingCores κ) :
    ∃ U : FramedLink I M, linkClass L₁ = Quotient.mk (FramedLink.isotopySetoid I M) U ∧
      (U : Set M) ∩ (φ ∘ crossChart ε) '' standardBall =
        (φ ∘ crossChart ε) '' (T ∩ standardBall) ∧
      bandSet b \ (φ ∘ crossChart ε) '' standardBall =
        (U : Set M) \ (φ ∘ crossChart ε) '' standardBall := by
  set ψ : EuclideanSpace ℝ (Fin 3) → M := φ ∘ crossChart ε with hψdef
  have hder : ∀ p, Injective (mfderiv (𝓡 3) I ψ p) := fun p => by
    obtain ⟨A, hA, -⟩ := hball.2.1 p
    intro x y hxy
    exact A.injective (by rw [hA x, hA y]; exact hxy)
  obtain ⟨n, b', hb', hset, hcore, hlocal⟩ := exists_bands_of_smoothing hb hball.1 hball.2.2
    (fun p _ => hder p)
    (fun p _ => isInteriorPoint_of_preserves hball.1 hball.2.1 BoundarylessManifold.isInteriorPoint)
    hc₁ hc₂ he₁ he₂ hover hunder hinter (fun _ => hside) hT
  -- the model smoothing moved onto the cores
  obtain ⟨L', hL', hint', hcls⟩ := exists_move hφ.2.1 hφ.1 hφ.bijective_mfderiv h₁ hL₁
    (contDiff_displacement ε κ) isCompact_displacementBox displacementBox_subset
    (fun q hq => displacement_of_notMem hq)
    (fun q hq u hu => moved_mem_modelBox hε hε12 hκ hq hu) (fun u hu => injOn_moved hε hε12 hκ hu)
    (fun q hq u hu => injective_moved_deriv hε hε12 hκ hq.1 hu)
    (fun q hq => fderiv_displacement_vertical hε hε12 hκ hq.1)
  rw [image_displacement hε hε12 hκ, ← hC] at hL'
  have hΨbox : crossChart ε '' standardBall ⊆ modelBox := by
    rintro _ ⟨P, hP, rfl⟩
    exact crossChart_mem_modelBox hε hε12 hP
  have hψimg : ∀ S, ψ '' S = φ '' (crossChart ε '' S) := fun S => image_comp φ (crossChart ε) S
  -- the cores
  set moved := (crossingModel ∩ modelBox) \ crossChart ε '' standardBall ∪
    crossChart ε '' (C ∩ standardBall) with hmoved
  have hmbox : moved ⊆ modelBox := union_subset (fun q hq => hq.1.2)
    ((image_mono inter_subset_right).trans hΨbox)
  have himg' : L'.image = Bundle.TotalSpace.proj '' K ∪ φ '' moved := by
    rw [image_eq_of_agreesWith hL', inter_eq_left.2 hmbox]
  have himg : {x | ∃ i s, b' i (s, 0) = x} = L'.image := by
    ext x
    simp only [mem_ofPred_eq, hcore, himg']
    have hx : (∃ i s, b i (s, 0) = x) ↔ x ∈ L.image := Set.ext_iff.1 hcores x
    rw [hx, image_eq_of_agreesWith hL, hψimg, hψimg, hmoved, image_union, image_sdiff hφ.1.injective]
    constructor
    · rintro (⟨hK | hc, hn⟩ | hc)
      · exact Or.inl hK
      · exact Or.inr (Or.inl ⟨hc, hn⟩)
      · exact Or.inr (Or.inr hc)
    · rintro (hK | ⟨hc, hn⟩ | hc)
      · exact Or.inl ⟨Or.inl hK, fun hn => hL.1.notMem_of_mem_left hK (image_mono hΨbox hn)⟩
      · exact Or.inl ⟨Or.inr hc, hn⟩
      · exact Or.inr hc
  -- the framings at points of `L`
  have hsame : ∀ j t, (L'.band j t).proj ∈ L.image → L'.band j t ∈ L.support := by
    intro j t hm
    have hb₀ : L'.band j t ∈ L'.support := mem_iUnion.2 ⟨j, t, rfl⟩
    rw [hL'.2] at hb₀
    rw [hL.2]
    rcases hb₀ with hK | ⟨q, ⟨-, hq⟩, hqe⟩
    · exact Or.inl hK
    · refine Or.inr ⟨q, ⟨?_, hq⟩, hqe⟩
      have hm' : φ q ∈ L.image := by
        rw [← hqe] at hm
        exact hm
      rw [image_eq_of_agreesWith hL] at hm'
      rcases hm' with hK | ⟨p, hp, hpq⟩
      · exact absurd ⟨q, hq, rfl⟩ (hL.1.notMem_of_mem_left hK)
      · exact hφ.1.injective hpq ▸ hp.1
  have htrans : ∀ i s j t, b' i (s, 0) = (L'.band j t).proj → LinearIndependent ℝ
      ![coreVel (I := I) b' i s, framingVec L' j t, coreWidth (I := I) b' i s] := by
    intro i s j t hst
    rcases hlocal i s with ⟨i₀, a, w, e, hw, he, hev⟩ | ⟨d, d', θ, e, hdd, he, hθ, hθ', hmem, hev⟩
    · -- an old band
      have hpt : b' i (s, 0) = b i₀ (a + w * s, 0) := by simpa using hev.self_of_nhds
      have hinL : (L'.band j t).proj ∈ L.image := hcores ▸ ⟨i₀, a + w * s, by rw [← hpt, hst]⟩
      obtain ⟨j₀, t₀, hjt⟩ := mem_iUnion.1 (hsame j t hinL)
      have hli₀ := hli i₀ (a + w * s) j₀ t₀ (by rw [← hpt, hst, hjt])
      have hfr : framingVec L j₀ t₀ = framingVec L' j t := by rw [framingVec, framingVec, hjt]
      let A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
        (w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hQ : HasFDerivAt (fun q : ℝ × ℝ => (a + w * q.1, e * q.2)) A (s, 0) :=
        (((hasFDerivAt_fst (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))).const_mul w).const_add a).prodMk
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))).const_mul e)
      have hm := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b i₀)
        ((fun q : ℝ × ℝ => (a + w * q.1, e * q.2)) (s, 0)) from
          (hb.1 i₀).mdifferentiableAt (by simp)).hasMFDerivAt.comp
        (f := fun q : ℝ × ℝ => (a + w * q.1, e * q.2)) ((s, 0) : ℝ × ℝ) hQ.hasMFDerivAt
          ).congr_of_eventuallyEq hev
      have hz := hm.mfderiv
      let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i₀) (a + w * s, 0)
      have hD : (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i₀) (a + w * s, e * 0) : ℝ × ℝ →L[ℝ] E) = D := by
        rw [mul_zero]
      have hvel : coreVel (I := I) b' i s = w • coreVel (I := I) b i₀ (a + w * s) := by
        refine (DFunLike.congr_fun hz ((1 : ℝ), (0 : ℝ))).trans
          ((DFunLike.congr_fun hD (A (1, 0))).trans ?_)
        show D (A (1, 0)) = w • D (1, 0)
        rw [← map_smul]
        simp [A]
      have hwid : coreWidth (I := I) b' i s = e • coreWidth (I := I) b i₀ (a + w * s) := by
        refine (DFunLike.congr_fun hz ((0 : ℝ), (1 : ℝ))).trans
          ((DFunLike.congr_fun hD (A (0, 1))).trans ?_)
        show D (A (0, 1)) = e • D (0, 1)
        rw [← map_smul]
        simp [A]
      rw [hvel, hwid, ← hfr, Fintype.linearIndependent_iff]
      intro g hg
      have := Fintype.linearIndependent_iff.1 hli₀ ![g 0 * w, g 1, g 2 * e] (by
        simpa [Fin.sum_univ_three, smul_smul] using hg)
      have h0 := this 0
      have h1 := this 1
      have h2 := this 2
      have he0 : e ≠ 0 := by rintro rfl; simp at he
      simp [hw, he0] at h0 h1 h2
      intro k
      fin_cases k <;> assumption
    · -- a band of the smoothing
      set σ := KauffmanSphere.smoothingStrip (KauffmanSphere.axis d) (KauffmanSphere.axis d')
      have hpball := KauffmanSphere.crossBox_subset_standardBall hmem
      set p := σ (θ s, 0) with hp
      have hpt : b' i (s, 0) = ψ p := by simpa using hev.self_of_nhds
      have hband : L'.band j t = tangentMap (𝓡 3) I φ ⟨crossChart ε p, vertical⟩ := by
        have hb₀ : L'.band j t ∈ L'.support := mem_iUnion.2 ⟨j, t, rfl⟩
        rw [hL'.2] at hb₀
        have hx : φ (crossChart ε p) = (L'.band j t).proj := hpt.symm.trans hst
        rcases hb₀ with hK | ⟨q, -, hqe⟩
        · exact absurd ⟨crossChart ε p, hΨbox ⟨p, hpball, rfl⟩, hx⟩
            (hL'.1.notMem_of_mem_left ⟨_, hK, rfl⟩)
        · rw [← hqe] at hx ⊢
          rw [hφ.1.injective hx]
      let S : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := fderiv ℝ σ (θ s, 0)
      let A : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
        (deriv θ s • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ)
      have hQ : HasFDerivAt (fun q : ℝ × ℝ => (θ q.1, e * q.2)) A (s, 0) :=
        (((hθ.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt ((s, 0) : ℝ × ℝ)
          hasFDerivAt_fst)).prodMk
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, 0) : ℝ × ℝ))).const_mul e)
      have hσ0 : HasFDerivAt σ S (θ s, e * 0) := by
        rw [mul_zero]
        exact ((KauffmanSphere.contDiff_smoothingStrip (KauffmanSphere.axis d)
          (KauffmanSphere.axis d')).differentiable (by simp) (θ s, 0)).hasFDerivAt
      have hσd : HasFDerivAt (fun q : ℝ × ℝ => σ (θ q.1, e * q.2)) (S.comp A) (s, 0) :=
        HasFDerivAt.comp (g := σ) (f := fun q : ℝ × ℝ => (θ q.1, e * q.2)) ((s, 0) : ℝ × ℝ) hσ0 hQ
      have hm := ((show MDifferentiableAt (𝓡 3) I ψ ((fun q : ℝ × ℝ => σ (θ q.1, e * q.2)) (s, 0))
        from hball.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp
        (f := fun q : ℝ × ℝ => σ (θ q.1, e * q.2)) ((s, 0) : ℝ × ℝ) hσd.hasMFDerivAt
          ).congr_of_eventuallyEq hev
      have hz := hm.mfderiv
      let Dψ : EuclideanSpace ℝ (Fin 3) →L[ℝ] E := mfderiv (𝓡 3) I ψ p
      have hD : (mfderiv (𝓡 3) I ψ (σ (θ s, e * 0)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] E) = Dψ := by
        rw [mul_zero]
      let c := (crossScale ε (p 0) (p 1))⁻¹
      have hfr : framingVec L' j t = Dψ (c • vertical) := by
        have hcomp : Dψ = (mfderiv (𝓡 3) I φ (crossChart ε p)).comp (fderiv ℝ (crossChart ε) p) := by
          show mfderiv (𝓡 3) I (φ ∘ crossChart ε) p = _
          rw [mfderiv_comp p (hφ.2.1.mdifferentiableAt (by simp))
            ((contDiff_crossChart ε).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
          rfl
        rw [framingVec, hband, hcomp]
        show _ = mfderiv (𝓡 3) I φ (crossChart ε p) (fderiv ℝ (crossChart ε) p (c • vertical))
        rw [map_smul, fderiv_crossChart_vertical, smul_smul,
          inv_mul_cancel₀ (crossScale_pos _ _ _).ne', one_smul]
        rfl
      have hvel : coreVel (I := I) b' i s = Dψ (S (deriv θ s, 0)) := by
        refine (DFunLike.congr_fun hz ((1 : ℝ), (0 : ℝ))).trans
          ((DFunLike.congr_fun hD (S (A (1, 0)))).trans ?_)
        simp [A]
        rfl
      have hwid : coreWidth (I := I) b' i s = Dψ (S (0, e)) := by
        refine (DFunLike.congr_fun hz ((0 : ℝ), (1 : ℝ))).trans
          ((DFunLike.congr_fun hD (S (A (0, 1)))).trans ?_)
        simp [A]
        rfl
      have hS2 : ∀ v, S v 2 = 0 := fun v => by
        have h1 := ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
          ).hasFDerivAt.comp ((θ s, 0) : ℝ × ℝ) (((KauffmanSphere.contDiff_smoothingStrip
            (KauffmanSphere.axis d) (KauffmanSphere.axis d')).differentiable (by simp)
              (θ s, 0)).hasFDerivAt)
        have h2 : HasFDerivAt (fun q : ℝ × ℝ => σ q 2) (0 : ℝ × ℝ →L[ℝ] ℝ) (θ s, 0) := by
          simp only [σ, KauffmanSphere.smoothingStrip_apply_two]
          exact hasFDerivAt_const _ _
        exact DFunLike.congr_fun (h1.unique h2) v
      rw [hvel, hwid, hfr, Fintype.linearIndependent_iff]
      intro g hg
      have hg' : g 0 • S (deriv θ s, 0) + g 1 • (c • vertical) + g 2 • S (0, e) = 0 := by
        have hinj : Injective Dψ := hder p
        refine hinj ?_
        rw [map_zero, ← hg]
        simp [Fin.sum_univ_three]
      have h1 : g 1 = 0 := by
        have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) hg'
        simpa [hS2, Canon.Skein.vertical, c, (crossScale_pos ε (p 0) (p 1)).ne'] using this
      have h02 : ((g 0 * deriv θ s, g 2 * e) : ℝ × ℝ) = 0 := by
        refine KauffmanSphere.injective_fderiv_smoothingStrip hdd (T := θ s) (t := 0) (by simp) ?_
        rw [map_zero]
        show S _ = 0
        rw [← hg', h1, zero_smul, add_zero, ← map_smul, ← map_smul, ← map_add]
        simp
      obtain ⟨h0, h2⟩ := Prod.mk_eq_zero.1 h02
      have he0 : e ≠ 0 := by rintro rfl; simp at he
      intro k
      fin_cases k
      · exact (mul_eq_zero.1 h0).resolve_right hθ'
      · exact h1
      · exact (mul_eq_zero.1 h2).resolve_right he0
  refine ⟨⟨bandSet b', n, b', hb', rfl⟩, ?_, ?_, ?_⟩
  · rw [hcls, linkClass_eq_germClass_of_image_transverse hint' hb'.isBandGerm himg htrans]
    exact germClass_eq_of_isBandFamily hb' _ rfl
  · show bandSet b' ∩ _ = _
    rw [hset, union_inter_distrib_right, sdiff_inter_self, empty_union,
      inter_eq_left.2 (image_mono inter_subset_right)]
  · show _ = bandSet b' \ _
    rw [hset, union_sdiff_distrib, sdiff_sdiff, union_self,
      sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]

/-- **Kauffman triples thicken to skein triples.** -/
theorem exists_isSkeinTriple_of_isKauffmanTriple [SecondCountableTopology M]
    (o : Manifold.Orientation I M) {L LA LB : Canon.FramedLink I M} (hL : IsInterior L)
    (hA : IsInterior LA) (hB : IsInterior LB)
    (h : Canon.Skein.IsKauffmanTriple o.toOther L LA LB) :
    ∃ P P₀ P₁ : FramedLink I M, linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) P ∧
      linkClass LA = Quotient.mk (FramedLink.isotopySetoid I M) P₀ ∧
      linkClass LB = Quotient.mk (FramedLink.isotopySetoid I M) P₁ ∧
      IsSkeinTriple o P P₀ P₁ := by
  obtain ⟨φ, K, hφ, hX, hAA, hAB⟩ := h
  obtain ⟨ε, b, i₁, i₂, t₁, c₁, e₁, t₂, c₂, e₂, hε, hε12, hball, hb, hc₁, hc₂, he₁, he₂, hside,
    hover, hunder, hinter, hcores, hli, hcls⟩ := exists_crossing_bands o hφ hL hX
  rw [smoothingModelA_eq] at hAA
  rw [smoothingModelB_eq] at hAB
  obtain ⟨P₀, e0, h0, h0'⟩ := exists_bands_linkClass_eq o hφ hX hA (.inl rfl) hAA hε hε12 hb hball
    hc₁ hc₂ he₁ he₂ hside hover hunder hinter hcores hli (.inl ⟨rfl, rfl⟩) zeroArcs_eq
  obtain ⟨P₁, e1, h1, h1'⟩ := exists_bands_linkClass_eq o hφ hX hB (.inr rfl) hAB hε hε12 hb hball
    hc₁ hc₂ he₁ he₂ hside hover hunder hinter hcores hli (.inr ⟨rfl, rfl⟩) inftyArcs_eq
  refine ⟨⟨bandSet b, _, b, hb, rfl⟩, P₀, P₁,
    hcls.trans (germClass_eq_of_isBandFamily hb _ rfl), e0, e1, φ ∘ crossChart ε, hball,
    ⟨_, b, hb, rfl, ⟨i₁, t₁, c₁, e₁, hc₁, he₁, hover⟩, ⟨i₂, t₂, c₂, e₂, hc₂, he₂, hunder⟩⟩,
    hinter, h0, h1, h0', h1'⟩

end Skein.OtherBridge
