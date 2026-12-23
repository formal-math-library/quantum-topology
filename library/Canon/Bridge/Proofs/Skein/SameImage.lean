/-
Links and germs with the same core image.
-/
import Canon.Bridge.Proofs.Skein.Thicken
import Canon.Bridge.Proofs.Skein.AlongCurves
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport

/-!
# Comparing by core images

The class of a link is that of any germ over the same set of core points, with any numbering and
any parameters, whose width is nowhere antipodal to the framing modulo the velocity, up to one
sign on each band.  Both are compared with the thin bands swept out by one field given as a
function of the point, whose band sets depend on the core image alone.

## Main results

* `Skein.OtherBridge.linkClass_eq_germClass_of_image`
* `Skein.OtherBridge.linkClass_eq_germClass_of_image_transverse`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The velocity of a curve, pushed by a smooth map into a normed space, is the derivative of the
image curve. -/
theorem hasDerivAt_comp_curve {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {j : M → V}
    (hj : ContMDiff I 𝓘(ℝ, V) ∞ j) {γ : ℝ → M} (hγ : ContMDiff 𝓘(ℝ) I ∞ γ) (t : ℝ) :
    HasDerivAt (fun r => j (γ r)) (mfderiv I 𝓘(ℝ, V) j (γ t) (Canon.curveVelocity I γ t) : V) t := by
  let J : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) j (γ t)
  let D : ℝ →L[ℝ] E := mfderiv 𝓘(ℝ) I γ t
  have hm : HasFDerivAt (j ∘ γ) (J.comp D) t :=
    ((hj.mdifferentiableAt (x := γ t) (by simp)).hasMFDerivAt.comp t
      (hγ.mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  exact hm.hasDerivAt

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Bands swept out over several families of closed curves by one field of the normed space, with
one squash of the width. -/
theorem exists_bands_along_field {k : ℕ} {cc : Fin k → ℝ → M}
    (hcc : ∀ i, ContMDiff 𝓘(ℝ) I ∞ (cc i)) (hper : ∀ i, Periodic (cc i) 1) {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {j : M → V} {π : V → M} {W : Set V} {U : Set M}
    (hj : ContMDiff I 𝓘(ℝ, V) ∞ j) (hU : IsOpen U) (hW : IsOpen W)
    (hπ : ContMDiffOn 𝓘(ℝ, V) I ∞ π W) (hjW : j '' U ⊆ W) (hπj : ∀ x ∈ U, π (j x) = x)
    (hccU : ∀ i s, cc i s ∈ U) {G : V → V} (hG : ContDiff ℝ ∞ G) :
    ∃ (δ : ℝ) (B : Fin k → ℝ × ℝ → M),
      (∀ i s a, B i (s, a) = π (j (cc i s) + squash δ a • G (j (cc i s)))) ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (B i)) ∧
      (∀ i s a, B i (s + 1, a) = B i (s, a)) ∧ (∀ i s, B i (s, 0) = cc i s) ∧
      ∀ i s (w : E), (mfderiv I 𝓘(ℝ, V) j (cc i s) w : V) = G (j (cc i s)) →
        coreVel (I := I) B i s = (Canon.curveVelocity I (cc i) s : E) ∧
        coreWidth (I := I) B i s = w := by
  have hjc : ∀ i, ContDiff ℝ ∞ fun s => j (cc i s) := fun i => (hj.comp (hcc i)).contDiff
  obtain ⟨δ, hδ, Φ, hΦ, -, -, hΦ1, hΦper, hΦcore, hΦd⟩ := exists_retracted_family hj hU hW hπ hjW
    hπj (fun i (p : ℝ × ℝ × ℝ) => j (cc i p.2.1) + p.2.2 • G (j (cc i p.2.1)))
    (fun i => ((hjc i).comp (contDiff_fst.comp contDiff_snd)).add
      ((contDiff_snd.comp contDiff_snd).smul
        (hG.comp ((hjc i).comp (contDiff_fst.comp contDiff_snd)))))
    (fun i _ _ s a => by simp only [hper i s]) (fun _ i s => cc i s)
    (fun i _ _ s => ⟨hccU i s, by simp⟩)
  refine ⟨δ, Φ 0, fun i s a => hΦ 0 i s a, hΦ1 0, hΦper 0, hΦcore 0, fun i s w hw => ?_⟩
  let vel : E := Canon.curveVelocity I (cc i) s
  let J : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) j (cc i s)
  let A : ℝ × ℝ →L[ℝ] E := (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight vel +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight w
  have hd : DifferentiableAt ℝ (fun q : ℝ × ℝ => G (j (cc i q.1))) (s, 0) :=
    ((hG.comp ((hjc i).comp contDiff_fst)).differentiable (by simp)).differentiableAt
  have hfd : HasFDerivAt (fun q : ℝ × ℝ => j (cc i q.1) + q.2 • G (j (cc i q.1))) (J.comp A)
      (s, 0) := by
    refine (((hasDerivAt_comp_curve hj (hcc i) s).hasFDerivAt.comp ((s, 0) : ℝ × ℝ)
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (s, (0 : ℝ))))).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (s, (0 : ℝ)))).smul hd.hasFDerivAt)).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨x, y⟩
    show x • J vel + ((0 : ℝ) • fderiv ℝ (fun q : ℝ × ℝ => G (j (cc i q.1))) (s, 0) (x, y) +
      y • G (j (cc i s))) = J (x • vel + y • w)
    rw [map_add, map_smul, map_smul, zero_smul, zero_add, ← hw]
    rfl
  have hA := hΦd 0 i s A (J.comp A) (fun _ => rfl) hfd
  refine ⟨(hA ((1 : ℝ), (0 : ℝ))).trans ?_, (hA ((0 : ℝ), (1 : ℝ))).trans ?_⟩
  · show (1 : ℝ) • vel + (0 : ℝ) • w = vel
    simp
  · show (0 : ℝ) • vel + (1 : ℝ) • w = w
    simp

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The germ with each band turned over by a sign. -/
def flipGerm {n : ℕ} (ε : Fin n → ℝ) (b : Fin n → ℝ × ℝ → M) (i : Fin n) (q : ℝ × ℝ) : M :=
  b i (q.1, ε i * q.2)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The differential of a germ turned over. -/
theorem mfderiv_flipGerm {n : ℕ} (ε : Fin n → ℝ) {b : Fin n → ℝ × ℝ → M} (i : Fin n)
    (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)) (s : ℝ) (z : ℝ × ℝ) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) I (flipGerm ε b i) (s, 0) z =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (z.1, ε i * z.2) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε i • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have h0 : L (s, 0) = (s, 0) := by simp [L]
  have h := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b i) (L (s, 0)) from
    hb.mdifferentiableAt (by simp)).hasMFDerivAt.comp ((s, 0) : ℝ × ℝ)
      L.hasFDerivAt.hasMFDerivAt).mfderiv
  refine (DFunLike.congr_fun h z).trans ?_
  show mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (L (s, 0)) (z.1, ε i * z.2) = _
  rw [h0]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- A germ turned over is a germ with the same thin band sets, velocities, and signed widths. -/
theorem flipGerm_spec {n : ℕ} {ε : Fin n → ℝ} (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b) :
    IsBandGerm I (flipGerm ε b) ∧
      (∀ w, bandSet (thinBand w (flipGerm ε b)) = bandSet (thinBand w b)) ∧
      (∀ i s, flipGerm ε b i (s, 0) = b i (s, 0)) ∧
      (∀ i s, coreVel (I := I) (flipGerm ε b) i s = coreVel (I := I) b i s) ∧
      ∀ i s, coreWidth (I := I) (flipGerm ε b) i s = ε i • coreWidth (I := I) b i s := by
  have hne : ∀ i, ε i ≠ 0 := fun i => by rcases hε i with h | h <;> simp [h]
  have hsq : ∀ i, ε i * ε i = 1 := fun i => by rcases hε i with h | h <;> simp [h]
  have h0 : ∀ i s, flipGerm ε b i (s, 0) = b i (s, 0) := fun i s => by simp [flipGerm]
  refine ⟨⟨fun i => (hb.1 i).comp (ContDiff.contMDiff (by fun_prop)), fun i s t => hb.2.1 i s _,
    fun i s z z' h => ?_, fun i j s s' h => hb.2.2.2.1 i j s s' (by rwa [h0, h0] at h),
    fun i s => by rw [h0]; exact hb.2.2.2.2 i s⟩, fun w => ?_, h0, fun i s => ?_, fun i s => ?_⟩
  · have h' := hb.2.2.1 i s ((mfderiv_flipGerm ε i (hb.1 i) s z).symm.trans
      (h.trans (mfderiv_flipGerm ε i (hb.1 i) s z')))
    have e1 := congrArg (Prod.fst : ℝ × ℝ → ℝ) h'
    have e2 := congrArg (Prod.snd : ℝ × ℝ → ℝ) h'
    exact Prod.ext e1 (mul_left_cancel₀ (hne i) e2)
  · ext x
    simp only [bandSet, mem_ofPred_eq, thinBand_apply, flipGerm]
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      refine ⟨i, s, ε i * t, ?_, by ring_nf⟩
      rcases hε i with h | h <;> simp [h, ht]
    · rintro ⟨i, s, t, ht, rfl⟩
      refine ⟨i, s, ε i * t, ?_, ?_⟩
      · rcases hε i with h | h <;> simp [h, ht]
      · rw [show ε i * (w * (ε i * t)) = ε i * ε i * (w * t) by ring, hsq, one_mul]
  · refine (mfderiv_flipGerm ε i (hb.1 i) s ((1 : ℝ), (0 : ℝ))).trans ?_
    simp only [mul_zero]
    rfl
  · refine (mfderiv_flipGerm ε i (hb.1 i) s ((0 : ℝ), (1 : ℝ))).trans ?_
    let D : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0)
    show D (0, ε i * 1) = ε i • D (0, 1)
    rw [← map_smul]
    simp

/-- **Comparison by core images.** -/
theorem linkClass_eq_germClass_of_image {L : Canon.FramedLink I M} (hL : IsInterior L)
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b)
    (himg : {x | ∃ i s, b i (s, 0) = x} = L.image)
    (h : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ s j t, b i (s, 0) = (L.band j t).proj →
      ∀ u ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
        ![coreVel (I := I) b i s,
          (1 - u) • framingVec L j t + u • (ε • coreWidth (I := I) b i s)]) :
    linkClass L = germClass b := by
  choose ε hε h using h
  obtain ⟨hb', hbset, hb0, hbvel, hbw⟩ := flipGerm_spec hε hb
  rw [← germClass_eq_of_bandSet hb' hb fun w _ => hbset w]
  obtain ⟨bL, hbL⟩ := exists_isGermOf hL
  rw [linkClass_eq_germClass hbL]
  rcases Nat.eq_zero_or_pos L.numComponents with h0 | hpos
  · have hn : n = 0 := by
      by_contra hn
      have : b ⟨0, Nat.pos_of_ne_zero hn⟩ (0, 0) ∈ L.image :=
        himg ▸ ⟨⟨0, Nat.pos_of_ne_zero hn⟩, 0, rfl⟩
      obtain ⟨i, -⟩ := Canon.FramedLink.mem_image.1 this
      exact (Fin.cast h0 i).elim0
    refine germClass_eq_of_bandSet hbL.1 hb' fun w _ => ?_
    ext x
    exact ⟨fun ⟨i, _⟩ => (Fin.cast h0 i).elim0, fun ⟨i, _⟩ => (Fin.cast hn i).elim0⟩
  have : Nonempty M := ⟨(L.band ⟨0, hpos⟩ 0).proj⟩
  obtain ⟨N, j, π, W, U, hj, hU, hKU, hW, hjW, hjinj, hjimm, hπ, hπj⟩ :=
    exists_embedding_retraction (isCompact_cores hbL.1) (fun y hy => by
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hy
      exact hbL.1.2.2.2.2 i s)
  have hγU : ∀ i t, L.curve i t ∈ U := fun i t =>
    hKU (mem_iUnion.2 ⟨i, t, hbL.core i t⟩)
  have hγ := fun i => L.contMDiff_curve i
  -- the field
  have hjγ : ∀ i, ContDiff ℝ ∞ fun t => j (L.curve i t) := fun i => (hj.comp (hγ i)).contDiff
  let f : Fin L.numComponents → ℝ → Fin N → E × ℝ := fun i t =>
    (tangentMap I 𝓘(ℝ, Fin N → E × ℝ) j (L.band i t)).2
  obtain ⟨G, hG, hGf⟩ := exists_contDiff_along (c := fun i t => j (L.curve i t)) (f := f) hjγ
    (fun i t => congrArg j (L.periodic_curve i t))
    (fun i k s t hst => L.isFramedLinkBand.injective i k s t (hjinj (hγU i s) (hγU k t) hst))
    (fun i t h => L.curveVelocity_ne_zero i t (hjimm _ (hγU i t) (by
      rw [map_zero]
      exact ((hasDerivAt_comp_curve hj (hγ i) t).deriv.symm.trans h))))
    (fun i => ((contMDiff_snd_tangentBundle_modelSpace (Fin N → E × ℝ)
      𝓘(ℝ, Fin N → E × ℝ)).comp ((hj.contMDiff_tangentMap (by simp)).comp
        (L.isFramedLinkBand.smooth i))).contDiff)
    (fun i t => congrArg (fun p : TangentBundle I M =>
      ((tangentMap I 𝓘(ℝ, Fin N → E × ℝ) j p).2 : Fin N → E × ℝ))
      (L.isFramedLinkBand.periodic i t))
  -- one family of bands over both systems of cores
  let cb : Fin n → ℝ → M := fun i s => b i (s, 0)
  have hcb : ∀ i, ContMDiff 𝓘(ℝ) I ∞ (cb i) := fun i =>
    (hb.1 i).comp (ContDiff.contMDiff (by fun_prop))
  have hon : ∀ i s, ∃ k t, L.curve k t = b i (s, 0) := fun i s => by
    have : b i (s, 0) ∈ L.image := himg ▸ ⟨i, s, rfl⟩
    exact Canon.FramedLink.mem_image.1 this
  obtain ⟨δ, B, hB, hBsm, hBper, hBcore, hBd⟩ := exists_bands_along_field
    (cc := Fin.append L.curve cb)
    (fun k => by induction k using Fin.addCases with
      | left k => simpa using hγ k
      | right k => simpa using hcb k)
    (fun k => by induction k using Fin.addCases with
      | left k => simpa using L.periodic_curve k
      | right k =>
        simp only [Fin.append_right]
        exact fun s => hb.2.1 k s 0)
    hj hU hW hπ hjW hπj
    (fun k s => by induction k using Fin.addCases with
      | left k => simpa using hγU k s
      | right k =>
        obtain ⟨a, t, hat⟩ := hon k s
        simpa [cb, ← hat] using hγU a t)
    hG
  let B₁ : Fin L.numComponents → ℝ × ℝ → M := fun i => B (Fin.castAdd n i)
  let B₂ : Fin n → ℝ × ℝ → M := fun i => B (Fin.natAdd _ i)
  have hd₁ : ∀ i t, coreVel (I := I) B₁ i t = (Canon.curveVelocity I (L.curve i) t : E) ∧
      coreWidth (I := I) B₁ i t = framingVec L i t := fun i t => by
    have := hBd (Fin.castAdd n i) t (framingVec L i t)
    rw [Fin.append_left] at this
    exact this (hGf i t).symm
  have hd₂ : ∀ i s k t, L.curve k t = b i (s, 0) →
      coreVel (I := I) B₂ i s = coreVel (I := I) b i s ∧
      coreWidth (I := I) B₂ i s = framingVec L k t := fun i s k t hkt => by
    have := hBd (Fin.natAdd _ i) s (framingVec L k t)
    rw [Fin.append_right] at this
    rw [coreVel_eq_curveVelocity i (hb.1 i) s]
    refine this ?_
    rw [show cb i s = L.curve k t from hkt.symm]
    exact (hGf k t).symm
  have hc₁ : ∀ i t, B₁ i (t, 0) = L.curve i t := fun i t =>
    (hBcore _ t).trans (by rw [Fin.append_left])
  have hc₂ : ∀ i s, B₂ i (s, 0) = b i (s, 0) := fun i s =>
    (hBcore _ s).trans (by rw [Fin.append_right])
  have hB₁ : IsBandGerm I B₁ := isBandGerm_of_linearIndependent (fun i => hBsm _)
    (fun i => hBper _)
    (fun i t => by
      rw [(hd₁ i t).1, (hd₁ i t).2]
      exact L.isFramedLinkBand.independent i t)
    (fun i k s t hst => L.isFramedLinkBand.injective i k s t (by rwa [hc₁, hc₁] at hst))
    (fun i t => by
      rw [hc₁]
      exact hL _ (L.proj_band_mem_image i t))
  have hB₂ : IsBandGerm I B₂ := isBandGerm_of_linearIndependent (fun i => hBsm _)
    (fun i => hBper _)
    (fun i s => by
      obtain ⟨k, t, hkt⟩ := hon i s
      rw [(hd₂ i s k t hkt).1, (hd₂ i s k t hkt).2]
      simpa using h i s k t hkt.symm 0 (left_mem_Icc.2 zero_le_one))
    (fun i k s t hst => hb.2.2.2.1 i k s t (by rwa [hc₂, hc₂] at hst))
    (fun i s => by
      rw [hc₂]
      exact hb.2.2.2.2 i s)
  calc germClass bL = germClass B₁ :=
        germClass_eq_of_core_eq hbL.1 hB₁ (fun i t => (hbL.core i t).trans (hc₁ i t).symm)
          fun i t => (hbL.width i t).trans (hd₁ i t).2.symm
    _ = germClass B₂ := by
        refine germClass_eq_of_bandSet hB₁ hB₂ fun w _ => ?_
        ext x
        simp only [bandSet, mem_ofPred_eq, thinBand_apply]
        constructor
        · rintro ⟨i, s, t, ht, rfl⟩
          have : L.curve i s ∈ L.image := L.proj_band_mem_image i s
          obtain ⟨k, r, hkr⟩ : ∃ k r, b k (r, 0) = L.curve i s := by
            rw [← himg] at this
            exact this
          refine ⟨k, r, t, ht, ?_⟩
          show B _ (r, w * t) = B _ (s, w * t)
          rw [hB, hB, Fin.append_left, Fin.append_right]
          simp only [cb, hkr]
        · rintro ⟨i, s, t, ht, rfl⟩
          obtain ⟨k, r, hkr⟩ := hon i s
          refine ⟨k, r, t, ht, ?_⟩
          show B _ (r, w * t) = B _ (s, w * t)
          rw [hB, hB, Fin.append_left, Fin.append_right]
          simp only [cb, hkr]
    _ = germClass (flipGerm ε b) := by
        refine germClass_eq_of_interpolation hB₂ hb'
          (fun i s => (hc₂ i s).trans (hb0 i s).symm) fun i s u hu => ?_
        obtain ⟨k, t, hkt⟩ := hon i s
        rw [(hd₂ i s k t hkt).1, (hd₂ i s k t hkt).2, hbw]
        exact h i s k t hkt.symm u hu

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- A vector transversal to two independent ones may be reached from the second linearly. -/
theorem linearIndependent_interpolation {a v w : E} (h : LinearIndependent ℝ ![a, v, w]) (u : ℝ) :
    LinearIndependent ℝ ![a, (1 - u) • v + u • w] := by
  rw [LinearIndependent.pair_iff]
  intro x y hxy
  rw [Fintype.linearIndependent_iff] at h
  have hsum := h ![x, y * (1 - u), y * u] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← hxy]
    module)
  have hx := hsum 0
  have hy1 := hsum 1
  have hy2 := hsum 2
  simp at hx hy1 hy2
  refine ⟨hx, ?_⟩
  rcases hy2 with h | h
  · exact h
  · rcases hy1 with h' | h'
    · exact h'
    · rw [h] at h'
      norm_num at h'

/-- **Comparison by core images for a transversal width**, as for a quarter turn of the
framing. -/
theorem linkClass_eq_germClass_of_image_transverse {L : Canon.FramedLink I M} (hL : IsInterior L)
    {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandGerm I b)
    (himg : {x | ∃ i s, b i (s, 0) = x} = L.image)
    (h : ∀ i s j t, b i (s, 0) = (L.band j t).proj → LinearIndependent ℝ
        ![coreVel (I := I) b i s, framingVec L j t, coreWidth (I := I) b i s]) :
    linkClass L = germClass b :=
  linkClass_eq_germClass_of_image hL hb himg fun i => ⟨1, .inl rfl, fun s j t hst u _ => by
    rw [one_smul]
    exact linearIndependent_interpolation (h i s j t hst) u⟩

end Skein.OtherBridge
