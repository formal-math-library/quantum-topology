/-
The framed link given by the cores and widths of a germ of bands.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Skein.LinkImage
import Canon.Lemmas.Skein.CableInvariance
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.PositiveNormal

/-!
# Links along germs of bands

A germ of bands gives a framed link by its cores and widths.  Its isotopy class is unchanged
along smooth families of germs and, in an oriented three-manifold, depends only on the set swept
out by a family of bands: turning the bands over is undone by passing through a second normal
field, and two parametrisations of a band have common circles of constant height, across which
both widths point to the same side.

## Main definitions and results

* `Skein.OtherBridge.bandLink`: the link, with `Skein.OtherBridge.isGermOf_bandLink`.
* `Skein.OtherBridge.isIsotopic_bandLink_of_family`: invariance along families of germs.
* `Skein.OtherBridge.isIsotopic_bandLink_of_bandSet`: dependence on the swept out set alone.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

/-- The framed link with the cores of a germ as curves and its widths as framing. -/
def bandLink (hb : IsBandGerm I b) : Canon.FramedLink I M :=
  ⟨n, fun i t => tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩,
    (exists_isGermOf_of_isBandGerm hb).1⟩

/-- A germ is a germ along its link. -/
theorem isGermOf_bandLink (hb : IsBandGerm I b) : IsGermOf (bandLink hb) b :=
  (exists_isGermOf_of_isBandGerm hb).2

/-- **Invariance along a family of germs.** -/
theorem isIsotopic_bandLink_of_family {Φ : ℝ → Fin n → ℝ × ℝ → M}
    (hΦ : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => Φ p.1 i p.2)
    (hgerm : ∀ u ∈ Icc (0 : ℝ) 1, IsBandGerm I (Φ u)) :
    (bandLink (hgerm 0 (left_mem_Icc.2 zero_le_one))).IsIsotopic
      (bandLink (hgerm 1 (right_mem_Icc.2 zero_le_one))) := by
  have hT : ∀ u, Real.smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  let K : Fin n → ℝ × ℝ → TangentBundle I M := fun i p =>
    tangentMap 𝓘(ℝ, ℝ × ℝ) I (Φ (Real.smoothTransition p.1) i) ⟨(p.2, 0), ((0 : ℝ), (1 : ℝ))⟩
  have hK : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞ (K i) := by
    intro i
    let Ψ : ℝ × ℝ × ℝ → M := fun p => Φ p.1 i p.2
    let v : ℝ × ℝ × ℝ := (0, 0, 1)
    have hd : ∀ v' (q : ℝ × ℝ), mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I Ψ (v', q) v =
        mfderiv 𝓘(ℝ, ℝ × ℝ) I (Φ v' i) q ((0 : ℝ), (1 : ℝ)) := by
      intro v' q
      have hι : HasFDerivAt (fun z : ℝ × ℝ => (v', z))
          (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) q :=
        (hasFDerivAt_const v' q).prodMk (hasFDerivAt_id q)
      have h := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) I Ψ (v', q) from
        (hΦ i).mdifferentiableAt (by simp)).hasMFDerivAt.comp q hι.hasMFDerivAt).mfderiv
      exact (DFunLike.congr_fun h ((0 : ℝ), (1 : ℝ))).symm
    have hsec : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ).tangent ∞ fun p : ℝ × ℝ =>
        (⟨(Real.smoothTransition p.1, p.2, 0), v⟩ :
          TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) :=
      contMDiff_tangentBundle_mk ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
        (contDiff_snd.prodMk contDiff_const)) contDiff_const
    refine (((hΦ i).contMDiff_tangentMap (by simp)).comp hsec).congr fun p => ?_
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (hd _ _).symm)
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false, K, hK, fun u => ?_, fun i t => ?_, fun i t => ?_⟩
  · exact (exists_isGermOf_of_isBandGerm (hgerm _ (hT u))).1
  · simp only [K, Real.smoothTransition.zero]
    rfl
  · simp only [K, Real.smoothTransition.one]
    rfl

/-- Renumbering does not change the link. -/
theorem isIsotopic_bandLink_comp_equiv (hb : IsBandGerm I b') (e : Fin n ≃ Fin n')
    (hbe : IsBandGerm I fun i => b' (e i)) :
    (bandLink hbe).IsIsotopic (bandLink hb) :=
  .rel _ _ (Canon.FramedLink.IsotopyStep.of_band_eq e (fun _ => false) fun _ _ => rfl)

variable [T2Space M]

omit [T2Space M] in
/-- Scaling the widths by a positive factor does not change the link. -/
theorem isIsotopic_bandLink_thinBand (hb : IsBandGerm I b) {w : ℝ} (hw : 0 < w)
    (hbw : IsBandGerm I (thinBand w b)) : (bandLink hbw).IsIsotopic (bandLink hb) := by
  have key := isIsotopic_bandLink_of_family (I := I)
    (Φ := fun u => thinBand ((1 - Real.smoothTransition u) * w + Real.smoothTransition u) b)
    (fun i => by
      have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => ((p.2.1,
          ((1 - Real.smoothTransition p.1) * w + Real.smoothTransition p.1) * p.2.2) :
            ℝ × ℝ) := by
        have := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
        fun_prop
      refine ((hb.1 i).comp h1.contMDiff).congr fun p => ?_
      simp [thinBand, widthAffine])
    (fun u _ => IsBandGerm.thinBand hb (ne_of_gt (by
      rcases (Real.smoothTransition.nonneg u).eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · nlinarith [Real.smoothTransition.le_one u, hw])))
  simp only [Real.smoothTransition.zero, Real.smoothTransition.one, sub_zero, one_mul, add_zero,
    sub_self, zero_mul, zero_add, thinBand_one] at key
  exact key

variable [FiniteDimensional ℝ E]

omit [IsManifold I ∞ M] [T2Space M] [FiniteDimensional ℝ E] in
/-- Permuting and scaling three independent vectors. -/
theorem linearIndependent_swap_smul {a v w : E} (h : LinearIndependent ℝ ![a, v, w]) {c : ℝ}
    (hc : c ≠ 0) : LinearIndependent ℝ ![a, w, c • v] := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg
  have h' := h ![g 0, g 2 * c, g 1] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hg ⊢
    rw [← hg]
    module)
  intro i
  have h0 := h' 0
  have h1 := h' 1
  have h2 := h' 2
  simp at h0 h1 h2
  fin_cases i
  · exact h0
  · exact h2
  · exact h1.resolve_right hc

/-- **Turning bands over** does not change the link in an oriented three-manifold. -/
theorem isIsotopic_bandLink_flipGerm (o : Canon.ManifoldOrientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandGerm I b) {ε : Fin n → ℝ}
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (hbε : IsBandGerm I (flipGerm ε b)) :
    (bandLink hbε).IsIsotopic (bandLink hb) := by
  set L := bandLink hb with hL
  set Lε := bandLink hbε with hLε
  choose q hq hqper hqproj hqpos using fun i => Canon.Skein.exists_positive_normal hE o
    (L.isFramedLinkBand.smooth i) (L.isFramedLinkBand.periodic i)
    (L.isFramedLinkBand.independent i)
  have htriple : ∀ i t, LinearIndependent ℝ (M := E)
      ![(Canon.curveVelocity I (L.curve i) t : E), framingVec L i t, (show E from (q i t).2)] :=
    fun i t => by
      obtain ⟨f, -, -, hf⟩ := hqpos i t
      refine (Canon.Skein.linearIndependent_triple_iff hE).1 ?_
      by_contra hdep
      exact hf.ne' (f.map_linearDependent _ hdep)
  have hqcurve : ∀ i, (fun t => (q i t).proj) = L.curve i := fun i => funext (hqproj i)
  let Lq : Canon.FramedLink I M := ⟨n, q, hq, hqper, fun i k s t h =>
      L.isFramedLinkBand.injective i k s t ((hqproj i s).symm.trans (h.trans (hqproj k t))),
      fun i t => by
    have h1 : (Canon.curveVelocity I (fun t => (q i t).proj) t : E) =
        (Canon.curveVelocity I (L.curve i) t : E) :=
      congrArg (fun γ : ℝ → M => (Canon.curveVelocity I γ t : E)) (hqcurve i)
    show LinearIndependent ℝ (M := E)
      ![(Canon.curveVelocity I (fun t => (q i t).proj) t : E), (show E from (q i t).2)]
    rw [h1]
    have h2 := linearIndependent_interpolation (htriple i t) 1
    simp only [sub_self, zero_smul, zero_add] at h2
    convert h2 using 3
    exact (one_smul ℝ _).symm⟩
  have hcurve : ∀ i, Lq.curve i = L.curve i := hqcurve
  have h0 : ∀ i t, Lε.curve i t = L.curve i t := fun i t =>
    congrArg (b i) (Prod.ext rfl (mul_zero (ε i)))
  have himgq : L.image = Lq.image := by
    ext x
    simp only [Canon.FramedLink.mem_image]
    exact ⟨fun ⟨i, t, h⟩ => ⟨i, t, (hqproj i t).trans h⟩,
      fun ⟨i, t, h⟩ => ⟨i, t, (hqproj i t).symm.trans h⟩⟩
  have himgε : Lq.image = Lε.image := by
    rw [← himgq]
    ext x
    simp only [Canon.FramedLink.mem_image]
    exact ⟨fun ⟨i, t, h⟩ => ⟨i, t, (h0 i t).trans h⟩,
      fun ⟨i, t, h⟩ => ⟨i, t, (h0 i t).symm.trans h⟩⟩
  have hint : ∀ x ∈ L.image, I.IsInteriorPoint x := (isGermOf_bandLink hb).isInterior
  have huniq : ∀ i s k t, L.curve i s = L.curve k t → k = i ∧ ∃ m : ℤ, s = t + m := fun i s k t h =>
    L.isFramedLinkBand.injective k i t s h.symm
  have hperv : ∀ (K : Canon.FramedLink I M) i (t : ℝ) (m : ℤ),
      K.band i (t + m) = K.band i t := fun K i t m => by
    simpa using (K.isFramedLinkBand.periodic i).int_mul m t
  refine Relation.EqvGen.symm _ _ ((isIsotopic_of_image_interpolation hint himgq ?_).trans _ _ _
    (isIsotopic_of_image_interpolation (himgq ▸ hint) himgε ?_))
  · intro i s k t h u _
    rw [hcurve] at h
    obtain ⟨rfl, m, rfl⟩ := huniq i s k t h
    have e : framingVec L k t = framingVec L k (t + m) :=
      congrArg (fun p : TangentBundle I M => (show E from p.2)) (hperv L k t m).symm
    rw [e]
    have e2 : (Canon.curveVelocity I (Lq.curve k) (t + m) : E) =
        (Canon.curveVelocity I (L.curve k) (t + m) : E) :=
      congrArg (fun γ : ℝ → M => (Canon.curveVelocity I γ (t + m) : E)) (hcurve k)
    rw [e2]
    exact linearIndependent_interpolation (htriple k (t + m)) u
  · intro i s k t h u _
    have hv : Lε.curve i = L.curve i := funext (h0 i)
    rw [hv, hcurve] at h
    obtain ⟨rfl, m, rfl⟩ := huniq i s k t h
    have e : framingVec Lq k t = (show E from (q k (t + m)).2) :=
      congrArg (fun p : TangentBundle I M => (show E from p.2)) (hperv Lq k t m).symm
    have e' : framingVec Lε k (t + m) = ε k • framingVec L k (t + m) :=
      (flipGerm_spec hε hb).2.2.2.2 k (t + m)
    have e2 : (Canon.curveVelocity I (Lε.curve k) (t + m) : E) =
        (Canon.curveVelocity I (L.curve k) (t + m) : E) :=
      congrArg (fun γ : ℝ → M => (Canon.curveVelocity I γ (t + m) : E)) hv
    rw [e, e', e2]
    exact linearIndependent_interpolation (linearIndependent_swap_smul (htriple k (t + m))
      (by rcases hε k with h | h <;> simp [h])) u

omit [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] in
/-- A band read at a height which changes smoothly keeps germs. -/
theorem isBandGerm_comp_height (hb : IsBandFamily I b) {h : Fin n → ℝ × ℝ → ℝ}
    (hh : ∀ i, ContDiff ℝ ∞ (h i)) (hper : ∀ i s t, h i (s + 1, t) = h i (s, t))
    (hmem : ∀ i s, |h i (s, 0)| ≤ 1) (hder : ∀ i s, fderiv ℝ (h i) (s, 0) (0, 1) ≠ 0) :
    IsBandGerm I fun i p => b i (p.1, h i p) := by
  refine ⟨fun i => (hb.1 i).comp (contDiff_fst.prodMk (hh i)).contMDiff,
    fun i s t => ?_, fun i s => ?_, fun i j s s' heq => ?_, fun i s => hb.2.2.2.2 i _ _ (hmem i s)⟩
  · show b i (s + 1, h i (s + 1, t)) = _
    rw [hper, hb.2.1]
  · exact injective_mfderiv_comp_of_injective (hb.1 i) (g := fun p => (p.1, h i p)) (s, 0)
      ((contDiff_fst.prodMk (hh i)).differentiable (by simp) _)
      (hb.2.2.1 i s _ (hmem i s))
      (injective_fderiv_prodMk_fst ((hh i).differentiable (by simp) _) (hder i s))
  · obtain ⟨hij, -, hk⟩ := hb.2.2.2.1 i j s _ s' _ (hmem i s) (hmem j s') heq
    exact ⟨hij, hk⟩

/-- Two families whose bands agree, with the lower edges agreeing, give isotopic links. -/
theorem isIsotopic_bandLink_of_band_eq {b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (h : ∀ i, band b i = band b' i)
    (hbot : ∀ i s, bandHeight b' i (b i (s, -1)) = -1) :
    (bandLink hb.isBandGerm).IsIsotopic (bandLink hb'.isBandGerm) := by
  choose ψ lam hψ hψper hψabs hψder hlamc hlamm hlamabs hlev using fun i =>
    hb.exists_fibre_reparam hb' (h i) (hbot i)
  -- the two moving families
  have hP : ∀ u ∈ Icc (0 : ℝ) 1,
      IsBandGerm I fun i (p : ℝ × ℝ) => b i (p.1, (1 - u) * p.2 + u * ψ i p) := by
    intro u hu
    refine isBandGerm_comp_height hb (h := fun i p => (1 - u) * p.2 + u * ψ i p)
      (fun i => (contDiff_const.mul contDiff_snd).add (contDiff_const.mul (hψ i)))
      (fun i s t => by simp only [hψper i s t]) (fun i s => ?_) (fun i s => ?_)
    · rw [mul_zero, zero_add, abs_mul, abs_of_nonneg hu.1]
      exact mul_le_one₀ hu.2 (abs_nonneg _) (hψabs i s 0)
    · have hd : HasFDerivAt (fun p : ℝ × ℝ => (1 - u) * p.2 + u * ψ i p)
          ((1 - u) • ContinuousLinearMap.snd ℝ ℝ ℝ + u • fderiv ℝ (ψ i) (s, 0)) (s, 0) :=
        (hasFDerivAt_snd.const_mul (1 - u)).add
          (((hψ i).differentiable (by simp) _).hasFDerivAt.const_mul u)
      rw [hd.fderiv]
      show (1 - u) * 1 + u * fderiv ℝ (ψ i) (s, 0) (0, 1) ≠ 0
      have := hψder i s 0
      rcases hu.1.eq_or_lt with h0 | h0
      · rw [← h0]; norm_num
      · nlinarith [hu.2, mul_pos h0 this]
  have hQ : ∀ u ∈ Icc (0 : ℝ) 1,
      IsBandGerm I fun i (p : ℝ × ℝ) => b' i (p.1, p.2 + u * lam i 0) := by
    intro u hu
    refine isBandGerm_comp_height hb' (h := fun i p => p.2 + u * lam i 0)
      (fun i => contDiff_snd.add contDiff_const) (fun i s t => rfl) (fun i s => ?_) (fun i s => ?_)
    · rw [zero_add, abs_mul, abs_of_nonneg hu.1]
      exact mul_le_one₀ hu.2 (abs_nonneg _) (hlamabs i 0)
    · have hd : HasFDerivAt (fun p : ℝ × ℝ => p.2 + u * lam i 0)
          (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, 0) := hasFDerivAt_snd.add_const _
      rw [hd.fderiv]
      show (1 : ℝ) ≠ 0
      exact one_ne_zero
  have hPfam := isIsotopic_bandLink_of_family (I := I) (fun i => (hb.1 i).comp
    (f := fun p : ℝ × ℝ × ℝ => (p.2.1, (1 - p.1) * p.2.2 + p.1 * ψ i p.2))
    (ContDiff.contMDiff (by have := hψ i; fun_prop))) hP
  have hQfam := isIsotopic_bandLink_of_family (I := I) (fun i => (hb'.1 i).comp
    (f := fun p : ℝ × ℝ × ℝ => (p.2.1, p.2.2 + p.1 * lam i 0))
    (ContDiff.contMDiff (by fun_prop))) hQ
  let B : Fin n → ℝ × ℝ → M := fun i p => b i (p.1, ψ i p)
  let B' : Fin n → ℝ × ℝ → M := fun i p => b' i (p.1, p.2 + lam i 0)
  have hB : IsBandGerm I B := by simpa [B] using hP 1 (right_mem_Icc.2 zero_le_one)
  have hB' : IsBandGerm I B' := by simpa [B'] using hQ 1 (right_mem_Icc.2 zero_le_one)
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at hPfam hQfam
  refine hPfam.trans _ _ _ (Relation.EqvGen.trans _ (bandLink hB') _ ?_ (Relation.EqvGen.symm _ _ hQfam))
  -- the same circles
  have himg : (bandLink hB).image = (bandLink hB').image := by
    ext x
    simp only [Canon.FramedLink.mem_image]
    constructor
    · rintro ⟨i, s, rfl⟩
      obtain ⟨r, hr⟩ := ((hlev i 0).subset ⟨s, rfl⟩ : b i (s, ψ i (s, 0)) ∈ _)
      exact ⟨i, r, (congrArg (fun z => b' i (r, z)) (zero_add (lam i 0))).trans hr⟩
    · rintro ⟨i, r, rfl⟩
      obtain ⟨s, hs⟩ := ((hlev i 0).symm.subset ⟨r, rfl⟩ : b' i (r, lam i 0) ∈ _)
      exact ⟨i, s, hs.trans (congrArg (fun z => b' i (r, z)) (zero_add (lam i 0)).symm)⟩
  refine isIsotopic_of_image_interpolation (isGermOf_bandLink hB).isInterior himg
    fun i r k s hrs u hu => ?_
  have hrs' : b' i (r, lam i 0) = b k (s, ψ k (s, 0)) :=
    (congrArg (fun z => b' i (r, z)) (zero_add (lam i 0)).symm).trans hrs
  obtain rfl : k = i := by
    obtain ⟨r', hr'⟩ := ((hlev k 0).subset ⟨s, rfl⟩ : b k (s, ψ k (s, 0)) ∈ _)
    exact (hb'.2.2.2.1 k i r' _ r _ (hlamabs k 0) (hlamabs i 0) (hr'.trans hrs'.symm)).1
  -- the height of the point in the first band is not on an edge
  set q : ℝ × ℝ := (s, ψ k (s, 0)) with hq
  have hlt : |ψ k (s, 0)| < 1 := by
    have hmono : StrictMono fun t => ψ k (s, t) := strictMono_of_deriv_pos fun t => by
      rw [(hasDerivAt_comp_prodMk_left ((hψ k).differentiable (by simp) (s, t))).deriv]
      exact hψder k s t
    rw [abs_lt]
    exact ⟨lt_of_le_of_lt (abs_le.1 (hψabs k s (-1))).1 (hmono (by norm_num)),
      lt_of_lt_of_le (hmono zero_lt_one) (abs_le.1 (hψabs k s 1)).2⟩
  obtain ⟨θ, hθ, hθ0, hev, hθinj⟩ := hb.exists_transition hb' (h k).subset (p₀ := q)
    (p₀' := (r, lam k 0)) hlt.le (hlamabs k 0) hrs'.symm
  have hev' : ∀ᶠ p in 𝓝 q, |(θ p).2| ≤ 1 ∧ b' k (θ p) = b k p := by
    have hopen : ∀ᶠ p : ℝ × ℝ in 𝓝 q, |p.2| < 1 :=
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds hlt
    filter_upwards [hev, hopen] with p hp hp1 using hp hp1.le
  let D' : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' k) (r, lam k 0)
  let T : ℝ × ℝ →L[ℝ] ℝ × ℝ := fderiv ℝ θ q
  let ψs : ℝ × ℝ →L[ℝ] ℝ := fderiv ℝ (ψ k) (s, 0)
  have hD : ∀ z, mfderiv 𝓘(ℝ, ℝ × ℝ) I (b k) q z = D' (T z) := by
    intro z
    have hcomp : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (b' k ∘ θ) q
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' k) (θ q)).comp T) :=
      (show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b' k) (θ q) from
        (hb'.1 k).mdifferentiableAt (by simp)).hasMFDerivAt.comp q
        (hθ.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt
    have heq : b k =ᶠ[𝓝 q] b' k ∘ θ := by
      filter_upwards [hev'] with p hp using hp.2.symm
    rw [heq.mfderiv_eq, hcomp.mfderiv, hθ0]
    rfl
  -- the width of the first crosses the circle to the side of growing height
  have hg : HasFDerivAt (fun p : ℝ × ℝ => (p.1, ψ k p))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ψs) (s, 0) :=
    hasFDerivAt_fst.prodMk ((hψ k).differentiable (by simp) _).hasFDerivAt
  have hBd : ∀ z : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) I (B k) (s, 0) z =
      D' (T (z.1, ψs z)) := by
    intro z
    have h1 := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b k) q from
      (hb.1 k).mdifferentiableAt (by simp)).hasMFDerivAt.comp ((s, 0) : ℝ × ℝ)
        hg.hasMFDerivAt).mfderiv
    refine (DFunLike.congr_fun h1 z).trans ?_
    exact hD _
  have hw : framingVec (bandLink hB) k s = D' (T (0, ψs (0, 1))) := hBd _
  have hheight : ∀ᶠ t in 𝓝 (0 : ℝ), lam k t = (θ (s, ψ k (s, t))).2 := by
    have hc : ContinuousAt (fun t => ((s, ψ k (s, t)) : ℝ × ℝ)) 0 :=
      (continuous_const.prodMk ((hψ k).continuous.comp
        (continuous_const.prodMk continuous_id))).continuousAt
    filter_upwards [hc.eventually hev'] with t ht
    obtain ⟨r', hr'⟩ := ((hlev k t).subset ⟨s, rfl⟩ : b k (s, ψ k (s, t)) ∈ _)
    rw [← hb'.bandHeight_apply k ht.1, ht.2, ← hr']
    exact (hb'.bandHeight_apply k (p := (r', lam k t)) (hlamabs k t)).symm
  have hlamd : HasDerivAt (lam k) (T (0, ψs (0, 1))).2 0 := by
    have h1 : HasDerivAt (fun t => ((s, ψ k (s, t)) : ℝ × ℝ)) (0, ψs (0, 1)) 0 :=
      (hasDerivAt_const (0 : ℝ) s).prodMk
        (hasDerivAt_comp_prodMk_left ((hψ k).differentiable (by simp) _))
    exact ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hθ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1)).congr_of_eventuallyEq
        hheight
  have hz : (T (1, ψs (1, 0))).2 = 0 := by
    have h1 : HasDerivAt (fun x => ((x, ψ k (x, 0)) : ℝ × ℝ)) (1, ψs (1, 0)) s :=
      (hasDerivAt_id s).prodMk (((hψ k).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt
        (f := fun x : ℝ => ((x, 0) : ℝ × ℝ)) (f' := ((1 : ℝ), (0 : ℝ))) s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))))
    have h2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      ((hθ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s h1)
    have hc : ContinuousAt (fun x => ((x, ψ k (x, 0)) : ℝ × ℝ)) s :=
      (continuous_id.prodMk ((hψ k).continuous.comp
        (continuous_id.prodMk continuous_const))).continuousAt
    have hconst : (fun x => (θ (x, ψ k (x, 0))).2) =ᶠ[𝓝 s] fun _ => lam k 0 := by
      filter_upwards [hc.eventually hev'] with x hx
      obtain ⟨r', hr'⟩ := ((hlev k 0).subset ⟨x, rfl⟩ : b k (x, ψ k (x, 0)) ∈ _)
      rw [← hb'.bandHeight_apply k hx.1, hx.2, ← hr']
      exact hb'.bandHeight_apply k (p := (r', lam k 0)) (hlamabs k 0)
    exact h2.unique ((hasDerivAt_const s (lam k 0)).congr_of_eventuallyEq hconst)
  set α := (T (0, ψs (0, 1))).1
  set β := (T (0, ψs (0, 1))).2 with hβ
  have hβpos : 0 < β := by
    rcases (hlamd.deriv ▸ (hlamm k).monotone.deriv_nonneg : 0 ≤ β).eq_or_lt with h0 | h0
    · exfalso
      have hne : (T (1, ψs (1, 0))).1 ≠ 0 := fun h1 => by
        have := hθinj (a₁ := (1, ψs (1, 0))) (a₂ := 0)
          ((Prod.ext h1 hz).trans (map_zero T).symm)
        simp at this
      have h2 : T (0, ψs (0, 1)) = (α / (T (1, ψs (1, 0))).1) • T (1, ψs (1, 0)) := by
        refine Prod.ext ?_ ?_
        · show α = α / _ * _
          rw [div_mul_cancel₀ _ hne]
        · show β = _ * _
          rw [hz, mul_zero, ← h0]
      rw [← map_smul] at h2
      have h3 := hθinj h2
      have h4 : α / (T (1, ψs (1, 0))).1 = 0 := by
        simpa using (congrArg Prod.fst h3).symm
      rw [h4, zero_smul] at h3
      exact (hψder k s 0).ne' (congrArg Prod.snd h3)
    · exact h0
  have hv' : (Canon.curveVelocity I ((bandLink hB').curve k) r : E) = D' (1, 0) := by
    have h1 : HasDerivAt (fun x : ℝ => ((x, lam k 0) : ℝ × ℝ)) (1, 0) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r _)
    have h2 := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b' k) (r, lam k 0) from
      (hb'.1 k).mdifferentiableAt (by simp)).hasMFDerivAt.comp
        (f := fun x : ℝ => ((x, lam k 0) : ℝ × ℝ)) r h1.hasFDerivAt.hasMFDerivAt).mfderiv
    have hfun : (bandLink hB').curve k = b' k ∘ fun x => (x, lam k 0) :=
      funext fun x => congrArg (fun z => b' k (x, z)) (zero_add (lam k 0))
    rw [show (Canon.curveVelocity I ((bandLink hB').curve k) r : E) =
      (Canon.curveVelocity I (b' k ∘ fun x => (x, lam k 0)) r : E) from
      congrArg (fun γ : ℝ → M => (Canon.curveVelocity I γ r : E)) hfun]
    refine (DFunLike.congr_fun h2 (1 : ℝ)).trans ?_
    show D' ((1 : ℝ) • (1, 0)) = _
    rw [one_smul]
  have hw' : framingVec (bandLink hB') k r = D' (0, 1) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => ((p.1, p.2 + lam k 0) : ℝ × ℝ))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (r, 0) := by
      refine (hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add_const _)).congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨x, y⟩
      rfl
    have h2 := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (b' k) (r, 0 + lam k 0) from
      (hb'.1 k).mdifferentiableAt (by simp)).hasMFDerivAt.comp ((r, 0) : ℝ × ℝ)
        h1.hasMFDerivAt).mfderiv
    refine (DFunLike.congr_fun h2 ((0 : ℝ), (1 : ℝ))).trans ?_
    show mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' k) (r, 0 + lam k 0) ((0 : ℝ), (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' k) (r, lam k 0) ((0 : ℝ), (1 : ℝ))
    rw [zero_add]
  rw [hv', hw, hw', LinearIndependent.pair_iff]
  intro x y hxy
  simp only [← map_smul, ← map_add] at hxy
  have h5 := hb'.2.2.1 k r (lam k 0) (hlamabs k 0) (a₁ := _) (a₂ := 0)
    (hxy.trans (map_zero D').symm)
  rw [map_smul T (1 - u)] at h5
  have e1 : x + y * ((1 - u) * α) = 0 := by
    have h6 := congrArg Prod.fst h5
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, mul_zero,
      add_zero] at h6
    exact h6
  have e2 : y * ((1 - u) * β + u) = 0 := by
    have h6 := congrArg Prod.snd h5
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, mul_one, mul_zero,
      zero_add] at h6
    exact h6
  have hy : y = 0 := (mul_eq_zero.1 e2).resolve_right (ne_of_gt (by
    rcases hu.1.eq_or_lt with h0 | h0
    · rw [← h0]; linarith
    · nlinarith [hu.2]))
  exact ⟨by simpa [hy] using e1, hy⟩

/-- **The link depends only on the swept out set.** -/
theorem isIsotopic_bandLink_of_bandSet (o : Canon.ManifoldOrientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') :
    (bandLink hb.isBandGerm).IsIsotopic (bandLink hb'.isBandGerm) := by
  classical
  rw [bandSet_eq_iUnion, bandSet_eq_iUnion] at h
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv hb.isConnected_band
    (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band hb'.isConnected_band
    (fun i => (hb'.isCompact_band i).isClosed) hb'.pairwise_disjoint_band h
  have hc : IsBandFamily I fun i => b' (e i) := hb'.reindex e.injective
  let ε : Fin n → ℝ := fun i => if bandHeight b' (e i) (b i (0, -1)) = -1 then 1 else -1
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := fun i => by
    by_cases h1 : bandHeight b' (e i) (b i (0, -1)) = -1 <;> simp [ε, h1]
  have hsq : ∀ i, ε i * ε i = 1 := fun i => by rcases hε i with h1 | h1 <;> simp [h1]
  have habs : ∀ i t, |t| ≤ 1 → |ε i * t| ≤ 1 := fun i t ht => by
    rcases hε i with h1 | h1 <;> simp [h1, ht]
  have hc' : IsBandFamily I (flipGerm ε fun i => b' (e i)) := by
    refine hc.comp_fibre_of_injOn (ψ := fun i p => ε i * p.2)
      (fun i => contDiff_const.mul contDiff_snd) (fun i s t => rfl)
      (fun i s t ht => habs i t ht) (fun i s t ht => ?_) (fun i s t _ t' _ htt => ?_)
    · rw [(hasFDerivAt_snd.const_mul (ε i)).fderiv]
      show ε i * 1 ≠ 0
      rcases hε i with h1 | h1 <;> simp [h1]
    · exact mul_left_cancel₀ (by rcases hε i with h1 | h1 <;> simp [h1]) htt
  have hband : ∀ i, band b i = band (flipGerm ε fun i => b' (e i)) i := fun i => by
    rw [he i]
    ext x
    constructor
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(s, ε i * t), ⟨mem_univ _, abs_le.1 (habs i t (abs_le.2 ht))⟩,
        congrArg (fun z => b' (e i) (s, z))
          (show ε i * (ε i * t) = t by rw [← mul_assoc, hsq, one_mul])⟩
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨(s, ε i * t), ⟨mem_univ _, abs_le.1 (habs i t (abs_le.2 ht))⟩, rfl⟩
  have hbot : ∀ i s, bandHeight (flipGerm ε fun i => b' (e i)) i (b i (s, -1)) = -1 := by
    intro i s
    have hx : b i (s, -1) ∈ band b' (e i) := he i ▸ ⟨(s, -1), ⟨mem_univ _, by norm_num⟩, rfl⟩
    obtain ⟨habs', r, hr⟩ := exists_apply_bandHeight hx
    have hval : bandHeight b' (e i) (b i (s, -1)) = -ε i := by
      rcases hb.bandHeight_edges hb' (he i) with h1 | h1
      · rw [(h1 s).1, show ε i = 1 from if_pos (h1 0).1]
      · rw [(h1 s).1, show ε i = -1 from if_neg (by rw [(h1 0).1]; norm_num)]
        norm_num
    rw [hval] at hr
    have h2 := hc'.bandHeight_apply i (p := (r, -1)) (by norm_num)
    rw [show flipGerm ε (fun i => b' (e i)) i (r, -1) = b i (s, -1) from
      (congrArg (fun z => b' (e i) (r, z)) (mul_neg_one (ε i))).trans hr] at h2
    exact h2
  exact ((isIsotopic_bandLink_of_band_eq hb hc' hband hbot).trans _ _ _
    (isIsotopic_bandLink_flipGerm o hE hc.isBandGerm hε hc'.isBandGerm)).trans _ _ _
    (isIsotopic_bandLink_comp_equiv hb'.isBandGerm e hc.isBandGerm)

end Skein.OtherBridge
