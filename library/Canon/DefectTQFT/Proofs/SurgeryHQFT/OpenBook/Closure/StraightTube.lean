/-
A tube of a closed braid with straight vertical parallels.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Tube
import Canon.Lemmas.Skein.Wall.LineClamp

/-!
# A straight tube

A closed braid has thin tubes whose real radii are vertical segments, run linearly, and surgery
along the blackboard framing is surgery along such a tube, the map changing only near the link.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.isSurgeryMap_radial`: a radial change of the discs keeps a
  surgery map.
* `DefectTQFT.SurgeryHQFT.OpenBook.exists_straightTube`: the straight tube.
-/

open scoped Manifold ContDiff Topology
open Complex (normSq)
open Set

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

/-! ### Radial maps of the discs -/

/-- The radial map with the factor `f` at the squared distance from the centre. -/
def radialScale (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  f (normSq z) • z

variable {f : ℝ → ℝ}

theorem contDiff_radialScale (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (radialScale f) :=
  (hf.comp Knot.contDiff_normSq).smul contDiff_id

theorem normSq_radialScale (f : ℝ → ℝ) (z : ℂ) :
    normSq (radialScale f z) = f (normSq z) ^ 2 * normSq z := by
  simp [radialScale, Complex.normSq_apply]
  ring

theorem injective_radialScale (hpos : ∀ p, 0 < f p) (hmono : Monotone f) :
    Function.Injective (radialScale f) := by
  intro z z' h
  have hm : StrictMonoOn (fun p => f p ^ 2 * p) (Ici 0) := fun p hp p' _ hlt =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hpos p).le (hmono hlt.le) 2) hp)
      (mul_lt_mul_of_pos_left hlt (pow_pos (hpos p') 2))
  have e : normSq z = normSq z' := hm.injOn (Complex.normSq_nonneg z) (Complex.normSq_nonneg z')
    (by simpa only [normSq_radialScale] using congrArg normSq h)
  simp only [radialScale, e] at h
  exact smul_right_injective ℂ (hpos _).ne' h

theorem hasFDerivAt_radialScale (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    HasFDerivAt (radialScale f) (f (normSq z) • ContinuousLinearMap.id ℝ ℂ +
      (deriv f (normSq z) • fderiv ℝ normSq z).smulRight z) z :=
  (((hf.differentiable (by simp)) _).hasDerivAt.comp_hasFDerivAt z
    ((Knot.contDiff_normSq.differentiable (by simp)) z).hasFDerivAt).smul (hasFDerivAt_id z)

theorem injective_fderiv_radialScale (hf : ContDiff ℝ ∞ f) (hpos : ∀ p, 0 < f p)
    (hmono : Monotone f) (z : ℂ) : Function.Injective (fderiv ℝ (radialScale f) z) := by
  rw [(hasFDerivAt_radialScale hf z).fderiv, injective_iff_map_eq_zero]
  intro w hw
  have hn : HasFDerivAt (fun w : ℂ => normSq w)
      ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
    have e : (fun w : ℂ => normSq w) = fun w : ℂ => w.re * w.re + w.im * w.im :=
      funext Complex.normSq_apply
    rw [e]
    exact ((Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
      (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)).congr_fderiv (by
        ext v; simp; ring)
  simp only [hn.fderiv, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, Complex.reCLM_apply,
    Complex.imCLM_apply, smul_eq_mul] at hw
  have h1 := congrArg Complex.re hw
  have h2 := congrArg Complex.im hw
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.zero_re, Complex.zero_im] at h1 h2
  set q := z.re * w.re + z.im * w.im with hq
  have hd : 0 ≤ deriv f (normSq z) := hmono.deriv_nonneg
  have hf0 := hpos (normSq z)
  have hq0 : (f (normSq z) + 2 * deriv f (normSq z) * normSq z) * q = 0 := by
    rw [hq, Complex.normSq_apply] at *
    linear_combination z.re * h1 + z.im * h2
  have hq1 : q = 0 := (mul_eq_zero.1 hq0).resolve_left (by
    nlinarith [mul_nonneg hd (Complex.normSq_nonneg z)])
  have e1 : f (normSq z) * w.re = 0 := by linear_combination h1 - 2 * deriv f (normSq z) * z.re * hq1
  have e2 : f (normSq z) * w.im = 0 := by linear_combination h2 - 2 * deriv f (normSq z) * z.im * hq1
  exact Complex.ext ((mul_eq_zero.1 e1).resolve_left hf0.ne')
    ((mul_eq_zero.1 e2).resolve_left hf0.ne')

theorem det_fderiv_radialScale_pos (hf : ContDiff ℝ ∞ f) (hpos : ∀ p, 0 < f p)
    (hmono : Monotone f) (z : ℂ) : 0 < (fderiv ℝ (radialScale f) z).det := by
  set F : ℂ → ℝ := fun z => (fderiv ℝ (radialScale f) z).det
  have hc : Continuous F := ContinuousLinearMap.continuous_det.comp
    ((contDiff_radialScale hf).continuous_fderiv (by simp))
  have hne : ∀ z, F z ≠ 0 := fun z h => by
    have h1 := LinearMap.bot_lt_ker_of_det_eq_zero h
    rw [LinearMap.ker_eq_bot.2 (injective_fderiv_radialScale hf hpos hmono z)] at h1
    exact lt_irrefl _ h1
  have h0 : 0 < F 0 := by
    have e : fderiv ℝ (radialScale f) 0 = f 0 • ContinuousLinearMap.id ℝ ℂ :=
      (hasFDerivAt_radialScale hf 0).fderiv.trans (by ext v; simp)
    show 0 < LinearMap.det _
    rw [e, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.coe_id, LinearMap.det_smul,
      LinearMap.det_id]
    have := hpos 0
    positivity
  by_contra h
  obtain ⟨y, hy⟩ := intermediate_value_univ z 0 hc ⟨not_lt.1 h, h0.le⟩
  exact hne y hy

theorem hasFDerivAt_discRadial (hf : ContDiff ℝ ∞ f) (x : ℝ × ℂ) :
    HasFDerivAt (fun x : ℝ × ℂ => (x.1, radialScale f x.2))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ (radialScale f) x.2)) x :=
  (hasFDerivAt_id x.1).prodMap x
    ((contDiff_radialScale hf).differentiable (by simp) x.2).hasFDerivAt

section Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- A tube with radially changed discs. -/
theorem exists_radialTube (T : Knot.Tube L) (hf : ContDiff ℝ ∞ f) (hpos : ∀ p, 0 < f p)
    (hmono : Monotone f) :
    ∃ T' : Knot.Tube L, ∀ i x, T' i x = T i (x.1, radialScale f x.2) := by
  have hg : ContDiff ℝ ∞ fun x : ℝ × ℂ => (x.1, radialScale f x.2) :=
    contDiff_fst.prodMk ((contDiff_radialScale hf).comp contDiff_snd)
  refine ⟨{
    toFun := fun i x => T i (x.1, radialScale f x.2)
    contMDiff' := fun i => ?_
    periodic' := fun i t w => T.periodic i t _
    mfderiv_injective' := fun i p => ?_
    injective' := fun i j s t w w' h => ?_
    core' := fun i t => ?_ }, fun _ _ => rfl⟩
  · have h := (T.contMDiff_self i).comp hg.contMDiff
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    change Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i ∘ fun x : ℝ × ℂ => (x.1, radialScale f x.2)) p)
    rw [mfderiv_comp p ((T.contMDiff_self i).mdifferentiableAt (by simp))
      ((hg.differentiable (by simp) p).mdifferentiableAt), mfderiv_eq_fderiv,
      (hasFDerivAt_discRadial hf p).fderiv]
    exact (T.mfderiv_self_injective i _).comp
      (Function.Injective.prodMap Function.injective_id
        (injective_fderiv_radialScale hf hpos hmono p.2))
  · obtain ⟨rfl, hw, hk⟩ := T.injective h
    exact ⟨rfl, injective_radialScale hpos hmono hw, hk⟩
  · show T i (t, radialScale f 0) = L i t
    rw [radialScale, smul_zero, T.core]

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] {oY : Manifold.Orientation (𝓡 3) M}
  {T : Knot.Tube L} {p q : Fin n → ℤ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X : Type*}
  [TopologicalSpace X] [ChartedSpace H' X] [IsManifold I' ∞ X]
  {oX : Manifold.Orientation I' X} {g : M → X}

open Manifold3 in
/-- **A radial change of the discs keeps a surgery map.** -/
theorem isSurgeryMap_radial (hg : IsSurgeryMap oY T p q oX g) (hf : ContDiff ℝ ∞ f)
    (hpos : ∀ a, 0 < f a) (hmono : Monotone f) {T' : Knot.Tube L}
    (hT' : ∀ i x, T' i x = T i (x.1, radialScale f x.2)) : IsSurgeryMap oY T' p q oX g := by
  obtain ⟨hT2, hTo, h, r, s, he, hgs, hU, hhs, hho, hcov, hdet, hglue, hinj, hcore⟩ := hg
  set D : ℝ × ℂ → ℝ × ℂ := fun x => (x.1, radialScale f x.2)
  have hD : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ D :=
    (contDiff_fst.prodMk ((contDiff_radialScale hf).comp contDiff_snd)).contMDiff
  have hDo : ∀ x, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) D x := fun x => by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [(hasFDerivAt_discRadial hf x).fderiv]
    show 0 < LinearMap.det _
    rw [ContinuousLinearMap.coe_prodMap, ContinuousLinearMap.coe_id, LinearMap.det_prodMap,
      LinearMap.det_id, one_mul]
    exact det_fderiv_radialScale_pos hf hpos hmono x.2
  refine ⟨hT2, fun i z => ?_, fun i => h i ∘ D, r, s, he, hgs, hU,
    fun i => (hhs i).comp hD, fun i z => (hho i (D z)).comp (hDo z)
      ((hhs i _).mdifferentiableAt (by simp)) (hD.mdifferentiableAt (by simp)),
    ?_, hdet, fun i y t u θ hy => ?_, fun i j t t' w w' e => ?_, fun i t => ?_⟩
  · rw [show (T' i : ℝ × ℂ → M) = T i ∘ D from funext (hT' i)]
    exact (hTo i (D z)).comp (hDo z)
      ((T.contMDiff_self i).mdifferentiableAt (by simp)) (hD.mdifferentiableAt (by simp))
  · refine eq_univ_of_forall fun x => ?_
    rcases (hcov ▸ mem_univ x : x ∈ _) with hx | hx
    · exact Or.inl hx
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := mem_iUnion.1 hx
      rcases eq_or_ne w 0 with rfl | hw
      · exact Or.inr (mem_iUnion.2 ⟨i, (t, 0), by simp [D, radialScale]⟩)
      · left
        have e : Complex.exp ((Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I) = w := by
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.2 hw)]
          exact Complex.norm_mul_exp_arg_mul_I w
        refine ⟨⟨T i ((q i : ℝ) * Complex.arg w + (s i : ℝ) * t,
          Complex.exp ((Real.log ‖w‖ : ℂ) +
            (((p i : ℝ) * Complex.arg w + (r i : ℝ) * t : ℝ) : ℂ) * Complex.I)),
          T.mem_complement i _ (Complex.exp_ne_zero _)⟩, ?_⟩
        refine (hglue i _ t (Real.log ‖w‖) (Complex.arg w) rfl).trans ?_
        rw [e]
  · have key : ∀ a : ℝ, radialScale f (Complex.exp ((u : ℂ) + (a : ℂ) * Complex.I)) =
        Complex.exp (((u + Real.log (f (Real.exp u ^ 2)) : ℝ) : ℂ) + (a : ℂ) * Complex.I) :=
      fun a => by
      rw [radialScale, Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.real_smul,
        Complex.exp_add, Complex.exp_add, Complex.ofReal_add, Complex.exp_add,
        ← Complex.ofReal_exp (Real.log _), Real.exp_log (hpos _)]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      ring
    simp only [Function.comp, D]
    rw [key]
    exact hglue i y t _ θ (hy.trans (by rw [hT', key]))
  · obtain ⟨hij, hw, hk⟩ := hinj i j t t' _ _ e
    subst hij
    exact ⟨rfl, injective_radialScale hpos hmono hw, hk⟩
  · simpa [D, radialScale] using hcore i t

end Tube

/-! ### The straight tube -/

theorem radialShrink_real (s x : ℝ) :
    Knot.radialShrink s (x : ℂ) = ((x / √(1 + s * x ^ 2) : ℝ) : ℂ) := by
  rw [Knot.radialShrink, Complex.normSq_ofReal, Complex.real_smul]
  push_cast
  ring_nf

theorem radialShrink_radialShrink_real {s : ℝ} (hs : 0 ≤ s) (s' x : ℝ) :
    Knot.radialShrink s' (Knot.radialShrink s (x : ℂ)) = Knot.radialShrink (s + s') (x : ℂ) := by
  rw [radialShrink_real, radialShrink_real, radialShrink_real]
  congr 1
  have h₀ : 0 < √(1 + s * x ^ 2) := by positivity
  rw [div_pow, Real.sq_sqrt (by positivity), div_div, ← Real.sqrt_mul (by positivity)]
  congr 2
  field_simp
  ring

open Braid Braid.ClosedBraid in
/-- **The straight tube of a closed braid.** A surgery map along the blackboard framing agrees,
near every point of a compact set off the link, with one along a tube whose real radii are
vertical segments, as short as wanted, run linearly. -/
theorem exists_straightTube {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : IsClosedBraidFrom w f L)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {X : Type*} [TopologicalSpace X] [ChartedSpace H' X]
    [IsManifold I' ∞ X] {o : Manifold.Orientation I' X}
    {A : Knot.Tube L.toSphere} {σ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X}
    (hσ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) A 0 1 o σ)
    (hA : ∀ c, (A.corePair c).sphereLinkingNumber 0 1 =
      ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f c))
        (ReshetikhinTuraev.Component.mk w (f c)))
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : IsCompact K) (hKL : ∀ c t, L c t ∉ K)
    {b : ℝ} (hb : 0 < b) :
    ∃ (T : Knot.Tube L) (δ : ℝ)
      (σ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → X), 0 < δ ∧ δ ≤ b ∧
      Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T.toSphere 0 1 o σ₀ ∧
      (∀ c, (T.toSphere.corePair c).sphereLinkingNumber 0 1 =
        ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f c))
          (ReshetikhinTuraev.Component.mk w (f c))) ∧
      (∀ c t, ∀ x ∈ Icc (0 : ℝ) 1,
        T c (t, (x : ℂ)) = L c t + (x * δ) • EuclideanSpace.single 2 1) ∧
      ∀ p ∈ K, σ₀ ∘ Knot.stereoInv =ᶠ[𝓝 p] σ ∘ Knot.stereoInv := by
  obtain ⟨T₀, ε, hε, -, hT₀o, hT₀lk, hT₀⟩ := exists_roundTube hL
  set N : Fin m → ℝ := fun c => (Function.minimalPeriod (strandPerm w) (f c) : ℝ)
  obtain ⟨K', hK'c, hKK', hK'L⟩ : ∃ K' : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K' ∧
      K ⊆ interior K' ∧ ∀ c t, L c t ∉ K' := by
    obtain ⟨K', hK', hKK', hsub⟩ := exists_compact_between hK L.isClosed_carrier.isOpen_compl
      fun p hp h => by
        obtain ⟨c, t, rfl⟩ := L.mem_carrier.1 h
        exact hKL c t hp
    exact ⟨K', hK', hKK', fun c t h => hsub h (L.apply_mem_carrier c t)⟩
  choose ρ hρ hρK using fun c => ThinTube.exists_pos_forall_mem
    (contDiff_pageDisc (L.contDiff c) (N c)).continuous
    (pageDisc_add_two_pi (L.periodic c) (Function.minimalPeriod (strandPerm w) (f c)))
    hK'c.isClosed.isOpen_compl fun t => by
      rw [pageDisc_zero]
      exact hK'L c t
  choose ε₀ hε₀ hlk using fun c => hL.exists_pos_linkingIntegral_pushoff_eq
    (K := upright L (IsClosedBraid.isBraided (w := w) (L := L) ⟨f, hL⟩))
    (isBlackboard_upright L _) c
  obtain ⟨r, hr, hrb, hrc⟩ : ∃ r > 0, r ≤ b ∧ ∀ c, r ≤ ρ c ∧ r ≤ ε₀ c := by
    obtain ⟨o, ho⟩ := Finite.exists_min fun o : Option (Fin m) =>
      o.elim b fun c => min (ρ c) (ε₀ c)
    refine ⟨o.elim b fun c => min (ρ c) (ε₀ c), ?_, ho none, fun c =>
      ⟨(ho (some c)).trans (min_le_left _ _), (ho (some c)).trans (min_le_right _ _)⟩⟩
    cases o with
    | none => exact hb
    | some c => exact lt_min (hρ c) (hε₀ c)
  set S : ℝ := (ε / r) ^ 2 with hS
  have hS0 : 0 < S := by positivity
  have hεS : ε / √S = r := by
    rw [hS, Real.sqrt_sq (by positivity)]
    field_simp
  set B : Knot.Tube L := T₀.squash (fun _ => S) fun _ => hS0.le
  set B' : Knot.Tube L := B.squash (fun _ => 1) fun _ => zero_le_one
  have hBo : B.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) :=
    Knot.Tube.squash_preservesOrientation hT₀o (fun _ => S) fun _ => hS0.le
  have hBlk : ∀ c, (B.toSphere.corePair c).sphereLinkingNumber 0 1 =
      ReshetikhinTuraev.linkingMatrix w (ReshetikhinTuraev.Component.mk w (f c))
        (ReshetikhinTuraev.Component.mk w (f c)) := fun c => by
    rw [show B.toSphere = T₀.toSphere.squash (fun _ => S) (fun _ => hS0.le) from rfl,
      Knot.Tube.sphereLinkingNumber_corePair_squash, hT₀lk]
  obtain ⟨σ₀, hσ₀, hagree⟩ := exists_surgeryMap_of_framing hσ B.toSphere hBo
    (fun c => (hA c).trans (hBlk c).symm) B'.toSphere fun _ _ => rfl
  obtain ⟨clamp, hcs, hcd, -, hcid, hcb, -, -⟩ :=
    Skein.KRel.exists_contDiff_monotone_clamp (δ := 2) two_pos
  set a : ℝ := (√(8 * (S + 2)))⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set g : ℝ → ℝ := fun p => a / √(1 - clamp p / 8) with hg
  have hgp : ∀ p, 0 < 1 - clamp p / 8 := fun p => by linarith [(abs_le.1 (hcb p)).2]
  have hg0 : ∀ p, 0 < g p := fun p => div_pos ha0 (Real.sqrt_pos.2 (hgp p))
  have hgs : ContDiff ℝ ∞ g :=
    contDiff_const.div ((contDiff_const.sub (hcs.div_const 8)).sqrt fun p => (hgp p).ne')
      fun p => (Real.sqrt_pos.2 (hgp p)).ne'
  have hgm : Monotone g := fun p p' h => by
    refine div_le_div_of_nonneg_left ha0.le (Real.sqrt_pos.2 (hgp p')) (Real.sqrt_le_sqrt ?_)
    linarith [monotone_of_deriv_nonneg (hcs.differentiable (by simp)) hcd h]
  obtain ⟨T, hT⟩ := exists_radialTube B' hgs hg0 hgm
  have hline : ∀ c t, ∀ x ∈ Icc (0 : ℝ) 1,
      T c (t, (x : ℂ)) = L c t + (x * (ε * a)) • EuclideanSpace.single 2 1 := by
    intro c t x hx
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hy : radialScale g (x : ℂ) = ((a * x / √(1 - x ^ 2 / 8) : ℝ) : ℂ) := by
      rw [radialScale, Complex.normSq_ofReal, ← sq, hg]
      simp only [hcid (x ^ 2) (by rw [abs_of_nonneg (sq_nonneg x)]; linarith)]
      rw [Complex.real_smul, ← Complex.ofReal_mul]
      congr 1
      ring
    have e : T c (t, (x : ℂ)) = T₀ c (t, Knot.radialShrink S
        (Knot.radialShrink 1 (radialScale g (x : ℂ)))) := hT c _
    have hval : OpenPartialHomeomorph.univBall (0 : ℂ) ε (Knot.radialShrink S
        (Knot.radialShrink 1 (radialScale g (x : ℂ)))) = ((x * (ε * a) : ℝ) : ℂ) := by
      rw [Kirby.univBall_zero_apply hε, hy, radialShrink_radialShrink_real zero_le_one S,
        radialShrink_real, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Complex.ofReal_mul]
      congr 1
      set y := a * x / √(1 - x ^ 2 / 8) with hy'
      set u := √(1 + (1 + S) * y ^ 2) with hu
      have hd : 0 < 1 - x ^ 2 / 8 := by linarith
      have hu0 : 0 < u := by positivity
      have hd8 : 8 - x ^ 2 ≠ 0 := by linarith
      have hsd : √((8 - x ^ 2) / 8) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
      have hz : 1 + (y / u) ^ 2 = (1 + (2 + S) * y ^ 2) / u ^ 2 := by
        rw [eq_div_iff (by positivity), add_mul, div_pow, div_mul_cancel₀ _ (by positivity), hu,
          Real.sq_sqrt (by positivity)]
        ring
      have hy2 : 1 + (2 + S) * y ^ 2 = (1 - x ^ 2 / 8)⁻¹ := by
        rw [hy', div_pow, Real.sq_sqrt hd.le, mul_pow, ha, inv_pow,
          Real.sq_sqrt (by positivity)]
        field_simp
        ring
      rw [hz, hy2, Real.sqrt_div (by positivity), Real.sqrt_sq hu0.le, Real.sqrt_inv, inv_div,
        div_inv_eq_mul, hy']
      field_simp
    rw [e, hT₀, hval, pageDisc]
    congr 1
    ext i
    fin_cases i <;> simp [cyl]
  refine ⟨T, ε * a, σ₀, by positivity, ?_, ?_, fun c => ?_, hline, ?_⟩
  · refine le_trans ?_ hrb
    rw [← hεS, ha, ← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left hε.le (by positivity) (Real.sqrt_le_sqrt ?_)
    linarith
  · exact isSurgeryMap_radial hσ₀ hgs hg0 hgm fun c x => congrArg Knot.stereoInv (hT c x)
  · have he : T.toSphere.corePair c = (T.corePair c).toSphere := Knot.Link.ext fun _ _ => rfl
    rw [he, Knot.Link.sphereLinkingNumber_toSphere]
    refine Knot.Link.linkingNumber_eq_of_linkingIntegral_eq _ (by decide) ?_
    have hδ : ε * a ≤ ε₀ c := by
      refine le_trans ?_ (hrc c).2
      rw [← hεS, ha, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hε.le (by positivity) (Real.sqrt_le_sqrt (by linarith))
    rw [← hlk c (ε * a) (by positivity) hδ]
    congr 1
    · funext t
      exact Knot.Tube.corePair_zero T c t
    · funext t
      show T c (t, ((1 : ℕ) : ℂ)) = L c t + (ε * a) • EuclideanSpace.single 2 (1 : ℝ)
      have := hline c t 1 ⟨zero_le_one, le_rfl⟩
      rw [one_mul, Complex.ofReal_one] at this
      rw [Nat.cast_one, this]
  · intro p hp
    filter_upwards [isOpen_interior.mem_nhds (hKK' hp)] with y hy
    refine hagree (Knot.stereoInv y) fun c z e => ?_
    obtain ⟨t, z⟩ := z
    have e' : B c (t, z) = y := Knot.stereoInv_injective e
    have hn : ‖OpenPartialHomeomorph.univBall (0 : ℂ) ε (Knot.radialShrink S z)‖ < ρ c := by
      refine lt_of_lt_of_le ?_ (hrc c).1
      have h₁ : ‖Knot.radialShrink S z‖ < (√S)⁻¹ := by
        refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
        rw [inv_pow, Real.sq_sqrt hS0.le, ← Complex.normSq_eq_norm_sq]
        calc normSq (Knot.radialShrink S z)
            = S⁻¹ * (S * normSq (Knot.radialShrink S z)) := by field_simp
          _ < S⁻¹ * 1 := mul_lt_mul_of_pos_left (Knot.mul_normSq_radialShrink_lt hS0.le z)
            (inv_pos.2 hS0)
          _ = S⁻¹ := mul_one _
      rw [← hεS, div_eq_mul_inv, Kirby.univBall_zero_apply hε, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hε.le
        (inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_))) (norm_nonneg _))
        (mul_lt_mul_of_pos_left h₁ hε)
      nlinarith [sq_nonneg ‖Knot.radialShrink S z‖]
    refine hρK c t _ hn ?_
    have e'' : B c (t, z) = T₀ c (t, Knot.radialShrink S z) := rfl
    rw [← hT₀ c (t, Knot.radialShrink S z), ← e'', e']
    exact interior_subset hy

end DefectTQFT.SurgeryHQFT.OpenBook

end
