/-
Two parametrisations of one system of annuli have isotopic framed cores.
-/
import Canon.Bridge.Proofs.Skein.Marked.Parts
import Canon.Lemmas.Skein.SameBands.NormalizedLift
import Canon.Lemmas.Skein.SameBands.LiftedCurves
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The cores of two parametrisations of annuli

Let two families of annuli be the same set.  In suitable signs one is the other after a change of
parameters which commutes with the translation by a period and keeps the two edges.  Near the
upper edge a level of the first is then a graph in the second, so the core of the first moves to
this level, then in the second to its core.  A field transversal to an annulus moves to the
vector across it by a straight segment, and the two vectors across agree in orientation, so the
framed cores are isotopic inside the annuli.

## Main result

* `Skein.MarkedBridge.exists_loopMoves_of_bandSet_eq`
-/

noncomputable section

open Set Canon Canon.Skein Function Filter
open scoped Manifold ContDiff Topology

namespace Skein.MarkedBridge

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {n n' : ℕ}

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- Framed points with the same point and the same vector are equal. -/
theorem framedPoint_ext {p q : FramedPoint F} (h1 : p.proj = q.proj)
    (h2 : p.vector = q.vector) : p = q := by
  obtain ⟨x, v⟩ := p
  obtain ⟨y, w⟩ := q
  obtain rfl : x = y := h1
  obtain rfl : v = w := h2
  rfl

/-- The two ends of a segment of vectors. -/
theorem segment_zero (v w : Vec3) : v = (1 - (0 : ℝ)) • v + (0 : ℝ) • w := by simp

/-- The two ends of a segment of vectors. -/
theorem segment_one (v w : Vec3) : w = (1 - (1 : ℝ)) • v + (1 : ℝ) • w := by simp

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- A velocity in an annulus and the image of a vector off it are independent. -/
theorem linearIndependent_loop {g : ℝ × ℝ → F × ℝ} {p : ℝ × ℝ}
    (hg : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g p)) {v w : ℝ × ℝ}
    (h : v.1 * w.2 - v.2 * w.1 ≠ 0) :
    LinearIndependent ℝ ![v.1 • loopVel g p + v.2 • loopAcross g p,
      (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel g p w : Vec3)] :=
  loop_apply g p v ▸ linearIndependent_pair_of_injective hg h

/-- Framed cores on graphs over the lengths of annuli move by one motion. -/
theorem loopMove_of_graphs {K : Set (F × ℝ)} {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily thickeningModel b) (hK : bandSet b = K)
    {p : Fin n → ℝ × ℝ → ℝ × ℝ} {X : Fin n → ℝ × ℝ → Vec3} (hp : ∀ i, ContDiff ℝ ∞ (p i))
    (hX : ∀ i, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
      (fun q => (⟨b i (p i q), X i q⟩ : FramedPoint F)) (Icc 0 1 ×ˢ univ))
    (hp1 : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t,
      p i (u, t + 1) = ((p i (u, t)).1 + 1, (p i (u, t)).2))
    (hX1 : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, X i (u, t + 1) = X i (u, t))
    (hpos : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < deriv (fun x => (p i (u, x)).1) t)
    (habs : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |(p i (u, t)).2| ≤ 1)
    (hind : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, LinearIndependent ℝ
      ![(deriv (fun x => p i (u, x)) t).1 • loopVel (b i) (p i (u, t)) +
        (deriv (fun x => p i (u, x)) t).2 • loopAcross (b i) (p i (u, t)), X i (u, t)])
    {L L' : Fin n → ℝ → FramedPoint F}
    (hL : ∀ i t, (L i t).proj = b i (p i (0, t)) ∧ (L i t).vector = X i (0, t))
    (hL' : ∀ i t, (L' i t).proj = b i (p i (1, t)) ∧ (L' i t).vector = X i (1, t)) :
    LoopMove K L L' := by
  refine ⟨fun i q => ⟨b i (p i q), X i q⟩, hX,
    fun u hu => ⟨⟨fun i => ?_, fun i t => ?_, fun i j s t h => ?_, fun i t => ?_⟩, fun i t => ?_⟩,
    fun i t => (framedPoint_ext (hL i t).1 (hL i t).2).symm,
    fun i t => (framedPoint_ext (hL' i t).1 (hL' i t).2).symm⟩
  · rw [← contMDiffOn_univ]
    exact (hX i).comp (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
      fun t _ => ⟨hu, mem_univ _⟩
  · refine framedPoint_ext ?_ (hX1 i u hu t)
    show b i (p i (u, t + 1)) = b i (p i (u, t))
    rw [hp1 i u hu]
    exact hb.2.1 i _ _
  · obtain ⟨hij, -, k, hk⟩ :=
      hb.2.2.2.1 i j _ _ _ _ (habs i u hu s) (habs j u hu t) h
    subst hij
    refine ⟨rfl, k, (strictMono_of_deriv_pos (hpos i u hu)).injective ?_⟩
    show (p i (u, t)).1 = (p i (u, s + k)).1
    rw [hk, Skein.apply_add_int_of_add_one (g := fun x => (p i (u, x)).1) (c := 1)
      (fun x => by rw [hp1 i u hu x]) k s, mul_one]
  · show LinearIndependent ℝ
      ![curveVelocity thickeningModel (fun x => b i (p i (u, x))) t, X i (u, t)]
    have hd : DifferentiableAt ℝ (fun x => p i (u, x)) t :=
      ((hp i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) t
    rw [curveVelocity_comp_band (hb.1 i) hd]
    exact hind i u hu t
  · rw [← hK]
    exact ⟨i, (p i (u, t)).1, (p i (u, t)).2, habs i u hu t, rfl⟩

/-- A family of annuli in the parameters of annuli and Möbius bands. -/
theorem isTwistedBandFamily_scale [T2Space F] {b : Fin n → ℝ × ℝ → F × ℝ}
    (hb : IsBandFamily thickeningModel b) :
    IsTwistedBandFamily thickeningModel fun i p => b i (p.1 / (2 * Real.pi), p.2) := by
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : ∀ p : ℝ × ℝ, (p.1 / (2 * Real.pi), p.2) = L p := fun p => by
    simp [L, div_eq_inv_mul]
  have hper : ∀ i s t, b i ((s + 2 * Real.pi) / (2 * Real.pi), t) =
      b i (s / (2 * Real.pi), t) := fun i s t => by
    rw [add_div, div_self hπ]
    exact hb.2.1 i _ t
  have hf : ∀ i, (fun p : ℝ × ℝ => b i (p.1 / (2 * Real.pi), p.2)) = b i ∘ L := fun i =>
    funext fun p => congrArg (b i) (hL p)
  refine ⟨fun i => (congrArg (ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞) (hf i)).mpr
      ((hb.1 i).comp L.contDiff.contMDiff),
    fun i => Or.inl fun s u => hper i s u, fun i s u hu => ?_, ?_,
    fun i s u hu => hb.2.2.2.2 i _ _ (abs_le.2 hu)⟩
  · show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel
      (fun p : ℝ × ℝ => b i (p.1 / (2 * Real.pi), p.2)) (s, u))
    rw [hf i, mfderiv_comp (s, u) ((hb.1 i).mdifferentiableAt (by simp))
      L.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, L.fderiv]
    refine (show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (b i) (L (s, u))) from ?_).comp
      fun v w h => ?_
    · rw [← hL]
      exact hb.2.2.1 i _ _ (abs_le.2 hu)
    · have e : (v.1 / (2 * Real.pi), v.2) = (w.1 / (2 * Real.pi), w.2) :=
        (hL v).trans (h.trans (hL w).symm)
      simp only [Prod.mk.injEq, div_left_inj' hπ] at e
      exact Prod.ext e.1 e.2
  · rintro ⟨i, s, u⟩ ⟨hs, hu⟩ ⟨j, s', u'⟩ ⟨hs', hu'⟩ h
    obtain ⟨rfl, rfl, k, hk⟩ := hb.2.2.2.1 i j _ _ _ _ (abs_le.2 hu) (abs_le.2 hu') h
    simp only at hk hs hs'
    have hk0 : k = 0 := by
      have e : s' - s = k * (2 * Real.pi) := by field_simp at hk; linarith
      have hπ2 : (0 : ℝ) < 2 * Real.pi := by positivity
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with h1 | h1
      · have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
        nlinarith [hs'.1, hs.2]
      · have : (1 : ℝ) ≤ k := by exact_mod_cast h1
        nlinarith [hs.1, hs'.2]
    subst hk0
    simp only [Int.cast_zero, add_zero, div_left_inj' hπ] at hk
    subst hk
    rfl

/-- **A level of one annulus as a framed graph in another.**  In suitable signs a level of the
first annulus is a graph over the core of the second, and the vector across the first is, in the
parameters of the second, on the positive side of the graph. -/
theorem exists_aligned_level [T2Space F] {b : Fin n → ℝ × ℝ → F × ℝ}
    {b' : Fin n' → ℝ × ℝ → F × ℝ} (hb : IsBandFamily thickeningModel b)
    (hb' : IsBandFamily thickeningModel b') {i : Fin n} {i' : Fin n'}
    (h : band b i = band b' i') :
    ∃ (κ ε l : ℝ) (φ V : ℝ → ℝ × ℝ), (κ = 1 ∨ κ = -1) ∧ (ε = 1 ∨ ε = -1) ∧ |l| ≤ 1 ∧
      ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ V ∧ (∀ t, φ (t + 1) = ((φ t).1 + 1, (φ t).2)) ∧
      (∀ t, V (t + 1) = V t) ∧ (∀ t, |(φ t).2| ≤ 1) ∧ (∀ t, 0 < (deriv φ t).1) ∧
      (∀ t, 0 < (deriv φ t).1 * (V t).2 - (deriv φ t).2 * (V t).1) ∧
      (∀ t, b i (t, l) = b' i' (κ * (φ t).1, ε * (φ t).2)) ∧
      ∀ t, loopAcross (b i) (t, l) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (fun p => b' i' (κ * p.1, ε * p.2)) (φ t) (V t) := by
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hband : ∀ {k : ℕ} (f : Fin k → ℝ × ℝ → F × ℝ) (j : Fin k),
      band (fun i (p : ℝ × ℝ) => f i (p.1 / (2 * Real.pi), p.2)) j = band f j := fun f j => by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨(p.1 / (2 * Real.pi), p.2), ⟨mem_univ _, hp.2⟩, rfl⟩
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨(p.1 * (2 * Real.pi), p.2), ⟨mem_univ _, hp.2⟩, ?_⟩
      simp [hπ.ne']
  obtain ⟨κ, ε, ψ, hκ, hε, hψ, hcomp, hequi⟩ :=
    (isTwistedBandFamily_scale hb).exists_isStripImmersion (isTwistedBandFamily_scale hb')
      ((hband b i).trans (h.trans (hband b' i').symm))
  have hw : windSign (fun i (p : ℝ × ℝ) => b i (p.1 / (2 * Real.pi), p.2)) i 1 = 1 := by
    have hp : ∀ s u, b i ((s + 2 * Real.pi) / (2 * Real.pi), u) = b i (s / (2 * Real.pi), u) :=
      fun s u => by rw [add_div, div_self hπ.ne']; exact hb.2.1 i _ u
    simp only [windSign, hp, implies_true, if_true]
  simp only [hw, one_mul] at hequi
  obtain ⟨η, hη0, hη1, hpos⟩ := hψ.exists_fst_deriv_pos hequi
  set l := 1 - η with hl
  have hl1 : |l| < 1 := by rw [hl, abs_lt]; constructor <;> linarith
  -- the determinant is positive
  set D := fun p => fderivWithin ℝ ψ (univ ×ˢ Icc (-1 : ℝ) 1) p
  set δ := fun p => (D p (1, 0)).1 * (D p (0, 1)).2 - (D p (1, 0)).2 * (D p (0, 1)).1
  have hδne : ∀ p ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)), δ p ≠ 0 := by
    intro p hp h0
    have hne : ∀ v : ℝ × ℝ, D p v = 0 → v = 0 := fun v hv =>
      hψ.injective_fderivWithin p hp (hv.trans (map_zero _).symm)
    have key : ∀ x y : ℝ, D p (x, y) = x • D p (1, 0) + y • D p (0, 1) := fun x y => by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    have e1 := hne ((D p (0, 1)).2, -(D p (1, 0)).2) (by
      rw [key]
      ext <;> simp [δ] at h0 ⊢ <;> linarith)
    have e2 := hne ((D p (0, 1)).1, -(D p (1, 0)).1) (by
      rw [key]
      ext <;> simp [δ] at h0 ⊢ <;> linarith)
    simp only [Prod.mk_eq_zero, neg_eq_zero] at e1 e2
    simpa using hne (1, 0) (Prod.ext e2.2 e1.2)
  obtain ⟨p₀, hp₀, hp₀pos⟩ : ∃ p₀ ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)), 0 < δ p₀ := by
    have hmem : ∀ s : ℝ, ((s, -1) : ℝ × ℝ) ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) :=
      fun s => ⟨mem_univ _, by simp⟩
    have hder : ∀ s, HasDerivAt (fun t => (ψ (t, -1)).1) (D (s, -1) (1, 0)).1 s := by
      intro s
      have hγ : HasDerivAt (fun t : ℝ => ((t, -1) : ℝ × ℝ)) (1, 0) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s (-1 : ℝ))
      have h1 := (hψ.hasFDerivWithinAt (hmem s)).comp_hasDerivAt s hγ (Eventually.of_forall hmem)
      exact hasFDerivAt_fst.comp_hasDerivAt s h1
    obtain ⟨s₀, -, hs₀⟩ := exists_hasDerivAt_eq_slope (fun t => (ψ (t, -1)).1)
      (fun s => (D (s, -1) (1, 0)).1) hπ (fun t _ => (hder t).continuousAt.continuousWithinAt)
      fun t _ => hder t
    have h1 := congrArg Prod.fst (hequi (0, -1) (by simp))
    simp only [zero_add] at h1
    rw [h1, add_sub_cancel_left, sub_zero, div_self hπ.ne'] at hs₀
    refine ⟨(s₀, -1), hmem s₀, ?_⟩
    show 0 < _ * _ - (D (s₀, -1) (1, 0)).2 * _
    rw [hψ.fderivWithin_bot_snd s₀, hs₀]
    simpa using hψ.fderivWithin_bot_pos s₀
  have hδpos : ∀ p ∈ (univ ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)), 0 < δ p := by
    intro p hp
    by_contra! hle
    have hc : ContinuousOn δ (univ ×ˢ Icc (-1 : ℝ) 1) := by
      have h1 := hψ.continuousOn_fderivWithin_apply (1, 0)
      have h2 := hψ.continuousOn_fderivWithin_apply (0, 1)
      exact ((continuous_fst.comp_continuousOn h1).mul (continuous_snd.comp_continuousOn h2)).sub
        ((continuous_snd.comp_continuousOn h1).mul (continuous_fst.comp_continuousOn h2))
    obtain ⟨q, hq, hq0⟩ := (isPreconnected_univ.prod isPreconnected_Icc).intermediate_value hp hp₀
      hc ⟨hle, hp₀pos.le⟩
    exact hδne q hq hq0
  -- the same map in the parameters of period one
  set Ψ := fun p : ℝ × ℝ =>
    ((ψ (2 * Real.pi * p.1, p.2)).1 / (2 * Real.pi), (ψ (2 * Real.pi * p.1, p.2)).2)
  have hΨ : ∀ p : ℝ × ℝ, |p.2| < 1 → ContDiffAt ℝ ∞ Ψ p := fun p hp => by
    have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ψ (2 * Real.pi * p.1, p.2)) p :=
      ContDiffAt.comp p (hψ.contDiffAt (p := (2 * Real.pi * p.1, p.2)) hp) (by fun_prop)
    exact (h1.fst.div_const _).prodMk h1.snd
  have hΨshift : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → Ψ (p + (1, 0)) = Ψ p + (1, 0) := fun p hp => by
    have h1 := hequi (2 * Real.pi * p.1, p.2) hp
    show ((ψ (2 * Real.pi * (p.1 + 1), p.2 + 0)).1 / (2 * Real.pi),
      (ψ (2 * Real.pi * (p.1 + 1), p.2 + 0)).2) = _
    rw [show 2 * Real.pi * (p.1 + 1) = 2 * Real.pi * p.1 + 2 * Real.pi by ring, add_zero, h1]
    simp [Ψ, add_div]
  have hfd : ∀ t : ℝ, HasFDerivAt Ψ
      ((((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)).comp ((D (2 * Real.pi * t, l)).comp
        (((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)))) (t, l) := fun t => by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => ψ (2 * Real.pi * p.1, p.2))
        ((D (2 * Real.pi * t, l)).comp (((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ))) (t, l) :=
      (hψ.hasFDerivAt (p := (2 * Real.pi * t, l)) hl1).comp (t, l)
        (((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt
    refine ((((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasFDerivAt.comp (t, l) h1).congr_of_eventuallyEq
      (Eventually.of_forall fun p => ?_)
    simp [Ψ, div_eq_inv_mul]
  set φ := fun t : ℝ => Ψ (t, l) with hφdef
  set V := fun t : ℝ => fderiv ℝ Ψ (t, l) (0, 1) with hVdef
  have hφ : ContDiff ℝ ∞ φ := contDiff_iff_contDiffAt.2 fun t =>
    (hΨ (t, l) hl1).comp t (contDiff_id.prodMk contDiff_const).contDiffAt
  have hV : ContDiff ℝ ∞ V := contDiff_iff_contDiffAt.2 fun t =>
    (((hΨ (t, l) hl1).fderiv_right le_rfl).comp t
      (contDiff_id.prodMk contDiff_const).contDiffAt).clm_apply contDiffAt_const
  have hdφ : ∀ t, deriv φ t = fderiv ℝ Ψ (t, l) (1, 0) := fun t =>
    (HasFDerivAt.comp_hasDerivAt (l := Ψ) (f := fun x : ℝ => (x, l)) t
      (hfd t).differentiableAt.hasFDerivAt
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t l))).deriv
  have hagree : ∀ p : ℝ × ℝ, |p.2| ≤ 1 → b' i' (κ * (Ψ p).1, ε * (Ψ p).2) = b i p := fun p hp => by
    have h1 := hcomp (2 * Real.pi * p.1, p.2) hp
    simp only [mul_div_cancel_left₀ _ hπ.ne'] at h1
    rw [← h1]
    simp [Ψ, mul_div_assoc]
  refine ⟨κ, ε, l, φ, V, hκ, hε, hl1.le, hφ, hV, fun t => ?_, fun t => ?_, fun t => ?_,
    fun t => ?_, fun t => ?_, fun t => (hagree (t, l) hl1.le).symm, fun t => ?_⟩
  · show Ψ (t + 1, l) = _
    have := hΨshift (t, l) hl1.le
    rw [show ((t, l) : ℝ × ℝ) + (1, 0) = (t + 1, l) by ext <;> simp] at this
    rw [this]
    ext <;> simp [hφdef]
  · have hev : (fun p => Ψ (p + (1, 0))) =ᶠ[𝓝 (t, l)] fun p => Ψ p + (1, 0) := by
      filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (show |((t, l) : ℝ × ℝ).2| < 1 from hl1)] with p hp
      exact hΨshift p (le_of_lt hp)
    have := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L ((0 : ℝ), (1 : ℝ))) hev.fderiv_eq
    simp only [fderiv_comp_add_right, fderiv_add_const] at this
    show fderiv ℝ Ψ (t + 1, l) (0, 1) = _
    rw [show ((t + 1, l) : ℝ × ℝ) = (t, l) + (1, 0) by ext <;> simp]
    exact this
  · exact hψ.abs_snd_le (p := (2 * Real.pi * t, l)) hl1.le
  · have h1 := hpos (2 * Real.pi * t)
    rw [← fderivWithin_of_mem_nhds (closedStrip_mem_nhds (p := (2 * Real.pi * t, l)) hl1)] at h1
    rw [hdφ, (hfd t).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
    rw [show ((2 * Real.pi, (0 : ℝ)) : ℝ × ℝ) = (2 * Real.pi) • ((1 : ℝ), (0 : ℝ)) by simp,
      map_smul]
    rw [Prod.smul_fst, smul_eq_mul, inv_mul_cancel_left₀ hπ.ne']
    exact h1
  · simp only [hVdef]
    rw [hdφ, (hfd t).fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one,
      mul_zero]
    rw [show ((2 * Real.pi, (0 : ℝ)) : ℝ × ℝ) = (2 * Real.pi) • ((1 : ℝ), (0 : ℝ)) by simp,
      map_smul]
    refine lt_of_lt_of_eq (hδpos (2 * Real.pi * t, l) ⟨mem_univ _, abs_le.1 hl1.le⟩) ?_
    simp only [δ, D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    field_simp
  · have hev : b i =ᶠ[𝓝 (t, l)] (fun p : ℝ × ℝ => b' i' (κ * p.1, ε * p.2)) ∘ Ψ := by
      filter_upwards [(isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (show |((t, l) : ℝ × ℝ).2| < 1 from hl1)] with p hp
      exact (hagree p (le_of_lt hp)).symm
    have hsg : ContMDiff 𝓘(ℝ, ℝ × ℝ) thickeningModel ∞
        fun p : ℝ × ℝ => b' i' (κ * p.1, ε * p.2) :=
      (hb'.1 i').comp (ContDiff.contMDiff (by fun_prop))
    show mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (b i) (t, l) (0, 1) = _
    rw [hev.mfderiv_eq, mfderiv_comp (t, l) (hsg.mdifferentiableAt (by simp))
      (hfd t).differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv]
    rfl

/-- **The framed cores of two parametrisations of one system of annuli** are joined by motions
inside it, up to numbering and direction. -/
theorem exists_loopMoves_of_bandSet_eq [T2Space F] {c : Fin n → ℝ × ℝ → F × ℝ}
    {c' : Fin n' → ℝ × ℝ → F × ℝ} (hc : IsBandFamily thickeningModel c)
    (hc' : IsBandFamily thickeningModel c') (he : bandSet c = bandSet c')
    {loop : Fin n → ℝ → FramedPoint F} {loop' : Fin n' → ℝ → FramedPoint F}
    (hloop : IsFramedLinkBand loop) (hl0 : ∀ i t, (loop i t).proj = c i (t, 0))
    (hlw : ∀ i t, LinearIndependent ℝ
      ![loopVel (c i) (t, 0), loopAcross (c i) (t, 0), (loop i t).vector])
    (hl' : IsFramedLinkBand loop') (hl0' : ∀ i t, (loop' i t).proj = c' i (t, 0))
    (hlw' : ∀ i t, LinearIndependent ℝ
      ![loopVel (c' i) (t, 0), loopAcross (c' i) (t, 0), (loop' i t).vector]) :
    ∃ (e : Fin n ≃ Fin n') (r : Fin n → Bool), Relation.EqvGen (LoopMove (bandSet c)) loop
      fun i t => loop' (e i) (if r i then -t else t) := by
  obtain ⟨e, he'⟩ : ∃ e : Fin n ≃ Fin n', ∀ i, band c i = band c' (e i) := by
    refine FinitePieces.exists_equiv hc.isConnected_band (fun i => (hc.isCompact_band i).isClosed)
      hc.pairwise_disjoint_band hc'.isConnected_band (fun i => (hc'.isCompact_band i).isClosed)
      hc'.pairwise_disjoint_band ?_
    rw [← bandSet_eq_iUnion, ← bandSet_eq_iUnion, he]
  choose κ ε l φ V hκ hε hl hφ hV hφ1 hV1 habs hφpos hdet hlev hacr using
    fun i => exists_aligned_level hc hc' (he' i)
  refine ⟨e, fun i => decide (κ i = -1), ?_⟩
  -- the second family in signs
  set b : Fin n → ℝ × ℝ → F × ℝ := fun i p => c' (e i) (κ i * p.1, ε i * p.2) with hbdef
  have hκ0 : ∀ i, κ i ≠ 0 := fun i => by rcases hκ i with h | h <;> simp [h]
  have hε0 : ∀ i, ε i ≠ 0 := fun i => by rcases hε i with h | h <;> simp [h]
  have habsε : ∀ i y, |ε i * y| = |y| := fun i y => by
    rcases hε i with h | h <;> simp [h]
  let R : Fin n → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun i =>
    (κ i • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ε i • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hbd : ∀ i p v, (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (b i) p v : Vec3) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (c' (e i)) (κ i * p.1, ε i * p.2)
        (κ i * v.1, ε i * v.2) := fun i p v => by
    have h := ((show MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) thickeningModel (c' (e i)) (R i p) from
      (hc'.1 _).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        (R i).hasFDerivAt.hasMFDerivAt).mfderiv
    exact DFunLike.congr_fun h v
  have hb : IsBandFamily thickeningModel b := by
    refine ⟨fun i => (hc'.1 _).comp (R i).contDiff.contMDiff, fun i s t => ?_, fun i s t ht => ?_,
      fun i j s t s' t' ht ht' h => ?_, fun i s t ht => hc'.2.2.2.2 _ _ _ (by rw [habsε]; exact ht)⟩
    · show c' (e i) (κ i * (s + 1), ε i * t) = c' (e i) (κ i * s, ε i * t)
      rcases hκ i with h | h <;> rw [h]
      · rw [one_mul, one_mul]
        exact hc'.2.1 _ _ _
      · rw [show (-1 : ℝ) * (s + 1) = -1 * s + ((-1 : ℤ) : ℝ) by push_cast; ring]
        exact hc'.apply_add_int _ _ _ _
    · intro v w hvw
      rw [hbd, hbd] at hvw
      have hq := hc'.2.2.1 (e i) (κ i * s) (ε i * t) (by rw [habsε]; exact ht) hvw
      exact Prod.ext (mul_left_cancel₀ (hκ0 i) (congrArg Prod.fst hq))
        (mul_left_cancel₀ (hε0 i) (congrArg Prod.snd hq))
    · obtain ⟨hij, h2, k, hk⟩ := hc'.2.2.2.1 _ _ _ _ _ _ (by rw [habsε]; exact ht)
        (by rw [habsε]; exact ht') h
      obtain rfl := e.injective hij
      refine ⟨rfl, mul_left_cancel₀ (hε0 i) h2, ?_⟩
      rcases hκ i with h | h <;> rw [h] at hk
      · exact ⟨k, by linarith⟩
      · exact ⟨-k, by push_cast; linarith⟩
  have hbK : bandSet b = bandSet c := by
    rw [he]
    ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨e i, _, _, by rw [habsε]; exact ht, rfl⟩
    · rintro ⟨j, s, t, ht, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective j
      refine ⟨i, κ i * s, ε i * t, by rw [habsε]; exact ht, ?_⟩
      show c' (e i) (κ i * (κ i * s), ε i * (ε i * t)) = _
      rcases hκ i with h | h <;> rcases hε i with h' | h' <;> simp [h, h']
  have hφfst : ∀ i t, HasDerivAt (fun x => (φ i x).1) (deriv (φ i) t).1 t := fun i t => by
    have h := ((hφ i).differentiable (by simp) t).hasDerivAt
    exact hasFDerivAt_fst.comp_hasDerivAt t h
  -- fields
  have hcI : ∀ {k : ℕ} {g : Fin k → ℝ × ℝ → F × ℝ}, IsBandFamily thickeningModel g →
      ∀ (j : Fin k) (γ W : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ ∞ γ → ContDiff ℝ ∞ W →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞ (fun q => (⟨g j (γ q),
        mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (g j) (γ q) (W q)⟩ : FramedPoint F))
        (Icc 0 1 ×ˢ univ) := by
    intro k g hg j γ W hγ hW
    have h := contMDiffOn_field (hg.1 j).contMDiffOn uniqueDiffOn_univ hγ.contDiffOn hW.contDiffOn
      (D := Icc 0 1 ×ˢ univ) (mapsTo_univ _ _)
    simpa only [mfderivWithin_univ] using h
  have hloopX : ∀ {k : ℕ} {g : ℝ × ℝ → F × ℝ} {L : Fin k → ℝ → FramedPoint F}
      (hL : IsFramedLinkBand L) (j : Fin k) (σ : ℝ → ℝ), ContDiff ℝ ∞ σ →
      (∀ t, (L j (σ t)).proj = g (t, 0)) →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) thickeningModel.tangent ∞
        (fun q : ℝ × ℝ => (⟨g (q.2, 0), (L j (σ q.2)).vector⟩ : FramedPoint F))
        (Icc 0 1 ×ˢ univ) := by
    intro k g L hL j σ hσ hg0
    refine (((hL.smooth j).comp (hσ.comp contDiff_snd).contMDiff).contMDiffOn).congr
      fun q _ => framedPoint_ext (hg0 q.2).symm rfl
  have hzero : ∀ (t : ℝ), deriv (fun x : ℝ => ((x, 0) : ℝ × ℝ)) t = (1, 0) := fun t =>
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))).deriv
  -- the framing becomes the vector across
  let L₁ : Fin n → ℝ → FramedPoint F := fun i t => ⟨c i (t, 0), loopAcross (c i) (t, 0)⟩
  let L₂ : Fin n → ℝ → FramedPoint F := fun i t => ⟨c i (t, l i), loopAcross (c i) (t, l i)⟩
  let L₃ : Fin n → ℝ → FramedPoint F := fun i t => ⟨b i (φ i t), loopAcross (b i) (φ i t)⟩
  let L₄ : Fin n → ℝ → FramedPoint F := fun i t => ⟨b i (t, 0), loopAcross (b i) (t, 0)⟩
  have h01 : LoopMove (bandSet c) loop L₁ := by
    refine loopMove_of_graphs hc rfl (p := fun _ q => (q.2, 0))
      (X := fun i q => (1 - q.1) • (loop i q.2).vector + q.1 • loopAcross (c i) (q.2, 0))
      (fun i => contDiff_snd.prodMk contDiff_const) (fun i x hx => ?_) (fun i u _ t => rfl)
      (fun i u _ t => ?_) (fun i u _ t => by simp) (fun i u _ t => by simp) (fun i u hu t => ?_)
      (fun i t => ⟨hl0 i t, segment_zero _ _⟩) fun i t => ⟨rfl, segment_one _ _⟩
    · exact contMDiffWithinAt_smul_add_smul
        (hloopX hloop i id contDiff_id (fun t => hl0 i t) x hx)
        (hcI hc i (fun q => (q.2, 0)) (fun _ => (0, 1)) (contDiff_snd.prodMk contDiff_const)
          contDiff_const x hx)
        ((contDiff_const.sub contDiff_fst).contMDiff x).contMDiffWithinAt
        (contDiff_fst.contMDiff x).contMDiffWithinAt
    · show _ • (loop i (t + 1)).vector + _ • loopAcross (c i) (t + 1, 0) = _
      rw [hloop.periodic i t]
      exact congrArg (fun w => _ + u • w) (mfderiv_band_add_one (hc.1 i) (hc.2.1 i) (t, 0) _)
    · simp only [hzero]
      have := linearIndependent_plane (hlw i t) (v := ((1 : ℝ), (0 : ℝ))) (w := ((0 : ℝ), u))
        (z := 1 - u) (by simp) (by
          by_cases hu0 : u = 0
          · exact Or.inr (by simp [hu0])
          · exact Or.inl (by simpa using hu0))
      simpa [add_comm] using this
  have h12 : LoopMove (bandSet c) L₁ L₂ := by
    refine loopMove_of_graphs hc rfl (p := fun i q => (q.2, q.1 * l i))
      (X := fun i q => loopAcross (c i) (q.2, q.1 * l i))
      (fun i => contDiff_snd.prodMk (contDiff_fst.mul contDiff_const))
      (fun i => hcI hc i _ (fun _ => (0, 1)) (contDiff_snd.prodMk (contDiff_fst.mul contDiff_const))
        contDiff_const)
      (fun i u _ t => rfl) (fun i u _ t => mfderiv_band_add_one (hc.1 i) (hc.2.1 i) (t, u * l i) _)
      (fun i u _ t => by simp) (fun i u hu t => ?_) (fun i u hu t => ?_)
      (fun i t => ⟨by simp [L₁], by simp [L₁, FramedPoint.vector]⟩)
      fun i t => ⟨by simp [L₂], by simp [L₂, FramedPoint.vector]⟩
    · simp only [abs_mul, abs_of_nonneg hu.1]
      exact mul_le_one₀ hu.2 (abs_nonneg _) (hl i)
    · have habs' : |u * l i| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hu.1]; exact mul_le_one₀ hu.2 (abs_nonneg _) (hl i)
      refine linearIndependent_loop (hc.2.2.1 i t (u * l i) habs') (w := ((0 : ℝ), (1 : ℝ))) ?_
      simp only
      rw [((hasDerivAt_id' t).prodMk (hasDerivAt_const t (u * l i))).deriv]
      simp
  have hacr' : ∀ i t, loopAcross (c i) (t, l i) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (b i) (φ i t) (V i t) := hacr
  have hdφ : ∀ i t, deriv (fun x => φ i x) t = deriv (φ i) t := fun i t => rfl
  have h23 : LoopMove (bandSet c) L₂ L₃ := by
    refine loopMove_of_graphs hb hbK (p := fun i q => φ i q.2)
      (X := fun i q => mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (b i) (φ i q.2)
        ((1 - q.1) • V i q.2 + q.1 • ((0 : ℝ), (1 : ℝ))))
      (fun i => (hφ i).comp contDiff_snd)
      (fun i => hcI hb i _ _ ((hφ i).comp contDiff_snd)
        (((contDiff_const.sub contDiff_fst).smul ((hV i).comp contDiff_snd)).add
          (contDiff_fst.smul contDiff_const)))
      (fun i u _ t => hφ1 i t) (fun i u _ t => ?_) (fun i u _ t => ?_)
      (fun i u _ t => habs i t) (fun i u hu t => ?_)
      (fun i t => ⟨hlev i t, by simpa [L₂, FramedPoint.vector] using hacr' i t⟩)
      fun i t => ⟨rfl, ?_⟩
    · simp only [hV1]
      exact (congrArg (fun q => (mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (b i) q
          ((1 - u) • V i t + u • ((0 : ℝ), (1 : ℝ))) : Vec3)) (hφ1 i t)).trans
        (mfderiv_band_add_one (hb.1 i) (hb.2.1 i) (φ i t) _)
    · simp only [(hφfst i t).deriv]
      exact hφpos i t
    · refine linearIndependent_loop (hb.2.2.1 i _ _ (habs i t)) (ne_of_gt ?_)
      simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, mul_zero,
        add_zero, mul_one]
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simpa using hdet i t
      · nlinarith [mul_pos hu0 (hφpos i t), mul_nonneg (sub_nonneg.2 hu.2) (hdet i t).le]
    · show loopAcross (b i) (φ i t) = mfderiv 𝓘(ℝ, ℝ × ℝ) thickeningModel (b i) (φ i t)
        ((1 - (1 : ℝ)) • V i t + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)))
      rw [show (1 - (1 : ℝ)) • V i t + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) = ((0 : ℝ), (1 : ℝ)) by simp]
      rfl
  have h34 : LoopMove (bandSet c) L₃ L₄ := by
    have hd : ∀ i (u t : ℝ), HasDerivAt
        (fun x => ((1 - u) * (φ i x).1 + u * x, (1 - u) * (φ i x).2))
        (((1 - u) * (deriv (φ i) t).1 + u * 1, (1 - u) * (deriv (φ i) t).2)) t := fun i u t => by
      have h1 := ((hφ i).differentiable (by simp) t).hasDerivAt
      exact (((hasFDerivAt_fst.comp_hasDerivAt t h1).const_mul (1 - u)).add
        ((hasDerivAt_id t).const_mul u)).prodMk
        ((hasFDerivAt_snd.comp_hasDerivAt t h1).const_mul (1 - u))
    have hle : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, |(1 - u) * (φ i t).2| ≤ 1 := fun i u hu t => by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hu.2)]
      exact mul_le_one₀ (by linarith [hu.1]) (abs_nonneg _) (habs i t)
    have hsm : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ =>
        (((1 - q.1) * (φ i q.2).1 + q.1 * q.2, (1 - q.1) * (φ i q.2).2) : ℝ × ℝ) := fun i => by
      have := hφ i
      fun_prop
    refine loopMove_of_graphs hb hbK
      (p := fun i q => ((1 - q.1) * (φ i q.2).1 + q.1 * q.2, (1 - q.1) * (φ i q.2).2))
      (X := fun i q => loopAcross (b i)
        ((1 - q.1) * (φ i q.2).1 + q.1 * q.2, (1 - q.1) * (φ i q.2).2)) hsm
      (fun i => hcI hb i _ (fun _ => (0, 1)) (hsm i) contDiff_const)
      (fun i u _ t => ?_) (fun i u _ t => ?_) (fun i u hu t => ?_)
      (fun i u hu t => hle i u hu t) (fun i u hu t => ?_)
      (fun i t => ⟨by simp [L₃], by simp [L₃, FramedPoint.vector]⟩)
      fun i t => ⟨by simp [L₄], by simp [L₄, FramedPoint.vector]⟩
    · simp only [hφ1]
      ext <;> simp
      ring
    · simp only [hφ1]
      rw [show (1 - u) * ((φ i t).1 + 1) + u * (t + 1) = (1 - u) * (φ i t).1 + u * t + 1 by ring]
      exact mfderiv_band_add_one (hb.1 i) (hb.2.1 i) (_, _) _
    · simp only
      have hh : HasDerivAt (fun x => (1 - u) * (φ i x).1 + u * x)
          ((1 - u) * (deriv (φ i) t).1 + u * 1) t :=
        ((hφfst i t).const_mul (1 - u)).add ((hasDerivAt_id' t).const_mul u)
      rw [hh.deriv]
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simpa using hφpos i t
      · nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (hφpos i t).le]
    · refine linearIndependent_loop (hb.2.2.1 i _ _ (hle i u hu t))
        (w := ((0 : ℝ), (1 : ℝ))) ?_
      simp only [(hd i u t).deriv]
      simp only [mul_one, mul_zero, sub_zero]
      rcases eq_or_lt_of_le hu.1 with rfl | hu0
      · simpa using (hφpos i t).ne'
      · exact (by nlinarith [mul_nonneg (sub_nonneg.2 hu.2) (hφpos i t).le] : (0 : ℝ) < _).ne'
  have h54 : LoopMove (bandSet c)
      (fun i t => loop' (e i) (if decide (κ i = -1) then -t else t)) L₄ := by
    have hturn : ∀ i (t : ℝ), (if decide (κ i = -1) then -t else t) = κ i * t := fun i t => by
      rcases hκ i with h | h <;> rw [h] <;> norm_num
    simp only [hturn]
    refine loopMove_of_graphs hb hbK (p := fun _ q => (q.2, 0))
      (X := fun i q => (1 - q.1) • (loop' (e i) (κ i * q.2)).vector +
        q.1 • loopAcross (b i) (q.2, 0))
      (fun i => contDiff_snd.prodMk contDiff_const) (fun i x hx => ?_) (fun i u _ t => rfl)
      (fun i u _ t => ?_) (fun i u _ t => by simp) (fun i u _ t => by simp) (fun i u hu t => ?_)
      (fun i t => ⟨by simp [hbdef, hl0'], segment_zero _ _⟩)
      fun i t => ⟨rfl, segment_one _ _⟩
    · exact contMDiffWithinAt_smul_add_smul
        (hloopX hl' (e i) (fun t => κ i * t) (contDiff_const.mul contDiff_id)
          (fun t => by simp [hbdef, hl0']) x hx)
        (hcI hb i (fun q => (q.2, 0)) (fun _ => (0, 1)) (contDiff_snd.prodMk contDiff_const)
          contDiff_const x hx)
        ((contDiff_const.sub contDiff_fst).contMDiff x).contMDiffWithinAt
        (contDiff_fst.contMDiff x).contMDiffWithinAt
    · show _ • (loop' (e i) (κ i * (t + 1))).vector + _ • loopAcross (b i) (t + 1, 0) = _
      have hper : loop' (e i) (κ i * (t + 1)) = loop' (e i) (κ i * t) := by
        rcases hκ i with h | h <;> rw [h]
        · rw [one_mul, one_mul]; exact hl'.periodic _ _
        · rw [show (-1 : ℝ) * t = -1 * (t + 1) + 1 by ring]; exact (hl'.periodic _ _).symm
      rw [hper]
      exact congrArg (fun w => _ + u • w) (mfderiv_band_add_one (hb.1 i) (hb.2.1 i) (t, 0) _)
    · simp only [hzero]
      have e1 : loopVel (b i) (t, 0) = κ i • loopVel (c' (e i)) (κ i * t, 0) :=
        (hbd i (t, 0) ((1 : ℝ), (0 : ℝ))).trans ((loop_apply _ _ _).trans (by simp; rfl))
      have e2 : loopAcross (b i) (t, 0) = ε i • loopAcross (c' (e i)) (κ i * t, 0) :=
        (hbd i (t, 0) ((0 : ℝ), (1 : ℝ))).trans ((loop_apply _ _ _).trans (by simp; rfl))
      have := linearIndependent_plane (hlw' (e i) (κ i * t)) (v := (κ i, (0 : ℝ)))
        (w := ((0 : ℝ), u * ε i)) (z := 1 - u) (by simp [hκ0 i]) (by
          by_cases hu0 : u = 0
          · exact Or.inr (by simp [hu0])
          · exact Or.inl (by simp [hu0, hκ0 i, hε0 i]))
      simpa [e1, e2, smul_smul, add_comm] using this
  exact .trans _ _ _ (.rel _ _ h01) <| .trans _ _ _ (.rel _ _ h12) <|
    .trans _ _ _ (.rel _ _ h23) <| .trans _ _ _ (.rel _ _ h34) (.symm _ _ (.rel _ _ h54))

end Skein.MarkedBridge
