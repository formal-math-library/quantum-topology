/-
Families of paths of almost complex structures that join two paths, and their holomorphic strips.
-/
import Canon.FloerAnalysis.Continuation
import Canon.FloerAnalysis.DiskRegularity
import Canon.Lemmas.FloerAnalysis.GLUB.DiscInChart
import Canon.Lemmas.FloerAnalysis.TR.PathFamily

/-!
# The setting of continuation

For the continuation map between the complexes of two paths `J₀`, `J₁` of almost complex
structures one takes a path `K t` for every time `t`, smooth in `t`, `s` and the point together,
equal to `J₀` for `t ≤ -T` and to `J₁` for `T ≤ t`, and counts the Whitney disks that satisfy
`∂u/∂s + K_t(s) ∂u/∂t = 0` on the strip.  At each time the equation is that of a path, so the
pointwise lemmas about paths apply to `K t` at the points of time `t`.

## Main definitions

* `FloerAnalysis.Continuation.IsPathJoining K J₀ J₁ T`: the hypotheses on the family.
* `FloerAnalysis.Continuation.pointFamily K`: the family as one that depends on the point of the
  strip.
* `FloerAnalysis.Continuation.discs K Tα Tβ x y φ`: the disks of a class that solve the equation.

## Main results

* `FloerAnalysis.Continuation.IsPathJoining.isAlmostComplexFamily`: the family is a family of
  almost complex structures over the strip.
* `FloerAnalysis.Continuation.mem_discs_iff`: the disks through their strip forms.
-/

open Set Filter Complex
open scoped Manifold ContDiff Topology Real

open HeegaardFloer (diskExtension stripMap stripInv stripCoordinate EndomorphismPath
  IsAlmostComplexPath IsWhitneyDisk WhitneyClass)
open HeegaardFloer.PathCoefficients (coefficients)

noncomputable section

namespace FloerAnalysis.Continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The paths `K t` of almost complex structures are smooth in `t`, `s` and the point together,
are `J₀` for `t ≤ -T` and `J₁` for `T ≤ t`. -/
structure IsPathJoining (K : ℝ → EndomorphismPath 𝓘(ℝ, E) X) (J₀ J₁ : EndomorphismPath 𝓘(ℝ, E) X)
    (T : ℝ) : Prop where
  isPath : ∀ t, IsAlmostComplexPath 𝓘(ℝ, E) (K t)
  eq_bot : ∀ t ≤ -T, K t = J₀
  eq_top : ∀ t, T ≤ t → K t = J₁
  contDiffOn : ∀ x₀ : X, ContDiffOn ℝ ∞ (fun a : ℝ × (ℝ × E) => coefficients (K a.1) x₀ a.2)
    (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₀).target))

/-- A family of paths read as a family of fields that depends on the point `(s, t)` of the
strip. -/
def pointFamily (K : ℝ → EndomorphismPath 𝓘(ℝ, E) X) :
    ℝ × ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  fun z => K z.2 z.1

/-- The disks in the class `φ` that solve the continuation equation of the family `K`. -/
abbrev discs (K : ℝ → EndomorphismPath 𝓘(ℝ, E) X) (Tα Tβ : Set X) (x y : X)
    (φ : WhitneyClass Tα Tβ x y) : Set C(Metric.closedBall (0 : ℂ) 1, X) :=
  continuationModuli 𝓘(ℝ, E) (fun s t => K t s) Tα Tβ x y φ

variable {K : ℝ → EndomorphismPath 𝓘(ℝ, E) X} {J₀ J₁ : EndomorphismPath 𝓘(ℝ, E) X} {T : ℝ}

/-- A joining family is a smooth family of almost complex structures over the strip. -/
theorem IsPathJoining.isAlmostComplexFamily (h : IsPathJoining K J₀ J₁ T) :
    IsAlmostComplexFamily 𝓘(ℝ, E) fun s t => K t s := by
  refine ⟨fun s hs t p v => (h.isPath t).1 s hs p v, ?_⟩
  have h1 := contMDiffOn_of_coefficients (U := (univ : Set ℝ)) (J := K) h.contDiffOn
  have hs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, ℝ) ∞
      fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, E) X => a.1.1 :=
    (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.comp contMDiff_fst
  have ht : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, E).tangent) 𝓘(ℝ, ℝ) ∞
      fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, E) X => a.1.2 :=
    (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ)).contMDiff.comp contMDiff_fst
  exact h1.comp (ht.prodMk (hs.prodMk contMDiff_snd)).contMDiffOn
    fun a ha => ⟨mem_univ _, ha.1.1, mem_univ _⟩

/-- The time of the image of a point of the open strip is its imaginary part. -/
theorem stripTime_stripMap {w : ℂ} (hw : w.re ∈ Ioo (0 : ℝ) 1) :
    stripTime (stripMap w) = w.im := by
  have h := HeegaardFloer.halfPlanePoint_stripMap
    (HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hw.1.le hw.2.le)
  rw [HeegaardFloer.halfPlanePoint] at h
  rw [stripTime, h, Complex.norm_exp, Real.log_exp]
  have h0 : (π * I * w).re = -(π * w.im) := by simp
  rw [h0, neg_neg, mul_div_cancel_left₀ _ Real.pi_ne_zero]

variable {u : C(Metric.closedBall (0 : ℂ) 1, X)}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A disk that solves the continuation equation satisfies the flat equation on the open strip. -/
theorem flat_equation (hK : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      K t s x (K t s x v) = -v)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) (Metric.ball 0 1))
    (heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z Complex.I =
        K (stripTime z) (stripCoordinate z) (diskExtension u z)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z (1 : ℂ)))
    {p : ℝ × ℝ} (hp : p.1 ∈ Ioo (0 : ℝ) 1) :
    GLUB.flatDeriv (stripForm u) p (1, 0) +
      GLUB.flatPath (K p.2) p.1 (stripForm u p) (GLUB.flatDeriv (stripForm u) p (0, 1)) = 0 := by
  set w : ℂ := Complex.equivRealProdCLM.symm p with hw
  have hre : w.re = p.1 := StripDisc.re_equivRealProdCLM_symm p
  have him : w.im = p.2 := StripDisc.im_equivRealProdCLM_symm p
  have hwI : w.re ∈ Ioo (0 : ℝ) 1 := hre.symm ▸ hp
  have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hwI.1.le hwI.2.le
  have hz := StripDisc.stripMap_mem_ball hwI
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (stripMap w) :=
    (hsm.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have heq' := heq _ hz
  rw [StripDisc.stripCoordinate_stripMap hwI, stripTime_stripMap hwI, hre, him] at heq'
  have hhd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u ∘ stripMap) w :=
    hd.comp w ((StripDisc.contDiffAt_stripMap (n := 1) hE).differentiableAt
      one_ne_zero).mdifferentiableAt
  have hJp := hK p.2 p.1 (Ioo_subset_Icc_self hp) (diskExtension u (stripMap w))
  have hL : GLUB.flatDeriv (diskExtension u ∘ stripMap) w Complex.I =
      GLUB.flatPath (K p.2) p.1 (diskExtension u (stripMap w))
        (GLUB.flatDeriv (diskExtension u ∘ stripMap) w (1 : ℂ)) :=
    HeegaardFloer.mfderiv_comp_I_eq hJp hd (HeegaardFloer.hasDerivAt_stripMap hE) heq'
  have hx : stripForm u p = diskExtension u (stripMap w) := StripDisc.stripForm_eq u p
  rw [GLUB.flatDeriv_stripForm hhd, GLUB.flatDeriv_stripForm hhd, hx, ← hw]
  simp only [Complex.equivRealProdCLM_symm_apply, Complex.ofReal_one, Complex.ofReal_zero,
    zero_mul, add_zero, one_mul, zero_add]
  have h2 : ∀ v : E, GLUB.flatPath (K p.2) p.1 (diskExtension u (stripMap w))
      (GLUB.flatPath (K p.2) p.1 (diskExtension u (stripMap w)) v) = -v := hJp
  rw [hL, h2, add_neg_cancel]

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- A disk whose strip form is smooth inside and satisfies the flat equation solves the
continuation equation. -/
theorem equation_of_flat_equation
    (hK : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E) x),
      K t s x (K t s x v) = -v)
    (hsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (stripForm u) (Ioo (0 : ℝ) 1 ×ˢ univ))
    (heq : ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → GLUB.flatDeriv (stripForm u) p (1, 0) +
      GLUB.flatPath (K p.2) p.1 (stripForm u p) (GLUB.flatDeriv (stripForm u) p (0, 1)) = 0) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) (Metric.ball 0 1) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z Complex.I =
          K (stripTime z) (stripCoordinate z) (diskExtension u z)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) z (1 : ℂ)) := by
  set g : ℂ → ℝ × ℝ := fun z => Complex.equivRealProdCLM (stripInv z) with hg
  have hmem : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun z hz =>
    ⟨⟨HeegaardFloer.re_stripInv_pos (mem_ball_zero_iff.1 hz),
      HeegaardFloer.re_stripInv_lt_one (mem_ball_zero_iff.1 hz)⟩, mem_univ _⟩
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension u) (Metric.ball 0 1) := by
    refine (hsm.comp ?_ fun z hz => hmem z hz).congr (f := stripForm u ∘ g) fun z hz => ?_
    · refine (ContDiffOn.contMDiffOn fun z hz => ?_)
      have hn := mem_ball_zero_iff.1 hz
      exact (Complex.equivRealProdCLM.contDiff.contDiffAt.comp z
        (StripDisc.contDiffAt_stripInv (fun h => by simp [h] at hn)
          (Or.inr (HeegaardFloer.im_halfPlanePoint_pos hn).ne'))).contDiffWithinAt
    · simp only [hg, Function.comp_apply, StripDisc.stripForm_eq,
        ContinuousLinearEquiv.symm_apply_apply,
        HeegaardFloer.stripMap_stripInv (mem_ball_zero_iff.1 hz)]
  refine ⟨hsmooth, fun z hz => ?_⟩
  have hp := (hmem z hz).1
  have heq' := heq (g z) hp
  set w := stripInv z with hwdef
  have hwz : stripMap w = z := HeegaardFloer.stripMap_stripInv (mem_ball_zero_iff.1 hz)
  have hwI : w.re ∈ Ioo (0 : ℝ) 1 := by simpa [hg] using hp
  have hE := HeegaardFloer.exp_pi_I_mul_add_I_ne_zero hwI.1.le hwI.2.le
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (stripMap w) :=
    hwz.symm ▸ (hsmooth.contMDiffAt (Metric.isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp)
  have hhd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u ∘ stripMap) w :=
    hd.comp w ((StripDisc.contDiffAt_stripMap (n := 1) hE).differentiableAt
      one_ne_zero).mdifferentiableAt
  have hsymm : Complex.equivRealProdCLM.symm (g z) = w :=
    Complex.equivRealProdCLM.symm_apply_apply w
  have hhd' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u ∘ stripMap)
      (Complex.equivRealProdCLM.symm (g z)) := hsymm.symm ▸ hhd
  rw [GLUB.flatDeriv_stripForm hhd', GLUB.flatDeriv_stripForm hhd',
    StripDisc.stripForm_eq, hsymm] at heq'
  simp only [Complex.equivRealProdCLM_symm_apply, Complex.ofReal_one, Complex.ofReal_zero,
    zero_mul, add_zero, one_mul, zero_add] at heq'
  have hre : (g z).1 = w.re := by simp [hg, hwdef]
  have him : (g z).2 = w.im := by simp [hg, hwdef]
  rw [hre, him] at heq'
  have hIcc : w.re ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hwI
  have hJw := hK w.im w.re hIcc (diskExtension u (stripMap w))
  set a : E := GLUB.flatDeriv (diskExtension u ∘ stripMap) w (1 : ℂ)
  set b : E := GLUB.flatDeriv (diskExtension u ∘ stripMap) w Complex.I
  have hb : b = GLUB.flatPath (K w.im) w.re (diskExtension u (stripMap w)) a := by
    have h1 : a = -GLUB.flatPath (K w.im) w.re (diskExtension u (stripMap w)) b :=
      eq_neg_of_add_eq_zero_left heq'
    rw [h1, map_neg]
    exact ((congrArg Neg.neg (hJw b)).trans (neg_neg b)).symm
  have key := HeegaardFloer.mfderiv_I_eq_of_comp (I := 𝓘(ℝ, E)) hJw hd
    (HeegaardFloer.hasDerivAt_stripMap hE) (HeegaardFloer.deriv_stripMap_ne_zero hE) hb
  rw [← StripDisc.stripCoordinate_stripMap hwI, ← stripTime_stripMap hwI, hwz] at key
  exact key

/-- **The disks through their strip forms.** -/
theorem mem_discs_iff (h : IsPathJoining K J₀ J₁ T) {Tα Tβ : Set X} {x y : X}
    {φ : WhitneyClass Tα Tβ x y} :
    u ∈ discs K Tα Tβ x y φ ↔
      ∃ hw : IsWhitneyDisk Tα Tβ x y u, Quot.mk _ ⟨u, hw⟩ = φ ∧
        ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ (stripForm u) (Ioo (0 : ℝ) 1 ×ˢ univ) ∧
        ∀ p : ℝ × ℝ, p.1 ∈ Ioo (0 : ℝ) 1 → GLUB.flatDeriv (stripForm u) p (1, 0) +
          GLUB.flatPath (K p.2) p.1 (stripForm u p)
            (GLUB.flatDeriv (stripForm u) p (0, 1)) = 0 := by
  constructor
  · rintro ⟨-, hw, hφ, hsm, heq⟩
    exact ⟨hw, hφ, StripDisc.contMDiffOn_stripForm hsm,
      fun p hp => flat_equation (fun t => (h.isPath t).1) hsm heq hp⟩
  · rintro ⟨hw, hφ, hsm, heq⟩
    exact ⟨h.isAlmostComplexFamily, hw, hφ,
      equation_of_flat_equation (fun t => (h.isPath t).1) hsm heq⟩

end FloerAnalysis.Continuation
