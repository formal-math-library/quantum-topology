/-
Cauchy-Riemann equations on a surface in a half disc.
-/
import Canon.Lemmas.Analysis.HolomorphicDisc.Differential
import Canon.Lemmas.BareCurves.CurveFamily
import Canon.Lemmas.BareCurves.CurveFamily.Patch
import Canon.Lemmas.BareCurves.Linear.FamilyEquation

/-!
# Cauchy-Riemann equations in a half disc

The equation `dz + J (p, z) dz j + b (p, z) = 0` on a surface, written in the half disc at a point.

## Main definitions

* `BareCurves.patchTerm`: its left side.
* `BareCurves.patchSymbol`: the complex antilinear part of the left side.

## Main results

* `BareCurves.contDiffOn_patchSymbol`: the equation is smooth in all variables.
* `BareCurves.familyTerm_eq_zero`: near the standard structures, the antilinear part is enough.
* `BareCurves.exists_linearTerm_eq`: the linearised equation.
-/

open Metric Set SkeinCount ContinuousLinearMap
open scoped Manifold ContDiff Topology

noncomputable section

namespace BareCurves

/-- The linear maps `(a, r) ↦ a ζ + J a τ + r b`. -/
def termOf {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ζ τ : ℂ) (J : F →L[ℝ] F) (b : F) :
    (ℂ →L[ℝ] F) × ℝ →L[ℝ] F :=
  apply ℝ F ζ ∘L fst ℝ _ _ + J ∘L apply ℝ F τ ∘L fst ℝ _ _ + (snd ℝ _ ℝ).smulRight b

set_option maxSynthPendingDepth 3 in
theorem contDiffOn_termOf {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ζ : ℂ) {s : Set X} {τ : X → ℂ} {J : X → F →L[ℝ] F}
    {b : X → F} (hτ : ContDiffOn ℝ ∞ τ s) (hJ : ContDiffOn ℝ ∞ J s) (hb : ContDiffOn ℝ ∞ b s) :
    ContDiffOn ℝ ∞ (fun x => termOf ζ (τ x) (J x) (b x)) s :=
  (contDiffOn_const.add (hJ.clm_comp (((apply ℝ F).contDiff.comp_contDiffOn hτ).clm_comp
    contDiffOn_const))).add ((smulRightL ℝ _ F (snd ℝ (ℂ →L[ℝ] F) ℝ)).contDiff.comp_contDiffOn hb)

theorem fderiv_apply_apply {X F G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {c : X → F →L[ℝ] G} {x : X} (hc : DifferentiableAt ℝ c x) (v : X) (e : F) :
    fderiv ℝ c x v e = fderiv ℝ (fun x => c x e) x v := by
  rw [fderiv_clm_apply hc (differentiableAt_const e)]
  simp

/-- The derivative of `A s (g s)` at a zero of `g`. -/
theorem hasDerivAt_clm_apply_of_eq_zero {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {A : ℝ → F →L[ℝ] G} (hA : ContinuousAt A 0) {g : ℝ → F}
    {g' : F} (hg : HasDerivAt g g' 0) (h0 : g 0 = 0) :
    HasDerivAt (fun s => A s (g s)) (A 0 g') 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  have h1 : Filter.Tendsto A (𝓝[≠] 0) (𝓝 (A 0)) := hA.tendsto.mono_left nhdsWithin_le_nhds
  refine ((isBoundedBilinearMap_apply.continuous.tendsto (A 0, g')).comp
    (h1.prodMk_nhds hg)).congr fun s => ?_
  simp [slope_def_module, h0]

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {n : ℕ}

/-- An endomorphism of a tangent space of the surface, in the half disc at `q`. -/
def patchTurn (q : S) (j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (t ζ : ℂ) : ℂ :=
  chartDeriv q (patch q t) (j (patch q t) (patchVector q t ζ)) / (patchScale q * Complex.I)

/-- The left side `a ζ + J a (j ζ) + r b ζ` of the equation, for the vector `ζ`, in the half disc
at `q`. -/
def patchTerm (q : S) (j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (J : S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (b : TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)) (ζ t : ℂ) (v : Fin n → ℂ) :
    (ℂ →L[ℝ] (Fin n → ℂ)) × ℝ →L[ℝ] (Fin n → ℂ) :=
  termOf ζ (patchTurn q j t ζ) (J (patch q t, v)) (b (⟨patch q t, patchVector q t ζ⟩, v))

/-- The complex antilinear part of the equation, in the half disc at `q`. -/
def patchSymbol (q : S) (j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (J : S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ))
    (b : TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)) (t : ℂ) (v : Fin n → ℂ) :
    (ℂ →L[ℝ] (Fin n → ℂ)) × ℝ →L[ℝ] (Fin n → ℂ) :=
  (1 / 2 : ℝ) • (patchTerm q j J b 1 t v + Complex.I • patchTerm q j J b Complex.I t v)

variable {q : S} {t : ℂ} {j : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {J : S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
  {b : TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)}

theorem patchTerm_apply (ζ : ℂ) (v : Fin n → ℂ) (a : ℂ →L[ℝ] (Fin n → ℂ)) (r : ℝ) :
    patchTerm q j J b ζ t v (a, r) = a ζ + J (patch q t, v) (a (patchTurn q j t ζ)) +
      r • b (⟨patch q t, patchVector q t ζ⟩, v) := rfl

theorem patchVector_patchTurn (ht : t ∈ patchSet q) (h0 : 0 ≤ t.re) (ζ : ℂ) :
    patchVector q t (patchTurn q j t ζ) = j (patch q t) (patchVector q t ζ) := by
  refine chartDeriv_injective (patch_mem_source ht h0) ?_
  rw [chartDeriv_patchVector ht h0, patchTurn, mul_div_cancel₀ _ (patchScale_mul_I_ne_zero q)]

/-- The equation in the half disc. -/
theorem patchTerm_eq_familyTerm (ht : t ∈ patchSet q) (h0 : 0 ≤ t.re) (z : S → Fin n → ℂ)
    {a : ℂ →L[ℝ] (Fin n → ℂ)} {d : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}
    (hd : d = mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z (patch q t)) (ha : a = d ∘L patchVector q t)
    (ζ : ℂ) : patchTerm q j J b ζ t (z (patch q t)) (a, 1) =
      familyTerm j J b z (patch q t) (patchVector q t ζ) := by
  rw [patchTerm_apply, one_smul, ha, comp_apply, comp_apply, patchVector_patchTurn ht h0, hd]
  rfl

/-- The antilinear part in the half disc. -/
theorem patchSymbol_eq (ht : t ∈ patchSet q) (h0 : 0 ≤ t.re) {z : S → Fin n → ℂ}
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}
    (hf : ∀ p v, f p v = (1 / 2 : ℝ) • (familyTerm j J b z p v +
      Complex.I • familyTerm j J b z p (turn v)))
    {a : ℂ →L[ℝ] (Fin n → ℂ)} {d : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}
    (hd : d = mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z (patch q t)) (ha : a = d ∘L patchVector q t) :
    patchSymbol q j J b t (z (patch q t)) (a, 1) = f (patch q t) (patchVector q t 1) := by
  have h1 : patchSymbol q j J b t (z (patch q t)) (a, 1) =
      (1 / 2 : ℝ) • (patchTerm q j J b 1 t (z (patch q t)) (a, 1) +
        Complex.I • patchTerm q j J b Complex.I t (z (patch q t)) (a, 1)) := rfl
  have h2 := patchVector_I_mul ht h0 1
  rw [mul_one] at h2
  rw [h1, patchTerm_eq_familyTerm ht h0 z hd ha, patchTerm_eq_familyTerm ht h0 z hd ha, hf, h2]

/-- Each tangent vector belongs to a vector of the half disc. -/
theorem patchVector_surjective (ht : t ∈ patchSet q) (h0 : 0 ≤ t.re) :
    Function.Surjective (patchVector q t) := fun v => by
  refine ⟨chartDeriv q (patch q t) v / (patchScale q * Complex.I),
    chartDeriv_injective (patch_mem_source ht h0) ?_⟩
  rw [chartDeriv_patchVector ht h0, mul_div_cancel₀ _ (patchScale_mul_I_ne_zero q)]

section Smooth

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {ρ : ℝ}
  {j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {J : Q → S × (Fin n → ℂ) → (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)}
  {b : Q → TangentBundle (𝓡∂ 2) S × (Fin n → ℂ) → (Fin n → ℂ)} (h : IsCurveFamily ρ j J b) (q : S)
include h

theorem contDiffOn_patchTurn (ζ : ℂ) : ContDiffOn ℝ ∞ (fun x : Q × ℂ => patchTurn q (j x.1) x.2 ζ)
    (ball 0 ρ ×ˢ {t ∈ patchSet q | 0 ≤ t.re}) := by
  have h1 : ContMDiffOn 𝓘(ℝ, Q × ℂ) (𝓘(ℝ, Q).prod (𝓡∂ 2).tangent) ∞ (fun x : Q × ℂ =>
      (x.1, (⟨patch q x.2, patchVector q x.2 ζ⟩ : TangentBundle (𝓡∂ 2) S)))
      (ball 0 ρ ×ˢ {t ∈ patchSet q | 0 ≤ t.re}) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk ((contMDiffOn_patchVector q ζ).comp
      contDiff_snd.contMDiff.contMDiffOn fun x hx => hx.2)
  have h2 := h.contMDiffOn_surface.comp h1 fun x hx => ⟨hx.1, mem_univ _⟩
  refine ContMDiffOn.contDiffOn fun x hx => ?_
  have h3 := (contMDiffAt_chartDeriv (q := q) (v := ⟨patch q x.2, j x.1 (patch q x.2)
    (patchVector q x.2 ζ)⟩) (patch_mem_source hx.2.1 hx.2.2)).comp_contMDiffWithinAt x (h2 x hx)
  have h4 : ContDiff ℝ ∞ fun z : ℂ => z / (patchScale q * Complex.I) := by fun_prop
  exact h4.contMDiff.contMDiffAt.comp_contMDiffWithinAt x h3

theorem contDiffOn_patchStructure : ContDiffOn ℝ ∞ (fun x : Q × ℂ × (Fin n → ℂ) =>
    J x.1 (patch q x.2.1, x.2.2)) (ball 0 ρ ×ˢ {t ∈ patchSet q | 0 ≤ t.re} ×ˢ ball 0 ρ) := by
  have h1 : ContMDiffOn 𝓘(ℝ, Q × ℂ × (Fin n → ℂ)) (𝓘(ℝ, Q).prod ((𝓡∂ 2).prod 𝓘(ℝ, Fin n → ℂ))) ∞
      (fun x : Q × ℂ × (Fin n → ℂ) => (x.1, patch q x.2.1, x.2.2))
      (ball 0 ρ ×ˢ {t ∈ patchSet q | 0 ≤ t.re} ×ˢ ball 0 ρ) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk (((contMDiffOn_patch q).comp
      contDiff_snd.fst.contMDiff.contMDiffOn fun x hx => hx.2.1).prodMk
        contDiff_snd.snd.contMDiff.contMDiffOn)
  exact (h.contMDiffOn_structure.comp h1 fun x hx => ⟨hx.1, mem_univ _, hx.2.2⟩).contDiffOn

theorem contDiffOn_patchTerm (ζ : ℂ) : ContDiffOn ℝ ∞ (fun x : Q × ℂ × (Fin n → ℂ) =>
    patchTerm q (j x.1) (J x.1) (b x.1) ζ x.2.1 x.2.2)
      (ball 0 ρ ×ˢ {t ∈ patchSet q | 0 ≤ t.re} ×ˢ ball 0 ρ) := by
  have h2 : ContMDiffOn 𝓘(ℝ, Q × ℂ × (Fin n → ℂ))
      (𝓘(ℝ, Q).prod ((𝓡∂ 2).tangent.prod 𝓘(ℝ, Fin n → ℂ))) ∞ (fun x : Q × ℂ × (Fin n → ℂ) =>
        (x.1, (⟨patch q x.2.1, patchVector q x.2.1 ζ⟩ : TangentBundle (𝓡∂ 2) S), x.2.2))
      (ball 0 ρ ×ˢ {t ∈ patchSet q | 0 ≤ t.re} ×ˢ ball 0 ρ) :=
    contDiff_fst.contMDiff.contMDiffOn.prodMk (((contMDiffOn_patchVector q ζ).comp
      contDiff_snd.fst.contMDiff.contMDiffOn fun x hx => hx.2.1).prodMk
        contDiff_snd.snd.contMDiff.contMDiffOn)
  have h4 : ContDiffOn ℝ ∞ (fun x : Q × ℂ × (Fin n → ℂ) =>
      b x.1 (⟨patch q x.2.1, patchVector q x.2.1 ζ⟩, x.2.2))
      (ball 0 ρ ×ˢ {t ∈ patchSet q | 0 ≤ t.re} ×ˢ ball 0 ρ) :=
    (h.contMDiffOn_inhomogeneous.comp h2 fun x hx => ⟨hx.1, mem_univ _, hx.2.2⟩).contDiffOn
  have h5 := (contDiffOn_patchTurn h q ζ).comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn
    fun (x : Q × ℂ × (Fin n → ℂ)) (hx : x ∈ ball 0 ρ ×ˢ {t ∈ patchSet q | 0 ≤ t.re} ×ˢ ball 0 ρ) =>
      ⟨hx.1, hx.2.1⟩
  exact contDiffOn_termOf ζ h5 (contDiffOn_patchStructure h q) h4

set_option maxSynthPendingDepth 3 in
/-- The equation is smooth in the half disc. -/
theorem contDiffOn_patchSymbol : ContDiffOn ℝ ∞ (fun x : Q × ℂ × (Fin n → ℂ) =>
    patchSymbol q (j x.1) (J x.1) (b x.1) x.2.1 x.2.2)
      (ball 0 ρ ×ˢ {t ∈ patchSet q | 0 ≤ t.re} ×ˢ ball 0 ρ) :=
  ((contDiffOn_patchTerm h q 1).add
    ((contDiffOn_patchTerm h q Complex.I).const_smul Complex.I)).const_smul (1 / 2 : ℝ)

theorem patchTurn_zero {t : ℂ} (ht : t ∈ patchSet q) (h0 : 0 ≤ t.re) (ζ : ℂ) :
    patchTurn q (j 0) t ζ = Complex.I * ζ := by
  rw [patchTurn, (h.zero (patch q t)).1, ← patchVector_I_mul ht h0, chartDeriv_patchVector ht h0,
    mul_div_cancel_left₀ _ (patchScale_mul_I_ne_zero q)]

/-- The equation at the parameter `0` and the map `0`. -/
theorem patchSymbol_zero {t : ℂ} (ht : t ∈ patchSet q) (h0 : 0 ≤ t.re) (a : ℂ →L[ℝ] (Fin n → ℂ))
    (r : ℝ) : patchSymbol q (j 0) (J 0) (b 0) t 0 (a, r) = HolomorphicDisc.dbar a := by
  obtain ⟨-, hJ, hb⟩ := h.zero (patch q t)
  have h2 (ζ : ℂ) : patchTerm q (j 0) (J 0) (b 0) ζ t 0 (a, r) =
      a ζ + Complex.I • a (Complex.I * ζ) := by
    have h4 : b 0 (⟨patch q t, patchVector q t ζ⟩, 0) = 0 := hb _
    rw [patchTerm_apply, patchTurn_zero h q ht h0, hJ, h4, smul_zero, add_zero]
  have h3 : patchSymbol q (j 0) (J 0) (b 0) t 0 (a, r) =
      (1 / 2 : ℝ) • (patchTerm q (j 0) (J 0) (b 0) 1 t 0 (a, r) +
        Complex.I • patchTerm q (j 0) (J 0) (b 0) Complex.I t 0 (a, r)) := rfl
  rw [h3, h2, h2, HolomorphicDisc.dbar_apply, mul_one, Complex.I_mul_I, map_neg]
  ext k
  simp
  linear_combination (-1 / 2 : ℂ) * a 1 k * Complex.I_mul_I

omit q in
/-- The left side of the equation is smooth. -/
theorem contMDiff_familyTerm {y : Q} (hy : y ∈ ball 0 ρ) {z : S → Fin n → ℂ}
    (hz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z) (hzρ : ∀ p, z p ∈ ball 0 ρ) :
    ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, Fin n → ℂ) ∞ fun w : TangentBundle (𝓡∂ 2) S =>
      familyTerm (j y) (J y) (b y) z w.1 w.2 := by
  have hπ : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2) ∞ fun w : TangentBundle (𝓡∂ 2) S => w.1 :=
    contMDiff_tangentProj
  have hd : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, Fin n → ℂ) ∞ fun w : TangentBundle (𝓡∂ 2) S =>
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z w.1 w.2 : Fin n → ℂ) := fun w =>
    contMDiffAt_mfderiv (hz w.1)
  have hj : ContMDiff (𝓡∂ 2).tangent (𝓡∂ 2).tangent ∞ fun w : TangentBundle (𝓡∂ 2) S =>
      (⟨w.1, j y w.1 w.2⟩ : TangentBundle (𝓡∂ 2) S) := contMDiffOn_univ.1
    (h.contMDiffOn_surface.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun w _ =>
      ⟨hy, mem_univ _⟩)
  have hJ : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, (Fin n → ℂ) →L[ℝ] (Fin n → ℂ)) ∞
      fun w : TangentBundle (𝓡∂ 2) S => J y (w.1, z w.1) := contMDiffOn_univ.1
    (h.contMDiffOn_structure.comp (contMDiff_const.prodMk (hπ.prodMk (hz.comp hπ))).contMDiffOn
      fun w _ => ⟨hy, mem_univ _, hzρ _⟩)
  have hb : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, Fin n → ℂ) ∞
      fun w : TangentBundle (𝓡∂ 2) S => b y (w, z w.1) := contMDiffOn_univ.1
    (h.contMDiffOn_inhomogeneous.comp (contMDiff_const.prodMk
      (contMDiff_id.prodMk (hz.comp hπ))).contMDiffOn fun w _ => ⟨hy, mem_univ _, hzρ _⟩)
  exact (hd.add (hJ.clm_apply (hd.comp hj))).add hb

omit q in
/-- The left side of the equation is linear, and antilinear for the structures of the equation. -/
theorem exists_eq_familyTerm {y : Q} (hy : y ∈ ball 0 ρ) {z : S → Fin n → ℂ} {p : S}
    (hz : z p ∈ ball 0 ρ) : ∃ F : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ),
      (∀ v, F v = familyTerm (j y) (J y) (b y) z p v) ∧
        ∀ v, F (j y p v) = -J y (p, z p) (F v) := by
  obtain ⟨h1, h2⟩ := h.inhomogeneous_surface y hy p _ hz
  let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) := mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z p
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap (h1.mk' _)
  refine ⟨d + J y (p, z p) ∘L d ∘L j y p + B, fun v => rfl, fun v => ?_⟩
  have h3 : B (j y p v) = -J y (p, z p) (B v) := h2 v
  simp only [add_apply, comp_apply, h3, h.surface_surface y hy, map_neg, map_add,
    h.structure_structure y hy p _ hz]
  abel

omit q in
/-- The complex antilinear part of the left side of the equation. -/
theorem exists_familyForm {y : Q} (hy : y ∈ ball 0 ρ) {z : S → Fin n → ℂ}
    (hz : ContMDiff (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) ∞ z) (hzρ : ∀ p, z p ∈ ball 0 ρ) :
    ∃ f ∈ antilinearForms S n, ∀ p v, f p v = (1 / 2 : ℝ) • (familyTerm (j y) (J y) (b y) z p v +
      Complex.I • familyTerm (j y) (J y) (b y) z p (turn v)) := by
  choose F hF _ using fun p => exists_eq_familyTerm h hy (hzρ p)
  refine ⟨fun p => (1 / 2 : ℝ) • (F p + Complex.I • F p ∘L turn), ⟨?_, fun p v => ?_⟩,
    fun p v => ?_⟩
  · have h1 := contMDiff_familyTerm h hy hz hzρ
    have h2 := h1.comp contMDiff_turn
    have h3 : ContDiff ℝ ∞ fun x : (Fin n → ℂ) × (Fin n → ℂ) =>
        (1 / 2 : ℝ) • (x.1 + Complex.I • x.2) :=
      (contDiff_fst.add (contDiff_snd.const_smul Complex.I)).const_smul (1 / 2 : ℝ)
    exact (h3.contMDiff.comp (h1.prodMk_space h2)).congr fun w =>
      congrArg₂ (fun a b => (1 / 2 : ℝ) • (a + Complex.I • b)) (hF _ _) (hF _ _)
  · ext k
    simp only [smul_apply, add_apply, comp_apply, turn_turn, map_neg, Pi.smul_apply, Pi.add_apply,
      Pi.neg_apply, Complex.real_smul, smul_eq_mul]
    linear_combination ((1 / 2 : ℝ) : ℂ) * F p (turn v) k * Complex.I_mul_I
  · simp only [smul_apply, add_apply, comp_apply, hF]

/-- The equation follows from its antilinear part if the structures are close to the standard
ones. -/
theorem familyTerm_eq_zero {t : ℂ} (ht : t ∈ patchSet q) (h0 : 0 ≤ t.re) {y : Q} (hy : y ∈ ball 0 ρ)
    {z : S → Fin n → ℂ} (hz : z (patch q t) ∈ ball 0 ρ)
    (hu : IsUnit (J y (patch q t, z (patch q t)) +
      patchTurn q (j y) t 1 • ContinuousLinearMap.id ℝ (Fin n → ℂ)))
    {a : ℂ →L[ℝ] (Fin n → ℂ)} {d : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}
    (hd : d = mfderiv (𝓡∂ 2) 𝓘(ℝ, Fin n → ℂ) z (patch q t)) (ha : a = d ∘L patchVector q t)
    (h1 : patchSymbol q (j y) (J y) (b y) t (z (patch q t)) (a, 1) = 0)
    (v : EuclideanSpace ℝ (Fin 2)) : familyTerm (j y) (J y) (b y) z (patch q t) v = 0 := by
  obtain ⟨F, hF, hFj⟩ := exists_eq_familyTerm h hy hz
  let G : ℂ →L[ℝ] (Fin n → ℂ) := F ∘L patchVector q t
  have hG (ζ : ℂ) : patchTerm q (j y) (J y) (b y) ζ t (z (patch q t)) (a, 1) = G ζ :=
    (patchTerm_eq_familyTerm ht h0 z hd ha ζ).trans (hF _).symm
  have h4 : (1 / 2 : ℝ) • (G 1 + Complex.I • G Complex.I) = 0 := by
    rw [← hG, ← hG]
    exact h1
  have h5 : G Complex.I = Complex.I • G 1 := by
    have h6 := (smul_eq_zero.1 h4).resolve_left (by norm_num)
    rw [eq_neg_of_add_eq_zero_left h6, smul_neg, smul_smul, Complex.I_mul_I, neg_smul, one_smul,
      neg_neg]
  have h6 (ζ : ℂ) : G ζ = ζ • G 1 := by
    have h7 : ζ = ζ.re • (1 : ℂ) + ζ.im • Complex.I := by simp [Complex.re_add_im]
    conv_lhs => rw [h7, map_add, map_smul, map_smul, h5]
    conv_rhs => rw [← Complex.re_add_im ζ]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  have h7 : G (patchTurn q (j y) t 1) = -J y (patch q t, z (patch q t)) (G 1) :=
    (congrArg F (patchVector_patchTurn ht h0 1)).trans (hFj _)
  obtain ⟨u, hu⟩ := hu
  have h8 : G 1 = 0 := by
    have h9 : (J y (patch q t, z (patch q t)) +
        patchTurn q (j y) t 1 • ContinuousLinearMap.id ℝ (Fin n → ℂ)) (G 1) = 0 := by
      rw [add_apply, smul_apply, id_apply, ← h6, h7, add_neg_cancel]
    rw [← hu] at h9
    exact (ContinuousLinearEquiv.ofUnit u).injective (h9.trans (map_zero _).symm)
  obtain ⟨ζ, rfl⟩ := patchVector_surjective ht h0 v
  rw [← hF]
  exact (h6 ζ).trans (by rw [h8, smul_zero])

/-- The structures are close to the standard ones near the parameter `0` and the map `0`. -/
theorem eventually_isUnit_patchTurn {t₀ : ℂ} (hc : t₀ ∈ patchSet q) (hc0 : 0 ≤ t₀.re) :
    ∀ᶠ x : Q × ℂ × (Fin n → ℂ) in 𝓝[{x | 0 ≤ x.2.1.re}] (0, t₀, 0),
      IsUnit (J x.1 (patch q x.2.1, x.2.2) +
        patchTurn q (j x.1) x.2.1 1 • ContinuousLinearMap.id ℝ (Fin n → ℂ)) := by
  have h1 : ((0 : Q), t₀, (0 : Fin n → ℂ)) ∈
      ball 0 ρ ×ˢ {t ∈ patchSet q | 0 ≤ t.re} ×ˢ ball 0 ρ :=
    ⟨mem_ball_self h.pos, ⟨hc, hc0⟩, mem_ball_self h.pos⟩
  have h2 : ball (0 : Q) ρ ×ˢ {t ∈ patchSet q | 0 ≤ t.re} ×ˢ ball (0 : Fin n → ℂ) ρ ∈
      𝓝[{x | 0 ≤ x.2.1.re}] (0, t₀, 0) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_ball.prod
      ((isOpen_patchSet q).prod isOpen_ball)).mem_nhds ⟨h1.1, hc, h1.2.2⟩)] with x h3 h4
      using ⟨h4.1, ⟨h4.2.1, h3⟩, h4.2.2⟩
  have h3 := ((contDiffOn_patchStructure h q).continuousOn _ h1).mono_of_mem_nhdsWithin h2
  have h4 := (((contDiffOn_patchTurn h q 1).comp (contDiff_fst.prodMk contDiff_snd.fst).contDiffOn
    fun (x : Q × ℂ × (Fin n → ℂ)) (hx : x ∈ ball 0 ρ ×ˢ {t ∈ patchSet q | 0 ≤ t.re} ×ˢ ball 0 ρ) =>
      ⟨hx.1, hx.2.1⟩).continuousOn _ h1).mono_of_mem_nhdsWithin h2
  refine (h3.add (h4.smul continuousWithinAt_const)).eventually (Units.isOpen.mem_nhds ?_)
  have h5 : J 0 (patch q t₀, 0) + patchTurn q (j 0) t₀ 1 •
      ContinuousLinearMap.id ℝ (Fin n → ℂ) = (2 * Complex.I) • ContinuousLinearMap.id ℝ _ := by
    ext v k
    rw [patchTurn_zero h q hc hc0]
    simp [(h.zero (patch q t₀)).2.1]
    ring
  have h6 : IsUnit ((2 * Complex.I) • ContinuousLinearMap.id ℝ (Fin n → ℂ)) := by
    refine ⟨⟨(2 * Complex.I) • .id ℝ _, (2 * Complex.I)⁻¹ • .id ℝ _, ?_, ?_⟩, rfl⟩ <;>
    · ext v k
      simp
      linear_combination -v k * Complex.I_mul_I
  exact (congrArg IsUnit h5).mpr h6

/-! ### The linearised equation -/

omit q in
/-- The terms of order zero are smooth in all variables. -/
theorem contMDiffAt_inhomogeneous (w : TangentBundle (𝓡∂ 2) S) :
    ContMDiffAt ((𝓡∂ 2).tangent.prod 𝓘(ℝ, Q × (Fin n → ℂ))) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun x : TangentBundle (𝓡∂ 2) S × Q × (Fin n → ℂ) => b x.2.1 (x.1, x.2.2)) (w, 0) := by
  have h1 := h.contMDiffOn_inhomogeneous.contMDiffAt (x := ((0 : Q), w, (0 : Fin n → ℂ)))
    (((isOpen_ball.prod (isOpen_univ.prod isOpen_ball))).mem_nhds
      ⟨mem_ball_self h.pos, mem_univ _, mem_ball_self h.pos⟩)
  exact ContMDiffAt.comp (w, (0 : Q × (Fin n → ℂ))) (f := fun x : TangentBundle (𝓡∂ 2) S × Q ×
    (Fin n → ℂ) => (x.2.1, x.1, x.2.2)) h1 ((contDiff_fst.contMDiff.comp contMDiff_snd).prodMk
      (contMDiff_fst.prodMk (contDiff_snd.contMDiff.comp contMDiff_snd))).contMDiffAt

omit q in
theorem differentiableAt_inhomogeneous (w : TangentBundle (𝓡∂ 2) S) :
    DifferentiableAt ℝ (fun x : Q × (Fin n → ℂ) => b x.1 (w, x.2)) 0 := by
  have h1 := (contMDiffAt_inhomogeneous h w).comp (0 : Q × (Fin n → ℂ))
    (contMDiffAt_const.prodMk contMDiffAt_id)
  exact h1.contDiffAt.differentiableAt (by simp)

omit q in
/-- The derivative of the terms of order zero at the parameter `0` and the map `0`. -/
theorem exists_zeroOrder (y : Q) (v : Fin n → ℂ) : ∃ f ∈ antilinearForms S n, ∀ p e, f p e =
    fderiv ℝ (fun x : Q × (Fin n → ℂ) => b x.1 (⟨p, e⟩, x.2)) 0 (y, v) := by
  let D (w : TangentBundle (𝓡∂ 2) S) : Fin n → ℂ :=
    fderiv ℝ (fun x : Q × (Fin n → ℂ) => b x.1 (w, x.2)) 0 (y, v)
  have hs : ContMDiff (𝓡∂ 2).tangent 𝓘(ℝ, Fin n → ℂ) ∞ D := fun w => by
    let o : TangentBundle 𝓘(ℝ, Q × (Fin n → ℂ)) (Q × (Fin n → ℂ)) := ⟨0, (y, v)⟩
    have h1 := (contMDiffAt_mfderiv_family (f := fun (w : TangentBundle (𝓡∂ 2) S)
      (x : Q × (Fin n → ℂ)) => b x.1 (w, x.2)) (v := (w, o)) (contMDiffAt_inhomogeneous h w)).comp w
        (contMDiffAt_id.prodMk contMDiffAt_const)
    refine h1.congr_of_eventuallyEq (.of_forall fun w => ?_)
    simp only [D, mfderiv_eq_fderiv]
    rfl
  have hD (w : TangentBundle (𝓡∂ 2) S) :
      HasDerivAt (fun s : ℝ => b (s • y) (w, s • v)) (D w) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (s • y, s • v)) (y, v) 0 := by
      simpa using
        ((hasDerivAt_id (0 : ℝ)).smul_const y).prodMk ((hasDerivAt_id (0 : ℝ)).smul_const v)
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (differentiableAt_inhomogeneous h w).hasFDerivAt
      h1 (by rw [zero_smul, zero_smul]; rfl)
  have hn : ∀ᶠ s : ℝ in 𝓝 0, s • y ∈ ball 0 ρ ∧ s • v ∈ ball 0 ρ := by
    have h1 : Continuous fun s : ℝ => (s • y, s • v) := by fun_prop
    refine h1.continuousAt.eventually ((isOpen_ball.prod isOpen_ball).mem_nhds ?_)
    simp [h.pos]
  let f (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := fun e => D ⟨p, e⟩
      map_add' := fun e e' => (hD ⟨p, e + e'⟩).unique
        (((hD ⟨p, e⟩).add (hD ⟨p, e'⟩)).congr_of_eventuallyEq (by
          filter_upwards [hn] with s hs
          exact (h.inhomogeneous_surface _ hs.1 p _ hs.2).1.map_add e e'))
      map_smul' := fun r e => (hD ⟨p, r • e⟩).unique
        (((hD ⟨p, e⟩).const_smul r).congr_of_eventuallyEq (by
          filter_upwards [hn] with s hs
          exact (h.inhomogeneous_surface _ hs.1 p _ hs.2).1.map_smul r e)) }
  refine ⟨f, ⟨hs, fun p e => ?_⟩, fun p e => rfl⟩
  have hc := patchInv_self_mem p
  have hc0 := patchInv_re_nonneg p p
  have hp := patch_patchInv (mem_extChartAt_source p)
  obtain ⟨ζ, rfl⟩ := patchVector_surjective hc hc0 e
  let u (ζ : ℂ) : EuclideanSpace ℝ (Fin 2) := patchVector p (patchInv p p) ζ
  let β (ζ : ℂ) (s : ℝ) : Fin n → ℂ := b (s • y) (⟨p, u ζ⟩, s • v)
  let τ (s : ℝ) : ℂ := patchTurn p (j (s • y)) (patchInv p p) ζ
  have hu (ζ : ℂ) : u ζ = ζ.re • u 1 + ζ.im • u Complex.I := by
    rw [← map_smul, ← map_smul, ← map_add]
    simp [u, Complex.re_add_im]
  have h1 : ∀ᶠ s in 𝓝 0, (τ s).re • β 1 s + (τ s).im • β Complex.I s =
      -J (s • y) (p, s • v) (β ζ s) := by
    filter_upwards [hn] with s hs
    obtain ⟨h2, h3⟩ := h.inhomogeneous_surface _ hs.1 p _ hs.2
    have h4 : u (τ s) = j (s • y) p (u ζ) := by
      have h5 := patchVector_patchTurn (j := j (s • y)) hc hc0 ζ
      rwa [hp] at h5
    have h5 := h3 (u ζ)
    rw [← h4, hu] at h5
    exact ((h2.map_add _ _).trans
      (congrArg₂ (· + ·) (h2.map_smul _ _) (h2.map_smul _ _))).symm.trans h5
  have hβ (ζ : ℂ) : HasDerivAt (β ζ) (f p (u ζ)) 0 := hD _
  have hβ0 (ζ : ℂ) : β ζ 0 = 0 := by
    have h2 : b 0 (⟨p, u ζ⟩, 0) = 0 := (h.zero p).2.2 _
    simpa only [β, zero_smul] using h2
  have ho : IsOpen {s : ℝ | s • y ∈ ball 0 ρ ∧ s • v ∈ ball 0 ρ} :=
    (isOpen_ball.preimage (by fun_prop)).inter (isOpen_ball.preimage (by fun_prop))
  have hτ : ContinuousAt τ 0 := ((contDiffOn_patchTurn h p ζ).continuousOn.comp
    (f := fun s : ℝ => (s • y, patchInv p p)) (by fun_prop) fun s (hs : s • y ∈ ball 0 ρ ∧
      s • v ∈ ball 0 ρ) => ⟨hs.1, hc, hc0⟩).continuousAt hn
  have hJ : ContinuousAt (fun s : ℝ => J (s • y) (p, s • v)) 0 :=
    (h.contMDiffOn_structure.continuousOn.comp (f := fun s : ℝ => (s • y, p, s • v)) (by fun_prop)
      fun s (hs : s • y ∈ ball 0 ρ ∧ s • v ∈ ball 0 ρ) => ⟨hs.1, mem_univ _, hs.2⟩).continuousAt hn
  have h2 (ζ : ℂ) {r : ℝ → ℝ} (hr : ContinuousAt r 0) :
      HasDerivAt (fun s => r s • β ζ s) (r 0 • f p (u ζ)) 0 :=
    hasDerivAt_clm_apply_of_eq_zero (A := fun s => r s • .id ℝ _) (hr.smul continuousAt_const)
      (hβ ζ) (hβ0 ζ)
  have h3 := (((h2 1 (Complex.continuous_re.continuousAt.comp hτ)).add
    (h2 Complex.I (Complex.continuous_im.continuousAt.comp hτ))).unique
      ((hasDerivAt_clm_apply_of_eq_zero hJ (hβ ζ) (hβ0 ζ)).neg.congr_of_eventuallyEq h1))
  have h4 : τ 0 = Complex.I * ζ := by
    simp only [τ, zero_smul]
    exact patchTurn_zero h p hc hc0 ζ
  simp only [zero_smul, (h.zero p).2.1, Function.comp_apply, h4] at h3
  rw [← patchVector_I_mul hc hc0, neg_smul, ← h3]
  exact (congrArg (f p) (hu _)).trans (by rw [map_add, map_smul, map_smul])

omit q in
/-- The linearised equation is an operator with a smooth term of order zero. -/
theorem exists_linearTerm_eq : ∃ A ∈ potentials S n, ∃ g : Q →ₗ[ℝ] antilinearForms S n,
    ∀ y z p e, linearTerm b y z p e = dbar z p e + A p (z p) e + (g y).1 p e ∧
      A p (z p) e + (g y).1 p e =
        fderiv ℝ (fun x : Q × (Fin n → ℂ) => b x.1 (⟨p, e⟩, x.2)) 0 (y, z p) := by
  choose f hf hfb using exists_zeroOrder h
  let A (p : S) : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => f 0 v p
        map_add' := fun v v' => ContinuousLinearMap.ext fun e => by
          rw [add_apply, hfb, hfb, hfb, ← map_add, Prod.mk_add_mk, add_zero]
        map_smul' := fun r v => ContinuousLinearMap.ext fun e => by
          rw [RingHom.id_apply, smul_apply, hfb, hfb, ← map_smul, Prod.smul_mk, smul_zero] }
  let g : Q →ₗ[ℝ] antilinearForms S n :=
    { toFun := fun y => ⟨f y 0, hf y 0⟩
      map_add' := fun y y' => Subtype.ext (funext fun p => ContinuousLinearMap.ext fun e => by
        show f (y + y') 0 p e = f y 0 p e + f y' 0 p e
        rw [hfb, hfb, hfb, ← map_add, Prod.mk_add_mk, add_zero])
      map_smul' := fun r y => Subtype.ext (funext fun p => ContinuousLinearMap.ext fun e => by
        show f (r • y) 0 p e = r • f y 0 p e
        rw [hfb, hfb, ← map_smul, Prod.smul_mk, smul_zero]) }
  have h1 (y : Q) (z : S → Fin n → ℂ) (p : S) (e : EuclideanSpace ℝ (Fin 2)) :
      A p (z p) e + (g y).1 p e =
        fderiv ℝ (fun x : Q × (Fin n → ℂ) => b x.1 (⟨p, e⟩, x.2)) 0 (y, z p) := by
    show f 0 (z p) p e + f y 0 p e = _
    rw [hfb, hfb, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  refine ⟨A, fun v => hf 0 v, g, fun y z p e => ⟨?_, h1 y z p e⟩⟩
  rw [add_assoc, h1]
  rfl

set_option maxSynthPendingDepth 3 in
/-- The derivative of the equation at the parameter `0` and the map `0`, in the half disc. -/
theorem fderiv_patchSymbol {t : ℂ} (ht : t ∈ patchSet q) (h0 : 0 ≤ t.re) {y : Q} {v : Fin n → ℂ}
    {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)} (hf : f ∈ antilinearForms S n)
    (hfb : ∀ p e, f p e = fderiv ℝ (fun x : Q × (Fin n → ℂ) => b x.1 (⟨p, e⟩, x.2)) 0 (y, v)) :
    fderiv ℝ (fun x : Q × (Fin n → ℂ) => patchSymbol q (j x.1) (J x.1) (b x.1) t x.2) 0 (y, v)
      (0, 1) = f (patch q t) (patchVector q t 1) := by
  have h1 : ContDiffOn ℝ ∞ (fun x : Q × (Fin n → ℂ) => patchSymbol q (j x.1) (J x.1) (b x.1) t x.2)
      (ball 0 ρ ×ˢ ball 0 ρ) := by
    have h2 : ContDiff ℝ ∞ fun x : Q × (Fin n → ℂ) => (x.1, t, x.2) := by fun_prop
    have h3 := (contDiffOn_patchSymbol h q).comp (s := ball 0 ρ ×ˢ ball 0 ρ) h2.contDiffOn
      fun x hx => ⟨hx.1, ⟨ht, h0⟩, hx.2⟩
    exact h3
  rw [fderiv_apply_apply ((h1.contDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds (x := 0)
    ⟨mem_ball_self h.pos, mem_ball_self h.pos⟩)).differentiableAt (by simp))]
  have h2 (x : Q × (Fin n → ℂ)) : patchSymbol q (j x.1) (J x.1) (b x.1) t x.2 (0, 1) =
      (1 / 2 : ℝ) • (b x.1 (⟨patch q t, patchVector q t 1⟩, x.2) +
        Complex.I • b x.1 (⟨patch q t, patchVector q t Complex.I⟩, x.2)) := by
    have h3 (ζ : ℂ) : patchTerm q (j x.1) (J x.1) (b x.1) ζ t x.2 (0, 1) =
        b x.1 (⟨patch q t, patchVector q t ζ⟩, x.2) := by
      rw [patchTerm_apply]
      simp
    rw [← h3, ← h3]
    rfl
  have h3 := differentiableAt_inhomogeneous h ⟨patch q t, patchVector q t 1⟩
  have h4 := differentiableAt_inhomogeneous h ⟨patch q t, patchVector q t Complex.I⟩
  simp only [h2]
  have h5 := ((h3.hasFDerivAt.add (h4.hasFDerivAt.const_smul Complex.I)).const_smul
    (1 / 2 : ℝ)).fderiv
  refine (congrArg (fun L : Q × (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) => L (y, v)) h5).trans ?_
  have h6 := patchVector_I_mul ht h0 1
  rw [mul_one] at h6
  rw [smul_apply, add_apply, smul_apply, ← hfb, ← hfb, h6, hf.2]
  ext k
  simp
  linear_combination (-1 / 2 : ℂ) * f (patch q t) (patchVector q t 1) k * Complex.I_mul_I

end Smooth

end BareCurves
