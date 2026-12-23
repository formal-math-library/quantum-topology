/-
Slab charts of a function on a two-dimensional bordism, and their slab maps.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Knot.Concordance.SlabMap
import Canon.Lemmas.PlanarDomain.Orientation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Slab charts

A surface in `ℝ³ × ℝ` with a Morse height is cut by regular levels into slabs, and each slab
is planar: it is the image of the part between two levels of the periodic strip.  A *slab chart*
records such a parametrisation of the part `a < f < b` of a two-dimensional bordism `W` by the
part `a < g < b` of the plane, where `g` is a height function on the periodic strip.

## Main definitions

* `BordismB.IsStripDiffeoAt o q p`: the map `q` of the plane of the parameters `(t, u)` is an
  oriented local diffeomorphism at `p`.
* `BordismB.IsSlabChart W f a b g ψ`: `(g, ψ)` is a slab chart of `f` between the levels `a`
  and `b`.
* `BordismB.stripCoord`: the linear isomorphism `u + i t ↦ (t, u)` of the complex line with the
  plane of the parameters.

## Main results

* `BordismB.IsSlabChart.contDiffAt_comp`: a smooth map on the bordism is smooth when read in a
  slab chart.
* `BordismB.IsSlabChart.exists_hasFDerivAt_comp`: the derivative of a map read in a slab chart is
  its derivative on the bordism after a linear isomorphism.
* `BordismB.IsSlabChart.exists_isSlabMap`: an embedding of the bordism in `ℝ³ × ℝ` whose height
  is `f`, read in a slab chart and cut off outside the levels, is a slab map.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

variable {M N : ClosedOrientedManifold 1}

/-- The map `q` of the plane of the parameters `(t, u)` into the two-dimensional bordism `W` is,
at the point `p`, a local diffeomorphism which carries the orientation of the plane in which
`(∂/∂u, ∂/∂t)` is a positive frame to the orientation `o`.  (The plane is read through the
complex coordinate `u + i t`.) -/
def IsStripDiffeoAt {W : BordismB M N} (o : Manifold.Orientation (𝓡∂ 2) W.carrier)
    (q : ℝ × ℝ → W.carrier) (p : ℝ × ℝ) : Prop :=
  IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun z : ℂ => q (z.im, z.re)) (p.2 + p.1 * Complex.I) ∧
    PlanarDomain.planeOrientation.PreservesAt o (fun z : ℂ => q (z.im, z.re))
      (p.2 + p.1 * Complex.I)

/-- `(g, ψ)` is a **slab chart** of the function `f` on the two-dimensional bordism `W` between
the levels `a` and `b`: `g` is a height function on the periodic strip, and `ψ` maps the part
`a < g < b` of the plane onto the part `a < f < b` of `W`, with `f ∘ ψ = g`; there `ψ` is
invariant under the deck translations, identifies only deck translates, and is a local
diffeomorphism compatible with the orientation of `W`. -/
structure IsSlabChart (W : BordismB M N) (f : W.carrier → ℝ) (a b : ℝ) (g : ℝ × ℝ → ℝ)
    (ψ : ℝ × ℝ → W.carrier) : Prop where
  /-- The function on the strip is a height function. -/
  isAnnulusHeight : Knot.IsAnnulusHeight g
  /-- The chart is invariant under the deck translations. -/
  apply_add_deck : ∀ (p : ℝ × ℝ) (k : ℤ), ψ (p + Knot.deck k) = ψ p
  /-- The chart carries the height of the strip to the function. -/
  apply_eq : ∀ p, g p ∈ Ioo a b → f (ψ p) = g p
  /-- Between the levels the chart identifies only deck translates. -/
  exists_eq_add_deck : ∀ p p', g p ∈ Ioo a b → g p' ∈ Ioo a b → ψ p = ψ p' →
    ∃ k : ℤ, p = p' + Knot.deck k
  /-- The chart covers the part of the bordism between the levels. -/
  surj : ∀ x, f x ∈ Ioo a b → ∃ p, g p ∈ Ioo a b ∧ ψ p = x
  /-- Between the levels the chart is an oriented local diffeomorphism. -/
  isStripDiffeoAt : ∀ p, g p ∈ Ioo a b → IsStripDiffeoAt W.orientation ψ p

/-- The linear identification of the complex plane with the plane of the parameters `(t, u)`
of the strip: the complex coordinate is `u + i t`. -/
def stripCoord : ℂ ≃L[ℝ] ℝ × ℝ :=
  Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ)

/-- The parameters of a complex number are its imaginary and its real part. -/
theorem stripCoord_apply (z : ℂ) : stripCoord z = (z.im, z.re) := rfl

/-- The complex number with the parameters `(t, u)` is `u + i t`. -/
theorem stripCoord_symm_apply (p : ℝ × ℝ) : stripCoord.symm p = p.2 + p.1 * Complex.I := by
  apply stripCoord.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, stripCoord_apply]
  ext <;> simp

/-- A smooth function on the line which is `1` on `[a₁, b₁]` and vanishes outside a closed
interval inside `(a, b)`. -/
theorem exists_contDiff_cutoff {a a₁ b₁ b : ℝ} (ha : a < a₁) (hb : b₁ < b) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x ∈ Icc a₁ b₁, χ x = 1) ∧
      ∃ a' b', a < a' ∧ b' < b ∧ ∀ x, x ≤ a' ∨ b' ≤ x → χ x = 0 := by
  refine ⟨fun x => Real.smoothTransition ((x - (a + a₁) / 2) / (a₁ - (a + a₁) / 2)) *
    Real.smoothTransition (((b₁ + b) / 2 - x) / ((b₁ + b) / 2 - b₁)), ?_, ?_,
    (a + a₁) / 2, (b₁ + b) / 2, by linarith, by linarith, ?_⟩
  · exact (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  · intro x hx
    have h1 : 1 ≤ (x - (a + a₁) / 2) / (a₁ - (a + a₁) / 2) := by
      rw [one_le_div (by linarith)]
      linarith [hx.1]
    have h2 : 1 ≤ ((b₁ + b) / 2 - x) / ((b₁ + b) / 2 - b₁) := by
      rw [one_le_div (by linarith)]
      linarith [hx.2]
    simp only [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2,
      mul_one]
  · rintro x (hx | hx)
    · have h1 : (x - (a + a₁) / 2) / (a₁ - (a + a₁) / 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      simp only [Real.smoothTransition.zero_of_nonpos h1, zero_mul]
    · have h2 : ((b₁ + b) / 2 - x) / ((b₁ + b) / 2 - b₁) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      simp only [Real.smoothTransition.zero_of_nonpos h2, mul_zero]

namespace IsSlabChart

variable {W : BordismB M N} {f : W.carrier → ℝ} {a b : ℝ} {g : ℝ × ℝ → ℝ}
  {ψ : ℝ × ℝ → W.carrier}

/-- Between the levels, a slab chart read through the complex coordinate of the plane is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt (hc : IsSlabChart W f a b g ψ) {p : ℝ × ℝ} (hp : g p ∈ Ioo a b) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (fun z : ℂ => ψ (z.im, z.re)) (stripCoord.symm p) := by
  rw [stripCoord_symm_apply]
  exact (hc.isStripDiffeoAt p hp).1

/-- A map on the bordism which is smooth at a point of a slab chart between the levels is
smooth there when read in the chart. -/
theorem contDiffAt_comp (hc : IsSlabChart W f a b g ψ) {p : ℝ × ℝ} (hp : g p ∈ Ioo a b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Φ : W.carrier → E}
    (hΦ : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, E) ∞ Φ (ψ p)) : ContDiffAt ℝ ∞ (fun q => Φ (ψ q)) p := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (Φ ∘ fun z : ℂ => ψ (z.im, z.re)) (stripCoord.symm p) :=
    ContMDiffAt.comp (stripCoord.symm p) hΦ (hc.isLocalDiffeomorphAt hp).contMDiffAt
  have h2 := contMDiffAt_iff_contDiffAt.1 h1
  exact h2.comp p stripCoord.symm.contDiff.contDiffAt

/-- The derivative of a map on the bordism read in a slab chart, at a point between the levels,
is the derivative of the map on the bordism after a linear isomorphism of the plane with the
tangent space. -/
theorem exists_hasFDerivAt_comp (hc : IsSlabChart W f a b g ψ) {p : ℝ × ℝ}
    (hp : g p ∈ Ioo a b) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : W.carrier → E} (hH : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, E) H (ψ p)) :
    ∃ (A : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2)) (D : ℝ × ℝ →L[ℝ] E),
      HasFDerivAt (fun q => H (ψ q)) D p ∧
        ∀ v, D v = mfderiv (𝓡∂ 2) 𝓘(ℝ, E) H (ψ p) (A v) := by
  have hq := hc.isLocalDiffeomorphAt hp
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (H ∘ fun z : ℂ => ψ (z.im, z.re)) (stripCoord.symm p)
      ((mfderiv (𝓡∂ 2) 𝓘(ℝ, E) H (ψ p)).comp
        (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) (fun z : ℂ => ψ (z.im, z.re)) (stripCoord.symm p))) :=
    HasMFDerivAt.comp (stripCoord.symm p) hH.hasMFDerivAt (hq.mdifferentiableAt hn).hasMFDerivAt
  have h2 := hasMFDerivAt_iff_hasFDerivAt.1 h1
  exact ⟨stripCoord.symm.trans (hq.mfderivToContinuousLinearEquiv hn), _,
    h2.comp p stripCoord.symm.hasFDerivAt, fun v => rfl⟩

/-- **The slab map of a slab chart.**  If `x ↦ (Φ x, f x)` embeds the bordism in
`ℝ³ × ℝ` and `(g, ψ)` is a slab chart between the levels `a` and `b`, then for `a < a₁` and
`b₁ < b` there is a slab map over the heights between `a₁` and `b₁` with height `g` which there is
the embedding read in the chart. -/
theorem exists_isSlabMap (hc : IsSlabChart W f a b g ψ)
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)}
    (hΦ : ContMDiff (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ Φ)
    (hinj : Function.Injective fun x => (Φ x, f x))
    (himm : ∀ x, Function.Injective
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) (fun x => (Φ x, f x)) x))
    {a₁ b₁ : ℝ} (ha : a < a₁) (hb : b₁ < b) :
    ∃ F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ, Knot.IsSlabMap F (Ioo a₁ b₁) ∧
      (∀ p, (F p).2 = g p) ∧ ∀ p, g p ∈ Ioo a₁ b₁ → (F p).1 = Φ (ψ p) := by
  obtain ⟨χ, hχ, hχ1, a', b', haa', hb'b, hχ0⟩ := exists_contDiff_cutoff ha hb
  have hg := hc.isAnnulusHeight
  have hgc : Continuous g := hg.contDiff.continuous
  have hsub : ∀ {p}, g p ∈ Ioo a₁ b₁ → g p ∈ Ioo a b := fun hp =>
    ⟨ha.trans hp.1, hp.2.trans hb⟩
  have hone : ∀ {p}, g p ∈ Ioo a₁ b₁ → χ (g p) = 1 := fun hp => hχ1 _ ⟨hp.1.le, hp.2.le⟩
  refine ⟨fun p => (χ (g p) • Φ (ψ p), g p), ⟨?_, ?_, hg, ?_, ?_⟩, fun p => rfl, fun p hp => ?_⟩
  · -- smoothness
    rw [contDiff_iff_contDiffAt]
    intro p
    refine ContDiffAt.prodMk ?_ hg.contDiff.contDiffAt
    by_cases hp : g p ∈ Ioo a b
    · exact ((hχ.comp hg.contDiff).contDiffAt).smul (hc.contDiffAt_comp hp hΦ.contMDiffAt)
    · have hev : (fun q => χ (g q) • Φ (ψ q)) =ᶠ[𝓝 p] fun _ => 0 := by
        rcases lt_or_ge a (g p) with h1 | h1
        · have h2 : b' < g p := hb'b.trans_le (not_lt.1 fun h => hp ⟨h1, h⟩)
          filter_upwards [(isOpen_lt continuous_const hgc).mem_nhds h2] with q hq
          rw [hχ0 _ (Or.inr (le_of_lt hq)), zero_smul]
        · have h2 : g p < a' := h1.trans_lt haa'
          filter_upwards [(isOpen_lt hgc continuous_const).mem_nhds h2] with q hq
          rw [hχ0 _ (Or.inl (le_of_lt hq)), zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · -- deck invariance
    intro p k
    simp only [hc.apply_add_deck, hg.apply_add_deck]
  · -- injectivity up to deck translations
    intro p q hp h
    have hp' : g p ∈ Ioo a₁ b₁ := hp
    have h2 : g p = g q := congrArg Prod.snd h
    have hq' : g q ∈ Ioo a₁ b₁ := h2 ▸ hp'
    have h1 : χ (g p) • Φ (ψ p) = χ (g q) • Φ (ψ q) := congrArg Prod.fst h
    rw [hone hp', hone hq', one_smul, one_smul] at h1
    have h3 : ψ p = ψ q := by
      apply hinj
      simp only [Prod.mk.injEq]
      exact ⟨h1, by rw [hc.apply_eq p (hsub hp'), hc.apply_eq q (hsub hq'), h2]⟩
    exact hc.exists_eq_add_deck p q (hsub hp') (hsub hq') h3
  · -- injectivity of the derivative
    intro p hp
    have hp' : g p ∈ Ioo a₁ b₁ := hp
    have hev : (fun q => (χ (g q) • Φ (ψ q), g q)) =ᶠ[𝓝 p]
        fun q => (fun x => (Φ x, f x)) (ψ q) := by
      filter_upwards [(isOpen_Ioo.preimage hgc).mem_nhds hp'] with q hq
      have hq' : g q ∈ Ioo a₁ b₁ := hq
      simp only [hone hq', one_smul, hc.apply_eq q (hsub hq')]
    have hH : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)
        (fun x => (Φ x, f x)) (ψ p) := by
      by_contra hcon
      have h0 := himm (ψ p)
      rw [mfderiv_zero_of_not_mdifferentiableAt hcon] at h0
      have h1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) = 0 := h0 rfl
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
      simp at h2
    obtain ⟨A, D, hD, hDA⟩ := hc.exists_hasFDerivAt_comp (hsub hp') hH
    rw [hev.fderiv_eq, hD.fderiv]
    intro v w hvw
    rw [hDA, hDA] at hvw
    exact A.injective (himm (ψ p) hvw)
  · -- the map over the heights of the slab
    simp only [hone hp, one_smul]

end IsSlabChart

end BordismB
