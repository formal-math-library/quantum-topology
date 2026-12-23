/-
The in-collar of the circle as a slab chart, and the level links near it.
-/
import Canon.Lemmas.Bordism.MorseModelsPants
import Canon.Lemmas.Bordism.MorseSurfaceTop
import Canon.Lemmas.Bordism.SlabChartPieces

/-!
# The in-collar as a slab chart

Let `W` be a two-dimensional bordism whose incoming end is the circle, and `f` a normalised
Morse function on it.  The out-collar of the reversed bordism is a slab chart of `1 - f`; read
upside down, with the strip reflected, it is the chart `(t, u) ↦ W.inCollar (u, exp (i t))` of
`f` between the level `0` and a level `ε`, whose height is the second coordinate.  So if the
bordism is embedded in `ℝ³ × ℝ` vertically near its incoming circle, the level links near the
bottom are this circle.

## Main results

* `BordismB.IsStripDiffeoAt.comp_reflect`: the reflection of the strip exchanges the two
  orientations.
* `BordismB.IsMorseOn.exists_isSlabChart_inCollar`: the in-collar is a slab chart.
* `BordismB.IsMorseEmbedding.exists_forall_isotopic_of_isLevelLink_inCollar`: the level links
  near the bottom are the boundary knot.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace BordismB

open Manifold PlanarDomain

variable {M N : ClosedOrientedManifold 1}

/-- An oriented local diffeomorphism of the strip followed by the reflection `(t, u) ↦ (-t, u)`
of the parameters is one for the opposite orientation. -/
theorem IsStripDiffeoAt.comp_reflect {W : BordismB M N}
    {o : Manifold.Orientation (𝓡∂ 2) W.carrier} {q : ℝ × ℝ → W.carrier} {p : ℝ × ℝ}
    (hq : IsStripDiffeoAt (-o) q (-p.1, p.2)) :
    IsStripDiffeoAt o (fun x => q (-x.1, x.2)) p := by
  obtain ⟨hl, ho⟩ := hq
  set Q : ℂ → W.carrier := fun z => q (z.im, z.re) with hQ
  have hfun : (fun z : ℂ => (fun x : ℝ × ℝ => q (-x.1, x.2)) (z.im, z.re)) =
      Q ∘ (starRingEnd ℂ) := by
    funext z
    simp [hQ]
  have hpt : (starRingEnd ℂ) ((p.2 : ℂ) + p.1 * Complex.I) =
      ((p.2 : ℂ) + ((-p.1 : ℝ) : ℂ) * Complex.I) := by
    simp
  have hconj : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (starRingEnd ℂ)
      ((p.2 : ℂ) + p.1 * Complex.I) :=
    Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph _
  rw [← hpt] at hl ho
  refine ⟨?_, ?_⟩
  · rw [hfun]
    exact IsLocalDiffeomorphAt.comp (𝓡∂ 2) W.carrier hconj hl
  · rw [hfun]
    have h := ho.neg
    rw [Orientation.neg_neg] at h
    exact Orientation.PreservesAt.comp h (preservesAt_neg_conj _)
      (hl.mdifferentiableAt (by simp)) (hconj.mdifferentiableAt (by simp))

/-- **The in-collar is a slab chart.**  Near the incoming circle of a two-dimensional bordism a
normalised Morse function is the collar coordinate, so the collar, read in the parameters
`(t, u) ↦ W.inCollar (u, exp (i t))`, is a slab chart between the level `0` and a level `ε`
whose height is the second coordinate. -/
theorem IsMorseOn.exists_isSlabChart_inCollar {W : BordismB circle N} {f : W.carrier → ℝ}
    (hf : IsMorseOn W f 0 1) :
    ∃ ε > 0, IsSlabChart W f 0 ε Prod.snd
      fun p => W.inCollar (Manifold.halfLineMk p.2, Circle.exp p.1) := by
  obtain ⟨ε, hε, hc⟩ := hf.reverse.exists_isSlabChart_outCollar
  set ψ' : ℝ × ℝ → W.reverse.carrier :=
    fun p => W.reverse.outCollar (Manifold.halfLineMk (1 - p.2), Circle.exp p.1) with hψ'
  have hψ : ∀ p : ℝ × ℝ, W.inCollar (Manifold.halfLineMk p.2, Circle.exp p.1) =
      ψ' (p.1, 1 - p.2) := fun p => by
    rw [hψ']
    simp only [sub_sub_cancel]
    rfl
  have hmem : ∀ p : ℝ × ℝ, p.2 ∈ Ioo 0 ε → (p.1, 1 - p.2).2 ∈ Ioo (1 - ε) 1 := fun p hp =>
    ⟨by simp only; linarith [hp.2], by simp only; linarith [hp.1]⟩
  refine ⟨ε, hε, ⟨?_, ?_, fun p hp => ?_, fun p p' hp hp' h => ?_, fun x hx => ?_,
    fun p hp => ?_⟩⟩
  · exact hc.isAnnulusHeight
  · intro p k
    have h := hc.apply_add_deck (p.1, 1 - p.2) k
    simp only [hψ]
    rw [← h]
    congr 1
    ext <;> simp [Knot.deck_fst, Knot.deck_snd]
  · have h : 0 + 1 - f (ψ' (p.1, 1 - p.2)) = 1 - p.2 := hc.apply_eq _ (hmem p hp)
    rw [hψ]
    linarith
  · rw [hψ, hψ] at h
    obtain ⟨k, hk⟩ := hc.exists_eq_add_deck _ _ (hmem p hp) (hmem p' hp') h
    refine ⟨k, Prod.ext ?_ ?_⟩
    · simpa using congrArg Prod.fst hk
    · have h2 := congrArg Prod.snd hk
      simp only [Prod.snd_add, Knot.deck_snd] at h2 ⊢
      linarith
  · obtain ⟨p, hp, hpx⟩ := hc.surj x ⟨by linarith [hx.2], by linarith [hx.1]⟩
    refine ⟨(p.1, 1 - p.2), ⟨by simp only; linarith [hp.2], by simp only; linarith [hp.1]⟩, ?_⟩
    rw [hψ]
    simp only [sub_sub_cancel]
    exact hpx
  · -- a half turn of the strip, then the reflection
    have hs : IsStripDiffeoAt (-W.orientation) ψ' (p.1, 1 - p.2) :=
      hc.isStripDiffeoAt _ (hmem p hp)
    have hr : IsStripDiffeoAt W.orientation (fun x : ℝ × ℝ => ψ' (-x.1, x.2))
        (-p.1, 1 - p.2) :=
      IsStripDiffeoAt.comp_reflect (by simpa using hs)
    let τ : ℝ × ℝ → ℝ × ℝ := fun x => (0, 1) + (-x)
    have hτp : τ p = (-p.1, 1 - p.2) := by
      ext <;> simp [τ, sub_eq_add_neg]
    have hdet : 0 < (fderiv ℝ τ p).det := by
      have h : fderiv ℝ τ p = -(ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
        ((hasFDerivAt_id p).neg.const_add ((0 : ℝ), (1 : ℝ))).fderiv
      rw [h]
      have h2 : (-(ContinuousLinearMap.id ℝ (ℝ × ℝ))).det =
          LinearMap.det ((-1 : ℝ) • (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) := by
        rw [ContinuousLinearMap.det]
        congr 1
        ext <;> simp
      rw [h2, LinearMap.det_smul, LinearMap.det_id, Module.finrank_prod, Module.finrank_self]
      norm_num
    have h := IsStripDiffeoAt.comp (τ := τ) (p := p) (hτp.symm ▸ hr)
      (Eventually.of_forall fun y => (contDiff_const.add contDiff_neg).contDiffAt) hdet
    have heq : ((fun x : ℝ × ℝ => ψ' (-x.1, x.2)) ∘ τ) =
        fun x => W.inCollar (Manifold.halfLineMk x.2, Circle.exp x.1) := by
      funext x
      rw [hψ]
      simp [τ, sub_eq_add_neg]
    rw [← heq]
    exact h

open Knot in
/-- **The level links near the bottom are the boundary knot.**  Let a bordism `W` whose
incoming end is the circle be embedded in `ℝ³ × ℝ` by `Φ` and `f`, vertically near this end,
and let the knot `k` be the incoming circle, run in the direction of the circle.  For every level
`t > 0` close to `0`, every level link at the height `t` of a slab map made from a slab chart of
`f` has one component, and it is isotopic to `k`. -/
theorem IsMorseEmbedding.exists_forall_isotopic_of_isLevelLink_inCollar
    {W : BordismB circle N} {f : W.carrier → ℝ}
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (h : W.IsMorseEmbedding f Φ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hΦ : ∀ p : EuclideanHalfSpace 1 × circle.carrier, p.1.1 0 < ε₀ →
      Φ (W.inCollar p) = Φ (W.inCollar (Manifold.halfLineMk 0, p.2)))
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    (hk : ∀ θ : ℝ, Φ (W.inCollar (Manifold.halfLineMk 0, Circle.exp θ)) = k 0 θ) :
    ∃ δ > 0, ∀ t ∈ Ioo 0 δ, ∀ (a b : ℝ) (g : ℝ × ℝ → ℝ) (ψ : ℝ × ℝ → W.carrier)
      (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ), IsSlabChart W f a b g ψ → t ∈ Ioo a b →
      (∀ p, (F p).2 = g p) → (∀ p, g p = t → (F p).1 = Φ (ψ p)) →
      ∀ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (γ : Fin n → ℝ → ℝ × ℝ), IsLevelLink F t L γ →
      ∃ e : Fin 1 ≃ Fin n, (L.sublink e.toEmbedding).IsotopicB k := by
  obtain ⟨ε, hε, hcol⟩ := h.isMorseOn.exists_isSlabChart_inCollar
  refine ⟨min ε ε₀, lt_min hε hε₀, ?_⟩
  intro t ht a b g ψ F hc htab hF2 hF1 n L γ hL
  obtain ⟨e, K, hK, he⟩ := h.exists_isotopic_horizontal hcol hc htab
    ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩ hF2 hF1 hL
  have hKk : K = k := Link.ext fun i θ => by
    have h0 : ((Manifold.halfLineMk t, Circle.exp θ) :
        EuclideanHalfSpace 1 × circle.carrier).1.1 0 = t :=
      Manifold.halfLineCoord_mk_of_nonneg ht.1.le
    rw [Subsingleton.elim i 0, hK θ, hΦ _ (by rw [h0]; exact ht.2.trans_le (min_le_right _ _))]
    exact hk θ
  exact ⟨e, hKk ▸ he⟩

end BordismB
